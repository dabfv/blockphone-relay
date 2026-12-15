// BlockPhone relay — the backend every player's phone talks to.
// Works across any Minecraft server, because the game server is never involved.
//
// Run:   npm install && node server.js
// Env:   PORT (default 8080)
//        DATA_FILE (default ./data.json)
//        ADMINS  comma-separated Minecraft UUIDs allowed to post Announcements
//        DEV_NOAUTH=1  skip the Mojang account check (local testing ONLY)

const http = require('http');
const fs = require('fs');
const path = require('path');
const crypto = require('crypto');
const { WebSocketServer } = require('ws');
const { PNG } = require('pngjs');

const PORT = parseInt(process.env.PORT || '8080', 10);
const DATA_FILE = process.env.DATA_FILE || path.join(__dirname, 'data.json');
const ADMINS = new Set((process.env.ADMINS || '').split(',').map(s => s.trim().replace(/-/g, '').toLowerCase()).filter(Boolean));
const DEV_NOAUTH = process.env.DEV_NOAUTH === '1';
const MAX_MSGS_PER_CONV = 500;
const MAX_IMAGE_B64 = 400_000;
const MAX_TEXT = 1000;

// ---------- storage ----------
let db = { users: {}, convs: {}, calls: [], blog: [], seq: 1 };
try { db = Object.assign(db, JSON.parse(fs.readFileSync(DATA_FILE, 'utf8'))); } catch (_) {}
if (!db.convs.announcements) {
  db.convs.announcements = { id: 'announcements', type: 'channel', name: 'Announcements', members: [], messages: [], created: Date.now() };
}
let saveTimer = null;
function save() {
  if (saveTimer) return;
  saveTimer = setTimeout(() => {
    saveTimer = null;
    const tmp = DATA_FILE + '.tmp';
    fs.writeFileSync(tmp, JSON.stringify(db));
    fs.renameSync(tmp, DATA_FILE);
  }, 1000);
}
const nid = (p) => p + (db.seq++).toString(36) + crypto.randomBytes(3).toString('hex');
const normUuid = (u) => String(u || '').replace(/-/g, '').toLowerCase();

function user(uuid) { return db.users[uuid]; }
function ensureUser(uuid, name) {
  let u = db.users[uuid];
  if (!u) u = db.users[uuid] = { uuid, name, contacts: [], lastSeen: Date.now(), bio: '', reads: {} };
  u.name = name;
  if (!u.reads) u.reads = {};
  return u;
}

// ---------- live sessions ----------
const sockets = new Map(); // uuid -> Set<ws>
const calls = new Map();   // callId -> {id, conv, video, members:Set<uuid>, invited:Set<uuid>, state:{uuid:{muted,cam,selfie}}, started}
const lives = new Map();   // streamer uuid -> {uuid, name, title, viewers:Set<uuid>, started, chat:[]}

function isOnline(uuid) { return sockets.has(uuid) && sockets.get(uuid).size > 0; }
function sendTo(uuid, obj) {
  const set = sockets.get(uuid); if (!set) return;
  const s = JSON.stringify(obj);
  for (const ws of set) if (ws.readyState === 1) ws.send(s);
}
function sendBinTo(uuid, buf) {
  const set = sockets.get(uuid); if (!set) return;
  for (const ws of set) if (ws.readyState === 1 && ws.bufferedAmount < 2_000_000) ws.send(buf, { binary: true });
}
function convMembers(c) {
  if (c.type === 'channel') return Object.keys(db.users);
  return c.members;
}
function publicUser(uuid) {
  const u = user(uuid);
  return { uuid, name: u ? u.name : '?', online: isOnline(uuid), server: u && u.shareServer ? (u.server || null) : null, bio: u ? u.bio : '' };
}
function convView(c, forUuid) {
  const members = convMembers(c);
  const last = c.messages[c.messages.length - 1] || null;
  const readTs = (user(forUuid) && user(forUuid).reads[c.id]) || 0;
  const unread = c.messages.filter(m => m.ts > readTs && m.from !== forUuid).length;
  let name = c.name;
  if (c.type === 'dm') {
    const other = members.find(m => m !== forUuid) || forUuid;
    name = (user(other) || {}).name || '?';
  }
  const activeCall = [...calls.values()].find(k => k.conv === c.id);
  return {
    id: c.id, type: c.type, name,
    members: c.type === 'channel' ? [] : members.map(publicUser),
    memberCount: members.length,
    onlineCount: members.filter(isOnline).length,
    last: last ? stripMsg(last, true) : null,
    unread,
    call: activeCall ? callView(activeCall) : null,
    canPost: c.type !== 'channel' || ADMINS.has(forUuid),
  };
}
function stripMsg(m, preview) {
  if (!preview) return m;
  return { id: m.id, from: m.from, name: m.name, text: m.text, hasImage: !!m.image, ts: m.ts };
}
function callView(k) {
  return {
    id: k.id, conv: k.conv, video: k.video, started: k.started,
    members: [...k.members].map(u => Object.assign(publicUser(u), k.state[u] || {})),
    invited: [...k.invited],
  };
}
function pushConv(c) {
  for (const m of convMembers(c)) if (isOnline(m)) sendTo(m, { t: 'conv', conv: convView(c, m) });
}
function pushPresence(uuid) {
  // tell everyone who has this user as a contact or shares a conversation
  const watchers = new Set();
  for (const u of Object.values(db.users)) if (u.contacts.includes(uuid)) watchers.add(u.uuid);
  for (const c of Object.values(db.convs)) if (c.type !== 'channel' && c.members.includes(uuid)) c.members.forEach(m => watchers.add(m));
  watchers.delete(uuid);
  const pu = publicUser(uuid);
  for (const w of watchers) if (isOnline(w)) sendTo(w, { t: 'presence', user: pu });
}
function contactList(uuid) {
  const u = user(uuid);
  return u.contacts.map(c => Object.assign(publicUser(c), { since: (u.since || {})[c] || 0, mutual: mutual(uuid, c) }));
}
function mutual(a, b) { const A = user(a), B = user(b); return !!A && !!B && A.contacts.includes(b) && B.contacts.includes(a); }
function requestsFor(uuid) {
  const me = user(uuid);
  const declined = me.declined || [];
  return Object.values(db.users)
    .filter(u => u.uuid !== uuid && u.contacts.includes(uuid) && !me.contacts.includes(u.uuid) && !declined.includes(u.uuid))
    .map(u => publicUser(u.uuid));
}
function fullState(uuid) {
  const u = user(uuid);
  return {
    t: 'state',
    me: { uuid, name: u.name, admin: ADMINS.has(uuid), bio: u.bio, shareServer: !!u.shareServer },
    contacts: contactList(uuid),
    requests: requestsFor(uuid),
    convs: Object.values(db.convs).filter(c => convMembers(c).includes(uuid)).map(c => convView(c, uuid))
      .sort((a, b) => ((b.last && b.last.ts) || 0) - ((a.last && a.last.ts) || 0)),
    lives: liveList(),
  };
}
function liveList() {
  return [...lives.values()].map(l => ({ uuid: l.uuid, name: l.name, title: l.title, viewers: l.viewers.size, started: l.started }));
}
function broadcastLives() {
  const list = liveList();
  for (const uuid of sockets.keys()) sendTo(uuid, { t: 'lives', lives: list });
}
function logCall(k, endedTs) {
  db.calls.push({ id: k.id, conv: k.conv, video: k.video, started: k.started, ended: endedTs, joined: [...k.everJoined], invited: [...k.everInvited] });
  if (db.calls.length > 2000) db.calls.splice(0, db.calls.length - 2000);
  save();
}
function endCall(k) {
  calls.delete(k.id);
  logCall(k, Date.now());
  const c = db.convs[k.conv];
  for (const m of k.everInvited) sendTo(m, { t: 'call_ended', id: k.id });
  if (c) pushConv(c);
}
function leaveCall(uuid, k) {
  if (!k.members.has(uuid)) return;
  k.members.delete(uuid);
  delete k.state[uuid];
  if (k.members.size === 0) { endCall(k); return; }
  for (const m of k.everInvited) sendTo(m, { t: 'call_update', call: callView(k) });
  const c = db.convs[k.conv]; if (c) pushConv(c);
}
function callOf(uuid) { for (const k of calls.values()) if (k.members.has(uuid)) return k; return null; }

// ---------- Mojang ----------
async function hasJoined(name, serverId) {
  const url = `https://sessionserver.mojang.com/session/minecraft/hasJoined?username=${encodeURIComponent(name)}&serverId=${encodeURIComponent(serverId)}`;
  const r = await fetch(url);
  if (r.status !== 200) return null;
  const j = await r.json();
  return { uuid: normUuid(j.id), name: j.name };
}
const headCache = new Map();
async function headPng(uuid) {
  const hit = headCache.get(uuid);
  if (hit && Date.now() - hit.at < 3600_000) return hit.png;
  const r = await fetch(`https://sessionserver.mojang.com/session/minecraft/profile/${uuid}`);
  if (r.status !== 200) throw new Error('no profile');
  const j = await r.json();
  const tex = JSON.parse(Buffer.from(j.properties.find(p => p.name === 'textures').value, 'base64').toString());
  const skinUrl = tex.textures && tex.textures.SKIN && tex.textures.SKIN.url;
  if (!skinUrl) throw new Error('no skin');
  const sr = await fetch(skinUrl.replace('http://', 'https://'));
  const skin = PNG.sync.read(Buffer.from(await sr.arrayBuffer()));
  const out = new PNG({ width: 8, height: 8 });
  for (let y = 0; y < 8; y++) for (let x = 0; x < 8; x++) {
    const bi = ((8 + y) * skin.width + (8 + x)) * 4;      // face
    const hi = ((8 + y) * skin.width + (40 + x)) * 4;     // hat layer
    const oi = (y * 8 + x) * 4;
    const ha = skin.data[hi + 3];
    for (let c = 0; c < 3; c++) out.data[oi + c] = ha > 128 ? skin.data[hi + c] : skin.data[bi + c];
    out.data[oi + 3] = 255;
  }
  const png = PNG.sync.write(out);
  headCache.set(uuid, { png, at: Date.now() });
  return png;
}

// ---------- HTTP ----------
const server = http.createServer(async (req, res) => {
  const m = req.url.match(/^\/head\/([0-9a-fA-F-]{32,36})(\.png)?$/);
  if (m) {
    try {
      const png = await headPng(normUuid(m[1]));
      res.writeHead(200, { 'Content-Type': 'image/png', 'Cache-Control': 'public, max-age=3600' });
      return res.end(png);
    } catch (e) { res.writeHead(404); return res.end(); }
  }
  if (req.url === '/' || req.url === '/health') {
    res.writeHead(200, { 'Content-Type': 'text/plain' });
    return res.end(`BlockPhone relay OK — ${sockets.size} online, ${calls.size} calls, ${lives.size} live\n`);
  }
  res.writeHead(404); res.end();
});

// ---------- WebSocket ----------
const wss = new WebSocketServer({ server, path: '/ws', maxPayload: 1_000_000 });

wss.on('connection', (ws) => {
  ws.uuid = null; ws.pending = null; ws.alive = true;
  ws.on('pong', () => { ws.alive = true; });

  ws.on('message', async (data, isBinary) => {
    try {
      if (isBinary) return onBinary(ws, data);
      const msg = JSON.parse(data.toString());
      if (!ws.uuid) return await onUnauthed(ws, msg);
      await onMessage(ws, ws.uuid, msg);
    } catch (e) {
      try { ws.send(JSON.stringify({ t: 'error', error: String(e.message || e) })); } catch (_) {}
    }
  });

  ws.on('close', () => {
    const uuid = ws.uuid; if (!uuid) return;
    const set = sockets.get(uuid);
    if (set) { set.delete(ws); if (set.size === 0) sockets.delete(uuid); }
    if (!isOnline(uuid)) {
      const k = callOf(uuid); if (k) leaveCall(uuid, k);
      if (lives.has(uuid)) stopLive(uuid);
      for (const l of lives.values()) l.viewers.delete(uuid);
      const u = user(uuid); if (u) { u.lastSeen = Date.now(); save(); }
      pushPresence(uuid);
    }
  });
});

setInterval(() => {
  for (const ws of wss.clients) {
    if (!ws.alive) { ws.terminate(); continue; }
    ws.alive = false; try { ws.ping(); } catch (_) {}
  }
}, 30_000);

async function onUnauthed(ws, msg) {
  if (msg.t === 'hello') {
    const name = String(msg.name || '').slice(0, 16);
    const uuid = normUuid(msg.uuid);
    if (!/^[A-Za-z0-9_]{1,16}$/.test(name) || !/^[0-9a-f]{32}$/.test(uuid)) throw new Error('bad hello');
    if (DEV_NOAUTH) return login(ws, uuid, name);
    ws.pending = { name, uuid, serverId: crypto.randomBytes(16).toString('hex') };
    ws.send(JSON.stringify({ t: 'challenge', serverId: ws.pending.serverId }));
    return;
  }
  if (msg.t === 'auth' && ws.pending) {
    const p = ws.pending; ws.pending = null;
    const prof = await hasJoined(p.name, p.serverId);
    if (!prof || prof.uuid !== p.uuid) { ws.send(JSON.stringify({ t: 'auth_failed' })); ws.close(); return; }
    return login(ws, prof.uuid, prof.name);
  }
  throw new Error('not signed in');
}

function login(ws, uuid, name) {
  ws.uuid = uuid;
  ensureUser(uuid, name);
  if (!sockets.has(uuid)) sockets.set(uuid, new Set());
  sockets.get(uuid).add(ws);
  save();
  ws.send(JSON.stringify({ t: 'welcome' }));
  ws.send(JSON.stringify(fullState(uuid)));
  // ring for calls they were invited to and haven't answered
  for (const k of calls.values()) if (k.invited.has(uuid)) ws.send(JSON.stringify({ t: 'incoming_call', call: callView(k), from: k.callerName }));
  pushPresence(uuid);
}

function requireConv(uuid, id) {
  const c = db.convs[id];
  if (!c || !convMembers(c).includes(uuid)) throw new Error('no such chat');
  return c;
}
async function lookupName(name) {
  name = String(name || '').trim();
  if (!/^[A-Za-z0-9_]{1,16}$/.test(name)) return null;
  const known = findUserByName(name);
  if (known) return known;
  try {
    const r = await fetch('https://api.mojang.com/users/profiles/minecraft/' + encodeURIComponent(name));
    if (r.status !== 200) return null;
    const j = await r.json();
    const u = ensureUser(normUuid(j.id), j.name);
    save();
    return u;
  } catch (_) { return null; }
}
function findUserByName(name) {
  name = String(name || '').toLowerCase();
  return Object.values(db.users).find(u => u.name.toLowerCase() === name) || null;
}
function dmBetween(a, b) {
  const key = [a, b].sort().join(':');
  let c = Object.values(db.convs).find(c => c.type === 'dm' && c.key === key);
  if (!c) {
    const id = nid('d');
    c = db.convs[id] = { id, type: 'dm', key, name: '', members: [a, b], messages: [], created: Date.now() };
    save();
  }
  return c;
}
function postMessage(c, from, payload) {
  const u = user(from);
  const m = { id: nid('m'), from, name: u.name, text: payload.text || '', ts: Date.now() };
  if (payload.image) m.image = payload.image;
  if (payload.kind) m.kind = payload.kind;
  c.messages.push(m);
  if (c.messages.length > MAX_MSGS_PER_CONV) c.messages.splice(0, c.messages.length - MAX_MSGS_PER_CONV);
  u.reads[c.id] = m.ts;
  save();
  for (const mem of convMembers(c)) if (isOnline(mem)) {
    sendTo(mem, { t: 'msg', conv: c.id, m });
    sendTo(mem, { t: 'conv', conv: convView(c, mem) });
  }
  return m;
}

function startCall(uuid, c, video) {
  if (callOf(uuid)) leaveCall(uuid, callOf(uuid));
  let k = [...calls.values()].find(x => x.conv === c.id);
  if (k) return joinCall(uuid, k);
  const members = convMembers(c);
  k = {
    id: nid('c'), conv: c.id, video: !!video, started: Date.now(), callerName: user(uuid).name,
    members: new Set([uuid]), invited: new Set(members.filter(m => m !== uuid)),
    everJoined: new Set([uuid]), everInvited: new Set(members), state: { [uuid]: { muted: false, cam: !!video, selfie: false } },
  };
  calls.set(k.id, k);
  sendTo(uuid, { t: 'call_update', call: callView(k) });
  for (const m of k.invited) sendTo(m, { t: 'incoming_call', call: callView(k), from: user(uuid).name, convName: convView(c, m).name });
  // stop ringing after 45s
  setTimeout(() => {
    if (!calls.has(k.id)) return;
    for (const m of k.invited) sendTo(m, { t: 'call_ended', id: k.id, missed: true });
    k.invited.clear();
  }, 45_000);
  pushConv(c);
}
function joinCall(uuid, k) {
  const other = callOf(uuid); if (other && other !== k) leaveCall(uuid, other);
  k.invited.delete(uuid);
  k.members.add(uuid); k.everJoined.add(uuid); k.everInvited.add(uuid);
  k.state[uuid] = k.state[uuid] || { muted: false, cam: k.video, selfie: false };
  for (const m of k.everInvited) sendTo(m, { t: 'call_update', call: callView(k) });
  const c = db.convs[k.conv]; if (c) pushConv(c);
}
function stopLive(uuid) {
  const l = lives.get(uuid); if (!l) return;
  lives.delete(uuid);
  for (const v of l.viewers) sendTo(v, { t: 'live_ended', uuid });
  broadcastLives();
}

async function onMessage(ws, uuid, msg) {
  const me = user(uuid);
  switch (msg.t) {
    case 'state': return ws.send(JSON.stringify(fullState(uuid)));
    case 'presence': {
      me.server = msg.server ? String(msg.server).slice(0, 64) : null;
      return pushPresence(uuid);
    }
    case 'profile': {
      if (typeof msg.bio === 'string') me.bio = msg.bio.slice(0, 120);
      if (typeof msg.shareServer === 'boolean') me.shareServer = msg.shareServer;
      save(); pushPresence(uuid);
      return ws.send(JSON.stringify(fullState(uuid)));
    }
    case 'add_contact': {
      const u = await lookupName(msg.name);
      if (!u) return ws.send(JSON.stringify({ t: 'notice', text: `${msg.name} hasn't used BlockPhone yet` }));
      if (u.uuid !== uuid && !me.contacts.includes(u.uuid)) {
        me.contacts.push(u.uuid);
        me.since = me.since || {}; me.since[u.uuid] = Date.now();
        if (me.declined) me.declined = me.declined.filter(d => d !== u.uuid);
        const them = user(u.uuid);
        if (them.declined) them.declined = them.declined.filter(d => d !== uuid);
        if (them.contacts.includes(uuid)) {
          if (isOnline(u.uuid)) {
            sendTo(u.uuid, { t: 'contacts', contacts: contactList(u.uuid), requests: requestsFor(u.uuid) });
            sendTo(u.uuid, { t: 'notice', text: `${me.name} accepted your contact request` });
          }
        } else if (isOnline(u.uuid)) sendTo(u.uuid, { t: 'requests', requests: requestsFor(u.uuid), from: publicUser(uuid) });
      }
      save();
      return ws.send(JSON.stringify({ t: 'contacts', contacts: contactList(uuid), requests: requestsFor(uuid) }));
    }
    case 'remove_contact': {
      me.contacts = me.contacts.filter(c => c !== normUuid(msg.uuid)); save();
      { const o = normUuid(msg.uuid); if (isOnline(o) && user(o)) sendTo(o, { t: 'contacts', contacts: contactList(o), requests: requestsFor(o) }); }
      return ws.send(JSON.stringify({ t: 'contacts', contacts: contactList(uuid), requests: requestsFor(uuid) }));
    }
    case 'decline_request': {
      const d = normUuid(msg.uuid);
      me.declined = me.declined || [];
      if (!me.declined.includes(d)) me.declined.push(d);
      save();
      return ws.send(JSON.stringify({ t: 'requests', requests: requestsFor(uuid) }));
    }
    case 'open_dm': {
      let target = msg.uuid ? user(normUuid(msg.uuid)) : await lookupName(msg.name);
      if (!target) return ws.send(JSON.stringify({ t: 'notice', text: `${msg.name || 'That player'} hasn't used BlockPhone yet` }));
      if (target.uuid !== uuid && !mutual(uuid, target.uuid)) return ws.send(JSON.stringify({ t: 'notice', text: me.contacts.includes(target.uuid) ? `${target.name} has to accept your contact request first` : `Add ${target.name} as a contact first` }));
      const c = dmBetween(uuid, target.uuid);
      ws.send(JSON.stringify({ t: 'conv', conv: convView(c, uuid), open: true }));
      if (msg.call) startCall(uuid, c, !!msg.video);
      return;
    }
    case 'create_group': {
      const members = new Set([uuid]);
      for (const n of (msg.members || [])) { const u = user(normUuid(n)) || findUserByName(n); if (u) members.add(u.uuid); }
      const id = nid('g');
      const c = db.convs[id] = { id, type: 'group', name: String(msg.name || 'Group').slice(0, 32), members: [...members], messages: [], created: Date.now(), owner: uuid };
      save();
      postMessage(c, uuid, { text: `${me.name} created the group`, kind: 'system' });
      for (const m of c.members) sendTo(m, { t: 'conv', conv: convView(c, m), open: m === uuid });
      return;
    }
    case 'group_add': {
      const c = requireConv(uuid, msg.conv); if (c.type !== 'group') return;
      const u = user(normUuid(msg.uuid)) || await lookupName(msg.name);
      if (!u) return ws.send(JSON.stringify({ t: 'notice', text: `${msg.name} hasn't used BlockPhone yet` }));
      if (!c.members.includes(u.uuid)) { c.members.push(u.uuid); postMessage(c, uuid, { text: `${me.name} added ${u.name}`, kind: 'system' }); }
      return pushConv(c);
    }
    case 'group_rename': {
      const c = requireConv(uuid, msg.conv); if (c.type !== 'group') return;
      c.name = String(msg.name || c.name).slice(0, 32);
      postMessage(c, uuid, { text: `${me.name} renamed the group to ${c.name}`, kind: 'system' });
      return;
    }
    case 'group_leave': {
      const c = requireConv(uuid, msg.conv); if (c.type !== 'group') return;
      postMessage(c, uuid, { text: `${me.name} left`, kind: 'system' });
      c.members = c.members.filter(m => m !== uuid); save();
      ws.send(JSON.stringify({ t: 'conv_removed', id: c.id }));
      return pushConv(c);
    }
    case 'history': {
      const c = requireConv(uuid, msg.conv);
      let list = c.messages;
      if (msg.before) list = list.filter(m => m.ts < msg.before);
      return ws.send(JSON.stringify({ t: 'history', conv: c.id, messages: list.slice(-60) }));
    }
    case 'send': {
      const c = requireConv(uuid, msg.conv);
      if (c.type === 'channel' && !ADMINS.has(uuid)) throw new Error('only admins can post here');
      if (c.type === 'dm') { const o = c.members.find(m => m !== uuid); if (o && !mutual(uuid, o)) return ws.send(JSON.stringify({ t: 'notice', text: 'You both need to accept each other as contacts first' })); }
      const text = String(msg.text || '').slice(0, MAX_TEXT);
      const image = typeof msg.image === 'string' && msg.image.length <= MAX_IMAGE_B64 ? msg.image : null;
      if (!text.trim() && !image) return;
      postMessage(c, uuid, { text, image });
      return;
    }
    case 'read': {
      const c = requireConv(uuid, msg.conv);
      me.reads[c.id] = Date.now(); save();
      for (const m of convMembers(c)) if (m !== uuid && isOnline(m) && c.type !== 'channel') sendTo(m, { t: 'read', conv: c.id, uuid, ts: me.reads[c.id] });
      return ws.send(JSON.stringify({ t: 'conv', conv: convView(c, uuid) }));
    }
    case 'typing': {
      const c = requireConv(uuid, msg.conv);
      for (const m of convMembers(c)) if (m !== uuid && c.type !== 'channel') sendTo(m, { t: 'typing', conv: c.id, name: me.name });
      return;
    }
    case 'call_start': {
      const c = requireConv(uuid, msg.conv); if (c.type === 'channel') return;
      if (c.type === 'dm') { const o = c.members.find(m => m !== uuid); if (o && !mutual(uuid, o)) return ws.send(JSON.stringify({ t: 'notice', text: 'You both need to accept each other as contacts first' })); }
      return startCall(uuid, c, !!msg.video);
    }
    case 'call_join': { const k = calls.get(msg.id); if (!k) return ws.send(JSON.stringify({ t: 'call_ended', id: msg.id })); requireConv(uuid, k.conv); return joinCall(uuid, k); }
    case 'call_decline': {
      const k = calls.get(msg.id); if (!k) return;
      k.invited.delete(uuid);
      sendTo(uuid, { t: 'call_ended', id: k.id });
      for (const m of k.members) sendTo(m, { t: 'call_update', call: callView(k) });
      return;
    }
    case 'call_leave': { const k = callOf(uuid); if (k) leaveCall(uuid, k); sendTo(uuid, { t: 'call_ended', id: msg.id || (k && k.id) }); return; }
    case 'call_state': {
      const k = callOf(uuid); if (!k) return;
      k.state[uuid] = { muted: !!msg.muted, cam: !!msg.cam, selfie: !!msg.selfie };
      for (const m of k.members) sendTo(m, { t: 'call_update', call: callView(k) });
      return;
    }
    case 'recents': {
      const mine = db.calls.filter(k => k.invited.includes(uuid)).slice(-50).reverse().map(k => {
        const c = db.convs[k.conv];
        return { id: k.id, conv: k.conv, name: c ? convView(c, uuid).name : '?', group: c ? c.type === 'group' : false, video: k.video,
          started: k.started, ended: k.ended, answered: k.joined.includes(uuid), outgoing: k.joined[0] === uuid };
      });
      return ws.send(JSON.stringify({ t: 'recents', calls: mine }));
    }
    // ----- Blog -----
    case 'blog_list': return ws.send(JSON.stringify({ t: 'blog', posts: db.blog.slice(-40).reverse().map(p => blogView(p, uuid)) }));
    case 'blog_post': {
      const text = String(msg.text || '').slice(0, 500);
      const image = typeof msg.image === 'string' && msg.image.length <= MAX_IMAGE_B64 ? msg.image : null;
      if (!text.trim() && !image) return;
      db.blog.push({ id: nid('b'), from: uuid, name: me.name, text, image, ts: Date.now(), likes: [] });
      if (db.blog.length > 300) db.blog.splice(0, db.blog.length - 300);
      save();
      for (const u of sockets.keys()) sendTo(u, { t: 'blog', posts: db.blog.slice(-40).reverse().map(p => blogView(p, u)) });
      return;
    }
    case 'blog_like': {
      const p = db.blog.find(p => p.id === msg.id); if (!p) return;
      if (p.likes.includes(uuid)) p.likes = p.likes.filter(x => x !== uuid); else p.likes.push(uuid);
      save();
      return ws.send(JSON.stringify({ t: 'blog', posts: db.blog.slice(-40).reverse().map(p => blogView(p, uuid)) }));
    }
    // ----- Mitch (live streams) -----
    case 'live_list': return ws.send(JSON.stringify({ t: 'lives', lives: liveList() }));
    case 'live_start': {
      lives.set(uuid, { uuid, name: me.name, title: String(msg.title || `${me.name} is live`).slice(0, 48), viewers: new Set(), started: Date.now(), chat: [] });
      broadcastLives();
      for (const u of Object.values(db.users)) if (u.contacts.includes(uuid)) sendTo(u.uuid, { t: 'notice', text: `${me.name} went live on Mitch` });
      return;
    }
    case 'live_stop': return stopLive(uuid);
    case 'live_watch': {
      for (const l of lives.values()) l.viewers.delete(uuid);
      const l = lives.get(normUuid(msg.uuid));
      if (!l) return ws.send(JSON.stringify({ t: 'live_ended', uuid: msg.uuid }));
      l.viewers.add(uuid);
      ws.send(JSON.stringify({ t: 'live_chat', uuid: l.uuid, chat: l.chat }));
      broadcastLives();
      return;
    }
    case 'live_unwatch': { for (const l of lives.values()) l.viewers.delete(uuid); broadcastLives(); return; }
    case 'live_chat': {
      const l = lives.get(normUuid(msg.uuid)); if (!l) return;
      const line = { name: me.name, text: String(msg.text || '').slice(0, 200), ts: Date.now() };
      if (!line.text.trim()) return;
      l.chat.push(line); if (l.chat.length > 100) l.chat.shift();
      for (const v of [...l.viewers, l.uuid]) sendTo(v, { t: 'live_chat', uuid: l.uuid, line });
      return;
    }
    case 'ping': return ws.send(JSON.stringify({ t: 'pong', ts: msg.ts }));
  }
}
function blogView(p, forUuid) {
  return { id: p.id, from: p.from, name: p.name, text: p.text, image: p.image, ts: p.ts, likes: p.likes.length, liked: p.likes.includes(forUuid) };
}

// Binary frames: client sends [kind u8][payload]; we forward [kind u8][sender uuid 16 bytes][payload].
// kind 1 = call audio, 2 = call video, 3 = live video, 4 = live audio
function onBinary(ws, data) {
  const uuid = ws.uuid; if (!uuid || data.length < 2) return;
  const kind = data[0];
  const out = Buffer.allocUnsafe(data.length + 16);
  out[0] = kind;
  Buffer.from(uuid, 'hex').copy(out, 1);
  data.copy(out, 17, 1);
  if (kind === 1 || kind === 2) {
    const k = callOf(uuid); if (!k) return;
    for (const m of k.members) if (m !== uuid) sendBinTo(m, out);
  } else if (kind === 3 || kind === 4) {
    const l = lives.get(uuid); if (!l) return;
    for (const v of l.viewers) sendBinTo(v, out);
  }
}

server.listen(PORT, () => {
  console.log(`BlockPhone relay listening on :${PORT}${DEV_NOAUTH ? ' (DEV_NOAUTH — no account check!)' : ''}`);
});
