import { initializeApp } from 'https://www.gstatic.com/firebasejs/10.12.2/firebase-app.js';
import {
  getAuth, signInWithEmailAndPassword, signOut, onAuthStateChanged,
  createUserWithEmailAndPassword
} from 'https://www.gstatic.com/firebasejs/10.12.2/firebase-auth.js';
import {
  getDatabase, ref, set, get, push, update, remove,
  onChildAdded, onChildChanged, onChildRemoved, onValue,
  onDisconnect, query, limitToLast
} from 'https://www.gstatic.com/firebasejs/10.12.2/firebase-database.js';

const FIREBASE_CONFIG = {
  apiKey: "AIzaSyCThvjihyWub-Rwt-CatxO4VbVjoAZTIds",
  authDomain: "sharescreen-1743b.firebaseapp.com",
  databaseURL: "https://sharescreen-1743b-default-rtdb.asia-southeast1.firebasedatabase.app",
  projectId: "sharescreen-1743b",
  storageBucket: "sharescreen-1743b.firebasestorage.app",
  messagingSenderId: "560968483934",
  appId: "1:560968483934:web:4b3bd14d965a66e95a60cf"
};

const DEFAULT_YT_API_KEY = ""; // Optional: paste your YouTube Data API v3 Key here, or set it in Settings -> Stage & API
const SPOTIFY_CLIENT_ID = "d21e6e75f46d46f1baa70a8f109460ef";
const SPOTIFY_REDIRECT = location.origin + location.pathname;
const SPOTIFY_SCOPES = "streaming user-read-email user-read-private user-read-playback-state user-modify-playback-state playlist-read-private";

const ICE_SERVERS = [
  { urls: 'stun:stun.l.google.com:19302' },
  { urls: 'stun:stun1.l.google.com:19302' }
];
const MAX_VOICE_PEERS = 8;
const CODE_CHARS = 'ABCDEFGHJKLMNPQRSTUVWXYZ23456789';

const fbApp = initializeApp(FIREBASE_CONFIG);
const auth = getAuth(fbApp);
const db = getDatabase(fbApp);

const $ = (s) => document.querySelector(s);
const $$ = (s) => Array.from(document.querySelectorAll(s));

/* ---------- APP STATE ---------- */
let me = null, isAdmin = false, currentServerId = null;
let currentView = { type: 'text', channelId: null };
let stageFocused = false, sideChatOpen = false;
let activeCall = null, lastCall = null;
let pendingAvatarData = undefined;

const servers = new Map();
const voiceOccupancy = new Map();
const voiceUnsubs = [];
let viewUnsubs = [], watchUnsub = null, botUnsub = null, watchState = null;

let micStream = new MediaStream(), micTrack = null, camTrack = null, screenStream = null;
let rawMicMedia = null, micSourceNode = null, localAnalyser = null;
let audioCtx = null, audioDest = null, micGain = null, botGain = null;
let hasMic = false, micOn = true, stageSel = null, watchingUid = null;
const rtcPeers = new Map(), tiles = new Map(), pendingSignals = new Map(), peerAnalysers = new Map();
let statsTimer = null, vadTimer = null;

let ytPanelOpen = false, ytSyncMode = true, ytHomeLoaded = false, ytSoloUrl = '';
let spPlayer = null, spDeviceId = null, spPremium = false;
let lastBotEmbedUrl = '', lastSyncedSpUri = '', lastSyncedSpPlay = null;

const jockie = { el: new Audio(), queue: [], idx: -1, ready: false, gain: null, active: false, ytPlaying: true };
jockie.el.crossOrigin = 'anonymous';
jockie.el.preload = 'auto';

/* ---------- HELPERS & LIGHTWEIGHT CHIMES ---------- */
function toast(msg) {
  const t = $('#toast');
  t.textContent = msg;
  t.classList.add('show');
  clearTimeout(toast._h);
  toast._h = setTimeout(() => t.classList.remove('show'), 2600);
}

function setTip(el, text) {
  if (!el) return;
  el.dataset.tip = text;
  el.setAttribute('aria-label', text);
}

function makeCode(len = 6) {
  return Array.from(crypto.getRandomValues(new Uint8Array(len)), (b) => CODE_CHARS[b % CODE_CHARS.length]).join('');
}

function renderAvatarEl(container, name, avatarUrl) {
  container.innerHTML = '';
  if (avatarUrl) {
    const img = document.createElement('img');
    img.src = avatarUrl;
    img.alt = name || '';
    container.append(img);
  } else {
    container.textContent = (name || '?')[0].toUpperCase();
  }
}

let chimeCtx = null;
function playNotif(kind) {
  if (!$('#notifEnabled').checked) return;
  const vol = +$('#notifVol').value;
  if (vol <= 0.01) return;
  try {
    if (!chimeCtx) chimeCtx = new (window.AudioContext || window.webkitAudioContext)();
    if (chimeCtx.state === 'suspended') chimeCtx.resume();
    const now = chimeCtx.currentTime;
    const patterns = {
      join: [[523.25, 0, 0.08], [659.25, 0.07, 0.11]],
      leave: [[523.25, 0, 0.08], [392.00, 0.07, 0.12]],
      watchStart: [[587.33, 0, 0.06], [880.00, 0.06, 0.1]],
      watchStop: [[659.25, 0, 0.06], [440.00, 0.06, 0.1]],
      note: [[783.99, 0, 0.07], [987.77, 0.08, 0.14]]
    };
    (patterns[kind] || patterns.join).forEach(([freq, delay, dur]) => {
      const osc = chimeCtx.createOscillator(), g = chimeCtx.createGain();
      osc.type = 'sine';
      osc.frequency.setValueAtTime(freq, now + delay);
      g.gain.setValueAtTime(0.0001, now + delay);
      g.gain.exponentialRampToValueAtTime(vol * 0.18, now + delay + 0.015);
      g.gain.exponentialRampToValueAtTime(0.0001, now + delay + dur);
      osc.connect(g).connect(chimeCtx.destination);
      osc.start(now + delay);
      osc.stop(now + delay + dur + 0.02);
    });
  } catch {}
}

/* ---------- SPOTIFY OAUTH PKCE & SDK ---------- */
function b64Url(buf) {
  return btoa(String.fromCharCode(...new Uint8Array(buf))).replace(/\+/g, '-').replace(/\//g, '_').replace(/=+$/, '');
}

async function startSpotifyLogin() {
  const verifier = b64Url(crypto.getRandomValues(new Uint8Array(48)));
  const digest = await crypto.subtle.digest('SHA-256', new TextEncoder().encode(verifier));
  localStorage.setItem('sp_verifier', verifier);
  const params = new URLSearchParams({
    client_id: SPOTIFY_CLIENT_ID, response_type: 'code', redirect_uri: SPOTIFY_REDIRECT,
    code_challenge_method: 'S256', code_challenge: b64Url(digest), scope: SPOTIFY_SCOPES
  });
  location.href = `https://accounts.spotify.com/authorize?${params}`;
}

async function handleSpotifyCallback() {
  const url = new URL(location.href), code = url.searchParams.get('code'), verifier = localStorage.getItem('sp_verifier');
  if (!code || !verifier) return;
  url.searchParams.delete('code'); url.searchParams.delete('state');
  history.replaceState(null, '', url.pathname + url.search);
  localStorage.removeItem('sp_verifier');
  try {
    const res = await fetch('https://accounts.spotify.com/api/token', {
      method: 'POST', headers: { 'Content-Type': 'application/x-www-form-urlencoded' },
      body: new URLSearchParams({ client_id: SPOTIFY_CLIENT_ID, grant_type: 'authorization_code', code, redirect_uri: SPOTIFY_REDIRECT, code_verifier: verifier })
    });
    const d = await res.json();
    if (d.access_token) {
      localStorage.setItem('sp_token', d.access_token);
      if (d.refresh_token) localStorage.setItem('sp_refresh', d.refresh_token);
      localStorage.setItem('sp_exp', String(Date.now() + (d.expires_in - 60) * 1000));
    }
  } catch {}
}

async function getSpotifyToken() {
  const token = localStorage.getItem('sp_token'), exp = +(localStorage.getItem('sp_exp') || 0);
  if (token && Date.now() < exp) return token;
  const refresh = localStorage.getItem('sp_refresh');
  if (!refresh) return null;
  try {
    const res = await fetch('https://accounts.spotify.com/api/token', {
      method: 'POST', headers: { 'Content-Type': 'application/x-www-form-urlencoded' },
      body: new URLSearchParams({ client_id: SPOTIFY_CLIENT_ID, grant_type: 'refresh_token', refresh_token: refresh })
    });
    const d = await res.json();
    if (d.access_token) {
      localStorage.setItem('sp_token', d.access_token);
      if (d.refresh_token) localStorage.setItem('sp_refresh', d.refresh_token);
      localStorage.setItem('sp_exp', String(Date.now() + (d.expires_in - 60) * 1000));
      return d.access_token;
    }
  } catch {}
  return null;
}

function disconnectSpotify() {
  ['sp_token', 'sp_refresh', 'sp_exp'].forEach((k) => localStorage.removeItem(k));
  if (spPlayer) { spPlayer.disconnect(); spPlayer = null; }
  spDeviceId = null; spPremium = false; updateSpotifyUI();
}

function updateSpotifyUI() {
  const hasTok = !!localStorage.getItem('sp_token');
  $('#botSpotifyAuthBtn').textContent = hasTok ? 'Disconnect Spotify' : 'Connect Spotify';
  $('#botSpotifyStatus').textContent = spDeviceId ? 'Spotify: Premium Ready' : hasTok ? 'Spotify: Connected (Embed/Search)' : 'Spotify: not connected';
}

async function initSpotifySDK() {
  const tok = await getSpotifyToken();
  updateSpotifyUI();
  if (!tok || spPlayer) return;
  const boot = () => {
    if (!window.Spotify || spPlayer) return;
    spPlayer = new window.Spotify.Player({
      name: 'FrameRoom Music', getOAuthToken: (cb) => getSpotifyToken().then((t) => cb(t || '')), volume: +$('#botVol').value
    });
    spPlayer.addListener('ready', ({ device_id }) => { spDeviceId = device_id; spPremium = true; updateSpotifyUI(); });
    spPlayer.addListener('not_ready', () => { spDeviceId = null; updateSpotifyUI(); });
    spPlayer.addListener('account_error', () => { spPremium = false; spDeviceId = null; updateSpotifyUI(); });
    spPlayer.addListener('player_state_changed', (st) => {
      if (st && st.paused && st.position === 0 && st.track_window.previous_tracks.length && jockie.active && jockie.queue[jockie.idx]?.kind === 'spotify-track') {
        skipBotTrack();
      }
    });
    spPlayer.connect();
  };
  if (window.Spotify) boot(); else window.onSpotifyWebPlaybackSDKReady = boot;
}

$('#botSpotifyAuthBtn').onclick = () => {
  if (localStorage.getItem('sp_token')) disconnectSpotify();
  else startSpotifyLogin();
};
await handleSpotifyCallback();

/* ---------- AUTHENTICATION ---------- */
$('#loginForm').onsubmit = async (e) => {
  e.preventDefault(); $('#authErr').textContent = ''; $('#loginBtn').disabled = true;
  try { await signInWithEmailAndPassword(auth, $('#loginEmail').value.trim(), $('#loginPass').value); }
  catch (err) { $('#authErr').textContent = err.message.replace('Firebase: ', ''); $('#loginBtn').disabled = false; }
};

$('#signOutBtn').onclick = async () => {
  await disconnectVoice(true); $('#userSettingsModal').close(); await signOut(auth);
};

onAuthStateChanged(auth, async (user) => {
  if (!user) {
    me = null; isAdmin = false; $('#authScreen').hidden = false; $('#app').hidden = true; $('#loginBtn').disabled = false;
    return;
  }
  try {
    const [admSnap, userSnap] = await Promise.all([get(ref(db, `admins/${user.uid}`)), get(ref(db, `users/${user.uid}`))]);
    isAdmin = admSnap.val() === true;
    let profile = userSnap.val();
    if (!profile && isAdmin) {
      profile = { name: user.email.split('@')[0], email: user.email, role: 'admin', status: 'online', color: '#eab308', disabled: false, createdAt: Date.now() };
      await set(ref(db, `users/${user.uid}`), profile);
    }
    if (!profile || profile.disabled === true) {
      await signOut(auth); $('#authErr').textContent = 'Account not active.'; $('#loginBtn').disabled = false; return;
    }
    me = { uid: user.uid, color: '#f3f4f6', ...profile };
    loadUserSettingsToUI();
    $('#authScreen').hidden = true; $('#app').hidden = false;
    $('#adminTabBtn').hidden = !isAdmin;
    if (isAdmin) watchAdminUsers();
    initSpotifySDK();
    startServersSubscription();
  } catch (err) { $('#authErr').textContent = err.message; $('#loginBtn').disabled = false; }
});

/* ---------- ADMIN USER CREATION ---------- */
let adminWorkerApp = null;
$('#adminCreateUserForm').onsubmit = async (e) => {
  e.preventDefault();
  if (!isAdmin) return;
  const msg = $('#admMsg'); msg.textContent = 'Creating account…';
  try {
    if (!adminWorkerApp) adminWorkerApp = initializeApp(FIREBASE_CONFIG, 'AdminWorker');
    const workerAuth = getAuth(adminWorkerApp);
    const cred = await createUserWithEmailAndPassword(workerAuth, $('#admEmail').value.trim(), $('#admPass').value);
    await set(ref(db, `users/${cred.user.uid}`), {
      name: $('#admName').value.trim(), email: $('#admEmail').value.trim(),
      role: $('#admRole').value, status: 'online', color: '#f3f4f6', disabled: false, createdAt: Date.now()
    });
    await signOut(workerAuth); e.target.reset(); msg.textContent = 'Account created.';
  } catch (err) { msg.textContent = err.message.replace('Firebase: ', ''); }
};

function watchAdminUsers() {
  onValue(ref(db, 'users'), (snap) => {
    const list = $('#adminUsersList'); list.innerHTML = '';
    Object.entries(snap.val() || {}).forEach(([uid, u]) => {
      const row = document.createElement('div'); row.className = 'item-row';
      row.innerHTML = '<div><strong></strong><div class="note"></div></div>';
      row.querySelector('strong').textContent = `${u.name} (${u.role})`;
      row.querySelector('.note').textContent = `${u.email || uid}${u.disabled ? ' · DISABLED' : ''}`;
      if (uid !== me.uid) {
        const btn = document.createElement('button');
        btn.className = 'btn sm ' + (u.disabled ? 'main' : 'danger');
        btn.textContent = u.disabled ? 'Enable' : 'Disable';
        btn.onclick = () => update(ref(db, `users/${uid}`), { disabled: !u.disabled });
        row.append(btn);
      }
      list.append(row);
    });
  });
}

/* ---------- PROFILE PIC, NAME COLORS & SCREEN LAYOUT SETTINGS ---------- */
function applyLayoutSettings() {
  const sec = $('#callSection');
  sec.classList.remove('layout-stage', 'layout-theater', 'layout-grid', 'tiles-sm', 'tiles-md', 'tiles-lg');
  sec.classList.add(`layout-${$('#layoutMode').value}`, `tiles-${$('#tileSize').value}`);
}

function getYtApiKey() {
  return ($('#ytApiKeyIn').value || localStorage.getItem('fr_yt_key') || DEFAULT_YT_API_KEY || '').trim();
}

function loadUserSettingsToUI() {
  $('#meName').textContent = me.name;
  $('#meName').style.color = me.color || '#f3f4f6';
  renderAvatarEl($('#meAv'), me.name, me.avatar);
  $('#meStatus').textContent = me.status || 'online';

  $('#setName').value = me.name || '';
  $('#setStatus').value = me.status || 'online';
  $('#setNameColor').value = me.color || '#f3f4f6';
  pendingAvatarData = me.avatar || '';
  renderAvatarEl($('#setAvatarPreview'), me.name, pendingAvatarData);
  $$('#colorSwatches .swatch').forEach((s) => s.classList.toggle('active', s.dataset.color === $('#setNameColor').value));

  const s = me.settings || {};
  ['qualityPreset', 'fps', 'res', 'bitrate', 'codec', 'degrade', 'smoothing', 'layoutMode', 'tileSize'].forEach((k) => { if (s[k]) $(`#${k}`).value = s[k]; });
  if (s.ytApiKey) { $('#ytApiKeyIn').value = s.ytApiKey; localStorage.setItem('fr_yt_key', s.ytApiKey); }
  else if (localStorage.getItem('fr_yt_key')) $('#ytApiKeyIn').value = localStorage.getItem('fr_yt_key');
  if (typeof s.notifEnabled === 'boolean') $('#notifEnabled').checked = s.notifEnabled;
  if (s.notifVol !== undefined) $('#notifVol').value = s.notifVol;
  if (typeof s.sysaudio === 'boolean') $('#sysaudio').checked = s.sysaudio;
  if (typeof s.lowBatteryMode === 'boolean') $('#lowBatteryMode').checked = s.lowBatteryMode;
  syncQualityLock();
  applyLayoutSettings();
}

$('#setAvatarBtn').onclick = () => $('#setAvatarFile').click();
$('#removeAvatarBtn').onclick = () => { pendingAvatarData = ''; renderAvatarEl($('#setAvatarPreview'), $('#setName').value || me.name, ''); };
$('#setAvatarFile').onchange = (e) => {
  const file = e.target.files?.[0];
  if (!file) return;
  const img = new Image();
  img.onload = () => {
    const c = document.createElement('canvas'); c.width = 128; c.height = 128;
    const ctx2 = c.getContext('2d');
    const size = Math.min(img.width, img.height);
    ctx2.drawImage(img, (img.width - size) / 2, (img.height - size) / 2, size, size, 0, 0, 128, 128);
    pendingAvatarData = c.toDataURL('image/jpeg', 0.8);
    renderAvatarEl($('#setAvatarPreview'), $('#setName').value || me.name, pendingAvatarData);
    URL.revokeObjectURL(img.src);
  };
  img.src = URL.createObjectURL(file);
  e.target.value = '';
};

$$('#colorSwatches .swatch').forEach((b) => {
  b.onclick = () => {
    $('#setNameColor').value = b.dataset.color;
    $$('#colorSwatches .swatch').forEach((x) => x.classList.toggle('active', x === b));
  };
});
$('#setNameColor').oninput = () => $$('#colorSwatches .swatch').forEach((x) => x.classList.toggle('active', x.dataset.color === $('#setNameColor').value));

function syncQualityLock() {
  const isAuto = $('#qualityPreset').value === 'auto';
  ['#fps', '#res', '#bitrate', '#codec', '#degrade', '#smoothing'].forEach((id) => ($(id).disabled = isAuto));
}
$('#qualityPreset').onchange = () => { syncQualityLock(); applyAutoQualityPreset(); applyScreenParams(); };
$('#layoutMode').onchange = applyLayoutSettings;
$('#tileSize').onchange = applyLayoutSettings;
$('#ytApiKeyIn').onchange = () => {
  const k = $('#ytApiKeyIn').value.trim();
  if (k) localStorage.setItem('fr_yt_key', k);
};

async function populateMicDevices() {
  if (!navigator.mediaDevices?.enumerateDevices) return;
  const devs = await navigator.mediaDevices.enumerateDevices();
  const sel = $('#micSelect'), prev = sel.value;
  sel.innerHTML = '<option value="">Default microphone</option>';
  devs.filter((d) => d.kind === 'audioinput').forEach((d, idx) => {
    const opt = document.createElement('option');
    opt.value = d.deviceId; opt.textContent = d.label || `Microphone ${idx + 1}`;
    sel.append(opt);
  });
  if (prev) sel.value = prev;
}

$('#openUserSettingsBtn').onclick = () => { populateMicDevices(); $('#userSettingsModal').showModal(); };
$('#callSetBtn').onclick = () => {
  populateMicDevices();
  $$('.tabs-nav button').forEach((b) => b.classList.toggle('active', b.dataset.setTab === 'streamPane'));
  ['profilePane', 'streamPane', 'adminPane'].forEach((id) => ($(`#${id}`).hidden = id !== 'streamPane'));
  $('#userSettingsModal').showModal();
};
$('#closeSettingsBtn').onclick = () => $('#userSettingsModal').close();
$$('.tabs-nav button').forEach((btn) => {
  btn.onclick = () => {
    $$('.tabs-nav button').forEach((b) => b.classList.toggle('active', b === btn));
    ['profilePane', 'streamPane', 'adminPane'].forEach((id) => ($(`#${id}`).hidden = id !== btn.dataset.setTab));
  };
});

$('#saveProfileBtn').onclick = async () => {
  const name = $('#setName').value.trim() || me.name;
  const status = $('#setStatus').value;
  const color = $('#setNameColor').value || '#f3f4f6';
  const avatar = pendingAvatarData || '';
  const ytKey = $('#ytApiKeyIn').value.trim();
  if (ytKey) localStorage.setItem('fr_yt_key', ytKey);

  const settings = {
    qualityPreset: $('#qualityPreset').value, fps: $('#fps').value, res: $('#res').value,
    bitrate: $('#bitrate').value, codec: $('#codec').value, degrade: $('#degrade').value,
    smoothing: $('#smoothing').value, notifEnabled: $('#notifEnabled').checked,
    notifVol: $('#notifVol').value, sysaudio: $('#sysaudio').checked, lowBatteryMode: $('#lowBatteryMode').checked,
    layoutMode: $('#layoutMode').value, tileSize: $('#tileSize').value, ytApiKey: ytKey
  };
  await update(ref(db, `users/${me.uid}`), { name, status, color, avatar, settings });
  me.name = name; me.status = status; me.color = color; me.avatar = avatar; me.settings = settings;
  if (currentServerId) update(ref(db, `servers/${currentServerId}/members/${me.uid}`), { name, color });
  updateMyPeerMeta();
  loadUserSettingsToUI();
  renderCallUI();
  toast('Profile & settings saved');
};

$('#micSelect').onchange = async () => {
  if (!activeCall) return;
  const ok = await acquireMic($('#micSelect').value);
  if (ok) toast('Microphone switched');
  else toast('Could not switch microphone');
};

/* ---------- SERVERS & CHANNELS ---------- */
function startServersSubscription() {
  onValue(ref(db, `userServers/${me.uid}`), async (snap) => {
    const map = snap.val() || {}, ids = Object.keys(map);
    if (ids.length === 0) { await createServerInternal('Home Server'); return; }
    ids.forEach((id) => { if (!servers.has(id)) subscribeServer(id); });
    for (const id of servers.keys()) { if (!map[id]) unsubscribeServer(id); }
    if (!currentServerId || !map[currentServerId]) selectServer(ids[0]);
    else renderServerRail();
  });
}

function subscribeServer(serverId) {
  const srv = { id: serverId, meta: { name: 'Server' }, members: {}, channels: {}, unsubs: [] };
  servers.set(serverId, srv);
  srv.unsubs.push(onValue(ref(db, `servers/${serverId}/meta`), (s) => { if (s.exists()) srv.meta = s.val(); renderServerRail(); if (currentServerId === serverId) renderChannelSidebar(); }));
  srv.unsubs.push(onValue(ref(db, `servers/${serverId}/members`), (s) => { srv.members = s.val() || {}; if (currentServerId === serverId) renderNoteRecipients(); }));
  srv.unsubs.push(onValue(ref(db, `servers/${serverId}/channels`), (s) => {
    srv.channels = s.val() || {};
    if (currentServerId === serverId) {
      renderChannelSidebar();
      if (!currentView.channelId && currentView.type === 'text') {
        const firstText = Object.entries(srv.channels).find(([, c]) => c.type === 'text');
        if (firstText) openTextChannel(firstText[0]);
      }
    }
  }));
}

function unsubscribeServer(serverId) {
  const srv = servers.get(serverId); if (!srv) return;
  srv.unsubs.forEach((u) => u()); servers.delete(serverId); renderServerRail();
}

async function createServerInternal(name) {
  const sid = push(ref(db, 'servers')).key, inviteCode = makeCode(6);
  const tId = push(ref(db, `servers/${sid}/channels`)).key, v1 = push(ref(db, `servers/${sid}/channels`)).key, v2 = push(ref(db, `servers/${sid}/channels`)).key;
  await set(ref(db, `servers/${sid}/meta`), { name, owner: me.uid, inviteCode, createdAt: Date.now() });
  await set(ref(db, `servers/${sid}/members/${me.uid}`), { name: me.name, color: me.color || '#f3f4f6', role: 'owner', joinedAt: Date.now() });
  await set(ref(db, `servers/${sid}/channels/${tId}`), { name: 'general', type: 'text', createdAt: Date.now() });
  await set(ref(db, `servers/${sid}/channels/${v1}`), { name: 'Lounge', type: 'voice', createdAt: Date.now() + 1 });
  await set(ref(db, `servers/${sid}/channels/${v2}`), { name: 'Watch Party', type: 'voice', createdAt: Date.now() + 2 });
  await set(ref(db, `invites/${inviteCode}`), sid);
  await set(ref(db, `userServers/${me.uid}/${sid}`), true);
  return sid;
}

$('#createServerBtn').onclick = async () => {
  const name = prompt('Server name:');
  if (name && name.trim()) selectServer(await createServerInternal(name.trim().slice(0, 40)));
};

$('#joinServerBtn').onclick = async () => {
  const code = (prompt('Enter 6-character server invite code:') || '').trim().toUpperCase();
  if (code.length < 4) return;
  const snap = await get(ref(db, `invites/${code}`));
  if (!snap.exists()) return toast('Invalid invite code');
  const sid = snap.val();
  await set(ref(db, `servers/${sid}/members/${me.uid}`), { name: me.name, color: me.color || '#f3f4f6', role: 'member', joinedAt: Date.now() });
  await set(ref(db, `userServers/${me.uid}/${sid}`), true);
  selectServer(sid); toast('Joined server');
};

$('#copyInviteBtn').onclick = () => {
  const srv = servers.get(currentServerId);
  if (srv?.meta?.inviteCode) navigator.clipboard.writeText(srv.meta.inviteCode).then(() => toast(`Copied invite: ${srv.meta.inviteCode}`));
};

function selectServer(serverId) {
  currentServerId = serverId; currentView = { type: 'text', channelId: null };
  renderServerRail(); renderChannelSidebar(); watchServerVoicePresence(serverId); watchNotesBadge(serverId);
  const srv = servers.get(serverId), firstText = srv && Object.entries(srv.channels).find(([, c]) => c.type === 'text');
  if (firstText) openTextChannel(firstText[0]);
}

function renderServerRail() {
  const el = $('#serverList'); el.innerHTML = '';
  servers.forEach((srv, id) => {
    const b = document.createElement('button');
    b.className = 'srv-btn' + (id === currentServerId ? ' active' : '');
    setTip(b, srv.meta.name);
    b.textContent = (srv.meta.name || 'S').split(/\s+/).map((w) => w[0]).join('').slice(0, 2).toUpperCase();
    b.onclick = () => selectServer(id);
    el.append(b);
  });
}

function canManageServer(srv) { return isAdmin || srv?.meta?.owner === me?.uid; }

function renderChannelSidebar() {
  const srv = servers.get(currentServerId); if (!srv) return;
  $('#serverTitle').textContent = srv.meta.name || 'Server';
  const canEdit = canManageServer(srv);
  $('#addTextChanBtn').hidden = !canEdit; $('#addVoiceChanBtn').hidden = !canEdit;
  const textEl = $('#textChannels'), voiceEl = $('#voiceChannels');
  textEl.innerHTML = ''; voiceEl.innerHTML = '';

  Object.entries(srv.channels).sort((a, b) => (a[1].createdAt || 0) - (b[1].createdAt || 0)).forEach(([cid, ch]) => {
    if (ch.type === 'text') {
      const b = document.createElement('button');
      b.className = 'chan-item' + (!stageFocused && currentView.type === 'text' && currentView.channelId === cid ? ' active' : '');
      b.textContent = `# ${ch.name}`;
      b.onclick = () => { openTextChannel(cid); setMobileTab('main'); };
      textEl.append(b);
    } else {
      const b = document.createElement('button');
      const isHere = activeCall && activeCall.serverId === currentServerId && activeCall.channelId === cid;
      b.className = 'chan-item' + (isHere ? ' active' : '');
      b.textContent = `🔊 ${ch.name}`;
      b.onclick = () => { isHere ? setStageFocus(true) : joinVoice(currentServerId, cid); setMobileTab('call'); };
      voiceEl.append(b);

      const occ = voiceOccupancy.get(cid);
      if (occ && occ.size > 0) {
        const list = document.createElement('div'); list.className = 'voice-occupants';
        occ.forEach((u) => {
          const row = document.createElement('div');
          row.className = 'voice-occ' + (u.isBot ? ' bot' : '');
          row.innerHTML = '<span class="dot"></span><span></span>';
          const lbl = row.querySelector('span:last-child');
          lbl.textContent = u.name + (u.sharing ? ' (Live)' : '');
          if (u.color) lbl.style.color = u.color;
          list.append(row);
        });
        voiceEl.append(list);
      }
    }
  });
}

$('#addTextChanBtn').onclick = () => createChannelPrompt('text');
$('#addVoiceChanBtn').onclick = () => createChannelPrompt('voice');
async function createChannelPrompt(type) {
  const name = prompt(`New ${type} channel name:`);
  if (name && name.trim()) await push(ref(db, `servers/${currentServerId}/channels`), { name: name.trim().slice(0, 32), type, createdAt: Date.now() });
}

/* ---------- WORKSPACE LAYOUT ---------- */
function applyWorkspaceLayout() {
  const body = $('#workspaceBody'), mainCol = $('#mainColumn'), callSec = $('#callSection'), chatView = $('#chatView');
  if (stageFocused && activeCall) {
    callSec.classList.add('full-stage'); callSec.classList.remove('mini-bar');
    body.style.flexDirection = 'row'; mainCol.style.flex = '1';
    ['notesView', 'linksView', 'botsView'].forEach((id) => ($(`#${id}`).hidden = true));
    $('#toggleSideChatBtn').hidden = false; $('#toggleSideChatBtn').classList.toggle('on', sideChatOpen);
    setTip($('#toggleSideChatBtn'), sideChatOpen ? 'Hide chat' : 'Show chat');
    chatView.hidden = !sideChatOpen; chatView.classList.toggle('side-drawer', sideChatOpen);
    $('#viewTitle').textContent = `🔊 ${servers.get(activeCall.serverId)?.channels?.[activeCall.channelId]?.name || 'Voice Stage'}`;
  } else {
    callSec.classList.remove('full-stage'); callSec.classList.add('mini-bar');
    $('#toggleSideChatBtn').hidden = true; chatView.classList.remove('side-drawer');
    if (currentView.type === 'text') {
      body.style.flexDirection = 'column'; mainCol.style.flex = 'none';
      ['notesView', 'linksView', 'botsView'].forEach((id) => ($(`#${id}`).hidden = true));
      chatView.hidden = false;
    } else {
      body.style.flexDirection = 'row'; mainCol.style.flex = '1'; chatView.hidden = true;
    }
  }
  renderChannelSidebar();
}

function setStageFocus(focus) { stageFocused = !!focus && !!activeCall; applyWorkspaceLayout(); }
$('#miniExpandBtn').onclick = () => { setStageFocus(true); setMobileTab('call'); };
$('#toggleSideChatBtn').onclick = () => { sideChatOpen = !sideChatOpen; applyWorkspaceLayout(); };
function clearViewListeners() { viewUnsubs.forEach((u) => u()); viewUnsubs = []; }

function showMainPane(paneId, titleText) {
  stageFocused = false;
  ['notesView', 'linksView', 'botsView'].forEach((id) => ($(`#${id}`).hidden = id !== paneId));
  $('#viewTitle').textContent = titleText;
  $('#navNotesBtn').classList.toggle('active', paneId === 'notesView');
  $('#navLinksBtn').classList.toggle('active', paneId === 'linksView');
  $('#navBotsBtn').classList.toggle('active', paneId === 'botsView');
  applyWorkspaceLayout();
}

function openTextChannel(channelId) {
  clearViewListeners();
  const ch = servers.get(currentServerId)?.channels?.[channelId];
  currentView = { type: 'text', channelId };
  showMainPane('chatView', `# ${ch ? ch.name : 'general'}`);

  const list = $('#msgList'); list.innerHTML = '';
  const msgQuery = query(ref(db, `servers/${currentServerId}/messages/${channelId}`), limitToLast(80));
  viewUnsubs.push(onChildAdded(msgQuery, (snap) => {
    const m = snap.val(); if (!m) return;
    const row = document.createElement('div'); row.className = 'msg';
    row.innerHTML = `<div class="av-sm"></div><div class="msg-body"><div class="msg-meta"><strong></strong><time></time></div><div class="msg-text"></div></div>`;
    renderAvatarEl(row.querySelector('.av-sm'), m.name, m.avatar);
    const meta = row.querySelector('.msg-meta'), strong = meta.querySelector('strong');
    strong.textContent = m.name;
    if (m.color) strong.style.color = m.color;
    if (m.isBot) {
      const tag = document.createElement('span'); tag.className = 'bot-tag'; tag.textContent = 'BOT';
      meta.insertBefore(tag, meta.querySelector('time'));
    }
    meta.querySelector('time').textContent = new Date(m.ts).toLocaleTimeString([], { hour: '2-digit', minute: '2-digit' });
    row.querySelector('.msg-text').textContent = m.text;
    if (m.embed) {
      const emb = document.createElement('div'); emb.className = 'msg-embed'; emb.textContent = m.embed;
      row.querySelector('.msg-body').append(emb);
    }
    list.append(row);
    list.scrollTop = list.scrollHeight;
  }));
}

$('#chatForm').onsubmit = async (e) => {
  e.preventDefault();
  if (!currentView.channelId) return;
  const text = $('#chatInput').value.trim(); if (!text) return;
  $('#chatInput').value = '';
  await push(ref(db, `servers/${currentServerId}/messages/${currentView.channelId}`), {
    uid: me.uid, name: me.name, color: me.color || '#f3f4f6', avatar: me.avatar || '', text, ts: Date.now()
  });
  if (text.startsWith('!')) handleBotCommand(text, currentView.channelId);
};

/* ---------- SERVER BOTS ---------- */
async function postBotMessage(channelId, botName, text, embed = '') {
  await push(ref(db, `servers/${currentServerId}/messages/${channelId}`), {
    uid: me.uid, name: botName, isBot: true, color: '#eab308', text, embed: embed || null, ts: Date.now()
  });
}

async function handleBotCommand(raw, channelId) {
  const [cmd, ...rest] = raw.slice(1).trim().split(/\s+/), arg = rest.join(' '), c = (cmd || '').toLowerCase();
  if (c === 'help') {
    await postBotMessage(channelId, 'ModBot', 'Commands:', '!ping · !poll Q | A | B · !clear\nMusic: !play <song or URL> · !pause · !skip · !queue · !stop');
  } else if (c === 'ping') {
    await postBotMessage(channelId, 'ModBot', 'Pong!');
  } else if (c === 'poll') {
    const parts = arg.split('|').map((s) => s.trim()).filter(Boolean);
    if (parts.length < 2) return postBotMessage(channelId, 'ModBot', 'Usage: !poll Question | Opt A | Opt B');
    await postBotMessage(channelId, 'ModBot', `Poll: ${parts[0]}`, parts.slice(1).map((o, i) => `${i + 1}. ${o}`).join('\n'));
  } else if (c === 'clear') {
    if (!canManageServer(servers.get(currentServerId))) return postBotMessage(channelId, 'ModBot', 'Owner or Admin only.');
    await remove(ref(db, `servers/${currentServerId}/messages/${channelId}`)); $('#msgList').innerHTML = '';
    await postBotMessage(channelId, 'ModBot', 'Chat cleared.');
  } else if (['play', 'pause', 'skip', 'stop', 'queue'].includes(c)) {
    if (!activeCall) return postBotMessage(channelId, 'JockieBot', 'Join a voice channel first!');
    if (c === 'play') {
      if (arg && /^\d+$/.test(arg)) {
        const idx = +arg - 1;
        if (jockie.queue[idx]) { playBotTrack(idx); await postBotMessage(channelId, 'JockieBot', `Playing #${arg}: ${jockie.queue[idx].title}`); }
      } else if (arg) {
        const tracks = await resolveBotTracks(arg);
        if (!tracks.length) return postBotMessage(channelId, 'JockieBot', 'No results. Add a YouTube API Key in Settings or paste a URL.');
        tracks.forEach(queueBotTrack);
        await postBotMessage(channelId, 'JockieBot', tracks.length > 1 ? `Queued ${tracks.length} tracks.` : `Queued: ${tracks[0].title}`);
      } else { toggleBotPlay(); await postBotMessage(channelId, 'JockieBot', 'Toggled playback.'); }
    } else if (c === 'pause') { pauseBotPlayback(); await postBotMessage(channelId, 'JockieBot', 'Paused.'); }
    else if (c === 'skip') { skipBotTrack(); await postBotMessage(channelId, 'JockieBot', 'Skipped.'); }
    else if (c === 'stop') { stopBotPlayback(); await postBotMessage(channelId, 'JockieBot', 'Stopped.'); }
    else if (c === 'queue') {
      const qTxt = jockie.queue.length ? jockie.queue.slice(0, 15).map((t, i) => `${i === jockie.idx ? '▶ ' : ''}${i + 1}. ${t.title}`).join('\n') : 'Empty.';
      await postBotMessage(channelId, 'JockieBot', 'Queue', qTxt);
    }
  }
}

/* ---------- IMPORTANT NOTES & SAVED LINKS ---------- */
function watchNotesBadge(serverId) {
  onValue(ref(db, `servers/${serverId}/notes`), (snap) => {
    if (currentServerId !== serverId) return;
    let unread = 0;
    Object.values(snap.val() || {}).forEach((n) => {
      if ((n.toUid === 'all' || n.toUid === me.uid) && !(n.ackBy && n.ackBy[me.uid]) && n.fromUid !== me.uid) unread++;
    });
    $('#notesBadge').textContent = unread; $('#notesBadge').hidden = unread === 0;
  });
}

function renderNoteRecipients() {
  const srv = servers.get(currentServerId), sel = $('#noteTarget');
  sel.innerHTML = '<option value="all">Everyone in server</option>';
  if (!srv) return;
  Object.entries(srv.members).forEach(([uid, m]) => {
    if (uid === me.uid) return;
    const o = document.createElement('option'); o.value = uid; o.textContent = m.name; sel.append(o);
  });
}

$('#navNotesBtn').onclick = () => {
  clearViewListeners(); currentView = { type: 'notes', channelId: null };
  renderNoteRecipients(); showMainPane('notesView', 'Important Notes'); setMobileTab('main');
  let initialLoad = true;
  viewUnsubs.push(onValue(ref(db, `servers/${currentServerId}/notes`), (snap) => {
    const list = $('#notesList'); list.innerHTML = '';
    const entries = Object.entries(snap.val() || {}).sort((a, b) => (b[1].ts || 0) - (a[1].ts || 0));
    entries.forEach(([nid, n]) => {
      if (n.toUid !== 'all' && n.toUid !== me.uid && n.fromUid !== me.uid) return;
      const acked = !!(n.ackBy && n.ackBy[me.uid]);
      const card = document.createElement('div'); card.className = 'item-row';
      card.innerHTML = `<div style="min-width:0;flex:1"><div class="row" style="margin-bottom:4px;flex-wrap:wrap"><span class="tag"></span><strong></strong><span class="note" style="margin:0"></span></div><div style="font-size:13px;white-space:pre-wrap"></div></div><div class="row"></div>`;
      const tag = card.querySelector('.tag'); tag.textContent = n.priority.toUpperCase();
      if (n.priority === 'urgent' || n.priority === 'important') tag.classList.add(n.priority);
      card.querySelector('strong').textContent = n.title;
      card.querySelector('.note').textContent = `from ${n.fromName} → ${n.toName || 'All'}`;
      card.querySelector('div[style*="pre-wrap"]').textContent = n.body;
      const actions = card.querySelector('.row:last-child');
      if (!acked && n.fromUid !== me.uid) {
        const ackBtn = document.createElement('button'); ackBtn.className = 'btn sm main'; ackBtn.textContent = 'Acknowledge';
        ackBtn.onclick = () => set(ref(db, `servers/${currentServerId}/notes/${nid}/ackBy/${me.uid}`), true);
        actions.append(ackBtn);
      } else if (acked) { const d = document.createElement('span'); d.className = 'note'; d.style.margin = '0'; d.textContent = 'Seen'; actions.append(d); }
      if (n.fromUid === me.uid || canManageServer(servers.get(currentServerId))) {
        const del = document.createElement('button'); del.className = 'btn sm danger'; del.textContent = 'Delete';
        del.onclick = () => remove(ref(db, `servers/${currentServerId}/notes/${nid}`)); actions.append(del);
      }
      list.append(card);
    });
    if (!initialLoad && entries.some(([, n]) => (n.toUid === 'all' || n.toUid === me.uid) && n.fromUid !== me.uid && !(n.ackBy && n.ackBy[me.uid]))) playNotif('note');
    initialLoad = false;
  }));
};

$('#noteForm').onsubmit = async (e) => {
  e.preventDefault();
  await push(ref(db, `servers/${currentServerId}/notes`), {
    fromUid: me.uid, fromName: me.name, toUid: $('#noteTarget').value,
    toName: $('#noteTarget').selectedOptions[0].textContent,
    priority: $('#notePriority').value, title: $('#noteTitle').value.trim(), body: $('#noteBody').value.trim(), ts: Date.now()
  });
  e.target.reset(); toast('Note sent');
};

let cachedLinks = [];
function renderLinksList() {
  const list = $('#linksList'), q = $('#linkSearch').value.trim().toLowerCase();
  const cat = $('#linkFilterCat').value, sort = $('#linkSort').value;
  let items = cachedLinks.filter(([, l]) => (cat === 'ALL' || l.category === cat) && (!q || `${l.title} ${l.url} ${l.note || ''} ${l.category}`.toLowerCase().includes(q)));
  if (sort === 'newest') items.sort((a, b) => (b[1].ts || 0) - (a[1].ts || 0));
  else if (sort === 'alpha') items.sort((a, b) => a[1].title.localeCompare(b[1].title));
  else if (sort === 'category') items.sort((a, b) => a[1].category.localeCompare(b[1].category) || a[1].title.localeCompare(b[1].title));

  list.innerHTML = '';
  if (!items.length) { list.innerHTML = '<p class="note">No matching links.</p>'; return; }
  items.forEach(([lid, l]) => {
    const row = document.createElement('div'); row.className = 'item-row';
    row.innerHTML = `<div style="min-width:0;flex:1"><div class="row" style="margin-bottom:3px;flex-wrap:wrap"><span class="tag"></span><strong></strong><span class="note" style="margin:0"></span></div><a target="_blank" rel="noopener noreferrer"></a><div class="note" style="margin-top:2px"></div></div><div class="row"></div>`;
    row.querySelector('.tag').textContent = l.category; row.querySelector('strong').textContent = l.title;
    row.querySelector('.note').textContent = `by ${l.author || 'Member'}`;
    const a = row.querySelector('a'); a.href = l.url; a.textContent = l.url;
    row.querySelectorAll('.note')[1].textContent = l.note || '';
    const acts = row.querySelector('.row:last-child');
    if (activeCall) {
      const wb = document.createElement('button'); wb.className = 'btn sm'; wb.textContent = 'Watch';
      wb.onclick = () => loadWatchTogetherUrl(l.url); acts.append(wb);
    }
    if (l.uid === me.uid || canManageServer(servers.get(currentServerId))) {
      const del = document.createElement('button'); del.className = 'btn sm danger'; del.textContent = 'Delete';
      del.onclick = () => remove(ref(db, `servers/${currentServerId}/links/${lid}`)); acts.append(del);
    }
    list.append(row);
  });
}

$('#navLinksBtn').onclick = () => {
  clearViewListeners(); currentView = { type: 'links', channelId: null };
  showMainPane('linksView', 'Saved Links'); setMobileTab('main');
  viewUnsubs.push(onValue(ref(db, `servers/${currentServerId}/links`), (snap) => { cachedLinks = Object.entries(snap.val() || {}); renderLinksList(); }));
};
$('#linkSearch').oninput = renderLinksList; $('#linkFilterCat').onchange = renderLinksList; $('#linkSort').onchange = renderLinksList;
$('#linkForm').onsubmit = async (e) => {
  e.preventDefault();
  await push(ref(db, `servers/${currentServerId}/links`), {
    uid: me.uid, author: me.name, title: $('#linkTitle').value.trim(),
    url: $('#linkUrl').value.trim(), category: $('#linkCat').value, note: $('#linkNote').value.trim(), ts: Date.now()
  });
  e.target.reset(); toast('Link saved');
};
$('#navBotsBtn').onclick = () => { clearViewListeners(); currentView = { type: 'bots', channelId: null }; showMainPane('botsView', 'Music & Bots'); setMobileTab('main'); };

/* ---------- VOICE PRESENCE & AUTO-RECONNECT ---------- */
function watchServerVoicePresence(serverId) {
  const srv = servers.get(serverId); if (!srv) return;
  Object.keys(srv.channels || {}).forEach((cid) => {
    if (srv.channels[cid].type !== 'voice') return;
    onValue(ref(db, `servers/${serverId}/voice/${cid}/peers`), (snap) => {
      const m = new Map(); Object.entries(snap.val() || {}).forEach(([uid, u]) => m.set(uid, u));
      voiceOccupancy.set(cid, m); renderChannelSidebar();
    });
    onValue(ref(db, `servers/${serverId}/bot/${cid}`), (snap) => {
      const b = snap.val(), occ = voiceOccupancy.get(cid) || new Map();
      if (b && b.active) occ.set('__bot__', { name: `JockieBot${b.trackTitle ? ' · ' + b.trackTitle : ''}`, isBot: true, color: '#eab308' });
      else occ.delete('__bot__');
      voiceOccupancy.set(cid, occ); renderChannelSidebar();
    });
  });
}

let connInitialized = false;
onValue(ref(db, '.info/connected'), (snap) => {
  const connected = !!snap.val();
  if (!connInitialized) { connInitialized = true; return; }
  if (!connected) {
    if (activeCall) { $('#reconnectBar').hidden = false; $('#reconnectText').textContent = 'Connection lost. Reconnecting…'; $('#rejoinCallBtn').hidden = false; }
  } else {
    $('#reconnectBar').hidden = true; $('#rejoinCallBtn').hidden = true;
    if (activeCall && me) { toast('Reconnected — rejoining call'); joinVoice(activeCall.serverId, activeCall.channelId, true); }
  }
});
window.addEventListener('offline', () => { if (activeCall) { $('#reconnectBar').hidden = false; $('#reconnectText').textContent = 'Offline…'; $('#rejoinCallBtn').hidden = false; } });
window.addEventListener('online', () => { if (activeCall && me) joinVoice(activeCall.serverId, activeCall.channelId, true); });
$('#rejoinCallBtn').onclick = () => { const t = activeCall || lastCall; if (t) joinVoice(t.serverId, t.channelId, true); };
$('#quickRejoinBtn').onclick = () => { if (lastCall) joinVoice(lastCall.serverId, lastCall.channelId, true); };

/* ---------- BRAVE-SAFE AUDIO GRAPH & SPEAKING VAD ---------- */
async function acquireMic(deviceId = '') {
  if (!navigator.mediaDevices?.getUserMedia) return false;
  let stream = null;
  const attempts = [
    { audio: { deviceId: deviceId ? { exact: deviceId } : undefined, echoCancellation: true, noiseSuppression: true, autoGainControl: true } },
    { audio: deviceId ? { deviceId: { exact: deviceId } } : true },
    { audio: true }
  ];
  for (const constraints of attempts) {
    try { stream = await navigator.mediaDevices.getUserMedia(constraints); break; } catch {}
  }
  if (!stream) return false;
  if (rawMicMedia) rawMicMedia.getTracks().forEach((t) => t.stop());
  if (micSourceNode) micSourceNode.disconnect();
  rawMicMedia = stream;
  micSourceNode = audioCtx.createMediaStreamSource(stream);
  micSourceNode.connect(micGain);
  localAnalyser = audioCtx.createAnalyser();
  localAnalyser.fftSize = 256;
  micSourceNode.connect(localAnalyser);
  hasMic = true;
  micGain.gain.value = micOn ? 1 : 0;
  return true;
}

async function ensureAudioGraph() {
  if (!audioCtx) {
    audioCtx = new (window.AudioContext || window.webkitAudioContext)({ latencyHint: 'interactive' });
    audioDest = audioCtx.createMediaStreamDestination();
    audioDest.channelCount = 2;
    micGain = audioCtx.createGain(); micGain.connect(audioDest);
    botGain = audioCtx.createGain(); botGain.gain.value = 1; botGain.connect(audioDest);
    micTrack = audioDest.stream.getAudioTracks()[0];
    micStream.addTrack(micTrack);
  }
  if (audioCtx.state === 'suspended') await audioCtx.resume();
  if (!rawMicMedia) {
    const ok = await acquireMic($('#micSelect').value);
    if (!ok) { hasMic = false; toast('Mic blocked or missing — click Mute/Unmute after allowing mic.'); }
  }
}

function attachRemoteAnalyser(uid, stream) {
  if (!audioCtx || !stream.getAudioTracks().length) return;
  try {
    const src = audioCtx.createMediaStreamSource(stream);
    const an = audioCtx.createAnalyser();
    an.fftSize = 256;
    src.connect(an);
    peerAnalysers.set(uid, an);
  } catch {}
}

function startVadLoop() {
  if (vadTimer) clearInterval(vadTimer);
  const buf = new Uint8Array(128);
  const calcVol = (an) => {
    an.getByteTimeDomainData(buf);
    let max = 0;
    for (let i = 0; i < buf.length; i++) { const d = Math.abs(buf[i] - 128); if (d > max) max = d; }
    return max;
  };
  vadTimer = setInterval(() => {
    if (!activeCall || (document.hidden && $('#lowBatteryMode').checked)) return;
    if (me && tiles.has(me.uid)) {
      const speaking = hasMic && micOn && localAnalyser && calcVol(localAnalyser) > 6;
      tiles.get(me.uid).classList.toggle('speaking', !!speaking);
    }
    peerAnalysers.forEach((an, uid) => {
      const tile = tiles.get(uid);
      if (tile) tile.classList.toggle('speaking', calcVol(an) > 6);
    });
  }, 120);
}

$('#unlockAudioBtn').onclick = () => {
  if (audioCtx && audioCtx.state === 'suspended') audioCtx.resume();
  $$('#participantsRow video').forEach((v) => { if (!v.muted) v.play().catch(() => {}); });
  $('#audioUnlockBar').hidden = true;
};

/* ---------- JOIN / LEAVE VOICE ---------- */
async function joinVoice(serverId, channelId, isReconnect = false) {
  if (!isReconnect && activeCall && activeCall.serverId === serverId && activeCall.channelId === channelId) { setStageFocus(true); return; }
  if (activeCall) await disconnectVoice(false);

  await ensureAudioGraph();
  activeCall = { serverId, channelId }; lastCall = { serverId, channelId };
  $('#quickRejoinBtn').hidden = true; $('#callSection').hidden = false;
  $('#miniCallName').textContent = `In ${servers.get(serverId)?.channels?.[channelId]?.name || 'Voice'}`;
  setStageFocus(true);
  if (currentView.type === 'links') renderLinksList();

  const peersRef = ref(db, `servers/${serverId}/voice/${channelId}/peers`);
  const myPeerRef = ref(db, `servers/${serverId}/voice/${channelId}/peers/${me.uid}`);
  const mySigRef = ref(db, `servers/${serverId}/voice/${channelId}/signals/${me.uid}`);
  const snap = await get(peersRef);
  if (snap.size >= MAX_VOICE_PEERS && !snap.hasChild(me.uid)) {
    activeCall = null; $('#callSection').hidden = true; applyWorkspaceLayout();
    return toast(`Voice channel is full (${MAX_VOICE_PEERS} max).`);
  }

  await set(myPeerRef, {
    name: me.name, color: me.color || '#f3f4f6', avatar: me.avatar || '',
    muted: !hasMic || !micOn, cam: !!camTrack, sharing: !!screenStream, watching: watchingUid || null, joinedAt: Date.now()
  });
  onDisconnect(myPeerRef).remove();
  onDisconnect(mySigRef).remove();
  const initialUids = new Set(Object.keys(snap.val() || {}));

  voiceUnsubs.push(onChildAdded(mySigRef, (s) => {
    const m = s.val(); remove(s.ref);
    if (!m) return;
    let data; try { data = JSON.parse(m.data); } catch { return; }
    if (rtcPeers.has(m.from)) onSignal(m.from, data);
    else { if (!pendingSignals.has(m.from)) pendingSignals.set(m.from, []); pendingSignals.get(m.from).push(data); }
  }));
  voiceUnsubs.push(onChildAdded(peersRef, (s) => {
    const uid = s.key, val = s.val();
    if (uid === me.uid || !val) return;
    if (rtcPeers.has(uid)) closeRtcPeer(uid);
    createRtcPeer(uid, val.name, val);
    if (screenStream) sendSignal(uid, { meta: { screen: screenStream.id } });
    (pendingSignals.get(uid) || []).forEach((d) => onSignal(uid, d));
    pendingSignals.delete(uid);
    if (!initialUids.has(uid)) { playNotif('join'); toast(`${val.name} joined the call`); }
  }));
  voiceUnsubs.push(onChildChanged(peersRef, (s) => {
    const uid = s.key, val = s.val(), p = rtcPeers.get(uid);
    if (!p || !val) return;
    const wasW = p.watching === me.uid, nowW = val.watching === me.uid;
    if (!wasW && nowW && screenStream) { playNotif('watchStart'); toast(`${val.name} is watching your screen`); }
    else if (wasW && !nowW && screenStream) { playNotif('watchStop'); toast(`${val.name} stopped watching your screen`); }
    p.watching = val.watching || null; p.remoteMuted = !!val.muted;
    p.name = val.name || p.name; p.color = val.color || '#f3f4f6'; p.avatar = val.avatar || '';
    renderCallUI();
  }));
  voiceUnsubs.push(onChildRemoved(peersRef, (s) => {
    const uid = s.key, p = rtcPeers.get(uid);
    if (!p) return;
    if (p.watching === me.uid && screenStream) playNotif('watchStop');
    playNotif('leave'); toast(`${p.name} left the call`);
    closeRtcPeer(uid); pendingSignals.delete(uid);
  }));

  watchUnsub = onValue(ref(db, `servers/${serverId}/watch/${channelId}`), (s) => applyRemoteWatchState(s.val()));
  botUnsub = onValue(ref(db, `servers/${serverId}/bot/${channelId}`), (s) => renderBotPresence(s.val()));

  if (!isReconnect) playNotif('join');
  applyAutoQualityPreset(); startStatsLoop(); startVadLoop(); updateCallButtons(); renderCallUI(); renderChannelSidebar();
}

async function disconnectVoice(userInitiated = true) {
  stopScreen(); clearWatchLocal(); closeYtPanel(false);
  if (statsTimer) { clearInterval(statsTimer); statsTimer = null; }
  if (vadTimer) { clearInterval(vadTimer); vadTimer = null; }
  voiceUnsubs.forEach((u) => u()); voiceUnsubs.length = 0;
  if (watchUnsub) { watchUnsub(); watchUnsub = null; }
  if (botUnsub) { botUnsub(); botUnsub = null; }
  for (const uid of [...rtcPeers.keys()]) closeRtcPeer(uid);
  pendingSignals.clear(); peerAnalysers.clear();

  if (activeCall && me) {
    const { serverId, channelId } = activeCall;
    try {
      await remove(ref(db, `servers/${serverId}/voice/${channelId}/peers/${me.uid}`));
      await remove(ref(db, `servers/${serverId}/voice/${channelId}/signals/${me.uid}`));
    } catch {}
  }
  if (userInitiated) {
    activeCall = null; stageFocused = false;
    $('#reconnectBar').hidden = true; $('#quickRejoinBtn').hidden = !lastCall; playNotif('leave');
  }
  $('#callSection').hidden = true; $('#audioUnlockBar').hidden = true;
  if (currentView.type === 'links') renderLinksList();
  applyWorkspaceLayout();
}
$('#leaveCallBtn').onclick = () => disconnectVoice(true);
$('#miniLeaveBtn').onclick = () => disconnectVoice(true);

function updateMyPeerMeta() {
  if (!activeCall || !me) return;
  update(ref(db, `servers/${activeCall.serverId}/voice/${activeCall.channelId}/peers/${me.uid}`), {
    name: me.name, color: me.color || '#f3f4f6', avatar: me.avatar || '',
    muted: !hasMic || !micOn, cam: !!camTrack, sharing: !!screenStream, watching: watchingUid || null
  }).catch(() => {});
}

/* ---------- WEBRTC MESH & QUALITY ---------- */
function sendSignal(to, data) {
  if (!activeCall || !rtcPeers.has(to)) return;
  push(ref(db, `servers/${activeCall.serverId}/voice/${activeCall.channelId}/signals/${to}`), {
    from: me.uid, data: JSON.stringify(data), ts: Date.now()
  });
}

function createRtcPeer(uid, name, meta = {}) {
  const pc = new RTCPeerConnection({ iceServers: ICE_SERVERS });
  const p = {
    id: uid, name, color: meta.color || '#f3f4f6', avatar: meta.avatar || '',
    pc, polite: me.uid < uid, making: false, ignore: false,
    streams: new Map(), screenId: null, screenSenders: [], camSender: null,
    watching: meta.watching || null, remoteMuted: !!meta.muted, prevBytes: 0, chain: Promise.resolve()
  };
  rtcPeers.set(uid, p);
  pc.onicecandidate = (e) => { if (e.candidate) sendSignal(uid, { candidate: e.candidate.toJSON ? e.candidate.toJSON() : e.candidate }); };
  pc.onnegotiationneeded = async () => { try { p.making = true; await setLocalSdp(p); } catch {} finally { p.making = false; } };
  pc.ontrack = (e) => {
    const s = e.streams[0]; if (!s) return;
    p.streams.set(s.id, s); s.onremovetrack = s.onaddtrack = renderCallUI; e.track.onmute = e.track.onunmute = renderCallUI;
    if (e.track.kind === 'video') applyReceiverSmoothing(e.receiver);
    if (e.track.kind === 'audio') attachRemoteAnalyser(uid, s);
    renderCallUI();
  };
  pc.onconnectionstatechange = () => {
    if (pc.connectionState === 'connected') { applyAutoQualityPreset(); applyScreenParams(); applyAudioParams(); }
    if (pc.connectionState === 'failed') pc.restartIce();
  };
  if (micTrack) pc.addTrack(micTrack, micStream);
  if (camTrack) p.camSender = pc.addTrack(camTrack, micStream);
  if (screenStream) addScreenToPeer(p);
  applyAutoQualityPreset(); renderCallUI();
}

function onSignal(from, data) { const p = rtcPeers.get(from); if (p) p.chain = p.chain.then(() => handleSignal(from, data)); }
async function handleSignal(from, data) {
  const p = rtcPeers.get(from); if (!p) return;
  const pc = p.pc;
  try {
    if (data.meta) { p.screenId = data.meta.screen; renderCallUI(); return; }
    if (data.description) {
      const d = data.description, collision = d.type === 'offer' && (p.making || pc.signalingState !== 'stable');
      p.ignore = !p.polite && collision; if (p.ignore) return;
      await pc.setRemoteDescription(d);
      if (d.type === 'offer') await setLocalSdp(p);
    } else if (data.candidate) {
      try { await pc.addIceCandidate(data.candidate); } catch (e) { if (!p.ignore) throw e; }
    }
  } catch {}
}

function closeRtcPeer(uid) {
  const p = rtcPeers.get(uid); if (!p) return;
  p.pc.close(); rtcPeers.delete(uid); peerAnalysers.delete(uid);
  tiles.get(uid)?.remove(); tiles.delete(uid); renderCallUI();
}

function applyAutoQualityPreset() {
  if ($('#qualityPreset').value !== 'auto') return;
  const viewers = Math.max(1, rtcPeers.size), cores = navigator.hardwareConcurrency || 4;
  if (viewers >= 3 || cores <= 4) { $('#fps').value = '60'; $('#bitrate').value = '6'; }
  else if (viewers === 2) { $('#fps').value = '60'; $('#bitrate').value = '10'; }
  else { $('#fps').value = '100'; $('#bitrate').value = '10'; }
  $('#res').value = '1080'; $('#codec').value = 'H264'; $('#degrade').value = 'maintain-resolution'; $('#smoothing').value = '60';
  applyAllReceiverSmoothing();
}

function applyReceiverSmoothing(receiver) {
  if (!receiver) return;
  const ms = +$('#smoothing').value || 60;
  try {
    if ('jitterBufferTarget' in receiver) receiver.jitterBufferTarget = ms;
    else if ('playoutDelayHint' in receiver) receiver.playoutDelayHint = ms / 1000;
  } catch {}
}
function applyAllReceiverSmoothing() { rtcPeers.forEach((p) => p.pc.getReceivers().forEach((r) => { if (r.track?.kind === 'video') applyReceiverSmoothing(r); })); }

function tuneSdp(sdp) {
  const kbps = (+$('#bitrate').value || 10) * 1000, startKbps = Math.min(kbps, 8000), minKbps = Math.min(kbps, 2500);
  return sdp.split(/(?=^m=)/m).map((sec) => {
    if (sec.startsWith('m=audio')) {
      [...sec.matchAll(/a=rtpmap:(\d+) opus\/48000\/2/g)].map((m) => m[1]).forEach((pt) => {
        sec = sec.replace(new RegExp('(a=fmtp:' + pt + ' )([^\\r\\n]*)'), (m, a, b) =>
          a + b.replace(/;?(stereo|sprop-stereo|maxaveragebitrate)=\d+/g, '') + ';stereo=1;sprop-stereo=1;maxaveragebitrate=128000');
      });
    } else if (sec.startsWith('m=video')) {
      sec = sec.replace(/^b=AS:\d+\r?\n/gm, '').replace(/^(c=IN .*\r?\n)/m, `$1b=AS:${kbps}\r\n`);
      [...sec.matchAll(/a=rtpmap:(\d+) (?:VP8|VP9|H264|AV1)\/90000/gi)].map((m) => m[1]).forEach((pt) => {
        sec = sec.replace(new RegExp('(a=fmtp:' + pt + ' )([^\\r\\n]*)'), (m, a, b) =>
          `${a}${b.replace(/;?x-google-(?:min|start|max)-bitrate=\d+/g, '')};x-google-min-bitrate=${minKbps};x-google-start-bitrate=${startKbps};x-google-max-bitrate=${kbps}`);
      });
    }
    return sec;
  }).join('');
}

async function setLocalSdp(p) {
  const pc = p.pc, d = pc.signalingState === 'have-remote-offer' ? await pc.createAnswer() : await pc.createOffer();
  d.sdp = tuneSdp(d.sdp); await pc.setLocalDescription(d);
  sendSignal(p.id, { description: { type: pc.localDescription.type, sdp: pc.localDescription.sdp } });
}

async function applyAudioParams() {
  for (const p of rtcPeers.values()) {
    const s = p.pc.getSenders().find((x) => x.track === micTrack);
    if (!s) continue;
    try { const prm = s.getParameters(); if (!prm.encodings?.length) prm.encodings = [{}]; prm.encodings[0].maxBitrate = 128000; await s.setParameters(prm); } catch {}
  }
}

/* ---------- SCREEN SHARING ---------- */
function setCodec(p, sender) {
  const pref = $('#codec').value; if (pref === 'auto') return;
  const tr = p.pc.getTransceivers().find((t) => t.sender === sender);
  const caps = RTCRtpSender.getCapabilities && RTCRtpSender.getCapabilities('video');
  if (!tr || !caps) return;
  const isPref = (c) => c.mimeType.toLowerCase() === ('video/' + pref).toLowerCase();
  const rank = (c) => (/6400|4d00/i.test(c.sdpFmtpLine || '') ? 2 : /42e0/i.test(c.sdpFmtpLine || '') ? 1 : 0);
  const first = caps.codecs.filter(isPref).sort((a, b) => rank(b) - rank(a));
  if (first.length) try { tr.setCodecPreferences([...first, ...caps.codecs.filter((c) => !isPref(c))]); } catch {}
}

function addScreenToPeer(p) {
  screenStream.getTracks().forEach((t) => {
    const s = p.pc.addTrack(t, screenStream); s._kind = t.kind; p.screenSenders.push(s);
    if (t.kind === 'video') setCodec(p, s);
  });
}

async function applyScreenParams() {
  const br = +$('#bitrate').value * 1e6, fps = +$('#fps').value, degrade = $('#degrade').value;
  for (const p of rtcPeers.values()) for (const s of p.screenSenders) {
    if (s.track?.kind !== 'video') continue;
    try {
      const prm = s.getParameters(); if (!prm.encodings?.length) prm.encodings = [{}];
      Object.assign(prm.encodings[0], { maxBitrate: br, maxFramerate: fps, scaleResolutionDownBy: 1.0, priority: 'high', networkPriority: 'high' });
      prm.degradationPreference = degrade; await s.setParameters(prm);
    } catch {}
  }
}

function getDisplaySource() {
  const fps = +$('#fps').value || 60, h = +$('#res').value, video = { frameRate: { ideal: fps, max: fps } };
  if (h) video.height = { ideal: h };
  return navigator.mediaDevices.getDisplayMedia({
    video, audio: $('#sysaudio').checked ? { echoCancellation: false, noiseSuppression: false, autoGainControl: false } : false,
    selfBrowserSurface: 'exclude', surfaceSwitching: 'include', systemAudio: 'include', monitorTypeSurfaces: 'include'
  });
}

async function startScreen() {
  if (!activeCall) return toast('Join a voice channel first');
  if (!navigator.mediaDevices?.getDisplayMedia) return toast('Screen share unsupported on this browser');
  applyAutoQualityPreset();
  try { screenStream = await getDisplaySource(); } catch (e) { screenStream = null; if (e.name !== 'NotAllowedError') toast('Could not start screen share'); return; }
  const vt = screenStream.getVideoTracks()[0]; vt.contentHint = 'motion'; vt.onended = stopScreen;
  rtcPeers.forEach((p) => sendSignal(p.id, { meta: { screen: screenStream.id } }));
  rtcPeers.forEach(addScreenToPeer);
  [300, 1200, 3000].forEach((ms) => setTimeout(applyScreenParams, ms));
  stageSel = 'me'; closeYtPanel(false); setStageFocus(true); setMobileTab('call');
  updateMyPeerMeta(); updateCallButtons(); renderCallUI();
}

function stopScreen() {
  if (!screenStream) return;
  screenStream.getTracks().forEach((t) => t.stop());
  rtcPeers.forEach((p) => { p.screenSenders.forEach((s) => { try { p.pc.removeTrack(s); } catch {} }); p.screenSenders = []; sendSignal(p.id, { meta: { screen: null } }); });
  screenStream = null; if (stageSel === 'me') stageSel = null;
  updateMyPeerMeta(); updateCallButtons(); renderCallUI();
}

async function switchSource() {
  if (!screenStream) return;
  let ns; try { ns = await getDisplaySource(); } catch { return; }
  const ovt = screenStream.getVideoTracks()[0], oat = screenStream.getAudioTracks()[0], nvt = ns.getVideoTracks()[0], nat = ns.getAudioTracks()[0];
  nvt.contentHint = 'motion'; nvt.onended = stopScreen; if (ovt) ovt.onended = null;
  screenStream.addTrack(nvt); if (ovt) { screenStream.removeTrack(ovt); ovt.stop(); }
  if (nat) screenStream.addTrack(nat);
  if (oat) { screenStream.removeTrack(oat); oat.stop(); }
  rtcPeers.forEach((p) => {
    const vs = p.screenSenders.find((x) => x._kind === 'video'); if (vs) vs.replaceTrack(nvt).catch(() => {});
    const as = p.screenSenders.find((x) => x._kind === 'audio');
    if (as) as.replaceTrack(nat || null).catch(() => {});
    else if (nat) { const s = p.pc.addTrack(nat, screenStream); s._kind = 'audio'; p.screenSenders.push(s); }
  });
  [300, 1200].forEach((ms) => setTimeout(applyScreenParams, ms));
  renderCallUI();
}

/* ---------- MIC & CAMERA (BRAVE RETRY FIX) ---------- */
async function toggleMic() {
  if (!hasMic) {
    await ensureAudioGraph();
    const ok = await acquireMic($('#micSelect').value);
    if (!ok) return toast('Allow microphone permission in browser site settings');
    micOn = true;
    toast('Microphone connected');
  } else {
    micOn = !micOn;
    if (micGain) micGain.gain.value = micOn ? 1 : 0;
  }
  updateMyPeerMeta(); updateCallButtons(); renderCallUI();
}

async function toggleCam() {
  if (!activeCall) return;
  if (camTrack) {
    rtcPeers.forEach((p) => { if (p.camSender) { try { p.pc.removeTrack(p.camSender); } catch {} p.camSender = null; } });
    micStream.removeTrack(camTrack); camTrack.stop(); camTrack = null;
  } else {
    try {
      const s = await navigator.mediaDevices.getUserMedia({ video: { width: 1280, height: 720, frameRate: 30 } });
      camTrack = s.getVideoTracks()[0]; micStream.addTrack(camTrack);
      rtcPeers.forEach((p) => { p.camSender = p.pc.addTrack(camTrack, micStream); });
    } catch { toast('Camera unavailable'); }
  }
  updateMyPeerMeta(); updateCallButtons(); renderCallUI();
}

/* ---------- CALL UI & FULLSCREEN ---------- */
function sharers() {
  const list = [];
  rtcPeers.forEach((p) => { const s = p.screenId && p.streams.get(p.screenId); if (s) list.push({ key: p.id, name: p.name, stream: s, peer: p }); });
  if (screenStream) list.push({ key: 'me', name: 'You', stream: screenStream, local: true });
  return list;
}

function tileFor(uid, local, isBot = false) {
  let el = tiles.get(uid);
  if (!el) {
    el = document.createElement('div'); el.className = 'tile' + (isBot ? ' bot novid' : '');
    el.innerHTML = '<video autoplay playsinline></video><div class="av"><div class="av-circle"></div></div><span class="nm"></span>';
    $('#participantsRow').append(el); tiles.set(uid, el);
    if (local) $('#participantsRow').prepend(el);
  }
  return el;
}

function updateTile(uid, name, stream, local, mutedFlag, color, avatar) {
  const el = tileFor(uid, local), v = el.querySelector('video');
  if (v.srcObject !== stream) v.srcObject = stream || null;
  v.muted = !!local;
  if (stream && v.paused) {
    v.play().catch(() => { if (!local) $('#audioUnlockBar').hidden = false; });
  }
  const nmEl = el.querySelector('.nm');
  nmEl.textContent = name + (local ? ' (you)' : '');
  nmEl.style.color = color || '#f3f4f6';
  renderAvatarEl(el.querySelector('.av-circle'), name, avatar);
  const hasVid = !!stream && stream.getVideoTracks().some((t) => t.readyState === 'live' && !t.muted && t.enabled);
  el.classList.toggle('novid', !hasVid); el.classList.toggle('muted', !!mutedFlag);
}

function renderCallUI() {
  if (!activeCall) return;
  updateTile(me.uid, me.name, micStream, true, !hasMic || !micOn, me.color, me.avatar);
  rtcPeers.forEach((p) => {
    const s = [...p.streams.values()].find((x) => x.id !== p.screenId);
    updateTile(p.id, p.name, s, false, p.remoteMuted, p.color, p.avatar);
  });
  const list = sharers();
  if (!list.find((x) => x.key === stageSel)) stageSel = list.length ? list[list.length - 1].key : null;
  const cur = list.find((x) => x.key === stageSel);

  const newWatching = cur && !cur.local ? cur.key : null;
  if (newWatching !== watchingUid) { watchingUid = newWatching; updateMyPeerMeta(); }

  const watchActive = !!(watchState && watchState.url), v = $('#stageVideo');
  v.hidden = ytPanelOpen || watchActive || !cur;
  $('#emptyStage').hidden = ytPanelOpen || watchActive || !!cur;
  if (!ytPanelOpen && !watchActive && cur) {
    if (v.srcObject !== cur.stream) v.srcObject = cur.stream;
    v.muted = !!cur.local; v.play().catch(() => {});
  } else v.srcObject = null;

  const tabs = $('#tabs'); tabs.innerHTML = '';
  if (list.length > 1 && !watchActive && !ytPanelOpen) {
    list.forEach((x) => {
      const b = document.createElement('button');
      b.textContent = x.local ? 'Your screen' : `${x.name}'s screen`;
      b.setAttribute('aria-pressed', String(x.key === stageSel));
      b.onclick = () => { stageSel = x.key; renderCallUI(); };
      tabs.append(b);
    });
  }
}

function updateCallButtons() {
  const muted = !hasMic || !micOn;
  ['#micBtn', '#miniMuteBtn', '#fsMuteBtn'].forEach((id) => {
    const el = $(id); el.classList.toggle('off', muted); setTip(el, muted ? 'Unmute' : 'Mute');
  });
  ['#camBtn', '#fsCamBtn'].forEach((id) => {
    const el = $(id); el.classList.toggle('on', !!camTrack); setTip(el, camTrack ? 'Camera off' : 'Camera');
  });
  ['#shareBtn', '#fsShareBtn'].forEach((id) => {
    const el = $(id); el.classList.toggle('on', !!screenStream); setTip(el, screenStream ? 'Stop sharing' : 'Share screen');
  });
  $('#switchBtn').hidden = !screenStream;
  $('#ytOpenBtn').classList.toggle('on', ytPanelOpen || watchState?.mode === 'youtube');
  $('#watchOpenBtn').classList.toggle('on', !!(watchState && watchState.mode !== 'youtube'));
  $('#musicBtn').classList.toggle('on', jockie.active);
}

async function toggleFullscreen() {
  const wrap = $('#stageWrap');
  try {
    if (document.fullscreenElement || document.webkitFullscreenElement) {
      if (document.exitFullscreen) await document.exitFullscreen(); else if (document.webkitExitFullscreen) document.webkitExitFullscreen();
    } else {
      if (wrap.requestFullscreen) await wrap.requestFullscreen(); else if (wrap.webkitRequestFullscreen) wrap.webkitRequestFullscreen();
    }
  } catch {}
}
const onFsChange = () => setTip($('#fsBtn'), (document.fullscreenElement || document.webkitFullscreenElement) ? 'Exit fullscreen' : 'Fullscreen');
document.addEventListener('fullscreenchange', onFsChange);
document.addEventListener('webkitfullscreenchange', onFsChange);
$('#fsBtn').onclick = toggleFullscreen; $('#fsExitBtn').onclick = toggleFullscreen;
$('#fsMuteBtn').onclick = toggleMic; $('#miniMuteBtn').onclick = toggleMic;
$('#fsCamBtn').onclick = toggleCam;
$('#fsShareBtn').onclick = () => (screenStream ? stopScreen() : startScreen());
$('#stageVideo').ondblclick = toggleFullscreen;
$('#stageWrap').addEventListener('click', () => {
  if (document.fullscreenElement) {
    $('#stageWrap').classList.add('fs-show');
    clearTimeout($('#stageWrap')._fsHide);
    $('#stageWrap')._fsHide = setTimeout(() => $('#stageWrap').classList.remove('fs-show'), 3000);
  }
});

function startStatsLoop() {
  if (statsTimer) clearInterval(statsTimer);
  statsTimer = setInterval(async () => {
    const out = $('#stats');
    if (!activeCall || (document.hidden && $('#lowBatteryMode').checked)) return;
    const cur = sharers().find((x) => x.key === stageSel);
    if (!cur || ytPanelOpen || (watchState && watchState.url)) { out.textContent = ''; return; }
    try {
      if (cur.local) {
        const vt = screenStream.getVideoTracks()[0], st = vt.getSettings();
        const first = [...rtcPeers.values()].find((p) => p.screenSenders.some((s) => s.track?.kind === 'video'));
        if (!first) { out.textContent = `${Math.round(st.frameRate || 0)} fps · ${st.width}×${st.height}`; return; }
        const sender = first.screenSenders.find((s) => s.track?.kind === 'video');
        const rep = [...(await sender.getStats()).values()].find((r) => r.type === 'outbound-rtp' && r.kind === 'video');
        if (!rep) return;
        const mbps = first.prevBytes ? ((rep.bytesSent - first.prevBytes) * 8) / 1e6 : 0; first.prevBytes = rep.bytesSent;
        if ($('#qualityPreset').value === 'auto' && rep.qualityLimitationReason === 'cpu' && +$('#fps').value > 60) { $('#fps').value = '60'; applyScreenParams(); }
        out.textContent = `${Math.round(rep.framesPerSecond || 0)} fps · ${rep.frameWidth || st.width}×${rep.frameHeight || st.height} · ${mbps.toFixed(1)} Mbps`;
      } else {
        const vt = cur.stream.getVideoTracks()[0]; if (!vt) return;
        const rcv = cur.peer.pc.getReceivers().find((r) => r.track === vt); if (!rcv) return;
        const rep = [...(await rcv.getStats()).values()].find((r) => r.type === 'inbound-rtp'); if (!rep) return;
        const mbps = cur.peer.prevBytes ? ((rep.bytesReceived - cur.peer.prevBytes) * 8) / 1e6 : 0; cur.peer.prevBytes = rep.bytesReceived;
        out.textContent = `${Math.round(rep.framesPerSecond || 0)} fps · ${rep.frameWidth || '?'}×${rep.frameHeight || '?'} · ${mbps.toFixed(1)} Mbps`;
      }
    } catch {}
  }, 1500);
}

/* ---------- DISCORD-LIKE YOUTUBE ACTIVITY (HOME, SEARCH, SOLO & TOGETHER) ---------- */
function openYtPanel() {
  if (!activeCall) return toast('Join a voice channel first');
  ytPanelOpen = true;
  $('#ytPanel').hidden = false;
  setStageFocus(true); setMobileTab('call');
  updateCallButtons(); renderCallUI();
  if (!ytHomeLoaded) loadYtHome();
}

function closeYtPanel(reRender = true) {
  ytPanelOpen = false;
  $('#ytPanel').hidden = true;
  if (!ytSyncMode) { $('#ytPlayerWrap').hidden = true; $('#ytPlayerFrame').src = 'about:blank'; ytSoloUrl = ''; }
  if (reRender) { updateCallButtons(); renderCallUI(); }
}

async function fetchYtVideos(endpoint) {
  const key = getYtApiKey();
  const grid = $('#ytResultsGrid'), hint = $('#ytHint');
  if (!key) {
    hint.textContent = 'Add your YouTube Data API v3 Key in Settings -> Stage & API to browse Home & Search (or paste any YouTube URL above).';
    grid.innerHTML = '';
    return;
  }
  hint.textContent = 'Loading YouTube…';
  try {
    const res = await fetch(`https://www.googleapis.com/youtube/v3/${endpoint}&key=${encodeURIComponent(key)}`);
    const data = await res.json();
    if (data.error) { hint.textContent = `YouTube API: ${data.error.message}`; return; }
    const items = data.items || [];
    hint.textContent = items.length ? '' : 'No videos found.';
    grid.innerHTML = '';
    items.forEach((it) => {
      const vid = typeof it.id === 'string' ? it.id : it.id?.videoId;
      if (!vid || !it.snippet) return;
      const card = document.createElement('button');
      card.className = 'yt-card';
      const thumb = it.snippet.thumbnails?.medium?.url || it.snippet.thumbnails?.default?.url || '';
      card.innerHTML = `<img loading="lazy" alt=""><div class="yt-card-info"><div class="yt-card-title"></div><div class="yt-card-ch"></div></div>`;
      card.querySelector('img').src = thumb;
      card.querySelector('.yt-card-title').textContent = it.snippet.title;
      card.querySelector('.yt-card-ch').textContent = it.snippet.channelTitle;
      card.onclick = () => playYtVideo(vid, it.snippet.title);
      grid.append(card);
    });
  } catch { hint.textContent = 'Failed to fetch YouTube videos.'; }
}

function loadYtHome() {
  ytHomeLoaded = true;
  fetchYtVideos('videos?part=snippet&chart=mostPopular&maxResults=16');
}

function searchYt(q) {
  const clean = q.trim();
  if (!clean) return loadYtHome();
  const parsed = parseWatchUrl(clean);
  if (parsed.mode === 'youtube') return playYtEmbedDirect(parsed.embedUrl, parsed.rawUrl);
  fetchYtVideos(`search?part=snippet&type=video&maxResults=16&q=${encodeURIComponent(clean)}`);
}

function playYtVideo(videoId, title = '') {
  const embedUrl = `https://www.youtube.com/embed/${videoId}?enablejsapi=1&autoplay=1`;
  const rawUrl = `https://www.youtube.com/watch?v=${videoId}`;
  playYtEmbedDirect(embedUrl, rawUrl, title);
}

function playYtEmbedDirect(embedUrl, rawUrl, title = '') {
  if (ytSyncMode && activeCall) {
    set(ref(db, `servers/${activeCall.serverId}/watch/${activeCall.channelId}`), {
      url: rawUrl, embedUrl, mode: 'youtube', title, playing: true, time: 0, updatedAt: Date.now(), updatedBy: me.uid, updatedByName: me.name
    });
  } else {
    ytSoloUrl = embedUrl;
    $('#ytPlayerWrap').hidden = false;
    $('#ytPlayerFrame').src = embedUrl;
    toast('Playing solo (only for you)');
  }
}

$('#ytOpenBtn').onclick = () => (ytPanelOpen ? closeYtPanel() : openYtPanel());
$('#ytCloseBtn').onclick = () => closeYtPanel();
$('#ytHomeBtn').onclick = loadYtHome;
$('#ytSearchBtn').onclick = () => searchYt($('#ytSearchIn').value);
$('#ytSearchIn').addEventListener('keydown', (e) => { if (e.key === 'Enter') { e.preventDefault(); searchYt($('#ytSearchIn').value); } });
$('#ytSyncModeBtn').onclick = () => {
  ytSyncMode = !ytSyncMode;
  $('#ytSyncModeBtn').textContent = ytSyncMode ? 'Watch Together' : 'Solo Watch';
  $('#ytSyncModeBtn').classList.toggle('accent', ytSyncMode);
  toast(ytSyncMode ? 'Watch Together mode: everyone sees what you play' : 'Solo Watch mode: only you see what you play');
};

/* ---------- WATCH TOGETHER (EXTERNAL MOVIES / MP4 / SYNC) ---------- */
function parseWatchUrl(rawUrl) {
  const u = rawUrl.trim();
  const listMatch = u.match(/[?&]list=([A-Za-z0-9_-]+)/);
  const ytMatch = u.match(/(?:youtube\.com\/watch\?v=|youtu\.be\/|youtube\.com\/shorts\/|music\.youtube\.com\/watch\?v=)([A-Za-z0-9_-]{6,})/);
  if (ytMatch || (u.includes('youtube.com/playlist') && listMatch)) {
    const embedUrl = ytMatch
      ? `https://www.youtube.com/embed/${ytMatch[1]}?enablejsapi=1&autoplay=1${listMatch ? `&list=${listMatch[1]}` : ''}`
      : `https://www.youtube.com/embed/videoseries?enablejsapi=1&autoplay=1&list=${listMatch[1]}`;
    return { mode: 'youtube', embedUrl, rawUrl: u };
  }
  if (/\.(mp4|webm|ogg|m4v)(\?.*)?$/i.test(u)) return { mode: 'media', embedUrl: u, rawUrl: u };
  return { mode: 'embed', embedUrl: u, rawUrl: u };
}

async function loadWatchTogetherUrl(rawUrl) {
  if (!activeCall) return toast('Join a voice call first');
  const parsed = parseWatchUrl(rawUrl);
  await set(ref(db, `servers/${activeCall.serverId}/watch/${activeCall.channelId}`), {
    url: parsed.rawUrl, embedUrl: parsed.embedUrl, mode: parsed.mode,
    playing: true, time: 0, updatedAt: Date.now(), updatedBy: me.uid, updatedByName: me.name
  });
  $('#watchModal').close(); setStageFocus(true); setMobileTab('call');
}

function clearWatchLocal() {
  watchState = null; $('#watchVideo').pause(); $('#watchVideo').removeAttribute('src'); $('#watchVideo').hidden = true;
  $('#watchFrame').src = 'about:blank'; $('#watchFrame').hidden = true;
  if (ytSyncMode) { $('#ytPlayerWrap').hidden = true; $('#ytPlayerFrame').src = 'about:blank'; }
  $('#watchBar').hidden = true; $('#fsWatchPlayBtn').hidden = true; updateCallButtons();
}

function applyRemoteWatchState(state) {
  if (!state || !state.url) { clearWatchLocal(); renderCallUI(); return; }
  const prevUrl = watchState?.url; watchState = state;
  $('#watchBar').hidden = false; $('#fsWatchPlayBtn').hidden = false;
  $('#watchStatus').textContent = `${state.playing ? 'Playing' : 'Paused'} · ${state.updatedByName || 'Member'}`;

  if (state.mode === 'youtube' && ytPanelOpen && ytSyncMode) {
    $('#watchFrame').hidden = true; $('#watchVideo').hidden = true;
    $('#ytPlayerWrap').hidden = false;
    if (prevUrl !== state.url) $('#ytPlayerFrame').src = state.embedUrl;
    if ($('#ytPlayerFrame').contentWindow) {
      $('#ytPlayerFrame').contentWindow.postMessage(JSON.stringify({ event: 'command', func: state.playing ? 'playVideo' : 'pauseVideo', args: [] }), '*');
    }
  } else if (state.mode === 'media') {
    closeYtPanel(false); $('#watchFrame').hidden = true;
    const wv = $('#watchVideo'); wv.hidden = false;
    if (wv.src !== state.embedUrl) wv.src = state.embedUrl;
    const targetTime = (state.time || 0) + Math.max(0, state.playing ? (Date.now() - state.updatedAt) / 1000 : 0);
    if (Math.abs(wv.currentTime - targetTime) > 1.5) wv.currentTime = targetTime;
    if (state.playing && wv.paused) wv.play().catch(() => {});
    if (!state.playing && !wv.paused) wv.pause();
  } else {
    if (state.mode !== 'youtube') closeYtPanel(false);
    $('#watchVideo').hidden = true; const wf = $('#watchFrame'); wf.hidden = false;
    if (prevUrl !== state.url) wf.src = state.embedUrl;
    if (state.mode === 'youtube' && wf.contentWindow) {
      wf.contentWindow.postMessage(JSON.stringify({ event: 'command', func: state.playing ? 'playVideo' : 'pauseVideo', args: [] }), '*');
    }
  }
  updateCallButtons(); renderCallUI();
}

async function toggleWatchPlayPause() {
  if (!activeCall || !watchState) return;
  const wv = $('#watchVideo');
  await update(ref(db, `servers/${activeCall.serverId}/watch/${activeCall.channelId}`), {
    playing: !watchState.playing, time: watchState.mode === 'media' ? wv.currentTime : (watchState.time || 0),
    updatedAt: Date.now(), updatedBy: me.uid, updatedByName: me.name
  });
}

$('#watchOpenBtn').onclick = () => { if (!activeCall) return toast('Join a voice channel first'); $('#watchModal').showModal(); };
$('#closeWatchModal').onclick = () => $('#watchModal').close();
$('#startWatchBtn').onclick = () => {
  const u = $('#watchUrlIn').value.trim();
  if (!/^https?:\/\//i.test(u)) return toast('Enter a valid https:// URL');
  loadWatchTogetherUrl(u);
};
$('#watchPlayBtn').onclick = toggleWatchPlayPause; $('#fsWatchPlayBtn').onclick = toggleWatchPlayPause;
$('#watchSyncBtn').onclick = () => applyRemoteWatchState(watchState);
$('#watchPopoutBtn').onclick = () => { if (watchState?.url) window.open(watchState.url, '_blank', 'noopener'); };
$('#watchStopBtn').onclick = () => { if (activeCall) remove(ref(db, `servers/${activeCall.serverId}/watch/${activeCall.channelId}`)); };

/* ---------- JOCKIEBOT (YOUTUBE API SEARCH + SPOTIFY + FILES + MP3) ---------- */
async function spotifyApi(path) {
  const tok = await getSpotifyToken(); if (!tok) return null;
  const res = await fetch(`https://api.spotify.com/v1${path}`, { headers: { Authorization: `Bearer ${tok}` } });
  return res.ok ? res.json() : null;
}

async function resolveBotTracks(input) {
  const u = input.trim();
  const listMatch = u.match(/[?&]list=([A-Za-z0-9_-]+)/);
  const ytMatch = u.match(/(?:youtube\.com\/watch\?v=|youtu\.be\/|youtube\.com\/shorts\/|music\.youtube\.com\/watch\?v=)([A-Za-z0-9_-]{6,})/);
  if (ytMatch || (u.includes('youtube.com/playlist') && listMatch)) {
    const embedUrl = ytMatch
      ? `https://www.youtube.com/embed/${ytMatch[1]}?enablejsapi=1&autoplay=1${listMatch ? `&list=${listMatch[1]}` : ''}`
      : `https://www.youtube.com/embed/videoseries?enablejsapi=1&autoplay=1&list=${listMatch[1]}`;
    return [{ kind: 'youtube', title: listMatch ? 'YouTube Playlist' : `YouTube (${ytMatch[1]})`, url: u, embedUrl }];
  }

  const spMatch = u.match(/open\.spotify\.com\/(?:intl-[a-z]+\/)?(track|playlist|album)\/([A-Za-z0-9]+)/);
  if (spMatch) {
    const [, type, id] = spMatch, fallbackEmbed = `https://open.spotify.com/embed/${type}/${id}?utm_source=generator&theme=0`;
    const tok = await getSpotifyToken();
    if (tok) {
      if (type === 'track') {
        const t = await spotifyApi(`/tracks/${id}`);
        if (t) return [{ kind: 'spotify-track', title: `${t.name} — ${t.artists.map((a) => a.name).join(', ')}`, spotifyUri: t.uri, embedUrl: `https://open.spotify.com/embed/track/${t.id}?utm_source=generator&theme=0` }];
      } else if (type === 'playlist') {
        const p = await spotifyApi(`/playlists/${id}/tracks?limit=50`);
        if (p?.items) return p.items.map((x) => x.track).filter((t) => t?.id).map((t) => ({ kind: 'spotify-track', title: `${t.name} — ${t.artists.map((a) => a.name).join(', ')}`, spotifyUri: t.uri, embedUrl: `https://open.spotify.com/embed/track/${t.id}?utm_source=generator&theme=0` }));
      } else if (type === 'album') {
        const al = await spotifyApi(`/albums/${id}/tracks?limit=50`);
        if (al?.items) return al.items.filter((t) => t?.id).map((t) => ({ kind: 'spotify-track', title: `${t.name} — ${t.artists.map((a) => a.name).join(', ')}`, spotifyUri: t.uri, embedUrl: `https://open.spotify.com/embed/track/${t.id}?utm_source=generator&theme=0` }));
      }
    }
    return [{ kind: 'spotify-embed', title: `Spotify ${type}`, url: u, embedUrl: fallbackEmbed }];
  }

  if (/^https?:\/\//i.test(u)) return [{ kind: 'audio', title: u.split('/').pop().split('?')[0] || 'Audio Stream', url: u, embedUrl: '' }];

  // Search YouTube first if API key is present (plays full songs for everyone without Spotify login!)
  const ytKey = getYtApiKey();
  if (ytKey) {
    try {
      const res = await fetch(`https://www.googleapis.com/youtube/v3/search?part=snippet&type=video&maxResults=1&q=${encodeURIComponent(u)}&key=${encodeURIComponent(ytKey)}`);
      const d = await res.json(), item = d.items?.[0];
      if (item?.id?.videoId) {
        return [{ kind: 'youtube', title: item.snippet.title, url: `https://www.youtube.com/watch?v=${item.id.videoId}`, embedUrl: `https://www.youtube.com/embed/${item.id.videoId}?enablejsapi=1&autoplay=1` }];
      }
    } catch {}
  }

  const search = await spotifyApi(`/search?type=track&limit=1&q=${encodeURIComponent(u)}`);
  const t = search?.tracks?.items?.[0];
  if (t) return [{ kind: 'spotify-track', title: `${t.name} — ${t.artists.map((a) => a.name).join(', ')}`, spotifyUri: t.uri, embedUrl: `https://open.spotify.com/embed/track/${t.id}?utm_source=generator&theme=0` }];
  return [];
}

function ensureBotAudioGraph() {
  if (jockie.ready || !audioCtx) return;
  const src = audioCtx.createMediaElementSource(jockie.el);
  jockie.gain = audioCtx.createGain(); jockie.gain.value = +$('#botVol').value;
  src.connect(jockie.gain); jockie.gain.connect(audioCtx.destination); jockie.gain.connect(botGain);
  jockie.ready = true;
}

function syncBotState(playingFlag = null) {
  if (!activeCall) return;
  const cur = jockie.queue[jockie.idx];
  set(ref(db, `servers/${activeCall.serverId}/bot/${activeCall.channelId}`), {
    active: jockie.active, kind: cur ? cur.kind : null, trackTitle: cur ? cur.title : '',
    spotifyUri: cur ? (cur.spotifyUri || '') : '', embedUrl: cur ? (cur.embedUrl || '') : '',
    playing: playingFlag !== null ? playingFlag : !jockie.el.paused, updatedAt: Date.now()
  });
}

async function controlSpotifySdk(play, uri = null) {
  if (!spDeviceId || !spPremium) return false;
  const tok = await getSpotifyToken(); if (!tok) return false;
  if (play && uri) {
    await fetch(`https://api.spotify.com/v1/me/player/play?device_id=${spDeviceId}`, { method: 'PUT', headers: { Authorization: `Bearer ${tok}`, 'Content-Type': 'application/json' }, body: JSON.stringify({ uris: [uri] }) });
  } else if (play) {
    await fetch(`https://api.spotify.com/v1/me/player/play?device_id=${spDeviceId}`, { method: 'PUT', headers: { Authorization: `Bearer ${tok}` } });
  } else {
    await fetch(`https://api.spotify.com/v1/me/player/pause?device_id=${spDeviceId}`, { method: 'PUT', headers: { Authorization: `Bearer ${tok}` } });
  }
  return true;
}

function renderBotPresence(b) {
  if (b && b.active) {
    const el = tileFor('__bot__', false, true);
    el.querySelector('.nm').textContent = `JockieBot${b.trackTitle ? ' · ' + b.trackTitle : ''}`;
    el.querySelector('.av-circle').textContent = '♪';
    if (b.kind === 'spotify-track' && spDeviceId && spPremium) {
      $('#botEmbedWrap').hidden = true; $('#botEmbedFrame').src = 'about:blank'; lastBotEmbedUrl = '';
      if (b.spotifyUri && (b.spotifyUri !== lastSyncedSpUri || b.playing !== lastSyncedSpPlay)) {
        const uriChanged = b.spotifyUri !== lastSyncedSpUri; lastSyncedSpUri = b.spotifyUri; lastSyncedSpPlay = b.playing;
        controlSpotifySdk(b.playing, uriChanged ? b.spotifyUri : null);
      }
      $('#botNowPlaying').textContent = `${b.playing ? 'Playing' : 'Paused'}: ${b.trackTitle}`;
    } else if (b.kind === 'youtube' || b.kind === 'spotify-embed' || b.kind === 'spotify-track') {
      $('#botEmbedWrap').hidden = false;
      if (b.embedUrl && lastBotEmbedUrl !== b.embedUrl) { lastBotEmbedUrl = b.embedUrl; $('#botEmbedFrame').src = b.embedUrl; }
      if (b.kind === 'youtube' && $('#botEmbedFrame').contentWindow) {
        $('#botEmbedFrame').contentWindow.postMessage(JSON.stringify({ event: 'command', func: b.playing ? 'playVideo' : 'pauseVideo', args: [] }), '*');
      }
      $('#botNowPlaying').textContent = `${b.playing ? 'Playing' : 'Paused'}: ${b.trackTitle}`;
    } else { lastBotEmbedUrl = ''; $('#botEmbedWrap').hidden = true; $('#botEmbedFrame').src = 'about:blank'; }
  } else {
    lastBotEmbedUrl = ''; lastSyncedSpUri = ''; lastSyncedSpPlay = null;
    if (spPlayer && spDeviceId) controlSpotifySdk(false).catch(() => {});
    $('#botEmbedWrap').hidden = true; $('#botEmbedFrame').src = 'about:blank';
    if (tiles.has('__bot__')) { tiles.get('__bot__').remove(); tiles.delete('__bot__'); }
  }
  updateCallButtons();
}

function renderBotQueue() {
  const list = $('#botQueueList'); list.innerHTML = '';
  jockie.queue.forEach((t, i) => {
    const row = document.createElement('div'); row.className = 'item-row';
    row.innerHTML = `<span style="font-size:13px">${i === jockie.idx ? '▶ ' : ''}${i + 1}. </span>`;
    row.querySelector('span').append(document.createTextNode(t.title));
    const playB = document.createElement('button'); playB.className = 'btn sm'; playB.textContent = 'Play';
    playB.onclick = () => playBotTrack(i); row.append(playB); list.append(row);
  });
  const cur = jockie.queue[jockie.idx];
  if (cur && cur.kind === 'audio') $('#botNowPlaying').textContent = `${jockie.el.paused ? 'Paused' : 'Playing'}: ${cur.title}`;
  else if (!cur) $('#botNowPlaying').textContent = 'Idle';
  updateCallButtons();
}

function queueBotTrack(track) { jockie.queue.push(track); renderBotQueue(); if (jockie.idx === -1) playBotTrack(0); }

async function playBotTrack(i) {
  if (!activeCall) return toast('Join a voice channel first');
  const track = jockie.queue[i]; if (!track) return;
  await ensureAudioGraph(); jockie.active = true; jockie.idx = i;
  if (track.kind === 'audio') {
    ensureBotAudioGraph();
    if (spPlayer && spDeviceId) controlSpotifySdk(false).catch(() => {});
    $('#botEmbedWrap').hidden = true; jockie.el.src = track.url;
    try { await jockie.el.play(); } catch { toast('Audio blocked by CORS'); }
    syncBotState(true);
  } else if (track.kind === 'spotify-track' && spDeviceId && spPremium) {
    jockie.el.pause(); jockie.el.removeAttribute('src');
    lastSyncedSpUri = track.spotifyUri; lastSyncedSpPlay = true;
    await controlSpotifySdk(true, track.spotifyUri); syncBotState(true);
  } else {
    jockie.el.pause(); jockie.el.removeAttribute('src');
    $('#botEmbedWrap').hidden = false; lastBotEmbedUrl = track.embedUrl; $('#botEmbedFrame').src = track.embedUrl;
    jockie.ytPlaying = true; syncBotState(true);
  }
  renderBotQueue();
}

function pauseBotPlayback() {
  const cur = jockie.queue[jockie.idx]; if (!cur) return;
  if (cur.kind === 'audio') { jockie.el.pause(); syncBotState(false); }
  else if (cur.kind === 'spotify-track' && spDeviceId && spPremium) { lastSyncedSpPlay = false; controlSpotifySdk(false); syncBotState(false); }
  else if (cur.kind === 'youtube') { jockie.ytPlaying = false; syncBotState(false); }
}

function toggleBotPlay() {
  if (!jockie.queue.length) return toast('Search a song or load files first');
  if (jockie.idx < 0) return playBotTrack(0);
  const cur = jockie.queue[jockie.idx];
  if (cur.kind === 'audio') { jockie.el.paused ? jockie.el.play() : jockie.el.pause(); syncBotState(!jockie.el.paused); }
  else if (cur.kind === 'spotify-track' && spDeviceId && spPremium) { const next = !lastSyncedSpPlay; lastSyncedSpPlay = next; controlSpotifySdk(next); syncBotState(next); }
  else if (cur.kind === 'youtube') { jockie.ytPlaying = !jockie.ytPlaying; syncBotState(jockie.ytPlaying); }
  else toast('Use Play inside the Spotify player, or Share Music Tab.');
  renderBotQueue();
}

function skipBotTrack() { if (jockie.queue.length) playBotTrack((jockie.idx + 1) % jockie.queue.length); }

function stopBotPlayback() {
  jockie.el.pause(); jockie.el.removeAttribute('src');
  if (spPlayer && spDeviceId) controlSpotifySdk(false).catch(() => {});
  jockie.active = false; jockie.idx = -1; lastBotEmbedUrl = ''; lastSyncedSpUri = ''; lastSyncedSpPlay = null;
  $('#botEmbedWrap').hidden = true; $('#botEmbedFrame').src = 'about:blank';
  renderBotQueue(); syncBotState(false);
}

jockie.el.onended = skipBotTrack;
$('#botJoinVoiceBtn').onclick = async () => { if (!activeCall) return toast('Join a voice channel first'); await ensureAudioGraph(); jockie.active = true; syncBotState(false); toast('JockieBot added to voice'); };
$('#botAddFilesBtn').onclick = () => $('#botFilesInput').click();
$('#botFilesInput').onchange = (e) => { [...e.target.files].forEach((f) => queueBotTrack({ kind: 'audio', title: f.name.replace(/\.[^.]+$/, ''), url: URL.createObjectURL(f), embedUrl: '' })); e.target.value = ''; };

async function submitBotSearchOrUrl() {
  const raw = $('#botUrlInput').value.trim(); if (!raw) return;
  const tracks = await resolveBotTracks(raw);
  if (!tracks.length) return toast('Add YouTube API key in Settings, connect Spotify, or paste a URL');
  tracks.forEach(queueBotTrack); $('#botUrlInput').value = '';
  toast(tracks.length > 1 ? `Queued ${tracks.length} tracks` : `Queued: ${tracks[0].title}`);
}
$('#botAddUrlBtn').onclick = submitBotSearchOrUrl;
$('#botUrlInput').addEventListener('keydown', (e) => { if (e.key === 'Enter') { e.preventDefault(); submitBotSearchOrUrl(); } });
$('#botShareTabBtn').onclick = () => startScreen();
$('#botPlayBtn').onclick = toggleBotPlay; $('#botSkipBtn').onclick = skipBotTrack; $('#botStopBtn').onclick = stopBotPlayback;
$('#botVol').oninput = (e) => { if (jockie.gain) jockie.gain.value = +e.target.value; if (spPlayer) spPlayer.setVolume(+e.target.value).catch(() => {}); };
$('#musicBtn').onclick = () => { $('#navBotsBtn').click(); setMobileTab('main'); };

/* ---------- CALL CONTROLS & MOBILE TABS ---------- */
$('#micBtn').onclick = toggleMic; $('#camBtn').onclick = toggleCam;
$('#shareBtn').onclick = () => (screenStream ? stopScreen() : startScreen());
$('#switchBtn').onclick = switchSource;
['#fps', '#res', '#bitrate', '#codec', '#degrade'].forEach((id) => { $(id).onchange = applyScreenParams; });
$('#smoothing').onchange = applyAllReceiverSmoothing;

function setMobileTab(tab) {
  document.body.dataset.mob = tab;
  $$('#mobileNav button').forEach((b) => b.classList.toggle('active', b.dataset.mobTab === tab));
  if (tab === 'call' && activeCall) setStageFocus(true);
}
$$('#mobileNav button').forEach((b) => { b.onclick = () => setMobileTab(b.dataset.mobTab); });

window.addEventListener('beforeunload', () => {
  if (activeCall && me) remove(ref(db, `servers/${activeCall.serverId}/voice/${activeCall.channelId}/peers/${me.uid}`));
});
