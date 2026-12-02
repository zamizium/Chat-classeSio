// Chat de classe en local — aucune dépendance, juste Node.js
// Lancer : node server.js
const http = require('http');
const fs = require('fs');
const os = require('os');
const path = require('path');
const crypto = require('crypto');

const PORT = process.env.PORT || 3000;
const MAX_HISTORY = 100;
const MAX_BODY = 700000;               // taille max d'une requête JSON
const MAX_IMAGE = 500000;              // taille max d'une image (base64)
const MAX_FILE = 10 * 1024 * 1024;     // taille max d'un PDF / MP3 : 10 Mo
const MAX_TOTAL = 100 * 1024 * 1024;   // mémoire max pour tous les fichiers : 100 Mo
const IMAGE_RE = /^data:image\/jpeg;base64,[A-Za-z0-9+/=]+$/;
const MAX_BG = 500000;                 // taille max d'une image de fond (base64)
const PRESET_IDS = ['gris', 'rose', 'menthe', 'jaune', 'violet-clair', 'nuit', 'violet', 'soleil', 'ocean', 'profondeur'];
const ADMIN_CODE = process.env.ADMIN_CODE || ''; // facultatif : protège le bouton « vider le chat »

const history = [];
const owners = new Map();   // id du message -> clé secrète de l'auteur (jamais envoyée aux clients)
const files = new Map();    // id du fichier -> { buf, name, kind, size }
const clients = new Set();
const lastSend = new Map(); // anti-spam par IP
let nextId = 1;
let video = null;      // vidéo regardée ensemble : { id, playing, position, at, by } ou null
let background = null; // fond d'écran commun à tout le monde : null, { type: 'preset', id } ou { type: 'image', value }
let fileBytes = 0;

// ---------- Messages privés ----------
// Un message privé n'est JAMAIS diffusé à tout le monde : le serveur l'écrit seulement aux pages
// de l'expéditeur et du destinataire. L'expéditeur est déduit de la page (sid), pas du corps de la requête.
const MAX_DM_HISTORY = 100;   // messages gardés par conversation
const MAX_DM_CONVS = 500;     // conversations gardées en mémoire (les plus anciennes sautent)
const identities = new Map(); // cid -> { key, name } : la clé secrète est liée au 1er navigateur qui utilise ce cid (anti-usurpation)
const users = new Map();      // sid (page connectée) -> cid
const dms = new Map();        // "cidA|cidB" -> [messages privés]
let nextDmId = 1;

const convKey = (a, b) => [a, b].sort().join('|');
const nameOfCid = (cid) => (identities.get(cid) || {}).name || 'Anonyme';
function onlineList() {
  const seen = new Set();
  for (const cid of users.values()) seen.add(cid);
  return [...seen].map((cid) => ({ cid, name: nameOfCid(cid) }));
}
function dmHistoryFor(cid) {
  const out = [];
  for (const [k, msgs] of dms) if (k.split('|').includes(cid)) out.push(...msgs);
  return out.sort((a, b) => a.id - b.id);
}

function broadcast(event, data) {
  const payload = 'event: ' + event + '\ndata: ' + JSON.stringify(data) + '\n\n';
  for (const res of clients) res.write(payload);
}

// ---------- Vidéo regardée ensemble (YouTube) ----------
function parseYouTubeId(input) {
  const text = String(input || '').trim().slice(0, 300);
  if (/^[A-Za-z0-9_-]{11}$/.test(text)) return text;
  let u;
  try {
    u = new URL(/^https?:\/\//i.test(text) ? text : 'https://' + text);
  } catch {
    return null;
  }
  const host = u.hostname.replace(/^(www|m|music)\./, '');
  let id = null;
  if (host === 'youtu.be') {
    id = u.pathname.slice(1).split('/')[0];
  } else if (host === 'youtube.com' || host === 'youtube-nocookie.com') {
    if (u.pathname === '/watch') id = u.searchParams.get('v');
    else {
      const m = /^\/(embed|shorts|live|v)\/([^/?#]+)/.exec(u.pathname);
      if (m) id = m[2];
    }
  }
  return id && /^[A-Za-z0-9_-]{11}$/.test(id) ? id : null;
}

// état actuel, avec la position réelle calculée à l'instant présent
function videoSnapshot() {
  if (!video) return null;
  const position = video.playing ? video.position + (Date.now() - video.at) / 1000 : video.position;
  return { id: video.id, playing: video.playing, position: Math.max(0, position), by: video.by };
}

// ---------- Jeux 1 contre 1 (le serveur arbitre tout : impossible de tricher) ----------
const GAME_TYPES = ['morpion', 'puissance4', 'pong'];
const MAX_GAMES = 40;
const games = new Map();      // id -> partie
const sseBySid = new Map();   // identifiant de page -> connexion SSE (pour écrire aux joueurs et spectateurs)
let nextGameId = 1;
const PONG = { W: 800, H: 500, PH: 90, PW: 12, MARGIN: 24, R: 8, WIN: 7, V0: 380, VMAX: 780 };
const LINES = [[0, 1, 2], [3, 4, 5], [6, 7, 8], [0, 3, 6], [1, 4, 7], [2, 5, 8], [0, 4, 8], [2, 4, 6]];

function newGame(type, player) {
  const now = Date.now();
  return {
    id: nextGameId++, type, status: 'waiting', players: [player], turn: 0, winner: null, reason: '',
    winCells: [], board: type === 'morpion' ? Array(9).fill(0) : type === 'puissance4' ? Array(42).fill(0) : [],
    pong: null, createdAt: now, lastActivity: now, finishedAt: 0, watchers: new Map(), // sid -> { seat } (-1 = spectateur)
  };
}

const isActive = (g) => g.status !== 'finished';
const countSpectators = (g) => [...g.watchers.values()].filter((w) => w.seat < 0).length;
const lobbyView = (g) => ({ id: g.id, type: g.type, status: g.status, players: g.players.map((p) => ({ name: p.name, cid: p.cid })), spectators: countSpectators(g) });
const lobbyList = () => [...games.values()].filter(isActive).map(lobbyView);
const findActiveByKey = (key) => [...games.values()].find((g) => isActive(g) && g.players.some((p) => p.key === key));

function publicGame(g) {
  return {
    id: g.id, type: g.type, status: g.status, players: g.players.map((p) => ({ name: p.name, cid: p.cid })),
    turn: g.turn, winner: g.winner, reason: g.reason, winCells: g.winCells, board: g.board,
    spectators: countSpectators(g), score: g.pong ? g.pong.score : null,
  };
}

function writeSid(sid, event, data) {
  const res = sseBySid.get(sid);
  if (res) res.write('event: ' + event + '\ndata: ' + JSON.stringify(data) + '\n\n');
}
function sendToGame(g, event, data) {
  for (const sid of g.watchers.keys()) writeSid(sid, event, data);
}
const pushGame = (g) => sendToGame(g, 'game', publicGame(g));
const broadcastLobby = () => broadcast('games', lobbyList());
const broadcastUsers = () => broadcast('users', onlineList());

function closeGame(g) { // table supprimée : on prévient ceux qui la regardaient
  sendToGame(g, 'game', { id: g.id, closed: true });
  games.delete(g.id);
}

function finishGame(g, winner, reason) {
  g.status = 'finished';
  g.winner = winner;
  g.reason = reason || '';
  g.finishedAt = Date.now();
  pushGame(g);
  broadcastLobby();
}

function startGame(g) {
  g.status = 'playing';
  g.turn = Math.floor(Math.random() * 2);
  g.lastActivity = Date.now();
  if (g.type === 'pong') {
    g.pong = {
      paddles: [PONG.H / 2, PONG.H / 2], ball: { x: PONG.W / 2, y: PONG.H / 2, vx: 0, vy: 0 },
      score: [0, 0], pause: 1.5, serveTo: Math.floor(Math.random() * 2), speed: PONG.V0,
    };
  }
}

function checkMorpion(board) {
  return LINES.find(([a, b, c]) => board[a] && board[a] === board[b] && board[a] === board[c]) || null;
}
function checkP4(board, row, col) {
  const v = board[row * 7 + col];
  for (const [dr, dc] of [[0, 1], [1, 0], [1, 1], [1, -1]]) {
    const cells = [row * 7 + col];
    for (const sign of [1, -1]) {
      let r = row + dr * sign, c = col + dc * sign;
      while (r >= 0 && r < 6 && c >= 0 && c < 7 && board[r * 7 + c] === v) {
        cells.push(r * 7 + c);
        r += dr * sign;
        c += dc * sign;
      }
    }
    if (cells.length >= 4) return cells;
  }
  return null;
}

function pongBounce(s, seat) {
  const B = s.ball;
  const rel = Math.max(-1, Math.min(1, (B.y - s.paddles[seat]) / (PONG.PH / 2 + PONG.R)));
  s.speed = Math.min(PONG.VMAX, s.speed + 28);
  B.vx = Math.cos(rel) * s.speed * (seat === 0 ? 1 : -1);
  B.vy = Math.sin(rel) * s.speed;
  B.x = seat === 0 ? PONG.MARGIN + PONG.PW + PONG.R : PONG.W - PONG.MARGIN - PONG.PW - PONG.R;
}

function pongTick(g, dt) {
  const s = g.pong, B = s.ball;
  if (s.pause > 0) {
    s.pause -= dt;
    if (s.pause <= 0) { // service
      s.pause = 0;
      const ang = (Math.random() - 0.5) * 0.8;
      s.speed = PONG.V0;
      B.vx = Math.cos(ang) * s.speed * (s.serveTo === 1 ? 1 : -1);
      B.vy = Math.sin(ang) * s.speed;
    }
    return;
  }
  B.x += B.vx * dt;
  B.y += B.vy * dt;
  if (B.y < PONG.R) { B.y = PONG.R; B.vy = Math.abs(B.vy); }
  if (B.y > PONG.H - PONG.R) { B.y = PONG.H - PONG.R; B.vy = -Math.abs(B.vy); }

  const leftEdge = PONG.MARGIN + PONG.PW, rightEdge = PONG.W - PONG.MARGIN - PONG.PW;
  const reach = PONG.PH / 2 + PONG.R;
  if (B.vx < 0 && B.x - PONG.R <= leftEdge && B.x + PONG.R >= PONG.MARGIN && Math.abs(B.y - s.paddles[0]) <= reach) pongBounce(s, 0);
  else if (B.vx > 0 && B.x + PONG.R >= rightEdge && B.x - PONG.R <= PONG.W - PONG.MARGIN && Math.abs(B.y - s.paddles[1]) <= reach) pongBounce(s, 1);

  const scorer = B.x < -PONG.R * 2 ? 1 : B.x > PONG.W + PONG.R * 2 ? 0 : -1;
  if (scorer >= 0) {
    s.score[scorer]++;
    s.serveTo = 1 - scorer; // la balle part vers celui qui vient de perdre le point
    B.x = PONG.W / 2; B.y = PONG.H / 2; B.vx = 0; B.vy = 0;
    s.pause = 1.2;
    if (s.score[scorer] >= PONG.WIN) finishGame(g, scorer, '');
    else pushGame(g);
  }
}

let lastTick = Date.now();
setInterval(() => {
  const now = Date.now();
  const dt = Math.min(0.1, (now - lastTick) / 1000);
  lastTick = now;
  for (const g of games.values()) {
    if (g.type !== 'pong' || g.status !== 'playing') continue;
    pongTick(g, dt);
    if (g.status !== 'playing') continue;
    const s = g.pong, r = (n) => Math.round(n * 10) / 10;
    sendToGame(g, 'pong', { id: g.id, p: s.paddles.map(r), b: [r(s.ball.x), r(s.ball.y), r(s.ball.vx), r(s.ball.vy)], s: s.score, z: r(s.pause) });
  }
}, 33);

// nettoyage : tables abandonnées, joueurs déconnectés, parties finies
setInterval(() => {
  const now = Date.now();
  let changed = false;
  for (const g of [...games.values()]) {
    const gone = g.players.map((p) => !!p.offlineAt && now - p.offlineAt > 30000);
    if (g.status === 'waiting' && (gone[0] || now - g.createdAt > 600000)) { closeGame(g); changed = true; }
    else if (g.status === 'playing') {
      if (gone[0] || gone[1]) finishGame(g, gone[0] ? 1 : 0, 'déconnexion');
      else if (now - g.lastActivity > (g.type === 'pong' ? 60000 : 300000)) finishGame(g, null, 'inactivité');
    } else if (g.status === 'finished' && (now - g.finishedAt > 120000 || (g.watchers.size === 0 && now - g.finishedAt > 10000))) {
      games.delete(g.id);
    }
  }
  if (changed) broadcastLobby();
}, 5000);

// une page se déconnecte : on la retire des parties qu'elle regardait
function forgetSid(sid, res) {
  if (sseBySid.get(sid) !== res) return;
  sseBySid.delete(sid);
  if (users.delete(sid)) broadcastUsers();
  let changed = false;
  for (const g of games.values()) {
    const w = g.watchers.get(sid);
    if (!w) continue;
    g.watchers.delete(sid);
    changed = true;
    if (w.seat >= 0 && ![...g.watchers.values()].some((x) => x.seat === w.seat)) g.players[w.seat].offlineAt = Date.now();
  }
  if (changed) broadcastLobby();
}

// actions des joueurs : create, join, open, close, leave, move
function handleGame(action, data, who, sid) {
  const game = games.get(Number(data.id));
  const seatOf = (g) => g.players.findIndex((p) => p.key === who.key);

  if (action === 'create') {
    if (!GAME_TYPES.includes(String(data.type))) return { code: 400 };
    const already = findActiveByKey(who.key);
    if (already) return { code: 409, body: { id: already.id } };
    if (games.size >= MAX_GAMES) return { code: 429 };
    const g = newGame(String(data.type), { ...who, offlineAt: 0 });
    games.set(g.id, g);
    if (sid) g.watchers.set(sid, { seat: 0 });
    pushGame(g);
    broadcastLobby();
    return { code: 200, body: { id: g.id, seat: 0 } };
  }

  if (!game) return { code: 404 };

  if (action === 'join') {
    if (game.status !== 'waiting' || game.players.length !== 1 || game.players[0].key === who.key) return { code: 409 };
    const already = findActiveByKey(who.key);
    if (already) return { code: 409, body: { id: already.id } };
    game.players.push({ ...who, offlineAt: 0 });
    startGame(game);
    if (sid) game.watchers.set(sid, { seat: 1 });
    pushGame(game);
    broadcastLobby();
    return { code: 200, body: { id: game.id, seat: 1 } };
  }

  if (action === 'open') {
    const seat = seatOf(game);
    if (seat >= 0) game.players[seat].offlineAt = 0;
    if (sid) {
      game.watchers.set(sid, { seat });
      writeSid(sid, 'game', publicGame(game));
    }
    if (seat < 0) { pushGame(game); broadcastLobby(); } // un spectateur de plus
    return { code: 200, body: { id: game.id, seat } };
  }

  if (action === 'close') {
    if (sid && game.watchers.delete(sid)) { pushGame(game); broadcastLobby(); }
    return { code: 204 };
  }

  if (action === 'leave') {
    const seat = seatOf(game);
    if (seat < 0 || game.status === 'finished') {
      if (sid) game.watchers.delete(sid);
      if (game.status === 'finished' && sid) pushGame(game);
      broadcastLobby();
      return { code: 204 };
    }
    if (game.status === 'waiting') { closeGame(game); broadcastLobby(); }
    else finishGame(game, 1 - seat, 'forfait');
    return { code: 204 };
  }

  if (action === 'move') {
    const seat = seatOf(game);
    if (seat < 0 || game.status !== 'playing') return { code: 409 };
    game.lastActivity = Date.now();

    if (game.type === 'pong') {
      const y = Number(data.y);
      if (!Number.isFinite(y)) return { code: 400 };
      game.pong.paddles[seat] = Math.max(PONG.PH / 2, Math.min(PONG.H - PONG.PH / 2, y));
      return { code: 204 };
    }

    if (game.turn !== seat) return { code: 409 }; // pas ton tour
    let placed = -1;
    if (game.type === 'morpion') {
      const cell = Number(data.cell);
      if (!Number.isInteger(cell) || cell < 0 || cell > 8 || game.board[cell]) return { code: 400 };
      game.board[cell] = seat + 1;
      const line = checkMorpion(game.board);
      if (line) { game.winCells = line; return finishAfterMove(game, seat); }
    } else {
      const col = Number(data.col);
      if (!Number.isInteger(col) || col < 0 || col > 6) return { code: 400 };
      let row = 5;
      while (row >= 0 && game.board[row * 7 + col]) row--;
      if (row < 0) return { code: 400 }; // colonne pleine
      game.board[row * 7 + col] = seat + 1;
      placed = row * 7 + col;
      const cells = checkP4(game.board, row, col);
      if (cells) { game.winCells = cells; return finishAfterMove(game, seat); }
    }
    if (game.board.every((v) => v)) { finishGame(game, 'draw', ''); return { code: 204 }; }
    game.turn = 1 - seat;
    pushGame(game);
    return { code: 204 };
  }

  return { code: 400 };
}

function finishAfterMove(g, seat) {
  finishGame(g, seat, '');
  return { code: 204 };
}

// ---------- Fichiers ----------
function detectKind(buf) {
  if (buf.length >= 5 && buf.subarray(0, 5).toString('latin1') === '%PDF-') return 'pdf';
  if (buf.length >= 3 && buf.subarray(0, 3).toString('latin1') === 'ID3') return 'mp3';
  if (buf.length >= 2 && buf[0] === 0xff && (buf[1] & 0xe0) === 0xe0) return 'mp3';
  return null; // on se fie au contenu du fichier, pas à son extension
}

function cleanName(raw, kind) {
  const ext = '.' + kind;
  let name = String(raw || '').replace(/[\u0000-\u001f\\/:*?"<>|]/g, '').trim().slice(0, 60);
  if (!name.toLowerCase().endsWith(ext)) name = (name.slice(0, 60 - ext.length) || 'fichier') + ext;
  return name;
}

function removeFile(fid) {
  const f = files.get(fid);
  if (!f) return;
  fileBytes -= f.size;
  files.delete(fid);
}

// supprime un fichier devenu inutile et prévient les clients (le message reste, marqué « expiré »)
function dropFile(fid) {
  removeFile(fid);
  const msg = history.find((m) => m.file && m.file.id === fid);
  if (msg) msg.file.gone = true;
  broadcast('filegone', { id: fid });
}

function storeFile(buf, name, kind) {
  const fid = crypto.randomBytes(12).toString('hex');
  files.set(fid, { buf, name, kind, size: buf.length });
  fileBytes += buf.length;
  // trop de fichiers en mémoire : on supprime les plus anciens
  while (fileBytes > MAX_TOTAL) {
    const oldest = files.keys().next().value;
    if (oldest === undefined || oldest === fid) break;
    dropFile(oldest);
  }
  return { id: fid, name, kind, size: buf.length };
}

function sendFile(req, res, fid) {
  const f = files.get(fid);
  if (!f) { res.writeHead(404); return res.end('Fichier expiré ou introuvable'); }
  const ascii = f.name.replace(/[^A-Za-z0-9._-]/g, '_');
  const headers = {
    'Content-Type': f.kind === 'pdf' ? 'application/pdf' : 'audio/mpeg',
    'Content-Disposition': 'inline; filename="' + ascii + '"; filename*=UTF-8\'\'' + encodeURIComponent(f.name),
    'X-Content-Type-Options': 'nosniff',
    'Accept-Ranges': 'bytes',
    'Cache-Control': 'private, max-age=3600',
  };
  // lecture partielle (nécessaire pour avancer dans un MP3)
  const range = /^bytes=(\d*)-(\d*)$/.exec(req.headers.range || '');
  if (range && (range[1] || range[2])) {
    let start, end;
    if (range[1] === '') {
      start = Math.max(0, f.size - Number(range[2]));
      end = f.size - 1;
    } else {
      start = Number(range[1]);
      end = range[2] === '' ? f.size - 1 : Math.min(Number(range[2]), f.size - 1);
    }
    if (start > end || start >= f.size) {
      res.writeHead(416, { 'Content-Range': 'bytes */' + f.size });
      return res.end();
    }
    res.writeHead(206, { ...headers, 'Content-Range': 'bytes ' + start + '-' + end + '/' + f.size, 'Content-Length': end - start + 1 });
    return res.end(f.buf.subarray(start, end + 1));
  }
  res.writeHead(200, { ...headers, 'Content-Length': f.size });
  res.end(f.buf);
}

// ---------- Messages ----------
function postMessage({ name, text, image, file, replyToId, cid, key }) {
  // réponse à un message : on copie un extrait côté serveur (impossible à falsifier)
  let replyTo = null;
  const target = history.find((m) => m.id === Number(replyToId));
  if (target) {
    replyTo = {
      id: target.id,
      name: target.name,
      text: target.text.slice(0, 80),
      image: !!target.image,
      file: target.file ? target.file.name : '',
    };
  }

  const msg = { id: nextId++, name, text, image, file, replyTo, cid, ts: Date.now() };
  history.push(msg);
  owners.set(msg.id, key);
  if (history.length > MAX_HISTORY) {
    const old = history.shift();
    owners.delete(old.id);
    if (old.file) removeFile(old.file.id);
  }
  broadcast('msg', msg);
}

function cleanAuthor(data) {
  return {
    name: String(data.name || 'Anonyme').trim().slice(0, 20) || 'Anonyme',
    text: String(data.text || '').trim().slice(0, 500),
    cid: String(data.cid || '').slice(0, 40),
    key: String(data.key || '').slice(0, 64),
  };
}

// derrière Render, l'IP du visiteur est dans X-Forwarded-For (sinon tout le monde aurait la même)
function clientIp(req) {
  const forwarded = String(req.headers['x-forwarded-for'] || '').split(',')[0].trim();
  return forwarded || req.socket.remoteAddress;
}

function tooFast(req, kind = 'msg', gap = 400) {
  const id = clientIp(req) + kind; // chaque action a son propre délai
  const now = Date.now();
  const fast = now - (lastSend.get(id) || 0) < gap;
  lastSend.set(id, now);
  return fast;
}

// lit le corps JSON d'une requête (avec limite de taille)
function readJson(req, res, callback) {
  let body = '';
  let tooBig = false;
  req.on('data', (chunk) => {
    if (tooBig) return;
    body += chunk;
    if (body.length > MAX_BODY) { tooBig = true; body = ''; }
  });
  req.on('end', () => {
    if (tooBig) { res.writeHead(413); return res.end(); }
    try {
      callback(JSON.parse(body));
    } catch {
      res.writeHead(400);
      res.end();
    }
  });
}

const server = http.createServer((req, res) => {
  const url = req.url.split('?')[0];

  if (req.method === 'GET' && url === '/') {
    fs.readFile(path.join(__dirname, 'index.html'), (err, html) => {
      if (err) { res.writeHead(500); return res.end('index.html introuvable'); }
      res.writeHead(200, { 'Content-Type': 'text/html; charset=utf-8' });
      res.end(html);
    });
    return;
  }

  const fileMatch = req.method === 'GET' && /^\/files\/([a-f0-9]{24})$/.exec(url);
  if (fileMatch) return sendFile(req, res, fileMatch[1]);

  if (req.method === 'GET' && url === '/events') {
    res.writeHead(200, {
      'Content-Type': 'text/event-stream',
      'Cache-Control': 'no-cache',
      Connection: 'keep-alive',
    });
    res.write('retry: 2000\n\n');
    const sidParam = new URL(req.url, 'http://x').searchParams.get('sid') || '';
    const sid = /^[a-z0-9]{6,32}$/.test(sidParam) ? sidParam : '';
    if (sid) sseBySid.set(sid, res);
    clients.add(res);
    res.write('event: history\ndata: ' + JSON.stringify(history) + '\n\n');
    res.write('event: bg\ndata: ' + JSON.stringify(background) + '\n\n');
    res.write('event: video\ndata: ' + JSON.stringify(videoSnapshot()) + '\n\n');
    res.write('event: games\ndata: ' + JSON.stringify(lobbyList()) + '\n\n');
    res.write('event: users\ndata: ' + JSON.stringify(onlineList()) + '\n\n');
    broadcast('count', clients.size);
    req.on('close', () => {
      clients.delete(res);
      if (sid) forgetSid(sid, res);
      broadcast('count', clients.size);
    });
    return;
  }

  if (req.method === 'POST' && url === '/send') {
    readJson(req, res, (data) => {
      if (tooFast(req)) { res.writeHead(429); return res.end(); }
      const author = cleanAuthor(data);

      // image facultative : uniquement du JPEG en base64, taille limitée
      let image = '';
      if (data.image) {
        const img = String(data.image);
        if (img.length > MAX_IMAGE || !IMAGE_RE.test(img)) { res.writeHead(400); return res.end(); }
        image = img;
      }
      if (!author.text && !image) { res.writeHead(400); return res.end(); }

      postMessage({ ...author, image, file: null, replyToId: data.replyTo });
      res.writeHead(204);
      res.end();
    });
    return;
  }

  // envoi d'un PDF ou MP3 : le fichier arrive tel quel dans le corps, les infos dans l'en-tête X-Meta
  if (req.method === 'POST' && url === '/upload') {
    const refuse = (code) => {
      res.writeHead(code, { Connection: 'close' });
      res.end();
    };
    if (Number(req.headers['content-length'] || 0) > MAX_FILE) return refuse(413);

    let meta;
    try {
      meta = JSON.parse(decodeURIComponent(String(req.headers['x-meta'] || '')));
    } catch {
      return refuse(400);
    }
    if (tooFast(req)) return refuse(429);

    const chunks = [];
    let size = 0;
    let tooBig = false;
    req.on('data', (chunk) => {
      if (tooBig) return;
      size += chunk.length;
      if (size > MAX_FILE) { tooBig = true; chunks.length = 0; return; }
      chunks.push(chunk);
    });
    req.on('end', () => {
      if (tooBig) return refuse(413);
      const buf = Buffer.concat(chunks);
      const kind = detectKind(buf);
      if (!kind) return refuse(415);

      const author = cleanAuthor(meta);
      const file = storeFile(buf, cleanName(meta.fileName, kind), kind);
      postMessage({ ...author, image: '', file, replyToId: meta.replyTo });
      res.writeHead(204);
      res.end();
    });
    return;
  }

  if (req.method === 'POST' && url === '/delete') {
    readJson(req, res, (data) => {
      const id = Number(data.id);
      const key = String(data.key || '');
      const index = history.findIndex((m) => m.id === id);
      if (index === -1) { res.writeHead(404); return res.end(); }
      if (!key || owners.get(id) !== key) { res.writeHead(403); return res.end(); } // pas ton message

      const [gone] = history.splice(index, 1);
      owners.delete(id);
      if (gone.file) removeFile(gone.file.id);
      // les réponses à ce message n'affichent plus son contenu
      for (const m of history) {
        if (m.replyTo && m.replyTo.id === id) m.replyTo = { id, deleted: true };
      }
      broadcast('del', { id });
      res.writeHead(204);
      res.end();
    });
    return;
  }

  // une page se présente (pseudo + identité) : elle apparaît dans la liste « en ligne » et peut recevoir des messages privés
  if (req.method === 'POST' && url === '/hello') {
    readJson(req, res, (data) => {
      if (tooFast(req, 'hello', 150)) { res.writeHead(429); return res.end(); }
      const sid = String(data.sid || '');
      const cid = String(data.cid || '');
      const key = String(data.key || '');
      if (!/^[a-z0-9]{6,32}$/.test(sid) || !sseBySid.has(sid)) { res.writeHead(400); return res.end(); }
      if (!/^[a-z0-9]{6,40}$/.test(cid) || !/^[a-z0-9]{8,64}$/.test(key)) { res.writeHead(400); return res.end(); }
      const known = identities.get(cid);
      if (known && known.key !== key) { res.writeHead(403); return res.end(); } // quelqu'un d'autre utilise déjà ce cid
      const name = String(data.name || 'Anonyme').trim().slice(0, 20) || 'Anonyme';
      identities.set(cid, { key, name });
      users.set(sid, cid);
      broadcastUsers();
      if (data.sync) writeSid(sid, 'dmhistory', dmHistoryFor(cid)); // à la connexion : on renvoie ses conversations
      res.writeHead(204);
      res.end();
    });
    return;
  }

  // message privé : envoyé uniquement à l'expéditeur et au destinataire
  if (req.method === 'POST' && url === '/dm') {
    readJson(req, res, (data) => {
      if (tooFast(req, 'dm', 300)) { res.writeHead(429); return res.end(); }
      const me = users.get(String(data.sid || ''));
      if (!me) { res.writeHead(403); return res.end(); }            // page pas (ou plus) présentée : /hello d'abord
      const to = String(data.to || '').slice(0, 40);
      const text = String(data.text || '').trim().slice(0, 500);
      if (!text || to === me) { res.writeHead(400); return res.end(); }
      if (!identities.has(to)) { res.writeHead(404); return res.end(); } // personne inconnue

      const k = convKey(me, to);
      const conv = dms.get(k) || [];
      const msg = { id: nextDmId++, from: { cid: me, name: nameOfCid(me) }, to: { cid: to, name: nameOfCid(to) }, text, ts: Date.now() };
      conv.push(msg);
      if (conv.length > MAX_DM_HISTORY) conv.shift();
      dms.delete(k);
      dms.set(k, conv); // la conversation la plus récente passe en dernier
      if (dms.size > MAX_DM_CONVS) dms.delete(dms.keys().next().value);

      for (const [sid, cid] of users) if (cid === me || cid === to) writeSid(sid, 'dm', msg);
      res.writeHead(204);
      res.end();
    });
    return;
  }

  // jeux : créer une table, rejoindre, regarder, jouer un coup, quitter
  if (req.method === 'POST' && url === '/game') {
    readJson(req, res, (data) => {
      if (tooFast(req, 'game', 15)) { res.writeHead(429); return res.end(); }
      const key = String(data.key || '').slice(0, 64);
      if (key.length < 8) { res.writeHead(400); return res.end(); }
      const sidRaw = String(data.sid || '');
      const sid = /^[a-z0-9]{6,32}$/.test(sidRaw) ? sidRaw : '';
      const who = {
        key,
        cid: String(data.cid || '').slice(0, 40),
        name: String(data.name || 'Anonyme').trim().slice(0, 20) || 'Anonyme',
      };
      const out = handleGame(String(data.action || ''), data, who, sid);
      if (out.body) {
        res.writeHead(out.code, { 'Content-Type': 'application/json' });
        res.end(JSON.stringify(out.body));
      } else {
        res.writeHead(out.code);
        res.end();
      }
    });
    return;
  }

  // vidéo regardée ensemble : lancer, pause, lecture, avancer, arrêter
  if (req.method === 'POST' && url === '/video') {
    readJson(req, res, (data) => {
      if (tooFast(req, 'video', 150)) { res.writeHead(429); return res.end(); }
      const action = String(data.action || '');
      const by = String(data.name || 'Anonyme').trim().slice(0, 20) || 'Anonyme';
      const position = Number(data.position);
      const okPosition = Number.isFinite(position) && position >= 0 && position < 100000;
      const now = Date.now();

      if (action === 'load') {
        const id = parseYouTubeId(data.url);
        if (!id) { res.writeHead(400); return res.end(); }
        video = { id, playing: true, position: 0, at: now, by };
      } else if (action === 'stop') {
        video = null;
      } else if (!video) {
        res.writeHead(409); // aucune vidéo en cours
        return res.end();
      } else if (action === 'play' && okPosition) {
        video.playing = true;
        video.position = position;
        video.at = now;
      } else if (action === 'pause' && okPosition) {
        video.playing = false;
        video.position = position;
        video.at = now;
      } else if (action === 'seek' && okPosition) {
        video.position = position;
        video.at = now;
      } else if (action === 'ended') {
        // plusieurs navigateurs peuvent le signaler : on ne le prend en compte qu'une fois
        if (video.id !== String(data.id) || !video.playing) { res.writeHead(204); return res.end(); }
        video.playing = false;
        video.position = okPosition ? position : 0;
        video.at = now;
      } else {
        res.writeHead(400);
        return res.end();
      }
      broadcast('video', videoSnapshot());
      res.writeHead(204);
      res.end();
    });
    return;
  }

  // changer le fond d'écran (visible par tout le monde)
  if (req.method === 'POST' && url === '/background') {
    readJson(req, res, (data) => {
      if (tooFast(req, 'bg')) { res.writeHead(429); return res.end(); }
      let bg = null;
      if (data.preset) {
        if (!PRESET_IDS.includes(String(data.preset))) { res.writeHead(400); return res.end(); }
        bg = { type: 'preset', id: String(data.preset) };
      } else if (data.image) {
        const img = String(data.image);
        if (img.length > MAX_BG || !IMAGE_RE.test(img)) { res.writeHead(400); return res.end(); }
        bg = { type: 'image', value: img };
      } else if (!data.reset) {
        res.writeHead(400);
        return res.end();
      }
      background = bg;
      broadcast('bg', background);
      res.writeHead(204);
      res.end();
    });
    return;
  }

  // vider le chat pour tout le monde (avec un code si ADMIN_CODE est défini)
  if (req.method === 'POST' && url === '/clear') {
    readJson(req, res, (data) => {
      if (ADMIN_CODE) {
        const given = Buffer.from(String(data.code || ''));
        const expected = Buffer.from(ADMIN_CODE);
        if (given.length !== expected.length || !crypto.timingSafeEqual(given, expected)) {
          res.writeHead(403);
          return res.end();
        }
      }
      history.length = 0;
      owners.clear();
      files.clear();
      fileBytes = 0;
      broadcast('clear', {});
      res.writeHead(204);
      res.end();
    });
    return;
  }

  res.writeHead(404);
  res.end();
});

setInterval(() => { for (const res of clients) res.write(': ping\n\n'); }, 25000);

server.listen(PORT, '0.0.0.0', () => {
  console.log('\nChat de classe lancé !\n');
  console.log('  Toi (sur ton PC) :  http://localhost:' + PORT);
  for (const list of Object.values(os.networkInterfaces())) {
    for (const i of list) {
      if (i.family === 'IPv4' && !i.internal) {
        console.log('  Tes camarades    :  http://' + i.address + ':' + PORT);
      }
    }
  }
  console.log('\n(Ctrl+C pour arrêter)\n');
});
