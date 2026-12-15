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
const AVATAR_FILE = path.join(__dirname, 'photos-profil.json');
const MAX_AVATAR = 60000, MAX_AVATARS = 500;
const avatars = new Map(); // cid -> photo de profil (petit JPEG en base64)
try { for (const [c, v] of JSON.parse(fs.readFileSync(AVATAR_FILE, 'utf8'))) avatars.set(c, v); } catch { /* pas encore de fichier */ }
const NAME_FILE = path.join(__dirname, 'nom-du-chat.json');
const DEFAULT_CHAT_NAME = 'Chat de classe';
let chatName = DEFAULT_CHAT_NAME; // nom du chat, commun à tout le monde
try { chatName = String(JSON.parse(fs.readFileSync(NAME_FILE, 'utf8'))).slice(0, 30) || DEFAULT_CHAT_NAME; } catch { /* pas encore de fichier */ }
let video = null;      // vidéo regardée ensemble : { id, playing, position, at, by } ou null
let background = null; // fond d'écran commun à tout le monde : null, { type: 'preset', id } ou { type: 'image', value }
let fileBytes = 0;

// ---------- Roue des gages (truquée, lancée pour tout le monde) ----------
const ROUE_NAMES = ['Yanis', 'Fabio', 'Riyad', 'Marouane', 'Mouad', 'Kawtar', 'Jessim', 'Adam', 'Auxence', 'Antoine R.', 'Antoine S.', 'Fekri', 'Wassim'];
const ROUE_TARGET = 'Marouane';        // la roue tombe TOUJOURS sur cette personne (change le nom ici si besoin)
const ROUE_MS = 13000;                 // durée d'un lancer (on bloque un nouveau lancer pendant ce temps)
const GAGES_FILE = path.join(__dirname, 'gages.json');
let gages = ['Parler avec un accent pendant 5 minutes', 'Écrire uniquement en MAJUSCULES pendant 10 minutes', 'Dire un compliment à chaque personne du chat', 'Changer son pseudo pendant 1 heure'];
try { const g = JSON.parse(fs.readFileSync(GAGES_FILE, 'utf8')); if (Array.isArray(g)) gages = g.map((x) => String(x).slice(0, 80)).slice(0, 50); } catch { /* pas encore de fichier */ }
let roueBusyUntil = 0;
let nextRoueId = 1;
const saveGages = () => fs.writeFile(GAGES_FILE, JSON.stringify(gages), () => {});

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
const GAME_TYPES = ['morpion', 'puissance4', 'pong', 'echecs', 'pfc'];
const PFC_TURN_MS = 45000; // temps pour choisir à chaque manche (pierre-feuille-ciseaux)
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
    pong: null, chess: null, chessLegal: [], chessCheck: false, reps: null, white: 0, clock: null, time: 'none',
    drawOffer: null, stake: 0, escrow: [false, false], pfc: null, settled: false, refunded: false, startedAt: 0, statsDone: false, createdAt: now, lastActivity: now, finishedAt: 0, watchers: new Map(), // sid -> { seat } (-1 = spectateur)
  };
}

const isActive = (g) => g.status !== 'finished';
const countSpectators = (g) => [...g.watchers.values()].filter((w) => w.seat < 0).length;
const lobbyView = (g) => ({ id: g.id, type: g.type, status: g.status, players: g.players.map((p) => ({ name: p.name, cid: p.cid })), spectators: countSpectators(g), time: g.time, stake: g.stake });
const lobbyList = () => [...games.values()].filter(isActive).map(lobbyView);
const findActiveByKey = (key) => [...games.values()].find((g) => isActive(g) && g.players.some((p) => p.key === key));

function publicGame(g) {
  return {
    id: g.id, type: g.type, status: g.status, players: g.players.map((p) => ({ name: p.name, cid: p.cid })),
    turn: g.turn, winner: g.winner, reason: g.reason, winCells: g.winCells, board: g.board,
    spectators: countSpectators(g), score: g.pong ? g.pong.score : null,
    time: g.time, reward: g.reward || null, stake: g.stake, refunded: g.refunded, pfc: pfcView(g), white: g.white, drawOffer: g.drawOffer, chess: g.type === 'echecs' ? publicChess(g) : null, clock: clockView(g),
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
  settlePfc(g, null); // la mise du créateur lui est rendue
  sendToGame(g, 'game', { id: g.id, closed: true });
  games.delete(g.id);
}

function finishGame(g, winner, reason) {
  if (g.status === 'finished') return;
  freezeClock(g);
  g.status = 'finished';
  g.winner = winner;
  g.reason = reason || '';
  g.finishedAt = Date.now();
  settlePfc(g, winner);
  recordResult(g);
  pushGame(g);
  broadcastLobby();
}

function startGame(g) {
  g.status = 'playing';
  g.turn = Math.floor(Math.random() * 2);
  g.lastActivity = Date.now();
  g.startedAt = Date.now();
  if (g.type === 'pong') {
    g.pong = {
      paddles: [PONG.H / 2, PONG.H / 2], targets: [PONG.H / 2, PONG.H / 2], acc: 0, ball: { x: PONG.W / 2, y: PONG.H / 2, vx: 0, vy: 0 },
      score: [0, 0], pause: 1.5, serveTo: Math.floor(Math.random() * 2), speed: PONG.V0,
    };
  }
  if (g.type === 'echecs') startChess(g);
  if (g.type === 'pfc') g.pfc = { round: 1, picks: [null, null], score: [0, 0], last: null, roundStart: Date.now() };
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

// ---------- Pong : physique partagée (serveur = arbitre, navigateur = prolongement visuel identique) ----------
// Pas fixe de 1/120 s : à la vitesse max (780 px/s) la balle avance de 6,5 px par pas, moins que son rayon (8) : elle ne peut pas traverser une raquette.
function createPong() {
  var W = 800, H = 500, PH = 90, PW = 12, MARGIN = 24, R = 8, V0 = 380, VMAX = 780, STEP = 1 / 120, PSPEED = 2600;
  function clamp(v, lo, hi) { return v < lo ? lo : v > hi ? hi : v; }
  // cercle (balle) contre rectangle (raquette) : face, arête et coin sont traités séparément
  function paddleHit(st, seat) {
    var B = st.ball, py = st.paddles[seat];
    var x0 = seat === 0 ? MARGIN : W - MARGIN - PW, x1 = x0 + PW, y0 = py - PH / 2, y1 = py + PH / 2;
    var front = seat === 0 ? 1 : -1;                 // sens de la normale de la face avant
    var nx = clamp(B.x, x0, x1), ny = clamp(B.y, y0, y1);
    var dx = B.x - nx, dy = B.y - ny, d2 = dx * dx + dy * dy;
    if (d2 >= R * R) return false;
    var onFace = dy === 0 && (dx * front > 0 || d2 === 0);   // le centre est en face de la raquette (ou dedans)
    if (onFace) {
      if (B.vx * front >= 0) return false;           // la balle s'éloigne déjà
      var rel = clamp((B.y - py) / (PH / 2 + R), -1, 1);       // où sur la raquette : détermine l'angle de renvoi
      st.speed = Math.min(VMAX, st.speed + 28);
      B.vx = Math.cos(rel) * st.speed * front;
      B.vy = Math.sin(rel) * st.speed;
      B.x = front === 1 ? x1 + R : x0 - R;
      return true;
    }
    var d = Math.sqrt(d2) || 1, ux = dx / d, uy = dy / d;      // arête ou coin : réflexion sur la normale réelle
    var vn = B.vx * ux + B.vy * uy;
    if (vn < 0) { B.vx -= 2 * vn * ux; B.vy -= 2 * vn * uy; }
    B.x = nx + ux * R; B.y = ny + uy * R;            // séparation exacte, la balle ne reste jamais coincée
    return true;
  }
  function move(st, dt) { // avance la balle d'un pas (murs haut/bas, raquettes)
    var B = st.ball;
    B.x += B.vx * dt; B.y += B.vy * dt;
    if (B.y < R) { B.y = R + (R - B.y); B.vy = Math.abs(B.vy); if (B.y > H - R) B.y = R; }
    else if (B.y > H - R) { B.y = H - R - (B.y - (H - R)); B.vy = -Math.abs(B.vy); if (B.y < R) B.y = H - R; }
    paddleHit(st, 0); paddleHit(st, 1);
  }
  return { W: W, H: H, PH: PH, PW: PW, MARGIN: MARGIN, R: R, V0: V0, VMAX: VMAX, STEP: STEP, PSPEED: PSPEED, move: move };
}
const PG = createPong();

function pongTick(g, dt) {
  const s = g.pong, B = s.ball;
  // les raquettes rejoignent leur cible à vitesse bornée : elles ne « téléportent » pas à travers la balle
  for (let i = 0; i < 2; i++) { const dy = s.targets[i] - s.paddles[i], m = PG.PSPEED * dt; s.paddles[i] += Math.abs(dy) <= m ? dy : Math.sign(dy) * m; }
  s.acc = Math.min(0.25, (s.acc || 0) + dt);
  while (s.acc >= PG.STEP) { // pas fixe : le résultat ne dépend plus des à-coups du serveur
    s.acc -= PG.STEP;
    if (s.pause > 0) {
      s.pause -= PG.STEP;
      if (s.pause <= 0) { // service
        s.pause = 0;
        const ang = (Math.random() - 0.5) * 0.8;
        s.speed = PONG.V0;
        B.vx = Math.cos(ang) * s.speed * (s.serveTo === 1 ? 1 : -1);
        B.vy = Math.sin(ang) * s.speed;
      }
      continue;
    }
    PG.move(s, PG.STEP);
    const scorer = B.x < -PONG.R * 2 ? 1 : B.x > PONG.W + PONG.R * 2 ? 0 : -1;
    if (scorer >= 0) {
      s.score[scorer]++;
      s.serveTo = 1 - scorer; // la balle part vers celui qui vient de perdre le point
      B.x = PONG.W / 2; B.y = PONG.H / 2; B.vx = 0; B.vy = 0;
      s.pause = 1.2;
      if (s.score[scorer] >= PONG.WIN) finishGame(g, scorer, '');
      else pushGame(g);
      return;
    }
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

// vide les anciens délais anti-spam
setInterval(() => { const now = Date.now(); for (const [k, v] of lastSend) if (now - v > 60000) lastSend.delete(k); }, 60000);

// pendule des échecs : celui qui n'a plus de temps perd
setInterval(() => {
  const now = Date.now();
  for (const g of games.values()) {
    if (g.type !== 'echecs' || g.status !== 'playing' || !g.clock) continue;
    if (g.clock.rem[g.turn] - (now - g.clock.turnStart) <= 0) {
      g.clock.rem[g.turn] = 0;
      g.clock.turnStart = now;
      finishGame(g, 1 - g.turn, 'temps écoulé');
    }
  }
}, 250);

// nettoyage : tables abandonnées, joueurs déconnectés, parties finies
setInterval(() => {
  const now = Date.now();
  let changed = false;
  for (const g of [...games.values()]) {
    const gone = g.players.map((p) => !!p.offlineAt && now - p.offlineAt > 30000);
    if (g.status === 'waiting' && (gone[0] || now - g.createdAt > 600000)) { closeGame(g); changed = true; }
    else if (g.status === 'playing') {
      if (gone[0] || gone[1]) finishGame(g, gone[0] ? 1 : 0, 'déconnexion');
      else if (g.type === 'pfc' && now - g.pfc.roundStart > PFC_TURN_MS) pfcTimeout(g);
      else if (now - g.lastActivity > (g.type === 'pong' ? 60000 : g.type === 'echecs' ? 3600000 : 300000)) finishGame(g, null, 'inactivité');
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
  dwForgetSid(sid);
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
    if (String(data.type) === 'pfc') { const err = pfcCheck(who, data.stake); if (err) return err; }
    const g = newGame(String(data.type), { ...who, offlineAt: 0 });
    if (g.type === 'pfc') { g.stake = data.stake; g.escrow[0] = true; pfcTake(who, g.stake); }
    if (g.type === 'echecs' && Object.prototype.hasOwnProperty.call(CHESS_TIMES, String(data.time))) g.time = String(data.time);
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
    if (game.type === 'pfc') { const err = pfcCheck(who, game.stake); if (err) return err; }
    game.players.push({ ...who, offlineAt: 0 });
    if (game.type === 'pfc') { pfcTake(who, game.stake); game.escrow[1] = true; }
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
      game.pong.targets[seat] = Math.max(PONG.PH / 2, Math.min(PONG.H - PONG.PH / 2, y));
      return { code: 204 };
    }

    if (game.type === 'echecs') return chessMove(game, seat, data);
    if (game.type === 'pfc') return pfcMove(game, seat, data);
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

  if (action === 'draw' || action === 'nodraw') { // proposer / accepter / refuser la nulle (échecs)
    const seat = seatOf(game);
    if (game.type !== 'echecs' || seat < 0 || game.status !== 'playing') return { code: 409 };
    if (action === 'nodraw') game.drawOffer = null;
    else if (game.drawOffer === 1 - seat) { finishGame(game, 'draw', 'accord mutuel'); return { code: 204 }; }
    else game.drawOffer = seat;
    pushGame(game);
    return { code: 204 };
  }

  return { code: 400 };
}

// ---------- Pierre-feuille-ciseaux avec mise ----------
// Chacun mise le même nombre de bytes (prélevés à la création de la table et à l'arrivée de l'adversaire).
// Premier à 2 manches gagnées ; une manche nulle est rejouée. Le gagnant empoche tout le pot (2 × la mise).
// Table annulée, égalité de temps ou personne ne joue : chacun récupère sa mise. Pas de commission de la maison.
// Les choix restent secrets côté serveur jusqu'à ce que les deux joueurs aient choisi.
function pfcCheck(who, stake) {
  const id = identities.get(who.cid);
  if (!id || id.key !== who.key) return { code: 403, body: { error: 'Identité inconnue, recharge la page.' } };
  if (!isStake(stake)) return { code: 400, body: { error: 'Mise invalide (1 à ' + MAX_STAKE + ' 💾).' } };
  const e = walletOf(statEntry(who.cid, id.name));
  if (e.coins < stake) return { code: 402, body: { error: 'Pas assez de bytes pour cette mise (' + stake + ' 💾).' } };
  return null;
}
function pfcTake(who, stake) {
  const e = walletOf(statEntry(who.cid, identities.get(who.cid).name));
  e.coins -= stake;
  saveStatsSoon();
  pushWallet(who.cid);
}
function settlePfc(g, winner) { // appelé une seule fois : paie le gagnant, ou rembourse ceux qui avaient misé
  if (g.type !== 'pfc' || !g.stake || g.settled) return;
  g.settled = true;
  g.reward = [0, 0];
  if ((winner === 0 || winner === 1) && g.escrow[0] && g.escrow[1]) {
    g.reward[winner] = g.stake * 2;
    addBytes(g.players[winner].cid, g.players[winner].name, g.stake * 2);
  } else {
    g.refunded = true;
    g.players.forEach((p, i) => { if (g.escrow[i]) { g.reward[i] = g.stake; addBytes(p.cid, p.name, g.stake); } });
  }
}
function pfcView(g) {
  if (g.type !== 'pfc' || !g.pfc) return null;
  const s = g.pfc;
  return { score: s.score, round: s.round, last: s.last, picked: [s.picks[0] !== null, s.picks[1] !== null], left: Math.max(0, s.roundStart + PFC_TURN_MS - Date.now()) };
}
function pfcMove(g, seat, data) {
  const pick = data.pick, s = g.pfc;
  if (!Number.isInteger(pick) || pick < 0 || pick > 2) return { code: 400 };
  if (s.picks[seat] !== null) return { code: 409 }; // choix déjà verrouillé pour cette manche
  s.picks[seat] = pick;
  if (s.picks[0] === null || s.picks[1] === null) { pushGame(g); return { code: 204 }; }
  const [a, b] = s.picks; // 0 pierre, 1 feuille, 2 ciseaux : la feuille bat la pierre, les ciseaux battent la feuille, la pierre bat les ciseaux
  const winner = a === b ? 'draw' : (a - b + 3) % 3 === 1 ? 0 : 1;
  s.last = { picks: [a, b], winner, round: s.round };
  s.picks = [null, null];
  s.round++;
  s.roundStart = Date.now();
  if (winner !== 'draw') s.score[winner]++;
  if (winner !== 'draw' && s.score[winner] >= 2) { finishGame(g, winner, ''); return { code: 204 }; }
  pushGame(g);
  return { code: 204 };
}
function pfcTimeout(g) { // un joueur ne répond plus : s'il est le seul à avoir choisi, l'autre perd ; si personne n'a choisi, mises rendues
  const [a, b] = g.pfc.picks;
  if (a !== null && b === null) finishGame(g, 0, 'temps écoulé');
  else if (b !== null && a === null) finishGame(g, 1, 'temps écoulé');
  else finishGame(g, null, 'inactivité');
}

function finishAfterMove(g, seat) {
  finishGame(g, seat, '');
  return { code: 204 };
}

// ---------- Échecs (règles complètes : roque, prise en passant, promotion, mat, pat, nulles) ----------
const CHESS_TIMES = { none: null, '1+0': [60, 0], '3+0': [180, 0], '3+2': [180, 2], '5+0': [300, 0], '10+0': [600, 0], '15+10': [900, 10] };
const CHESS_START = 'rnbqkbnrpppppppp................................PPPPPPPPRNBQKBNR';
const KNIGHT_STEPS = [[-2, -1], [-2, 1], [-1, -2], [-1, 2], [1, -2], [1, 2], [2, -1], [2, 1]];
const KING_STEPS = [[-1, -1], [-1, 0], [-1, 1], [0, -1], [0, 1], [1, -1], [1, 0], [1, 1]];
const DIAG = [[-1, -1], [-1, 1], [1, -1], [1, 1]];
const STRAIGHT = [[-1, 0], [1, 0], [0, -1], [0, 1]];
const isWhitePiece = (p) => p !== '.' && p === p.toUpperCase();
const sqName = (i) => 'abcdefgh'[i % 8] + (8 - Math.floor(i / 8));

// case i = ligne * 8 + colonne, ligne 0 = rangée 8 (en haut, côté noir)
function chessNew() {
  return { board: CHESS_START.split(''), castle: 'KQkq', ep: -1, half: 0, white: true, hist: [], last: null };
}

function chessAttacked(b, sq, byWhite) {
  const r = Math.floor(sq / 8), c = sq % 8;
  const at = (rr, cc) => (rr < 0 || rr > 7 || cc < 0 || cc > 7 ? '' : b[rr * 8 + cc]);
  const [P, N, K, B, R, Q] = byWhite ? ['P', 'N', 'K', 'B', 'R', 'Q'] : ['p', 'n', 'k', 'b', 'r', 'q'];
  const pr = byWhite ? r + 1 : r - 1; // un pion blanc attaque vers le haut : il se trouve juste en dessous de sa cible
  if (at(pr, c - 1) === P || at(pr, c + 1) === P) return true;
  for (const [dr, dc] of KNIGHT_STEPS) if (at(r + dr, c + dc) === N) return true;
  for (const [dr, dc] of KING_STEPS) if (at(r + dr, c + dc) === K) return true;
  const slide = (dirs, A, Bq) => {
    for (const [dr, dc] of dirs) {
      let rr = r + dr, cc = c + dc;
      while (rr >= 0 && rr < 8 && cc >= 0 && cc < 8) {
        const p = b[rr * 8 + cc];
        if (p !== '.') { if (p === A || p === Bq) return true; break; }
        rr += dr; cc += dc;
      }
    }
    return false;
  };
  return slide(DIAG, B, Q) || slide(STRAIGHT, R, Q);
}

function chessPseudo(st) {
  const b = st.board, w = st.white, out = [];
  for (let i = 0; i < 64; i++) {
    const p = b[i];
    if (p === '.' || isWhitePiece(p) !== w) continue;
    const r = Math.floor(i / 8), c = i % 8, t = p.toLowerCase();
    const add = (to, extra) => out.push({ from: i, to, ...extra });
    const enemyOrEmpty = (to) => b[to] === '.' || isWhitePiece(b[to]) !== w;
    if (t === 'p') {
      const dir = w ? -1 : 1, start = w ? 6 : 1, last = w ? 0 : 7;
      const push = (to) => { if (Math.floor(to / 8) === last) for (const pr of 'qrbn') add(to, { promo: pr }); else add(to, {}); };
      const f = (r + dir) * 8 + c;
      if (b[f] === '.') {
        push(f);
        const f2 = (r + 2 * dir) * 8 + c;
        if (r === start && b[f2] === '.') add(f2, { dbl: true });
      }
      for (const dc of [-1, 1]) {
        if (c + dc < 0 || c + dc > 7) continue;
        const to = (r + dir) * 8 + c + dc;
        if (b[to] !== '.' && isWhitePiece(b[to]) !== w) push(to);
        else if (to === st.ep) add(to, { ep: true });
      }
    } else if (t === 'n' || t === 'k') {
      for (const [dr, dc] of t === 'n' ? KNIGHT_STEPS : KING_STEPS) {
        const rr = r + dr, cc = c + dc;
        if (rr < 0 || rr > 7 || cc < 0 || cc > 7) continue;
        if (enemyOrEmpty(rr * 8 + cc)) add(rr * 8 + cc, {});
      }
      if (t === 'k') { // roque : ni de case occupée, ni de case attaquée entre le roi et sa destination
        const rights = w ? [['K', 60, 63, [61, 62], [60, 61, 62], 62], ['Q', 60, 56, [57, 58, 59], [60, 59, 58], 58]]
          : [['k', 4, 7, [5, 6], [4, 5, 6], 6], ['q', 4, 0, [1, 2, 3], [4, 3, 2], 2]];
        for (const [flag, kSq, rSq, empty, safe, dest] of rights) {
          if (i !== kSq || !st.castle.includes(flag) || b[rSq] !== (w ? 'R' : 'r')) continue;
          if (empty.some((x) => b[x] !== '.') || safe.some((x) => chessAttacked(b, x, !w))) continue;
          add(dest, { castle: flag });
        }
      }
    } else {
      for (const [dr, dc] of t === 'b' ? DIAG : t === 'r' ? STRAIGHT : [...DIAG, ...STRAIGHT]) {
        let rr = r + dr, cc = c + dc;
        while (rr >= 0 && rr < 8 && cc >= 0 && cc < 8) {
          const to = rr * 8 + cc;
          if (b[to] === '.') add(to, {});
          else { if (isWhitePiece(b[to]) !== w) add(to, {}); break; }
          rr += dr; cc += dc;
        }
      }
    }
  }
  return out;
}

function chessApply(st, mv) {
  const b = st.board.slice(), p = b[mv.from], w = st.white;
  const capture = b[mv.to] !== '.' || !!mv.ep;
  b[mv.to] = mv.promo ? (w ? mv.promo.toUpperCase() : mv.promo) : p;
  b[mv.from] = '.';
  if (mv.ep) b[mv.to + (w ? 8 : -8)] = '.'; // le pion pris en passant se trouve derrière la case d'arrivée
  if (mv.castle) {
    const [rf, rt] = { K: [63, 61], Q: [56, 59], k: [7, 5], q: [0, 3] }[mv.castle];
    b[rt] = b[rf]; b[rf] = '.';
  }
  let castle = st.castle;
  const strip = (chars) => { castle = castle.split('').filter((x) => !chars.includes(x)).join(''); };
  if (p === 'K') strip('KQ');
  if (p === 'k') strip('kq');
  for (const [sq, flag] of [[63, 'K'], [56, 'Q'], [7, 'k'], [0, 'q']]) if (mv.from === sq || mv.to === sq) strip(flag);
  return {
    board: b, castle, ep: mv.dbl ? (mv.from + mv.to) / 2 : -1,
    half: p.toLowerCase() === 'p' || capture ? 0 : st.half + 1, white: !w, hist: st.hist, last: [mv.from, mv.to],
  };
}

function chessInCheck(st) {
  const king = st.board.indexOf(st.white ? 'K' : 'k');
  return king >= 0 && chessAttacked(st.board, king, !st.white);
}
function chessLegal(st) {
  const mine = st.white ? 'K' : 'k';
  return chessPseudo(st).filter((mv) => {
    const n = chessApply(st, mv);
    return !chessAttacked(n.board, n.board.indexOf(mine), !st.white);
  });
}
function chessInsufficient(b) {
  const rest = b.filter((p) => p !== '.' && p.toLowerCase() !== 'k').map((p) => p.toLowerCase());
  return rest.length === 0 || (rest.length === 1 && (rest[0] === 'n' || rest[0] === 'b'));
}
const chessKey = (st) => st.board.join('') + (st.white ? 'w' : 'b') + st.castle + st.ep;

function startChess(g) {
  g.white = Math.floor(Math.random() * 2); // couleurs tirées au sort
  g.turn = g.white;
  g.chess = chessNew();
  g.chessLegal = chessLegal(g.chess);
  g.chessCheck = false;
  g.reps = new Map([[chessKey(g.chess), 1]]);
  g.drawOffer = null;
  const t = CHESS_TIMES[g.time];
  g.clock = t ? { rem: [t[0] * 1000, t[0] * 1000], inc: t[1] * 1000, turnStart: Date.now() } : null;
}

// coup joué par `seat` : { from, to, promo }
function chessMove(g, seat, data) {
  if (g.turn !== seat) return { code: 409 }; // pas ton tour
  const from = Number(data.from), to = Number(data.to);
  if (!Number.isInteger(from) || !Number.isInteger(to)) return { code: 400 };
  const promo = ['q', 'r', 'b', 'n'].includes(String(data.promo)) ? String(data.promo) : 'q';
  const mv = g.chessLegal.find((m) => m.from === from && m.to === to && (!m.promo || m.promo === promo));
  if (!mv) return { code: 400 }; // coup illégal : refusé par le serveur

  const now = Date.now();
  if (g.clock) {
    g.clock.rem[seat] -= now - g.clock.turnStart;
    if (g.clock.rem[seat] <= 0) { g.clock.rem[seat] = 0; finishGame(g, 1 - seat, 'temps écoulé'); return { code: 204 }; }
    g.clock.rem[seat] += g.clock.inc;
    g.clock.turnStart = now;
  }
  g.lastActivity = now;
  const prev = g.chess;
  g.chess = chessApply(prev, mv);
  g.chess.hist = [...prev.hist, sqName(mv.from) + sqName(mv.to) + (mv.promo || '')].slice(-300);
  g.turn = 1 - seat;
  g.drawOffer = null;
  g.chessLegal = chessLegal(g.chess);
  g.chessCheck = chessInCheck(g.chess);
  const key = chessKey(g.chess);
  g.reps.set(key, (g.reps.get(key) || 0) + 1);

  if (!g.chessLegal.length) finishGame(g, g.chessCheck ? seat : 'draw', g.chessCheck ? 'échec et mat' : 'pat');
  else if (chessInsufficient(g.chess.board)) finishGame(g, 'draw', 'matériel insuffisant');
  else if (g.reps.get(key) >= 3) finishGame(g, 'draw', 'triple répétition');
  else if (g.chess.half >= 100) finishGame(g, 'draw', 'règle des 50 coups');
  else pushGame(g);
  return { code: 204 };
}

function publicChess(g) {
  if (!g.chess) return null;
  const legal = {};
  if (g.status === 'playing') for (const m of g.chessLegal) (legal[m.from] = legal[m.from] || []).includes(m.to) || legal[m.from].push(m.to);
  const king = g.chessCheck ? g.chess.board.indexOf(g.chess.white ? 'K' : 'k') : -1;
  return { board: g.chess.board.join(''), last: g.chess.last, check: king, legal, hist: g.chess.hist };
}

// temps restant de chacun, au moment de l'envoi
function clockView(g) {
  if (!g.clock) return null;
  const rem = g.clock.rem.slice();
  if (g.status === 'playing') rem[g.turn] -= Date.now() - g.clock.turnStart;
  return { rem: rem.map((x) => Math.max(0, Math.round(x))), turn: g.turn, running: g.status === 'playing' };
}
function freezeClock(g) {
  if (g.clock && g.status === 'playing') {
    g.clock.rem[g.turn] = Math.max(0, g.clock.rem[g.turn] - (Date.now() - g.clock.turnStart));
    g.clock.turnStart = Date.now();
  }
}

// ---------- Classement (victoires) ----------
// Les résultats sont gardés dans classement.json (sur Render gratuit, ce fichier disparaît quand le serveur redémarre).
const STATS_FILE = path.join(__dirname, 'classement.json');
const stats = new Map(); // cid -> { name, w: {jeu: n}, l: {...}, d: {...}, bb: meilleur score BlockBlast, fb: meilleur score Flappy, dr: points cumulés au Dessin, coins (bytes), owned: [skins], skin }
let statsTimer = null;

try {
  for (const [cid, v] of JSON.parse(fs.readFileSync(STATS_FILE, 'utf8'))) stats.set(cid, v);
} catch { /* pas encore de fichier */ }

// ---------- Sauvegarde ----------
// Toujours dans des fichiers à côté de server.js. En plus, si UPSTASH_REDIS_REST_URL et UPSTASH_REDIS_REST_TOKEN
// sont définis, dans une base en ligne : elle survit aux redémarrages des hébergeurs gratuits.
const ACCOUNTS_FILE = path.join(__dirname, 'comptes.json');
const REDIS_URL = process.env.UPSTASH_REDIS_REST_URL || '';
const REDIS_TOKEN = process.env.UPSTASH_REDIS_REST_TOKEN || '';
const online = !!(REDIS_URL && REDIS_TOKEN);
let dirty = false;

async function redis(...command) {
  const res = await fetch(REDIS_URL, {
    method: 'POST', headers: { Authorization: 'Bearer ' + REDIS_TOKEN }, body: JSON.stringify(command), signal: AbortSignal.timeout(8000),
  });
  const out = await res.json();
  if (!res.ok || out.error) throw new Error(out.error || 'HTTP ' + res.status);
  return out.result;
}
function writeFileSafe(file, value) { // écriture complète puis renommage : jamais de fichier à moitié écrit
  fs.writeFileSync(file + '.tmp', JSON.stringify(value));
  fs.renameSync(file + '.tmp', file);
}
async function saveNow() {
  clearTimeout(statsTimer);
  statsTimer = null;
  if (!dirty) return;
  dirty = false;
  try {
    writeFileSafe(STATS_FILE, [...stats]);
    writeFileSafe(ACCOUNTS_FILE, [...identities]);
  } catch (err) { console.error('Sauvegarde locale impossible :', err.message); }
  if (!online) return;
  try {
    await redis('SET', 'chat:data', JSON.stringify({ stats: [...stats], accounts: [...identities], name: chatName }));
  } catch (err) {
    console.error('Sauvegarde en ligne impossible, nouvel essai bientôt :', err.message);
    saveStatsSoon();
  }
}
function saveStatsSoon() {
  dirty = true;
  if (!statsTimer) statsTimer = setTimeout(saveNow, online ? 5000 : 1000);
}
function saveAvatar(cid, image) {
  if (online) redis(...(image ? ['HSET', 'chat:avatars', cid, image] : ['HDEL', 'chat:avatars', cid])).catch((err) => console.error('Photo non sauvegardée en ligne :', err.message));
}
async function loadOnline() {
  if (!online) return;
  const raw = await redis('GET', 'chat:data');
  if (raw) {
    const data = JSON.parse(raw);
    stats.clear();
    for (const [c, v] of data.stats) stats.set(c, v);
    for (const [c, v] of data.accounts) identities.set(c, v);
    if (data.name) chatName = data.name;
  } else if (stats.size || identities.size) saveStatsSoon(); // premier lancement : on envoie ce qu'on a déjà
  const photos = (await redis('HGETALL', 'chat:avatars')) || [];
  for (let i = 0; i < photos.length; i += 2) avatars.set(photos[i], photos[i + 1]);
}
try {
  for (const [c, v] of JSON.parse(fs.readFileSync(ACCOUNTS_FILE, 'utf8'))) identities.set(c, v);
} catch { /* pas encore de fichier */ }
for (const signal of ['SIGINT', 'SIGTERM']) { // arrêt du serveur : on enregistre avant de quitter
  process.once(signal, () => { saveNow().finally(() => process.exit(0)); });
}

function statEntry(cid, name) {
  let e = stats.get(cid);
  if (!e) { e = { name, w: {}, l: {}, d: {}, bb: 0, fb: 0, dr: 0, coins: 0, owned: ['classique'], skin: 'classique' }; stats.set(cid, e); }
  e.name = name;
  return e;
}
function renameStat(cid, name) {
  const e = stats.get(cid);
  if (e && e.name !== name) { e.name = name; saveStatsSoon(); }
}
const sumOf = (o) => Object.values(o).reduce((a, b) => a + b, 0);

function leaderboardView() {
  const all = [...stats].map(([cid, e]) => ({ cid, name: e.name, w: e.w, l: e.l, d: e.d, bb: e.bb, fb: e.fb || 0, dr: e.dr || 0 }));
  return {
    players: all.filter((p) => sumOf(p.w) + sumOf(p.l) + sumOf(p.d) > 0).map(({ bb, fb, dr, ...p }) => p)
      .sort((a, b) => sumOf(b.w) - sumOf(a.w) || sumOf(a.l) - sumOf(b.l)).slice(0, 100),
    bb: all.filter((p) => p.bb > 0).map((p) => ({ cid: p.cid, name: p.name, score: p.bb })).sort((a, b) => b.score - a.score).slice(0, 30),
    fb: all.filter((p) => p.fb > 0).map((p) => ({ cid: p.cid, name: p.name, score: p.fb })).sort((a, b) => b.score - a.score).slice(0, 30),
    dr: all.filter((p) => p.dr > 0).map((p) => ({ cid: p.cid, name: p.name, score: p.dr })).sort((a, b) => b.score - a.score).slice(0, 30),
  };
}

// ---------- Bytes : la monnaie unique (jeux, casino, boutique) ----------
const WIN_BYTES = { morpion: 5, puissance4: 10, pong: 15, echecs: 25 };
const DRAW_BYTES = { morpion: 1, puissance4: 3, pong: 3, echecs: 8 };
const MAX_PAID_PER_PAIR = 10; // parties payées par jour entre les deux mêmes joueurs (anti-triche)
const paidPairs = new Map();  // "jour|cidA|cidB" -> nombre de parties payées

function pushWallet(cid) { // met à jour le solde affiché sur toutes les pages du joueur
  const e = stats.get(cid);
  if (e) for (const [sid, c] of users) if (c === cid) writeSid(sid, 'wallet', { coins: e.coins });
}
const ADMIN_BALANCE = 1000000000; // solde affiché en mode admin
const inAdmin = (cid) => { const x = stats.get(cid); return !!(x && x.adm); }; // mode admin : le vrai solde est rangé dans x.adm.real
function addBytes(cid, name, n) {
  const e = walletOf(statEntry(cid, name));
  e.coins += n;
  saveStatsSoon();
  pushWallet(cid);
  return e;
}
function payGame(g, verified) {
  if (g.type === 'pfc') return; // la mise et le pot sont réglés par settlePfc
  const [a, b] = g.players;
  if (!verified[0] || !verified[1] || a.cid === b.cid) return;
  if ((g.reason === 'forfait' || g.reason === 'déconnexion') && Date.now() - g.startedAt < 30000) return;
  const pair = new Date().toISOString().slice(0, 10) + '|' + convKey(a.cid, b.cid);
  const n = paidPairs.get(pair) || 0;
  if (n >= MAX_PAID_PER_PAIR) return;
  paidPairs.set(pair, n + 1);
  g.reward = g.players.map((p, seat) => (g.winner === 'draw' ? DRAW_BYTES[g.type] : g.winner === seat ? WIN_BYTES[g.type] : 0));
  g.players.forEach((p, seat) => { if (g.reward[seat]) addBytes(p.cid, p.name, g.reward[seat]); });
}

// appelé à la fin de chaque partie à deux
function recordResult(g) {
  if (g.statsDone || g.players.length < 2 || (g.winner !== 0 && g.winner !== 1 && g.winner !== 'draw')) return;
  g.statsDone = true;
  if (Date.now() - g.startedAt < 6000) return; // parties « éclair » ignorées (anti-triche)
  // seuls comptent les joueurs dont l'identité a été vérifiée (clé secrète liée à leur cid)
  const verified = g.players.map((p) => { const id = identities.get(p.cid); return !!id && id.key === p.key; });
  const bump = (seat, kind) => { if (verified[seat] && !inAdmin(g.players[seat].cid)) { const e = statEntry(g.players[seat].cid, g.players[seat].name); e[kind][g.type] = (e[kind][g.type] || 0) + 1; } };
  if (g.winner === 'draw') { bump(0, 'd'); bump(1, 'd'); }
  else { bump(g.winner, 'w'); bump(1 - g.winner, 'l'); }
  payGame(g, verified);
  saveStatsSoon();
  broadcast('leaderboard', leaderboardView());
}

// ---------- BlockBlast (code partagé : joué dans le navigateur, rejoué par le serveur pour vérifier le score) ----------
function createBlockBlast() {
  var DEFS = [
    ['#'], ['##'], ['#', '#'], ['###'], ['#', '#', '#'], ['####'], ['#', '#', '#', '#'], ['#####'], ['#', '#', '#', '#', '#'],
    ['##', '##'], ['###', '###', '###'], ['###', '###'], ['##', '##', '##'],
    ['#.', '##'], ['.#', '##'], ['##', '#.'], ['##', '.#'],
    ['#..', '#..', '###'], ['..#', '..#', '###'], ['###', '#..', '#..'], ['###', '..#', '..#'],
    ['###', '.#.'], ['.#.', '###'], ['#.', '##', '#.'], ['.#', '##', '.#'],
    ['.##', '##.'], ['##.', '.##'], ['#.', '##', '.#'], ['.#', '##', '#.'],
  ];
  var SHAPES = DEFS.map(function (rows, i) {
    var cells = [];
    rows.forEach(function (row, r) { for (var c = 0; c < row.length; c++) if (row[c] === '#') cells.push([r, c]); });
    return { cells: cells, h: rows.length, w: rows[0].length, color: (i % 7) + 1 };
  });
  function rand(s) { // générateur pseudo-aléatoire déterministe : même graine = mêmes pièces
    s.rng = (s.rng + 0x6D2B79F5) >>> 0;
    var t = s.rng;
    t = Math.imul(t ^ (t >>> 15), t | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  }
  function fits(board, shape, r, c) {
    if (r < 0 || c < 0 || r + shape.h > 8 || c + shape.w > 8) return false;
    for (var i = 0; i < shape.cells.length; i++) if (board[(r + shape.cells[i][0]) * 8 + c + shape.cells[i][1]]) return false;
    return true;
  }
  function fitsAnywhere(board, shape) {
    for (var r = 0; r <= 8 - shape.h; r++) for (var c = 0; c <= 8 - shape.w; c++) if (fits(board, shape, r, c)) return true;
    return false;
  }
  function deal(s) { // 3 nouvelles pièces, dont au moins une peut être posée
    var tries = 0, idx;
    do {
      idx = [0, 1, 2].map(function () { return Math.floor(rand(s) * SHAPES.length); });
      tries++;
    } while (tries < 60 && !idx.some(function (k) { return fitsAnywhere(s.board, SHAPES[k]); }));
    s.pieces = idx;
  }
  function create(seed) {
    var s = { board: new Array(64).fill(0), pieces: [], rng: seed >>> 0, score: 0, combo: 0, over: false, moves: 0 };
    deal(s);
    return s;
  }
  function place(s, slot, r, c) { // renvoie null si le coup est impossible
    if (s.over) return null;
    var k = s.pieces[slot];
    if (k === undefined || k < 0) return null;
    var shape = SHAPES[k];
    if (!fits(s.board, shape, r, c)) return null;
    shape.cells.forEach(function (p) { s.board[(r + p[0]) * 8 + c + p[1]] = shape.color; });
    var before = s.board.slice(), clear = {}, lines = 0, i, j;
    for (i = 0; i < 8; i++) {
      var row = true, col = true;
      for (j = 0; j < 8; j++) { if (!s.board[i * 8 + j]) row = false; if (!s.board[j * 8 + i]) col = false; }
      if (row) { lines++; for (j = 0; j < 8; j++) clear[i * 8 + j] = 1; }
      if (col) { lines++; for (j = 0; j < 8; j++) clear[j * 8 + i] = 1; }
    }
    var cleared = Object.keys(clear).map(Number);
    cleared.forEach(function (x) { s.board[x] = 0; });
    var gained = shape.cells.length;
    if (lines) { s.combo++; gained += 10 * lines * lines + 10 * (s.combo - 1) * lines; } else s.combo = 0;
    s.score += gained;
    s.pieces[slot] = -1;
    s.moves++;
    if (s.pieces.every(function (x) { return x < 0; })) deal(s);
    s.over = !s.pieces.some(function (x) { return x >= 0 && fitsAnywhere(s.board, SHAPES[x]); });
    return { before: before, cleared: cleared, gained: gained, lines: lines };
  }
  return { SHAPES: SHAPES, create: create, place: place, fits: fits };
}
const BB = createBlockBlast();
const bbRuns = new Map(); // numéro de partie -> { cid, seed, at }

function handleBlockBlast(data) {
  const cid = String(data.cid || '');
  const id = identities.get(cid);
  if (!id || id.key !== String(data.key || '')) return { code: 403, body: { error: 'Identité inconnue, recharge la page.' } };
  const now = Date.now();
  for (const [run, v] of bbRuns) if (now - v.at > 6 * 3600 * 1000) bbRuns.delete(run);

  if (data.action === 'start') {
    if ([...bbRuns.values()].filter((v) => v.cid === cid).length >= 5) {
      for (const [run, v] of bbRuns) if (v.cid === cid) { bbRuns.delete(run); break; } // on libère la plus ancienne
    }
    const run = crypto.randomBytes(8).toString('hex');
    const seed = crypto.randomBytes(4).readUInt32LE(0);
    bbRuns.set(run, { cid, seed, at: now });
    return { code: 200, body: { run, seed } };
  }

  if (data.action === 'submit') {
    const info = bbRuns.get(String(data.run));
    const moves = data.moves;
    if (!info || info.cid !== cid || !Array.isArray(moves) || moves.length > 2000) return { code: 400, body: { error: 'Partie inconnue.' } };
    const state = BB.create(info.seed);
    for (const m of moves) { // le serveur rejoue chaque coup : un faux score est impossible
      if (!Array.isArray(m) || m.length !== 3 || !m.every(Number.isInteger) || !BB.place(state, m[0], m[1], m[2])) {
        bbRuns.delete(String(data.run));
        return { code: 400, body: { error: 'Partie invalide.' } };
      }
    }
    bbRuns.delete(String(data.run));
    const earned = Math.min(100, Math.floor(state.score / 3)); // 1 byte pour 3 points, 100 maximum par partie
    const e = addBytes(cid, id.name, earned);
    if (!inAdmin(cid) && state.score > e.bb) { e.bb = state.score; saveStatsSoon(); broadcast('leaderboard', leaderboardView()); }
    const rank = [...stats.values()].filter((x) => x.bb > e.bb).length + 1;
    return { code: 200, body: { score: state.score, best: e.bb, rank, earned, coins: e.coins } };
  }
  return { code: 400, body: {} };
}

// ---------- Flappy Bird (code partagé : joué dans le navigateur, rejoué par le serveur pour vérifier le score) ----------
// Le jeu avance par « ticks » de 1/60 s, sans aléatoire autre que la graine : mêmes appuis = même partie.
// Le navigateur envoie la liste des ticks où tu as sauté ; le serveur rejoue la partie et calcule le score ET les bytes gagnés.
function createFlappy() {
  var W = 360, H = 560, GROUND = 490;            // taille de la scène et hauteur du sol
  var BX = 90, R = 17;                           // position de l'oiseau et rayon de sa zone de choc
  var G = 0.42, FLAP = -7.2, MAXV = 10;          // gravité, force d'un saut, vitesse de chute max
  var SPEED = 2.6, PW = 58, GAP = 140, SPACING = 200, FIRST = 330; // tuyaux
  var LO = GAP / 2 + 50, HI = GROUND - GAP / 2 - 50;               // centre du trou : limites haute et basse
  function rand(s) {
    s.rng = (s.rng + 0x6D2B79F5) >>> 0;
    var t = s.rng;
    t = Math.imul(t ^ (t >>> 15), t | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  }
  function fill(s) { // fabrique les tuyaux à venir
    while (FIRST + s.made * SPACING < s.dist + W + SPACING) {
      var c = Math.max(LO, Math.min(HI, s.lastGap + Math.floor(rand(s) * 301) - 150));
      s.lastGap = c;
      s.pipes.push({ x: FIRST + s.made * SPACING, gap: c, passed: false });
      s.made++;
    }
  }
  function create(seed) {
    var s = { rng: seed >>> 0, y: 245, py: 245, vy: 0, dist: 0, pdist: 0, tick: 0, score: 0, over: false, pipes: [], made: 0, lastGap: 245 };
    fill(s);
    return s;
  }
  function hit(cx, cy, rx, ry, rw, rh) { // cercle contre rectangle
    var nx = Math.max(rx, Math.min(cx, rx + rw)), ny = Math.max(ry, Math.min(cy, ry + rh));
    var dx = cx - nx, dy = cy - ny;
    return dx * dx + dy * dy < R * R;
  }
  function step(s, flap) { // un tick de jeu
    if (s.over) return;
    if (flap) s.vy = FLAP;
    s.vy = Math.min(MAXV, s.vy + G);
    s.py = s.y; s.pdist = s.dist;
    s.y += s.vy;
    s.dist += SPEED;
    s.tick++;
    if (s.y < R) { s.y = R; if (s.vy < 0) s.vy = 0; } // plafond : on ne passe pas au-dessus
    fill(s);
    for (var i = 0; i < s.pipes.length; i++) {
      var p = s.pipes[i], sx = p.x - s.dist;
      if (!p.passed && sx + PW / 2 < BX) { p.passed = true; s.score++; }
      // collision continue : on teste 4 positions intermédiaires du trajet de ce tick (jamais de traversée d'un coin de tuyau)
      for (var k = 1; k <= 4 && !s.over; k++) {
        var cy = s.py + (s.y - s.py) * k / 4, px = p.x - (s.pdist + (s.dist - s.pdist) * k / 4);
        if (px - R < BX && BX < px + PW + R) {
          if (hit(BX, cy, px, 0, PW, p.gap - GAP / 2) || hit(BX, cy, px, p.gap + GAP / 2, PW, GROUND - (p.gap + GAP / 2))) s.over = true;
        }
      }
    }
    if (s.y + R >= GROUND) { s.y = GROUND - R; s.over = true; }
    while (s.pipes.length && s.pipes[0].x - s.dist + PW < -20) s.pipes.shift();
  }
  function replay(seed, flaps, ticks) { // rejoue une partie complète (utilisé par le serveur)
    var s = create(seed), fi = 0;
    for (var t = 0; t < ticks && !s.over; t++) {
      var f = false;
      if (fi < flaps.length && flaps[fi] === t) { f = true; fi++; }
      step(s, f);
    }
    return s;
  }
  return { W: W, H: H, GROUND: GROUND, BX: BX, R: R, PW: PW, GAP: GAP, SPEED: SPEED, create: create, step: step, replay: replay };
}
const FB = createFlappy();
const fbRuns = new Map(); // numéro de partie -> { cid, seed, at }

// Boutique : le serveur est seul juge des prix et des bytes (la monnaie ; impossible de se donner des skins).
// Pour changer un prix ou ajouter un skin : modifier cette liste (et la liste SKINS du navigateur dans index.html).
const FLAPPY_SKINS = { classique: 0, golden: 30, neon: 60, galaxy: 100, livreur: 120, feu: 150, glace: 150, diamant: 300, arcenciel: 500 };
// Multiplicateur de bytes gagnés à Flappy Bird selon le skin équipé (maximum ×2,5). Pour en changer : modifier cette liste.
const FLAPPY_MULT = { classique: 1, golden: 1.1, neon: 1.2, galaxy: 1.3, livreur: 1.4, feu: 1.5, glace: 1.5, diamant: 2, arcenciel: 2.5 };
const flappyMult = (skin) => FLAPPY_MULT[skin] || 1;
const isSkin = (id) => Object.prototype.hasOwnProperty.call(FLAPPY_SKINS, id);

function walletOf(e) { // remet d'aplomb la fiche d'un joueur (anciennes fiches sans bytes)
  if (typeof e.fb !== 'number') e.fb = 0;
  if (typeof e.coins !== 'number' || !(e.coins >= 0)) e.coins = 0;
  if (!e.welcome) { e.coins += 100; e.welcome = true; saveStatsSoon(); } // 100 bytes offerts, une seule fois
  e.owned = Array.isArray(e.owned) ? e.owned.filter(isSkin) : [];
  if (!e.owned.includes('classique')) e.owned.unshift('classique');
  if (typeof e.skin !== 'string' || !e.owned.includes(e.skin)) e.skin = 'classique';
  return e;
}
const walletView = (e) => ({ coins: e.coins, owned: e.owned, skin: e.skin, best: e.fb, prices: FLAPPY_SKINS, mults: FLAPPY_MULT });

function handleFlappy(data) {
  const cid = String(data.cid || '');
  const id = identities.get(cid);
  if (!id || id.key !== String(data.key || '')) return { code: 403, body: { error: 'Identité inconnue, recharge la page.' } };
  const now = Date.now();
  for (const [run, v] of fbRuns) if (now - v.at > 6 * 3600 * 1000) fbRuns.delete(run);
  const e = walletOf(statEntry(cid, id.name));

  if (data.action === 'wallet') return { code: 200, body: walletView(e) };

  if (data.action === 'start') {
    if ([...fbRuns.values()].filter((v) => v.cid === cid).length >= 5) {
      for (const [run, v] of fbRuns) if (v.cid === cid) { fbRuns.delete(run); break; } // on libère la plus ancienne
    }
    const run = crypto.randomBytes(8).toString('hex');
    const seed = crypto.randomBytes(4).readUInt32LE(0);
    fbRuns.set(run, { cid, seed, at: now });
    return { code: 200, body: { run, seed } };
  }

  if (data.action === 'submit') {
    const info = fbRuns.get(String(data.run));
    const flaps = data.flaps, ticks = data.ticks;
    if (!info || info.cid !== cid || !Array.isArray(flaps) || !Number.isInteger(ticks) || ticks < 1 || ticks > 108000 || flaps.length > 8000) {
      return { code: 400, body: { error: 'Partie inconnue.' } };
    }
    // sauts : entiers croissants, au moins 3 ticks (≈ 50 ms) entre deux sauts, tous dans la partie
    let last = -10;
    for (const f of flaps) {
      if (!Number.isInteger(f) || f < 0 || f >= ticks || f - last < 3) { fbRuns.delete(String(data.run)); return { code: 400, body: { error: 'Partie invalide.' } }; }
      last = f;
    }
    // on ne peut pas jouer plus vite que le temps réel (marge de 1,5 s)
    if (ticks * 1000 / 60 > now - info.at + 1500) { fbRuns.delete(String(data.run)); return { code: 400, body: { error: 'Partie invalide.' } }; }
    fbRuns.delete(String(data.run));
    const state = FB.replay(info.seed, flaps, ticks); // le serveur rejoue la partie : un faux score est impossible
    const mult = flappyMult(e.skin);                  // multiplicateur du skin équipé
    const earned = Math.round(state.score * mult);    // 1 byte par tuyau passé, multiplié par le skin
    e.coins += earned;
    if (!inAdmin(cid) && state.score > e.fb) { e.fb = state.score; broadcast('leaderboard', leaderboardView()); }
    saveStatsSoon();
    pushWallet(cid);
    const rank = [...stats.values()].filter((x) => (x.fb || 0) > e.fb).length + 1;
    return { code: 200, body: { score: state.score, best: e.fb, rank, earned, mult, coins: e.coins } };
  }

  if (data.action === 'buy') {
    const skin = String(data.skin || '');
    if (!isSkin(skin)) return { code: 400, body: { error: 'Skin inconnu.' } };
    if (e.owned.includes(skin)) return { code: 409, body: { error: 'Tu as déjà ce skin.' } };
    if (e.coins < FLAPPY_SKINS[skin]) return { code: 402, body: { error: 'Pas assez de bytes.', need: FLAPPY_SKINS[skin] - e.coins } };
    e.coins -= FLAPPY_SKINS[skin];
    e.owned.push(skin);
    e.skin = skin; // un skin acheté est équipé tout de suite
    saveStatsSoon();
    return { code: 200, body: walletView(e) };
  }

  if (data.action === 'equip') {
    const skin = String(data.skin || '');
    if (!isSkin(skin) || !e.owned.includes(skin)) return { code: 403, body: { error: 'Skin non possédé.' } };
    e.skin = skin;
    saveStatsSoon();
    return { code: 200, body: walletView(e) };
  }
  return { code: 400, body: {} };
}

// ---------- Casino : mises en bytes, tirages faits par le serveur ----------
const HORSE_ODDS = [2.4, 3.2, 4.5, 5.5, 7, 8.5, 10, 14]; // même ordre que HORSE_CONFIG dans index.html
const REDS = new Set([1, 3, 5, 7, 9, 12, 14, 16, 18, 19, 21, 23, 25, 27, 30, 32, 34, 36]);
const MAX_STAKE = 1000;
const isStake = (n) => Number.isInteger(n) && n >= 1 && n <= MAX_STAKE;
const random = () => crypto.randomInt(0, 1000000000) / 1000000000;

function horseOrder() { // tirage pondéré sans remise : petite cote = favori
  const remaining = HORSE_ODDS.map((odds, i) => ({ id: i + 1, odds })), order = [];
  while (remaining.length) {
    let pick = random() * remaining.reduce((a, h) => a + 1 / h.odds, 0), chosen = 0;
    for (let i = 0; i < remaining.length; i++) { pick -= 1 / remaining[i].odds; if (pick <= 0) { chosen = i; break; } }
    order.push(remaining.splice(chosen, 1)[0].id);
  }
  return order;
}
function podiumProbability(order) {
  let total = HORSE_ODDS.reduce((a, o) => a + 1 / o, 0), p = 1;
  for (const id of order) { const w = 1 / HORSE_ODDS[id - 1]; p *= w / total; total -= w; }
  return p;
}
function horsePayout(pick, stake, exact) {
  const [a, b, c] = pick;
  const p = exact ? podiumProbability(pick) : [[a, b, c], [a, c, b], [b, a, c], [b, c, a], [c, a, b], [c, b, a]].reduce((s, o) => s + podiumProbability(o), 0);
  return Math.round((stake * 0.85) / p);
}
function rouletteMultiplier(type, value, n) { // mise comprise
  if (type === 'number') return n === value ? 36 : 0;
  if (n === 0) return 0;
  if (type === 'dozen') return Math.ceil(n / 12) === value ? 3 : 0;
  const won = { red: REDS.has(n), black: !REDS.has(n), even: n % 2 === 0, odd: n % 2 === 1, low: n <= 18, high: n >= 19 }[type];
  return won ? 2 : 0;
}
function pokerDeck() {
  const ranks = ['2', '3', '4', '5', '6', '7', '8', '9', '10', 'J', 'Q', 'K', 'A'], suits = ['♠', '♥', '♦', '♣'], d = [];
  for (let v = 2; v <= 14; v++) for (let s = 0; s < 4; s++) d.push({ v, s, rank: ranks[v - 2], suit: suits[s] });
  for (let i = d.length - 1; i > 0; i--) { const j = crypto.randomInt(i + 1); [d[i], d[j]] = [d[j], d[i]]; }
  return d;
}
function pokerHand(cards) {
  const vals = cards.map((c) => c.v).sort((a, b) => b - a), counts = {};
  vals.forEach((v) => { counts[v] = (counts[v] || 0) + 1; });
  const groups = Object.entries(counts).map(([v, n]) => ({ v: Number(v), n })).sort((a, b) => b.n - a.n || b.v - a.v);
  const flush = cards.every((c) => c.s === cards[0].s);
  let straight = groups.length === 5 && vals[0] - vals[4] === 4;
  const wheel = vals.join() === '14,5,4,3,2';
  const tie = wheel ? [5] : groups.map((g) => g.v);
  if (wheel) straight = true;
  const [score, label] = straight && flush ? [8, 'Quinte flush'] : groups[0].n === 4 ? [7, 'Carré'] : groups[0].n === 3 && groups[1].n === 2 ? [6, 'Full']
    : flush ? [5, 'Couleur'] : straight ? [4, 'Quinte'] : groups[0].n === 3 ? [3, 'Brelan'] : groups[0].n === 2 && groups[1].n === 2 ? [2, 'Double paire']
      : groups[0].n === 2 ? [1, 'Paire'] : [0, 'Carte haute'];
  return { score, label, tie };
}
function comparePoker(a, b) {
  if (a.score !== b.score) return a.score > b.score ? 1 : -1;
  for (let i = 0; i < a.tie.length; i++) if (a.tie[i] !== b.tie[i]) return a.tie[i] > b.tie[i] ? 1 : -1;
  return 0;
}

function handleCasino(data) {
  const cid = String(data.cid || '');
  const id = identities.get(cid);
  if (!id || id.key !== String(data.key || '')) return { code: 403, body: { error: 'Identité inconnue, recharge la page.' } };
  const e = walletOf(statEntry(cid, id.name));
  const refuse = (error) => ({ code: 400, body: { error } });
  const play = (stake, payout, extra) => { // débit et gain en une seule fois
    e.coins += payout - stake;
    saveStatsSoon();
    return { code: 200, body: { ...extra, stake, payout, coins: e.coins } };
  };

  if (data.action === 'ranking') {
    const ranking = [...stats].map(([c, x]) => ({ me: c === cid, name: x.name, coins: (x.adm ? x.adm.real : x.coins) || 0 })).sort((a, b) => b.coins - a.coins);
    return { code: 200, body: { ranking: ranking.slice(0, 30), coins: e.coins } };
  }
  if (data.action === 'horses') {
    const pick = data.pick, stake = data.stake;
    if (!Array.isArray(pick) || pick.length !== 3 || new Set(pick).size !== 3 || !pick.every((n) => Number.isInteger(n) && n >= 1 && n <= 8) || !isStake(stake)) return refuse('Pari invalide.');
    if (stake > e.coins) return refuse('Pas assez de bytes.');
    const order = horseOrder(), podium = order.slice(0, 3);
    const exact = pick.every((n, i) => n === podium[i]);
    const unordered = !exact && pick.every((n) => podium.includes(n));
    return play(stake, exact || unordered ? horsePayout(pick, stake, exact) : 0, { order, exact, unordered });
  }
  if (data.action === 'roulette') {
    const bets = data.bets;
    const valid = (b) => b && isStake(b.stake) && (b.type === 'number' ? Number.isInteger(b.value) && b.value >= 0 && b.value <= 36
      : b.type === 'dozen' ? [1, 2, 3].includes(b.value) : ['red', 'black', 'even', 'odd', 'low', 'high'].includes(b.type));
    if (!Array.isArray(bets) || !bets.length || bets.length > 100 || !bets.every(valid)) return refuse('Mises invalides.');
    const stake = bets.reduce((a, b) => a + b.stake, 0);
    if (stake > e.coins) return refuse('Pas assez de bytes.');
    const result = crypto.randomInt(37);
    return play(stake, bets.reduce((a, b) => a + b.stake * rouletteMultiplier(b.type, b.value, result), 0), { result });
  }
  if (data.action === 'poker') {
    const stake = data.stake;
    if (!isStake(stake)) return refuse('Mise invalide.');
    if (stake > e.coins) return refuse('Pas assez de bytes.');
    const deck = pokerDeck(), player = deck.slice(0, 5), dealer = deck.slice(5, 10);
    const a = pokerHand(player), b = pokerHand(dealer), cmp = comparePoker(a, b);
    return play(stake, cmp > 0 ? Math.floor(stake * 1.9) : cmp === 0 ? stake : 0, { player, dealer, mine: a.label, theirs: b.label, cmp });
  }
  if (typeof data.action === 'string' && data.action.startsWith('mines_')) return handleMines(data, cid, e, refuse);
  if (typeof data.action === 'string' && data.action.startsWith('bj_')) return handleBlackjack(data, cid, e, refuse);
  if (typeof data.action === 'string' && data.action.startsWith('rr_')) return handleRussian(data, cid, e, refuse);
  return refuse('Action inconnue.');
}

// Annonce à tout le monde un gain net positif, une fois le coup terminé (toast « casino-win » de la page).
// Les réponses intermédiaires (Mines, roulette russe en cours) affichent un gain possible : elles ne comptent pas.
const CASINO_GAME_NAMES = { horses: 'Tiercé', roulette: 'Roulette', poker: 'Poker', mines: 'Mines', bj: 'Blackjack', rr: 'Roulette russe' };
let casinoRound = 0;
function announceCasinoWin(data, out) {
  if (out.code !== 200 || !out.body) return;
  const b = out.body, action = String(data.action || '');
  const finished = ['horses', 'roulette', 'poker'].includes(action) || b.cashed === true || b.done === true;
  if (!finished) return;
  const amount = b.payout - b.stake;
  if (!Number.isSafeInteger(amount) || amount <= 0) return;
  const id = identities.get(String(data.cid || ''));
  if (!id || inAdmin(String(data.cid || ''))) return;
  broadcast('casino-win', {
    roundId: Date.now().toString(36) + '-' + (++casinoRound), // unique même après un redémarrage du serveur
    playerName: id.name,
    amount,
    game: CASINO_GAME_NAMES[action.split('_')[0]] || 'Casino',
  });
}

// ---------- Dons : donner des bytes à n'importe quel joueur connu du serveur ----------
// Le serveur vérifie tout : identité de l'expéditeur, destinataire existant, solde suffisant. Le destinataire est prévenu en message privé.
function handleGive(data) {
  const cid = String(data.cid || '');
  const id = identities.get(cid);
  if (!id || id.key !== String(data.key || '')) return { code: 403, body: { error: 'Identité inconnue, recharge la page.' } };
  const e = walletOf(statEntry(cid, id.name));
  const fail = (code, error) => ({ code, body: { error } });

  if (data.action === 'list') { // tous les comptes connus (en ligne ou non), sauf moi
    const here = new Set(users.values());
    const players = [...identities].filter(([c]) => c !== cid).map(([c, v]) => ({ cid: c, name: v.name, online: here.has(c) }))
      .sort((a, b) => a.name.localeCompare(b.name, 'fr')).slice(0, 1000);
    return { code: 200, body: { players, coins: e.coins } };
  }

  if (data.action === 'send') {
    const to = String(data.to || ''), amount = data.amount;
    if (!identities.has(to)) return fail(404, 'Cette personne est introuvable.');
    if (to === cid) return fail(400, 'Tu ne peux pas te donner des bytes à toi-même.');
    if (!Number.isInteger(amount) || amount < 1 || amount > 1e9) return fail(400, 'Montant invalide.');
    if (amount > e.coins) return fail(402, 'Pas assez de bytes.');
    const target = walletOf(statEntry(to, nameOfCid(to)));
    e.coins -= amount;
    if (target.adm) target.adm.real += amount; else target.coins += amount; // en mode admin, le cadeau va sur le vrai solde
    // trace dans la conversation privée entre les deux personnes
    const k = convKey(cid, to), conv = dms.get(k) || [];
    const msg = { id: nextDmId++, from: { cid, name: nameOfCid(cid) }, to: { cid: to, name: nameOfCid(to) }, text: '🎁 ' + nameOfCid(cid) + ' a donné ' + amount + ' 💾 à ' + nameOfCid(to) + ' !', ts: Date.now() };
    conv.push(msg);
    if (conv.length > MAX_DM_HISTORY) conv.shift();
    dms.delete(k);
    dms.set(k, conv);
    if (dms.size > MAX_DM_CONVS) dms.delete(dms.keys().next().value);
    for (const [sid, c] of users) if (c === cid || c === to) writeSid(sid, 'dm', msg);
    saveStatsSoon();
    pushWallet(cid);
    pushWallet(to);
    return { code: 200, body: { coins: e.coins, to: nameOfCid(to), amount } };
  }
  return fail(400, 'Action inconnue.');
}

// ---------- Mines : grille 5 × 5, le serveur cache les bombes et calcule tout ----------
// La mise est débitée au départ. Chaque diamant trouvé fait monter le multiplicateur ; on encaisse quand on veut.
// Multiplicateur après k diamants = 0,97 × Π (25 − i) / (25 − mines − i) : 3 % d'avantage pour la maison.
const MINES_CELLS = 25;
const MINES_EDGE = 0.97;
const minesGames = new Map(); // cid -> { stake, count, mines: [cases], revealed: [cases], at }

function minesFactor(count, safe) {
  if (safe <= 0) return 1;
  let m = MINES_EDGE;
  for (let i = 0; i < safe; i++) m *= (MINES_CELLS - i) / (MINES_CELLS - count - i);
  return m;
}
const round2 = (x) => Math.floor(x * 100 + 1e-9) / 100;
function minesView(g) { // ce que le joueur a le droit de savoir : jamais la position des bombes
  const safe = g.revealed.length, left = MINES_CELLS - g.count - safe;
  const f = minesFactor(g.count, safe), nf = left > 0 ? minesFactor(g.count, safe + 1) : 0;
  return {
    stake: g.stake, count: g.count, revealed: g.revealed.slice(), safe, left,
    mult: round2(f), payout: safe ? Math.floor(g.stake * f) : 0,
    next: left > 0 ? round2(nf) : 0, nextPayout: left > 0 ? Math.floor(g.stake * nf) : 0,
  };
}
function minesShuffle() {
  const cells = Array.from({ length: MINES_CELLS }, (_, i) => i);
  for (let i = cells.length - 1; i > 0; i--) { const j = crypto.randomInt(i + 1); [cells[i], cells[j]] = [cells[j], cells[i]]; }
  return cells;
}
setInterval(() => { // parties abandonnées depuis plus de 3 h : supprimées (la mise est perdue)
  const now = Date.now();
  for (const [c, g] of minesGames) if (now - g.at > 3 * 3600 * 1000) minesGames.delete(c);
}, 10 * 60 * 1000);

function handleMines(data, cid, e, refuse) {
  const action = data.action;
  const g = minesGames.get(cid);

  if (action === 'mines_state') return { code: 200, body: { game: g ? minesView(g) : null, coins: e.coins } };

  if (action === 'mines_start') {
    if (g) return { code: 409, body: { error: 'Une partie est déjà en cours.', game: minesView(g) } };
    const stake = data.stake, count = data.count;
    if (!isStake(stake)) return refuse('Mise invalide.');
    if (!Number.isInteger(count) || count < 1 || count > MINES_CELLS - 1) return refuse('Nombre de mines invalide (1 à 24).');
    if (stake > e.coins) return refuse('Pas assez de bytes.');
    e.coins -= stake;
    const game = { stake, count, mines: minesShuffle().slice(0, count), revealed: [], at: Date.now() };
    minesGames.set(cid, game);
    saveStatsSoon();
    return { code: 200, body: { ...minesView(game), coins: e.coins } };
  }

  if (!g) return { code: 409, body: { error: 'Aucune partie en cours.' } };
  g.at = Date.now();

  if (action === 'mines_reveal') {
    const cell = data.cell;
    if (!Number.isInteger(cell) || cell < 0 || cell >= MINES_CELLS || g.revealed.includes(cell)) return refuse('Case invalide.');
    if (g.mines.includes(cell)) { // boum : la mise est perdue
      minesGames.delete(cid);
      return { code: 200, body: { boom: true, hit: cell, mines: g.mines, revealed: g.revealed, stake: g.stake, payout: 0, coins: e.coins } };
    }
    g.revealed.push(cell);
    if (g.revealed.length < MINES_CELLS - g.count) return { code: 200, body: { boom: false, ...minesView(g) } };
    return minesCashout(cid, g, e); // toutes les cases sûres sont ouvertes : encaissement automatique
  }

  if (action === 'mines_cashout') {
    if (!g.revealed.length) return refuse('Ouvre au moins une case avant d’encaisser.');
    return minesCashout(cid, g, e);
  }
  return refuse('Action inconnue.');
}

function minesCashout(cid, g, e) {
  const view = minesView(g);
  e.coins += view.payout;
  minesGames.delete(cid);
  saveStatsSoon();
  return { code: 200, body: { boom: false, cashed: true, cleared: view.left === 0, mines: g.mines, revealed: g.revealed, stake: g.stake, count: g.count, mult: view.mult, payout: view.payout, coins: e.coins } };
}

// ---------- Blackjack (comme au casino de GTA Online) ----------
// 6 jeux de cartes mélangés par le serveur. Blackjack payé 3:2, victoire ×2, égalité = mise rendue.
// Le croupier tire jusqu'à 17 et reste sur tous les 17. Le joueur peut tirer, rester ou doubler (2 premières cartes).
const bjGames = new Map(); // cid -> { stake, deck, player, dealer, doubled, at }

function bjDeck() {
  const ranks = ['A', '2', '3', '4', '5', '6', '7', '8', '9', '10', 'J', 'Q', 'K'], suits = ['♠', '♥', '♦', '♣'], d = [];
  for (let n = 0; n < 6; n++) for (let s = 0; s < 4; s++) for (let r = 0; r < 13; r++) d.push({ rank: ranks[r], suit: suits[s], s, v: r === 0 ? 11 : Math.min(10, r + 1) });
  for (let i = d.length - 1; i > 0; i--) { const j = crypto.randomInt(i + 1); [d[i], d[j]] = [d[j], d[i]]; }
  return d;
}
function bjScore(cards) { // l'as vaut 11, ou 1 si on dépasserait 21
  let total = cards.reduce((a, c) => a + c.v, 0), aces = cards.filter((c) => c.v === 11).length;
  while (total > 21 && aces) { total -= 10; aces--; }
  return { total, soft: aces > 0 };
}
const bjNatural = (cards) => cards.length === 2 && bjScore(cards).total === 21;
function bjView(g, e) { // ce que le joueur a le droit de voir : jamais la 2e carte du croupier
  const s = bjScore(g.player);
  return { stake: g.stake, player: g.player, dealer: [g.dealer[0], null], ptotal: s.total, psoft: s.soft, canDouble: g.player.length === 2 && e.coins >= g.stake, coins: e.coins };
}
function bjFinish(cid, g, e, outcome) {
  const payout = outcome === 'blackjack' ? Math.floor(g.stake * 2.5) : outcome === 'win' ? g.stake * 2 : outcome === 'push' ? g.stake : 0;
  e.coins += payout;
  bjGames.delete(cid);
  saveStatsSoon();
  return { code: 200, body: { done: true, outcome, player: g.player, dealer: g.dealer, ptotal: bjScore(g.player).total, dtotal: bjScore(g.dealer).total, stake: g.stake, doubled: !!g.doubled, payout, coins: e.coins } };
}
function bjStand(cid, g, e) {
  while (bjScore(g.dealer).total < 17) g.dealer.push(g.deck.pop());
  const p = bjScore(g.player).total, d = bjScore(g.dealer).total;
  return bjFinish(cid, g, e, d > 21 || p > d ? 'win' : p === d ? 'push' : 'lose');
}
setInterval(() => { // mains abandonnées depuis plus de 3 h : supprimées (la mise est perdue)
  const now = Date.now();
  for (const [c, g] of bjGames) if (now - g.at > 3 * 3600 * 1000) bjGames.delete(c);
}, 10 * 60 * 1000);

function handleBlackjack(data, cid, e, refuse) {
  const action = data.action;
  const g = bjGames.get(cid);

  if (action === 'bj_state') return { code: 200, body: { game: g ? bjView(g, e) : null, coins: e.coins } };

  if (action === 'bj_start') {
    if (g) return { code: 409, body: { error: 'Une main est déjà en cours.', game: bjView(g, e) } };
    const stake = data.stake;
    if (!isStake(stake)) return refuse('Mise invalide.');
    if (stake > e.coins) return refuse('Pas assez de bytes.');
    e.coins -= stake;
    const deck = bjDeck();
    const game = { stake, deck, player: [], dealer: [], doubled: false, at: Date.now() };
    game.player.push(deck.pop()); game.dealer.push(deck.pop()); game.player.push(deck.pop()); game.dealer.push(deck.pop());
    bjGames.set(cid, game);
    const pn = bjNatural(game.player), dn = bjNatural(game.dealer);
    if (pn || dn) return bjFinish(cid, game, e, pn && dn ? 'push' : pn ? 'blackjack' : 'lose'); // le croupier vérifie son blackjack tout de suite
    saveStatsSoon();
    return { code: 200, body: bjView(game, e) };
  }

  if (!g) return { code: 409, body: { error: 'Aucune main en cours.' } };
  g.at = Date.now();

  if (action === 'bj_hit') {
    g.player.push(g.deck.pop());
    const t = bjScore(g.player).total;
    if (t > 21) return bjFinish(cid, g, e, 'bust');
    if (t === 21) return bjStand(cid, g, e); // 21 : on reste automatiquement
    return { code: 200, body: bjView(g, e) };
  }
  if (action === 'bj_stand') return bjStand(cid, g, e);
  if (action === 'bj_double') {
    if (g.player.length !== 2) return refuse('Tu ne peux doubler qu’avec tes deux premières cartes.');
    if (e.coins < g.stake) return refuse('Pas assez de bytes pour doubler.');
    e.coins -= g.stake;
    g.stake *= 2;
    g.doubled = true;
    g.player.push(g.deck.pop());
    if (bjScore(g.player).total > 21) return bjFinish(cid, g, e, 'bust');
    return bjStand(cid, g, e);
  }
  return refuse('Action inconnue.');
}

// ---------- Roulette russe (bytes fictifs) : un barillet de 6 chambres, 1 à 5 balles cachées par le serveur ----------
// Chaque clic à vide fait monter le multiplicateur ; on encaisse quand on veut. Un BANG = la mise est perdue.
// Multiplicateur après k clics = 0,97 × Π (6 − i) / (6 − balles − i) : 3 % d'avantage pour la maison.
const RR_SLOTS = 6;
const rrGames = new Map(); // cid -> { stake, bullets, chambers: [6 booléens], pulls, at }

function rrFactor(bullets, k) {
  let m = k > 0 ? MINES_EDGE : 1;
  for (let i = 0; i < k; i++) m *= (RR_SLOTS - i) / (RR_SLOTS - bullets - i);
  return m;
}
function rrView(g) { // jamais la position des balles
  const left = RR_SLOTS - g.bullets - g.pulls;
  const f = rrFactor(g.bullets, g.pulls), nf = left > 0 ? rrFactor(g.bullets, g.pulls + 1) : 0;
  return {
    stake: g.stake, bullets: g.bullets, pulls: g.pulls, left, mult: round2(f), payout: g.pulls ? Math.floor(g.stake * f) : 0,
    next: left > 0 ? round2(nf) : 0, nextPayout: left > 0 ? Math.floor(g.stake * nf) : 0,
  };
}
setInterval(() => {
  const now = Date.now();
  for (const [c, g] of rrGames) if (now - g.at > 3 * 3600 * 1000) rrGames.delete(c);
}, 10 * 60 * 1000);

function rrCashout(cid, g, e) {
  const v = rrView(g);
  e.coins += v.payout;
  rrGames.delete(cid);
  saveStatsSoon();
  return { code: 200, body: { boom: false, cashed: true, cleared: v.left === 0, chambers: g.chambers, pulls: g.pulls, stake: g.stake, bullets: g.bullets, mult: v.mult, payout: v.payout, coins: e.coins } };
}

function handleRussian(data, cid, e, refuse) {
  const action = data.action;
  const g = rrGames.get(cid);

  if (action === 'rr_state') return { code: 200, body: { game: g ? rrView(g) : null, coins: e.coins } };

  if (action === 'rr_start') {
    if (g) return { code: 409, body: { error: 'Une partie est déjà en cours.', game: rrView(g) } };
    const stake = data.stake, bullets = data.bullets;
    if (!isStake(stake)) return refuse('Mise invalide.');
    if (!Number.isInteger(bullets) || bullets < 1 || bullets > RR_SLOTS - 1) return refuse('Nombre de balles invalide (1 à 5).');
    if (stake > e.coins) return refuse('Pas assez de bytes.');
    e.coins -= stake;
    const slots = [0, 1, 2, 3, 4, 5];
    for (let i = slots.length - 1; i > 0; i--) { const j = crypto.randomInt(i + 1); [slots[i], slots[j]] = [slots[j], slots[i]]; }
    const loaded = slots.slice(0, bullets);
    const game = { stake, bullets, chambers: Array.from({ length: RR_SLOTS }, (_, i) => loaded.includes(i)), pulls: 0, at: Date.now() };
    rrGames.set(cid, game);
    saveStatsSoon();
    return { code: 200, body: { ...rrView(game), coins: e.coins } };
  }

  if (!g) return { code: 409, body: { error: 'Aucune partie en cours.' } };
  g.at = Date.now();

  if (action === 'rr_pull') {
    if (g.chambers[g.pulls]) { // BANG : la mise est perdue
      rrGames.delete(cid);
      return { code: 200, body: { boom: true, hit: g.pulls, chambers: g.chambers, pulls: g.pulls, stake: g.stake, bullets: g.bullets, payout: 0, coins: e.coins } };
    }
    g.pulls++;
    if (g.pulls < RR_SLOTS - g.bullets) return { code: 200, body: { boom: false, ...rrView(g), coins: e.coins } };
    return rrCashout(cid, g, e); // toutes les chambres vides sont passées : encaissement automatique
  }
  if (action === 'rr_cashout') {
    if (!g.pulls) return refuse('Appuie au moins une fois sur la détente avant d’encaisser.');
    return rrCashout(cid, g, e);
  }
  return refuse('Action inconnue.');
}

// ---------- Dessin : une salle ouverte à tout le monde (aucune limite de joueurs) ----------
// Un joueur tiré au hasard dessine un mot tiré au hasard ; les autres tapent leur réponse.
// Le serveur garde le mot secret (seul le dessinateur le reçoit), valide les réponses et compte les points.
const DW_ROUND_MS = 80000;   // durée d'une manche
const DW_REVEAL_MS = 7000;   // pause où le mot est révélé
const DW_MAX_STROKES = 1500, DW_MAX_POINTS = 40000;
const DW_WORDS = [
  'chat', 'chien', 'cheval', 'vache', 'cochon', 'mouton', 'poule', 'canard', 'lapin', 'souris', 'éléphant', 'girafe', 'lion', 'tigre', 'singe', 'serpent',
  'grenouille', 'poisson', 'requin', 'baleine', 'dauphin', 'pingouin', 'hibou', 'papillon', 'abeille', 'araignée', 'escargot', 'tortue', 'crocodile',
  'kangourou', 'ours', 'loup', 'renard', 'fourmi', 'coccinelle', 'pieuvre', 'crabe', 'perroquet',
  'pizza', 'hamburger', 'frites', 'gâteau', 'glace', 'banane', 'pomme', 'fraise', 'cerise', 'citron', 'ananas', 'pastèque', 'carotte', 'tomate', 'fromage',
  'baguette', 'croissant', 'œuf', 'sandwich', 'spaghetti', 'chocolat', 'popcorn', 'bonbon', 'sushi', 'crêpe', 'donut',
  'téléphone', 'ordinateur', 'clavier', 'télévision', 'lampe', 'chaise', 'table', 'lit', 'canapé', 'porte', 'fenêtre', 'clé', 'ciseaux', 'parapluie',
  'lunettes', 'chapeau', 'chaussure', 'montre', 'horloge', 'guitare', 'piano', 'tambour', 'ballon', 'vélo', 'voiture', 'camion', 'avion', 'bateau', 'train',
  'fusée', 'hélicoptère', 'moto', 'trottinette', 'sac à dos', 'stylo', 'livre', 'cahier', 'crayon', 'gomme', 'règle', 'valise', 'bouteille', 'verre',
  'fourchette', 'couteau', 'cuillère', 'assiette', 'casserole', 'balai', 'bougie', 'ampoule', 'aimant', 'boussole', 'loupe', 'échelle', 'marteau', 'tente',
  'drapeau', 'couronne', 'épée', 'bouclier', 'trésor', 'cadeau',
  'soleil', 'lune', 'étoile', 'nuage', 'pluie', 'neige', 'arc-en-ciel', 'montagne', 'volcan', 'plage', 'île', 'forêt', 'arbre', 'fleur', 'cactus',
  'champignon', 'feuille', 'éclair', 'tornade', 'cascade',
  'maison', 'château', 'pont', 'école', 'hôpital', 'phare', 'pyramide', 'igloo', 'moulin', 'tour Eiffel',
  'robot', 'fantôme', 'dragon', 'sirène', 'pirate', 'vampire', 'zombie', 'squelette', 'cowboy', 'ninja', 'astronaute', 'clown', 'sorcière', 'père Noël',
  'bonhomme de neige', 'licorne', 'extraterrestre', 'super-héros', 'livreur',
];
const dwPlayers = new Map(); // cid -> { score, sids: Set, offlineAt, lastGuess }
const dw = {
  phase: 'waiting',   // waiting (pas assez de joueurs) · drawing · reveal
  round: 0, drawer: '', word: '', wordNorm: '', endsAt: 0, startedAt: 0,
  strokes: [], byId: new Map(), points: 0, found: new Map(), hints: new Set(), drawn: new Set(), recent: [], feed: [], reason: '', ver: 0,
};

const dwNorm = (s) => String(s).normalize('NFD').replace(/[̀-ͯ]/g, '').toLowerCase().replace(/œ/g, 'oe').replace(/æ/g, 'ae').replace(/[^a-z0-9]/g, '');
function dwMatches(guess) { // « le chat » compte comme « chat »
  const n = dwNorm(guess), w = dw.wordNorm;
  return !!n && (n === w || ['le', 'la', 'les', 'un', 'une', 'l', 'des', 'du', 'd'].some((a) => n === a + w));
}
function dwClose(guess) { // une lettre de différence : on encourage (réponse privée)
  const a = dwNorm(guess), b = dw.wordNorm;
  if (b.length < 4 || Math.abs(a.length - b.length) > 1 || !a) return false;
  let i = 0;
  while (i < a.length && i < b.length && a[i] === b[i]) i++;
  const restA = a.slice(i), restB = b.slice(i);
  return restA.slice(1) === restB || restA === restB.slice(1) || restA.slice(1) === restB.slice(1);
}

const dwOnline = () => [...dwPlayers].filter(([, p]) => p.sids.size > 0).map(([cid]) => cid);
const dwSids = (except) => { const out = []; for (const [cid, p] of dwPlayers) if (cid !== except) out.push(...p.sids); return out; };
function dwSend(event, data, exceptCid) { for (const sid of dwSids(exceptCid)) writeSid(sid, event, data); }
const dwCount = () => ({ n: dwOnline().length, phase: dw.phase });
const dwBroadcastCount = () => broadcast('dcount', dwCount());

function dwMask() { // « _ _ _  _ _ » : les lettres déjà dévoilées en indice sont affichées
  return [...dw.word].map((ch, i) => (/[a-zA-Z0-9À-ſ]/.test(ch) ? (dw.hints.has(i) ? ch : '_') : ch));
}
function dwView(cid) {
  const players = [...dwPlayers]
    .filter(([, p]) => p.sids.size > 0)
    .map(([c, p]) => ({ cid: c, name: nameOfCid(c), score: p.score, found: dw.found.has(c), drawer: c === dw.drawer }))
    .sort((a, b) => b.score - a.score || a.name.localeCompare(b.name));
  const reveal = dw.phase === 'reveal' || (dw.phase === 'drawing' && cid === dw.drawer);
  return {
    phase: dw.phase, round: dw.round, ver: dw.ver, drawer: dw.drawer, drawerName: dw.drawer ? nameOfCid(dw.drawer) : '',
    mask: dw.phase === 'waiting' ? [] : dwMask(), word: reveal ? dw.word : '', reason: dw.reason,
    left: dw.phase === 'waiting' ? 0 : Math.max(0, dw.endsAt - Date.now()), total: dw.phase === 'reveal' ? DW_REVEAL_MS : DW_ROUND_MS,
    players, me: { found: dw.found.has(cid), pts: dw.found.get(cid) || 0 },
  };
}
function dwBroadcastState() {
  for (const [cid, p] of dwPlayers) for (const sid of p.sids) writeSid(sid, 'dstate', dwView(cid));
}
function dwSay(msg) { // message du fil de discussion de la salle
  dw.feed.push(msg);
  if (dw.feed.length > 60) dw.feed.shift();
  dwSend('dmsg', msg);
}

function dwPickWord() {
  let w;
  for (let i = 0; i < 20; i++) {
    w = DW_WORDS[Math.floor(Math.random() * DW_WORDS.length)];
    if (!dw.recent.includes(w)) break;
  }
  dw.recent.push(w);
  if (dw.recent.length > 60) dw.recent.shift();
  return w;
}
function dwStartRound() {
  const online = dwOnline();
  if (online.length < 2) { dw.phase = 'waiting'; dw.drawer = ''; dw.reason = ''; dwBroadcastState(); dwBroadcastCount(); return; }
  let candidates = online.filter((c) => !dw.drawn.has(c));
  if (!candidates.length) { // tout le monde a dessiné : nouveau tour, sans redonner la main au dernier dessinateur
    dw.drawn.clear();
    candidates = online.filter((c) => c !== dw.drawer);
    if (!candidates.length) candidates = online;
  }
  dw.drawer = candidates[Math.floor(Math.random() * candidates.length)];
  dw.drawn.add(dw.drawer);
  dw.word = dwPickWord();
  dw.wordNorm = dwNorm(dw.word);
  dw.round++;
  dw.ver++;
  dw.phase = 'drawing';
  dw.reason = '';
  dw.strokes = [];
  dw.byId.clear();
  dw.points = 0;
  dw.found = new Map();
  dw.hints = new Set();
  dw.startedAt = Date.now();
  dw.endsAt = dw.startedAt + DW_ROUND_MS;
  dwSay({ k: 'sys', text: '🎨 Manche ' + dw.round + ' : ' + nameOfCid(dw.drawer) + ' dessine !' });
  dwBroadcastState();
  dwBroadcastCount();
}
function dwEndRound(reason) {
  if (dw.phase !== 'drawing') return;
  dw.phase = 'reveal';
  dw.reason = reason;
  dw.endsAt = Date.now() + DW_REVEAL_MS;
  dwSay({ k: 'sys', text: reason + ' Le mot était « ' + dw.word + ' ».' });
  saveStatsSoon();
  broadcast('leaderboard', leaderboardView());
  dwBroadcastState();
  dwBroadcastCount();
}
function dwAddScore(cid, pts) {
  const p = dwPlayers.get(cid);
  if (!p || pts <= 0) return;
  p.score += pts;
  const id = identities.get(cid);
  if (id) { const e = addBytes(cid, id.name, Math.max(1, Math.round(pts / 10))); if (!inAdmin(cid)) e.dr = (e.dr || 0) + pts; } // 1 byte pour 10 points // points cumulés au classement « Dessin »
}

function dwTick() {
  const now = Date.now();
  for (const [cid, p] of dwPlayers) {
    if (p.sids.size === 0 && now - p.offlineAt > 300000) dwPlayers.delete(cid); // oublié après 5 min d'absence
  }
  const online = dwOnline();
  if (dw.phase === 'waiting') { if (online.length >= 2) dwStartRound(); return; }
  if (dw.phase === 'reveal') { if (now >= dw.endsAt) dwStartRound(); return; }
  // phase « drawing »
  const drawer = dwPlayers.get(dw.drawer);
  if (!drawer || (drawer.sids.size === 0 && now - drawer.offlineAt > 8000)) return dwEndRound('Le dessinateur est parti.');
  const guessers = online.filter((c) => c !== dw.drawer);
  if (!guessers.length) return dwEndRound('Il n’y a plus assez de joueurs.');
  if (guessers.every((c) => dw.found.has(c))) return dwEndRound('Tout le monde a trouvé !');
  if (now >= dw.endsAt) return dwEndRound('Temps écoulé !');
  // indices : une lettre à 40 % puis à 70 % du temps (mots de 4 lettres et plus)
  const letters = [...dw.word].map((ch, i) => (/[a-zA-Z0-9À-ſ]/.test(ch) ? i : -1)).filter((i) => i >= 0);
  const wanted = letters.length < 4 ? 0 : (now - dw.startedAt) / DW_ROUND_MS >= 0.7 ? 2 : (now - dw.startedAt) / DW_ROUND_MS >= 0.4 ? 1 : 0;
  if (dw.hints.size < wanted) {
    const hidden = letters.filter((i) => !dw.hints.has(i));
    dw.hints.add(hidden[Math.floor(Math.random() * hidden.length)]);
    dwBroadcastState();
  }
}
setInterval(dwTick, 500);

function dwForgetSid(sid) { // une page se déconnecte : elle quitte la salle
  for (const [cid, p] of dwPlayers) {
    if (!p.sids.delete(sid)) continue;
    if (p.sids.size === 0) {
      p.offlineAt = Date.now();
      dwSay({ k: 'sys', text: nameOfCid(cid) + ' est parti.' });
      dwBroadcastState();
      dwBroadcastCount();
    }
  }
}

function handleDessin(data) {
  const cid = String(data.cid || '');
  const ident = identities.get(cid);
  if (!ident || ident.key !== String(data.key || '')) return { code: 403, body: { error: 'Identité inconnue, recharge la page.' } };
  const sidRaw = String(data.sid || '');
  const sid = /^[a-z0-9]{6,32}$/.test(sidRaw) ? sidRaw : '';
  const action = String(data.action || '');
  const now = Date.now();

  if (action === 'join') {
    if (!sid || !sseBySid.has(sid)) return { code: 400, body: {} };
    let p = dwPlayers.get(cid);
    const fresh = !p || p.sids.size === 0;
    if (!p) { p = { score: 0, sids: new Set(), offlineAt: 0, lastGuess: 0 }; dwPlayers.set(cid, p); }
    p.sids.add(sid);
    p.offlineAt = 0;
    if (fresh) dwSay({ k: 'sys', text: ident.name + ' a rejoint la salle.' });
    writeSid(sid, 'dsnap', { feed: dw.feed.slice(-30), strokes: dw.strokes, state: dwView(cid) }); // l'état complet, dessin compris
    dwBroadcastState();
    dwBroadcastCount();
    return { code: 204 };
  }

  const p = dwPlayers.get(cid);
  if (action === 'leave') {
    if (p && sid && p.sids.has(sid)) dwForgetSid(sid);
    return { code: 204 };
  }
  if (!p || p.sids.size === 0) return { code: 409, body: { error: 'Rejoins la salle d’abord.' } };

  if (action === 'guess') {
    if (dw.phase !== 'drawing' || cid === dw.drawer || dw.found.has(cid)) return { code: 409, body: {} };
    const text = String(data.text || '').trim().slice(0, 60);
    if (!text) return { code: 400, body: {} };
    if (now - p.lastGuess < 350) return { code: 429, body: {} };
    p.lastGuess = now;
    if (dwMatches(text)) {
      const pts = 50 + Math.round((100 * Math.max(0, dw.endsAt - now)) / DW_ROUND_MS); // plus on est rapide, plus on gagne
      dw.found.set(cid, pts);
      dwAddScore(cid, pts);
      dwAddScore(dw.drawer, 25); // le dessinateur gagne aussi quand on le devine
      dwSay({ k: 'found', name: ident.name });
      dwBroadcastState();
      return { code: 200, body: { ok: true, pts } };
    }
    dwSay({ k: 'guess', name: ident.name, text });
    return { code: 200, body: { ok: false, close: dwClose(text) } };
  }

  // actions du dessinateur : stroke (traits), undo (annuler le dernier), clear (tout effacer)
  if (cid !== dw.drawer || dw.phase !== 'drawing') return { code: 403, body: {} };
  if (action === 'stroke') {
    const id = Number(data.id), c = Number(data.c), w = Number(data.w);
    if (!Number.isInteger(id) || id < 1 || id > 2e9 || !Number.isInteger(c) || c < 0 || c > 15 || !Number.isInteger(w) || w < 0 || w > 3) return { code: 400, body: {} };
    if (!Array.isArray(data.pts) || !data.pts.length || data.pts.length > 80) return { code: 400, body: {} };
    const pts = [];
    for (const pt of data.pts) {
      if (!Array.isArray(pt) || !Number.isFinite(pt[0]) || !Number.isFinite(pt[1])) return { code: 400, body: {} };
      pts.push([Math.max(0, Math.min(1000, Math.round(pt[0]))), Math.max(0, Math.min(750, Math.round(pt[1])))]);
    }
    let s = dw.byId.get(id);
    if (!s) {
      if (dw.strokes.length >= DW_MAX_STROKES) return { code: 413, body: {} };
      s = { id, c, w, pts: [] };
      dw.strokes.push(s);
      dw.byId.set(id, s);
    }
    if (dw.points + pts.length > DW_MAX_POINTS) return { code: 413, body: {} };
    s.pts.push(...pts);
    dw.points += pts.length;
    dwSend('dstroke', { id, c: s.c, w: s.w, pts }, cid);
    return { code: 204 };
  }
  if (action === 'undo') {
    const s = dw.strokes.pop();
    if (s) { dw.byId.delete(s.id); dw.points -= s.pts.length; dwSend('dundo', { id: s.id }, cid); }
    return { code: 204 };
  }
  if (action === 'clear') {
    dw.strokes = [];
    dw.byId.clear();
    dw.points = 0;
    dwSend('dclear', {}, cid);
    return { code: 204 };
  }
  return { code: 400, body: {} };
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

// ---------- American Life · Nova Bay : ville partagée en temps réel ----------
// Les positions viennent des joueurs (affichage seulement). L'argent, l'inventaire, les achats,
// les voitures et les missions sont décidés ici : impossible de se créditer depuis le navigateur.
// La sauvegarde de chaque joueur est rangée dans sa fiche du classement (champ « al »).
const AL = {
  START: { cash: 500, bank: 1000, energy: 100, inv: { sandwich: 1, soda: 1 }, cars: [], outfit: 'bleu', job: null, workAt: 0, look: 0, kos: 0, deaths: 0 },
  MAX_STACK: 20, MAX_SLOTS: 16, TICK_MS: 100, STALE_MS: 8000, GIVE_RANGE: 8, CITY: 150,
  ITEMS: {
    sandwich: { name: 'Sandwich', icon: '🥪', price: 15, energy: 25, shop: 'market' },
    soda: { name: 'Soda', icon: '🥤', price: 6, energy: 10, shop: 'market' },
    cafe: { name: 'Café', icon: '☕', price: 4, energy: 8, shop: 'market' },
    burger: { name: 'Burger', icon: '🍔', price: 22, energy: 40, shop: 'market' },
    pizza: { name: 'Pizza', icon: '🍕', price: 30, energy: 55, shop: 'market' },
    fleurs: { name: 'Bouquet de fleurs', icon: '💐', price: 40, energy: 0, shop: 'market' },
    lunettes: { name: 'Lunettes de soleil', icon: '🕶️', price: 120, energy: 0, shop: 'mode' },
    casquette: { name: 'Casquette', icon: '🧢', price: 60, energy: 0, shop: 'mode' },
    montre: { name: 'Montre de luxe', icon: '⌚', price: 2500, energy: 0, shop: 'mode' },
  },
  OUTFITS: {
    bleu: { name: 'T-shirt bleu', color: '#2f6fd0', price: 0 },
    rouge: { name: 'Sweat rouge', color: '#c8333b', price: 80 },
    vert: { name: 'Veste verte', color: '#2f9a5b', price: 120 },
    noir: { name: 'Costume noir', color: '#1d2027', price: 450 },
    blanc: { name: 'Chemise blanche', color: '#e9edf2', price: 150 },
    or: { name: 'Veste dorée', color: '#d4a73c', price: 1500 },
  },
  CARS: {
    citadine: { name: 'Citadine Bolt', price: 0, speed: 30, color: '#3a7bd5' },
    pickup: { name: 'Pick-up Ranger', price: 0, speed: 33, color: '#8a5a32' },
    berline: { name: 'Berline Prestige', price: 0, speed: 38, color: '#1f2430' },
    moto: { name: 'Moto Falco', price: 0, speed: 42, color: '#d9342b' },
    sport: { name: 'Sportive Vortex', price: 0, speed: 48, color: '#d9342b' },
    // véhicules 3D détaillés (modèles glTF servis depuis al/models/)
    scooter: { name: 'Scooter Urbano 125', price: 0, speed: 26, color: '#c9ced6', kind: 'bike' },
    cross: { name: 'Moto-cross Dune 250', price: 0, speed: 40, color: '#f26a10', kind: 'bike' },
    cruiser: { name: 'Cruiser Liberty', price: 0, speed: 40, color: '#161616', kind: 'bike' },
    sportbike: { name: 'Moto Strada RR', price: 0, speed: 58, color: '#1f5fd1', kind: 'bike' },
    jet: { name: 'Chasseur F-90 Talon', price: 0, speed: 104, color: '#8a9db3', kind: 'jet' },
    suv: { name: 'SUV Trailmaster', price: 0, speed: 36, color: '#4c5d4a' },
    supercar: { name: 'Supercar Aurum', price: 0, speed: 56, color: '#f2b705' },
    police: { name: 'Interceptor de police', price: 0, speed: 44, color: '#ffffff' },
    ambulance: { name: 'Ambulance', price: 0, speed: 34, color: '#f4f4f2' },
    van: { name: 'Fourgon utilitaire', price: 0, speed: 34, color: '#e9edf2' },
    bus: { name: 'Bus urbain', price: 0, speed: 16, color: '#f2c80f' },
    rue: { name: 'Break familial', price: 0, speed: 24, color: '#6b8e5a' },
  },
  WORK_PAY: 90, WORK_COOLDOWN: 45000, MOTEL_PRICE: 60,
};
const alPlayers = new Map(); // cid -> { name, x, y, z, yaw, s, car, outfit, at }
const alStreams = new Set();
let alChatId = 1;

function alProfile(cid, name) {
  const e = walletOf(statEntry(cid, name));
  if (!e.al || typeof e.al !== 'object') { e.al = JSON.parse(JSON.stringify(AL.START)); saveStatsSoon(); }
  const p = e.al;
  for (const [k, v] of Object.entries(AL.START)) if (p[k] === undefined) p[k] = JSON.parse(JSON.stringify(v));
  return p;
}
const alView = (p) => ({ cash: p.cash, bank: p.bank, energy: Math.round(p.energy), inv: p.inv, cars: Object.keys(AL.CARS), outfit: p.outfit, owned: Array.isArray(p.owned) ? p.owned : ['bleu'], job: p.job ? { x: p.job.x, z: p.job.z, reward: p.job.reward, deadline: p.job.deadline, kind: p.job.kind || 'colis' } : null, look: Number.isInteger(p.look) ? p.look : 0 });
const alSlots = (inv) => Object.values(inv).filter((n) => n > 0).length;
function alAddItem(p, id, n) {
  const have = p.inv[id] || 0;
  if (!have && alSlots(p.inv) >= AL.MAX_SLOTS) return 'Ton inventaire est plein.';
  if (have + n > AL.MAX_STACK) return 'Tu ne peux pas porter plus de ' + AL.MAX_STACK + ' ' + AL.ITEMS[id].name.toLowerCase() + '.';
  p.inv[id] = have + n;
  return '';
}
function alSend(event, data) {
  const payload = 'event: ' + event + '\ndata: ' + JSON.stringify(data) + '\n\n';
  for (const res of alStreams) res.write(payload);
}
function alSendTo(cid, event, data) {
  const payload = 'event: ' + event + '\ndata: ' + JSON.stringify(data) + '\n\n';
  for (const res of alStreams) if (res.alCid === cid) res.write(payload);
}
const alNum = (v, min, max) => (Number.isFinite(v) ? Math.max(min, Math.min(max, v)) : 0);
const TAXI_SPOTS = [ // courses de taxi : plage, jetée, grande roue, carrefours
  [0, 205], [-40, 290], [52, 238], [-70, 205], [70, 205], [0, 170], [-120, 10], [120, -10], [10, -120], [-10, 120], [-130, -130], [130, 130],
];
const DELIVERY_SPOTS = [ // trottoirs devant les immeubles (coordonnées du monde)
  [-120, 10], [-92, -10], [-64, 10], [64, -10], [92, 10], [120, -10], [10, -120], [-10, -92], [10, -64], [-10, 64], [10, 92], [-10, 120],
  [-130, -130], [130, 130], [-130, 130], [130, -130],
];


// ---------- combat entre joueurs : tout est décidé ici, le client ne peut qu'« essayer » un coup ----------
const CB = {
  HP: 100, HEAD: 1.8, KO_MS: 5000, PROT_MS: 4000, REGEN_AFTER: 8000,
  PUNCH: { dmg: 9, reach: 2.2, cd: 340 }, KICK: { dmg: 14, reach: 2.7, cd: 600 },
  GUN: { 1: { dmg: 16, cd: 150, range: 70, mag: 17, rel: 1300 }, 2: { dmg: 11, cd: 70, range: 110, mag: 30, rel: 1800 } },
  SPAWNS: [[14, 14], [0, 170], [-70, 205], [70, 205], [10, -64], [-10, 64], [-92, -10], [92, 10], [-64, 10], [64, -10], [200, 0], [-200, 0], [-405, 24], [400, 0], [0, -175], [0, -400]],
};
let alBoxes = []; // murs de la ville : [x0, x1, z0, z1, hauteur], exportés depuis le monde du client
try { alBoxes = JSON.parse(fs.readFileSync(path.join(__dirname, 'al', 'boxes.json'), 'utf8')); } catch { alBoxes = []; }
function alRayBox(ox, oy, oz, dx, dy, dz, b, maxT) {
  let t0 = 0, t1 = maxT;
  const sl = (p, d, lo, hi) => { if (Math.abs(d) < 1e-9) return p >= lo && p <= hi; let a = (lo - p) / d, c = (hi - p) / d; if (a > c) { const t = a; a = c; c = t; } if (a > t0) t0 = a; if (c < t1) t1 = c; return t0 <= t1; };
  return sl(ox, dx, b[0], b[1]) && sl(oy, dy, 0, b[4]) && sl(oz, dz, b[2], b[3]) ? t0 : Infinity;
}
function alWallDist(ox, oy, oz, dx, dy, dz, maxT) { // distance jusqu'au premier mur ou au sol
  let best = maxT;
  for (const b of alBoxes) { const t = alRayBox(ox, oy, oz, dx, dy, dz, b, best); if (t < best) best = t; }
  if (dy < -1e-6) { const t = -oy / dy; if (t > 0 && t < best) best = t; }
  return best;
}
function alRaySphere(ox, oy, oz, dx, dy, dz, cx, cy, cz, r) {
  const x = ox - cx, y = oy - cy, z = oz - cz, b = x * dx + y * dy + z * dz, c = x * x + y * y + z * z - r * r, disc = b * b - c;
  if (disc < 0) return Infinity; const t = -b - Math.sqrt(disc); return t >= 0 ? t : Infinity;
}
function alRayCyl(ox, oy, oz, dx, dy, dz, cx, cz, r, y0, y1) {
  const a = dx * dx + dz * dz; if (a < 1e-9) return Infinity;
  const fx = ox - cx, fz = oz - cz, b = fx * dx + fz * dz, c = fx * fx + fz * fz - r * r, disc = b * b - a * c;
  if (disc < 0) return Infinity; const sq = Math.sqrt(disc);
  for (const t of [(-b - sq) / a, (-b + sq) / a]) if (t >= 0) { const y = oy + dy * t; if (y >= y0 && y <= y1) return t; }
  return Infinity;
}
const alCrouched = (p) => (p.emo % 10) === 8;
function alVulnerable(p, now) { return !p.car && !(p.koUntil > now) && !(p.protUntil > now) && !(p.dodgeUntil > now); }
function alDamage(aCid, att, vCid, vic, dmg, kind, hs, dx, dz) {
  const now = Date.now();
  if (!alVulnerable(vic, now)) return false;
  att.protUntil = 0; // attaquer met fin à la protection
  if (vic.bl && kind !== 'car') dmg = Math.max(1, Math.round(dmg * 0.4)); // garde levée : -60 % de dégâts
  vic.hp = Math.max(0, vic.hp - dmg); vic.lastHurt = now;
  const ko = vic.hp <= 0;
  if (ko) {
    vic.koUntil = now + CB.KO_MS;
    const ap = stats.get(aCid), vp = stats.get(vCid);
    if (ap && ap.al && aCid !== vCid) ap.al.kos = (ap.al.kos || 0) + 1;
    if (vp && vp.al) vp.al.deaths = (vp.al.deaths || 0) + 1;
    saveStatsSoon();
    alSend('chat', { id: alChatId++, sys: true, text: '🥊 ' + att.name + ' a mis KO ' + vic.name + '.' });
  }
  alSend('hit', { a: aCid, v: vCid, dmg, hp: Math.round(vic.hp), k: kind, hs: hs ? 1 : 0, ko: ko ? 1 : 0, dx: Math.round(dx * 100) / 100, dz: Math.round(dz * 100) / 100 });
  return true;
}
function alRespawn(cid, p) {
  const sp = CB.SPAWNS[Math.floor(Math.random() * CB.SPAWNS.length)];
  p.hp = CB.HP; p.koUntil = 0; p.protUntil = Date.now() + CB.PROT_MS; p.x = sp[0]; p.z = sp[1]; p.y = 0; p.car = null; p.emo = 0;
  alSend('resp', { cid, x: sp[0], z: sp[1] });
}
setInterval(() => { // réapparitions et régénération lente
  const now = Date.now();
  for (const [cid, p] of alPlayers) {
    if (p.koUntil && now >= p.koUntil) alRespawn(cid, p);
    else if (!(p.koUntil > now) && p.hp < CB.HP && now - (p.lastHurt || 0) > CB.REGEN_AFTER) p.hp = Math.min(CB.HP, p.hp + 0.5);
  }
}, 250);
function alCombat(a, data, cid, live) {
  const now = Date.now();
  if (!live || live.hp === undefined) return { code: 204 };
  if (live.koUntil > now || live.car) return { code: 204 };
  if (a === 'hit') {
    const C = data.k === 'kick' ? CB.KICK : CB.PUNCH, kind = data.k === 'kick' ? 'kick' : 'punch';
    if (now - (live.atkAt || 0) < C.cd * 0.8) return { code: 204 };
    live.atkAt = now; live.protUntil = 0;
    const fx = Math.sin(live.yaw), fz = Math.cos(live.yaw);
    let best = null, bd = C.reach + 0.8;
    for (const [vCid, v] of alPlayers) {
      if (vCid === cid || !alVulnerable(v, now) || now - v.at > AL.STALE_MS) continue;
      const dx = v.x - live.x, dz = v.z - live.z, d = Math.hypot(dx, dz);
      if (d > bd || Math.abs(v.y - live.y) > 1.6 || (dx * fx + dz * fz) / (d || 1) < 0.2) continue;
      if (d > 0.3 && alWallDist(live.x, 1.2, live.z, dx / d, 0, dz / d, d) < d - 0.3) continue; // un mur entre vous
      best = [vCid, v, dx, dz, d]; bd = d;
    }
    if (best) { const [vCid, v, dx, dz, d] = best; alDamage(cid, live, vCid, v, C.dmg, kind, false, dx / (d || 1), dz / (d || 1)); }
    return { code: 204 };
  }
  if (a === 'reload') {
    const G = CB.GUN[data.w]; if (!G) return { code: 204 };
    live.ammo = live.ammo || {}; if ((live.ammo[data.w] ?? G.mag) < G.mag && !(live.relUntil > now)) { live.relUntil = now + G.rel; live.relW = data.w; }
    return { code: 204 };
  }
  if (a === 'shoot') {
    const w = Number(data.w), G = CB.GUN[w]; if (!G) return { code: 204 };
    live.ammo = live.ammo || {};
    if (live.relUntil && now >= live.relUntil) { live.ammo[live.relW] = CB.GUN[live.relW].mag; live.relUntil = 0; }
    if (live.relUntil > now) return { code: 204 };
    if (!live.ammo[w] && live.ammo[w] !== 0) live.ammo[w] = G.mag;
    if (live.ammo[w] <= 0) { live.relUntil = now + G.rel; live.relW = w; return { code: 204 }; }
    if (now - (live.shotAt || 0) < G.cd * 0.7) return { code: 204 };
    live.shotAt = now; live.protUntil = 0; live.ammo[w]--;
    let ox = Number(data.ox), oy = Number(data.oy), oz = Number(data.oz), dx = Number(data.dx), dy = Number(data.dy), dz = Number(data.dz);
    if (![ox, oy, oz, dx, dy, dz].every(Number.isFinite)) return { code: 204 };
    if (Math.hypot(ox - live.x, oz - live.z) > 4.5 || oy < 0.2 || oy > 6) { ox = live.x; oy = live.y + 1.5; oz = live.z; }
    const l = Math.hypot(dx, dy, dz); if (l < 0.5) return { code: 204 }; dx /= l; dy /= l; dz /= l;
    const wall = alWallDist(ox, oy, oz, dx, dy, dz, G.range);
    let bt = wall, bv = null, hs = false;
    for (const [vCid, v] of alPlayers) {
      if (vCid === cid || now - v.at > AL.STALE_MS || v.car || v.koUntil > now) continue;
      const cr = alCrouched(v), top = v.y + (cr ? 1.2 : 1.75);
      const th = alRaySphere(ox, oy, oz, dx, dy, dz, v.x, v.y + (cr ? 1.1 : 1.6), v.z, 0.26);
      const tb = alRayCyl(ox, oy, oz, dx, dy, dz, v.x, v.z, 0.42, v.y, top);
      const t = Math.min(th, tb);
      if (t < bt) { bt = t; bv = [vCid, v]; hs = th <= tb; }
    }
    if (bv) alDamage(cid, live, bv[0], bv[1], Math.round(G.dmg * (hs ? CB.HEAD : 1)), w === 2 ? 'ak' : 'glock', hs, dx, dz);
    const r1 = (n) => Math.round(n * 10) / 10;
    alSend('shot', { a: cid, w, ox: r1(ox), oy: r1(oy), oz: r1(oz), ex: r1(ox + dx * bt), ey: r1(oy + dy * bt), ez: r1(oz + dz * bt), h: bv ? 1 : 0 });
    return { code: 204 };
  }
  return { code: 204 };
}

setInterval(() => { // instantané de la ville, 10 fois par seconde, seulement s'il y a du monde
  if (!alStreams.size) return;
  const now = Date.now(), list = [];
  for (const [cid, p] of alPlayers) {
    if (now - p.at > AL.STALE_MS) { alPlayers.delete(cid); continue; }
    list.push([cid, p.name, Math.round(p.x * 10) / 10, Math.round(p.y * 10) / 10, Math.round(p.z * 10) / 10, Math.round(p.yaw * 100) / 100, Math.round(p.s * 10) / 10, p.car, p.outfit, p.look || 0, p.emo || 0, p.hp === undefined ? CB.HP : Math.round(p.hp), p.koUntil > now || p.hp <= 0 ? 1 : p.protUntil > now ? 2 : 0, p.bl ? 1 : 0]);
  }
  alSend('snap', { t: now, p: list });
}, AL.TICK_MS);
setInterval(() => { // l'énergie baisse doucement pendant qu'on joue (1 point toutes les 40 s)
  const now = Date.now();
  for (const [cid, p] of alPlayers) {
    if (now - p.at > AL.STALE_MS) continue;
    const e = stats.get(cid);
    if (e && e.al && e.al.energy > 0) { e.al.energy = Math.max(0, e.al.energy - 1); saveStatsSoon(); }
  }
}, 40000);

function handleAL(data) {
  const cid = String(data.cid || '');
  const id = identities.get(cid);
  if (!id || id.key !== String(data.key || '')) return { code: 403, body: { error: 'Identité inconnue, recharge la page.' } };
  const p = alProfile(cid, id.name);
  const ok = (extra = {}) => ({ code: 200, body: { ...extra, me: alView(p) } });
  const fail = (error) => ({ code: 400, body: { error, me: alView(p) } });
  const done = (msg, extra) => { saveStatsSoon(); return ok({ msg, ...extra }); };
  const a = String(data.action || '');
  const live = alPlayers.get(cid);

  if (a === 'join') {
    alPlayers.set(cid, { name: id.name, x: 14, y: 0, z: 14, yaw: 0, s: 0, car: null, outfit: AL.OUTFITS[p.outfit] ? AL.OUTFITS[p.outfit].color : '#2f6fd0', at: Date.now(), hp: CB.HP, koUntil: 0, protUntil: Date.now() + 3000, lastHurt: 0 });
    return ok({ catalog: { items: AL.ITEMS, outfits: AL.OUTFITS, cars: AL.CARS, motel: AL.MOTEL_PRICE, work: AL.WORK_PAY }, name: id.name, cid });
  }
  if (a === 'state') {
    const car = data.car && AL.CARS[data.car.m] ? { m: data.car.m, c: /^#[0-9a-f]{6}$/i.test(data.car.c) ? data.car.c : AL.CARS[data.car.m].color } : null;
    const outfit = AL.OUTFITS[p.outfit] ? AL.OUTFITS[p.outfit].color : '#2f6fd0';
    const prev = live || {};
    const nowS = Date.now();
    const air = car && AL.CARS[car.m].kind === 'jet'; // l'avion vole plus haut, plus vite et un peu au-delà de la ville
    const nx = alNum(data.x, air ? -600 : -540, air ? 600 : 540), nz = alNum(data.z, air ? -600 : -540, air ? 680 : 320);
    const np = {
      name: id.name, x: nx, y: alNum(data.y, 0, air ? 300 : 40), z: nz,
      yaw: alNum(data.yaw, -100, 100), s: alNum(data.s, air ? -120 : -60, air ? 120 : 60), car, outfit, look: Number.isInteger(p.look) ? p.look : 0, emo: Math.max(0, Math.min(39, Math.floor(Number(data.emo) || 0))), at: nowS,
      hp: prev.hp === undefined ? CB.HP : prev.hp, koUntil: prev.koUntil || 0, protUntil: prev.name ? (prev.protUntil || 0) : nowS + 3000, lastHurt: prev.lastHurt || 0,
      atkAt: prev.atkAt || 0, shotAt: prev.shotAt || 0, dodgeUntil: prev.dodgeUntil || 0, dodgeAt: prev.dodgeAt || 0, bl: (data.bl && !car) ? 1 : 0, ammo: prev.ammo, relUntil: prev.relUntil || 0, relW: prev.relW,
    };
    if (np.koUntil > nowS) np.bl = 0;
    if (np.koUntil > nowS) { np.x = prev.x; np.z = prev.z; np.car = null; } // à terre : on ne bouge plus
    alPlayers.set(cid, np);
    if (np.car && Math.abs(np.s) > 7 && np.koUntil <= nowS) { // un véhicule lancé renverse les piétons
      for (const [vCid, v] of alPlayers) {
        if (vCid === cid || v.car || !alVulnerable(v, nowS) || nowS - (v.carHitAt || 0) < 800) continue;
        const dx = v.x - np.x, dz = v.z - np.z, d = Math.hypot(dx, dz);
        if (d < 2.0 && Math.abs(v.y - np.y) < 2) { v.carHitAt = nowS; alDamage(cid, np, vCid, v, Math.min(45, Math.round(Math.abs(np.s) * 1.3)), 'car', false, dx / (d || 1), dz / (d || 1)); }
      }
    }
    if (!prev.name) alSend('chat', { id: alChatId++, sys: true, text: id.name + ' est arrivé à Nova Bay.' });
    return { code: 204 };
  }
  if (a === 'dodge') { // esquive : brève invulnérabilité, 1,4 s de récupération
    if (!live || live.car || live.koUntil > Date.now()) return { code: 204 };
    const t = Date.now(); if (t - (live.dodgeAt || 0) < 1300) return { code: 204 };
    live.dodgeAt = t; live.dodgeUntil = t + 380; return { code: 204 };
  }
  if (a === 'binds') { // touches personnalisées du joueur, rangées dans son profil
    if (data.set && typeof data.set === 'object' && !Array.isArray(data.set)) {
      const out = {}; let n = 0;
      for (const k of Object.keys(data.set)) {
        if (!/^[a-z0-9_]{1,24}$/i.test(k) || ++n > 60) continue;
        const v = data.set[k]; if (!Array.isArray(v)) continue;
        const arr = v.slice(0, 3).map((x) => (typeof x === 'string' && /^[A-Za-z0-9]{0,20}$/.test(x) ? x : ''));
        while (arr.length < 3) arr.push(''); out[k] = arr;
      }
      if (JSON.stringify(out).length > 2500) return fail('Trop de réglages.');
      if (Object.keys(out).length) p.binds = out; else delete p.binds; saveStatsSoon();
      return ok({ binds: p.binds || null });
    }
    return ok({ binds: p.binds || null });
  }
  if (a === 'hit' || a === 'shoot' || a === 'reload') return alCombat(a, data, cid, live);
  if (a === 'look') { // apparence du personnage : un entier compact (peau, coiffure, couleurs…)
    const n = Number(data.look);
    if (!Number.isInteger(n) || n < 0 || n > 0x3fffff) return fail('Look invalide.');
    p.look = n; if (live) live.look = n; saveStatsSoon();
    return ok();
  }
  if (a === 'leave') { alPlayers.delete(cid); return { code: 204 }; }
  if (a === 'chat') {
    const text = String(data.text || '').replace(/[\u0000-\u001f\u007f‪-‮⁦-⁩]/g, '').trim().slice(0, 140);
    if (!text) return fail('Message vide.');
    alSend('chat', { id: alChatId++, cid, name: id.name, text });
    return { code: 204 };
  }
  if (a === 'buy') {
    const item = AL.ITEMS[data.item], n = Number.isInteger(data.n) ? data.n : 1;
    if (!item || n < 1 || n > AL.MAX_STACK) return fail('Article inconnu.');
    const cost = item.price * n;
    if (p.cash < cost) return fail('Pas assez de liquide (' + cost + ' $). Passe à la banque.');
    const err = alAddItem(p, data.item, n);
    if (err) return fail(err);
    p.cash -= cost;
    return done('Acheté : ' + item.icon + ' ' + item.name + (n > 1 ? ' ×' + n : '') + ' (−' + cost + ' $)');
  }
  if (a === 'use') {
    const item = AL.ITEMS[data.item];
    if (!item || !(p.inv[data.item] > 0)) return fail('Tu n’as pas cet objet.');
    if (!item.energy) return fail('Cet objet ne se consomme pas. Tu peux l’offrir à quelqu’un !');
    if (p.energy >= 100) return fail('Tu n’as pas faim.');
    p.inv[data.item]--;
    if (!p.inv[data.item]) delete p.inv[data.item];
    p.energy = Math.min(100, p.energy + item.energy);
    return done(item.icon + ' Miam ! +' + item.energy + ' énergie');
  }
  if (a === 'drop') {
    if (!(p.inv[data.item] > 0)) return fail('Tu n’as pas cet objet.');
    p.inv[data.item]--;
    if (!p.inv[data.item]) delete p.inv[data.item];
    return done('Objet jeté.');
  }
  if (a === 'give') { // donner de l'argent ou un objet à un joueur juste à côté
    const to = String(data.to || '');
    const other = alPlayers.get(to), meNow = alPlayers.get(cid);
    if (!other || !meNow || to === cid) return fail('Cette personne n’est pas dans la ville.');
    if (Math.hypot(other.x - meNow.x, other.z - meNow.z) > AL.GIVE_RANGE) return fail('Approche-toi de ' + other.name + ' pour lui donner quelque chose.');
    const target = alProfile(to, other.name);
    if (data.item) {
      const item = AL.ITEMS[data.item];
      if (!item || !(p.inv[data.item] > 0)) return fail('Tu n’as pas cet objet.');
      const err = alAddItem(target, data.item, 1);
      if (err) return fail(other.name + ' ne peut pas le prendre : ' + err.toLowerCase());
      p.inv[data.item]--;
      if (!p.inv[data.item]) delete p.inv[data.item];
      alSendTo(to, 'gift', { from: id.name, text: id.name + ' t’a offert ' + item.icon + ' ' + item.name, me: alView(target) });
      return done('Tu as offert ' + item.icon + ' ' + item.name + ' à ' + other.name);
    }
    const amount = data.amount;
    if (!Number.isInteger(amount) || amount < 1 || amount > 1e7) return fail('Montant invalide.');
    if (p.cash < amount) return fail('Pas assez de liquide.');
    p.cash -= amount;
    target.cash += amount;
    alSendTo(to, 'gift', { from: id.name, text: id.name + ' t’a donné ' + amount + ' $', me: alView(target) });
    return done('Tu as donné ' + amount + ' $ à ' + other.name);
  }
  if (a === 'bank') {
    const amount = data.amount;
    if (!Number.isInteger(amount) || amount < 1 || amount > 1e9) return fail('Montant invalide.');
    if (data.op === 'deposit') {
      if (p.cash < amount) return fail('Tu n’as pas autant de liquide.');
      p.cash -= amount; p.bank += amount;
      return done('Dépôt de ' + amount + ' $ effectué.');
    }
    if (data.op === 'withdraw') {
      if (p.bank < amount) return fail('Solde insuffisant.');
      p.bank -= amount; p.cash += amount;
      return done('Retrait de ' + amount + ' $ effectué.');
    }
    return fail('Opération inconnue.');
  }
  if (a === 'work') {
    const wait = p.workAt + AL.WORK_COOLDOWN - Date.now();
    if (wait > 0) return fail('Reviens dans ' + Math.ceil(wait / 1000) + ' s pour un nouveau service.');
    if (p.energy < 10) return fail('Trop fatigué pour travailler. Mange quelque chose !');
    p.workAt = Date.now(); p.energy -= 10; p.bank += AL.WORK_PAY;
    return done('Service terminé : +' + AL.WORK_PAY + ' $ sur ton compte.');
  }
  if (a === 'job_start') { // livraison de colis, ou course de taxi (au volant d'une voiture)
    if (p.job) return fail('Tu as déjà une mission en cours.');
    if (!meNowOk(live)) return fail('Entre dans la ville d’abord.');
    const taxi = data.kind === 'taxi';
    if (taxi && !live.car) return fail('Pour faire le taxi, monte dans une voiture.');
    const spots = (taxi ? TAXI_SPOTS : DELIVERY_SPOTS).filter(([x, z]) => Math.hypot(x - live.x, z - live.z) > 70);
    if (!spots.length) return fail('Aucune mission disponible ici, déplace-toi.');
    const [tx, tz] = spots[crypto.randomInt(spots.length)];
    const dist = Math.hypot(tx - live.x, tz - live.z);
    const reward = taxi ? Math.round(80 + dist * 1.6) : Math.round(60 + dist * 1.1);
    p.job = { x: tx, z: tz, reward, kind: taxi ? 'taxi' : 'colis', startedAt: Date.now(), minMs: Math.round((dist / 55) * 1000), deadline: Date.now() + 180000 };
    return done(taxi ? '🚕 Client à bord ! Dépose-le au point jaune (' + reward + ' $).' : '📦 Colis chargé ! Livre-le au point jaune sur la carte (' + reward + ' $).');
  }
  if (a === 'job_done') {
    const j = p.job;
    if (!j) return fail('Aucune livraison en cours.');
    if (Date.now() > j.deadline) { p.job = null; return done('⏱️ Trop tard, le client a annulé la livraison.'); }
    if (!meNowOk(live) || Math.hypot(live.x - j.x, live.z - j.z) > 9) return fail('Tu n’es pas encore au point de livraison.');
    if (Date.now() - j.startedAt < j.minMs) return fail('Hmm, tu es arrivé bien trop vite…');
    p.job = null; p.cash += j.reward;
    return done('✅ Livraison réussie : +' + j.reward + ' $ !');
  }
  if (a === 'job_cancel') { p.job = null; return done('Livraison abandonnée.'); }
  if (a === 'sleep') {
    if (p.cash < AL.MOTEL_PRICE) return fail('Pas assez de liquide (' + AL.MOTEL_PRICE + ' $).');
    p.cash -= AL.MOTEL_PRICE; p.energy = 100;
    return done('😴 Bien dormi ! Énergie au maximum.');
  }
  if (a === 'outfit') {
    const o = AL.OUTFITS[data.outfit];
    if (!o) return fail('Tenue inconnue.');
    p.owned = Array.isArray(p.owned) ? p.owned : ['bleu'];
    if (!p.owned.includes(data.outfit)) {
      if (p.cash < o.price) return fail('Pas assez de liquide (' + o.price + ' $).');
      p.cash -= o.price; p.owned.push(data.outfit);
    }
    p.outfit = data.outfit;
    if (live) live.outfit = o.color;
    return done('👕 Tu portes maintenant : ' + o.name);
  }
  if (a === 'buycar') {
    const c = AL.CARS[data.car];
    if (!c) return fail('Modèle inconnu.');
    // tous les véhicules sont gratuits : rien n'est débité, le modèle est simplement disponible au garage
    if (!p.cars.includes(data.car)) p.cars.push(data.car);
    return done('🚗 Félicitations ! La ' + c.name + ' est à toi. Elle t’attend au garage.');
  }
  return fail('Action inconnue.');
}
const meNowOk = (live) => !!live && Date.now() - live.at < AL.STALE_MS;

// derrière Render, l'IP du visiteur est dans X-Forwarded-For (sinon tout le monde aurait la même)
function clientIp(req) {
  const forwarded = String(req.headers['x-forwarded-for'] || '').split(',')[0].trim();
  return forwarded || req.socket.remoteAddress;
}

function tooFast(req, kind = 'msg', gap = 400, who = '') {
  // limite par personne (clé / page) quand on la connaît : au lycée, toute la classe partage souvent la même IP
  const id = (who ? 'w:' + String(who).slice(0, 64) : clientIp(req)) + kind; // chaque action a son propre délai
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
    res.write('event: avatars\ndata: ' + JSON.stringify([...avatars]) + '\n\n');
    res.write('event: chatname\ndata: ' + JSON.stringify(chatName) + '\n\n');
    res.write('event: bg\ndata: ' + JSON.stringify(background) + '\n\n');
    res.write('event: video\ndata: ' + JSON.stringify(videoSnapshot()) + '\n\n');
    res.write('event: gages\ndata: ' + JSON.stringify(gages) + '\n\n');
    res.write('event: games\ndata: ' + JSON.stringify(lobbyList()) + '\n\n');
    res.write('event: leaderboard\ndata: ' + JSON.stringify(leaderboardView()) + '\n\n');
    res.write('event: dcount\ndata: ' + JSON.stringify(dwCount()) + '\n\n');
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
      if (tooFast(req, 'msg', 400, data.key)) { res.writeHead(429); return res.end(); }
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
    if (tooFast(req, 'msg', 400, meta.key)) return refuse(429);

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
      if (tooFast(req, 'hello', 150, data.sid)) { res.writeHead(429); return res.end(); }
      const sid = String(data.sid || '');
      const cid = String(data.cid || '');
      const key = String(data.key || '');
      if (!/^[a-z0-9]{6,32}$/.test(sid) || !sseBySid.has(sid)) { res.writeHead(400); return res.end(); }
      if (!/^[a-z0-9]{6,40}$/.test(cid) || !/^[a-z0-9]{8,64}$/.test(key)) { res.writeHead(400); return res.end(); }
      const known = identities.get(cid);
      if (known && known.key !== key) { res.writeHead(403); return res.end(); } // quelqu'un d'autre utilise déjà ce cid
      const name = String(data.name || 'Anonyme').trim().slice(0, 20) || 'Anonyme';
      identities.set(cid, { key, name });
      if (!known || known.name !== name) saveStatsSoon();
      renameStat(cid, name);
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
      if (tooFast(req, 'dm', 300, data.sid)) { res.writeHead(429); return res.end(); }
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
      if (tooFast(req, 'game', 15, data.key)) { res.writeHead(429); return res.end(); }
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

  // BlockBlast : le même code de jeu est servi au navigateur (partie jouée en local) et rejoué par le serveur (score vérifié)
  if (req.method === 'GET' && url === '/blockblast.js') {
    res.writeHead(200, { 'Content-Type': 'text/javascript; charset=utf-8', 'Cache-Control': 'no-cache' });
    return res.end('window.BB=(' + createBlockBlast.toString() + ')();');
  }
  if (req.method === 'POST' && url === '/blockblast') {
    readJson(req, res, (data) => {
      if (tooFast(req, 'bb', 100, data.key)) { res.writeHead(429); return res.end(); }
      const out = handleBlockBlast(data);
      res.writeHead(out.code, { 'Content-Type': 'application/json' });
      res.end(JSON.stringify(out.body || {}));
    });
    return;
  }

  // Flappy Bird : même principe que BlockBlast (code partagé + partie rejouée par le serveur), plus les bytes (la monnaie) et la boutique
  if (req.method === 'GET' && url === '/pong.js') {
    res.writeHead(200, { 'Content-Type': 'application/javascript; charset=utf-8', 'Cache-Control': 'no-cache' });
    return res.end('window.PG=(' + createPong.toString() + ')();');
  }
  if (req.method === 'GET' && url === '/flappy.js') {
    res.writeHead(200, { 'Content-Type': 'text/javascript; charset=utf-8', 'Cache-Control': 'no-cache' });
    return res.end('window.FB=(' + createFlappy.toString() + ')();');
  }
  if (req.method === 'POST' && url === '/flappy') {
    readJson(req, res, (data) => {
      if (tooFast(req, 'fb', 80, data.key)) { res.writeHead(429); return res.end(); }
      const out = handleFlappy(data);
      res.writeHead(out.code, { 'Content-Type': 'application/json' });
      res.end(JSON.stringify(out.body || {}));
    });
    return;
  }

  // dons de bytes entre joueurs
  if (req.method === 'POST' && url === '/give') {
    readJson(req, res, (data) => {
      const isList = data.action === 'list';
      if (tooFast(req, isList ? 'givel' : 'give', isList ? 300 : 600, data.key)) { res.writeHead(429); return res.end(); }
      const out = handleGive(data);
      res.writeHead(out.code, { 'Content-Type': 'application/json' });
      res.end(JSON.stringify(out.body));
    });
    return;
  }

  // casino : mises et tirages
  if (req.method === 'POST' && url === '/casino') {
    readJson(req, res, (data) => {
      const fastGame = typeof data.action === 'string' && /^(mines|bj|rr)_/.test(data.action); // les clics de Mines s'enchaînent vite
      const kind = data.action === 'ranking' ? 'casinor' : fastGame ? 'casinom' : 'casino';
      if (tooFast(req, kind, data.action === 'ranking' ? 100 : fastGame ? 120 : 500, data.key)) { res.writeHead(429); return res.end(); }
      const out = handleCasino(data);
      announceCasinoWin(data, out);
      res.writeHead(out.code, { 'Content-Type': 'application/json' });
      res.end(JSON.stringify(out.body));
    });
    return;
  }

  // Dessin : rejoindre la salle, tracer, deviner (limites par personne : au lycée, toute la classe partage souvent la même IP)
  if (req.method === 'POST' && url === '/dessin') {
    readJson(req, res, (data) => {
      const act = String(data.action || '');
      // les traits ne sont pas limités ici (plafonds de points et de traits dans handleDessin)
      if (act !== 'stroke' && tooFast(req, 'dw' + act, act === 'guess' ? 250 : 30, data.key)) { res.writeHead(429); return res.end(); }
      const out = handleDessin(data);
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

  // roue des gages : lancer (pour tout le monde), ajouter / retirer un gage
  if (req.method === 'POST' && url === '/roue') {
    readJson(req, res, (data) => {
      if (tooFast(req, 'roue', 300)) { res.writeHead(429); return res.end(); }
      const action = String(data.action || '');
      if (action === 'spin') {
        const now = Date.now();
        if (now < roueBusyUntil) { res.writeHead(409); return res.end(); } // une roue tourne déjà
        roueBusyUntil = now + ROUE_MS;
        const n = ROUE_NAMES.length;
        const target = ROUE_NAMES.indexOf(ROUE_TARGET);
        // la roue passe d'abord sur quelqu'un de n'importe où ailleurs (jamais trop près de la cible), puis finit sur la cible
        const decoy = (target + 3 + Math.floor(Math.random() * (n - 5))) % n;
        broadcast('roue', {
          id: nextRoueId++,
          by: String(data.name || 'Anonyme').trim().slice(0, 20) || 'Anonyme',
          names: ROUE_NAMES, target, decoy,
          turns: 5 + Math.floor(Math.random() * 3),
          j1: (Math.random() - 0.5) * 0.6, j2: (Math.random() - 0.5) * 0.6,
          gage: gages.length ? gages[Math.floor(Math.random() * gages.length)] : '',
        });
      } else if (action === 'add') {
        const text = String(data.text || '').trim().slice(0, 80);
        if (!text || gages.length >= 50 || gages.includes(text)) { res.writeHead(400); return res.end(); }
        gages.push(text);
        saveGages();
        broadcast('gages', gages);
      } else if (action === 'del') {
        const i = gages.indexOf(String(data.text || ''));
        if (i < 0) { res.writeHead(404); return res.end(); }
        gages.splice(i, 1);
        saveGages();
        broadcast('gages', gages);
      } else {
        res.writeHead(400);
        return res.end();
      }
      res.writeHead(204);
      res.end();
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

  // photo de profil : chacun ne peut changer que la sienne (clé secrète liée à son cid)
  if (req.method === 'POST' && url === '/avatar') {
    readJson(req, res, (data) => {
      if (tooFast(req, 'avatar', 1500, data.key)) { res.writeHead(429); return res.end(); }
      const cid = String(data.cid || '');
      const id = identities.get(cid);
      if (!id || id.key !== String(data.key || '')) { res.writeHead(403); return res.end(); }
      const image = String(data.image || '');
      if (image && (image.length > MAX_AVATAR || !IMAGE_RE.test(image))) { res.writeHead(400); return res.end(); }
      if (image && !avatars.has(cid) && avatars.size >= MAX_AVATARS) avatars.delete(avatars.keys().next().value);
      if (image) avatars.set(cid, image); else avatars.delete(cid); // image vide = retirer sa photo
      saveAvatar(cid, image);
      fs.writeFile(AVATAR_FILE, JSON.stringify([...avatars]), () => {});
      broadcast('avatar', { cid, image });
      res.writeHead(204);
      res.end();
    });
    return;
  }

  // American Life : flux temps réel de la ville (positions publiques, pas de secret dedans)
  const texMatch = req.method === 'GET' && /^\/al\/tex\/([a-z0-9_-]+)\.jpg$/.exec(url); // textures PBR du jeu (CC0, liste blanche de noms)
  if (texMatch) {
    const fp = path.join(__dirname, 'al', 'tex', texMatch[1] + '.jpg');
    fs.stat(fp, (err, st) => {
      if (err || !st.isFile()) { res.writeHead(404); return res.end('Texture introuvable'); }
      res.writeHead(200, { 'Content-Type': 'image/jpeg', 'Content-Length': st.size, 'Cache-Control': 'public, max-age=86400' });
      fs.createReadStream(fp).pipe(res);
    });
    return;
  }
  const modelMatch = req.method === 'GET' && /^\/al\/models\/([a-z0-9_-]+)\.glb$/.exec(url); // modèles 3D des véhicules (liste blanche de noms)
  if (modelMatch) {
    const fp = path.join(__dirname, 'al', 'models', modelMatch[1] + '.glb');
    fs.stat(fp, (err, st) => {
      if (err || !st.isFile()) { res.writeHead(404); return res.end('Modèle introuvable'); }
      res.writeHead(200, { 'Content-Type': 'model/gltf-binary', 'Content-Length': st.size, 'Cache-Control': 'public, max-age=86400' });
      fs.createReadStream(fp).pipe(res);
    });
    return;
  }
  if (req.method === 'GET' && url === '/al/stream') {
    res.writeHead(200, { 'Content-Type': 'text/event-stream', 'Cache-Control': 'no-cache', Connection: 'keep-alive' });
    res.write('retry: 2000\n\n');
    const c = new URL(req.url, 'http://x').searchParams.get('cid') || '';
    res.alCid = /^[a-z0-9]{6,40}$/.test(c) ? c : '';
    alStreams.add(res);
    req.on('close', () => {
      alStreams.delete(res);
      if (res.alCid && ![...alStreams].some((r) => r.alCid === res.alCid) && alPlayers.has(res.alCid)) {
        const name = alPlayers.get(res.alCid).name;
        alPlayers.delete(res.alCid);
        alSend('chat', { id: alChatId++, sys: true, text: name + ' a quitté la ville.' });
      }
    });
    return;
  }
  if (req.method === 'POST' && url === '/al') {
    readJson(req, res, (data) => {
      const act = String(data.action || '');
      const gap = act === 'state' ? 50 : act === 'chat' ? 700 : act === 'shoot' ? 55 : act === 'hit' ? 110 : 150;
      if (tooFast(req, 'al' + (act === 'state' ? 's' : act === 'chat' ? 'c' : act === 'shoot' || act === 'hit' ? 'f' : 'a'), gap, data.key)) { res.writeHead(429); return res.end(); }
      const out = handleAL(data);
      if (out.code === 204) { res.writeHead(204); return res.end(); }
      res.writeHead(out.code, { 'Content-Type': 'application/json' });
      res.end(JSON.stringify(out.body));
    });
    return;
  }

  // renommer le chat pour tout le monde (avec le code si ADMIN_CODE est défini)
  if (req.method === 'POST' && url === '/chatname') {
    readJson(req, res, (data) => {
      if (tooFast(req, 'name', 1000)) { res.writeHead(429); return res.end(); }
      if (ADMIN_CODE) {
        const given = Buffer.from(String(data.code || ''));
        const expected = Buffer.from(ADMIN_CODE);
        if (given.length !== expected.length || !crypto.timingSafeEqual(given, expected)) { res.writeHead(403); return res.end(); }
      }
      const name = String(data.name || '').replace(/[\u0000-\u001f\u007f\u202a-\u202e\u2066-\u2069]/g, '').trim().slice(0, 30);
      chatName = name || DEFAULT_CHAT_NAME; // vide = on revient au nom d'origine
      fs.writeFile(NAME_FILE, JSON.stringify(chatName), () => {});
      saveStatsSoon();
      broadcast('chatname', chatName);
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

  // admin : passer en mode admin / normal (réservé au propriétaire : ADMIN_CODE + cid et key de ton navigateur)
  // POST /admin/mode { code, cid, key, mode: 'admin' | 'normal' | 'status' } — fermé tant que ADMIN_CODE n'est pas défini sur Render
  // Mode admin : solde illimité ; ton vrai solde est mis de côté, rien n'apparaît au classement (victoires, scores, bytes, annonces du casino).
  // Retour en mode normal : tu retrouves exactement ton solde d'avant.
  if (req.method === 'POST' && url === '/admin/mode') {
    readJson(req, res, (data) => {
      if (tooFast(req, 'adminm', 500)) { res.writeHead(429); return res.end(); }
      const given = Buffer.from(String(data.code || ''));
      const expected = Buffer.from(ADMIN_CODE);
      if (!ADMIN_CODE || given.length !== expected.length || !crypto.timingSafeEqual(given, expected)) { res.writeHead(403); return res.end(); }
      const cid = String(data.cid || '');
      const id = identities.get(cid);
      if (!id || id.key !== String(data.key || '')) { res.writeHead(403); return res.end(); }
      const e = walletOf(statEntry(cid, id.name));
      const reply = (code, body) => { res.writeHead(code, { 'Content-Type': 'application/json' }); res.end(JSON.stringify(body)); };
      const mode = String(data.mode || 'status');
      if (mode !== 'status') {
        if (mode !== 'admin' && mode !== 'normal') return reply(400, { error: 'mode : admin, normal ou status' });
        const busy = minesGames.has(cid) || bjGames.has(cid) || rrGames.has(cid) || games.size && [...games.values()].some((g) => isActive(g) && g.stake > 0 && g.players.some((p) => p.cid === cid));
        if (busy) return reply(409, { error: 'Termine ta partie en cours (casino ou pierre-feuille-ciseaux misé) avant de changer de mode.' });
        if (mode === 'admin' && !e.adm) { e.adm = { real: e.coins }; e.coins = ADMIN_BALANCE; }
        if (mode === 'normal' && e.adm) { e.coins = e.adm.real; delete e.adm; }
        saveStatsSoon();
        pushWallet(cid);
      }
      reply(200, { mode: e.adm ? 'admin' : 'normal', coins: e.coins, real: e.adm ? e.adm.real : e.coins });
    });
    return;
  }

  res.writeHead(404);
  res.end();
});

setInterval(() => { for (const res of clients) res.write(': ping\n\n'); for (const res of alStreams) res.write(': ping\n\n'); }, 25000);

// on charge la sauvegarde AVANT d'accepter les joueurs ; en cas d'échec on s'arrête, pour ne jamais l'écraser avec du vide
loadOnline().then(() => server.listen(PORT, '0.0.0.0', () => {
  console.log(online ? 'Sauvegarde : fichiers + base en ligne' : 'Sauvegarde : fichiers locaux seulement');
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
})).catch((err) => {
  console.error('Impossible de lire la base en ligne :', err.message);
  process.exit(1);
});
