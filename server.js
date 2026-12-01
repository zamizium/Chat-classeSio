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
    clients.add(res);
    res.write('event: history\ndata: ' + JSON.stringify(history) + '\n\n');
    res.write('event: bg\ndata: ' + JSON.stringify(background) + '\n\n');
    res.write('event: video\ndata: ' + JSON.stringify(videoSnapshot()) + '\n\n');
    broadcast('count', clients.size);
    req.on('close', () => {
      clients.delete(res);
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
