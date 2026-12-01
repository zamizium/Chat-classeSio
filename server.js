// Chat de classe en local — aucune dépendance, juste Node.js
// Lancer : node server.js
const http = require('http');
const fs = require('fs');
const os = require('os');
const path = require('path');

const PORT = process.env.PORT || 3000;
const MAX_HISTORY = 100;
const MAX_BODY = 700000;      // taille max d'une requête
const MAX_IMAGE = 500000;     // taille max d'une image (en caractères base64)
const IMAGE_RE = /^data:image\/jpeg;base64,[A-Za-z0-9+/=]+$/;

const history = [];
const clients = new Set();
const lastSend = new Map(); // anti-spam par IP

function broadcast(event, data) {
  const payload = 'event: ' + event + '\ndata: ' + JSON.stringify(data) + '\n\n';
  for (const res of clients) res.write(payload);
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

  if (req.method === 'GET' && url === '/events') {
    res.writeHead(200, {
      'Content-Type': 'text/event-stream',
      'Cache-Control': 'no-cache',
      Connection: 'keep-alive',
    });
    res.write('retry: 2000\n\n');
    clients.add(res);
    res.write('event: history\ndata: ' + JSON.stringify(history) + '\n\n');
    broadcast('count', clients.size);
    req.on('close', () => {
      clients.delete(res);
      broadcast('count', clients.size);
    });
    return;
  }

  if (req.method === 'POST' && url === '/send') {
    let body = '';
    let tooBig = false;
    req.on('data', (chunk) => {
      if (tooBig) return;
      body += chunk;
      if (body.length > MAX_BODY) { tooBig = true; body = ''; }
    });
    req.on('end', () => {
      try {
        if (tooBig) { res.writeHead(413); return res.end(); }
        const ip = req.socket.remoteAddress;
        const now = Date.now();
        if (now - (lastSend.get(ip) || 0) < 400) { res.writeHead(429); return res.end(); }
        lastSend.set(ip, now);

        const data = JSON.parse(body);
        const text = String(data.text || '').trim().slice(0, 500);
        const name = String(data.name || 'Anonyme').trim().slice(0, 20) || 'Anonyme';
        const cid = String(data.cid || '').slice(0, 40);

        // image facultative : uniquement du JPEG en base64, taille limitée
        let image = '';
        if (data.image) {
          const img = String(data.image);
          if (img.length > MAX_IMAGE || !IMAGE_RE.test(img)) { res.writeHead(400); return res.end(); }
          image = img;
        }
        if (!text && !image) { res.writeHead(400); return res.end(); }

        const msg = { name, text, image, cid, ts: now };
        history.push(msg);
        if (history.length > MAX_HISTORY) history.shift();
        broadcast('msg', msg);
        res.writeHead(204);
        res.end();
      } catch {
        res.writeHead(400);
        res.end();
      }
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
