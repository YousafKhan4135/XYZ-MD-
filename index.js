// XYZ GC BOT - index.js (Phase 4C - Production Grade)
// Latest Baileys 7.x best practices:
// - getMessage with message store (Issue #2705)
// - cachedGroupMetadata (Issue #7433)
// - lid-mapping.update persistence
// - 515 immediate reconnect
// - 408/428/500/503 backoff reconnect
// - bad-request graceful ignore
// - Atomic session save (via session-guard.js)
// - Graceful shutdown with creds save

import makeWASocket, {
  DisconnectReason,
  Browsers,
  fetchLatestBaileysVersion,
  fetchLatestWaWebVersion,
  makeCacheableSignalKeyStore,
  jidNormalizedUser,
  extractMessageContent
} from '@whiskeysockets/baileys';
import { useSafeAuthState } from './lib/session-guard.js';
import pino from 'pino';
import fs from 'fs';
import path from 'path';
import { fileURLToPath, pathToFileURL } from 'url';
import readline from 'readline';
import chalk from 'chalk';
import config from './config.js';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const logger = pino({ level: 'silent' });

const rl = readline.createInterface({ input: process.stdin, output: process.stdout });
const question = (q) => new Promise((res) => rl.question(q, res));

// ═══════════════ DATABASE ═══════════════
const DB_PATH = path.join(__dirname, 'database');
if (!fs.existsSync(DB_PATH)) fs.mkdirSync(DB_PATH, { recursive: true });

function loadJSON(file, def) {
  try {
    const p = path.join(DB_PATH, file);
    if (fs.existsSync(p)) return JSON.parse(fs.readFileSync(p, 'utf-8'));
  } catch (e) {
    console.log(chalk.yellow(`[DB] ${file} corrupted, using default`));
  }
  return def;
}
function saveJSON(file, data) {
  try { fs.writeFileSync(path.join(DB_PATH, file), JSON.stringify(data, null, 2)); } catch {}
}

let users = loadJSON('users.json', {});
let mods = loadJSON('mods.json', {});
let groups = loadJSON('groups.json', {});
let settings = loadJSON('settings.json', { botNumber: '', ownerNumber: config.ownerNumber });

global.db = { users, mods, groups, settings };
global.saveDB = () => {
  saveJSON('users.json', users);
  saveJSON('mods.json', mods);
  saveJSON('groups.json', groups);
  saveJSON('settings.json', settings);
};

// ═══════════════ USER FACTORY ═══════════════
const DEFAULT_USER = {
  coins: 100, bank: 0, cards: [], deck: [],
  dailyStreak: 0, lastDaily: 0, totalClaims: 0,
  xp: 0, level: 1, createdAt: Date.now()
};

global.getUser = (id) => {
  if (!id) return { ...DEFAULT_USER };
  if (users[id]) {
    if (!Number.isSafeInteger(users[id].coins) || users[id].coins > 1e13) {
      users[id].coins = Math.min(1e13, Math.max(0, Number(users[id].coins) || 0));
    }
    if (!Number.isSafeInteger(users[id].bank) || users[id].bank > 1e13) {
      users[id].bank = Math.min(1e13, Math.max(0, Number(users[id].bank) || 0));
    }
    if (!Array.isArray(users[id].cards)) users[id].cards = [];
    if (!Array.isArray(users[id].deck)) users[id].deck = [];
    return users[id];
  }
  const num = String(id).split('@')[0].split(':')[0].replace(/[^0-9]/g, '');
  if (num) {
    const lidKey = `${num}@lid`;
    if (users[lidKey]) return users[lidKey];
    for (const key of Object.keys(users)) {
      const kn = key.split('@')[0].split(':')[0].replace(/[^0-9]/g, '');
      if (kn === num) return users[key];
    }
  }
  users[id] = { ...DEFAULT_USER, createdAt: Date.now() };
  global.saveDB();
  return users[id];
};

// ═══════════════ RATE LIMITER ═══════════════
const rateLimiter = new Map();
const RATE_LIMIT = config.rateLimitCount || 10;
const RATE_WINDOW = config.rateLimitWindowMs || 60000;

function checkRateLimit(sender) {
  const now = Date.now();
  let entry = rateLimiter.get(sender);
  if (!entry || now > entry.resetAt) {
    entry = { count: 0, resetAt: now + RATE_WINDOW };
    rateLimiter.set(sender, entry);
  }
  entry.count++;
  return entry.count <= RATE_LIMIT;
}
setInterval(() => {
  const now = Date.now();
  for (const [k, v] of rateLimiter.entries()) if (now > v.resetAt) rateLimiter.delete(k);
}, 60000).unref();

// ═══════════════ MESSAGE CACHE (antidelete) ═══════════════
const messageCache = new Map();
const CACHE_MAX = 500;
const CACHE_TTL = 60 * 60 * 1000;

function cacheMessage(msg, text) {
  try {
    const msgId = msg.key && msg.key.id;
    if (!msgId || !text) return;
    const from = msg.key.remoteJid;
    const sender = msg.key.participant || msg.key.remoteJid;
    messageCache.set(msgId, {
      from, sender, text,
      pushName: msg.pushName || 'User',
      timestamp: Date.now()
    });
    if (messageCache.size > CACHE_MAX) {
      const oldest = [...messageCache.entries()].sort((a, b) => a[1].timestamp - b[1].timestamp)[0];
      if (oldest) messageCache.delete(oldest[0]);
    }
  } catch (e) { console.error('[CACHE]', e.message); }
}
setInterval(() => {
  const now = Date.now();
  for (const [k, v] of messageCache.entries()) {
    if (now - v.timestamp > CACHE_TTL) messageCache.delete(k);
  }
}, 5 * 60 * 1000).unref();

// ═══════════════ MESSAGE STORE (getMessage retries) ═══════════════
const messageStore = new Map();
const MS_MAX = 2000;

function storeMessage(msg) {
  try {
    if (!msg.key || !msg.key.id || !msg.message) return;
    const storeKey = `${msg.key.remoteJid}:${msg.key.id}`;
    messageStore.set(storeKey, msg.message);
    if (messageStore.size > MS_MAX) {
      const firstKey = messageStore.keys().next().value;
      messageStore.delete(firstKey);
    }
  } catch {}
}

// ═══════════════ GROUP METADATA CACHE ═══════════════
const groupMetadataCache = new Map();

// ═══════════════ LID MAPPING ═══════════════
const lidMap = new Map();

// ═══════════════ PLUGIN LOADER ═══════════════
let plugins = new Map();
async function loadPlugins() {
  plugins.clear();
  const dir = path.join(__dirname, 'plugins');
  if (!fs.existsSync(dir)) fs.mkdirSync(dir, { recursive: true });
  const files = fs.readdirSync(dir).filter(f => f.endsWith('.js')).sort();
  let fileCount = 0;
  let errorCount = 0;

  for (const file of files) {
    try {
      const url = pathToFileURL(path.join(dir, file)).href + `?t=${Date.now()}`;
      const mod = await import(url);
      const plugin = mod.default || mod;
      if (!plugin || !plugin.command) continue;
      const cmds = Array.isArray(plugin.command) ? plugin.command : [plugin.command];
      for (const c of cmds) plugins.set(String(c).toLowerCase(), plugin);
      fileCount++;
    } catch (e) {
      errorCount++;
      console.log(chalk.red(`[PLUGIN ERROR] ${file}: ${e.message}`));
    }
  }
  console.log(chalk.cyan(`[XYZ] ${fileCount} files | ${plugins.size} triggers` + (errorCount ? ` | ${errorCount} errors` : '')));
}
global.reloadPlugins = loadPlugins;
global.botRestart = async () => {
  await loadPlugins();
  rateLimiter.clear();
  messageCache.clear();
  console.log(chalk.green('[XYZ] Bot soft-restarted'));
};

// ═══════════════ HELPERS ═══════════════
function getText(msg) {
  try {
    const c = extractMessageContent(msg.message);
    return c?.conversation
      || c?.extendedTextMessage?.text
      || c?.imageMessage?.caption
      || c?.videoMessage?.caption
      || '';
  } catch { return ''; }
}
const cleanNum = (s) => String(s || '').replace(/[^0-9]/g, '');
const isOwner = (sender) => cleanNum(sender) === cleanNum(config.ownerNumber);
const isMod = (sender, groupId) => {
  if (isOwner(sender)) return true;
  const list = mods[groupId] || [];
  return list.some(m => cleanNum(m.number) === cleanNum(sender));
};
const getModPerms = (sender, groupId) => {
  if (isOwner(sender)) return ['all'];
  const list = mods[groupId] || [];
  const found = list.find(m => cleanNum(m.number) === cleanNum(sender));
  return found?.permissions || [];
};

// ═══════════════ STATE ═══════════════
let sock = null;
let reconnectAttempts = 0;
let reconnectTimer = null;
let isStarting = false;
let pairingAsked = false;
let shuttingDown = false;
let lastGoodVersion = undefined;

// ═══════════════ VERSION PICKER ═══════════════
async function pickVersion() {
  try {
    if (typeof fetchLatestWaWebVersion === 'function') {
      const r = await fetchLatestWaWebVersion();
      if (r?.isLatest && r?.version) { lastGoodVersion = r.version; return r.version; }
    }
  } catch {}
  try {
    const r = await fetchLatestBaileysVersion();
    if (r?.isLatest && r?.version) { lastGoodVersion = r.version; return r.version; }
  } catch {}
  return lastGoodVersion;
}

// ═══════════════ RECONNECT ═══════════════
function getReconnectDelay() {
  return Math.min(5000 * Math.pow(2, reconnectAttempts), 120000) + Math.random() * 1000;
}

function scheduleReconnect(immediate = false) {
  if (reconnectTimer) return;
  if (shuttingDown) return;

  reconnectAttempts++;

  if (reconnectAttempts > 30) {
    console.log(chalk.red('[CIRCUIT BREAKER] 30 failed attempts reached'));
    console.log(chalk.yellow('Session is INTACT — restart manually:'));
    console.log(chalk.yellow('   pkill -f node && node index.js'));
    return;
  }

  const delay = immediate ? 500 : getReconnectDelay();
  console.log(chalk.yellow(`[RECONNECT] Attempt ${reconnectAttempts}/30 in ${Math.round(delay / 1000)}s${immediate ? ' (immediate)' : ''}...`));
  reconnectTimer = setTimeout(() => {
    reconnectTimer = null;
    start();
  }, delay);
}

// ═══════════════ ANTIDELETE ═══════════════
async function repostDeleted(sock, groupId, originalId) {
  try {
    const groupSettings = groups[groupId] || {};
    if (!groupSettings.antidelete) return;
    const cached = messageCache.get(originalId);
    if (!cached || cached.from !== groupId) return;
    await sock.sendMessage(groupId, {
      text: `🗑️ *Deleted Message*\n\n👤 @${cached.sender.split('@')[0]}\n\n> ${cached.text}`
    }, { mentions: [cached.sender] }).catch(() => {});
  } catch (e) {
    const m = String(e?.message || e);
    if (!m.includes('bad-request')) console.error('[ANTIDELETE]', m);
  }
}

// ═══════════════ MAIN START ═══════════════
async function start() {
  if (isStarting) return;
  isStarting = true;

  try {
    // Cleanup old socket
    try {
      if (sock) {
        await sock.end().catch(() => {});
        sock = null;
      }
    } catch {}
    if (reconnectTimer) {
      clearTimeout(reconnectTimer);
      reconnectTimer = null;
    }

    try { await loadPlugins(); } catch {}

    const version = await pickVersion();

    let state, saveCreds;
    try {
      const result = await useSafeAuthState(config.sessionFolder || 'session');
      state = result.state;
      saveCreds = result.saveCreds;
      global.__saveCreds = saveCreds;
    } catch (e) {
      console.log(chalk.red('[SESSION ERROR]'), e.message);
      isStarting = false;
      process.exit(1);
    }

    sock = makeWASocket({
      ...(version ? { version } : {}),
      auth: {
        creds: state.creds,
        keys: makeCacheableSignalKeyStore(state.keys, logger)
      },
      logger,
      browser: Browsers.ubuntu('Chrome'),
      syncFullHistory: false,
      markOnlineOnConnect: false,
      generateHighQualityLinkPreview: true,
      // ★ FIX A: getMessage with message store — returns undefined on miss
      getMessage: async (key) => {
        try {
          if (!key || !key.remoteJid || !key.id) return undefined;
          const storeKey = `${key.remoteJid}:${key.id}`;
          return messageStore.get(storeKey) || undefined;
        } catch {
          return undefined;
        }
      },
      // ★ FIX B: cachedGroupMetadata — speeds up group message processing
      cachedGroupMetadata: async (jid) => {
        return groupMetadataCache.get(jid) || undefined;
      },
      // ★ FIX: recentMessageCache for faster retries
      recentMessageCache: { maxMessages: 512, ttlMs: 300_000 }
    });

    sock.ev.on('creds.update', saveCreds);

    // ★ FIX 2: Socket-level error listener — suppress bad-request noise
    sock.ev.on('error', (err) => {
      const m = String(err?.message || err);
      if (m.includes('bad-request')) {
        console.log(chalk.gray(`[SOCKET] bad-request ignored`));
        return;
      }
      console.log(chalk.red('[SOCKET ERROR]'), m);
    });

    // ★ FIX C: Group metadata cache events
    sock.ev.on('groups.upsert', (groups) => {
      try {
        for (const g of groups || []) {
          if (g && g.id) groupMetadataCache.set(g.id, g);
        }
      } catch {}
    });

    sock.ev.on('groups.update', (updates) => {
      try {
        for (const u of updates || []) {
          if (u && u.id) {
            const existing = groupMetadataCache.get(u.id);
            if (existing) groupMetadataCache.set(u.id, { ...existing, ...u });
          }
        }
      } catch {}
    });

    // ★ FIX C: LID mapping persistence
    sock.ev.on('lid-mapping.update', (mapping) => {
      try {
        for (const [lid, jid] of Object.entries(mapping || {})) {
          lidMap.set(lid, jid);
        }
      } catch {}
    });

    // WELCOME / GOODBYE
    sock.ev.on('group-participants.update', async (update) => {
      try {
        const { id, participants, action } = update;
        const groupSettings = groups[id] || {};

        if (action === 'add' && groupSettings.welcome) {
          for (const p of participants) {
            try {
              await sock.sendMessage(id, {
                text: `👋 Welcome @${p.split('@')[0]} to the group!\n\nEnjoy your stay.`,
                mentions: [p]
              }).catch(() => {});
            } catch {}
          }
        }

        if (action === 'remove' && groupSettings.goodbye) {
          for (const p of participants) {
            try {
              await sock.sendMessage(id, {
                text: `👋 Goodbye @${p.split('@')[0]}!`
              }).catch(() => {});
            } catch {}
          }
        }
      } catch (e) { console.error('[WELCOME]', e.message); }
    });

    // DELETE UPDATE (antidelete backup)
    sock.ev.on('messages.update', async (updates) => {
      try {
        for (const update of updates) {
          if (update.update && update.update.message === null && update.key && update.key.id) {
            const groupId = update.key.remoteJid;
            if (!groupId || !groupId.endsWith('@g.us')) continue;
            await repostDeleted(sock, groupId, update.key.id);
          }
        }
      } catch (e) { console.error('[MSG-UPDATE]', e.message); }
    });

    // CONNECTION UPDATE
    sock.ev.on('connection.update', async (update) => {
      const { connection, lastDisconnect, qr } = update;

      if (qr && !sock.authState.creds.registered && !pairingAsked) {
        pairingAsked = true;
        try {
          let number = cleanNum(settings.botNumber) || cleanNum(config.botNumber) || cleanNum(process.env.BOT_NUMBER || '');
          if (!number) {
            console.log(chalk.yellow('\n[XYZ] First Time Setup'));
            number = cleanNum(await question(chalk.cyan('Enter Bot Number (92... e.g 923109506687): ')));
            try { rl.close(); } catch {}
          }
          if (!number || number.length < 10) {
            console.log(chalk.red('[ERROR] Invalid Number. Restart bot.'));
            process.exit(1);
          }
          settings.botNumber = number;
          config.botNumber = number;
          global.saveDB();
          console.log(chalk.green(`[SAVED] Bot Number: ${number}`));
          const code = await sock.requestPairingCode(number);
          console.log(chalk.green.bold('\n========================================'));
          console.log(chalk.green.bold(`  PAIRING CODE: ${code}`));
          console.log(chalk.green.bold('  WhatsApp > Linked Devices > Link with phone number'));
          console.log(chalk.green.bold('  Code expires in 60s - Enter fast'));
          console.log(chalk.green.bold('========================================\n'));
        } catch (e) {
          console.log(chalk.red(`[PAIR ERROR] ${e.message}`));
          pairingAsked = false;
        }
      }

      if (connection === 'open') {
        reconnectAttempts = 0;
        pairingAsked = false;
        console.log(chalk.green.bold('\n[XYZ] CONNECTED'));
        console.log(chalk.cyan(`Bot: ${config.botName} | Prefix: ${config.prefix} | Version: ${version ? version.join('.') : 'bundled'}`));
        console.log(chalk.cyan(`Plugins: ${plugins.size} loaded — commands ready`));
        try {
          await sock.sendMessage(jidNormalizedUser(`${cleanNum(config.ownerNumber)}@s.whatsapp.net`), {
            text: `✅ *${config.botName} Connected!*\n\n> Prefix: ${config.prefix}\n> Plugins: ${plugins.size}\n> Bot: ${settings.botNumber}\n\nType ${config.prefix}menu`
          }).catch(() => {});
        } catch {}
      }

      if (connection === 'close') {
        const code = lastDisconnect?.error?.output?.statusCode;
        const errMsg = String(lastDisconnect?.error?.message || '');

        if (shuttingDown) return;

        // Session dead — needs re-pair
        if (code === 405 || code === 401 || code === DisconnectReason.loggedOut) {
          console.log(chalk.red(`[${code}] Session dead — must re-pair`));
          console.log(chalk.yellow('Fix: rm -rf session && node index.js'));
          try { if (sock) await sock.end().catch(() => {}); } catch {}
          sock = null;
          return;
        }

        // Session replaced
        if (code === 440 || code === DisconnectReason.connectionReplaced) {
          console.log(chalk.red(`[${code}] Connection replaced — stop other instance`));
          try { if (sock) await sock.end().catch(() => {}); } catch {}
          sock = null;
          return;
        }

        // ★ FIX: 515 restart required — reconnect IMMEDIATELY (no backoff)
        // Baileys docs: "515 right after pairing is normal. Reconnect at once."
        if (code === 515 || code === DisconnectReason.restartRequired) {
          console.log(chalk.yellow('[515] Restart required — immediate reconnect'));
          try { if (sock) await sock.end().catch(() => {}); } catch {}
          sock = null;
          scheduleReconnect(true); // immediate
          return;
        }

        // ★ FIX: bad-request — reconnect with backoff
        if (errMsg.includes('bad-request')) {
          console.log(chalk.gray('[BAD-REQUEST] Connection issue — reconnecting'));
          try { if (sock) await sock.end().catch(() => {}); } catch {}
          sock = null;
          scheduleReconnect();
          return;
        }

        // ★ FIX: 408, 428, 500, 503 — session is fine, reconnect with backoff
        if (code === 408 || code === 428 || code === 500 || code === 503) {
          console.log(chalk.yellow(`[${code}] Network/server — reconnecting (session intact)`));
          try { if (sock) await sock.end().catch(() => {}); } catch {}
          sock = null;
          scheduleReconnect();
          return;
        }

        // Everything else — reconnect
        console.log(chalk.yellow(`[${code || 'UNKNOWN'}] Disconnected — reconnecting (session intact)`));
        try { if (sock) await sock.end().catch(() => {}); } catch {}
        sock = null;
        scheduleReconnect();
      }
    });

    // MESSAGES UPSERT
    sock.ev.on('messages.upsert', async ({ messages, type }) => {
      try {
        if (type !== 'notify') return;
        const msg = messages[0];
        if (!msg || !msg.message) return;

        // ★ FIX A: Store message for getMessage retries
        storeMessage(msg);

        const from = msg.key.remoteJid;
        const sender = msg.key.participant || msg.key.remoteJid;
        const isGroup = from.endsWith('@g.us');
        let text = getText(msg).trim();

        // Button response handling
        const btnResp1 = msg.message?.interactiveResponseMessage;
        const btnResp2 = msg.message?.buttonsResponseMessage;
        const btnResp3 = msg.message?.listResponseMessage;

        if (btnResp1) {
          try {
            const paramsJson = btnResp1.nativeFlowResponseMessage?.paramsJson;
            if (paramsJson) {
              const params = JSON.parse(paramsJson);
              if (params.id) text = String(params.id);
            }
          } catch {}
        } else if (btnResp2?.selectedButtonId) {
          text = String(btnResp2.selectedButtonId);
        } else if (btnResp3?.singleSelectReply?.selectedRowId) {
          text = String(btnResp3.singleSelectReply.selectedRowId);
        }

        const owner = isOwner(sender) || msg.key.fromMe
          || cleanNum(sender) === cleanNum(settings.botNumber)
          || cleanNum(sender) === cleanNum(config.botNumber);

        // ANTIDELETE via protocolMessage
        const protoMsg = msg.message.protocolMessage;
        if (protoMsg && (protoMsg.type === 1 || protoMsg.type === 'REVOKE')) {
          const originalId = protoMsg.key && protoMsg.key.id;
          if (isGroup && originalId) {
            await repostDeleted(sock, from, originalId);
          }
          return;
        }

        if (isGroup && text) cacheMessage(msg, text);

        // ★ FIX B: Warm group metadata cache on first group message
        if (isGroup && !groupMetadataCache.has(from)) {
          sock.groupMetadata(from).then(meta => {
            if (meta) groupMetadataCache.set(from, meta);
          }).catch(() => {});
        }

        if (config.allowedGroups && config.allowedGroups.length > 0 && isGroup && !config.allowedGroups.includes(from) && !owner) return;

        // ANTILINK
        if (isGroup && !owner && !isMod(sender, from)) {
          const groupSettings = groups[from] || {};
          if (groupSettings.antilink && text) {
            const linkRegex = /(chat\.whatsapp\.com\/|wa\.me\/|t\.me\/|https?:\/\/)/i;
            if (linkRegex.test(text)) {
              try { await sock.sendMessage(from, { delete: msg.key }); } catch {}
              try {
                await sock.sendMessage(from, {
                  text: `⚠️ @${sender.split('@')[0]} links are not allowed here!`,
                  mentions: [sender]
                }).catch(() => {});
              } catch {}
              return;
            }
          }
        }

        if (!text.startsWith(config.prefix)) return;

        const args = text.slice(config.prefix.length).trim().split(/ +/);
        const command = args.shift()?.toLowerCase();
        const q = args.join(' ');
        if (!command) return;

        if (!owner && !checkRateLimit(sender)) {
          try {
            await sock.sendMessage(from, { text: `⚠️ Slow down! (${RATE_LIMIT}/min)` }, { quoted: msg }).catch(() => {});
          } catch {}
          return;
        }

        global.getUser(sender);
        const plugin = plugins.get(command);
        if (!plugin) return;

        const reactMap = {
          menu: '📜', help: '📜', ping: '🏓', p: '🏓', alive: '✨', owner: '👑',
          profile: '👤', prof: '👤', rank: '🏆', rk: '🏆', leaderboard: '🏆', lb: '🏆',
          card: '🎴', cards: '🎴', collect: '✅', c: '✅', deck: '🃏', collection: '🃏', coll: '🃏',
          aboutcard: '🔍', acard: '🔍', 'card-give': '🎁', cg: '🎁', auction: '🔨',
          bid: '🔨', buycard: '💳', csale: '🏷️', salecard: '🏷️', cswap: '🔄', swapcards: '🔄',
          t2coll: '📥', tocoll: '📥', t2deck: '📤', todeck: '📤',
          spawncard: '✨', scard: '✨', autocard: '🎴', autocards: '🎴',
          bal: '💰', balance: '💰', wallet: '👛', daily: '🎁', rewards: '🎁', bonus: '🎁',
          deposit: '🏦', dt: '🏦', withdraw: '🏧', wt: '🏧',
          transfer: '💸', give: '💸', slot: '🎰', bet: '🎲', rob: '🥷', gem: '💎',
          play: '🎵', song: '🎵', ytmp4: '🎬', ytvideo: '🎬',
          tiktok: '🎥', tt: '🎥', instagram: '📸', ig: '📸', facebook: '📘', fb: '📘',
          tagall: '📢', hidetag: '👻', kick: '👢', add: '➕', promote: '⬆️', demote: '⬇️',
          antilink: '🔗', welcome: '👋', goodbye: '👋', group: '👥',
          reload: '🔄', restart: '🔄',
          addmod: '🛡️', removemod: '🛡️', mods: '🛡️', modlist: '📋',
          role: '🎭', setrole: '🎭', spawncoin: '🪙', addcoin: '🪙',
          modinfo: '🛡️', modperm: '🛡️',
          pic: '🖼️', animepic: '🌸', wallpaper: '🌄', pp: '🖼️',
          cat: '🐱', dog: '🐶', sticker: '🏷️', s: '🏷️', toimg: '🖼️',
          attp: '📝', brat: '🎀',
          autobio: '📝', antidelete: '🗑️', setname: '✏️', getbio: '📋',
          btn: '🔘', testbtn: '🔘',
          gcname: '📝', gcdesc: '📝', gclink: '🔗', revoke: '🔗', gcstats: '📊',
          warn: '⚠️', warnings: '⚠️', clearwarn: '✅',
          mazoku: '🎴', series: '📺', events: '🎃'
        };
        const emoji = reactMap[command] || '⚡';
        try { await sock.sendMessage(from, { react: { text: emoji, key: msg.key } }).catch(() => {}); } catch {}

        if (plugin.ownerOnly && !owner) return sock.sendMessage(from, { text: 'Error: Owner only.' }, { quoted: msg }).catch(() => {});
        if (plugin.groupOnly && !isGroup) return sock.sendMessage(from, { text: 'Error: Group only.' }, { quoted: msg }).catch(() => {});
        if (plugin.modOnly && !owner && !isMod(sender, from)) return sock.sendMessage(from, { text: 'Error: Mod only.' }, { quoted: msg }).catch(() => {});

        try {
          await plugin.run({
            sock, msg, from, sender, isGroup,
            isOwner: owner,
            isMod: isMod(sender, from),
            modPerms: getModPerms(sender, from),
            args, q, text, command,
            prefix: config.prefix, config,
            reply: (t) => sock.sendMessage(from, { text: t }, { quoted: msg }).catch(() => {}),
            getUser: global.getUser,
            saveDB: global.saveDB,
            db: global.db
          });
        } catch (e) {
          const m = String(e?.message || e);
          if (m.includes('bad-request')) {
            console.log(chalk.gray(`[CMD ${command}] bad-request (ignored)`));
          } else {
            console.log(chalk.red(`[CMD ERROR] ${command}: ${m}`));
          }
          try {
            await sock.sendMessage(from, { text: `Error in ${command}: ${m}` }, { quoted: msg }).catch(() => {});
          } catch {}
        }
      } catch (e) {
        const m = String(e?.message || e);
        if (!m.includes('bad-request')) console.log(chalk.red('[MSG ERROR]'), m);
      }
    });
  } catch (e) {
    console.log(chalk.red('[START ERROR]'), e.message);
  }

  isStarting = false;
}

// ═══════════════ GRACEFUL SHUTDOWN ═══════════════
async function gracefulShutdown(signal) {
  if (shuttingDown) return;
  shuttingDown = true;

  console.log(chalk.yellow(`\n[SHUTDOWN] ${signal} — saving session...`));

  if (reconnectTimer) {
    clearTimeout(reconnectTimer);
    reconnectTimer = null;
  }

  try {
    if (global.__saveCreds) {
      await global.__saveCreds();
      console.log(chalk.green('[SHUTDOWN] Session saved ✅'));
    }
  } catch (e) {
    console.error('[SHUTDOWN] Save error:', e.message);
  }

  await new Promise(r => setTimeout(r, 800));

  try {
    if (sock) {
      try { sock.ev.removeAllListeners(); } catch {}
      await sock.end().catch(() => {});
      console.log(chalk.green('[SHUTDOWN] Socket closed ✅'));
    }
  } catch (e) {
    console.error('[SHUTDOWN] Close error:', e.message);
  }

  await new Promise(r => setTimeout(r, 2500));

  console.log(chalk.green('[SHUTDOWN] Bye 👋\n'));
  process.exit(0);
}

process.on('SIGINT', () => gracefulShutdown('SIGINT'));
process.on('SIGTERM', () => gracefulShutdown('SIGTERM'));

process.on('uncaughtException', (e) => {
  const m = String(e?.message || e);
  if (m.includes('bad-request')) {
    console.log(chalk.gray('[ANTI-CRASH] bad-request (ignored)'));
    return;
  }
  console.log(chalk.red('[ANTI-CRASH]'), m);
});

process.on('unhandledRejection', (e) => {
  const m = String(e?.message || e);
  if (m.includes('bad-request')) {
    console.log(chalk.gray('[ANTI-CRASH] bad-request (ignored)'));
    return;
  }
  if (m.includes('timeout') || m.includes('timed out')) {
    console.log(chalk.gray('[TIMEOUT]'), m);
    return;
  }
  console.log(chalk.red('[ANTI-CRASH]'), m);
});

// ═══════════════ START ═══════════════
start();
console.log(chalk.magenta.bold(`\nXYZ GC BOT\nPrefix: ${config.prefix} | Phase 4C - Production Grade\n`));