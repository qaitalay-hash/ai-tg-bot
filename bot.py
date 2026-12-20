import os, pathlib, base64, json, sqlite3, time, io, re, asyncio, ast, logging, csv, shutil, random, html
from collections import defaultdict, deque
from datetime import datetime, timedelta, time as dtime
from urllib.parse import quote
import httpx
import edge_tts
from logging.handlers import RotatingFileHandler
from telegram import Update, BotCommand, InlineKeyboardButton, InlineKeyboardMarkup, ReplyKeyboardMarkup, KeyboardButton, InlineQueryResultArticle, InputTextMessageContent, ChatPermissions
from telegram.constants import ChatAction
from telegram.ext import Application, CommandHandler, MessageHandler, ContextTypes, filters, CallbackQueryHandler, InlineQueryHandler

logging.basicConfig(level=logging.INFO, format="%(asctime)s %(levelname)s %(message)s", handlers=[RotatingFileHandler("bot.log", maxBytes=2_000_000, backupCount=3, encoding="utf-8"), logging.StreamHandler()])
log = logging.getLogger("bot")

ENV = pathlib.Path(".env")
d = {}
if ENV.exists():
    for line in ENV.read_text(encoding="utf-8-sig", errors="ignore").splitlines():
        if "=" in line and not line.strip().startswith("#"):
            k, v = line.split("=", 1)
            d[k.strip()] = v.strip().strip('"').strip("'")

TG_TOKEN = (os.getenv("TG_TOKEN") or d.get("TG_TOKEN", "")).strip()
API_KEY = (os.getenv("API_KEY") or d.get("API_KEY", "")).strip()
ADMIN_IDS = {int(x) for x in str(os.getenv("ADMIN_ID") or d.get("ADMIN_ID", "")).replace(" ", "").split(",") if x.strip().isdigit()}
if not ADMIN_IDS:
    pass
DB = pathlib.Path("bot.db")
MAX_FILE_BYTES = 18 * 1024 * 1024
RATE_PER_MIN = 15
BOT_USERNAME = ""
rate = defaultdict(deque)
BAD_WORDS = ["сука", "бля", "хуй", "пизда", "ебан", "қотақ", "сика", "пидор", "мразь"]
VOICES = {
    "kk_female": "kk-KZ-AigulNeural", "kk_male": "kk-KZ-DauletNeural",
    "ru_female": "ru-RU-SvetlanaNeural", "ru_male": "ru-RU-DmitryNeural",
    "en_female": "en-US-AriaNeural", "en_male": "en-US-GuyNeural",
}
PERSONAS = {
    "teacher": "Сен мұғалімсің. Түсінікті, қадам-қадаммен түсіндір.",
    "programmer": "Сен тәжірибелі бағдарламашысың. Кодпен, нақты мысалмен жауап бер.",
    "friend": "Сен жақын досың. Жылы, бейресми сөйлес.",
    "poet": "Сен ақынсың. Әдемі, бейнелі тілмен жауап бер.",
    "default": "",
}
QUIZ = [
    {"q": "Қазақстанның астанасы қай қала?", "o": ["Алматы", "Астана", "Шымкент", "Қарағанды"], "c": 1},
    {"q": "Ең үлкен мұхит қайсы?", "o": ["Атлант", "Үнді", "Тынық", "Солтүстік Мұзды"], "c": 2},
    {"q": "2+2*2 неше?", "o": ["6", "8", "4", "10"], "c": 0},
    {"q": "Қазақ тілінде неше әріп бар?", "o": ["40", "42", "39", "44"], "c": 1},
    {"q": "Дүниежүзіндегі ең биік тау?", "o": ["Эльбрус", "Эверест", "Килиманджаро", "Монблан"], "c": 1},
]

def check_rate(uid):
    now = time.time()
    dq = rate[uid]
    while dq and dq[0] < now - 60:
        dq.popleft()
    if len(dq) >= RATE_PER_MIN:
        return False
    dq.append(now)
    return True

def db():
    con = sqlite3.connect(DB)
    con.row_factory = sqlite3.Row
    return con

def db_init():
    con = db()
    con.executescript("""
    CREATE TABLE IF NOT EXISTS users (uid INTEGER PRIMARY KEY, username TEXT, first_name TEXT, lang TEXT DEFAULT 'auto', voice INTEGER DEFAULT 0, created REAL, msg_count INTEGER DEFAULT 0, last_seen REAL DEFAULT 0, banned INTEGER DEFAULT 0);
    CREATE TABLE IF NOT EXISTS memory (uid INTEGER, key TEXT, value TEXT, PRIMARY KEY (uid, key));
    CREATE TABLE IF NOT EXISTS facts (id INTEGER PRIMARY KEY AUTOINCREMENT, uid INTEGER, fact TEXT, created REAL);
    CREATE TABLE IF NOT EXISTS reminders (id INTEGER PRIMARY KEY AUTOINCREMENT, uid INTEGER, chat_id INTEGER, text TEXT, due REAL, repeat TEXT, done INTEGER DEFAULT 0);
    CREATE TABLE IF NOT EXISTS history (id INTEGER PRIMARY KEY AUTOINCREMENT, uid INTEGER, role TEXT, content TEXT, created REAL);
    CREATE TABLE IF NOT EXISTS stats (key TEXT PRIMARY KEY, value INTEGER);
    CREATE TABLE IF NOT EXISTS admins (uid INTEGER PRIMARY KEY);
    CREATE TABLE IF NOT EXISTS warns (id INTEGER PRIMARY KEY AUTOINCREMENT, uid INTEGER, chat_id INTEGER, reason TEXT, created REAL);
    CREATE TABLE IF NOT EXISTS config (key TEXT PRIMARY KEY, value TEXT);
    """)
    for sql in [
        "ALTER TABLE users ADD COLUMN msg_count INTEGER DEFAULT 0",
        "ALTER TABLE users ADD COLUMN last_seen REAL DEFAULT 0",
        "ALTER TABLE users ADD COLUMN banned INTEGER DEFAULT 0",
    ]:
        try:
            con.execute(sql)
        except Exception:
            pass
    con.commit()
    con.close()

def is_admin(uid):
    if uid in ADMIN_IDS:
        return True
    con = db()
    r = con.execute("SELECT 1 FROM admins WHERE uid=?", (uid,)).fetchone()
    con.close()
    return r is not None

def is_banned(uid):
    con = db()
    r = con.execute("SELECT banned FROM users WHERE uid=?", (uid,)).fetchone()
    con.close()
    return bool(r and r["banned"])

def user_get(uid):
    con = db()
    r = con.execute("SELECT * FROM users WHERE uid=?", (uid,)).fetchone()
    if not r:
        con.execute("INSERT INTO users (uid, created) VALUES (?,?)", (uid, time.time()))
        con.commit()
        r = con.execute("SELECT * FROM users WHERE uid=?", (uid,)).fetchone()
    con.close()
    return dict(r) if r else {}

def bump(uid, user=None):
    user_get(uid)
    con = db()
    if user is not None:
        con.execute("UPDATE users SET username=?, first_name=?, msg_count=COALESCE(msg_count,0)+1, last_seen=? WHERE uid=?", (user.username or "", user.first_name or "", time.time(), uid))
    else:
        con.execute("UPDATE users SET msg_count=COALESCE(msg_count,0)+1, last_seen=? WHERE uid=?", (time.time(), uid))
    con.commit()
    con.close()

def user_set(uid, **kw):
    user_get(uid)
    if not kw:
        return
    cols = ", ".join(f"{k}=?" for k in kw)
    con = db()
    con.execute(f"UPDATE users SET {cols} WHERE uid=?", (*kw.values(), uid))
    con.commit()
    con.close()

def mem_get(uid, key):
    con = db()
    r = con.execute("SELECT value FROM memory WHERE uid=? AND key=?", (uid, key)).fetchone()
    con.close()
    return r["value"] if r else None

def mem_set(uid, key, value):
    con = db()
    con.execute("INSERT OR REPLACE INTO memory (uid, key, value) VALUES (?,?,?)", (uid, key, value))
    con.commit()
    con.close()

def mem_all(uid):
    con = db()
    rows = con.execute("SELECT key, value FROM memory WHERE uid=?", (uid,)).fetchall()
    con.close()
    return {r["key"]: r["value"] for r in rows}

def fact_add(uid, fact):
    con = db()
    con.execute("INSERT INTO facts (uid, fact, created) VALUES (?,?,?)", (uid, fact, time.time()))
    con.commit()
    con.close()

def facts_get(uid, limit=20):
    con = db()
    rows = con.execute("SELECT fact FROM facts WHERE uid=? ORDER BY id DESC LIMIT ?", (uid, limit)).fetchall()
    con.close()
    return [r["fact"] for r in rows]

def facts_del(uid, text):
    con = db()
    con.execute("DELETE FROM facts WHERE uid=? AND fact LIKE ?", (uid, f"%{text}%"))
    con.commit()
    con.close()

def hist_get(uid, limit=20):
    con = db()
    rows = con.execute("SELECT role, content FROM history WHERE uid=? ORDER BY id DESC LIMIT ?", (uid, limit)).fetchall()
    con.close()
    return [(r["role"], r["content"]) for r in reversed(rows)]

def hist_add(uid, role, content):
    con = db()
    con.execute("INSERT INTO history (uid, role, content, created) VALUES (?,?,?,?)", (uid, role, content, time.time()))
    con.commit()
    con.close()

def hist_clear(uid):
    con = db()
    con.execute("DELETE FROM history WHERE uid=?", (uid,))
    con.commit()
    con.close()

def stat_inc(key, n=1):
    con = db()
    con.execute("INSERT INTO stats (key, value) VALUES (?,?) ON CONFLICT(key) DO UPDATE SET value=value+?", (key, n, n))
    con.commit()
    con.close()

def stats_get():
    con = db()
    rows = con.execute("SELECT key, value FROM stats").fetchall()
    con.close()
    return {r["key"]: r["value"] for r in rows}

def reminder_add(uid, chat_id, text, due, repeat=None):
    con = db()
    cur = con.execute("INSERT INTO reminders (uid, chat_id, text, due, repeat) VALUES (?,?,?,?,?)", (uid, chat_id, text, due, repeat))
    rid = cur.lastrowid
    con.commit()
    con.close()
    return rid

def reminders_get(uid):
    con = db()
    rows = con.execute("SELECT id, text, due, repeat FROM reminders WHERE uid=? AND done=0 ORDER BY due", (uid,)).fetchall()
    con.close()
    return [dict(r) for r in rows]

def reminder_del(uid, rid):
    con = db()
    con.execute("DELETE FROM reminders WHERE uid=? AND id=?", (uid, rid))
    con.commit()
    con.close()

def config_get(key, default=None):
    con = db()
    r = con.execute("SELECT value FROM config WHERE key=?", (key,)).fetchone()
    con.close()
    return r["value"] if r else default

def config_set(key, value):
    con = db()
    con.execute("INSERT OR REPLACE INTO config (key, value) VALUES (?,?)", (key, str(value)))
    con.commit()
    con.close()

async def gemini_chat(contents, uid):
    u = user_get(uid)
    bn = mem_get(uid, "bot_name") or "Yurexay"
    un = mem_get(uid, "user_name") or ""
    facts = facts_get(uid, 20)
    lang = u.get("lang", "auto") or "auto"
    persona = mem_get(uid, "persona") or "default"
    sys_parts = [f"Сенің атың — {bn}. Сенің иең және жасаушың — @Yurexai.", "Сұраса, өзіңді 'Yurexay ботымын, мені @Yurexai жасаған' деп таныстыр."]
    if PERSONAS.get(persona):
        sys_parts.append(PERSONAS[persona])
    if un:
        sys_parts.append(f"Пайдаланушының аты: {un}.")
    if facts:
        sys_parts.append("Есте сақталған фактілер: " + "; ".join(facts))
    if lang == "kk":
        sys_parts.append("Жауапты қазақ тілінде бер.")
    elif lang == "ru":
        sys_parts.append("Отвечай на русском языке.")
    elif lang == "en":
        sys_parts.append("Reply in English.")
    else:
        sys_parts.append("Reply in the user's language.")
    sys_parts.append("Пайдаланушы саған ат қойса, атын айтса, тілін ауыстырса немесе факт айтса — save_memory құралын шақыр.")
    tools = [{"functionDeclarations": [{"name": "save_memory", "description": "Есте сақтау: боттың аты, қолданушының аты, тілі немесе факт", "parameters": {"type": "OBJECT", "properties": {"bot_name": {"type": "STRING"}, "user_name": {"type": "STRING"}, "lang": {"type": "STRING"}, "fact": {"type": "STRING"}}}}]}]
    payload = {"system_instruction": {"parts": [{"text": " ".join(sys_parts)}]}, "contents": contents, "generationConfig": {"temperature": 0.7, "maxOutputTokens": 1500}, "tools": tools}
    last_err = ""
    async with httpx.AsyncClient(timeout=120) as cli:
        for attempt in range(3):
            for m in CHAT_MODELS:
                url = f"https://generativelanguage.googleapis.com/v1beta/models/{m}:generateContent?key={API_KEY}"
                r = await cli.post(url, json=payload)
                if r.status_code == 200:
                    j = r.json()
                    stat_inc("chat_calls")
                    um = j.get("usageMetadata", {})
                    stat_inc("total_tokens", um.get("totalTokenCount", 0))
                    cand = j.get("candidates", [{}])[0]
                    parts = cand.get("content", {}).get("parts", [])
                    texts = []
                    for p in parts:
                        if "text" in p and p["text"]:
                            texts.append(p["text"])
                        if "functionCall" in p:
                            args = p["functionCall"].get("args", {})
                            if args.get("bot_name"):
                                mem_set(uid, "bot_name", args["bot_name"])
                            if args.get("user_name"):
                                mem_set(uid, "user_name", args["user_name"])
                            if args.get("lang"):
                                user_set(uid, lang=args["lang"])
                            if args.get("fact"):
                                fact_add(uid, args["fact"])
                    ans = " ".join(texts).strip()
                    return ans or "Жарайды, есте сақтадым."
                if r.status_code in (429, 503):
                    last_err = f"{m}: {r.status_code} {r.text[:200]}"
                    await asyncio.sleep(2 * (attempt + 1))
                    continue
                last_err = f"{m}: {r.status_code} {r.text[:200]}"
            if attempt < 2:
                await asyncio.sleep(1.5)
    raise Exception(last_err)

async def gemini_simple(prompt, system="", model=None):
    payload = {"contents": [{"role": "user", "parts": [{"text": prompt}]}], "generationConfig": {"temperature": 0.7, "maxOutputTokens": 1500}}
    if system:
        payload["system_instruction"] = {"parts": [{"text": system}]}
    last_err = ""
    async with httpx.AsyncClient(timeout=120) as cli:
        for m in ([model] if model else CHAT_MODELS):
            url = f"https://generativelanguage.googleapis.com/v1beta/models/{m}:generateContent?key={API_KEY}"
            r = await cli.post(url, json=payload)
            if r.status_code == 200:
                j = r.json()
                cand = j.get("candidates", [{}])[0]
                parts = cand.get("content", {}).get("parts", [])
                return "".join(p.get("text", "") for p in parts).strip()
            last_err = f"{m}: {r.status_code} {r.text[:200]}"
    raise Exception(last_err)

async def gemini_search(query):
    payload = {"contents": [{"role": "user", "parts": [{"text": query}]}], "tools": [{"google_search": {}}], "generationConfig": {"temperature": 0.4, "maxOutputTokens": 1500}}
    last_err = ""
    async with httpx.AsyncClient(timeout=120) as cli:
        for m in SEARCH_MODELS:
            url = f"https://generativelanguage.googleapis.com/v1beta/models/{m}:generateContent?key={API_KEY}"
            r = await cli.post(url, json=payload)
            if r.status_code == 200:
                j = r.json()
                cand = j.get("candidates", [{}])[0]
                parts = cand.get("content", {}).get("parts", [])
                return "".join(p.get("text", "") for p in parts).strip()
            last_err = f"{m}: {r.status_code} {r.text[:200]}"
    raise Exception(last_err)

async def pollinations_image(prompt):
    seed = time.time_ns() % 1000000
    url = f"https://image.pollinations.ai/prompt/{quote(prompt)}"
    params = {"width": 1024, "height": 1024, "nologo": "true", "seed": seed}
    async with httpx.AsyncClient(timeout=120) as cli:
        r = await cli.get(url, params=params)
        r.raise_for_status()
        return r.content, "image/jpeg"

async def tts(text, lang="kk", voice_type=None):
    vt = voice_type or mem_get_voice_default(lang)
    voice = VOICES.get(vt, VOICES["kk_female"])
    if len(text) > 800:
        text = text[:800] + "..."
    mp3 = io.BytesIO()
    comm = edge_tts.Communicate(text, voice)
    async for ch in comm.stream():
        if ch["type"] == "audio":
            mp3.write(ch["data"])
    mp3.seek(0)
    return mp3

def mem_get_voice_default(lang):
    if lang == "ru":
        return "ru_female"
    if lang == "en":
        return "en_female"
    return "kk_female"

def parse_remind(args):
    if not args:
        return None
    first = args[0]
    rest = args[1:]
    repeat = None
    if rest and rest[0] in ("daily", "hourly", "weekly"):
        repeat = rest[0]
        text = " ".join(rest[1:])
    else:
        text = " ".join(rest)
    m = re.match(r'^(\d+)([smhd])$', first)
    if m:
        n = int(m.group(1))
        secs = {"s": 1, "m": 60, "h": 3600, "d": 86400}[m.group(2)]
        return time.time() + n * secs, text, repeat
    m = re.match(r'^(\d{1,2}):(\d{2})$', first)
    if m:
        h, mn = int(m.group(1)), int(m.group(2))
        now = datetime.now()
        t = now.replace(hour=h, minute=mn, second=0, microsecond=0)
        if t <= now:
            t += timedelta(days=1)
        return t.timestamp(), text, repeat
    return None

def menu_kb():
    return InlineKeyboardMarkup([[InlineKeyboardButton("🎨 Сурет", callback_data="m_draw"), InlineKeyboardButton("🔍 Іздеу", callback_data="m_search")], [InlineKeyboardButton("⏰ Еске салу", callback_data="m_remind"), InlineKeyboardButton("💬 Жад", callback_data="m_memory")], [InlineKeyboardButton("🌦 Ауа райы", callback_data="m_weather"), InlineKeyboardButton("❓ Көмек", callback_data="m_help")]])

async def cmd_start(u: Update, c: ContextTypes.DEFAULT_TYPE):
    uid = u.effective_user.id
    bump(uid, u.effective_user)
    hist_clear(uid)
    bn = mem_get(uid, "bot_name") or "Yurexay"
    await u.message.reply_text(f"Сәлем! Мен {bn} ботымын. Мені @Yurexai жасаған.\n\n/help — толық тізім", reply_markup=menu_kb())

async def cmd_help(u: Update, c: ContextTypes.DEFAULT_TYPE):
    await u.message.reply_text("/start /help /reset\n/memory /forget /profile\n/lang kk|ru|en|auto\n/voice on|off\n/voice_type kk_female|kk_male|ru_female|ru_male|en_female|en_male\n/mode teacher|programmer|friend|poet|default\n/draw <сипаттама>\n/search <сұрақ> (Google grounding)\n/summarize <url>\n/weather <қала>\n/rate\n/qr <мәтін>\n/calc <өрнек>\n/short <url>\n/translate <lang> <мәтін>\n/quiz\n/poll сұрақ | нұсқа1 | нұсқа2\n/remind 30m <мәтін> /reminders /delremind <id>\n/id /stats\n/admin /users /users top /user <ID>\n/admins /addadmin <ID> /deladmin <ID>\n/broadcast <мәтін> /export /backup /ban <ID> /unban <ID> /setlimit <сан>\nТопта: /warn /mute /kick (reply арқылы)")

async def cmd_reset(u: Update, c: ContextTypes.DEFAULT_TYPE):
    bump(u.effective_user.id, u.effective_user)
    hist_clear(u.effective_user.id)
    await u.message.reply_text("Әңгіме тарихы тазартылды. Жадтағы атым, атың, фактілер сақталып қалды.")

async def cmd_memory(u: Update, c: ContextTypes.DEFAULT_TYPE):
    uid = u.effective_user.id
    bump(uid, u.effective_user)
    m = mem_all(uid)
    facts = facts_get(uid, 30)
    lines = ["💾 Мен сен туралы мыналарды есте сақтап тұрмын:\n"]
    if m.get("bot_name"):
        lines.append(f"• Менің атым: {m['bot_name']}")
    if m.get("user_name"):
        lines.append(f"• Сенің атың: {m['user_name']}")
    if m.get("persona"):
        lines.append(f"• Режим: {m['persona']}")
    if m.get("voice_type"):
        lines.append(f"• Дауыс түрі: {m['voice_type']}")
    if facts:
        lines.append("• Фактілер:")
        for f in facts:
            lines.append(f"   – {f}")
    if len(lines) == 1:
        lines.append("(әзірге ештеңе жоқ)")
    lines.append("\nӨшіру үшін: /forget <сөз>")
    await u.message.reply_text("\n".join(lines))

async def cmd_forget(u: Update, c: ContextTypes.DEFAULT_TYPE):
    uid = u.effective_user.id
    bump(uid, u.effective_user)
    if not c.args:
        await u.message.reply_text("Қолдану: /forget <сөз>")
        return
    text = " ".join(c.args)
    facts_del(uid, text)
    if text in ("bot_name", "user_name", "persona", "voice_type"):
        con = db()
        con.execute("DELETE FROM memory WHERE uid=? AND key=?", (uid, text))
        con.commit()
        con.close()
    await u.message.reply_text(f"Жадтан «{text}» өшірілді (бар болса).")

async def cmd_profile(u: Update, c: ContextTypes.DEFAULT_TYPE):
    uid = u.effective_user.id
    bump(uid, u.effective_user)
    u2 = user_get(uid)
    facts = facts_get(uid, 50)
    await u.message.reply_text(f"👤 Профиль:\nID: {uid}\nАты: {u.effective_user.first_name or '-'}\nТіл: {u2.get('lang', 'auto')}\nДауыс: {'қосулы' if u2.get('voice') else 'өшірулі'}\nХабар саны: {int(u2.get('msg_count') or 0)}\nФактілер саны: {len(facts)}")

async def cmd_lang(u: Update, c: ContextTypes.DEFAULT_TYPE):
    uid = u.effective_user.id
    bump(uid, u.effective_user)
    if not c.args:
        cur = user_get(uid).get("lang", "auto")
        await u.message.reply_text(f"Қазіргі тіл: {cur}\nҚолдану: /lang kk|ru|en|auto")
        return
    code = c.args[0].lower()
    if code not in ("kk", "ru", "en", "auto"):
        await u.message.reply_text("Тек: kk, ru, en, auto")
        return
    user_set(uid, lang=code)
    await u.message.reply_text(f"Тіл орнатылды: {code}")

async def cmd_voice(u: Update, c: ContextTypes.DEFAULT_TYPE):
    uid = u.effective_user.id
    bump(uid, u.effective_user)
    if not c.args:
        cur = user_get(uid).get("voice", 0)
        await u.message.reply_text(f"Дауыс режимі: {'қосулы' if cur else 'өшірулі'}\nҚолдану: /voice on|off")
        return
    if c.args[0].lower() == "on":
        user_set(uid, voice=1)
        await u.message.reply_text("🎙️ Дауыс режимі қосылды.")
    elif c.args[0].lower() == "off":
        user_set(uid, voice=0)
        await u.message.reply_text("Дауыс режимі өшірілді.")
    else:
        await u.message.reply_text("Тек: /voice on немесе /voice off")

async def cmd_voice_type(u: Update, c: ContextTypes.DEFAULT_TYPE):
    uid = u.effective_user.id
    bump(uid, u.effective_user)
    if not c.args:
        cur = mem_get(uid, "voice_type") or "kk_female"
        await u.message.reply_text(f"Қазіргі дауыс: {cur}\nҚолдану: /voice_type kk_female|kk_male|ru_female|ru_male|en_female|en_male")
        return
    vt = c.args[0].lower()
    if vt not in VOICES:
        await u.message.reply_text("Қате. Тізім: " + ", ".join(VOICES.keys()))
        return
    mem_set(uid, "voice_type", vt)
    await u.message.reply_text(f"Дауыс түрі орнатылды: {vt}")

async def cmd_mode(u: Update, c: ContextTypes.DEFAULT_TYPE):
    uid = u.effective_user.id
    bump(uid, u.effective_user)
    if not c.args:
        cur = mem_get(uid, "persona") or "default"
        await u.message.reply_text(f"Қазіргі режим: {cur}\nҚолдану: /mode teacher|programmer|friend|poet|default")
        return
    pm = c.args[0].lower()
    if pm not in PERSONAS:
        await u.message.reply_text("Тек: " + ", ".join(PERSONAS.keys()))
        return
    mem_set(uid, "persona", pm)
    await u.message.reply_text(f"Режим орнатылды: {pm}")

async def cmd_draw(u: Update, c: ContextTypes.DEFAULT_TYPE):
    uid = u.effective_user.id
    bump(uid, u.effective_user)
    if not c.args:
        await u.message.reply_text("Қолдану: /draw <сипаттама>")
        return
    if not check_rate(uid):
        await u.message.reply_text("Тым жиі сұраныс. Сәл күте тұр.")
        return
    prompt = " ".join(c.args)
    await c.bot.send_chat_action(u.effective_chat.id, ChatAction.UPLOAD_PHOTO)
    try:
        data, mime = await pollinations_image(prompt)
        stat_inc("images_generated")
        await u.message.reply_photo(photo=io.BytesIO(data), caption=f"🎨 {prompt[:900]}")
    except Exception as ex:
        await u.message.reply_text(f"Сурет салу қатесі: {str(ex)[:2000]}")

async def cmd_search(u: Update, c: ContextTypes.DEFAULT_TYPE):
    uid = u.effective_user.id
    bump(uid, u.effective_user)
    if not c.args:
        await u.message.reply_text("Қолдану: /search <сұрақ>")
        return
    q = " ".join(c.args)
    await c.bot.send_chat_action(u.effective_chat.id, ChatAction.TYPING)
    try:
        ans = await gemini_search(q)
    except Exception as ex:
        try:
            ans = await gemini_chat([{"role": "user", "parts": [{"text": q}]}], uid)
        except Exception as ex2:
            await u.message.reply_text(f"Қате: {str(ex2)[:2000]}")
            return
    for i in range(0, len(ans), 4096):
        await u.message.reply_text(ans[i:i+4096])

async def fetch_url_text(url):
    async with httpx.AsyncClient(timeout=30, follow_redirects=True, headers={"User-Agent": "Mozilla/5.0"}) as cli:
        r = await cli.get(url)
        r.raise_for_status()
        ct = r.headers.get("content-type", "")
        if "html" not in ct.lower():
            return None
        h = r.text
        h = re.sub(r"<(script|style)[^>]*>.*?</\1>", " ", h, flags=re.S | re.I)
        h = re.sub(r"<[^>]+>", " ", h)
        h = html.unescape(h)
        h = re.sub(r"\s+", " ", h).strip()
        return h[:15000]

async def cmd_summarize(u: Update, c: ContextTypes.DEFAULT_TYPE):
    uid = u.effective_user.id
    bump(uid, u.effective_user)
    if not c.args:
        await u.message.reply_text("Қолдану: /summarize <url>")
        return
    url = c.args[0]
    await c.bot.send_chat_action(u.effective_chat.id, ChatAction.TYPING)
    try:
        txt = await fetch_url_text(url)
        if not txt:
            await u.message.reply_text("Бұл сілтемеден мәтін алу мүмкін болмады.")
            return
        ans = await gemini_simple(f"Мына беттің қысқаша мазмұнын жаз:\n\n{txt}", system="You summarize web pages concisely.")
    except Exception as ex:
        await u.message.reply_text(f"Қате: {str(ex)[:2000]}")
        return
    for i in range(0, len(ans), 4096):
        await u.message.reply_text(ans[i:i+4096])

async def cmd_weather(u: Update, c: ContextTypes.DEFAULT_TYPE):
    uid = u.effective_user.id
    bump(uid, u.effective_user)
    city = " ".join(c.args) if c.args else "Almaty"
    try:
        async with httpx.AsyncClient(timeout=20) as cli:
            r = await cli.get(f"https://wttr.in/{quote(city)}?format=3")
            r.raise_for_status()
            await u.message.reply_text(f"🌦 {r.text.strip()}")
    except Exception as ex:
        await u.message.reply_text(f"Ауа райы қатесі: {ex}")

async def cmd_rate(u: Update, c: ContextTypes.DEFAULT_TYPE):
    uid = u.effective_user.id
    bump(uid, u.effective_user)
    try:
        async with httpx.AsyncClient(timeout=20) as cli:
            r = await cli.get("https://open.er-api.com/v6/latest/USD")
            j = r.json()
            rates = j.get("rates", {})
            await u.message.reply_text(f"💱 1 USD = {rates.get('KZT', '?')} KZT\n1 USD = {rates.get('RUB', '?')} RUB\n1 USD = {rates.get('EUR', '?')} EUR")
    except Exception as ex:
        await u.message.reply_text(f"Бағам қатесі: {ex}")

async def cmd_qr(u: Update, c: ContextTypes.DEFAULT_TYPE):
    uid = u.effective_user.id
    bump(uid, u.effective_user)
    if not c.args:
        await u.message.reply_text("Қолдану: /qr <мәтін>")
        return
    txt = " ".join(c.args)
    url = f"https://api.qrserver.com/v1/create-qr-code/?size=400x400&data={quote(txt)}"
    await c.bot.send_chat_action(u.effective_chat.id, ChatAction.UPLOAD_PHOTO)
    try:
        async with httpx.AsyncClient(timeout=30) as cli:
            r = await cli.get(url)
            r.raise_for_status()
            await u.message.reply_photo(photo=io.BytesIO(r.content), caption=f"QR: {txt[:200]}")
    except Exception as ex:
        await u.message.reply_text(f"QR қатесі: {ex}")

async def cmd_calc(u: Update, c: ContextTypes.DEFAULT_TYPE):
    uid = u.effective_user.id
    bump(uid, u.effective_user)
    if not c.args:
        await u.message.reply_text("Қолдану: /calc 2+2*2")
        return
    expr = " ".join(c.args)
    if not re.match(r'^[0-9+\-*/(). %]+$', expr):
        await u.message.reply_text("Тек сандар мен + - * / ( ) % рұқсат.")
        return
    try:
        val = eval(expr, {"__builtins__": {}}, {})
        await u.message.reply_text(f"🧮 {expr} = {val}")
    except Exception:
        await u.message.reply_text("Өрнекті түсінбедім.")

async def cmd_short(u: Update, c: ContextTypes.DEFAULT_TYPE):
    uid = u.effective_user.id
    bump(uid, u.effective_user)
    if not c.args:
        await u.message.reply_text("Қолдану: /short <url>")
        return
    url = c.args[0]
    try:
        async with httpx.AsyncClient(timeout=20) as cli:
            r = await cli.get("https://is.gd/create.php", params={"format": "simple", "url": url})
            r.raise_for_status()
            await u.message.reply_text(f"🔗 {r.text.strip()}")
    except Exception as ex:
        await u.message.reply_text(f"Қысқарту қатесі: {ex}")

async def cmd_translate(u: Update, c: ContextTypes.DEFAULT_TYPE):
    uid = u.effective_user.id
    bump(uid, u.effective_user)
    if not c.args:
        await u.message.reply_text("Қолдану: /translate <lang> <мәтін>\nНемесе хабарламаға reply жасап: /translate <lang>")
        return
    lang = c.args[0]
    text = " ".join(c.args[1:]) if len(c.args) > 1 else ""
    if not text and u.message.reply_to_message:
        text = u.message.reply_to_message.text or ""
    if not text:
        await u.message.reply_text("Аударатын мәтін жоқ.")
        return
    try:
        ans = await gemini_simple(f"Translate to {lang}: {text}", system="You are a translator. Return only the translation.")
        await u.message.reply_text(ans)
    except Exception as ex:
        await u.message.reply_text(f"Аударма қатесі: {ex}")

async def cmd_quiz(u: Update, c: ContextTypes.DEFAULT_TYPE):
    uid = u.effective_user.id
    bump(uid, u.effective_user)
    q = random.choice(QUIZ)
    try:
        await c.bot.send_poll(chat_id=u.effective_chat.id, question=q["q"], options=q["o"], type="quiz", correct_option_id=q["c"], is_anonymous=False)
    except Exception as ex:
        await u.message.reply_text(f"Quiz қатесі: {ex}")

async def cmd_poll(u: Update, c: ContextTypes.DEFAULT_TYPE):
    uid = u.effective_user.id
    bump(uid, u.effective_user)
    text = " ".join(c.args)
    parts = [p.strip() for p in text.split("|") if p.strip()]
    if len(parts) < 3:
        await u.message.reply_text("Қолдану: /poll Сұрақ | нұсқа1 | нұсқа2 ...")
        return
    try:
        await c.bot.send_poll(chat_id=u.effective_chat.id, question=parts[0], options=parts[1:], is_anonymous=False)
    except Exception as ex:
        await u.message.reply_text(f"Poll қатесі: {ex}")

async def cmd_remind(u: Update, c: ContextTypes.DEFAULT_TYPE):
    uid = u.effective_user.id
    bump(uid, u.effective_user)
    if not c.args:
        await u.message.reply_text("Қолдану: /remind 30m дәрі ішу")
        return
    res = parse_remind(c.args)
    if not res:
        await u.message.reply_text("Уақытты түсінбедім. Мысалы: 30m, 2h, 09:00")
        return
    due, text, repeat = res
    if not text:
        await u.message.reply_text("Мәтінді де жаз.")
        return
    rid = reminder_add(uid, u.effective_chat.id, text, due, repeat)
    when = datetime.fromtimestamp(due).strftime("%d.%m.%Y %H:%M")
    rep = f" (қайталанады: {repeat})" if repeat else ""
    await u.message.reply_text(f"✅ Еске салу №{rid}: {when}{rep}\n{text}")

async def cmd_reminders(u: Update, c: ContextTypes.DEFAULT_TYPE):
    uid = u.effective_user.id
    bump(uid, u.effective_user)
    rs = reminders_get(uid)
    if not rs:
        await u.message.reply_text("Еске салулар жоқ.")
        return
    lines = ["⏰ Белсенді еске салулар:\n"]
    for r in rs:
        when = datetime.fromtimestamp(r["due"]).strftime("%d.%m %H:%M")
        rep = f" [{r['repeat']}]" if r["repeat"] else ""
        lines.append(f"#{r['id']} — {when}{rep} — {r['text'][:60]}")
    await u.message.reply_text("\n".join(lines))

async def cmd_delremind(u: Update, c: ContextTypes.DEFAULT_TYPE):
    uid = u.effective_user.id
    bump(uid, u.effective_user)
    if not c.args:
        await u.message.reply_text("Қолдану: /delremind <id>")
        return
    try:
        rid = int(c.args[0])
    except:
        await u.message.reply_text("ID сан болуы керек.")
        return
    reminder_del(uid, rid)
    await u.message.reply_text(f"Еске салу №{rid} өшірілді.")

async def cmd_id(u: Update, c: ContextTypes.DEFAULT_TYPE):
    bump(u.effective_user.id, u.effective_user)
    await u.message.reply_text(f"User ID: {u.effective_user.id}\nChat ID: {u.effective_chat.id}\nChat type: {u.effective_chat.type}")

async def cmd_stats(u: Update, c: ContextTypes.DEFAULT_TYPE):
    uid = u.effective_user.id
    bump(uid, u.effective_user)
    u2 = user_get(uid)
    s = stats_get()
    await u.message.reply_text(f"📊 Жалпы статистика:\nЧат сұраныстары: {s.get('chat_calls', 0)}\nСурет салынды: {s.get('images_generated', 0)}\nТокендер: {s.get('total_tokens', 0)}\n\n👤 Сенің деректерің:\nТіл: {u2.get('lang', 'auto')}\nДауыс: {'қосулы' if u2.get('voice') else 'өшірулі'}\nХабар саны: {int(u2.get('msg_count') or 0)}\nФактілер: {len(facts_get(uid, 100))}")

async def cmd_users(u: Update, c: ContextTypes.DEFAULT_TYPE):
    if not is_admin(u.effective_user.id):
        await u.message.reply_text("Тек админ үшін.")
        return
    bump(u.effective_user.id, u.effective_user)
    con = db()
    total = con.execute("SELECT COUNT(*) FROM users").fetchone()[0]
    active = con.execute("SELECT COUNT(*) FROM users WHERE COALESCE(msg_count,0) > 0").fetchone()[0]
    if c.args and c.args[0].lower() == "top":
        rows = con.execute("SELECT uid, username, first_name, msg_count, last_seen, created, lang, voice FROM users ORDER BY COALESCE(msg_count,0) DESC, uid LIMIT 50").fetchall()
        title = "🏆 Топ-50 қолданушы"
    else:
        rows = con.execute("SELECT uid, username, first_name, msg_count, last_seen, created, lang, voice FROM users ORDER BY COALESCE(last_seen, created) DESC LIMIT 50").fetchall()
        title = "🕒 Соңғы 50 белсенді"
    con.close()
    lines = [f"{title}\nБарлығы: {total}, белсенді: {active}", ""]
    for r in rows:
        uname = ("@" + r["username"]) if r["username"] else "—"
        name = r["first_name"] or "—"
        cnt = int(r["msg_count"] or 0)
        ts = r["last_seen"] or r["created"] or 0
        when = datetime.fromtimestamp(ts).strftime("%d.%m %H:%M") if ts else "—"
        voice = "🔊" if r["voice"] else ""
        lines.append(f"{r['uid']} | {uname} | {name} | {cnt} хабар | {when} | {r['lang']} {voice}")
    lines.append("\nТолығырақ: /user <ID>")
    text = "\n".join(lines)
    for i in range(0, len(text), 4096):
        await u.message.reply_text(text[i:i+4096])

async def cmd_user(u: Update, c: ContextTypes.DEFAULT_TYPE):
    if not is_admin(u.effective_user.id):
        await u.message.reply_text("Тек админ үшін.")
        return
    bump(u.effective_user.id, u.effective_user)
    if not c.args:
        await u.message.reply_text("Қолдану: /user <ID>")
        return
    try:
        uid_q = int(c.args[0])
    except:
        await u.message.reply_text("ID сан болуы керек.")
        return
    con = db()
    r = con.execute("SELECT * FROM users WHERE uid=?", (uid_q,)).fetchone()
    if not r:
        con.close()
        await u.message.reply_text("Мұндай қолданушы жоқ.")
        return
    facts = con.execute("SELECT COUNT(*) FROM facts WHERE uid=?", (uid_q,)).fetchone()[0]
    rems = con.execute("SELECT COUNT(*) FROM reminders WHERE uid=? AND done=0", (uid_q,)).fetchone()[0]
    con.close()
    ts = r["last_seen"] or r["created"] or 0
    when = datetime.fromtimestamp(ts).strftime("%d.%m.%Y %H:%M") if ts else "—"
    created = datetime.fromtimestamp(r["created"]).strftime("%d.%m.%Y %H:%M") if r["created"] else "—"
    uname = ("@" + r["username"]) if r["username"] else "—"
    await u.message.reply_text(f"👤 ID: {r['uid']}\nUsername: {uname}\nАты: {r['first_name'] or '—'}\nТіл: {r['lang']}\nДауыс: {'қосулы' if r['voice'] else 'өшірулі'}\nХабар саны: {int(r['msg_count'] or 0)}\nСоңғы белсенділік: {when}\nТіркелген: {created}\nФактілер: {facts}\nЕске салулар: {rems}\nБұғатталған: {'иә' if r['banned'] else 'жоқ'}")

async def cmd_admins(u: Update, c: ContextTypes.DEFAULT_TYPE):
    if not is_admin(u.effective_user.id):
        await u.message.reply_text("Тек админ үшін.")
        return
    bump(u.effective_user.id, u.effective_user)
    con = db()
    rows = con.execute("SELECT uid FROM admins ORDER BY uid").fetchall()
    con.close()
    env_ids = ", ".join(str(x) for x in sorted(ADMIN_IDS))
    db_ids = ", ".join(str(r["uid"]) for r in rows) or "жоқ"
    await u.message.reply_text(f"👑 Негізгі админ(дер): {env_ids}\n➕ Қосылған админдер: {db_ids}\n\nҚосу: /addadmin <ID>\nӨшіру: /deladmin <ID>")

async def cmd_addadmin(u: Update, c: ContextTypes.DEFAULT_TYPE):
    if not is_admin(u.effective_user.id):
        await u.message.reply_text("Тек админ үшін.")
        return
    bump(u.effective_user.id, u.effective_user)
    if not c.args:
        await u.message.reply_text("Қолдану: /addadmin <ID>")
        return
    try:
        new_id = int(c.args[0])
    except:
        await u.message.reply_text("ID сан болуы керек.")
        return
    con = db()
    con.execute("INSERT OR IGNORE INTO admins (uid) VALUES (?)", (new_id,))
    con.commit()
    con.close()
    await u.message.reply_text(f"✅ {new_id} админ ретінде қосылды.")

async def cmd_deladmin(u: Update, c: ContextTypes.DEFAULT_TYPE):
    if not is_admin(u.effective_user.id):
        await u.message.reply_text("Тек админ үшін.")
        return
    bump(u.effective_user.id, u.effective_user)
    if not c.args:
        await u.message.reply_text("Қолдану: /deladmin <ID>")
        return
    try:
        del_id = int(c.args[0])
    except:
        await u.message.reply_text("ID сан болуы керек.")
        return
    if del_id in ADMIN_IDS:
        await u.message.reply_text("Бұл негізгі админ (.env ішінде).")
        return
    con = db()
    con.execute("DELETE FROM admins WHERE uid=?", (del_id,))
    con.commit()
    con.close()
    await u.message.reply_text(f"🗑 {del_id} админнен өшірілді.")

async def cmd_admin(u: Update, c: ContextTypes.DEFAULT_TYPE):
    if not is_admin(u.effective_user.id):
        await u.message.reply_text("Тек админ үшін.")
        return
    bump(u.effective_user.id, u.effective_user)
    con = db()
    uc = con.execute("SELECT COUNT(*) FROM users").fetchone()[0]
    mc = con.execute("SELECT COUNT(*) FROM memory").fetchone()[0]
    fc = con.execute("SELECT COUNT(*) FROM facts").fetchone()[0]
    rc = con.execute("SELECT COUNT(*) FROM reminders WHERE done=0").fetchone()[0]
    total_msg = con.execute("SELECT COALESCE(SUM(COALESCE(msg_count,0)),0) FROM users").fetchone()[0]
    banned = con.execute("SELECT COUNT(*) FROM users WHERE banned=1").fetchone()[0]
    top = con.execute("SELECT uid, username, first_name, msg_count FROM users ORDER BY COALESCE(msg_count,0) DESC, uid LIMIT 5").fetchall()
    con.close()
    s = stats_get()
    lines = [f"🛡️ Админ панель:", f"Қолданушылар: {uc}", f"Бұғатталған: {banned}", f"Жалпы хабарлар: {total_msg}", f"Жад жазбалары: {mc}", f"Фактілер: {fc}", f"Белсенді еске салулар: {rc}", f"Чат сұраныстары: {s.get('chat_calls', 0)}", f"Суреттер: {s.get('images_generated', 0)}", f"Токендер: {s.get('total_tokens', 0)}", "", "🏆 Топ 5:"]
    for r in top:
        uname = ("@" + r["username"]) if r["username"] else "—"
        lines.append(f"{r['uid']} {uname} — {int(r['msg_count'] or 0)} хабар")
    lines.append("\nТолық тізім: /users (немесе /users top)")
    await u.message.reply_text("\n".join(lines))

async def cmd_broadcast(u: Update, c: ContextTypes.DEFAULT_TYPE):
    if not is_admin(u.effective_user.id):
        await u.message.reply_text("Тек админ үшін.")
        return
    if not c.args:
        await u.message.reply_text("Қолдану: /broadcast <мәтін>")
        return
    text = " ".join(c.args)
    con = db()
    rows = con.execute("SELECT uid FROM users WHERE banned=0").fetchall()
    con.close()
    ok = 0
    for r in rows:
        try:
            await c.bot.send_message(r["uid"], f"📢 {text}")
            ok += 1
        except Exception:
            pass
        await asyncio.sleep(0.05)
    await u.message.reply_text(f"Жіберілді: {ok}/{len(rows)}")

async def cmd_export(u: Update, c: ContextTypes.DEFAULT_TYPE):
    if not is_admin(u.effective_user.id):
        await u.message.reply_text("Тек админ үшін.")
        return
    con = db()
    rows = con.execute("SELECT uid, username, first_name, lang, voice, msg_count, last_seen, created, banned FROM users ORDER BY uid").fetchall()
    con.close()
    buf = io.StringIO()
    w = csv.writer(buf)
    w.writerow(["uid", "username", "first_name", "lang", "voice", "msg_count", "last_seen", "created", "banned"])
    for r in rows:
        w.writerow([r["uid"], r["username"], r["first_name"], r["lang"], r["voice"], r["msg_count"], r["last_seen"], r["created"], r["banned"]])
    data = buf.getvalue().encode("utf-8")
    await u.message.reply_document(document=io.BytesIO(data), filename="users.csv", caption="📄 Қолданушылар тізімі")

async def cmd_backup(u: Update, c: ContextTypes.DEFAULT_TYPE):
    if not is_admin(u.effective_user.id):
        await u.message.reply_text("Тек админ үшін.")
        return
    if not DB.exists():
        await u.message.reply_text("Дерекқор жоқ.")
        return
    await u.message.reply_document(document=open(DB, "rb"), filename="bot.db", caption="💾 Дерекқор көшірмесі")

async def cmd_ban(u: Update, c: ContextTypes.DEFAULT_TYPE):
    if not is_admin(u.effective_user.id):
        await u.message.reply_text("Тек админ үшін.")
        return
    if not c.args:
        await u.message.reply_text("Қолдану: /ban <ID> [себеп]")
        return
    try:
        bid = int(c.args[0])
    except:
        await u.message.reply_text("ID сан болуы керек.")
        return
    reason = " ".join(c.args[1:]) or "себепсіз"
    user_set(bid, banned=1)
    await u.message.reply_text(f"🚫 {bid} бұғатталды. Себеп: {reason}")

async def cmd_unban(u: Update, c: ContextTypes.DEFAULT_TYPE):
    if not is_admin(u.effective_user.id):
        await u.message.reply_text("Тек админ үшін.")
        return
    if not c.args:
        await u.message.reply_text("Қолдану: /unban <ID>")
        return
    try:
        bid = int(c.args[0])
    except:
        await u.message.reply_text("ID сан болуы керек.")
        return
    user_set(bid, banned=0)
    await u.message.reply_text(f"✅ {bid} бұғаттан шығарылды.")

async def cmd_setlimit(u: Update, c: ContextTypes.DEFAULT_TYPE):
    global RATE_PER_MIN
    if not is_admin(u.effective_user.id):
        await u.message.reply_text("Тек админ үшін.")
        return
    if not c.args:
        await u.message.reply_text(f"Қазіргі лимит: {RATE_PER_MIN}/мин\nҚолдану: /setlimit <сан>")
        return
    try:
        RATE_PER_MIN = max(1, int(c.args[0]))
    except:
        await u.message.reply_text("Сан болуы керек.")
        return
    config_set("rate_limit", RATE_PER_MIN)
    await u.message.reply_text(f"Лимит орнатылды: {RATE_PER_MIN}/мин")

async def cmd_warn(u: Update, c: ContextTypes.DEFAULT_TYPE):
    if not is_admin(u.effective_user.id):
        await u.message.reply_text("Тек админ үшін.")
        return
    if not u.message.reply_to_message:
        await u.message.reply_text("Хабарламаға reply жасап /warn <себеп> жаз.")
        return
    target = u.message.reply_to_message.from_user
    reason = " ".join(c.args) or "себепсіз"
    con = db()
    con.execute("INSERT INTO warns (uid, chat_id, reason, created) VALUES (?,?,?,?)", (target.id, u.effective_chat.id, reason, time.time()))
    cnt = con.execute("SELECT COUNT(*) FROM warns WHERE uid=? AND chat_id=?", (target.id, u.effective_chat.id)).fetchone()[0]
    con.commit()
    con.close()
    await u.message.reply_text(f"⚠️ {target.first_name} ескерту алды ({cnt}). Себеп: {reason}")

async def cmd_mute(u: Update, c: ContextTypes.DEFAULT_TYPE):
    if not is_admin(u.effective_user.id):
        await u.message.reply_text("Тек админ үшін.")
        return
    if not u.message.reply_to_message:
        await u.message.reply_text("Хабарламаға reply жасап /mute жаз.")
        return
    target = u.message.reply_to_message.from_user
    try:
        await c.bot.restrict_chat_member(u.effective_chat.id, target.id, permissions=ChatPermissions(can_send_messages=False), until_date=time.time() + 3600)
        await u.message.reply_text(f"🔇 {target.first_name} 1 сағатқа үнсіз қалды.")
    except Exception as ex:
        await u.message.reply_text(f"Қате: {ex}")

async def cmd_kick(u: Update, c: ContextTypes.DEFAULT_TYPE):
    if not is_admin(u.effective_user.id):
        await u.message.reply_text("Тек админ үшін.")
        return
    if not u.message.reply_to_message:
        await u.message.reply_text("Хабарламаға reply жасап /kick жаз.")
        return
    target = u.message.reply_to_message.from_user
    try:
        await c.bot.ban_chat_member(u.effective_chat.id, target.id)
        await c.bot.unban_chat_member(u.effective_chat.id, target.id)
        await u.message.reply_text(f"👢 {target.first_name} чаттан шығарылды.")
    except Exception as ex:
        await u.message.reply_text(f"Қате: {ex}")

async def cmd_new_members(u: Update, c: ContextTypes.DEFAULT_TYPE):
    for m in u.message.new_chat_members:
        if m.id == c.bot.id:
            continue
        await u.message.reply_text(f"👋 Қош келдіңіз, {m.first_name}!")

async def cb_menu(u: Update, c: ContextTypes.DEFAULT_TYPE):
    q = u.callback_query
    await q.answer()
    data = q.data
    if data == "m_draw":
        await q.message.reply_text("Сурет салу: /draw <сипаттама>")
    elif data == "m_search":
        await q.message.reply_text("Іздеу: /search <сұрақ>")
    elif data == "m_remind":
        await q.message.reply_text("Еске салу: /remind 30m <мәтін>")
    elif data == "m_memory":
        await q.message.reply_text("Жад: /memory")
    elif data == "m_weather":
        await q.message.reply_text("Ауа райы: /weather Алматы")
    elif data == "m_help":
        await q.message.reply_text("Толық көмек: /help")

async def inline_query(u: Update, c: ContextTypes.DEFAULT_TYPE):
    q = u.inline_query.query.strip()
    if not q:
        return
    uid = u.inline_query.from_user.id
    try:
        ans = await gemini_chat([{"role": "user", "parts": [{"text": q}]}], uid)
    except Exception as ex:
        ans = f"Қате: {ex}"
    res = [InlineQueryResultArticle(id=str(time.time()), title="Yurexay", description=ans[:100], input_message_content=InputTextMessageContent(ans))]
    await u.inline_query.answer(res, cache_time=1)

async def handle_text(u: Update, c: ContextTypes.DEFAULT_TYPE):
    text = (u.message.text or "").strip()
    if not text or text.startswith("/"):
        return
    uid = u.effective_user.id
    if is_banned(uid):
        return
    if u.effective_chat.type in ("group", "supergroup"):
        low = text.lower()
        if not is_admin(uid) and any(w in low for w in BAD_WORDS):
            try:
                await u.message.delete()
                await u.message.reply_text("Матқа тыйым салынған.")
                con = db()
                con.execute("INSERT INTO warns (uid, chat_id, reason, created) VALUES (?,?,?,?)", (uid, u.effective_chat.id, "мат", time.time()))
                con.commit()
                con.close()
            except Exception:
                pass
            return
        reply = u.message.reply_to_message
        is_reply_to_bot = reply and reply.from_user and reply.from_user.id == c.bot.id
        is_mention = BOT_USERNAME and ("@" + BOT_USERNAME.lower()) in low
        if not (is_reply_to_bot or is_mention):
            return
    bump(uid, u.effective_user)
    if not check_rate(uid):
        await u.message.reply_text("Тым жиі. Сәл күте тұр.")
        return
    if re.match(r'^https?://\S+$', text):
        try:
            txt = await fetch_url_text(text)
            if txt:
                ans = await gemini_simple(f"Мына беттің қысқаша мазмұнын жаз:\n\n{txt}", system="You summarize web pages concisely.")
                await u.message.reply_text(ans[:4096])
                return
        except Exception:
            pass
    hist_add(uid, "user", text)
    hist = hist_get(uid, 20)
    contents = [{"role": ("user" if role == "user" else "model"), "parts": [{"text": txt}]} for role, txt in hist]
    await c.bot.send_chat_action(u.effective_chat.id, ChatAction.TYPING)
    try:
        ans = await gemini_chat(contents, uid)
    except Exception as ex:
        await u.message.reply_text(f"Қате: {str(ex)[:2000]}")
        return
    hist_add(uid, "assistant", ans)
    voice = user_get(uid).get("voice", 0)
    if voice:
        try:
            lang = user_get(uid).get("lang", "kk") or "kk"
            if lang == "auto":
                lang = "kk"
            vt = mem_get(uid, "voice_type")
            mp3 = await tts(ans, lang, vt)
            await u.message.reply_audio(audio=mp3, title="Yurexay", filename="reply.mp3")
        except Exception as ex:
            print("tts err:", ex)
    else:
        for i in range(0, len(ans), 4096):
            await u.message.reply_text(ans[i:i+4096])

async def handle_media(u: Update, c: ContextTypes.DEFAULT_TYPE):
    msg = u.message
    uid = u.effective_user.id
    if is_banned(uid):
        return
    bump(uid, u.effective_user)
    caption = (msg.caption or "").strip()
    if not check_rate(uid):
        await msg.reply_text("Тым жиі. Сәл күте тұр.")
        return
    media = None
    mime = None
    kind = None
    if msg.photo:
        media = msg.photo[-1]
        mime = "image/jpeg"
        kind = "фото"
    elif msg.voice:
        media = msg.voice
        mime = msg.voice.mime_type or "audio/ogg"
        kind = "дауыс"
    elif msg.video_note:
        media = msg.video_note
        mime = "video/mp4"
        kind = "кружок"
    elif msg.video:
        media = msg.video
        mime = msg.video.mime_type or "video/mp4"
        kind = "видео"
    elif msg.audio:
        media = msg.audio
        mime = msg.audio.mime_type or "audio/mpeg"
        kind = "аудио"
    elif msg.sticker:
        media = msg.sticker
        mime = "image/webp"
        kind = "стикер"
    elif msg.document:
        media = msg.document
        mime = msg.document.mime_type or "application/octet-stream"
        kind = "құжат"
    if not media:
        return
    if u.effective_chat.type in ("group", "supergroup"):
        reply = msg.reply_to_message
        is_reply_to_bot = reply and reply.from_user and reply.from_user.id == c.bot.id
        is_mention = BOT_USERNAME and ("@" + BOT_USERNAME.lower()) in caption.lower()
        if not (is_reply_to_bot or is_mention):
            return
    await c.bot.send_chat_action(u.effective_chat.id, ChatAction.TYPING)
    try:
        tg_file = await media.get_file()
        data = bytes(await tg_file.download_as_bytearray())
    except Exception as ex:
        await msg.reply_text(f"Файл жүктеу қатесі: {ex}")
        return
    if len(data) > MAX_FILE_BYTES:
        await msg.reply_text(f"Файл тым үлкен ({len(data)//1024//1024} MB). 18 MB лимит.")
        return
    if caption.lower().startswith("/edit") and kind == "фото":
        prompt = caption[5:].strip() or "Осы суретті өңде"
        await c.bot.send_chat_action(u.effective_chat.id, ChatAction.UPLOAD_PHOTO)
        try:
            out_data, out_mime = await pollinations_image(prompt)
            stat_inc("images_generated")
            await msg.reply_photo(photo=io.BytesIO(out_data), caption=f"🎨 {prompt[:900]}")
        except Exception as ex:
            await msg.reply_text(f"Өңдеу қатесі: {str(ex)[:2000]}")
        return
    b64 = base64.b64encode(data).decode()
    if caption.lower().startswith("/ocr"):
        prompt = "Мына суреттегі мәтінді толық оқып бер."
    else:
        prompt = caption if caption else f"Бұл не? ({kind})"
    hist_add(uid, "user", f"[{kind}] {prompt}")
    hist = hist_get(uid, 10)
    contents = [{"role": ("user" if role == "user" else "model"), "parts": [{"text": txt}]} for role, txt in list(hist)[:-1]]
    contents.append({"role": "user", "parts": [{"inline_data": {"mime_type": mime, "data": b64}}, {"text": prompt}]})
    try:
        ans = await gemini_chat(contents, uid)
    except Exception as ex:
        await msg.reply_text(f"Қате: {str(ex)[:2000]}")
        return
    hist_add(uid, "assistant", ans)
    voice = user_get(uid).get("voice", 0)
    if voice:
        try:
            lang = user_get(uid).get("lang", "kk") or "kk"
            if lang == "auto":
                lang = "kk"
            vt = mem_get(uid, "voice_type")
            mp3 = await tts(ans, lang, vt)
            await msg.reply_audio(audio=mp3, title="Yurexay", filename="reply.mp3")
        except Exception as ex:
            print("tts err:", ex)
    else:
        for i in range(0, len(ans), 4096):
            await msg.reply_text(ans[i:i+4096])

async def check_reminders(context):
    try:
        con = db()
        now = time.time()
        rows = con.execute("SELECT * FROM reminders WHERE done=0 AND due<=?", (now,)).fetchall()
        for r in rows:
            try:
                await context.bot.send_message(r["chat_id"], f"⏰ Еске салу: {r['text']}")
            except Exception as e:
                print("remind send err:", e)
            if r["repeat"]:
                delta = {"hourly": 3600, "daily": 86400, "weekly": 604800}.get(r["repeat"], 86400)
                con.execute("UPDATE reminders SET due=? WHERE id=?", (now + delta, r["id"]))
            else:
                con.execute("UPDATE reminders SET done=1 WHERE id=?", (r["id"],))
        con.commit()
        con.close()
    except Exception as e:
        print("check_reminders err:", e)

async def auto_backup(context):
    try:
        bd = pathlib.Path("backup")
        bd.mkdir(exist_ok=True)
        ts = datetime.now().strftime("%Y%m%d_%H%M%S")
        shutil.copy2(DB, bd / f"bot_{ts}.db")
        files = sorted(bd.glob("bot_*.db"))
        for f in files[:-7]:
            f.unlink(missing_ok=True)
    except Exception as e:
        print("backup err:", e)

async def daily_report(context):
    try:
        con = db()
        uc = con.execute("SELECT COUNT(*) FROM users").fetchone()[0]
        mc = con.execute("SELECT COALESCE(SUM(COALESCE(msg_count,0)),0) FROM users").fetchone()[0]
        con.close()
        s = stats_get()
        text = f"📊 Күндік есеп:\nҚолданушылар: {uc}\nХабарлар: {mc}\nЧат сұраныстары: {s.get('chat_calls', 0)}\nСуреттер: {s.get('images_generated', 0)}\nТокендер: {s.get('total_tokens', 0)}"
        for aid in ADMIN_IDS:
            try:
                await context.bot.send_message(aid, text)
            except Exception:
                pass
    except Exception as e:
        print("daily err:", e)

async def post_init(app):
    global BOT_USERNAME, RATE_PER_MIN
    BOT_USERNAME = app.bot.username
    print("Bot username:", BOT_USERNAME)
    rl = config_get("rate_limit")
    if rl:
        try:
            RATE_PER_MIN = int(rl)
        except Exception:
            pass
    if app.job_queue:
        app.job_queue.run_repeating(check_reminders, interval=30, first=5)
        app.job_queue.run_repeating(auto_backup, interval=6 * 3600, first=60)
        app.job_queue.run_daily(daily_report, time=dtime(hour=21, minute=0))
    cmds = [BotCommand("start", "Бастау"), BotCommand("help", "Көмек"), BotCommand("reset", "Тарихты тазалау"), BotCommand("memory", "Жадты көру"), BotCommand("forget", "Жадтан өшіру"), BotCommand("profile", "Профиль"), BotCommand("lang", "Тіл"), BotCommand("voice", "Дауыспен жауап"), BotCommand("voice_type", "Дауыс түрі"), BotCommand("mode", "Режим"), BotCommand("draw", "Сурет салу"), BotCommand("search", "Google іздеу"), BotCommand("summarize", "Сілтеме қорытындысы"), BotCommand("weather", "Ауа райы"), BotCommand("rate", "Валюта бағамы"), BotCommand("qr", "QR код"), BotCommand("calc", "Калькулятор"), BotCommand("short", "Қысқа сілтеме"), BotCommand("translate", "Аударма"), BotCommand("quiz", "Викторина"), BotCommand("poll", "Дауыс беру"), BotCommand("remind", "Еске салу"), BotCommand("reminders", "Еске салулар"), BotCommand("delremind", "Еске салуды өшіру"), BotCommand("id", "ID көрсету"), BotCommand("stats", "Статистика"), BotCommand("admin", "Админ"), BotCommand("users", "Қолданушылар"), BotCommand("user", "Қолданушы"), BotCommand("admins", "Админдер"), BotCommand("addadmin", "Админ қосу"), BotCommand("deladmin", "Админ өшіру"), BotCommand("broadcast", "Хабарлама жіберу"), BotCommand("export", "CSV экспорт"), BotCommand("backup", "Дерекқор көшірмесі"), BotCommand("ban", "Бұғаттау"), BotCommand("unban", "Бұғаттан шығару"), BotCommand("setlimit", "Лимит орнату"), BotCommand("warn", "Ескерту"), BotCommand("mute", "Үнсіз қалдыру"), BotCommand("kick", "Чаттан шығару")]
    await app.bot.set_my_commands(cmds)


import threading
from http.server import HTTPServer, BaseHTTPRequestHandler

class HealthHandler(BaseHTTPRequestHandler):
    def do_GET(self):
        self.send_response(200)
        self.end_headers()
        self.wfile.write(b"OK")
    def log_message(self, format, *args):
        pass

def start_health_server():
    port = int(os.environ.get("PORT", "8080"))
    srv = HTTPServer(("0.0.0.0", port), HealthHandler)
    threading.Thread(target=srv.serve_forever, daemon=True).start()

def main():
    start_health_server()
    db_init()
    app = Application.builder().token(TG_TOKEN).post_init(post_init).build()
    app.add_handler(CommandHandler("start", cmd_start))
    app.add_handler(CommandHandler("help", cmd_help))
    app.add_handler(CommandHandler("reset", cmd_reset))
    app.add_handler(CommandHandler("memory", cmd_memory))
    app.add_handler(CommandHandler("forget", cmd_forget))
    app.add_handler(CommandHandler("profile", cmd_profile))
    app.add_handler(CommandHandler("lang", cmd_lang))
    app.add_handler(CommandHandler("voice", cmd_voice))
    app.add_handler(CommandHandler("voice_type", cmd_voice_type))
    app.add_handler(CommandHandler("mode", cmd_mode))
    app.add_handler(CommandHandler("draw", cmd_draw))
    app.add_handler(CommandHandler("search", cmd_search))
    app.add_handler(CommandHandler("summarize", cmd_summarize))
    app.add_handler(CommandHandler("weather", cmd_weather))
    app.add_handler(CommandHandler("rate", cmd_rate))
    app.add_handler(CommandHandler("qr", cmd_qr))
    app.add_handler(CommandHandler("calc", cmd_calc))
    app.add_handler(CommandHandler("short", cmd_short))
    app.add_handler(CommandHandler("translate", cmd_translate))
    app.add_handler(CommandHandler("quiz", cmd_quiz))
    app.add_handler(CommandHandler("poll", cmd_poll))
    app.add_handler(CommandHandler("remind", cmd_remind))
    app.add_handler(CommandHandler("reminders", cmd_reminders))
    app.add_handler(CommandHandler("delremind", cmd_delremind))
    app.add_handler(CommandHandler("id", cmd_id))
    app.add_handler(CommandHandler("stats", cmd_stats))
    app.add_handler(CommandHandler("admin", cmd_admin))
    app.add_handler(CommandHandler("users", cmd_users))
    app.add_handler(CommandHandler("user", cmd_user))
    app.add_handler(CommandHandler("admins", cmd_admins))
    app.add_handler(CommandHandler("addadmin", cmd_addadmin))
    app.add_handler(CommandHandler("deladmin", cmd_deladmin))
    app.add_handler(CommandHandler("broadcast", cmd_broadcast))
    app.add_handler(CommandHandler("export", cmd_export))
    app.add_handler(CommandHandler("backup", cmd_backup))
    app.add_handler(CommandHandler("ban", cmd_ban))
    app.add_handler(CommandHandler("unban", cmd_unban))
    app.add_handler(CommandHandler("setlimit", cmd_setlimit))
    app.add_handler(CommandHandler("warn", cmd_warn))
    app.add_handler(CommandHandler("mute", cmd_mute))
    app.add_handler(CommandHandler("kick", cmd_kick))
    app.add_handler(CallbackQueryHandler(cb_menu))
    app.add_handler(InlineQueryHandler(inline_query))
    app.add_handler(MessageHandler(filters.StatusUpdate.NEW_CHAT_MEMBERS, cmd_new_members))
    app.add_handler(MessageHandler(filters.TEXT & ~filters.COMMAND, handle_text))
    app.add_handler(MessageHandler(filters.PHOTO | filters.VOICE | filters.VIDEO_NOTE | filters.VIDEO | filters.AUDIO | filters.Sticker.ALL | filters.Document.ALL, handle_media))
    print("Бот қосылды! Барлық функциялар белсенді.")
    app.run_polling(allowed_updates=Update.ALL_TYPES)

main()
