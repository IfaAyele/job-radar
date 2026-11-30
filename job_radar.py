import sqlite3, time, json, re, html, os, sys
from datetime import datetime, timezone, timedelta
from concurrent.futures import ThreadPoolExecutor
from urllib.parse import urljoin, urlparse
import requests, feedparser
from plyer import notification

# ---- Settings: edit config.json in the repo, no code changes needed. ----
DEFAULT_CONFIG = {
    "language_keywords": ["amharic", "oromo", "afaan", "ethiopia"],
    "role_keywords": ["ai trainer", "ai training", "annotator", "annotation",
                      "transcription", "data labeling"],
    "exclude_keywords": [],          # a job whose TITLE has one of these is ignored
    "alert_max_age_hours": 72,       # only alert for jobs posted within this many hours (null = any)
    "digest_max_age_hours": 168,     # Refresh digest looks this far back (168 = 7 days, null = any)
    "include_unknown_date": True,    # jobs with no posted date: allowed or not
    "min_score_for_own_alert": 70,   # lower = more separate pings
    "max_own_alerts": 5,             # max separate pings per check
    "digest_jobs": 5,                # jobs shown as separate pings in a digest
    "heartbeat_hour": 8,             # daily alive ping after this hour, Ethiopia time (null = off)
    "lever_boards": ["appen", "weloglobal"],
    "greenhouse_boards": ["agency"],
    "workable_boards": ["acclaro"],
    # Plain careers pages with no job feed. The bot opens the page, follows every link whose
    # path matches link_pattern (a regex) and treats each linked page as one job.
    "watch_pages": [{"name": "GeoPoll", "url": "https://www.geopoll.com/about-us/careers/",
                     "link_pattern": "/about-us/careers/[^/]+/?$"}],
}


def load_config():
    cfg = dict(DEFAULT_CONFIG)
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "config.json")
    try:
        with open(path, encoding="utf-8") as f:
            user = json.load(f)
        for k, v in user.items():
            if k in cfg:
                cfg[k] = v
            elif not k.startswith("_"):
                print(f"[warn] config.json: unknown setting '{k}' ignored")
    except FileNotFoundError:
        pass
    except Exception as e:
        print(f"[warn] config.json unreadable, using defaults: {e}")
    for k in ("language_keywords", "role_keywords", "exclude_keywords"):
        cfg[k] = [str(x).strip().lower() for x in (cfg[k] or []) if str(x).strip()]
    return cfg


CFG = load_config()
NOTIFY_KW = CFG["language_keywords"] + CFG["role_keywords"]
CHECK_EVERY_MIN = 10
KEEP_DAYS = 14
HEADERS = {"User-Agent": "personal-job-alert/0.4"}
DB = "jobradar4.db"
TAG = re.compile(r"<[^>]+>")

REQ_HEAD = re.compile(
    r"^(minimum |basic |key |preferred )?(requirements?|qualifications?|what you'?ll need|"
    r"what you need|what we'?re looking for|who you are|you have|you will have|you'?ll have|"
    r"about you|must[- ]haves?|skills( & experience| and experience)?|experience)\b", re.I)
STOP_HEAD = re.compile(
    r"^(responsibilit|what you'?ll do|what you will do|your role|the role|duties|benefits|perks|"
    r"what we offer|why join|about (us|the (company|team|role))|compensation|salary|"
    r"how to apply|our (mission|values)|nice to have|bonus)", re.I)
REQ_HINT = re.compile(
    r"\b(\d+\+?\s*years?|years of experience|experience (with|in)|proficien|fluen|native|"
    r"degree|bachelor|must have|must be|required|ability to|knowledge of)\b", re.I)
MONEY = re.compile(
    r"(?:US\$|\$|€|£)\s?\d[\d,\.]*\s?[kK]?"
    r"(?:\s?(?:-|–|—|to)\s?(?:US\$|\$|€|£)?\s?\d[\d,\.]*\s?[kK]?)?"
    r"(?:\s?(?:/|per|an?)\s?(?:hr|hour|h|yr|year|annum|month|mo)\b)?", re.I)
LOC = re.compile(
    r"((?:must|should)\s+(?:be|reside|live|work)[^.\n]{0,90}"
    r"|(?:located|based|residing|resident)\s+in[^.\n]{0,70}"
    r"|(?:open|available)\s+(?:only\s+)?to[^.\n]{0,70}"
    r"|\b(?:US|USA|U\.S\.|UK|EU|Canada)[- ]only\b"
    r"|work authorization[^.\n]{0,60}|eligible to work[^.\n]{0,60})", re.I)


def to_lines(raw):
    t = html.unescape(raw or "")
    t = re.sub(r"(?i)<\s*li[^>]*>", "\n• ", t)
    t = re.sub(r"(?i)</\s*(p|div|ul|ol|h[1-6]|tr)\s*>|<\s*br\s*/?>", "\n", t)
    t = html.unescape(TAG.sub(" ", t))
    lines = [" ".join(l.split()) for l in t.split("\n")]
    return [l for l in lines if l]


def extract_req(lines):
    out, on = [], False
    for l in lines:
        short = len(l) <= 60 and not l.startswith("•")
        if short and REQ_HEAD.match(l) and (l.endswith(":") or len(l) <= 40):
            on = True
            continue
        if on:
            if short and (l.endswith(":") or STOP_HEAD.match(l)):
                on = False
                if out:
                    break
                continue
            item = l.lstrip("• ").strip()
            if len(item) >= 8:
                out.append(item[:220])
            if len(out) >= 12:
                break
    if not out:
        for l in lines:
            if len(l) > 15 and REQ_HINT.search(l):
                for s in re.split(r"(?<=[.!?])\s+", l):
                    if len(s) > 15 and REQ_HINT.search(s):
                        out.append(s.lstrip("• ")[:220])
                    if len(out) >= 6:
                        return out
    return out


def find_salary(text):
    for m in MONEY.finditer(text):
        g = m.group(0).strip()
        win = text[max(0, m.start() - 60): m.end() + 40].lower()
        if re.search(r"salary|pay|compensation|rate|hourly|annual|per hour|per year|/hr|/yr|range", win) \
                or re.search(r"[kK]\b|/|per|hour|year", g):
            return g
    return ""


def find_country(text):
    m = LOC.search(text)
    return " ".join(m.group(0).split())[:100] if m else ""


def to_iso(value):
    try:
        if isinstance(value, time.struct_time):
            return datetime(*value[:6], tzinfo=timezone.utc).isoformat()
        dt = datetime.fromisoformat(str(value).replace("Z", "+00:00"))
        if dt.tzinfo is None:
            dt = dt.replace(tzinfo=timezone.utc)
        return dt.astimezone(timezone.utc).isoformat()
    except Exception:
        return ""


def fetch_remoteok():
    r = requests.get("https://remoteok.com/api", headers=HEADERS, timeout=20)
    r.raise_for_status()
    jobs = []
    for j in r.json():
        if not isinstance(j, dict) or "position" not in j:
            continue
        lo, hi = j.get("salary_min") or 0, j.get("salary_max") or 0
        salary = ""
        if lo and hi:
            salary = f"${lo:,} – ${hi:,} / yr"
        elif lo or hi:
            salary = f"${(lo or hi):,} / yr"
        jobs.append({
            "id": f"rok:{j.get('id')}", "title": j["position"],
            "company": j.get("company", ""),
            "text": " ".join(j.get("tags") or []) + "\n" + (j.get("description") or ""),
            "url": j.get("url", ""), "source": "RemoteOK",
            "posted": to_iso(j.get("date")),
            "salary": salary, "country": j.get("location") or "",
        })
    return jobs


def fetch_wwr():
    feed = feedparser.parse("https://weworkremotely.com/remote-jobs.rss")
    return [{
        "id": f"wwr:{e.get('id', e.get('link'))}", "title": e.get("title", ""),
        "company": "", "text": e.get("summary", ""), "url": e.get("link", ""),
        "source": "WeWorkRemotely", "posted": to_iso(e.get("published_parsed")),
        "salary": "", "country": e.get("region", "") or "",
    } for e in feed.entries]


def fetch_remotive():
    r = requests.get("https://remotive.com/api/remote-jobs", headers=HEADERS, timeout=20)
    r.raise_for_status()
    return [{
        "id": f"rem:{j['id']}", "title": j.get("title", ""),
        "company": j.get("company_name", ""), "text": j.get("description", ""),
        "url": j.get("url", ""), "source": "Remotive",
        "posted": to_iso(j.get("publication_date")),
        "salary": j.get("salary") or "",
        "country": j.get("candidate_required_location") or "",
    } for j in r.json().get("jobs", [])]


# ---- Company career boards. Add more slugs here any time. ----
LEVER_SITES = CFG["lever_boards"]            # from jobs.lever.co/<slug>
GREENHOUSE_BOARDS = CFG["greenhouse_boards"]  # from job-boards.greenhouse.io/<slug>
WORKABLE_BOARDS = CFG["workable_boards"]      # from apply.workable.com/<slug>
WATCH_PAGES = [p for p in (CFG["watch_pages"] or []) if isinstance(p, dict) and p.get("url")]
FULL_FETCH = False   # True in digest mode: re-read every watched job page, not only new ones


def ms_to_iso(ms):
    try:
        return datetime.fromtimestamp(int(ms) / 1000, tz=timezone.utc).isoformat()
    except Exception:
        return ""


def get_with_retry(url, tries=2, timeout=20):
    last = None
    for i in range(tries):
        try:
            return requests.get(url, headers=HEADERS, timeout=timeout)
        except requests.exceptions.RequestException as e:
            last = e
            time.sleep(3)
    raise last


def fetch_lever(site):
    data = None
    for host in ("api.lever.co", "api.eu.lever.co"):
        r = get_with_retry(f"https://{host}/v0/postings/{site}?mode=json")
        if r.ok:
            data = r.json()
            break
    if data is None:
        raise RuntimeError("board not found, check the slug")
    jobs = []
    for j in data:
        cats = j.get("categories") or {}
        text = j.get("description") or ""
        for l in j.get("lists") or []:
            text += f"\n<p>{(l.get('text') or '').rstrip(':')}:</p>\n{l.get('content') or ''}"
        text += "\n" + (j.get("additional") or "")
        salary = ""
        try:
            sr = j.get("salaryRange") or {}
            if sr.get("min") and sr.get("max"):
                salary = f"{sr.get('currency', '')} {sr['min']:,} – {sr['max']:,}".strip()
        except Exception:
            pass
        locs = cats.get("allLocations") or [cats.get("location")]
        country = ", ".join(x for x in locs if x) or j.get("country") or ""
        jobs.append({
            "id": f"lev:{site}:{j.get('id')}", "title": j.get("text", ""),
            "company": site, "text": text, "url": j.get("hostedUrl", ""),
            "source": f"Lever/{site}", "posted": ms_to_iso(j.get("createdAt")),
            "salary": salary, "country": country,
        })
    return jobs


def fetch_greenhouse(board):
    r = get_with_retry(
        f"https://boards-api.greenhouse.io/v1/boards/{board}/jobs?content=true")
    r.raise_for_status()
    return [{
        "id": f"gh:{board}:{j.get('id')}", "title": j.get("title", ""),
        "company": j.get("company_name") or board, "text": j.get("content", ""),
        "url": j.get("absolute_url", ""), "source": f"Greenhouse/{board}",
        "posted": to_iso(j.get("first_published") or j.get("updated_at")),
        "salary": "", "country": (j.get("location") or {}).get("name", ""),
    } for j in r.json().get("jobs", [])]


def fetch_workable(slug):
    r = get_with_retry(f"https://apply.workable.com/api/v1/widget/accounts/{slug}?details=true")
    if r.status_code == 404:
        raise RuntimeError("board not found, check the slug")
    r.raise_for_status()
    jobs = []
    for j in r.json().get("jobs", []):
        code = j.get("shortcode") or j.get("id") or ""
        place = ", ".join(x for x in (j.get("city"), j.get("state"), j.get("country")) if x)
        if j.get("telecommuting"):
            place = (place + " (remote)").strip()
        jobs.append({
            "id": f"wk:{slug}:{code}", "title": j.get("title", ""),
            "company": slug, "text": j.get("description") or "",
            "url": j.get("url") or j.get("shortlink") or f"https://apply.workable.com/{slug}/j/{code}/",
            "source": f"Workable/{slug}",
            "posted": to_iso(j.get("published_on") or j.get("created_at")),
            "salary": "", "country": place,
        })
    return jobs


def _known_ids():
    try:
        con = sqlite3.connect(DB)
        try:
            return {r[0] for r in con.execute("SELECT id FROM jobs")}
        finally:
            con.close()
    except Exception:
        return set()


def _main_html(raw):
    """Page body without scripts, menus and footers, so site-wide words don't cause false matches."""
    raw = re.sub(r"(?is)<(script|style|nav|header|footer|aside|form)\b.*?</\1>", " ", raw)
    m = re.search(r"(?is)<(main|article)\b[^>]*>(.*)</\1>", raw)
    return m.group(2) if m else raw


def fetch_watch(page):
    root_url = page["url"]
    name = page.get("name") or urlparse(root_url).netloc
    pat = re.compile(page.get("link_pattern") or r"/careers?/[^/]+/?$", re.I)
    root = get_with_retry(root_url)
    root.raise_for_status()
    links = []
    for m in re.finditer(r"""href\s*=\s*["']([^"']+)["']""", root.text):
        href = urljoin(root_url, html.unescape(m.group(1))).split("#")[0].split("?")[0]
        if href.rstrip("/") == root_url.rstrip("/") or href in links:
            continue
        if urlparse(href).netloc == urlparse(root_url).netloc and pat.search(urlparse(href).path):
            links.append(href)
    if not links:
        raise RuntimeError("no job links found on the page, the layout may have changed (check link_pattern)")
    known = set() if FULL_FETCH else _known_ids()
    jobs = []
    for href in links[:25]:
        jid = f"web:{name}:{href}"
        if jid in known:
            jobs.append({"id": jid, "title": "", "company": name, "text": "", "url": href,
                         "source": f"Web/{name}", "posted": "", "salary": "", "country": ""})
            continue
        r = get_with_retry(href)
        if not r.ok:
            continue
        h1 = re.search(r"(?is)<h1\b[^>]*>(.*?)</h1>", r.text)
        tt = re.search(r"(?is)<title\b[^>]*>(.*?)</title>", r.text)
        title = " ".join(html.unescape(TAG.sub(" ", (h1 or tt).group(1))).split()) if (h1 or tt) else href
        title = re.sub(r"\s*[|\-–—]\s*" + re.escape(name) + r".*$", "", title, flags=re.I)
        jobs.append({"id": jid, "title": title, "company": name, "text": _main_html(r.text),
                     "url": href, "source": f"Web/{name}", "posted": "", "salary": "", "country": ""})
    return jobs


SOURCES = (
    [("RemoteOK", fetch_remoteok), ("WeWorkRemotely", fetch_wwr), ("Remotive", fetch_remotive)]
    + [(f"Lever/{s}", lambda s=s: fetch_lever(s)) for s in LEVER_SITES]
    + [(f"Greenhouse/{b}", lambda b=b: fetch_greenhouse(b)) for b in GREENHOUSE_BOARDS]
    + [(f"Workable/{w}", lambda w=w: fetch_workable(w)) for w in WORKABLE_BOARDS]
    + [(f"Web/{p.get('name') or p['url']}", lambda p=p: fetch_watch(p)) for p in WATCH_PAGES]
)


def fetch_all():
    def one(item):
        name, fetch = item
        try:
            return name, fetch(), None
        except Exception as e:
            return name, [], e
    with ThreadPoolExecutor(max_workers=len(SOURCES)) as ex:
        return list(ex.map(one, SOURCES))


def setup_db():
    con = sqlite3.connect(DB)
    con.execute("""CREATE TABLE IF NOT EXISTS jobs (
        id TEXT PRIMARY KEY, title TEXT, company TEXT, url TEXT, source TEXT,
        posted TEXT, snip TEXT, req TEXT, salary TEXT, country TEXT, found_at TEXT)""")
    con.execute("CREATE TABLE IF NOT EXISTS meta (k TEXT PRIMARY KEY, v TEXT)")
    return con


PAGE = r"""<!doctype html>
<html><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<meta http-equiv="refresh" content="600">
<title>Job Radar</title>
<style>
:root{--bg:#0f1115;--card:#1a1d24;--card2:#222733;--text:#e8eaf0;--mut:#8b91a0;--acc:#6ee7b7;--hot:#fb7185;--line:#2b303b}
*{box-sizing:border-box}
html,body{height:100%}
body{margin:0;background:var(--bg);color:var(--text);font-family:system-ui,sans-serif;font-size:14px;display:flex;flex-direction:column;padding:12px;gap:10px;overflow:hidden}
.top{display:flex;gap:8px;flex-wrap:wrap;align-items:center}
.top h1{margin:0 8px 0 0;font-size:18px}
input,select,button,.btn{background:var(--card);color:var(--text);border:1px solid var(--line);border-radius:8px;padding:6px 9px;font:inherit;text-decoration:none;cursor:pointer}
input[type=text]{cursor:text}
#q{width:170px}
label{color:var(--mut);display:flex;align-items:center;gap:4px;cursor:pointer}
.sp{flex:1}
.rel{position:relative}
#kwp{display:none;position:absolute;right:0;top:36px;width:340px;background:var(--card2);border:1px solid var(--line);border-radius:12px;padding:12px;z-index:9;max-height:70vh;overflow:auto}
#kwp h4{margin:8px 0 6px;font-size:13px;color:var(--acc)}
.chip{display:inline-flex;align-items:center;gap:4px;background:#252a35;color:var(--acc);border-radius:999px;padding:2px 8px;font-size:12px;margin:0 4px 4px 0}
.chip button{border:0;background:none;color:var(--mut);padding:0 2px;cursor:pointer}
.stats{color:var(--mut);font-size:12px}
.hotbar{display:grid;grid-template-columns:repeat(4,1fr);gap:8px}
.hc{background:var(--card);border-left:4px solid var(--hot);border-radius:10px;padding:8px 10px;cursor:pointer;min-height:56px}
.hc b{display:-webkit-box;-webkit-line-clamp:2;-webkit-box-orient:vertical;overflow:hidden;font-size:13px}
.hc small,.row small{color:var(--mut)}
.grid{flex:1;display:grid;grid-template-columns:1.2fr 1fr;gap:10px;min-height:0}
.pane{background:var(--card);border-radius:12px;padding:10px;min-height:0;overflow:auto}
.listpane{display:flex;flex-direction:column}
.rows{flex:1;overflow:auto}
.row{display:flex;gap:10px;align-items:center;padding:7px 8px;border-radius:8px;cursor:pointer;border:1px solid transparent}
.row:hover{background:var(--card2)}
.row.sel{border-color:var(--acc);background:var(--card2)}
.row.done{opacity:.45}
.row .mid{flex:1;min-width:0}
.row b{display:block;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.row p{margin:3px 0 0;color:var(--mut);font-size:12px}
.sc{background:#252a35;border-radius:6px;padding:2px 6px;font-size:12px;color:var(--acc);min-width:30px;text-align:center}
.ic{color:#fbbf24;min-width:28px;text-align:right}
.age{min-width:78px;text-align:right;color:var(--mut);font-size:13px;font-weight:600;white-space:nowrap;flex-shrink:0}
.age.fresh{color:var(--hot)}
.pager{display:flex;gap:8px;align-items:center;justify-content:space-between;padding-top:8px;border-top:1px solid var(--line)}
#detail h3{margin:0 0 6px}
.meta{color:var(--mut);margin-bottom:8px}
.btns{display:flex;gap:8px;margin:12px 0;flex-wrap:wrap}
.sec{background:var(--card2);border-radius:10px;padding:10px 12px;margin-bottom:10px}
.sec h4{margin:0 0 6px;font-size:13px;color:var(--acc)}
.sec ul{margin:0;padding-left:18px;line-height:1.5}
.sec li{margin-bottom:4px}
.mut{color:var(--mut)}
.empty{color:var(--mut);padding:10px}
@media(max-width:780px){body{overflow:auto;height:auto}.grid{grid-template-columns:1fr}.hotbar{grid-template-columns:1fr 1fr}.pane{max-height:60vh}}
</style></head><body>

<div class="top">
  <h1>📡 Job Radar</h1>
  <input type="text" id="q" placeholder="Search title / company">
  <select id="sort"><option value="best">Best match</option><option value="new">Newest</option></select>
  <select id="src"></select>
  <select id="age"><option value="any">Any age</option><option value="1">Last 1h</option><option value="2">Last 2h</option><option value="3">Last 3h</option><option value="6">Last 6h</option><option value="12">Last 12h</option><option value="24">Last 24h</option><option value="48">Last 2 days</option><option value="72">Last 3 days</option><option value="168">Last 7 days</option><option value="336">Last 14 days</option></select>
  <select id="view"><option value="all">All jobs</option><option value="saved">Saved only</option><option value="open">Hide applied</option></select>
  <select id="per"><option>10</option><option>15</option><option>25</option></select>
  <label><input type="checkbox" id="only"> only matches</label>
  <label><input type="checkbox" id="detailed"> detailed</label>
  <span class="sp"></span>
  <div class="rel"><button id="kwbtn">🔑 Keywords ▾</button><div id="kwp"></div></div>
</div>
<div class="stats" id="stats"></div>
<div class="hotbar" id="hot"></div>
<div class="grid">
  <div class="pane listpane"><div class="rows" id="rows"></div>
    <div class="pager"><button id="prev">← Prev</button><span id="pg"></span><button id="next">Next →</button></div></div>
  <div class="pane" id="detail"></div>
</div>

<script>
const JOBS = __DATA__;
const $ = id => document.getElementById(id);
const load = (k, d) => { try { const v = localStorage.getItem(k); return v ? JSON.parse(v) : d; } catch (e) { return d; } };
const save = (k, v) => { try { localStorage.setItem(k, JSON.stringify(v)); } catch (e) {} };
const DEF_KW = __KW__;
let kw = load('kw', JSON.parse(JSON.stringify(DEF_KW)));
let st = load('state', {});
let ui = Object.assign({sort: 'best', src: 'all', age: 'any', view: 'all', per: '10', only: true, detailed: false}, load('ui', {}));
let page = 0, selected = null;

const esc = s => String(s == null ? '' : s).replace(/[&<>"']/g, c => ({'&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;'}[c]));
const escRe = s => s.replace(/[.*+?^${}()|[\]\\]/g, '\\$&');
const safeUrl = u => /^https?:\/\//.test(u) ? u : '#';
const ageH = j => j.posted ? (Date.now() - new Date(j.posted).getTime()) / 36e5 : null;
const fmtAge = h => h === null ? 'date unknown' : h < 1 ? Math.max(1, Math.round(h * 60)) + 'm ago' : h < 48 ? Math.round(h) + 'h ago' : Math.round(h / 24) + 'd ago';
const ethFlag = c => {
  if (!c) return '❔';
  if (/worldwide|anywhere|global|africa|ethiopia/i.test(c)) return '✅';
  if (/\b(us|usa|u\.s\.|united states|canada|uk|united kingdom|europe|eu|germany|australia)\b/i.test(c)) return '⚠️';
  return '❔';
};

function analyze() {
  const mk = list => list.map(k => ({k: k, re: new RegExp('\\b' + escRe(k), 'i')}));
  const L = mk(kw.lang), R = mk(kw.role);
  JOBS.forEach(j => {
    const b = j.title + ' ' + j.company + ' ' + j.snip;
    const l = L.filter(x => x.re.test(b)).map(x => x.k);
    const r = R.filter(x => x.re.test(b)).map(x => x.k);
    j._m = l.concat(r); j._lang = l.length > 0;
    j.base = (l.length ? 50 : 0) + (r.length ? 25 : 0);
  });
}
const score = j => { const h = ageH(j); return j.base + (h === null ? 0 : h < 1 ? 30 : h < 6 ? 20 : h < 24 ? 10 : 0); };
const isHot = j => { const h = ageH(j); return j._m.length > 0 && ((j._lang && (h === null || h < 48)) || (h !== null && h < 3)); };

function visible() {
  const q = $('q').value.toLowerCase();
  const list = JOBS.filter(j => {
    if (ui.only && !j._m.length) return false;
    if (ui.src !== 'all' && j.source !== ui.src) return false;
    if (ui.age !== 'any') { const h = ageH(j); if (h === null || h > Number(ui.age)) return false; }
    const s = st[j.id] || {};
    if (ui.view === 'saved' && !s.saved) return false;
    if (ui.view === 'open' && s.applied) return false;
    if (q && !(j.title + ' ' + j.company).toLowerCase().includes(q)) return false;
    return true;
  });
  list.sort(ui.sort === 'new'
    ? (a, b) => (b.posted || '').localeCompare(a.posted || '')
    : (a, b) => score(b) - score(a));
  return list;
}

const row = j => {
  const s = st[j.id] || {};
  return `<div class="row ${s.applied ? 'done' : ''} ${selected === j.id ? 'sel' : ''}" data-open="${esc(j.id)}">
    <span class="sc">${score(j)}</span>
    <div class="mid"><b>${esc(j.title)}</b><small>${esc(j.company)} · ${esc(j.source)}</small>
    ${ui.detailed ? '<p>💰 ' + esc(j.salary || '—') + ' · 🌍 ' + esc(j.country || '—') + '</p>' : ''}</div>
    <span class="ic">${s.saved ? '★' : ''}${s.applied ? '✓' : ''}</span>
    <span class="age ${ageH(j) !== null && ageH(j) < 3 ? 'fresh' : ''}">${fmtAge(ageH(j))}</span></div>`;
};

function renderDetail() {
  const j = JOBS.find(x => x.id === selected);
  if (!j) { $('detail').innerHTML = '<div class="empty">Nothing to show. Try loosening the filters.</div>'; return; }
  const s = st[j.id] || {};
  const reqs = j.req || [];
  $('detail').innerHTML = `<h3>${esc(j.title)}</h3>
    <div class="meta">${esc(j.company)} · ${esc(j.source)} · ${fmtAge(ageH(j))} · score ${score(j)}</div>
    <div>${j._m.map(t => '<span class="chip">' + esc(t) + '</span>').join('')}</div>
    <div class="btns">
      <a class="btn" href="${esc(safeUrl(j.url))}" target="_blank" rel="noopener">Open job ↗</a>
      <button data-id="${esc(j.id)}" data-k="saved">${s.saved ? '★ Saved' : '☆ Save'}</button>
      <button data-id="${esc(j.id)}" data-k="applied">${s.applied ? '✓ Applied' : 'Mark applied'}</button>
    </div>
    <div class="sec"><h4>💰 Salary</h4>${j.salary ? esc(j.salary) : '<span class="mut">Not listed</span>'}</div>
    <div class="sec"><h4>🌍 Country / location</h4><span title="Rough guess: ✅ worldwide, ⚠️ names a specific country, ❔ unclear">${ethFlag(j.country)}</span> ${j.country ? esc(j.country) : '<span class="mut">Not stated</span>'}</div>
    <div class="sec"><h4>📋 Requirements</h4>${reqs.length
      ? '<ul>' + reqs.map(r => '<li>' + esc(r) + '</li>').join('') + '</ul>'
      : '<span class="mut">Not clearly listed. Open the job to check.</span>'}</div>`;
}

function render() {
  const list = visible();
  const hot = list.filter(isHot);
  const per = Number(ui.per), pages = Math.max(1, Math.ceil(list.length / per));
  if (page >= pages) page = pages - 1;
  if (!list.some(j => j.id === selected)) selected = list.length ? list[0].id : null;
  const slice = list.slice(page * per, page * per + per);
  $('stats').textContent = list.length + ' shown · ' + JOBS.length + ' loaded · ' + hot.length + ' urgent';
  $('hot').innerHTML = hot.slice(0, 4).map(j => `<div class="hc" data-open="${esc(j.id)}"><b>🔥 ${esc(j.title)}</b><small>${esc(j.company)} · ${fmtAge(ageH(j))}</small></div>`).join('')
    || '<div class="empty" style="grid-column:1/-1">Nothing urgent right now.</div>';
  $('rows').innerHTML = slice.map(row).join('') || '<div class="empty">No jobs match these filters.</div>';
  $('pg').textContent = 'Page ' + (page + 1) + ' / ' + pages;
  $('prev').disabled = page === 0; $('next').disabled = page >= pages - 1;
  renderDetail();
}

function renderKw() {
  const grp = (g, title) => `<h4>${title}</h4><div>` +
    kw[g].map(w => `<span class="chip">${esc(w)}<button data-rm="${esc(w)}" data-g="${g}">×</button></span>`).join('') +
    `</div><input type="text" data-add="${g}" placeholder="add keyword + Enter" style="width:100%;margin-top:4px">`;
  $('kwp').innerHTML = grp('lang', 'Language keywords (urgent + big boost)') + grp('role', 'Role keywords') +
    '<div class="btns"><button id="kwreset">Reset to defaults</button></div>' +
    '<div class="stats">Matches the start of words, so "annotat" catches annotator and annotation.</div>';
}

function setKw() { save('kw', kw); analyze(); page = 0; renderKw(); render(); }

document.addEventListener('click', e => {
  const o = e.target.closest('[data-open]');
  if (o) { selected = o.dataset.open; render(); return; }
  const b = e.target.closest('button[data-k]');
  if (b) { const s = st[b.dataset.id] = st[b.dataset.id] || {}; s[b.dataset.k] = !s[b.dataset.k]; save('state', st); render(); return; }
  const rm = e.target.closest('button[data-rm]');
  if (rm) { kw[rm.dataset.g] = kw[rm.dataset.g].filter(w => w !== rm.dataset.rm); setKw(); return; }
  if (e.target.id === 'kwreset') { kw = JSON.parse(JSON.stringify(DEF_KW)); setKw(); return; }
  if (e.target.id === 'kwbtn') { const p = $('kwp'); p.style.display = p.style.display === 'block' ? 'none' : 'block'; return; }
  if (!e.target.closest('#kwp')) $('kwp').style.display = 'none';
});
document.addEventListener('keydown', e => {
  const a = e.target.dataset && e.target.dataset.add;
  if (a && e.key === 'Enter') {
    const w = e.target.value.trim().toLowerCase();
    if (w && !kw[a].includes(w)) { kw[a].push(w); setKw(); }
  }
});
$('prev').onclick = () => { page--; render(); };
$('next').onclick = () => { page++; render(); };
$('q').addEventListener('input', () => { page = 0; render(); });

$('src').innerHTML = '<option value="all">All sources</option>' +
  [...new Set(JOBS.map(j => j.source))].map(s => `<option>${esc(s)}</option>`).join('');
['sort', 'src', 'age', 'view', 'per'].forEach(id => {
  $(id).value = ui[id];
  $(id).addEventListener('change', () => { ui[id] = $(id).value; save('ui', ui); page = 0; render(); });
});
['only', 'detailed'].forEach(id => {
  $(id).checked = ui[id];
  $(id).addEventListener('change', () => { ui[id] = $(id).checked; save('ui', ui); page = 0; render(); });
});
analyze(); renderKw(); render();
</script></body></html>"""


def write_dashboard(con):
    rows = con.execute(
        "SELECT id,title,company,url,source,posted,snip,req,salary,country FROM jobs "
        "ORDER BY found_at DESC LIMIT 800").fetchall()
    data = [{"id": r[0], "title": r[1], "company": r[2], "url": r[3], "source": r[4],
             "posted": r[5], "snip": r[6], "req": json.loads(r[7] or "[]"),
             "salary": r[8] or "", "country": r[9] or ""} for r in rows]
    payload = json.dumps(data).replace("</", "<\\/")
    with open("jobs.html", "w", encoding="utf-8") as f:
        kw = json.dumps({"lang": CFG["language_keywords"], "role": CFG["role_keywords"]})
        f.write(PAGE.replace("__DATA__", payload).replace("__KW__", kw))


# ---- Phone alerts via ntfy ----
NTFY_TOPIC = os.environ.get("NTFY_TOPIC") or "PASTE-YOUR-TOPIC-HERE"
# Second, separate GitHub token (Actions only, this repo only) for the Refresh button.
# Lives in the repo secret REFRESH_TOKEN, never in the code.
REFRESH_TOKEN = os.environ.get("REFRESH_TOKEN", "")
LANG_NOTIFY_KW = CFG["language_keywords"]
MAX_SINGLE_PUSHES = CFG["max_own_alerts"]
SINGLE_PUSH_MIN = CFG["min_score_for_own_alert"]
DIGEST_MAX = CFG["digest_jobs"]
HEARTBEAT_HOUR = CFG["heartbeat_hour"]    # Ethiopia time (UTC+3), None = off


def age_hours(iso):
    try:
        return (datetime.now(timezone.utc) - datetime.fromisoformat(iso)).total_seconds() / 3600
    except Exception:
        return None


def within(job, hours):
    """True if the job was posted within `hours` (None = no limit)."""
    if hours is None:
        return True
    h = age_hours(job.get("posted", ""))
    if h is None:
        return bool(CFG["include_unknown_date"])
    try:
        return h <= float(hours)
    except (TypeError, ValueError):
        return True


def job_score(job, blob):
    title = job["title"].lower()
    lang = any(k in blob for k in LANG_NOTIFY_KW)
    role = any(k in blob for k in NOTIFY_KW if k not in LANG_NOTIFY_KW)
    s = (50 if lang else 0) + (25 if role else 0)
    if any(k in title for k in NOTIFY_KW):
        s += 20
    h = age_hours(job.get("posted", ""))
    if h is not None:
        s += 30 if h < 1 else 20 if h < 6 else 10 if h < 24 else 0
    return s


def refresh_actions():
    """ntfy 'Refresh now' button: tapping it starts a digest run on GitHub."""
    repo = os.environ.get("GITHUB_REPOSITORY")
    if not (REFRESH_TOKEN and repo):
        return []
    return [{
        "action": "http", "label": "Refresh now",
        "url": f"https://api.github.com/repos/{repo}/actions/workflows/job-radar.yml/dispatches",
        "method": "POST",
        "headers": {"Authorization": f"Bearer {REFRESH_TOKEN}",
                    "Accept": "application/vnd.github+json",
                    "Content-Type": "application/json"},
        "body": json.dumps({"ref": "main", "inputs": {"mode": "digest"}}),
        "clear": False,
    }]


def fmt_age(iso):
    h = age_hours(iso)
    if h is None:
        return "date unknown"
    if h < 1:
        return f"{max(1, round(h * 60))}m ago"
    if h < 48:
        return f"{round(h)}h ago"
    return f"{round(h / 24)}d ago"


def phone_push(title, message, click="", urgent=False, limit=1000, refresh=False):
    if "PASTE-YOUR-TOPIC" in NTFY_TOPIC:
        print("[info] phone alerts are off: set NTFY_TOPIC in the phone alerts section")
        return
    body = {
        "topic": NTFY_TOPIC, "title": title[:200], "message": message[:limit],
        "priority": 4 if urgent else 3,
        "tags": ["rotating_light"] if urgent else ["briefcase"],
    }
    if click.startswith("http"):
        body["click"] = click
    actions = refresh_actions() if refresh else []
    if actions:
        body["actions"] = actions
    try:
        r = requests.post("https://ntfy.sh", json=body, timeout=15)
        if not r.ok:
            print(f"[warn] phone push failed: {r.status_code} {r.text[:100]}")
    except Exception as e:
        print(f"[warn] phone push failed: {e}")


def notify_all(hits):
    hits = sorted(hits, key=lambda j: j.get("_score", 0), reverse=True)
    singles = [j for j in hits if j.get("_score", 0) >= SINGLE_PUSH_MIN][:MAX_SINGLE_PUSHES]
    single_ids = {id(j) for j in singles}
    extra = [j for j in hits if id(j) not in single_ids]

    # Phones show the newest alert on top, so send worst first and best last.
    if extra:
        phone_push(f"{len(extra)} more match(es), best first",
                   "\n".join(f"{fmt_age(j.get('posted', ''))} · {j.get('_score', 0)} · {j['title']}\n{j.get('url', '')}"
                             for j in extra[:6]),
                   click=extra[0].get("url", ""))
        time.sleep(1.2)
    for j in reversed(singles):
        lang = j.get("_lang")
        phone_push(f"{'🔥' if lang else '⭐'} {j['title']}",
                   f"posted {fmt_age(j.get('posted', ''))} · score {j.get('_score', 0)} · "
                   f"{j.get('company') or j['source']} · {j['source']}",
                   click=j.get("url", ""), urgent=bool(lang))
        time.sleep(1.2)

    if not os.environ.get("GITHUB_ACTIONS"):
        try:
            notification.notify(
                title=f"{len(hits)} new job match(es), best: {hits[0].get('_score', 0)}",
                message="; ".join(j["title"] for j in hits[:3]),
                timeout=10)
        except Exception as e:
            print(f"[warn] notification failed: {e}")


def send_digest(matches):
    """One notification listing everything open right now that matches, best first."""
    matches = sorted(matches, key=lambda j: j.get("_score", 0), reverse=True)
    if not matches:
        phone_push("📭 Nothing open right now",
                   "No current posting matches your keywords. The radar is alive, the market is just quiet.")
        return
    top = matches[:DIGEST_MAX]
    # One notification per job (each tappable and clearable on its own).
    # Worst first so the best ends up on top, then the header with the Refresh button.
    for j in reversed(top):
        lang = j.get("_lang")
        phone_push(f"{'🔥' if lang else '⭐'} {j['title']}",
                   f"posted {fmt_age(j.get('posted', ''))} · score {j.get('_score', 0)} · "
                   f"{j.get('company') or j['source']} · {j['source']}",
                   click=j.get("url", ""), urgent=bool(lang))
        time.sleep(1.2)
    more = len(matches) - len(top)
    phone_push(f"📋 {len(matches)} open match(es), best first",
               f"Showing the top {len(top)}." + (f" +{more} more on the dashboard." if more else ""),
               refresh=True)


def maybe_heartbeat(con, total_jobs, failed):
    """Once a day (after HEARTBEAT_HOUR, Ethiopia time) say the radar is alive."""
    if HEARTBEAT_HOUR is None:
        return
    now = datetime.now(timezone.utc) + timedelta(hours=3)
    if now.hour < HEARTBEAT_HOUR:
        return
    today = now.strftime("%Y-%m-%d")
    row = con.execute("SELECT v FROM meta WHERE k='heartbeat'").fetchone()
    if row and row[0] == today:
        return
    con.execute("INSERT OR REPLACE INTO meta (k,v) VALUES ('heartbeat',?)", (today,))
    con.commit()
    msg = f"Checked {total_jobs} jobs right now."
    if failed:
        msg += f" Flaky sources: {', '.join(failed)}."
    msg += " Tap Refresh now for the list of open matches."
    phone_push("💚 Radar alive", msg, refresh=True)


def run_once(digest=False):
    con = setup_db()
    first_run = con.execute("SELECT COUNT(*) FROM jobs").fetchone()[0] == 0
    new_hits, all_hits, failed, total = [], [], [], 0
    for name, jobs, err in fetch_all():
        if err:
            print(f"[warn] {name} failed: {err}")
            failed.append(name)
            continue
        total += len(jobs)
        for job in jobs:
            exists = con.execute("SELECT 1 FROM jobs WHERE id=?", (job["id"],)).fetchone()
            if exists and not digest:
                continue
            lines = to_lines(job["text"])
            full = " ".join(lines)
            snip = full[:3000]
            if not exists:
                req = extract_req(lines)
                salary = job.get("salary") or find_salary(full)
                country = job.get("country") or find_country(full)
                con.execute(
                    "INSERT INTO jobs (id,title,company,url,source,posted,snip,req,salary,country,found_at) "
                    "VALUES (?,?,?,?,?,?,?,?,?,?,datetime('now'))",
                    (job["id"], job["title"], job["company"], job["url"], job["source"],
                     job["posted"], snip, json.dumps(req), salary, country))
            blob = (job["title"] + " " + snip).lower()
            if any(k in blob for k in NOTIFY_KW) \
                    and not any(x in job["title"].lower() for x in CFG["exclude_keywords"]):
                job["_lang"] = any(k in blob for k in LANG_NOTIFY_KW)
                job["_score"] = job_score(job, blob)
                if within(job, CFG["digest_max_age_hours"]):
                    all_hits.append(job)
                if not exists and within(job, CFG["alert_max_age_hours"]):
                    new_hits.append(job)
    con.execute(f"DELETE FROM jobs WHERE found_at < datetime('now','-{KEEP_DAYS} day')")
    con.commit()
    write_dashboard(con)
    if not digest:
        maybe_heartbeat(con, total, failed)
    con.close()

    print(f"{time.strftime('%H:%M')} checked, {len(new_hits)} new notify-worthy"
          + (f", digest of {len(all_hits)} open match(es)" if digest else ""))
    if digest:
        send_digest(all_hits)
    elif new_hits and not first_run:
        notify_all(new_hits)


if __name__ == "__main__":
    digest = "--digest" in sys.argv or os.environ.get("MODE") == "digest"
    FULL_FETCH = digest
    if "--once" in sys.argv or digest:
        run_once(digest=digest)
    else:
        while True:
            run_once()
            time.sleep(CHECK_EVERY_MIN * 60)
