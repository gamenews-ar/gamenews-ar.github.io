#!/usr/bin/env python3
"""Daily official game-news fetcher for Game News / أخبار الألعاب.

Finds headlines on each game's official domain, opens the real article
(decoding Google News links), extracts summary/body/cover image, falls
back to Bing News and finally to the local game cover in images/, so no
story is ever saved without a picture. Translates to Arabic and merges
into news.json without duplicates.
"""
import base64
import hashlib
import html
import json
import re
import sys
import time
import xml.etree.ElementTree as ET
from datetime import datetime, timedelta, timezone
from email.utils import parsedate_to_datetime
from html.parser import HTMLParser
from pathlib import Path
from urllib.parse import quote_plus, urljoin, urlparse

import requests

try:
    from deep_translator import GoogleTranslator, MyMemoryTranslator
except Exception:
    GoogleTranslator = None
    MyMemoryTranslator = None

HEADERS = {
    "User-Agent": ("Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
                   "AppleWebKit/537.36 (KHTML, like Gecko) "
                   "Chrome/124.0 Safari/537.36"),
    "Accept-Language": "en-US,en;q=0.9",
}
NEWS_FILE = Path(__file__).with_name("news.json")
MAX_NEW_PER_GAME = 3
MAX_KEEP_PER_GAME = 12
MAX_TOTAL = 140
MAX_AGE_DAYS = 90

# slug, official-domain search query, source name shown on the site
GAMES = [
    ("pubg-mobile", "site:pubgmobile.com", "PUBG Mobile"),
    ("free-fire", "site:ff.garena.com OR site:freefiremobile.com", "Garena Free Fire"),
    ("fortnite", "site:fortnite.com/news", "Fortnite"),
    ("valorant", "site:playvalorant.com", "VALORANT"),
    ("minecraft", "site:minecraft.net", "Minecraft"),
    ("roblox", "site:corp.roblox.com OR site:blog.roblox.com", "Roblox"),
    ("league-of-legends", "site:leagueoflegends.com", "League of Legends"),
    ("call-of-duty-mobile", 'site:callofduty.com "Call of Duty: Mobile"', "Call of Duty"),
    ("ea-sports-fc-27", "site:ea.com/games/ea-sports-fc/fc-27/news", "EA SPORTS"),
    ("counter-strike-2", 'site:counter-strike.net OR site:store.steampowered.com "Counter-Strike 2"', "Counter-Strike 2"),
    ("genshin-impact", "site:genshin.hoyoverse.com", "Genshin Impact"),
    ("mobile-legends", "site:mobilelegends.com", "Mobile Legends"),
    ("brawl-stars", 'site:supercell.com "Brawl Stars"', "Supercell"),
    ("clash-royale", 'site:supercell.com "Clash Royale"', "Supercell"),
]
GAME_TITLES = {
    "pubg-mobile": "PUBG Mobile", "free-fire": "Free Fire",
    "fortnite": "Fortnite", "valorant": "VALORANT",
    "minecraft": "Minecraft", "roblox": "Roblox",
    "league-of-legends": "League of Legends",
    "call-of-duty-mobile": "Call of Duty Mobile",
    "ea-sports-fc-27": "EA Sports FC 27",
    "counter-strike-2": "Counter-Strike 2",
    "genshin-impact": "Genshin Impact",
    "mobile-legends": "Mobile Legends",
    "brawl-stars": "Brawl Stars", "clash-royale": "Clash Royale",
}
# Words that prove a story really belongs to the game.
GAME_KEYWORDS = {
    "pubg-mobile": ["pubg"],
    "free-fire": ["free fire", "freefire"],
    "fortnite": ["fortnite"],
    "valorant": ["valorant"],
    "minecraft": ["minecraft"],
    "roblox": ["roblox"],
    "league-of-legends": ["league of legends"],
    "call-of-duty-mobile": ["call of duty: mobile", "call of duty mobile", "codm", "cod mobile"],
    "ea-sports-fc-27": ["ea sports fc", "fc 27", "fc 26", "fc mobile", "fifa"],
    "counter-strike-2": ["counter-strike", "counter strike", "cs2"],
    "genshin-impact": ["genshin"],
    "mobile-legends": ["mobile legends", "mlbb"],
    "brawl-stars": ["brawl stars", "brawler"],
    "clash-royale": ["clash royale"],
}
CATEGORY_RULES = [
    ("tournament", ["tournament", "esports", "championship", "world cup", "league play", "vct", "msc", "m-series"]),
    ("map", ["new map", "map update", "battleground", "arena"]),
    ("character", ["new agent", "new hero", "new character", "new champion", "new brawler", "new card", "new operator", "playable"]),
    ("event", ["event", "festival", "celebration", "collaboration", "crossover", "limited-time", "limited time"]),
    ("coming-soon", ["coming soon", "announcing", "announced", "reveal", "teaser", "pre-register", "pre-order"]),
]
JUNK_PHRASES = [
    "comprehensive up-to-date news coverage", "aggregated from sources all over the world",
    "google news", "enable javascript", "please enable cookies",
    "we use cookies", "cookie policy", "accept all cookies",
    "subscribe to our newsletter", "sign up for our newsletter",
    "all rights reserved", "privacy policy", "terms of service",
    "automated queries", "can't process your request",
    "cannot process your request", "unusual traffic",
]
NON_NEWS_PATTERNS = [
    "cookies policy", "cookie policy", "privacy policy", "terms of service",
    "terms and conditions", "security center", "official website",
    "help center", "support center", "sign in", "log in", "login",
    "create account", "careers", "about us", "contact us",
    "community forum", "answers.ea.com", "/forums/", "/forum/",
    "forums.ea.com", "help.ea.com", "community.ea.com", "answers.",
    "/discussions/", "/discussion/", "match history", "download page",
    "please bring back", "wrongfully banned", "please support",
    "bug report", "account banned", "banned from ea",
    "responsiveness issues", "automated queries",
]


def classify(text, url=""):
    low = (text + " " + url).lower()
    for cat, words in CATEGORY_RULES:
        if any(w in low for w in words):
            return cat
    return "update"


def clean_text(raw, limit=600):
    text = re.sub(r"<[^>]+>", " ", raw or "")
    text = html.unescape(text)
    text = re.sub(r"\s+", " ", text).strip()
    return text[:limit].strip() if limit else text


def contains_junk(text):
    low = (text or "").lower()
    return any(p in low for p in JUNK_PHRASES)


def is_non_news(title, url="", text=""):
    hay = ((title or "") + " " + (url or "") + " " + (text or "")).lower()
    # Broken feed items sometimes use a URL fragment or XML file as title,
    # e.g. "e.com/cookies.fld/item0003.xml". Never publish those.
    if re.search(r"(cookies\.fld|\.xml\b|item\d{3,}|https?://|www\.|"
                 r"\.com/|\.fld/)", (title or "").lower()):
        return True
    if re.search(r"\.xml(?:\?|$)", (url or "").lower()):
        return True
    if any(p in hay for p in NON_NEWS_PATTERNS):
        return True
    if re.search(r"/(download|support|help|login|signin|store|shop)(/|$|\?)", hay):
        return True
    # Forum complaint / request titles, e.g. "Please Bring Back ...",
    # "Please Support ...", "Help ...", "Why was I banned ..."
    if re.match(r"\s*(please|help|support request|why (was|am|is)|"
                r"how (do|can) i|fix this|bring back)\b",
                (title or "").lower()):
        return True
    return False


def is_official_story_url(slug, url):
    """Extra URL allowlist for games whose official domain also hosts
    forums/support. Undecoded Google News links pass (cannot verify),
    but a decoded FC link must be an official FC news article."""
    url = url or ""
    if slug == "ea-sports-fc-27" and url and "news.google.com" not in url:
        parsed = urlparse(url)
        return (parsed.netloc.lower().endswith("ea.com")
                and "/games/ea-sports-fc/" in parsed.path.lower()
                and "/news/" in parsed.path.lower())
    return True


def passes_strict(slug, title, url="", body=""):
    hay = (title + " " + url + " " + (body or "")[:1500]).lower()
    own = GAME_KEYWORDS.get(slug, [])
    if any(k in hay for k in own):
        return True
    # Official-domain pages whose title is just e.g. "Summit" still count,
    # unless the title clearly names a different game.
    title_low = (title or "").lower()
    for other, words in GAME_KEYWORDS.items():
        if other != slug and any(w in title_low for w in words):
            return False
    domain = urlparse(url or "").netloc.lower()
    token = slug.split("-")[0]
    return token in domain or slug.replace("-", "") in domain.replace("-", "")


def bad_image(url):
    """True when the image is missing, a logo/icon, or our local placeholder
    (placeholder counts as bad here so we keep retrying for a real image)."""
    if not url:
        return True
    low = url.lower()
    if low.startswith("images/") or low.startswith("data:"):
        return True
    bad = ["news.google", "gstatic", "googleusercontent", "google-news",
           "googlenews", "logo", "icon", "avatar", "sprite", "placeholder",
           "favicon", ".svg"]
    return any(b in low for b in bad)


def local_cover(slug):
    return f"images/{slug}.jpg"


# ---------------------------------------------------------------- translation
_TRANSLATE_CACHE = {}
_MS_TOKEN = {"value": "", "at": 0.0}
_MS_DISABLED = {"value": False}  # set after first auth failure (e.g. 404)
_STARTED_AT = time.time()
DEADLINE_SECONDS = 540  # hard stop: save and finish instead of hanging


def _past_deadline():
    return time.time() - _STARTED_AT > DEADLINE_SECONDS

# Game titles (and company names) stay in English inside Arabic text.
PROTECTED_TERMS = [
    "Mobile Legends: Bang Bang", "Call of Duty: Mobile",
    "Call of Duty Mobile", "League of Legends", "Counter-Strike 2",
    "Counter Strike 2", "EA SPORTS FC 27", "EA Sports FC 27",
    "EA SPORTS FC", "EA Sports FC", "Genshin Impact", "PUBG Mobile",
    "Mobile Legends", "Call of Duty", "Brawl Stars", "Clash Royale",
    "Free Fire", "Fortnite", "Minecraft", "VALORANT", "Valorant",
    "Roblox", "Supercell", "Garena", "Riot Games", "HoYoverse",
    "EA SPORTS", "CS2", "MLBB", "CODM",
    # Official mode/event names are proper names too.
    "Football Ultimate Team", "Ultimate Team", "Running Riot",
    "Winter Wildcards", "Winter Wonders", "Team of the Year", "TOTY",
]
# If a translator still transliterates a game title, put the title back.
AR_TITLE_FIXES = {
    "ببجي موبايل": "PUBG Mobile", "فري فاير": "Free Fire",
    "فورتنايت": "Fortnite", "فالورانت": "VALORANT",
    "ماينكرافت": "Minecraft", "روبلوكس": "Roblox",
    "ليج أوف ليجندز": "League of Legends",
    "كول أوف ديوتي موبايل": "Call of Duty Mobile",
    "كول أوف ديوتي": "Call of Duty",
    "كاونتر سترايك 2": "Counter-Strike 2",
    "كاونتر سترايك": "Counter-Strike 2",
    "جينشين إمباكت": "Genshin Impact", "جينشين امباكت": "Genshin Impact",
    "موبايل ليجندز": "Mobile Legends",
    "براول ستارز": "Brawl Stars", "كلاش رويال": "Clash Royale",
}


def _term_pattern(term):
    pat = re.escape(term).replace(r"\ ", r"\s+").replace(r"\-", r"[-\s]")
    return re.compile(r"(?<![A-Za-z0-9])" + pat + r"(?![A-Za-z0-9])", re.I)


def _protect_terms(text):
    """Swap game titles for tokens so translation leaves them untouched."""
    found = {}
    for term in PROTECTED_TERMS:
        def _swap(match):
            token = "ZXQ%dQXZ" % len(found)
            found[token] = match.group(0)
            return token
        text = _term_pattern(term).sub(_swap, text)
    return text, found


def _restore_terms(text, found):
    for token, original in found.items():
        num = token[3:-3]
        text = re.sub(r"ZXQ\s*" + num + r"\s*QXZ", original, text, flags=re.I)
    for ar, en in AR_TITLE_FIXES.items():
        text = text.replace(ar, en)
    return text


def _mostly_arabic(text):
    letters = [c for c in text if c.isalpha()]
    if not letters:
        return False
    arabic = sum(1 for c in letters if "\u0600" <= c <= "\u06ff")
    return arabic / len(letters) > 0.5


def _needs_arabic(text):
    """True when text still has real non-Arabic words (game titles aside)."""
    stripped, _ = _protect_terms(text or "")
    stripped = re.sub(r"ZXQ\d+QXZ", " ", stripped)
    arabic = sum(1 for c in stripped if "\u0600" <= c <= "\u06ff")
    other = sum(1 for c in stripped
                if c.isalpha() and not ("\u0600" <= c <= "\u06ff"))
    return other >= 3 and other > arabic


def _ms_token():
    """Fetch/cache the Edge translator token; disable MS on any failure
    so a dead auth endpoint is tried once per run, not once per chunk."""
    if _MS_DISABLED["value"]:
        raise RuntimeError("microsoft translator disabled after auth failure")
    if time.time() - _MS_TOKEN["at"] > 480 or not _MS_TOKEN["value"]:
        try:
            resp = requests.get("https://edge.microsoft.com/translate/auth",
                                headers=HEADERS, timeout=12)
            resp.raise_for_status()
        except Exception:
            _MS_DISABLED["value"] = True
            raise
        _MS_TOKEN["value"] = resp.text.strip()
        _MS_TOKEN["at"] = time.time()
    return _MS_TOKEN["value"]


def _ms_translate(text):
    """Microsoft Edge translator: free, no key, works from servers."""
    token = _ms_token()
    resp = requests.post(
        "https://api-edge.cognitive.microsofttranslator.com/translate"
        "?api-version=3.0&to=ar",
        json=[{"Text": text}],
        headers={"Authorization": "Bearer " + token,
                 "Content-Type": "application/json"},
        timeout=15)
    resp.raise_for_status()
    return resp.json()[0]["translations"][0]["text"]


def _google_translate(text):
    resp = requests.get(
        "https://translate.googleapis.com/translate_a/single",
        params={"client": "gtx", "sl": "auto", "tl": "ar", "dt": "t",
                "q": text},
        headers=HEADERS, timeout=12)
    resp.raise_for_status()
    data = resp.json()
    return "".join(seg[0] for seg in data[0] if seg and seg[0])


def _mymemory_translate(text):
    source = "ru" if re.search(r"[\u0400-\u04ff]", text) else "en"
    parts = []
    for chunk in _chunks(text, limit=450):
        resp = requests.get(
            "https://api.mymemory.translated.net/get",
            params={"q": chunk, "langpair": source + "|ar"},
            headers=HEADERS, timeout=12)
        resp.raise_for_status()
        parts.append(resp.json()["responseData"]["translatedText"])
    return " ".join(parts)


def _translate_chunk(text):
    if _past_deadline():
        return text
    providers = [_google_translate, _ms_translate]
    if GoogleTranslator is not None:
        providers.append(
            lambda t: GoogleTranslator(source="auto", target="ar").translate(t))
    providers.append(_mymemory_translate)
    for provider in providers:
        for attempt in range(2):
            try:
                out = provider(text)
                if out and out.strip() and out.strip() != text.strip():
                    return out
                break
            except Exception as exc:
                if attempt == 0 and not (
                        provider is _ms_translate and _MS_DISABLED["value"]):
                    time.sleep(0.5)
                    continue
                print(f"  translate via {provider.__name__} failed: {exc}",
                      file=sys.stderr)
    return text


def _chunks(para, limit=900):
    chunks, current = [], ""
    for sentence in re.split(r"(?<=[.!?])\s+", para):
        while len(sentence) > limit:  # one very long sentence: hard split
            cut = sentence.rfind(" ", 0, limit)
            if cut <= 0:
                cut = limit
            if current:
                chunks.append(current)
                current = ""
            chunks.append(sentence[:cut].strip())
            sentence = sentence[cut:].strip()
        if len(current) + len(sentence) > limit and current:
            chunks.append(current)
            current = sentence
        else:
            current = (current + " " + sentence).strip()
    if current:
        chunks.append(current)
    return [c for c in chunks if c]


def translate_ar(text):
    if not text or not _needs_arabic(text):
        return text
    if text in _TRANSLATE_CACHE:
        return _TRANSLATE_CACHE[text]
    protected, found = _protect_terms(text)
    parts = []
    for para in protected.split("\n\n"):
        para = para.strip()
        if para:
            parts.append(" ".join(_translate_chunk(c) for c in _chunks(para)))
    out = _restore_terms("\n\n".join(parts) or text, found)
    _TRANSLATE_CACHE[text] = out
    return out



def _ms_translate_batch(texts):
    """Translate many texts in ONE Microsoft request (far fewer calls,
    so we do not hit rate limits halfway through the story list)."""
    token = _ms_token()
    resp = requests.post(
        "https://api-edge.cognitive.microsofttranslator.com/translate"
        "?api-version=3.0&to=ar",
        json=[{"Text": t} for t in texts],
        headers={"Authorization": "Bearer " + token,
                 "Content-Type": "application/json"},
        timeout=15)
    resp.raise_for_status()
    return [item["translations"][0]["text"] for item in resp.json()]


def translate_many_ar(texts):
    """Batch-translate a list; anything the batch misses or leaves in
    English falls back to the single-text providers."""
    results = [None] * len(texts)
    pending = []
    for i, text in enumerate(texts):
        if not text or not _needs_arabic(text):
            results[i] = text
        elif text in _TRANSLATE_CACHE:
            results[i] = _TRANSLATE_CACHE[text]
        elif len(text) > 4500:
            results[i] = text if _past_deadline() else translate_ar(text)
        else:
            pending.append(i)
    groups, current, total = [], [], 0
    for i in pending:
        if current and (len(current) >= 20 or total + len(texts[i]) > 8000):
            groups.append(current)
            current, total = [], 0
        current.append(i)
        total += len(texts[i])
    if current:
        groups.append(current)
    for group in groups:
        protected = [_protect_terms(texts[i]) for i in group]
        try:
            outs = _ms_translate_batch([p for p, _ in protected])
        except Exception as exc:
            if not _MS_DISABLED["value"]:
                print(f"  batch translate failed: {exc}", file=sys.stderr)
            outs = []
        for (i, (_, found), out) in zip(group, protected, outs):
            restored = _restore_terms(out, found) if out else ""
            if restored and not _needs_arabic(restored):
                results[i] = restored
                _TRANSLATE_CACHE[texts[i]] = restored
    for i in pending:
        if results[i] is None:
            results[i] = texts[i] if _past_deadline() else translate_ar(texts[i])
    return results


# ---------------------------------------------------------------- page parsing
class PageParser(HTMLParser):
    SKIP = {"script", "style", "nav", "header", "footer", "aside", "form",
            "noscript", "svg", "button", "select"}
    TEXT_TAGS = {"p", "h2", "h3", "li"}

    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.meta = {}
        self.images = []
        self.paragraphs = []
        self.ld_json = []
        self._stack = []
        self._buf = None
        self._in_ld = False
        self._ld_buf = []

    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        self._stack.append(tag)
        if tag == "meta":
            key = a.get("property") or a.get("name") or ""
            if a.get("content"):
                self.meta.setdefault(key, a["content"])
        elif tag == "script" and "ld+json" in (a.get("type") or ""):
            self._in_ld = True
            self._ld_buf = []
        elif tag == "img" and not any(t in self.SKIP for t in self._stack[:-1]):
            src = (a.get("src") or a.get("data-src") or a.get("data-lazy-src")
                   or (a.get("srcset") or "").split(",")[0].strip().split(" ")[0])
            if src:
                self.images.append(src)
        elif tag in self.TEXT_TAGS and not any(t in self.SKIP for t in self._stack[:-1]):
            self._buf = []

    def handle_data(self, data):
        if self._in_ld:
            self._ld_buf.append(data)
        elif self._buf is not None:
            self._buf.append(data)

    def handle_endtag(self, tag):
        if tag == "script" and self._in_ld:
            self._in_ld = False
            self.ld_json.append("".join(self._ld_buf))
        if tag in self.TEXT_TAGS and self._buf is not None:
            text = clean_text(" ".join(self._buf), 0)
            if len(text) >= 40 and not contains_junk(text):
                self.paragraphs.append(text)
            self._buf = None
        if tag in self._stack:
            while self._stack and self._stack[-1] != tag:
                self._stack.pop()
            if self._stack:
                self._stack.pop()


def _ld_fields(parser):
    summary, body, image = "", "", ""

    def walk(node):
        nonlocal summary, body, image
        if isinstance(node, dict):
            if not summary and isinstance(node.get("description"), str):
                summary = clean_text(node["description"], 400)
            if not body and isinstance(node.get("articleBody"), str):
                body = clean_text(node["articleBody"], 6000)
            img = node.get("image")
            if not image and img:
                if isinstance(img, str):
                    image = img
                elif isinstance(img, list) and img:
                    image = img[0].get("url", "") if isinstance(img[0], dict) else str(img[0])
                elif isinstance(img, dict):
                    image = img.get("url", "")
            for value in node.values():
                walk(value)
        elif isinstance(node, list):
            for value in node:
                walk(value)

    for raw in parser.ld_json:
        try:
            walk(json.loads(raw))
        except Exception:
            continue
    return summary, body, image


def pick_article_image(images, base_url):
    for src in images:
        url = urljoin(base_url, src)
        if not bad_image(url) and re.search(r"\.(jpe?g|png|webp)(\?|$)", url.lower()):
            return url
    return ""


# ---------------------------------------------------------------- google decode
def decode_google_news_url(url):
    if "news.google.com" not in url:
        return url
    match = re.search(r"/(?:articles|read)/([^?/]+)", url)
    if not match:
        return url
    article_id = match.group(1)
    # Old-style ids embed the real URL in base64.
    try:
        decoded = base64.urlsafe_b64decode(article_id + "=" * (-len(article_id) % 4))
        found = re.search(rb"https?://[^\s\"'<>]+", decoded)
        if found and b"news.google" not in found.group(0):
            return found.group(0).decode("utf-8", "ignore")
    except Exception:
        pass
    # New-style ids need Google's batchexecute endpoint.
    try:
        page = requests.get(f"https://news.google.com/rss/articles/{article_id}?oc=5",
                            headers=HEADERS, timeout=12)
        sig = re.search(r'data-n-a-sg="([^"]+)"', page.text)
        ts = re.search(r'data-n-a-ts="([^"]+)"', page.text)
        if not sig or not ts:
            return url
        inner = ('["garturlreq",[["X","X",["X","X"],null,null,1,1,"US:en",null,1,'
                 'null,null,null,null,null,0,1],"X","X",1,[1,1,1],1,1,null,0,0,null,0],'
                 f'"{article_id}",{ts.group(1)},"{sig.group(1)}"]')
        payload = {"f.req": json.dumps([[["Fbv4je", inner, None, "generic"]]])}
        resp = requests.post("https://news.google.com/_/DotsSplashUi/data/batchexecute",
                             headers={**HEADERS, "Content-Type": "application/x-www-form-urlencoded;charset=UTF-8"},
                             data=payload, timeout=12)
        for line in resp.text.splitlines():
            if "garturlres" in line or "http" in line:
                found = re.findall(r"https?://[^\"\\ ]+", line)
                for candidate in found:
                    if "news.google" not in candidate and "google.com" not in candidate:
                        return candidate
    except Exception as exc:
        print(f"  google decode failed: {exc}", file=sys.stderr)
    return url


def fetch_official_page(url, title=""):
    """Return (final_url, summary, body, image) from the real article page."""
    real_url = decode_google_news_url(url)
    try:
        resp = requests.get(real_url, headers=HEADERS, timeout=15, allow_redirects=True)
        final_url = resp.url
        if "news.google.com" in final_url:
            return real_url, "", "", ""
        parser = PageParser()
        parser.feed(resp.text[:600000])
        ld_summary, ld_body, ld_image = _ld_fields(parser)
        seen, paragraphs = set(), []
        for para in parser.paragraphs:
            key = para[:80].lower()
            if key not in seen:
                seen.add(key)
                paragraphs.append(para)
        body = ld_body or "\n\n".join(paragraphs)[:6000]
        if contains_junk(body):
            body = "\n\n".join(p for p in paragraphs if not contains_junk(p))[:6000]
        summary = clean_text(parser.meta.get("og:description")
                             or parser.meta.get("description") or ld_summary, 400)
        if contains_junk(summary):
            summary = ""
        if len(summary) < 60 or summary.lower() == (title or "").lower():
            summary = clean_text(body.split("\n\n")[0] if body else summary, 400)
        image = (parser.meta.get("og:image") or parser.meta.get("og:image:url")
                 or parser.meta.get("twitter:image")
                 or parser.meta.get("twitter:image:src") or ld_image or "")
        if image:
            image = urljoin(final_url, image)
        if bad_image(image):
            image = pick_article_image(parser.images, final_url)
        return final_url, summary, body, image
    except Exception as exc:
        print(f"  page fetch failed: {exc}", file=sys.stderr)
        return real_url, "", "", ""


# ---------------------------------------------------------------- bing fallback
def _bing_items(query):
    rss = ("https://www.bing.com/news/search?q=" + quote_plus(query)
           + "&format=rss&setlang=en-US")
    resp = requests.get(rss, headers=HEADERS, timeout=15)
    resp.raise_for_status()
    root = ET.fromstring(resp.content)
    items = []
    for item in root.iter("item"):
        image = (item.findtext("{https://www.bing.com/news/search}Image")
                 or item.findtext("Image") or "").strip()
        items.append({
            "title": clean_text(item.findtext("title") or "", 300),
            "link": (item.findtext("link") or "").strip(),
            "description": clean_text(item.findtext("description") or "", 400),
            "image": image,
        })
    return items


def fetch_bing_snippet(title, url):
    if _past_deadline():
        return "", ""
    domain = urlparse(url or "").netloc.replace("www.", "")
    queries = [f'"{title}" site:{domain}'] if domain else []
    queries.append(f'"{title}"')
    title_words = {w for w in re.findall(r"[a-z0-9]+", title.lower()) if len(w) > 3}
    for query in queries:
        try:
            for item in _bing_items(query):
                item_words = set(re.findall(r"[a-z0-9]+", item["title"].lower()))
                overlap = len(title_words & item_words)
                if title_words and overlap < max(2, len(title_words) // 3):
                    continue
                snippet = item["description"]
                if contains_junk(snippet):
                    snippet = ""
                image = item["image"] if not bad_image(item["image"]) else ""
                if snippet or image:
                    return snippet, image
        except Exception as exc:
            print(f"  bing snippet failed: {exc}", file=sys.stderr)
    return "", ""


_GAME_IMAGE_CACHE = {}


def fetch_game_image(slug):
    """Current news thumbnail for the game, else the local cover.
    Never returns empty: every card must show a picture."""
    if slug in _GAME_IMAGE_CACHE:
        return _GAME_IMAGE_CACHE[slug]
    if _past_deadline():
        return local_cover(slug)
    title = GAME_TITLES.get(slug, slug)
    image = ""
    for query in (f'"{title}" update', f'"{title}" game'):
        try:
            for item in _bing_items(query):
                if item["image"] and not bad_image(item["image"]):
                    image = item["image"]
                    break
        except Exception as exc:
            print(f"  game image failed: {exc}", file=sys.stderr)
        if image:
            break
    if not image:
        image = local_cover(slug)
    _GAME_IMAGE_CACHE[slug] = image
    return image


# ---------------------------------------------------------------- feeds / merge
def fetch_feed(query):
    rss = ("https://news.google.com/rss/search?q=" + quote_plus(query)
           + "&hl=en-US&gl=US&ceid=US:en")
    resp = requests.get(rss, headers=HEADERS, timeout=15)
    resp.raise_for_status()
    root = ET.fromstring(resp.content)
    items = []
    for item in root.iter("item"):
        title = clean_text(item.findtext("title") or "", 300)
        link = (item.findtext("link") or "").strip()
        if not title or not link:
            continue
        try:
            published = parsedate_to_datetime(item.findtext("pubDate") or "")
            if published.tzinfo is None:
                published = published.replace(tzinfo=timezone.utc)
        except Exception:
            published = datetime.now(timezone.utc)
        if " - " in title:  # Google News titles end with " - Source"
            head, _, tail = title.rpartition(" - ")
            if head and len(tail) <= 45:
                title = head.strip()
        items.append({"title": title, "link": link, "published": published})
    items.sort(key=lambda x: x["published"], reverse=True)
    return items


def load_existing():
    if NEWS_FILE.exists():
        try:
            return json.loads(NEWS_FILE.read_text(encoding="utf-8")).get("stories", [])
        except Exception:
            return []
    return []


def is_weak(story):
    title = (story.get("titleEn") or "").strip()
    summary = (story.get("summaryEn") or "").strip()
    text = (summary + " " + (story.get("bodyEn") or "")).lower()
    return (contains_junk(text)
            or bad_image(story.get("imageUrl"))
            or "news.google.com" in (story.get("sourceUrl") or "")
            or not story.get("bodyEn")
            or len(summary) < 60
            or summary.lower() == title.lower())


def refresh_existing(existing, limit=25):
    """Backfill body/image for stories saved before extraction existed,
    saved from Google News pages, or saved without a picture."""
    weak = [s for s in existing if is_weak(s) and s.get("sourceUrl")]
    cutoff = (datetime.now(timezone.utc) - timedelta(days=30)).date().isoformat()
    weak = [s for s in weak if (s.get("publishedDate") or "") >= cutoff]
    weak.sort(key=lambda s: s.get("publishedDate", ""), reverse=True)
    for story in weak[:limit]:
        if _past_deadline():
            print("  deadline reached, skipping story refresh")
            break
        was_junk = contains_junk((story.get("summaryEn") or "")
                                 + " " + (story.get("bodyEn") or ""))
        final_url, summary, body, image = fetch_official_page(
            story["sourceUrl"], story.get("titleEn", ""))
        if final_url and "news.google.com" not in final_url:
            story["sourceUrl"] = final_url
        if (not body or len(summary) < 60) and (
                "news.google.com" not in (story.get("sourceUrl") or "")):
            snippet, snippet_image = fetch_bing_snippet(
                story.get("titleEn", ""), story.get("sourceUrl", ""))
            if snippet:
                if len(summary) < 60:
                    summary = snippet
                if not body:
                    body = snippet
            if snippet_image and bad_image(image):
                image = snippet_image
        if body and not contains_junk(body):
            story["bodyEn"] = body
            story["bodyAr"] = translate_ar(body)
        elif was_junk:
            story["bodyEn"] = ""
            story["bodyAr"] = ""
        if len(summary) >= 60 and not contains_junk(summary):
            story["summaryEn"] = summary
            story["summaryAr"] = translate_ar(summary)
        elif was_junk:
            story["summaryEn"] = story.get("titleEn", "")
            story["summaryAr"] = story.get("titleAr") or story.get("titleEn", "")
        if image and not bad_image(image):
            story["imageUrl"] = image
        elif bad_image(story.get("imageUrl")):
            story["imageUrl"] = fetch_game_image(story.get("gameSlug", ""))
        story["category"] = classify(
            (story.get("titleEn") or "") + " " + (story.get("summaryEn") or "")
            + " " + (story.get("bodyEn") or "")[:500],
            story.get("sourceUrl") or "")


def retranslate_existing(existing, phases=None):
    """Translate every field that is still not Arabic, in batches.
    Titles/summaries run before bodies so the visible text is done first,
    and a later call retries whatever a provider missed."""
    if phases is None:
        phases = ((("titleEn", "titleAr"), ("summaryEn", "summaryAr")),
                  (("bodyEn", "bodyAr"),))
    done = 0
    for keys in phases:
        jobs = []
        for story in existing:
            for en_key, ar_key in keys:
                en = (story.get(en_key) or "").strip()
                ar = (story.get(ar_key) or "").strip()
                if en and (not ar or _needs_arabic(ar)):
                    jobs.append((story, ar_key, en))
        if not jobs:
            continue
        if keys == (("bodyEn", "bodyAr"),):
            jobs.sort(key=lambda j: j[0].get("publishedDate", ""), reverse=True)
            jobs = jobs[:30]
        if _past_deadline():
            print("  deadline reached, skipping retranslation")
            break
        translated = translate_many_ar([en for _, _, en in jobs])
        for (story, ar_key, _), out in zip(jobs, translated):
            if out and out != (story.get(ar_key) or "").strip():
                story[ar_key] = out
                done += 1
    if done:
        print(f"  retranslated {done} fields")

MANUAL_STORIES = [
    {
        "gameSlug": "ea-sports-fc-27",
        "category": "event",
        "titleEn": "Running Riot Event Launches in EA SPORTS FC 27 Ultimate Team",
        "titleAr": "انطلاق فعالية Running Riot في Ultimate Team بلعبة EA SPORTS FC 27",
        "summaryEn": ("The Running Riot event rewards players in red-hot form "
                      "during the first half of the season with in-game "
                      "upgrades in Ultimate Team."),
        "summaryAr": ("تكافئ فعالية Running Riot اللاعبين المتألقين في "
                      "النصف الأول من الموسم بترقيات داخل اللعبة في "
                      "Ultimate Team."),
        "bodyEn": ("EA SPORTS has launched the Running Riot event in "
                   "Ultimate Team, rewarding players who have been in "
                   "red-hot form during the first half of the season with "
                   "in-game upgrades.\n\n"
                   "Thirty players have entered the FUT Player Items pool "
                   "in Packs, with 11 more earnable through Squad Building "
                   "Challenges, Objectives, and more. Puzzle SBCs began on "
                   "New Year's Day alongside daily Player SBCs and new "
                   "Evolutions, plus an event mode with three-minute halves."),
        "bodyAr": ("أطلقت EA SPORTS فعالية Running Riot في Ultimate Team، "
                   "وهي تكافئ اللاعبين المتألقين في النصف الأول من الموسم "
                   "بترقيات داخل اللعبة.\n\n"
                   "دخل 30 لاعباً إلى مجموعة عناصر اللاعبين في الحزم، "
                   "ويمكن الحصول على 11 لاعباً إضافياً من تحديات بناء "
                   "التشكيلة والأهداف وغيرها. وبدأت تحديات Puzzle SBC "
                   "في يوم رأس السنة إلى جانب تحديات لاعبين يومية "
                   "وتطويرات جديدة، إضافة إلى طور فعالية بشوطين مدة "
                   "كل منهما 3 دقائق."),
        "publishedDate": "2027-01-01",
        "sourceName": "EA SPORTS",
        "sourceUrl": "https://www.ea.com/games/ea-sports-fc/fc-27/news/fc-27-running-riot",
    },
]


def seed_manual_stories(existing):
    """Add or refresh hand-checked official stories.

    Matching by source URL or normalized English title prevents duplicates.
    Refreshing matters because an earlier automatic translation may have
    overwritten the checked Arabic title/summary/body.
    """
    for manual in MANUAL_STORIES:
        title_key = re.sub(r"\W+", "", manual["titleEn"].lower())
        match = None
        for story in existing:
            story_title_key = re.sub(
                r"\W+", "", (story.get("titleEn") or "").lower())
            if (story.get("sourceUrl") == manual["sourceUrl"]
                    or story_title_key == title_key):
                match = story
                break
        if match is not None:
            image_url = match.get("imageUrl")
            added_at = match.get("addedAt")
            story_id = match.get("id")
            match.update(manual)
            if image_url:
                match["imageUrl"] = image_url
            if added_at:
                match["addedAt"] = added_at
            if story_id:
                match["id"] = story_id
            print(f"  = manual story refreshed: {manual['titleEn'][:80]}")
            continue
        story = dict(manual)
        story["id"] = (manual["gameSlug"] + "-"
                       + hashlib.sha1(manual["sourceUrl"].encode())
                       .hexdigest()[:12])
        story["imageUrl"] = local_cover(manual["gameSlug"])
        story["addedAt"] = datetime.now(timezone.utc).isoformat()
        existing.append(story)
        print(f"  + manual story: {manual['titleEn'][:80]}")
    return existing


def apply_arabic_title_corrections(existing):
    """Fix known literal machine translations of official event names."""
    for story in existing:
        title_en = (story.get("titleEn") or "").lower()
        if "winter wildcards" in title_en:
            story["titleAr"] = (
                "فعالية Winter Wildcards في Football Ultimate Team™ 27")
            story["summaryAr"] = (
                "استعد لفصل الشتاء مع Winter Wildcards في "
                "Football Ultimate Team™، حيث يتصدر الأيقونات وأبطال "
                "العطلات الفعالية.")
        elif "winter wonders" in title_en:
            story["titleAr"] = (
                "احتفل بالموسم مع Winter Wonders في EA SPORTS FC™ Mobile")
        elif "toty edition" in title_en:
            story["titleAr"] = (
                "معلومات إصدار TOTY للعبة EA SPORTS FC™ 27")
    return existing


def main():
    existing = load_existing()
    existing = [s for s in existing if passes_strict(
        s.get("gameSlug", ""), s.get("titleEn") or "",
        s.get("sourceUrl") or "", s.get("bodyEn") or "")
        and is_official_story_url(s.get("gameSlug", ""),
                                  s.get("sourceUrl") or "")
        and not is_non_news(s.get("titleEn") or "", s.get("sourceUrl") or "",
                            (s.get("summaryEn") or "") + " "
                            + (s.get("bodyEn") or ""))]
    retranslate_existing(existing, ((("titleEn", "titleAr"), ("summaryEn", "summaryAr")),))
    refresh_existing(existing)
    existing = [s for s in existing if passes_strict(
        s.get("gameSlug", ""), s.get("titleEn") or "",
        s.get("sourceUrl") or "", s.get("bodyEn") or "")
        and is_official_story_url(s.get("gameSlug", ""),
                                  s.get("sourceUrl") or "")
        and not is_non_news(s.get("titleEn") or "", s.get("sourceUrl") or "",
                            (s.get("summaryEn") or "") + " "
                            + (s.get("bodyEn") or ""))]
    existing = seed_manual_stories(existing)
    existing = apply_arabic_title_corrections(existing)
    # Guarantee: no saved story is left without a picture.
    for story in existing:
        if not story.get("imageUrl") or (
                bad_image(story.get("imageUrl"))
                and not str(story.get("imageUrl")).startswith("images/")):
            story["imageUrl"] = fetch_game_image(story.get("gameSlug", ""))
    retranslate_existing(existing)
    seen_urls = {s.get("sourceUrl", "") for s in existing}
    seen_titles = {re.sub(r"\W+", "", (s.get("titleEn") or "").lower())
                   for s in existing}
    cutoff = datetime.now(timezone.utc) - timedelta(days=MAX_AGE_DAYS)
    new_stories = []

    for slug, query, source_name in GAMES:
        if _past_deadline():
            print("Deadline reached, saving what we have")
            break
        print(f"[{slug}] searching official news...")
        try:
            items = fetch_feed(query)
        except Exception as exc:
            print(f"  feed failed: {exc}", file=sys.stderr)
            continue
        added = 0
        for item in items:
            if added >= MAX_NEW_PER_GAME or _past_deadline():
                break
            if item["published"] < cutoff or is_non_news(item["title"]):
                continue
            title_key = re.sub(r"\W+", "", item["title"].lower())
            if title_key in seen_titles:
                continue
            final_url, summary, body, image = fetch_official_page(
                item["link"], item["title"])
            if final_url in seen_urls:
                continue
            if not passes_strict(slug, item["title"], final_url, body):
                continue
            if is_non_news(item["title"], final_url, body):
                continue
            if not is_official_story_url(slug, final_url):
                continue
            if not body or len(summary) < 60:
                snippet, snippet_image = fetch_bing_snippet(
                    item["title"], final_url)
                if snippet:
                    if len(summary) < 60:
                        summary = snippet
                    if not body:
                        body = snippet
                if snippet_image and bad_image(image):
                    image = snippet_image
            if bad_image(image):
                image = fetch_game_image(slug)
            summary_en = summary or item["title"]
            story = {
                "id": slug + "-" + hashlib.sha1(final_url.encode()).hexdigest()[:12],
                "gameSlug": slug,
                "category": classify(item["title"] + " " + summary_en
                                     + " " + body[:500], final_url),
                "titleEn": item["title"],
                "titleAr": translate_ar(item["title"]),
                "summaryEn": summary_en,
                "summaryAr": translate_ar(summary_en),
                "bodyEn": body,
                "bodyAr": translate_ar(body) if body else "",
                "publishedDate": item["published"].date().isoformat(),
                "sourceName": source_name,
                "sourceUrl": final_url,
                "imageUrl": image,
                "addedAt": datetime.now(timezone.utc).isoformat(),
            }
            new_stories.append(story)
            seen_urls.add(final_url)
            seen_titles.add(title_key)
            added += 1
            print(f"  + {item['title'][:80]}")
        print(f"[{slug}] added {added}")

    merged = new_stories + existing
    merged.sort(key=lambda s: s.get("publishedDate", ""), reverse=True)
    per_game, kept = {}, []
    for story in merged:
        slug = story.get("gameSlug", "")
        per_game[slug] = per_game.get(slug, 0) + 1
        if per_game[slug] <= MAX_KEEP_PER_GAME:
            kept.append(story)
    kept = kept[:MAX_TOTAL]
    out = {"updatedAt": datetime.now(timezone.utc).date().isoformat(),
           "stories": kept}
    NEWS_FILE.write_text(json.dumps(out, ensure_ascii=False, indent=2),
                         encoding="utf-8")
    print(f"Done. {len(new_stories)} new, {len(kept)} total in news.json")


if __name__ == "__main__":
    main()
