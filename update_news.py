#!/usr/bin/env python3
# Daily official game-news fetcher for Game News / اخبار الالعاب.
# Finds headlines on each game's official domain via Google News RSS,
# decodes the Google News redirect to the real official URL, opens that
# page for its article text and cover image, translates to Arabic, and
# merges everything into news.json without duplicates.
import base64
import hashlib
import html
import json
import re
import sys
import xml.etree.ElementTree as ET
from datetime import datetime, timedelta, timezone
from email.utils import parsedate_to_datetime
from html.parser import HTMLParser
from pathlib import Path
from urllib.parse import quote_plus, urljoin, urlparse

import requests

try:
    from deep_translator import GoogleTranslator
except Exception:
    GoogleTranslator = None

HEADERS = {"User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
           "AppleWebKit/537.36 (KHTML, like Gecko) Chrome/126.0 Safari/537.36"}
NEWS_FILE = Path(__file__).with_name("news.json")
MAX_NEW_PER_GAME = 5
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
    ("ea-sports-fc-27", 'site:ea.com "EA SPORTS FC"', "EA SPORTS"),
    ("counter-strike-2", 'site:counter-strike.net OR site:store.steampowered.com/news/app/730', "Counter-Strike 2"),
    ("genshin-impact", "site:genshin.hoyoverse.com", "Genshin Impact"),
    ("mobile-legends", "site:mobilelegends.com", "Mobile Legends"),
    ("brawl-stars", 'site:supercell.com "Brawl Stars"', "Supercell"),
    ("clash-royale", 'site:supercell.com "Clash Royale"', "Supercell"),
]

# Shared-domain games: the title or URL must actually name the game,
# so e.g. an Overwatch Steam page never lands under Counter-Strike 2.
STRICT_KEYWORDS = {
    "brawl-stars": ["brawl"],
    "clash-royale": ["royale"],
    "counter-strike-2": ["counter-strike", "counter strike", "cs2", "app/730"],
    "ea-sports-fc-27": ["ea sports fc", "ea-sports-fc", "sports-fc",
                        "fc 27", "fc27", "/fc-27", "/fc/"],
}

CATEGORY_RULES = [
    ("tournament", ["tournament", "esports", "championship", "world cup", "league play", "vct", "msc", "m-series"]),
    ("map", ["new map", "map update", "battleground", "arena"]),
    ("character", ["new agent", "new hero", "new character", "new champion", "new brawler", "new card", "new operator", "playable"]),
    ("event", ["event", "festival", "celebration", "collaboration", "crossover", "limited-time", "limited time"]),
    ("coming-soon", ["coming soon", "announcing", "announced", "reveal", "teaser", "pre-register", "pre-order"]),
]

GOOGLE_BOILERPLATE = "aggregated from sources all over the world by google news"

# Anti-bot interstitial pages (Riot/Weirdloop, Cloudflare, ...) must never
# be saved as article text.
JUNK_MARKERS = [
    "browser check", "fight bots", "automated tools", "weirdgloop",
    "if you get stuck on this screen", "checking your browser",
    "verify you are human", "are you a robot",
    "enable javascript and cookies", "just a moment...",
    "attention required", "access denied", "403 forbidden",
    "unusual traffic", "complete the captcha",
    "please verify you are not a robot", "bot detection",
]


def contains_junk(text):
    low = (text or "").lower()
    return GOOGLE_BOILERPLATE in low or any(m in low for m in JUNK_MARKERS)


GAME_TITLES = {
    "pubg-mobile": "PUBG Mobile", "free-fire": "Free Fire",
    "fortnite": "Fortnite", "valorant": "VALORANT",
    "minecraft": "Minecraft", "roblox": "Roblox",
    "league-of-legends": "League of Legends",
    "call-of-duty-mobile": "Call of Duty Mobile",
    "ea-sports-fc-27": "EA SPORTS FC 27",
    "counter-strike-2": "Counter-Strike 2",
    "genshin-impact": "Genshin Impact",
    "mobile-legends": "Mobile Legends",
    "brawl-stars": "Brawl Stars", "clash-royale": "Clash Royale",
}

# Official pages that are not news and must never become stories.
NON_NEWS = [
    "cookies policy", "cookie policy", "privacy policy", "privacy notice",
    "terms of service", "terms of use", "security center",
    "official website", "creator hub", "homepage", "home page",
    "support center", "help center", "careers", "log in", "sign up",
    "download center", "account center", "parental controls",
]


def is_non_news(title, url=""):
    haystack = ((title or "") + " " + (url or "")).lower()
    return any(word in haystack for word in NON_NEWS)


def bad_image(url):
    # Missing image, or a Google News logo saved as if it were game art.
    low = (url or "").lower()
    return (not low or "news.google" in low or "gstatic" in low
            or "googleusercontent" in low or "google-news" in low
            or "googlenews" in low or contains_junk(low))


def classify(text, url=""):
    if "/agents/" in url or "/champion" in url:
        return "character"
    low = text.lower()
    for cat, words in CATEGORY_RULES:
        if any(w in low for w in words):
            return cat
    return "update"


def clean_text(raw, limit=600):
    text = re.sub(r"<[^>]+>", " ", raw or "")
    text = html.unescape(text)
    text = re.sub(r"\s+", " ", text).strip()
    return text[:limit].strip()


_TRANSLATE_CACHE = {}
_EDGE_TOKEN = ""


def _mostly_arabic(text):
    arabic = len(re.findall(r"[\u0600-\u06FF]", text or ""))
    latin = len(re.findall(r"[A-Za-z]", text or ""))
    return arabic > latin


def _translate_google(text):
    if GoogleTranslator is None:
        raise RuntimeError("deep_translator not installed")
    return GoogleTranslator(source="auto", target="ar").translate(text[:4500])


def _translate_edge(text):
    # Microsoft Edge translator endpoint, used when Google blocks the runner.
    global _EDGE_TOKEN
    if not _EDGE_TOKEN:
        _EDGE_TOKEN = requests.get(
            "https://edge.microsoft.com/translate/auth",
            headers=HEADERS, timeout=15).text.strip()
    resp = requests.post(
        "https://api-edge.cognitive.microsofttranslator.com/translate"
        "?api-version=3.0&to=ar",
        headers=dict(HEADERS, Authorization="Bearer " + _EDGE_TOKEN,
                     **{"Content-Type": "application/json"}),
        json=[{"Text": text[:4000]}], timeout=20)
    resp.raise_for_status()
    return resp.json()[0]["translations"][0]["text"]


def _translate_mymemory(text):
    out, chunk = [], ""
    for sentence in re.split(r"(?<=[.!?])\s+", text):
        if len(chunk) + len(sentence) > 450 and chunk:
            out.append(chunk)
            chunk = sentence
        else:
            chunk = (chunk + " " + sentence).strip()
    if chunk:
        out.append(chunk)
    pieces = []
    for piece in out:
        resp = requests.get(
            "https://api.mymemory.translated.net/get",
            params={"q": piece, "langpair": "en|ar"},
            headers=HEADERS, timeout=20)
        resp.raise_for_status()
        translated = resp.json()["responseData"]["translatedText"]
        if "MYMEMORY WARNING" in translated.upper():
            raise RuntimeError("mymemory quota")
        pieces.append(translated)
    return " ".join(pieces)


def _translate_chunk(text):
    if text in _TRANSLATE_CACHE:
        return _TRANSLATE_CACHE[text]
    result = text
    if re.search(r"[A-Za-z]{3,}", text):
        for fn in (_translate_google, _translate_edge, _translate_mymemory):
            try:
                out = (fn(text) or "").strip()
            except Exception as exc:
                print(f"  translate via {fn.__name__} failed: {exc}",
                      file=sys.stderr)
                continue
            if out and out.lower() != text.strip().lower():
                result = out
                break
    _TRANSLATE_CACHE[text] = result
    return result


def translate_ar(text):
    if not text or _mostly_arabic(text):
        return text
    out = []
    for para in text.split("\n\n"):
        para = para.strip()
        if not para:
            continue
        chunks, chunk = [], ""
        for sentence in re.split(r"(?<=[.!?])\s+", para):
            if len(chunk) + len(sentence) > 1500 and chunk:
                chunks.append(chunk)
                chunk = sentence
            else:
                chunk = (chunk + " " + sentence).strip()
        if chunk:
            chunks.append(chunk)
        out.append(" ".join(_translate_chunk(c) for c in chunks))
    return "\n\n".join(out) or text


BOILERPLATE = [
    "cookie", "privacy policy", "terms of service", "terms of use",
    "all rights reserved", "copyright", "subscribe", "newsletter",
    "follow us", "sign up", "log in", "download now", "play for free",
    "official site", "careers", "google news", "aggregated from sources",
] + JUNK_MARKERS
SKIP_TAGS = {"script", "style", "nav", "header", "footer", "aside",
             "form", "button", "svg", "noscript", "select", "textarea"}
TEXT_TAGS = {"p", "li", "h2", "h3"}


class PageParser(HTMLParser):
    # Collect meta tags plus the visible article paragraphs of a page.
    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.meta = {}
        self.paragraphs = []
        self.images = []
        self.ld_json = []
        self._skip_depth = 0
        self._capture = None
        self._buf = []
        self._in_ld = False
        self._ld_buf = []

    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        if tag == "meta":
            key = a.get("property") or a.get("name") or ""
            if key in ("og:description", "description", "og:image",
                       "og:image:url", "twitter:image", "twitter:image:src",
                       "og:title") and a.get("content"):
                self.meta.setdefault(key, a["content"])
            return
        if tag == "img" and self._skip_depth == 0:
            src = (a.get("src") or a.get("data-src")
                   or a.get("data-original") or "")
            if not src and a.get("srcset"):
                src = a["srcset"].split(",")[-1].strip().split(" ")[0]
            if src and not src.startswith("data:"):
                self.images.append(src)
            return
        if tag == "script" and a.get("type") == "application/ld+json":
            self._in_ld = True
            self._ld_buf = []
            return
        if tag in SKIP_TAGS:
            self._skip_depth += 1
            return
        if self._skip_depth == 0 and tag in TEXT_TAGS and self._capture is None:
            self._capture = tag
            self._buf = []

    def handle_endtag(self, tag):
        if tag == "script" and self._in_ld:
            self._in_ld = False
            self.ld_json.append("".join(self._ld_buf))
            return
        if tag in SKIP_TAGS and self._skip_depth > 0:
            self._skip_depth -= 1
            return
        if self._capture == tag:
            text = clean_text(" ".join(self._buf), 1200)
            if text:
                self.paragraphs.append(text)
            self._capture = None
            self._buf = []

    def handle_data(self, data):
        if self._in_ld:
            self._ld_buf.append(data)
        elif self._capture is not None and self._skip_depth == 0:
            self._buf.append(data)


def ld_article_body(blocks):
    def walk(node):
        if isinstance(node, dict):
            for key in ("articleBody", "description"):
                val = node.get(key)
                if isinstance(val, str) and len(val) > 120:
                    return val
            for val in node.values():
                found = walk(val)
                if found:
                    return found
        elif isinstance(node, list):
            for item in node:
                found = walk(item)
                if found:
                    return found
        return ""
    for block in blocks:
        try:
            found = walk(json.loads(block))
        except Exception:
            continue
        if found:
            return clean_text(found, 2400)
    return ""


def build_body(paragraphs, title):
    title_key = re.sub(r"\W+", "", (title or "").lower())
    picked, seen, total = [], set(), 0
    for para in paragraphs:
        low = para.lower()
        if len(para) < 40:
            continue
        if re.sub(r"\W+", "", low) == title_key:
            continue
        if any(word in low for word in BOILERPLATE):
            continue
        key = re.sub(r"\W+", "", low)[:120]
        if key in seen:
            continue
        seen.add(key)
        picked.append(para)
        total += len(para)
        if len(picked) >= 6 or total >= 2400:
            break
    return "\n\n".join(picked)[:2400].strip()


def decode_google_news_url(url):
    # Google News RSS links are encoded redirects, not the real article.
    # Decode them to the official URL (old base64 format, then the
    # current batchexecute format).
    if "news.google.com" not in url:
        return url
    segment = url.split("?")[0].rstrip("/").split("/")[-1]
    try:
        raw = base64.urlsafe_b64decode(segment + "=" * (-len(segment) % 4))
        text = raw.decode("latin1", "ignore")
        match = re.search(r"https?://[^\s\x00-\x1f\x80-\xff\"'<>]+", text)
        if match and "google.com" not in match.group(0):
            return match.group(0).rstrip(".,)")
    except Exception:
        pass
    try:
        session = requests.Session()
        resp = session.get(url, headers=HEADERS, timeout=20)
        sg = re.search(r'data-n-a-sg="([^"]+)"', resp.text)
        ts = re.search(r'data-n-a-ts="(\d+)"', resp.text)
        if sg and ts:
            inner = ('["garturlreq",[["X","X",["X","X"],null,null,1,1,'
                     '"US:en",null,1,null,null,null,null,null,0,1],"X","X",1,'
                     '[1,1,1],1,1,null,0,0,null,0],"%s",%s,"%s"]'
                     % (segment, ts.group(1), sg.group(1)))
            payload = [[["Fbv4je", inner, None, "generic"]]]
            headers = dict(HEADERS)
            headers["Content-Type"] = "application/x-www-form-urlencoded;charset=UTF-8"
            resp = session.post(
                "https://news.google.com/_/DotsSplashUi/data/batchexecute",
                headers=headers, data={"f.req": json.dumps(payload)}, timeout=20)
            for part in resp.text.split("\n\n"):
                try:
                    data = json.loads(part)
                    decoded = json.loads(data[0][2])[1]
                except Exception:
                    continue
                if isinstance(decoded, str) and decoded.startswith("http"):
                    return decoded
    except Exception as exc:
        print(f"  google news decode failed: {exc}", file=sys.stderr)
    return url


def pick_article_image(candidates, base_url):
    # First plausible article image, skipping logos/icons/avatars.
    skip = ("logo", "icon", "sprite", "avatar", "placeholder", "favicon",
            "badge", "emoji", "button", "arrow", "spinner", "1x1")
    for candidate in candidates:
        url = urljoin(base_url, candidate or "")
        low = url.lower()
        if bad_image(url) or any(word in low for word in skip):
            continue
        if (".jpg" in low or ".jpeg" in low or ".png" in low
                or ".webp" in low or "cmsassets" in low or "cdn" in low
                or "images" in low or "media" in low):
            return url
    return ""


def fetch_official_page(url, title=""):
    # Return (final_url, summary, body, image) from the official page.
    real_url = decode_google_news_url(url)
    if "news.google.com" in real_url:
        return url, "", "", ""
    try:
        resp = requests.get(real_url, headers=HEADERS, timeout=20, allow_redirects=True)
        final_url = resp.url
        if "news.google.com" in final_url:
            return url, "", "", ""
        if resp.status_code >= 400:
            print(f"  page blocked ({resp.status_code}): {final_url}",
                  file=sys.stderr)
            return final_url, "", "", ""
        parser = PageParser()
        parser.feed(resp.text[:800000])
        if contains_junk(" ".join(parser.paragraphs[:6])):
            print(f"  anti-bot page, ignoring text: {final_url}",
                  file=sys.stderr)
            return final_url, "", "", ""
        body = build_body(parser.paragraphs, title) or ld_article_body(parser.ld_json)
        if contains_junk(body):
            body = ""
        summary = clean_text(parser.meta.get("og:description")
                             or parser.meta.get("description") or "", 400)
        if contains_junk(summary):
            summary = ""
        if len(summary) < 60 or summary.lower() == (title or "").lower():
            summary = clean_text(body.split("\n\n")[0] if body else summary, 400)
        image = (parser.meta.get("og:image") or parser.meta.get("og:image:url")
                 or parser.meta.get("twitter:image")
                 or parser.meta.get("twitter:image:src") or "")
        if image:
            image = urljoin(final_url, image)
        if bad_image(image):
            image = pick_article_image(parser.images, final_url)
        return final_url, summary, body, image
    except Exception as exc:
        print(f"  page fetch failed: {exc}", file=sys.stderr)
        return real_url, "", "", ""


def fetch_bing_snippet(title, page_url):
    # When the official page blocks the fetcher (Riot does), Bing News
    # still indexes its real description snippet and thumbnail.
    domain = urlparse(page_url or "").netloc.replace("www.", "")
    if not title or not domain:
        return "", ""
    query = f'site:{domain} "{title}"'
    rss = ("https://www.bing.com/news/search?q=" + quote_plus(query)
           + "&format=rss&setlang=en-US")
    title_words = set(re.findall(r"[a-z0-9]+", title.lower()))
    try:
        resp = requests.get(rss, headers=HEADERS, timeout=25)
        resp.raise_for_status()
        root = ET.fromstring(resp.content)
        for item in root.iter("item"):
            link = (item.findtext("link") or "").strip()
            desc = clean_text(item.findtext("description") or "", 400)
            if len(desc) < 60 or contains_junk(desc):
                continue
            item_title = clean_text(item.findtext("title") or "", 300)
            overlap = len(title_words & set(
                re.findall(r"[a-z0-9]+", (item_title + " " + desc).lower())))
            if domain not in link and overlap < max(1, len(title_words) // 2):
                continue
            image = (item.findtext("{https://www.bing.com/news/search}Image")
                     or item.findtext("Image") or "").strip()
            if contains_junk(image):
                image = ""
            return desc, image
    except Exception as exc:
        print(f"  bing snippet failed: {exc}", file=sys.stderr)
    return "", ""


_GAME_IMAGE_CACHE = {}


def fetch_game_image(slug):
    # Last resort so no card is left blank: a current news thumbnail
    # for the same game from Bing News.
    if slug in _GAME_IMAGE_CACHE:
        return _GAME_IMAGE_CACHE[slug]
    title = GAME_TITLES.get(slug, slug)
    image = ""
    for query in (f'"{title}" update', f'"{title}" game'):
        rss = ("https://www.bing.com/news/search?q=" + quote_plus(query)
               + "&format=rss&setlang=en-US")
        try:
            resp = requests.get(rss, headers=HEADERS, timeout=25)
            resp.raise_for_status()
            root = ET.fromstring(resp.content)
            for item in root.iter("item"):
                candidate = (
                    item.findtext("{https://www.bing.com/news/search}Image")
                    or item.findtext("Image") or "").strip()
                if candidate and not bad_image(candidate):
                    image = candidate
                    break
        except Exception as exc:
            print(f"  game image failed: {exc}", file=sys.stderr)
        if image:
            break
    _GAME_IMAGE_CACHE[slug] = image
    return image


def fetch_feed(query):
    rss = ("https://news.google.com/rss/search?q=" + quote_plus(query)
           + "&hl=en-US&gl=US&ceid=US:en")
    resp = requests.get(rss, headers=HEADERS, timeout=25)
    resp.raise_for_status()
    root = ET.fromstring(resp.content)
    items = []
    for item in root.iter("item"):
        title = clean_text(item.findtext("title") or "", 300)
        link = (item.findtext("link") or "").strip()
        pub = item.findtext("pubDate") or ""
        if not title or not link:
            continue
        try:
            published = parsedate_to_datetime(pub)
            if published.tzinfo is None:
                published = published.replace(tzinfo=timezone.utc)
        except Exception:
            published = datetime.now(timezone.utc)
        if " - " in title:
            head, _, tail = title.rpartition(" - ")
            if head and len(tail) <= 45:
                title = head.strip()
        items.append({"title": title, "link": link, "published": published})
    items.sort(key=lambda x: x["published"], reverse=True)
    return items


def load_existing():
    if NEWS_FILE.exists():
        try:
            data = json.loads(NEWS_FILE.read_text(encoding="utf-8"))
            return data.get("stories", [])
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


def passes_strict(slug, title, url, body=""):
    keywords = STRICT_KEYWORDS.get(slug)
    if not keywords:
        return True
    haystack = (title + " " + url).lower()
    return any(keyword in haystack for keyword in keywords)


def refresh_existing(existing, limit=200):
    # Backfill real body text/image for stories saved from Google News
    # pages or before body extraction existed.
    weak = [s for s in existing if is_weak(s) and s.get("sourceUrl")]
    weak.sort(key=lambda s: s.get("publishedDate", ""), reverse=True)
    for story in weak[:limit]:
        print(f"  refreshing {story.get('titleEn', '')[:60]}")
        was_junk = contains_junk(
            (story.get("summaryEn") or "") + " " + (story.get("bodyEn") or ""))
        final_url, summary, body, image = fetch_official_page(
            story["sourceUrl"], story.get("titleEn", ""))
        if final_url and "news.google.com" not in final_url:
            story["sourceUrl"] = final_url
        if (not body or len(summary) < 60 or bad_image(image)) and (
                "news.google.com" not in (story.get("sourceUrl") or "")):
            snippet, snippet_image = fetch_bing_snippet(
                story.get("titleEn", ""), story.get("sourceUrl", ""))
            if snippet:
                if len(summary) < 60:
                    summary = snippet
                if not body:
                    body = snippet
            if snippet_image and not image:
                image = snippet_image
        if body:
            story["bodyEn"] = body
            story["bodyAr"] = translate_ar(body)
        elif was_junk:
            story["bodyEn"] = ""
            story["bodyAr"] = ""
        if summary and len(summary) >= 60:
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


def retranslate_existing(existing, limit=200):
    # Stories saved while translation was failing keep English text in the
    # Arabic fields; retry those now that there are fallback translators.
    done = 0
    for story in existing:
        for en_key, ar_key in (("titleEn", "titleAr"),
                               ("summaryEn", "summaryAr"),
                               ("bodyEn", "bodyAr")):
            en = (story.get(en_key) or "").strip()
            ar = (story.get(ar_key) or "").strip()
            if (en and ar == en and len(en) >= 12
                    and not _mostly_arabic(en) and done < limit):
                translated = translate_ar(en)
                if translated and translated != en:
                    story[ar_key] = translated
                    done += 1
    if done:
        print(f"  retranslated {done} fields")


def main():
    existing = load_existing()
    existing = [s for s in existing if passes_strict(
        s.get("gameSlug", ""), s.get("titleEn") or "",
        s.get("sourceUrl") or "", s.get("bodyEn") or "")
        and not is_non_news(s.get("titleEn") or "",
                            s.get("sourceUrl") or "")]
    refresh_existing(existing)
    retranslate_existing(existing)
    seen_urls = {s.get("sourceUrl", "") for s in existing}
    seen_titles = {re.sub(r"\W+", "", (s.get("titleEn") or "").lower()) for s in existing}
    cutoff = datetime.now(timezone.utc) - timedelta(days=MAX_AGE_DAYS)
    new_stories = []

    for slug, query, source_name in GAMES:
        print(f"[{slug}] searching official news...")
        try:
            items = fetch_feed(query)
        except Exception as exc:
            print(f"  feed failed: {exc}", file=sys.stderr)
            continue
        added = 0
        for item in items:
            if added >= MAX_NEW_PER_GAME:
                break
            if item["published"] < cutoff:
                continue
            if is_non_news(item["title"]):
                continue
            title_key = re.sub(r"\W+", "", item["title"].lower())
            if title_key in seen_titles:
                continue
            final_url, summary, body, image = fetch_official_page(item["link"], item["title"])
            if final_url in seen_urls:
                continue
            if not passes_strict(slug, item["title"], final_url, body):
                continue
            if is_non_news(item["title"], final_url):
                continue
            if not body or len(summary) < 60 or bad_image(image):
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
            story_id = slug + "-" + hashlib.sha1(final_url.encode()).hexdigest()[:12]
            summary_en = summary or item["title"]
            story = {
                "id": story_id,
                "gameSlug": slug,
                "category": classify(item["title"] + " " + summary_en + " " + body[:500], final_url),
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

    out = {
        "updatedAt": datetime.now(timezone.utc).date().isoformat(),
        "stories": kept,
    }
    NEWS_FILE.write_text(json.dumps(out, ensure_ascii=False, indent=2), encoding="utf-8")
    print(f"Done. {len(new_stories)} new, {len(kept)} total in news.json")


if __name__ == "__main__":
    main()
