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
from urllib.parse import quote_plus, urljoin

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
    ("counter-strike-2", 'site:counter-strike.net OR site:store.steampowered.com "Counter-Strike 2"', "Counter-Strike 2"),
    ("genshin-impact", "site:genshin.hoyoverse.com", "Genshin Impact"),
    ("mobile-legends", "site:mobilelegends.com", "Mobile Legends"),
    ("brawl-stars", 'site:supercell.com "Brawl Stars"', "Supercell"),
    ("clash-royale", 'site:supercell.com "Clash Royale"', "Supercell"),
]

# Shared-domain games: the story must actually mention the game.
STRICT = {"brawl-stars": "brawl", "clash-royale": "royale"}

CATEGORY_RULES = [
    ("tournament", ["tournament", "esports", "championship", "world cup", "league play", "vct", "msc", "m-series"]),
    ("map", ["new map", "map update", "battleground", "arena"]),
    ("character", ["new agent", "new hero", "new character", "new champion", "new brawler", "new card", "new operator", "playable"]),
    ("event", ["event", "festival", "celebration", "collaboration", "crossover", "limited-time", "limited time"]),
    ("coming-soon", ["coming soon", "announcing", "announced", "reveal", "teaser", "pre-register", "pre-order"]),
]

GOOGLE_BOILERPLATE = "aggregated from sources all over the world by google news"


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


def translate_ar(text):
    if not text or GoogleTranslator is None:
        return text
    out = []
    for para in text.split("\n\n"):
        para = para.strip()
        if not para:
            continue
        try:
            out.append(GoogleTranslator(source="auto", target="ar").translate(para[:4500]) or para)
        except Exception as exc:
            print(f"  translate failed: {exc}", file=sys.stderr)
            out.append(para)
    return "\n\n".join(out) or text


BOILERPLATE = [
    "cookie", "privacy policy", "terms of service", "terms of use",
    "all rights reserved", "copyright", "subscribe", "newsletter",
    "follow us", "sign up", "log in", "download now", "play for free",
    "official site", "careers", "google news", "aggregated from sources",
]
SKIP_TAGS = {"script", "style", "nav", "header", "footer", "aside",
             "form", "button", "svg", "noscript", "select", "textarea"}
TEXT_TAGS = {"p", "li", "h2", "h3"}


class PageParser(HTMLParser):
    # Collect meta tags plus the visible article paragraphs of a page.
    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.meta = {}
        self.paragraphs = []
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
                       "twitter:image", "og:title") and a.get("content"):
                self.meta.setdefault(key, a["content"])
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
        parser = PageParser()
        parser.feed(resp.text[:800000])
        body = build_body(parser.paragraphs, title) or ld_article_body(parser.ld_json)
        if GOOGLE_BOILERPLATE in body.lower():
            body = ""
        summary = clean_text(parser.meta.get("og:description")
                             or parser.meta.get("description") or "", 400)
        if GOOGLE_BOILERPLATE in summary.lower():
            summary = ""
        if len(summary) < 60 or summary.lower() == (title or "").lower():
            summary = clean_text(body.split("\n\n")[0] if body else summary, 400)
        image = parser.meta.get("og:image") or parser.meta.get("twitter:image") or ""
        if image:
            image = urljoin(final_url, image)
        if "news.google" in image:
            image = ""
        return final_url, summary, body, image
    except Exception as exc:
        print(f"  page fetch failed: {exc}", file=sys.stderr)
        return real_url, "", "", ""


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
    return (GOOGLE_BOILERPLATE in text
            or "news.google.com" in (story.get("sourceUrl") or "")
            or not story.get("bodyEn")
            or len(summary) < 60
            or summary.lower() == title.lower())


def passes_strict(slug, title, url, body=""):
    keyword = STRICT.get(slug)
    if not keyword:
        return True
    return keyword in (title + " " + url + " " + body[:1000]).lower()


def refresh_existing(existing, limit=60):
    # Backfill real body text/image for stories saved from Google News
    # pages or before body extraction existed.
    weak = [s for s in existing if is_weak(s) and s.get("sourceUrl")]
    weak.sort(key=lambda s: s.get("publishedDate", ""), reverse=True)
    for story in weak[:limit]:
        print(f"  refreshing {story.get('titleEn', '')[:60]}")
        was_google = GOOGLE_BOILERPLATE in (
            (story.get("summaryEn") or "") + " " + (story.get("bodyEn") or "")).lower()
        final_url, summary, body, image = fetch_official_page(
            story["sourceUrl"], story.get("titleEn", ""))
        if final_url and "news.google.com" not in final_url:
            story["sourceUrl"] = final_url
        if body:
            story["bodyEn"] = body
            story["bodyAr"] = translate_ar(body)
        elif was_google:
            story["bodyEn"] = ""
            story["bodyAr"] = ""
        if summary and len(summary) >= 60:
            story["summaryEn"] = summary
            story["summaryAr"] = translate_ar(summary)
        elif was_google:
            story["summaryEn"] = story.get("titleEn", "")
            story["summaryAr"] = story.get("titleAr") or story.get("titleEn", "")
        if image:
            story["imageUrl"] = image
        elif was_google:
            story["imageUrl"] = ""
        story["category"] = classify(
            (story.get("titleEn") or "") + " " + (story.get("summaryEn") or "")
            + " " + (story.get("bodyEn") or "")[:500],
            story.get("sourceUrl") or "")


def main():
    existing = load_existing()
    refresh_existing(existing)
    existing = [s for s in existing if passes_strict(
        s.get("gameSlug", ""), s.get("titleEn") or "",
        s.get("sourceUrl") or "", s.get("bodyEn") or "")]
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
            title_key = re.sub(r"\W+", "", item["title"].lower())
            if title_key in seen_titles:
                continue
            final_url, summary, body, image = fetch_official_page(item["link"], item["title"])
            if final_url in seen_urls:
                continue
            if not passes_strict(slug, item["title"], final_url, body):
                continue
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
