#!/usr/bin/env python3
"""Daily official game-news fetcher for Game News / أخبار الألعاب.

Finds new headlines published on each game's official domain (via Google
News RSS restricted with site:), opens the official page for its summary
and cover image, translates title/summary to Arabic, and merges everything
into news.json without duplicates.
"""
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
from urllib.parse import quote_plus

import requests

try:
    from deep_translator import GoogleTranslator
except Exception:
    GoogleTranslator = None

HEADERS = {"User-Agent": "Mozilla/5.0 (compatible; GameNewsBot/1.0)"}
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

CATEGORY_RULES = [
    ("tournament", ["tournament", "esports", "championship", "world cup", "league play", "vct", "msc", "m-series"]),
    ("map", ["new map", "map update", "battleground", "arena"]),
    ("character", ["new agent", "new hero", "new character", "new champion", "new brawler", "new card", "new operator", "playable"]),
    ("event", ["event", "festival", "celebration", "collaboration", "crossover", "limited-time", "limited time"]),
    ("coming-soon", ["coming soon", "announcing", "announced", "reveal", "teaser", "pre-register", "pre-order"]),
]


def classify(text):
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
    try:
        return GoogleTranslator(source="auto", target="ar").translate(text[:4500]) or text
    except Exception as exc:
        print(f"  translate failed: {exc}", file=sys.stderr)
        return text


class MetaParser(HTMLParser):
    def __init__(self):
        super().__init__()
        self.meta = {}

    def handle_starttag(self, tag, attrs):
        if tag != "meta":
            return
        a = dict(attrs)
        key = a.get("property") or a.get("name") or ""
        if key in ("og:description", "description", "og:image", "twitter:image") and a.get("content"):
            self.meta.setdefault(key, a["content"])


def fetch_official_page(url):
    """Follow the redirect to the official page; return (final_url, summary, image)."""
    try:
        resp = requests.get(url, headers=HEADERS, timeout=20, allow_redirects=True)
        final_url = resp.url
        parser = MetaParser()
        parser.feed(resp.text[:400000])
        summary = clean_text(parser.meta.get("og:description") or parser.meta.get("description") or "")
        image = parser.meta.get("og:image") or parser.meta.get("twitter:image") or ""
        if image.startswith("//"):
            image = "https:" + image
        return final_url, summary, image
    except Exception as exc:
        print(f"  page fetch failed: {exc}", file=sys.stderr)
        return url, "", ""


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
        # Google News titles end with " - Source Name"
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


def main():
    existing = load_existing()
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
            final_url, summary, image = fetch_official_page(item["link"])
            if final_url in seen_urls:
                continue
            story_id = slug + "-" + hashlib.sha1(final_url.encode()).hexdigest()[:12]
            summary_en = summary or item["title"]
            story = {
                "id": story_id,
                "gameSlug": slug,
                "category": classify(item["title"] + " " + summary_en),
                "titleEn": item["title"],
                "titleAr": translate_ar(item["title"]),
                "summaryEn": summary_en,
                "summaryAr": translate_ar(summary_en),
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
