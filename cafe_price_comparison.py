#!/usr/bin/env python3
"""
Cafe Price Comparison Tool
==========================
Finds breakfast/lunch cafes near a zip code and compares menu prices
for common items: pancakes, omelette, bacon & eggs, coffee, etc.

Usage:
    python cafe_price_comparison.py
    python cafe_price_comparison.py --zip 10001 --miles 5
    python cafe_price_comparison.py --demo   # run with sample data

Setup:
    pip install -r requirements.txt

Optional API Keys (set as environment variables or enter when prompted):
    YELP_API_KEY  - Free key from https://www.yelp.com/developers
                    Greatly improves cafe search results for US locations.
                    Without it, OpenStreetMap data is used as fallback.
"""

import os
import sys
import re
import math
import time
import json
import statistics
import argparse
from dataclasses import dataclass, field
from typing import Optional
from urllib.parse import urljoin

try:
    import requests
except ImportError:
    print("Error: 'requests' not installed. Run: pip install requests")
    sys.exit(1)

try:
    from bs4 import BeautifulSoup
    HAS_BS4 = True
except ImportError:
    HAS_BS4 = False
    print("Warning: 'beautifulsoup4' not installed. Menu scraping disabled.")
    print("         Run: pip install beautifulsoup4")

try:
    from tabulate import tabulate
    HAS_TABULATE = True
except ImportError:
    HAS_TABULATE = False
    print("Warning: 'tabulate' not installed. Output will be plain text.")
    print("         Run: pip install tabulate")


# ─────────────────────────────────────────────────────────────────────────────
# Menu item categories and keyword patterns used to classify menu items.
# Each key is the canonical display name; values are regex patterns tested
# against the lowercase menu item name.
# ─────────────────────────────────────────────────────────────────────────────
MENU_CATEGORIES = {
    "Pancakes":        [r"pancake", r"flapjack", r"hotcake", r"buttermilk cake"],
    "Omelette":        [r"omelet", r"omelette"],
    "Bacon & Eggs":    [r"bacon.*egg", r"egg.*bacon", r"bacon and egg", r"eggs with bacon"],
    "Side of Bacon":   [r"side.*bacon", r"bacon side", r"strip.*bacon", r"crispy bacon", r"^bacon$"],
    "Side of Sausage": [r"side.*sausage", r"sausage side", r"sausage link",
                        r"sausage patty", r"^sausage$", r"breakfast sausage"],
    "Coffee":          [r"^coffee$", r"drip coffee", r"house coffee",
                        r"brewed coffee", r"american.*coffee", r"black coffee"],
    "Cheeseburger":    [r"cheeseburger", r"cheese burger"],
    "Club Sandwich":   [r"club sandwich", r"\bclub\b"],
}

PRICE_RE = re.compile(r"\$\s*(\d{1,3}(?:\.\d{2})?)")

SCRAPE_HEADERS = {
    "User-Agent": (
        "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
        "AppleWebKit/537.36 (KHTML, like Gecko) "
        "Chrome/120.0.0.0 Safari/537.36"
    ),
    "Accept-Language": "en-US,en;q=0.9",
    "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
}


# ─────────────────────────────────────────────────────────────────────────────
# Data classes
# ─────────────────────────────────────────────────────────────────────────────

@dataclass
class MenuItem:
    name: str
    price: float
    cafe_name: str
    category: Optional[str] = None


@dataclass
class Cafe:
    name: str
    address: str
    distance_miles: float
    lat: float
    lon: float
    yelp_alias: Optional[str] = None
    website: Optional[str] = None
    menu_items: list = field(default_factory=list)


# ─────────────────────────────────────────────────────────────────────────────
# Geocoding – Nominatim (OpenStreetMap), free, no key required
# ─────────────────────────────────────────────────────────────────────────────

def geocode_zip(zip_code: str) -> tuple:
    """Convert a US zip code to (lat, lon) using Nominatim."""
    url = "https://nominatim.openstreetmap.org/search"
    params = {
        "postalcode": zip_code,
        "countrycodes": "us",
        "format": "json",
        "limit": 1,
    }
    resp = requests.get(url, params=params, headers={"User-Agent": "CafePriceComparison/1.0"},
                        timeout=15)
    resp.raise_for_status()
    results = resp.json()
    if not results:
        raise ValueError(f"Could not find zip code: {zip_code}")
    return float(results[0]["lat"]), float(results[0]["lon"])


# ─────────────────────────────────────────────────────────────────────────────
# Cafe search – Yelp Fusion API (recommended, free tier: 500 calls/day)
# ─────────────────────────────────────────────────────────────────────────────

def search_cafes_yelp(lat: float, lon: float, radius_miles: float,
                       api_key: str, max_results: int = 20) -> list:
    """Search Yelp for breakfast/brunch cafes within radius."""
    url = "https://api.yelp.com/v3/businesses/search"
    radius_meters = int(min(radius_miles * 1609.34, 40000))  # Yelp cap: 40 km
    params = {
        "latitude": lat,
        "longitude": lon,
        "radius": radius_meters,
        "categories": "breakfast_brunch,cafes,diners",
        "limit": min(max_results, 50),
        "sort_by": "distance",
    }
    resp = requests.get(url, params=params,
                        headers={"Authorization": f"Bearer {api_key}"}, timeout=15)
    resp.raise_for_status()
    data = resp.json()

    cafes = []
    for biz in data.get("businesses", []):
        loc = biz.get("location", {})
        address = ", ".join(loc.get("display_address", []))
        dist_miles = biz.get("distance", 0) / 1609.34
        coords = biz.get("coordinates", {})
        cafes.append(Cafe(
            name=biz["name"],
            address=address,
            distance_miles=round(dist_miles, 2),
            lat=coords.get("latitude", lat),
            lon=coords.get("longitude", lon),
            yelp_alias=biz.get("alias"),
            website=biz.get("url"),
        ))
    return cafes


# ─────────────────────────────────────────────────────────────────────────────
# Cafe search – Overpass / OpenStreetMap (fallback, no key required)
# ─────────────────────────────────────────────────────────────────────────────

def _haversine(lat1: float, lon1: float, lat2: float, lon2: float) -> float:
    """Return distance in miles between two lat/lon points."""
    R = 3958.8
    dlat = math.radians(lat2 - lat1)
    dlon = math.radians(lon2 - lon1)
    a = (math.sin(dlat / 2) ** 2
         + math.cos(math.radians(lat1)) * math.cos(math.radians(lat2))
         * math.sin(dlon / 2) ** 2)
    return R * 2 * math.asin(math.sqrt(a))


def search_cafes_overpass(lat: float, lon: float, radius_miles: float) -> list:
    """Use Overpass API to find cafes – no API key required."""
    radius_m = int(radius_miles * 1609.34)
    # Bounding box approximation (degrees)
    dlat = radius_miles / 69.0
    dlon = radius_miles / (69.0 * math.cos(math.radians(lat)))
    bbox = f"{lat - dlat},{lon - dlon},{lat + dlat},{lon + dlon}"

    query = f"""
[out:json][timeout:30];
(
  node["amenity"~"cafe|restaurant|diner"]["cuisine"~"breakfast|brunch|american",i]({bbox});
  node["amenity"="cafe"]({bbox});
  node["amenity"="restaurant"]["breakfast"="yes"]({bbox});
);
out body;
"""
    resp = requests.post(
        "https://overpass-api.de/api/interpreter",
        data={"data": query},
        timeout=30,
    )
    resp.raise_for_status()

    cafes = []
    seen = set()
    for el in resp.json().get("elements", []):
        tags = el.get("tags", {})
        name = tags.get("name")
        if not name or name in seen:
            continue
        seen.add(name)
        clat, clon = el.get("lat", lat), el.get("lon", lon)
        dist = _haversine(lat, lon, clat, clon)
        if dist > radius_miles:
            continue
        addr = " ".join(filter(None, [
            tags.get("addr:housenumber", ""),
            tags.get("addr:street", ""),
            tags.get("addr:city", ""),
            tags.get("addr:state", ""),
        ])) or "Address unavailable"
        cafes.append(Cafe(
            name=name,
            address=addr,
            distance_miles=round(dist, 2),
            lat=clat,
            lon=clon,
            website=tags.get("website") or tags.get("contact:website"),
        ))

    cafes.sort(key=lambda c: c.distance_miles)
    return cafes


# ─────────────────────────────────────────────────────────────────────────────
# Menu scraping helpers
# ─────────────────────────────────────────────────────────────────────────────

def _extract_price(text: str) -> Optional[float]:
    m = PRICE_RE.search(text)
    return float(m.group(1)) if m else None


def _categorize(item_name: str) -> Optional[str]:
    lower = item_name.lower()
    for category, patterns in MENU_CATEGORIES.items():
        for pat in patterns:
            if re.search(pat, lower):
                return category
    return None


def _parse_jsonld_menu(soup) -> list:
    """Extract menu items from JSON-LD structured data embedded in a page."""
    items = []
    for script in soup.find_all("script", type="application/ld+json"):
        try:
            data = json.loads(script.string or "")
        except (json.JSONDecodeError, TypeError):
            continue
        nodes = data if isinstance(data, list) else [data]
        for node in nodes:
            # Handle hasMenu → hasMenuSection → hasMenuItem
            menu = node.get("hasMenu") or node if node.get("@type") == "Menu" else None
            if menu:
                for section in menu.get("hasMenuSection", []):
                    for item in section.get("hasMenuItem", []):
                        name = item.get("name", "")
                        offer = item.get("offers", {})
                        price_raw = offer.get("price")
                        if name and price_raw is not None:
                            try:
                                items.append({"name": name, "price": float(price_raw)})
                            except (ValueError, TypeError):
                                pass
    return items


def scrape_yelp_menu(yelp_alias: str) -> list:
    """Scrape menu items from Yelp's public menu page."""
    if not HAS_BS4:
        return []
    url = f"https://www.yelp.com/menu/{yelp_alias}"
    try:
        resp = requests.get(url, headers=SCRAPE_HEADERS, timeout=15)
        if resp.status_code != 200:
            return []
        soup = BeautifulSoup(resp.text, "html.parser")
        items = _parse_jsonld_menu(soup)
        if items:
            return items

        # Yelp HTML fallback: look for menu-item sections
        for div in soup.find_all("div", class_=re.compile(r"menu-item", re.I)):
            name_el = div.find(class_=re.compile(r"menu-item-name|itemName", re.I))
            price_el = div.find(class_=re.compile(r"menu-item-price|itemPrice", re.I))
            if name_el:
                name = name_el.get_text(strip=True)
                price = _extract_price(price_el.get_text() if price_el else "")
                if price:
                    items.append({"name": name, "price": price})
        return items
    except Exception:
        return []


def scrape_generic_menu(base_url: str) -> list:
    """
    Attempt to extract menu items from a restaurant's own website.
    Strategy:
      1. Check JSON-LD structured data on the homepage.
      2. Follow a 'menu' link if found.
      3. Heuristic line-by-line scan for 'name … $price' patterns.
    """
    if not HAS_BS4 or not base_url:
        return []

    def _fetch_and_parse(url: str):
        try:
            r = requests.get(url, headers=SCRAPE_HEADERS, timeout=15, allow_redirects=True)
            if r.status_code == 200:
                return BeautifulSoup(r.text, "html.parser")
        except Exception:
            pass
        return None

    soup = _fetch_and_parse(base_url)
    if not soup:
        return []

    # 1. JSON-LD
    items = _parse_jsonld_menu(soup)
    if items:
        return items

    # 2. Follow a menu link
    menu_url = None
    for a in soup.find_all("a", href=True):
        href_lower = a["href"].lower()
        text_lower = a.get_text(strip=True).lower()
        if ("menu" in href_lower or "menu" in text_lower) and href_lower not in ("#", ""):
            candidate = a["href"]
            if not candidate.startswith("http"):
                candidate = urljoin(base_url, candidate)
            if candidate != base_url:
                menu_url = candidate
                break

    if menu_url:
        menu_soup = _fetch_and_parse(menu_url)
        if menu_soup:
            items = _parse_jsonld_menu(menu_soup)
            if items:
                return items
            soup = menu_soup  # use menu page for heuristic scan below

    # 3. Heuristic: scan text lines for name / price pairs
    lines = [l.strip() for l in soup.get_text(separator="\n").split("\n") if l.strip()]
    prev = ""
    for line in lines:
        price = _extract_price(line)
        if price:
            # Case A: previous line is the item name
            if prev and 2 < len(prev) < 80 and not _extract_price(prev):
                items.append({"name": prev, "price": price})
            # Case B: price is inline ("Pancakes .......... $10.99")
            else:
                name = PRICE_RE.sub("", line).strip(" .–—|")
                if name and 2 < len(name) < 80:
                    items.append({"name": name, "price": price})
        prev = line

    # Deduplicate and cap
    seen, deduped = set(), []
    for it in items:
        key = (it["name"].lower(), it["price"])
        if key not in seen:
            seen.add(key)
            deduped.append(it)
    return deduped[:150]


# ─────────────────────────────────────────────────────────────────────────────
# Price analysis
# ─────────────────────────────────────────────────────────────────────────────

def analyze_prices(cafes: list) -> dict:
    """Group all found menu items by category across all cafes."""
    by_category = {cat: [] for cat in MENU_CATEGORIES}
    for cafe in cafes:
        for item in cafe.menu_items:
            if item.category and item.category in by_category:
                by_category[item.category].append({
                    "cafe": cafe.name,
                    "item": item.name,
                    "price": item.price,
                })
    return by_category


# ─────────────────────────────────────────────────────────────────────────────
# Output formatting
# ─────────────────────────────────────────────────────────────────────────────

def _tabulate(rows, headers, tablefmt="rounded_outline"):
    if HAS_TABULATE:
        return tabulate(rows, headers=headers, tablefmt=tablefmt)
    # Plain-text fallback
    col_widths = [max(len(str(r[i])) for r in ([headers] + rows)) for i in range(len(headers))]
    sep = "  ".join("-" * w for w in col_widths)
    header_line = "  ".join(str(h).ljust(col_widths[i]) for i, h in enumerate(headers))
    lines = [header_line, sep]
    for row in rows:
        lines.append("  ".join(str(v).ljust(col_widths[i]) for i, v in enumerate(row)))
    return "\n".join(lines)


def print_results(by_category: dict, cafes: list, zip_code: str, radius: float):
    total_cafes_with_data = sum(1 for c in cafes if c.menu_items)

    print(f"\n{'━'*62}")
    print(f"  PRICE COMPARISON  |  Zip: {zip_code}  |  Radius: {radius} mi")
    print(f"  Cafes searched: {len(cafes)}  |  Cafes with menu data: {total_cafes_with_data}")
    print(f"{'━'*62}")

    # Summary table
    summary_rows = []
    for category, entries in by_category.items():
        if not entries:
            summary_rows.append([category, "—", "—", "—", 0])
        else:
            prices = [e["price"] for e in entries]
            summary_rows.append([
                category,
                f"${min(prices):.2f}",
                f"${max(prices):.2f}",
                f"${statistics.mean(prices):.2f}",
                f"${statistics.median(prices):.2f}" if len(prices) > 1 else "—",
                len(entries),
            ])

    print("\nSUMMARY — Min / Max / Avg / Median across all cafes:\n")
    print(_tabulate(
        summary_rows,
        headers=["Menu Item", "Min", "Max", "Avg", "Median", "# Found"],
    ))

    # Detail table
    detail_rows = []
    for category, entries in by_category.items():
        for e in sorted(entries, key=lambda x: x["price"]):
            detail_rows.append([category, e["cafe"][:40], e["item"][:45], f"${e['price']:.2f}"])

    if detail_rows:
        print(f"\n{'━'*62}")
        print("DETAILED PRICE LIST (sorted by price within each category):\n")
        print(_tabulate(detail_rows, headers=["Category", "Cafe", "Menu Item", "Price"]))

    # Best deals
    print(f"\n{'━'*62}")
    print("BEST DEALS — Lowest price found per item:\n")
    for category, entries in by_category.items():
        if entries:
            best = min(entries, key=lambda x: x["price"])
            print(f"  {category:<22} ${best['price']:.2f}  →  {best['cafe']}")

    # Cafe list
    print(f"\n{'━'*62}")
    print("CAFES SEARCHED:\n")
    cafe_rows = [
        [i, c.name[:40], f"{c.distance_miles:.1f} mi",
         c.address[:45], len(c.menu_items)]
        for i, c in enumerate(cafes, 1)
    ]
    print(_tabulate(cafe_rows, headers=["#", "Name", "Distance", "Address", "Items Found"]))
    print()


# ─────────────────────────────────────────────────────────────────────────────
# Demo mode
# ─────────────────────────────────────────────────────────────────────────────

def run_demo():
    """Show a demo with hardcoded sample data so you can see the output format."""
    print("Running in DEMO mode with sample data (zip 10001, 5 miles).\n")

    SAMPLE = {
        "Morning Star Diner": {
            "Pancakes": 10.99, "Omelette": 12.50, "Coffee": 2.99,
            "Bacon & Eggs": 11.50, "Club Sandwich": 13.99,
        },
        "The Cozy Cup Cafe": {
            "Pancakes": 9.99, "Coffee": 3.50, "Side of Bacon": 4.50,
            "Cheeseburger": 14.99,
        },
        "Sunrise Kitchen": {
            "Pancakes": 12.00, "Omelette": 13.00, "Coffee": 2.50,
            "Bacon & Eggs": 12.00, "Club Sandwich": 14.50, "Side of Sausage": 4.99,
        },
        "The Griddle House": {
            "Pancakes": 8.99, "Omelette": 11.00, "Side of Bacon": 3.99,
            "Side of Sausage": 3.99, "Coffee": 2.00, "Cheeseburger": 12.99,
        },
        "Maple Street Breakfast": {
            "Omelette": 14.00, "Bacon & Eggs": 13.50, "Club Sandwich": 15.99,
            "Coffee": 3.25, "Cheeseburger": 16.00,
        },
    }

    by_category = {cat: [] for cat in MENU_CATEGORIES}
    cafes = []
    for i, (cafe_name, menu) in enumerate(SAMPLE.items()):
        cafe = Cafe(name=cafe_name, address=f"{i+100} Main St, New York, NY",
                    distance_miles=round(0.5 + i * 0.8, 1), lat=40.75, lon=-73.99)
        for cat, price in menu.items():
            item = MenuItem(name=cat, price=price, cafe_name=cafe_name, category=cat)
            cafe.menu_items.append(item)
            if cat in by_category:
                by_category[cat].append({"cafe": cafe_name, "item": cat, "price": price})
        cafes.append(cafe)

    print_results(by_category, cafes, zip_code="10001", radius=5.0)


# ─────────────────────────────────────────────────────────────────────────────
# Main
# ─────────────────────────────────────────────────────────────────────────────

def main():
    parser = argparse.ArgumentParser(
        description="Compare breakfast/lunch cafe menu prices near a US zip code.",
        formatter_class=argparse.RawDescriptionHelpFormatter,
        epilog=__doc__,
    )
    parser.add_argument("--zip",       help="US zip code (5 digits)")
    parser.add_argument("--miles",     type=float, help="Search radius in miles")
    parser.add_argument("--yelp-key",  help="Yelp Fusion API key (or set YELP_API_KEY env var)")
    parser.add_argument("--max-cafes", type=int, default=15,
                        help="Max cafes to check menus for (default: 15)")
    parser.add_argument("--demo",      action="store_true",
                        help="Run with built-in sample data (no API key required)")
    args = parser.parse_args()

    print("\n╔══════════════════════════════════════════════╗")
    print("║       Cafe Price Comparison Tool             ║")
    print("╚══════════════════════════════════════════════╝")

    if args.demo:
        run_demo()
        return

    # ── Collect inputs ────────────────────────────────────────────────────────
    zip_code = args.zip
    if not zip_code:
        zip_code = input("\nEnter zip code: ").strip()
    if not re.match(r"^\d{5}$", zip_code):
        print("Error: Please enter a valid 5-digit US zip code.")
        sys.exit(1)

    radius = args.miles
    if not radius:
        try:
            radius = float(input("Enter search radius in miles (e.g. 5): ").strip())
        except ValueError:
            print("Error: Invalid radius.")
            sys.exit(1)
    if radius <= 0 or radius > 100:
        print("Error: Radius must be between 1 and 100 miles.")
        sys.exit(1)

    yelp_key = (
        args.yelp_key
        or os.environ.get("YELP_API_KEY")
        or input(
            "\nEnter Yelp API key for better results (press Enter to skip and use "
            "OpenStreetMap): "
        ).strip()
        or None
    )
    if not yelp_key:
        print("  No Yelp key provided — using OpenStreetMap data (results may vary).")

    # ── Step 1: Geocode ───────────────────────────────────────────────────────
    print(f"\n[1/4] Geocoding zip code {zip_code}...")
    try:
        lat, lon = geocode_zip(zip_code)
        print(f"      Coordinates: {lat:.4f}°N, {lon:.4f}°W")
    except Exception as e:
        print(f"      Error: {e}")
        sys.exit(1)

    # ── Step 2: Find cafes ────────────────────────────────────────────────────
    print(f"\n[2/4] Searching for breakfast/lunch cafes within {radius} miles...")
    cafes = []

    if yelp_key:
        try:
            cafes = search_cafes_yelp(lat, lon, radius, yelp_key,
                                       max_results=args.max_cafes)
            print(f"      Found {len(cafes)} cafes via Yelp")
        except Exception as e:
            print(f"      Yelp search failed ({e}) — falling back to OpenStreetMap...")

    if not cafes:
        try:
            cafes = search_cafes_overpass(lat, lon, radius)
            print(f"      Found {len(cafes)} cafes via OpenStreetMap")
        except Exception as e:
            print(f"      Error searching OpenStreetMap: {e}")
            sys.exit(1)

    if not cafes:
        print("      No cafes found. Try a larger radius.")
        sys.exit(0)

    cafes = cafes[:args.max_cafes]
    print(f"\n  {'#':<3} {'Name':<38} {'Distance':>10}")
    print(f"  {'─'*3} {'─'*38} {'─'*10}")
    for i, c in enumerate(cafes, 1):
        print(f"  {i:<3} {c.name:<38} {c.distance_miles:>8.1f} mi")

    # ── Step 3: Fetch menus ───────────────────────────────────────────────────
    print(f"\n[3/4] Fetching menus for {len(cafes)} cafes (this may take a minute)...")
    print(f"  {'Cafe':<40} {'Items found':>12}")
    print(f"  {'─'*40} {'─'*12}")

    for cafe in cafes:
        raw_items = []

        # Try Yelp menu page first (richest source)
        if cafe.yelp_alias:
            raw_items = scrape_yelp_menu(cafe.yelp_alias)
            time.sleep(1.5)  # rate-limit scraping

        # Try the cafe's own website
        if not raw_items and cafe.website:
            raw_items = scrape_generic_menu(cafe.website)
            time.sleep(0.5)

        for raw in raw_items:
            cafe.menu_items.append(MenuItem(
                name=raw["name"],
                price=raw["price"],
                cafe_name=cafe.name,
                category=_categorize(raw["name"]),
            ))

        matched = sum(1 for it in cafe.menu_items if it.category)
        status = f"{len(cafe.menu_items)} ({matched} matched)" if cafe.menu_items else "no data"
        print(f"  {cafe.name[:40]:<40} {status:>12}")

    # ── Step 4: Analyze and display ───────────────────────────────────────────
    print(f"\n[4/4] Analyzing prices...")
    by_category = analyze_prices(cafes)
    total_matched = sum(len(v) for v in by_category.values())

    if total_matched == 0:
        print(
            "\n  No price data was found for the tracked menu items.\n"
            "\n  Common reasons:\n"
            "  • Restaurants in this area don't publish online menus\n"
            "  • Menu pages use JavaScript rendering (not accessible to scraper)\n"
            "  • OpenStreetMap data is sparse for this location\n"
            "\n  Suggestions:\n"
            "  • Add a YELP_API_KEY for richer cafe data\n"
            "  • Try a larger radius\n"
            "  • Run with --demo to see sample output"
        )
        sys.exit(0)

    print_results(by_category, cafes, zip_code=zip_code, radius=radius)


if __name__ == "__main__":
    main()
