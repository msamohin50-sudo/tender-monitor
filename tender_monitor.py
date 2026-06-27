#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Монитор закупок на поддоны/паллеты (zakupki.gov.ru / ЕИС) -> Telegram.

Что делает:
  - ищет новые закупки по ключевым словам и кодам ОКПД2 (44-ФЗ и 223-ФЗ);
  - фильтрует по цене (НМЦК), региону, возрасту публикации;
  - присылает красивые карточки в Telegram;
  - запоминает отправленное в seen.json, чтобы не дублировать;
  - при ПЕРВОМ запуске не спамит историей, а просто запоминает текущие закупки.

Запускается по расписанию на GitHub Actions. Сервер не нужен.

------------------------------------------------------------------------
ВСЁ, ЧТО НУЖНО МЕНЯТЬ, НАХОДИТСЯ В БЛОКЕ «НАСТРОЙКИ» НИЖЕ.
------------------------------------------------------------------------
"""
import os
import re
import json
import time
import html
import random
from datetime import datetime, timezone, timedelta
from email.utils import parsedate_to_datetime

import requests
import xml.etree.ElementTree as ET


# ============================== НАСТРОЙКИ ==============================

# Ключевые слова. Поиск идёт с учётом морфологии (склонения/числа),
# так что «поддон» найдёт и «поддоны», и «поддонов» и т.п.
KEYWORDS = [
    "поддоны",
    "паллеты",
    "паллет деревянный",
    "поддон деревянный",
    "тара деревянная",
    "европоддон",
    "евротара",
    "ящик деревянный",
    "обрешетка деревянная",
    "поддон пластиковый",
]

# Коды ОКПД2 — ищутся как ТЕКСТ в карточке закупки (это надёжно работает
# через обычный поиск; серверный фильтр okpd2Ids требует внутренних ID ЕИС,
# а не самих кодов, поэтому здесь именно текстовый поиск по коду).
OKPD2_CODES = [
    "16.24.13",   # поддоны, паллеты и прочие погрузочные щиты деревянные
    "16.24.12",   # бочки и аналогичные изделия из дерева
    "16.24.11",   # ящики, коробки, клети, барабаны деревянные
]

# -- Фильтр по цене (НМЦК), в рублях. 0 = без ограничения. --
MIN_PRICE = 0          # например 100000 — не показывать дешевле 100 тыс. ₽
MAX_PRICE = 0          # например 5000000 — не показывать дороже 5 млн ₽

# -- Фильтр по региону (клиентский, по тексту карточки). --
# Список подстрок названий регионов. Пусто = все регионы.
# Примеры: ["Москва", "Московская"]  или  ["Татарстан", "Башкортостан"]
REGION_NAMES = []
# Строгий режим: если True — закупки, где регион распознан, но НЕ совпал,
# и закупки без распознанного региона будут отброшены.
# Если False (рекомендуется) — отбрасываются только те, где регион
# распознан и не совпал; закупки без региона проходят.
REGION_STRICT = False

# -- Серверный фильтр по региону (продвинутый, необязательный). --
# Если хотите фильтровать регион на стороне ЕИС: на сайте zakupki.gov.ru
# в расширенном поиске выберите нужные регионы и скопируйте из адресной
# строки значение параметра regions=... сюда (например "5277335,5277369").
# Пусто = не использовать.
REGIONS_IDS = ""

# -- Прочие фильтры --
MAX_AGE_DAYS = 14      # показывать только закупки не старше N дней (0 = выкл.)
LAW_44 = True          # искать по 44-ФЗ
LAW_223 = True         # искать по 223-ФЗ

# -- Поведение --
MAX_PER_RUN = 25       # максимум сообщений за один запуск (анти-спам)
SEED_ON_FIRST_RUN = True   # при первом запуске только запомнить, не слать
ALERT_ON_FAILURE = True    # прислать в Telegram предупреждение, если источник
                           # недоступен при ВСЕХ запросах

# ======================================================================

TG_TOKEN = os.environ.get("TG_TOKEN", "")
TG_CHAT = os.environ.get("TG_CHAT", "")
SEEN_FILE = "seen.json"

RSS_URL = "https://zakupki.gov.ru/epz/order/extendedsearch/rss.html"
HTML_URL = "https://zakupki.gov.ru/epz/order/extendedsearch/results.html"

# Базовые параметры поиска. af/ca — этапы «подача заявок» и «работа комиссии».
COMMON_PARAMS = {
    "morphology": "on",
    "pageNumber": "1",
    "sortDirection": "false",
    "recordsPerPage": "_50",
    "sortBy": "UPDATE_DATE",
    "af": "on",
    "ca": "on",
    "pc": "off",
    "pa": "off",
}

USER_AGENTS = [
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
    "(KHTML, like Gecko) Chrome/126.0.0.0 Safari/537.36",
    "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/605.1.15 "
    "(KHTML, like Gecko) Version/17.4 Safari/605.1.15",
    "Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 "
    "(KHTML, like Gecko) Chrome/125.0.0.0 Safari/537.36",
]


def log(*a):
    print(*a, flush=True)


# ------------------------------- seen.json -------------------------------

def load_seen():
    """(множество ключей, был_ли_файл). Второй флаг отличает ПЕРВЫЙ запуск."""
    if not os.path.exists(SEEN_FILE):
        return set(), False
    try:
        with open(SEEN_FILE, encoding="utf-8") as f:
            return set(json.load(f)), True
    except Exception as e:
        log("seen.json read error:", e)
        return set(), True


def save_seen(seen):
    items = sorted(seen)
    if len(items) > 5000:
        items = items[-5000:]
    with open(SEEN_FILE, "w", encoding="utf-8") as f:
        json.dump(items, f, ensure_ascii=False, indent=0)


# -------------------------------- Сеть -----------------------------------

def _headers():
    return {
        "User-Agent": random.choice(USER_AGENTS),
        "Accept": "application/rss+xml, application/xml, text/html;q=0.9, */*;q=0.8",
        "Accept-Language": "ru-RU,ru;q=0.9,en;q=0.8",
        "Connection": "keep-alive",
    }


def _looks_blocked(text):
    if not text:
        return True
    low = text[:4000].lower()
    markers = ("captcha", "проверка браузера", "доступ ограничен",
               "request blocked", "are you a robot", "ddos-guard")
    return any(m in low for m in markers)


def fetch(url, params):
    """GET с ретраями и экспоненциальной задержкой. Возвращает текст или Ноне."""
    p = dict(COMMON_PARAMS)
    p.update(params)
    last = None
    for attempt in range(4):
        try:
            r = requests.get(url, params=p, headers=_headers(), timeout=45)
            last = r.status_code
            if r.status_code == 200 and r.text and not _looks_blocked(r.text):
                return r.text
            log("  ответ не годен (статус=%s, len=%s), попытка %d/4" % (
                r.status_code, len(r.text) if r.text else 0, attempt + 1))
        except Exception as e:
            log("  сетевая ошибка: %s (попытка %d/4)" % (e, attempt + 1))
        time.sleep(2 ** attempt + random.uniform(0, 1.5))
    log("  не удалось получить данные (последний статус: %s)" % last)
    return None


# -------------------------------- Парсинг ---------------------------------

# число-сумма: цифры с пробелами-разделителями тысяч (вкл. неразрывные)
_NUM = r"\d[\d.  \s]*\d|\d"
PRICE_RE = re.compile(
    r"(" + _NUM + r")(?:[.,]\d{1,2})?\s*(?:rub�₽|RUB)", re.IGNORECASE)
PRICE_LABEL_RE = re.compile(
    r"(?:начальн\w*\s+цен\w*[^:：]*|цена\s+контракта|нмцк)\s*[:：]\s*("
    + _NUM + r")", re.IGNORECASE)
REGNUM_RE = re.compile(r"(\d{11,})")

_STOP_LABELS = [
    "Заказчик", "Наименование заказчика", "Организация",
    "Место нахождения", "Место поставки", "Регион", "Субъект РФ",
    "Начальная цена контракта", "Начальная цена", "Цена контракта", "НМЦК",
    "Окончание подачи заявок", "Дата окончания подачи", "Окончание срока",
    "Размещено", "Обновлено", "Опубликовано", "Способ определения",
]
_STOP_ALT = "|".join(re.escape(s) for s in _STOP_LABELS)
_BOUNDARY = (r"(?=\s*(?:" + _STOP_ALT + r")\s*[:：]"
             r"|\s*\d{2,3}\s*-?\s*ФЗ|$)")


def _to_float_price(s):
    if not s:
        return None
    for ch in (" ", " ", " ", " "):
        s = s.replace(ch, "")
    s = s.replace(",", ".")
    if s.count(".") > 1:                       # несколько точек = разделители тысяч
        head, _, tail = s.rpartition(".")
        s = head.replace(".", "") + "." + tail
    elif s.count(".") == 1:
        head, _, tail = s.partition(".")
        if len(tail) == 3:                     # «1.250» = тысяча, не дробь
            s = head + tail
    try:
        return float(s)
    except Exception:
        return None


def _extract_field(text, *labels):
    """Значение поля по подписи; останавливается перед следующей подписью,
    маркером закона (44-ФЗ/223-ФЗ) или концом строки."""
    for lab in labels:
        m = re.search(re.escape(lab) + r"\s*[:：]\s*(.+?)" + _BOUNDARY,
                      text, re.IGNORECASE | re.DOTALL)
        if m and m.group(1).strip(" .;,\n\t"):
            return m.group(1).strip(" .;,\n\t")
    return ""


def _extract_price(title, desc):
    m = PRICE_LABEL_RE.search(desc) or PRICE_LABEL_RE.search(title)
    if not m:
        m = PRICE_RE.search(desc) or PRICE_RE.search(title)
    return _to_float_price(m.group(1)) if m else None


def _parse_pubdate(s):
    if not s:
        return None
    try:
        dt = parsedate_to_datetime(s)
        if dt.tzinfo is None:
            dt = dt.replace(tzinfo=timezone.utc)
        return dt
    except Exception:
        return None


def parse_rss(xml_text):
    out = []
    try:
        root = ET.fromstring(xml_text)
    except Exception as e:
        log("  xml parse error:", e)
        return out
    for it in root.iter("item"):
        def g(tag):
            el = it.find(tag)
            return (el.text or "").strip() if el is not None else ""
        link = g("link")
        guid = g("guid") or link
        desc = re.sub("<[^>]+>", " ", g("description"))
        desc = re.sub(r"[ \t\r\f]+", " ", html.unescape(desc)).strip()
        out.append(_build_item(guid, g("title"), link, desc, g("pubDate")))
    return out


def parse_html(html_text):
    """Запасной разбор HTML-страницы results.html, если RSS не отдался."""
    out = []
    blocks = re.findall(
        r'href="(/epz/order/notice/[^"]*?regNumber=(\d+)[^"]*)"', html_text)
    seen_local = set()
    for href, regnum in blocks:
        if regnum in seen_local:
            continue
        seen_local.add(regnum)
        link = "https://zakupki.gov.ru" + html.unescape(href)
        out.append(_build_item(regnum, "", link, "", ""))
    return out


def _build_item(guid, title, link, desc, pubdate):
    regnum = ""
    m = REGNUM_RE.search(guid) or REGNUM_RE.search(link)
    if m:
        regnum = m.group(1)
    key = regnum or guid or link

    blob = title + "\n" + desc
    price = _extract_price(title, desc)
    customer = _extract_field(desc, "Заказчик", "Наименование заказчика",
                              "Организация")
    region = _extract_field(desc, "Место нахождения", "Место поставки",
                            "Субъект РФ", "Регион")
    end_date = _extract_field(desc, "Окончание подачи заявок",
                              "Дата окончания подачи", "Окончание срока")

    law = ""
    if "223" in blob:
        law = "223-ФЗ"
    elif "44" in blob:
        law = "44-ФЗ"

    return {
        "key": str(key), "regnum": regnum,
        "title": title.strip(), "link": link.strip(), "desc": desc.strip(),
        "price": price, "customer": customer, "region": region,
        "end_date": end_date, "law": law,
        "pubdate": pubdate, "pubdt": _parse_pubdate(pubdate),
    }


# ------------------------------- Запросы ---------------------------------

def build_queries():
    law = {}
    if LAW_44:
        law["fz44"] = "on"
    if LAW_223:
        law["fz223"] = "on"

    extra = {}
    if MIN_PRICE > 0:
        extra["priceFromGeneral"] = str(int(MIN_PRICE))
    if MAX_PRICE > 0:
        extra["priceToGeneral"] = str(int(MAX_PRICE))
    if REGIONS_IDS.strip():
        extra["regions"] = REGIONS_IDS.strip()
    if MAX_AGE_DAYS > 0:
        extra["publishDateFrom"] = (
            datetime.now() - timedelta(days=MAX_AGE_DAYS)).strftime("%d.%m.%Y")
        extra["publishDateTo"] = datetime.now().strftime("%d.%m.%Y")

    queries = []
    for term in list(KEYWORDS) + list(OKPD2_CODES):
        q = {"searchString": term}
        q.update(law)
        q.update(extra)
        queries.append((term, q))
    return queries


# ------------------------------- Фильтры ---------------------------------

def passes_filters(it):
    if it["price"] is not None:
        if MIN_PRICE > 0 and it["price"] < MIN_PRICE:
            return False
        if MAX_PRICE > 0 and it["price"] > MAX_PRICE:
            return False
    if REGION_NAMES:
        hay = ("%s %s %s" % (it["region"], it["customer"], it["desc"])).lower()
        hit = any(rn.lower() in hay for rn in REGION_NAMES)
        if not hit:
            if REGION_STRICT or it["region"]:
                return False
    if MAX_AGE_DAYS > 0 and it["pubdt"]:
        if datetime.now(timezone.utc) - it["pubdt"] > timedelta(days=MAX_AGE_DAYS + 1):
            return False
    return True


# ------------------------------- Telegram --------------------------------

def fmt_price(p):
    if p is None:
        return ""
    return "{:,.0f}".format(p).replace(",", " ") + " ₽"


def tg_send(text, buttons=None):
    if not TG_TOKEN or not TG_CHAT:
        log("НЕТ TG_TOKEN/TG_CHAT — печатаю вместо отправки:\n", text[:400])
        return False
    url = "https://api.telegram.org/bot%s/sendMessage" % TG_TOKEN
    data = {"chat_id": TG_CHAT, "text": text, "parse_mode": "HTML",
            "disable_web_page_preview": True}
    if buttons:
        data["reply_markup"] = json.dumps({"inline_keyboard": buttons})
    try:
        r = requests.post(url, data=data, timeout=30)
        if r.status_code != 200:
            log("TG error:", r.status_code, r.text[:200])
        return r.status_code == 200
    except Exception as e:
        log("TG exception:", e)
        return False


def fmt_card(it):
    t = html.escape(it["title"] or "Закупка")[:300]
    lines = ["🪵 <b>Новая закупка</b>", "", "<b>%s</b>" % t]
    if it["price"] is not None:
        lines.append("💰 НМЦК: <b>%s</b>" % fmt_price(it["price"]))
    if it["customer"]:
        lines.append("🏢 %s" % html.escape(it["customer"])[:200])
    if it["region"]:
        lines.append("📍 %s" % html.escape(it["region"])[:120])
    if it["end_date"]:
        lines.append("⏳ Подача до: %s" % html.escape(it["end_date"])[:60])
    meta = []
    if it["law"]:
        meta.append(it["law"])
    if it["regnum"]:
        meta.append("№ %s" % it["regnum"])
    if it["pubdate"]:
        meta.append(html.escape(it["pubdate"]))
    if meta:
        lines.append("")
        lines.append("🗓 " + " · ".join(meta))
    text = "\n".join(lines)
    buttons = [[{"text": "🔗 Открыть закупку", "url": it["link"]}]] if it["link"] else None
    return text, buttons


# -------------------------------- main -----------------------------------

def main():
    seen, had_file = load_seen()
    first_run = not had_file
    if first_run:
        log("⚙️  ПЕРВЫЙ запуск (seen.json отсутствует).")

    queries = build_queries()
    log("Запросов к ЕИС: %d" % len(queries))

    found = {}
    ok_count = 0
    for term, q in queries:
        log("→ ищу: «%s»" % term)
        text = fetch(RSS_URL, q)
        items = parse_rss(text) if text else []
        if not text:
            log("  RSS не получен — пробую HTML results.html")
            html_text = fetch(HTML_URL, q)
            if html_text:
                items = parse_html(html_text)
                text = html_text
        if text:
            ok_count += 1
        log("  получено карточек: %d" % len(items))
        for it in items:
            if it["key"] and it["key"] not in seen and it["key"] not in found:
                found[it["key"]] = it
        time.sleep(1.5 + random.uniform(0, 1))

    if ok_count == 0:
        log("❌ Источник недоступен по всем запросам (блокировка/сеть).")
        if ALERT_ON_FAILURE and not first_run:
            tg_send("⚠️ <b>Монитор закупок</b>: не удалось получить данные с "
                    "zakupki.gov.ru (возможна временная блокировка). "
                    "Повторю при следующем запуске.")
        return

    candidates = [it for it in found.values() if passes_filters(it)]
    candidates.sort(
        key=lambda x: x["pubdt"] or datetime.min.replace(tzinfo=timezone.utc),
        reverse=True)
    log("Новых после фильтров: %d (всего найдено: %d)" % (len(candidates), len(found)))

    if first_run and SEED_ON_FIRST_RUN:
        for it in found.values():
            seen.add(it["key"])
        save_seen(seen)
        log("✅ Первый запуск: запомнил %d закупок, ничего не отправил. "
            "Со следующего запуска — только новые." % len(seen))
        return

    sent = 0
    for it in candidates[:MAX_PER_RUN]:
        text, buttons = fmt_card(it)
        if tg_send(text, buttons):
            sent += 1
        seen.add(it["key"])
        time.sleep(1)

    for it in found.values():
        seen.add(it["key"])
    save_seen(seen)
    log("✅ Отправлено: %d. Всего в памяти: %d" % (sent, len(seen)))


if __name__ == "__main__":
    main()
