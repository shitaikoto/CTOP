#!/usr/bin/env python3
"""클래시 로얄 2대2 전투 수집기: 공식 API 전투 기록 -> data.json (표준 라이브러리만 사용)"""
import gzip, hashlib, heapq, json, os, re, sys, time, urllib.error, urllib.parse, urllib.request
from collections import Counter
from datetime import datetime, timezone
from html.parser import HTMLParser
from itertools import product

WINDOW_DAYS = 7
THRESHOLDS = (1, 50, 100, 300, 500, 1000)   # 화면의 최소 판수 선택지 (index.html 과 같아야 함)
VIEW = 100                # 덱·조합 탭이 한 화면에 보여주는 개수
WIKI = "https://clashroyale.fandom.com/api.php"
MAX_BATTLES = 150_000
MAX_PLAYERS = 20_000
SKIP_MODES = re.compile(r"draft|touchdown|chaos|capture|heist|mirror|rage|triple|double|"
                        r"infinite|sudden|7x|ramp|boat|event|challenge", re.I)

KO = dict(s.split("=") for s in """
little-prince=리틀 프린스|golden-knight=골드 나이트|skeleton-king=해골 킹|mighty-miner=능력자 광부|archer-queen=아처 퀸
goblinstein=고블린슈타인|monk=수도자|boss-bandit=대장 도둑|barbarian-king=바바리안 킹|the-log=통나무|miner=광부
princess=프린세스|ice-wizard=얼음 마법사|royal-ghost=로얄 고스트|bandit=도둑|fisherman=낚시꾼|electro-wizard=일렉트로 마법사
inferno-dragon=인페르노 드래곤|phoenix=피닉스|magic-archer=마법 아처|lumberjack=나무꾼|night-witch=암흑 마녀
mother-witch=엄마 마녀|ram-rider=램 라이더|graveyard=무덤|ronin=낭인|goblin-machine=고블린 머신|sparky=스파키
spirit-empress=스피릿 엠프레스|mega-knight=메가 나이트|lava-hound=라바 하운드|mirror=반사경|barbarian-barrel=바바리안 통
wall-breakers=해골 돌격병|goblin-curse=고블린 저주|rage=분노 마법|goblin-barrel=고블린 통|guards=가드
skeleton-army=해골 군대|vines=덩굴 마법|clone=복제 마법|tornado=토네이도|baby-dragon=베이비 드래곤|dark-prince=다크 프린스
freeze=얼음 마법|poison=독 마법|rune-giant=룬 자이언트|hunter=사냥꾼|goblin-drill=고블린 드릴|witch=마녀
balloon=해골 비행선|prince=프린스|electro-dragon=일렉트로 드래곤|bowler=볼러|executioner=도끼맨|cannon-cart=대포 카트
void=공허 마법|giant-skeleton=자이언트 해골|lightning=번개 마법|goblin-giant=자이언트 고블린|x-bow=대형 석궁
pekka=P.E.K.K.A|electro-giant=일렉트로 자이언트|golem=골렘|heal-spirit=힐링 스피릿|ice-golem=얼음 골렘
suspicious-bush=수상한 수풀|tombstone=해골 무덤|mega-minion=메가 미니언|dart-goblin=다트 고블린|earthquake=지진 마법
elixir-golem=엘릭서 골렘|fireball=파이어 볼|mini-pekka=미니 P.E.K.K.A|musketeer=머스킷병|goblin-cage=고블린 우리
goblin-hut=고블린 오두막|valkyrie=발키리|battle-ram=배틀 램|bomb-tower=폭탄 타워|flying-machine=플라잉 머신
hog-rider=호그 라이더|minion-giant=미니언 자이언트|battle-healer=전투 치유사|furnace=용광로|zappies=감전돌이
goblin-demolisher=고블린 데몰리셔|giant=자이언트|inferno-tower=인페르노 타워|wizard=마법사|royal-hogs=로얄 호그
rocket=로켓|barbarian-hut=바바리안 오두막|elixir-collector=엘릭서 정제소|three-musketeers=삼총사|skeletons=해골 병사
electro-spirit=일렉트로 스피릿|fire-spirit=파이어 스피릿|ice-spirit=아이스 스피릿|goblins=고블린|spear-goblins=창 고블린
bomber=폭탄병|bats=박쥐|zap=감전 마법|giant-snowball=거대 눈덩이|berserker=버서커|archers=아처|arrows=화살|knight=기사
minions=미니언|cannon=대포|goblin-gang=고블린 갱|skeleton-barrel=해골 통|firecracker=로켓병|royal-delivery=로얄 택배
skeleton-dragons=해골 드래곤|mortar=박격포|tesla=뇌전탑|barbarians=바바리안|minion-horde=미니언 패거리|rascals=악동
royal-giant=로얄 자이언트|elite-barbarians=엘리트 바바리안|royal-recruits=로얄 훈련병
""".replace("\n", "|").strip("|").split("|"))


def slug_of(en):
    return en.lower().replace(".", "").replace(" ", "-")


def ko_name(en):
    return KO.get(slug_of(en), en)


# 네임드 덱: (이름, 유형, 운영법, 카드 8장). 메타가 바뀌면 여기만 고치면 됩니다.
NEAR_MIN = 6              # 8장 중 이 이상 겹치면 '비슷한 덱'
# 이름은 나무위키 「클래시 로얄/덱」 기준. 카드 뒤 :1 = 진화, :2 = 히어로 (실전 기록이 없을 때 표시)
NAMED = [
    ("순호 (2.6 호그)", "순환 · 나무위키 설명 기준", "싼 카드를 빠르게 돌려 호그를 자주 보내고, 대포와 머스킷병으로 막습니다.",
     "hog-rider musketeer ice-golem:2 cannon:1 ice-spirit skeletons:1 fireball the-log"),
    ("순벌", "순환 · 나무위키 설명 기준", "광부가 탱킹하거나 수비 카드를 정리하는 동안 해골 비행선을 붙입니다.",
     "balloon:2 miner musketeer:1 bomb-tower ice-golem skeletons:1 giant-snowball barbarian-barrel"),
    ("순환석궁 (뇌석)", "공성 · 일반 표준 구성", "석궁을 다리 앞에 세우고, 막힐 때는 뇌전탑과 마법으로 버팁니다.",
     "x-bow tesla knight archers ice-spirit skeletons fireball the-log"),
    ("순환미자", "순환 · 나무위키 예시", "싼 카드로 수비하며 미니언 자이언트를 꾸준히 보냅니다.",
     "cannon:1 ice-wizard:2 bats:1 minion-giant knight skeletons fireball barbarian-barrel"),
    ("로호번개", "역습 · 나무위키 예시", "오두막과 히어로 얼음 마법사로 수비하고, 남은 유닛에 로얄 호그를 붙입니다.",
     "royal-hogs:1 ice-wizard:2 archers:1 goblin-hut knight electro-spirit lightning barbarian-barrel"),
    ("가르기", "분산 압박 · 나무위키 예시", "훈련병·호그·감전돌이를 양쪽 길로 나눠 상대의 수비를 갈라놓습니다.",
     "royal-recruits:1 barbarian-barrel:2 goblin-cage:1 royal-hogs zappies flying-machine fireball arrows"),
    ("기블린", "베이트 · 나무위키 예시", "상대의 작은 마법을 빼낸 뒤 고블린 통을 던집니다.",
     "goblin-barrel:1 knight:2 princess:1 inferno-tower goblin-gang ice-spirit rocket the-log"),
    ("순환로자", "컨트롤 · 나무위키 예시", "낚시꾼과 사냥꾼으로 막고 로얄 자이언트를 꾸준히 보냅니다.",
     "royal-giant:1 barbarian-barrel:2 royal-ghost:1 electro-spirit fireball skeletons hunter fisherman"),
    ("기베무", "컨트롤 · 나무위키 설명 기준", "수비에 성공한 뒤 살아남은 유닛 앞에 무덤을 겁니다.",
     "baby-dragon:1 tombstone:2 knight graveyard poison tornado barbarian-barrel ice-wizard"),
    ("자쌍프", "빌드업 · 일반 표준 구성", "자이언트 뒤에 두 프린스를 붙여 한쪽을 밀어붙입니다.",
     "giant prince dark-prince miner electro-wizard mega-minion zap fireball"),
    ("라벌", "공중 빌드업 · 일반 표준 구성", "라바 하운드를 뒤에서 키우고 해골 비행선을 따라 보냅니다.",
     "lava-hound balloon tombstone fireball zap skeleton-dragons mega-minion guards"),
    ("골렘암마", "빌드업 · 일반 표준 구성", "2배 엘릭서에 골렘을 뒤에 놓고 암흑 마녀와 번개로 밀어붙입니다.",
     "golem night-witch baby-dragon lumberjack mega-minion tornado lightning barbarian-barrel"),
    ("페틀램", "역습 · 일반 표준 구성", "P.E.K.K.A로 막은 뒤 다리에서 빠른 유닛을 몰아칩니다.",
     "pekka battle-ram bandit royal-ghost electro-wizard magic-archer zap poison"),
]


class AuthError(Exception):
    pass


class Api:
    def __init__(self, token, base, delay=0.08):
        self.token, self.base, self.delay = token, base.rstrip("/"), delay

    def get(self, path):
        """성공하면 JSON, 실패(404/반복 오류)하면 None. 401/403은 AuthError."""
        req = urllib.request.Request(self.base + path, headers={
            "Authorization": "Bearer " + self.token, "Accept": "application/json",
            "User-Agent": "cr-2v2-meta/1.0"})
        for attempt in range(4):
            time.sleep(self.delay)
            try:
                with urllib.request.urlopen(req, timeout=20) as r:
                    return json.load(r)
            except urllib.error.HTTPError as e:
                if e.code in (401, 403):
                    raise AuthError(f"HTTP {e.code}: {e.read(300).decode('utf-8', 'replace')}")
                if e.code == 429 or e.code >= 500:
                    ra = e.headers.get("Retry-After", "")
                    time.sleep(min(int(ra), 30) if ra.isdigit() else 2 ** attempt)
                    continue
                return None
            except (OSError, ValueError):  # 네트워크 오류, 잘린 응답
                time.sleep(2 ** attempt)
            except Exception as e:  # http.client 계열의 불완전 응답
                print("요청 오류:", type(e).__name__, file=sys.stderr)
                time.sleep(2 ** attempt)
        return None


def parse_time(s):
    return int(datetime.strptime(s, "%Y%m%dT%H%M%S.%fZ").replace(tzinfo=timezone.utc).timestamp())


def card_form(card, slot):
    """덱 1~3번 칸의 진화/히어로 표시를 판정. 0=일반, 1=진화, 2=히어로, 3=와일드(종류 미상)"""
    bits = card.get("evolutionLevel") or 0
    if slot == 0:
        return 1 if bits & 1 else 0
    if slot == 1:
        return 2 if bits & 2 else 0
    if slot == 2:
        return bits if bits in (1, 2, 3) else 0   # 와일드 칸. 3 = 진화·히어로 중 어느 쪽인지 기록만으로 알 수 없음
    return 0


def remember_card(cards, c):
    m = cards.setdefault(str(c["id"]), {})
    icons = c.get("iconUrls") or {}
    for key, val in (("name", c.get("name")), ("rarity", (c.get("rarity") or "").lower()),
                     ("elixir", c.get("elixirCost")), ("icon", icons.get("medium")),
                     ("evoIcon", icons.get("evolutionMedium")), ("heroIcon", icons.get("heroMedium"))):
        if val not in (None, ""):
            m[key] = val


def parse_battle(b, cards):
    """2대2 정규 전투면 (key, record), 아니면 None"""
    try:
        team, opp = b["team"], b["opponent"]
        if len(team) != 2 or len(opp) != 2:
            return None
        mode = (b.get("gameMode") or {}).get("name", "?")
        if b.get("deckSelection", "collection") != "collection" or SKIP_MODES.search(mode):
            return None
        players = team + opp
        if any(len({c["id"] for c in p["cards"]}) != 8 or len(p["cards"]) != 8 for p in players):
            return None
        ts = parse_time(b["battleTime"])
        tags = sorted(p["tag"] for p in players)
        decks = []
        for p in players:
            for c in p["cards"]:
                remember_card(cards, c)
            decks.append(sorted([c["id"], card_form(c, i)] for i, c in enumerate(p["cards"])))
        a, z = team[0]["crowns"], opp[0]["crowns"]
        win = 0 if a == z else (1 if a > z else -1)
        key = hashlib.sha1((b["battleTime"] + "".join(tags)).encode()).hexdigest()[:20]
        return key, [ts, [decks[:2], decks[2:]], win, mode]
    except (KeyError, TypeError, ValueError, AttributeError):
        return None


def load_state(path):
    state = {"battles": {}, "players": {}, "clans": {}, "cards": {}, "_hits": {}, "stats": {}}
    try:
        with gzip.open(path, "rt", encoding="utf-8") as f:
            saved = json.load(f)
        state.update({k: saved[k] for k in state if isinstance(saved.get(k), dict)})
    except FileNotFoundError:
        pass
    except (OSError, ValueError, AttributeError, EOFError) as e:
        print("저장 파일이 손상되어 새로 시작합니다:", e, file=sys.stderr)
    return state


def save_json(path, obj, compress=False):
    tmp = path + ".tmp"
    opener = gzip.open if compress else open
    with opener(tmp, "wt", encoding="utf-8") as f:
        json.dump(obj, f, ensure_ascii=False, separators=(",", ":"))
    os.replace(tmp, path)


def add_player(players, tag):
    if tag:
        players.setdefault(tag, 0)


def enc(tag):
    return urllib.parse.quote(tag, safe="")


def seed(api, state, seed_tags):
    players = state["players"]
    for t in seed_tags:
        t = "#" + t.strip().upper().lstrip("#")
        if len(t) > 1:
            players[t] = 0          # 직접 지정한 태그는 매번 우선 조회
    for path in ("/locations/global/pathoflegend/players?limit=300",
                 "/locations/global/rankings/players?limit=200"):
        res = api.get(path)
        for item in (res or {}).get("items", []):
            add_player(players, item.get("tag"))
    res = api.get("/locations/global/rankings/clans?limit=20")
    for item in (res or {}).get("items", []):
        state["clans"].setdefault(item["tag"], 0)


def expand_clans(api, state, now, limit=15):
    """2대2는 클랜원끼리 자주 하므로 클랜원을 조회 대상에 추가"""
    for tag in sorted(state["clans"], key=state["clans"].get)[:limit]:
        if now - state["clans"][tag] < 86400:
            continue
        res = api.get(f"/clans/{enc(tag)}/members")
        state["clans"][tag] = now
        for m in (res or {}).get("items", []):
            add_player(state["players"], m.get("tag"))


def crawl(api, state, now, max_players, seconds):
    players, battles = state["players"], state["battles"]
    hits = state["_hits"]
    cutoff = now - WINDOW_DAYS * 86400
    start, looked, new, done = time.time(), 0, 0, set()
    while looked < max_players and time.time() - start < seconds:
        due = [t for t, last in players.items() if t not in done and now - last >= 3600]
        if not due:
            break
        # 아직 안 본 사람 -> 2대2를 실제로 한 사람 -> 오래전에 본 사람 순
        due.sort(key=lambda t: (players[t] != 0, -hits.get(t, 0), players[t]))
        for tag in due[:min(25, max_players - looked)]:
            done.add(tag)
            looked += 1
            log = api.get(f"/players/{enc(tag)}/battlelog")
            players[tag] = now
            for b in log if isinstance(log, list) else []:
                parsed = parse_battle(b, state["cards"])
                if not parsed:
                    continue
                key, rec = parsed
                if rec[0] < cutoff or key in battles:
                    continue
                battles[key] = rec
                new += 1
                for p in b["team"] + b["opponent"]:
                    add_player(players, p.get("tag"))
                    hits[p["tag"]] = hits.get(p["tag"], 0) + 1
                    clan = (p.get("clan") or {}).get("tag")
                    if clan:
                        state["clans"].setdefault(clan, 0)
            if time.time() - start >= seconds:
                break
    return looked, new


def prune(state, now):
    cutoff = now - WINDOW_DAYS * 86400
    items = sorted(((k, v) for k, v in state["battles"].items() if v[0] >= cutoff),
                   key=lambda kv: kv[1][0], reverse=True)[:MAX_BATTLES]
    state["battles"] = dict(items)
    hits = state["_hits"]
    if len(state["players"]) > MAX_PLAYERS:
        keep = sorted(state["players"], key=lambda t: (-hits.get(t, 0), -state["players"][t]))
        state["players"] = {t: state["players"][t] for t in keep[:MAX_PLAYERS]}
    state["_hits"] = {t: n for t, n in hits.items() if t in state["players"]}
    if len(state["clans"]) > 3000:
        state["clans"] = dict(list(state["clans"].items())[-3000:])


def row(stat, total, **extra):
    n, w, l = stat
    return dict(extra, n=n, use=round(100 * n / total, 2) if total else 0,
                win=round(100 * w / (w + l), 2) if w + l else 50.0)


def bump(table, key, result):
    s = table.get(key)
    if s is None:
        s = table[key] = [0, 0, 0]
    s[0] += 1
    if result == 1:
        s[1] += 1
    elif result == -1:
        s[2] += 1


def all_rows(table, total, make):
    rows = [row(s, total, **make(k)) for k, s in table.items()]
    rows.sort(key=lambda r: (-r["n"], -r["win"]))
    return rows


# 화면의 정렬 방식. index.html 의 order() 와 같은 기준이어야 한다 (픽률은 판 수에 비례)
ORDERS = (
    lambda r: (r["win"], -r["n"]), lambda r: (-r["win"], -r["n"]),
    lambda r: (r["n"], -r["win"]), lambda r: (-r["n"], -r["win"]),
)


def view_rows(table, total, make):
    """덱·조합은 너무 많으므로, 화면의 모든 (최소 판수 x 정렬) 조합에서
    상위 VIEW개에 들어가는 항목만 빠짐없이 골라 내보낸다."""
    rows = [row(table[k], total, **make(k)) for k in sorted(table)]
    keep = {}
    for t in THRESHOLDS:
        pool = [r for r in rows if r["n"] >= t]
        for order in ORDERS:
            for r in heapq.nsmallest(VIEW, pool, key=order):
                keep[id(r)] = r
    # 여러 정렬을 겹쳐 쓸 수 있도록 50판 이상 항목은 4000개까지 추가
    for r in heapq.nlargest(4000, (r for r in rows if r["n"] >= 50), key=lambda r: r["n"]):
        keep[id(r)] = r
    return sorted(keep.values(), key=ORDERS[3])


def named_rows(decks, meta, total):
    """전체 덱 집계에서 네임드 덱의 정확/비슷 전적을 뽑는다. 진화·히어로 차이는 합산."""
    ids = {slug_of(m["name"]): int(i) for i, m in meta.items() if m.get("name")}
    wanted = []
    for name, style, tip, slugs in NAMED:
        parts = [p.partition(":") for p in slugs.split()]
        missing = [p[0] for p in parts if p[0] not in ids]
        if missing:
            print(f"네임드 덱 '{name}' 제외: 카드를 찾지 못함 {missing}", file=sys.stderr)
            continue
        base = [ids[p[0]] for p in parts]
        wanted.append({"info": (name, style, tip), "base": base, "forms": [int(p[2] or 0) for p in parts], "set": set(base),
                       "exact": [0, 0, 0], "near": [0, 0, 0], "best": None, "alt": None})
    for key, stat in decks.items():
        have = {c for c, _ in key}
        for d in wanted:
            same = len(d["set"] & have)
            if same < NEAR_MIN:
                continue
            kind, slot = ("exact", "best") if same == 8 else ("near", "alt")
            d[kind] = [a + b for a, b in zip(d[kind], stat)]
            # 가장 많이 쓰인 구성을 대표로 (동률이면 승리가 많은 쪽)
            if d[slot] is None or (stat[0], stat[1], key) > (d[slot][1][0], d[slot][1][1], d[slot][0]):
                d[slot] = (key, stat)
    out = []
    for d in wanted:
        name, style, tip = d["info"]
        cards = [list(x) for x in d["best"][0]] if d["best"] else [[c, f] for c, f in zip(d["base"], d["forms"])]
        r = row(d["exact"], total, name=name, style=style, tip=tip, c=cards)
        if d["alt"]:
            near = row(d["near"], total)
            r["near"] = {"n": near["n"], "win": near["win"], "c": [list(x) for x in d["alt"][0]],
                         "top": d["alt"][1][0]}
        out.append(r)
    return out


class TableParser(HTMLParser):
    """HTML 안의 모든 표를 [[칸, ...], ...] 형태로 모은다. 칸 = 글자 조각 목록."""

    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.tables, self.stack, self.skip = [], [], 0

    def handle_starttag(self, tag, attrs):
        if tag in ("script", "style", "sup"):
            self.skip += 1
        elif tag == "table":
            self.stack.append({"rows": [], "cell": None})
        elif self.stack:
            t = self.stack[-1]
            if tag == "tr":
                t["rows"].append([])
                t["cell"] = None
            elif tag in ("td", "th"):
                if not t["rows"]:
                    t["rows"].append([])
                t["cell"] = []
                t["rows"][-1].append(t["cell"])

    def handle_endtag(self, tag):
        if tag in ("script", "style", "sup"):
            self.skip = max(0, self.skip - 1)
        elif self.stack:
            if tag == "table":
                self.tables.append(self.stack.pop()["rows"])
            elif tag in ("td", "th", "tr"):
                self.stack[-1]["cell"] = None

    def handle_data(self, data):
        text = " ".join(data.split())
        if text and not self.skip and self.stack and self.stack[-1]["cell"] is not None:
            self.stack[-1]["cell"].append(text)


def cell_text(chunks):
    """반응형 표는 긴 제목과 짧은 제목이 겹쳐 들어 있으므로 중복 조각을 버린다."""
    kept = []
    for c in chunks:
        key = c.lower().replace(" ", "")
        if any(key in k.lower().replace(" ", "") for k in kept):
            continue
        kept = [k for k in kept if k.lower().replace(" ", "") not in key] + [c]
    return " ".join(kept)


def parse_stats(html):
    """위키 문서에서 (레벨표 목록, 기본 속성) 추출"""
    p = TableParser()
    p.feed(html)
    levels, attrs = [], []
    for table in p.tables:
        rows = [[cell_text(c) for c in r] for r in table if r]
        head, body = None, {}
        for r in rows:
            if re.fullmatch(r"(level\s*)+", r[0].strip(), re.I):
                head, body = r, {}
                continue
            num = r[0].replace(",", "").strip()
            if head and num.isdigit() and 1 <= int(num) <= 16 and len(r) == len(head):
                body[int(num)] = r[1:]
        if head and body and len(head) > 1:
            t = {"h": head[1:], "r": [[k] + body[k] for k in sorted(body)]}
            if t not in levels:
                levels.append(t)
        if not attrs and len(rows) >= 2 and len(rows[0]) == len(rows[1]):
            if any(h.lower() in ("cost", "elixir cost") for h in rows[0]):
                attrs = [[h, v] for h, v in zip(rows[0], rows[1]) if h and v]
    return levels, attrs


def wiki_html(title):
    """문서 HTML. 문서가 없으면 "", 접속 실패면 None."""
    q = urllib.parse.urlencode({"action": "parse", "page": title, "prop": "text",
                                "format": "json", "formatversion": 2, "redirects": 1})
    req = urllib.request.Request(WIKI + "?" + q, headers={
        "User-Agent": "cr-2v2-meta/1.1 (fan site; level stats)"})
    try:
        with urllib.request.urlopen(req, timeout=15) as r:
            res = json.load(r)
        if "error" in res:
            return ""
        return res["parse"]["text"]
    except Exception as e:
        print("위키 요청 실패:", title, type(e).__name__, file=sys.stderr)
        return None


def update_stats(state, now, fetch=wiki_html, limit=60, seconds=75, pause=0.3):
    """카드 레벨별 능력치를 조금씩 갱신한다. 성공 자료는 하루, 실패는 6시간 뒤 다시 시도.
    새로 받기에 실패해도 이전에 받은 표는 지우지 않는다."""
    store = state["stats"]
    jobs = []
    for cid, m in state["cards"].items():
        name = m.get("name")
        if not name:
            continue
        forms = [("base", "")]
        if m.get("evoIcon"):
            forms.append(("evo", "/Evolution"))
        if m.get("heroIcon"):
            forms.append(("hero", "/Hero"))
        for form, suffix in forms:
            old = store.get(cid, {}).get(form, {})
            if now - old.get("tried", 0) >= (86400 if old.get("ok") else 21600):
                jobs.append((old.get("tried", 0), form != "base", cid, form, name, suffix))
    start, fails, done = time.time(), 0, 0
    for _, _, cid, form, name, suffix in sorted(jobs)[:limit]:
        if time.time() - start >= seconds or fails >= 5:
            break
        titles = [name + suffix]
        if name.endswith("P.E.K.K.A"):
            titles.insert(0, name + "." + suffix)
        levels, attrs, html = [], [], None
        for title in titles:
            time.sleep(pause)
            html = fetch(title)
            if html:
                levels, attrs = parse_stats(html)
            if levels or html is None:
                break
        fails = fails + 1 if html is None else 0
        entry = store.setdefault(cid, {}).setdefault(form, {})
        entry["tried"] = now
        entry["ok"] = bool(levels or attrs)
        if not levels and entry.get("t"):
            entry["ok"] = False          # 표를 못 읽으면 이전 표를 유지
        if entry["ok"]:
            entry.update(t=levels, a=attrs, page=title, at=now)
            done += 1
    have = sum(1 for v in store.values() if v.get("base", {}).get("t"))
    print(f"레벨별 능력치: 이번에 {done}건 갱신, 레벨표 보유 카드 {have}/{len(state['cards'])}장")


def aggregate(state, now):
    cards, decks, forms, pairs = {}, {}, {}, {}
    total_decks = 0
    for _, sides, win, _mode in state["battles"].values():
        for i, side in enumerate(sides):
            result = win if i == 0 else -win
            for deck in side:
                total_decks += 1
                bump(decks, tuple((c, f) for c, f in deck), result)
                for c, f in deck:
                    bump(cards, c, result)
                    if f:
                        bump(forms, (c, f), result)
            # 팀 조합: 한 명의 카드 x 팀원의 카드
            for pair in {tuple(sorted((a[0], b[0]))) for a, b in product(*side)}:
                bump(pairs, pair, result)
    meta = state["cards"]

    def is_spell(c):
        return 28_000_000 <= c < 29_000_000

    def is_champ(c):
        return meta.get(str(c), {}).get("rarity") == "champion"

    card_rows = all_rows(cards, total_decks, lambda c: {"c": [[c, 0]]})
    out = {
        "updated": now, "windowDays": WINDOW_DAYS, "battles": len(state["battles"]),
        "decks": total_decks,
        "modes": dict(Counter(v[3] for v in state["battles"].values()).most_common()),
        "tabs": {
            "decks": view_rows(decks, total_decks, lambda d: {"c": [list(x) for x in d]}),
            "named": named_rows(decks, meta, total_decks),
            "cards": card_rows,
            "spells": [r for r in card_rows if is_spell(r["c"][0][0])],
            "evos": all_rows({k: v for k, v in forms.items() if k[1] == 1}, total_decks,
                             lambda k: {"c": [list(k)]}),
            "heroes": all_rows({k: v for k, v in forms.items() if k[1] == 2}, total_decks,
                               lambda k: {"c": [list(k)]}),
            "champs": [r for r in card_rows if is_champ(r["c"][0][0])],
            # 조합의 분모는 팀 수
            "pairs": view_rows(pairs, total_decks // 2, lambda p: {"c": [[p[0], 0], [p[1], 0]]}),
        },
    }
    used = {c for rows in out["tabs"].values() for r in rows
            for c, _ in r["c"] + r.get("near", {}).get("c", [])}
    out["cards"] = {str(c): dict(meta.get(str(c), {}),
                                 ko=ko_name(meta.get(str(c), {}).get("name", str(c))))
                    for c in used}
    for cid, card in out["cards"].items():
        forms_data = {f: {k: e[k] for k in ("t", "a", "page", "at")}
                      for f, e in state.get("stats", {}).get(cid, {}).items() if "at" in e}
        if forms_data:
            card["stats"] = forms_data
    return out


def main():
    token = os.environ.get("CR_API_TOKEN", "").strip()
    if not token:
        sys.exit("오류: CR_API_TOKEN 이 없습니다. 설명서 2단계를 확인하세요.")
    env = os.environ.get
    api = Api(token, env("CR_API_BASE") or "https://proxy.royaleapi.dev/v1",
              float(env("CR_DELAY") or 0.08))
    state_path, out_path = env("CR_STATE") or "state.json.gz", env("CR_OUT") or "data.json"
    state, now = load_state(state_path), int(time.time())
    try:
        catalog = api.get("/cards")
        if not catalog or not catalog.get("items"):
            sys.exit("오류: API에서 카드 목록을 받지 못했습니다. 잠시 후 다시 실행됩니다.")
        for c in catalog["items"]:
            remember_card(state["cards"], c)
        seed(api, state, (env("CR_SEED_TAGS") or "").split(","))
        expand_clans(api, state, now)
        looked, new = crawl(api, state, now, int(env("CR_MAX_PLAYERS") or 1500),
                            int(env("CR_SECONDS") or 420))
    except AuthError as e:
        sys.exit("오류: API 키가 거부됐습니다. 키를 만들 때 허용 IP에 45.79.218.79 를 "
                 f"넣었는지 확인하세요. ({e})")
    prune(state, now)
    try:  # 위키가 막혀도 순위 갱신은 계속되어야 한다
        update_stats(state, now)
    except Exception as e:
        print("레벨별 능력치 갱신 실패:", type(e).__name__, e, file=sys.stderr)
    data = aggregate(state, now)
    save_json(state_path, state, compress=True)
    save_json(out_path, data)
    print(f"조회한 플레이어 {looked}명, 새 2대2 전투 {new}건, 7일 누적 {data['battles']}건")
    print("집계에 포함된 게임 모드:", data["modes"])


if __name__ == "__main__":
    main()
