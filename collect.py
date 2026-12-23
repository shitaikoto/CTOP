#!/usr/bin/env python3
"""클래시 로얄 2대2 전투 수집기: 공식 API 전투 기록 -> data.json (표준 라이브러리만 사용)"""
import gzip, hashlib, json, os, re, sys, time, urllib.error, urllib.parse, urllib.request
from collections import Counter
from datetime import datetime, timezone
from itertools import product

WINDOW_DAYS = 7
PRIOR = 50                # 승률 보정 강도: 50% 승률의 가상 경기 50판을 섞는다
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
NAMED = [
    ("호그 2.6", "순환", "싼 카드를 빠르게 돌려 호그를 자주 보내고, 대포와 머스킷으로 막습니다.",
     "hog-rider musketeer ice-golem cannon ice-spirit skeletons fireball the-log"),
    ("지진 호그 2.6", "순환", "지진으로 수비 건물을 흔들며 호그를 붙입니다.",
     "hog-rider firecracker cannon mighty-miner skeletons electro-spirit the-log earthquake"),
    ("로그 베이트", "베이트", "상대의 작은 마법을 빼낸 뒤 고블린 통을 던집니다.",
     "goblin-barrel princess goblin-gang knight inferno-tower rocket the-log ice-spirit"),
    ("대형 석궁 3.0", "공성", "석궁을 다리 앞에 세우고, 막힐 때는 수비와 마법으로 버팁니다.",
     "x-bow tesla knight archers ice-spirit skeletons fireball the-log"),
    ("라벌", "공중 빌드업", "라바 하운드를 뒤에서 키우고 해골 비행선을 따라 보냅니다.",
     "lava-hound balloon tombstone fireball zap skeleton-dragons mega-minion guards"),
    ("페카 브리지 스팸", "역습", "P.E.K.K.A로 막은 뒤 다리에서 빠른 유닛을 몰아칩니다.",
     "pekka battle-ram bandit royal-ghost electro-wizard magic-archer zap poison"),
    ("골렘 빌드업", "빌드업", "2배 엘릭서에 골렘을 뒤에 놓고 지원 유닛을 쌓습니다.",
     "golem night-witch baby-dragon lumberjack mega-minion tornado lightning barbarian-barrel"),
    ("자이언트 더블 프린스", "빌드업", "자이언트 뒤에 두 프린스를 붙여 한쪽을 밀어붙입니다.",
     "giant prince dark-prince mega-minion electro-wizard miner zap fireball"),
    ("광부 해골 돌격병", "견제", "광부와 해골 돌격병으로 타워를 조금씩 깎습니다.",
     "miner wall-breakers poison valkyrie bats spear-goblins bomb-tower the-log"),
    ("무덤 컨트롤", "컨트롤", "수비를 성공한 뒤 살아남은 유닛 앞에 무덤을 겁니다.",
     "graveyard poison baby-dragon tornado knight tombstone barbarian-barrel ice-wizard"),
    ("로자 낚시꾼", "컨트롤", "낚시꾼으로 탱커를 끌어내고 로얄 자이언트를 꾸준히 보냅니다.",
     "royal-giant fisherman royal-ghost hunter electro-spirit skeletons fireball the-log"),
    ("로얄 호그 훈련병", "분산 압박", "양쪽 길에 유닛을 나눠 보내 상대의 수비를 갈라놓습니다.",
     "royal-hogs royal-recruits flying-machine zappies goblin-cage fireball arrows barbarian-barrel"),
    ("삼총사", "빌드업", "정제소로 앞서간 뒤 삼총사를 양쪽으로 나눠 놓습니다.",
     "three-musketeers elixir-collector battle-ram bandit royal-ghost ice-golem minion-horde zap"),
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
    """덱 1~3번 칸의 진화/히어로 표시를 판정. 0=일반, 1=진화, 2=히어로"""
    bits = card.get("evolutionLevel") or 0
    if slot == 0:
        return 1 if bits & 1 else 0
    if slot == 1:
        return 2 if bits & 2 else 0
    if slot == 2:
        return bits if bits in (1, 2) else 0   # 3이면 어느 쪽인지 알 수 없어 일반 처리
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
    state = {"battles": {}, "players": {}, "clans": {}, "cards": {}, "_hits": {}}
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


def adjusted(w, l):
    return (w + PRIOR * 0.5) / (w + l + PRIOR)


def row(stat, total, **extra):
    n, w, l = stat
    return dict(extra, n=n, use=round(100 * n / total, 2) if total else 0,
                win=round(100 * w / (w + l), 2) if w + l else 50.0,
                score=round(100 * adjusted(w, l), 2))


def bump(table, key, result):
    s = table.get(key)
    if s is None:
        s = table[key] = [0, 0, 0]
    s[0] += 1
    if result == 1:
        s[1] += 1
    elif result == -1:
        s[2] += 1


def top(table, total, limit, make, min_n=1):
    rows = [row(s, total, **make(k)) for k, s in table.items() if s[0] >= min_n]
    rows.sort(key=lambda r: (-r["score"], -r["n"]))
    return rows[:limit]


def named_rows(decks, meta, total):
    """전체 덱 집계에서 네임드 덱의 정확/비슷 전적을 뽑는다. 진화·히어로 차이는 합산."""
    ids = {slug_of(m["name"]): int(i) for i, m in meta.items() if m.get("name")}
    wanted = []
    for name, style, tip, slugs in NAMED:
        missing = [s for s in slugs.split() if s not in ids]
        if missing:
            print(f"네임드 덱 '{name}' 제외: 카드를 찾지 못함 {missing}", file=sys.stderr)
            continue
        base = [ids[s] for s in slugs.split()]
        wanted.append({"info": (name, style, tip), "base": base, "set": set(base),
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
        cards = [list(x) for x in d["best"][0]] if d["best"] else [[c, 0] for c in d["base"]]
        r = row(d["exact"], total, name=name, style=style, tip=tip, c=cards)
        if d["alt"]:
            near = row(d["near"], total)
            r["near"] = {"n": near["n"], "win": near["win"], "c": [list(x) for x in d["alt"][0]],
                         "top": d["alt"][1][0]}
        out.append(r)
    return out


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

    card_rows = top(cards, total_decks, 1000, lambda c: {"c": [[c, 0]]})
    # 덱/조합은 표본이 있는 만큼만: 결과가 비지 않도록 기준을 낮춰 가며 선택
    deck_min = next((m for m in (20, 10, 5, 2) if sum(s[0] >= m for s in decks.values()) >= 30), 1)
    out = {
        "updated": now, "windowDays": WINDOW_DAYS, "battles": len(state["battles"]),
        "decks": total_decks, "deckMin": deck_min,
        "modes": dict(Counter(v[3] for v in state["battles"].values()).most_common()),
        "tabs": {
            "decks": top(decks, total_decks, 100, lambda d: {"c": [list(x) for x in d]}, deck_min),
            "named": named_rows(decks, meta, total_decks),
            "cards": card_rows,
            "spells": [r for r in card_rows if is_spell(r["c"][0][0])],
            "evos": top({k: v for k, v in forms.items() if k[1] == 1}, total_decks, 200,
                        lambda k: {"c": [list(k)]}),
            "heroes": top({k: v for k, v in forms.items() if k[1] == 2}, total_decks, 200,
                          lambda k: {"c": [list(k)]}),
            "champs": [r for r in card_rows if is_champ(r["c"][0][0])],
            # 조합의 분모는 팀 수
            "pairs": top(pairs, total_decks // 2, 100, lambda p: {"c": [[p[0], 0], [p[1], 0]]},
                         deck_min),
        },
    }
    used = {c for rows in out["tabs"].values() for r in rows
            for c, _ in r["c"] + r.get("near", {}).get("c", [])}
    out["cards"] = {str(c): dict(meta.get(str(c), {}),
                                 ko=ko_name(meta.get(str(c), {}).get("name", str(c))))
                    for c in used}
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
    data = aggregate(state, now)
    save_json(state_path, state, compress=True)
    save_json(out_path, data)
    print(f"조회한 플레이어 {looked}명, 새 2대2 전투 {new}건, 7일 누적 {data['battles']}건")
    print("집계에 포함된 게임 모드:", data["modes"])


if __name__ == "__main__":
    main()
