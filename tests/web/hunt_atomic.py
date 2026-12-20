""""A route runs alone and completely": failures in the middle of a route undo everything, and many
clients at once see the tables as if the requests ran one after the other. Built with Go's race
detector unless --norace.

    python3 tests/web/hunt_atomic.py path/to/zepto [--quick] [--norace] [--seconds=N]

1. Every way of failing in POST /mess/{id} of hunt.zepto (fail, index, missing key, division by zero,
   overflow, unique, none!, parse_json, a deleted row, int("x")) comes after a dozen changes: nested
   lists and maps in rows, a changed unique column, a new row that takes the old value, deleted rows,
   a counter, a new account. Afterwards the whole state, the unique indexes, find/all and the next id
   must be as before; also after a restart.
2. Many clients buy (check stock and money, then change four things), transfer money, count, fail in
   the middle and read at the same time. Every read must see consistent tables; at the end nothing is
   lost or counted twice, stock is never below 0, and the race detector reports nothing.
"""
import random, threading, time
from hunt_lib import Checks, args, build, races, start

zepto, opt = args()
quick = "quick" in opt
c = Checks("hunt_atomic")
prog = build(zepto, "hunt.zepto", race="norace" not in opt)
s = start(prog)


def state():
    return {
        "products": s.get("/products").json(),
        "accounts": s.get("/accounts").json(),
        "counters": s.get("/counters").json(),
        "stats": s.get("/stats").json(),
        "by_sku": {p["sku"]: s.get(f"/by-sku/{p['sku']}").json().get("id") for p in s.get("/products").json()},
        "mess_tag": s.get("/products?tag=mess").json(),
        "clone_tag": s.get("/products?tag=clone").json(),
    }


# --- 1. failures in the middle ---
for sku in ["p1", "p2", "p3"]:
    c(s.post("/products", json={"sku": sku, "title": sku.upper(), "stock": 50, "tags": ["t"]}).status == 201, f"add {sku}")
s.post("/register", json={"name": "alice", "password": "password1"})
tok = s.post("/login", json={"name": "alice", "password": "password1"}).json()["token"]
c(s.post("/products/1/buy", json={"qty": 3}, token=tok).status == 201, "a first purchase")
seen_ids = {p["id"] for p in s.get("/products").json()}

hows = {"fail": 418, "index": 500, "key": 500, "div": 500, "overflow": 500, "unique": 409,
        "unwrap": 500, "json": 500, "deleted": 500, "int": 500}
before = state()
for how, want in hows.items():
    a = s.post(f"/mess/1?how={how}")
    c(a.status == want, f"mess how={how} answers {want}", f"{a.status} {a.text[:200]}")
    c("error" in a.json(), f"mess how={how} answers {{\"error\": ...}}", a.text[:200])
    after = state()
    c(after == before, f"mess how={how} leaves the tables as they were", {k: (before[k], after[k]) for k in before if before[k] != after[k]})
c(s.alive(), "the service lives after all failures")
p = s.post("/products", json={"sku": "p4", "title": "P4", "stock": 1}).json()
c(p["id"] not in seen_ids, "an id that a client saw is not used again", p["id"])
s.delete(f"/products/{p['id']}")
s.restart()
c(state() == before, "after a restart the tables are as before the failures")

a = s.post("/mess/1")          # now the same changes, kept
c(a.status == 200, "mess without failure answers 200", a.text[:200])
kept = state()
p1 = s.get("/products/1").json()
c(p1["sku"] == "p1-m" and "mess" in p1["tags"] and p1["grid"][0][0] == -1 and p1["grid"][0][-1] == 99
  and p1["meta"]["mess"] == {"x": 1, "y": 2} and p1["meta"]["sold"] == {"alice": 3}, "the nested changes are there", p1)
c(s.get("/by-sku/p1").json().get("title") == "clone", "the new row has the old unique value", s.get("/by-sku/p1").text)
s.restart()
c(state() == kept, "and they survive a restart", "")

# --- 2. many clients at once ---
N = 8
toks = []
for i in range(N):
    s.post("/register", json={"name": f"user{i}", "password": "password1"})
    toks.append(s.post("/login", json={"name": f"user{i}", "password": "password1"}).json()["token"])
ids = {a["name"]: a["id"] for a in s.get("/accounts").json()}
stats0 = s.get("/stats").json()
seconds = float(opt.get("seconds", 4 if quick else 15))
end = time.time() + seconds
lock = threading.Lock()
bought, counted, bad, reads = {}, {}, [], [0]
same_name = []


def check_stats(st):
    problems, z = [], stats0     # the kept mess above broke the plain equations, so compare differences
    if st["stock"] + st["sold"] - st["start"] != z["stock"] + z["sold"] - z["start"]: problems.append("stock + sold - start changed")
    if st["money"] != z["money"] or st["accounts"] != z["accounts"]: problems.append("money is not conserved")
    if st["grid"] - st["orders"] != z["grid"] - z["orders"]: problems.append("orders and grid entries differ")
    if st["start"] != z["start"] or st["products"] != z["products"]: problems.append("a failed mess was seen")
    return problems


def client(k):
    r, me = random.Random(k), toks[k % N]
    while time.time() < end:
        x = r.random()
        try:
            if x < .3:
                pid, q = r.choice([1, 2, 3]), r.randint(1, 4)
                a = s.post(f"/products/{pid}/buy", json={"qty": q}, token=me)
                if a.status == 201:
                    with lock: bought[pid] = bought.get(pid, 0) + q
                elif a.status not in (409, 402): bad.append(f"buy {a.status} {a.text[:100]}")
            elif x < .45:
                to = r.choice(list(ids.values()))
                a = s.post("/transfer", json={"to": to, "amount": r.randint(1, 50)}, token=me)
                if a.status not in (200, 409): bad.append(f"transfer {a.status} {a.text[:100]}")
            elif x < .6:
                name = f"c{r.randint(0, 9)}"
                a = s.post(f"/counters/{name}")
                if a.status == 200:
                    with lock: counted[name] = counted.get(name, 0) + 1
                else: bad.append(f"counter {a.status} {a.text[:100]}")
            elif x < .7:
                how = r.choice(["fail", "index", "unique", "div"])
                a = s.post(f"/mess/{r.choice([1, 2, 3])}?how={how}")
                if a.status not in (418, 500, 409): bad.append(f"mess {how} {a.status} {a.text[:100]}")
            else:
                st = s.get("/stats").json(); reads[0] += 1
                if pr := check_stats(st): bad.append(f"inconsistent read: {pr} {st}")
                if r.random() < .2:
                    if [p["id"] for p in s.get("/products?tag=mess").json()] != [p["id"] for p in kept["mess_tag"]]: bad.append("a read saw a failed mess")
        except Exception as e:
            bad.append(f"client {k}: {e!r}")


T = [threading.Thread(target=client, args=(k,)) for k in range(16)]
[t.start() for t in T]; [t.join() for t in T]
c(not bad, "no wrong status and no inconsistent read under load", f"{len(bad)}: {bad[:3]}")
st = s.get("/stats").json()
c(not check_stats(st), "the tables are consistent at the end", st)
prods = {p["id"]: p for p in s.get("/products").json()}
for pid in (1, 2, 3):
    c(prods[pid]["stock"] >= 0, f"stock of {pid} never goes below 0", prods[pid]["stock"])
c(st["sold"] - stats0["sold"] == sum(bought.values()), "every confirmed purchase is counted once", (st["sold"] - stats0["sold"], sum(bought.values())))
ctr = s.get("/counters").json()
c(all(ctr.get(n, 0) == v for n, v in counted.items()), "every counter equals its confirmed increments", (ctr, counted))
# the same new unique value at the same moment
got = s.parallel([lambda: s.post("/register", json={"name": "samename", "password": "password1"}, timeout=60).status for _ in range(20)])
c(sorted(got) == [201] + [409] * 19, "20 registrations of one name at once: one 201, nineteen 409", got)
got = s.parallel([lambda: s.post("/counters/fresh").text for _ in range(30)])
c(sorted(got, key=int) == [str(i) for i in range(1, 31)], "30 increments of a new counter at once give 1..30", got)
n_races = races(s)
c(n_races == 0, "the race detector reports nothing", f"{n_races} reports")
final = state(); s.restart()
c(state() == final, "after the load, a restart keeps everything")
print(f"{reads[0]} consistent reads among {sum(bought.values())} bought items, {sum(counted.values())} counts")
s.close()
c.done()
