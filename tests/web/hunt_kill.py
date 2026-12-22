"""Data survive restarts and `kill -9` at any moment, also while the service starts (and perhaps
rewrites its file), and damaged data files are handled.

    python3 tests/web/hunt_kill.py path/to/zepto [--quick] [--lose-ms=0] [--cycles=N] [--big-mb=N]

--lose-ms: how much an acknowledged change may be lost by a kill. 0 (the default) means "what the
client was told is stored, is stored": a killed process (unlike a machine without power) keeps
everything it wrote, so even the promise "a power failure loses at most the last second" gives 0
here, unless a runtime keeps changes in its own memory; then pass --lose-ms=1000.

Each client has its own counter, account, product and names, so the model is exact:
- a counter is at least the number of acknowledged increments (older than lose-ms) and at most the
  number that were sent;
- every acknowledged new product is there; besides them at most the one in flight;
- a purchase changes the product, the account and the orders together, or nothing:
  stock + bought == start, balance + 10 * bought == 1000, len(grid) == number of orders;
- an id that a client has seen is never given again.
"""
import os, random, signal, subprocess, threading, time
from pathlib import Path
from hunt_lib import Checks, args, build, start
from webtest import Fail

zepto, opt = args()
quick = "quick" in opt
lose = float(opt.get("lose-ms", 0)) / 1000
cycles = int(opt.get("cycles", 4 if quick else 25))
c = Checks("hunt_kill")
prog = build(zepto, "hunt.zepto")
rnd = random.Random(int(opt.get("seed", 1)))
K = 6
s = start(prog)
toks = []
for k in range(K):
    s.post("/register", json={"name": f"killer{k}", "password": "password1"})
    toks.append(s.post("/login", json={"name": f"killer{k}", "password": "password1"}).json()["token"])
    s.post("/products", json={"sku": f"own{k}", "title": f"own {k}", "stock": 1000000})
acct = {a["name"]: a["id"] for a in s.get("/accounts").json()}
prod = {p["sku"]: p["id"] for p in s.get("/products").json()}

counter = [0] * K                       # value known after the last check
skus = [set() for _ in range(K)]        # acknowledged new products
seen_ids = set(prod.values())
n_sku = [0] * K


def verify(t_kill, log):
    """Compares the state after a restart with what the clients were told before t_kill."""
    ctr = s.get("/counters").json()
    products = s.get("/products").json()
    by_sku = {p["sku"]: p for p in products}
    accounts = {a["name"]: a for a in s.get("/accounts").json()}
    for k in range(K):
        acked = [t for kind, t, ok in log[k] if kind == "inc" and ok]
        sure = counter[k] + sum(1 for t in acked if t <= t_kill - lose)
        most = counter[k] + sum(1 for kind, _, _ in log[k] if kind == "inc")
        got = ctr.get(f"k{k}", 0)
        c(sure <= got <= most, f"counter of client {k} after the kill: between {sure} and {most}", got)
        counter[k] = got
        mine = {p["sku"] for p in products if p["sku"].startswith(f"n{k}-")}
        acked_skus = {x for kind, t, x in log[k] if kind == "sku" and isinstance(x, str) and t <= t_kill - lose}
        sent = {x for kind, _, x in log[k] if kind == "sku-sent"}
        c(acked_skus <= mine, f"client {k}: every acknowledged product is there", sorted(acked_skus - mine))
        c(mine <= skus[k] | sent, f"client {k}: no product that was not sent", sorted(mine - skus[k] - sent))
        skus[k] = mine
        p, a = by_sku[f"own{k}"], accounts[f"killer{k}"]
        bought = 1000000 - p["stock"]
        c(bought >= 0, f"client {k}: stock is not above the start", bought)
        c(a["balance"] + 10 * bought == 1000, f"client {k}: account and product changed together", (a["balance"], bought))
        c(sum(q for _, q in p["grid"]) == bought, f"client {k}: product grid and stock changed together", (p["grid"][-3:], bought))
    stats = s.get("/stats").json()
    c(stats["stock"] + stats["sold"] == stats["start"], "orders and stock agree", stats)
    for p in products:
        seen_ids.add(p["id"])


def client(k, stop, log):
    r = random.Random(rnd.random())
    while not stop.is_set():
        x = r.random()
        try:
            if x < .5:
                a = s.post(f"/counters/k{k}", timeout=5)
                log[k].append(("inc", time.time(), a.status == 200))
            elif x < .75:
                n_sku[k] += 1
                sku = f"n{k}-{n_sku[k]}"
                log[k].append(("sku-sent", 0, sku))
                a = s.post("/products", json={"sku": sku, "title": "t", "stock": 1}, timeout=5)
                if a.status == 201:
                    log[k].append(("sku", time.time(), sku))
                    pid = a.json()["id"]
                    if pid in seen_ids: log[k].append(("reused", 0, pid))
                    seen_ids.add(pid)
            else:
                a = s.post(f"/products/{prod[f'own{k}']}/buy", json={"qty": r.randint(1, 3)}, token=toks[k], timeout=5)
        except Exception:
            pass
        if s.proc.poll() is not None:
            return


# --- kill -9 under load ---
for cycle in range(cycles):
    stop, log = threading.Event(), [[] for _ in range(K)]
    T = [threading.Thread(target=client, args=(k, stop, log)) for k in range(K)]
    [t.start() for t in T]
    time.sleep(rnd.uniform(0.05, 1.0))
    t_kill = time.time()
    os.killpg(s.proc.pid, signal.SIGKILL); s.proc.wait()
    stop.set(); [t.join() for t in T]
    try:
        s.start()
    except Fail as e:
        c(False, f"cycle {cycle}: the service starts after kill -9", str(e)); break
    verify(t_kill, log)
    reused = [x for kk in range(K) for kind, _, x in log[kk] if kind == "reused"]
    c(not reused, f"cycle {cycle}: no id given twice", reused)
print(f"{cycles} kills under load; counters {counter}")

# --- kill -9 while the service starts, after much history (the file may be rewritten then) ---
def history(name):
    """As many changes of one row as there are rows, twice, and more: enough for a rewrite."""
    st = s.get("/stats").json()
    n = 2 * (st["products"] + st["orders"] + 2 * st["accounts"] + len(st["counters"])) + (3000 if quick else 30000)
    def hammer():
        import http.client
        h = http.client.HTTPConnection("127.0.0.1", s.port, timeout=10)
        for _ in range(n // 6):
            h.request("POST", f"/counters/{name}"); h.getresponse().read()
    T = [threading.Thread(target=hammer) for _ in range(6)]
    [t.start() for t in T]; [t.join() for t in T]
    return n


def everything():
    return (s.get("/counters").json(), s.get("/products").json(), s.get("/accounts").json(), s.get("/blobs").json())


s.put("/blobs/big", data="x" * 200000)
for i in range(3 if quick else 6):
    n = history(f"history{i}")
    want = everything()
    s.stop()
    size = sum(p.stat().st_size for p in Path(s.dir).rglob("*") if p.is_file())
    t0 = time.time(); s.start(); startup = time.time() - t0      # a start that may rewrite the file
    c(everything() == want, f"round {i}: a start after {n} changes keeps everything", "")
    size2 = sum(p.stat().st_size for p in Path(s.dir).rglob("*") if p.is_file())
    n = history(f"again{i}")
    want = everything()
    s.stop()
    for j in range(5 if quick else 15):
        p = subprocess.Popen([prog, "0", s.dir], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, start_new_session=True)
        time.sleep(rnd.uniform(0, max(startup, 0.02) * 1.5))
        os.killpg(p.pid, signal.SIGKILL); p.wait()
    s.start()
    c(everything() == want, f"round {i}: kill -9 during start changes nothing", "")
    print(f"round {i}: start took {startup:.2f} s, data {size >> 10} -> {size2 >> 10} KB; killed {j + 1} starts")

# --- damaged and unusual data files ---
def files(d):
    return sorted((p for p in Path(d).rglob("*") if p.is_file()), key=lambda p: p.stat().st_size)


def fresh():
    x = start(prog)
    for i in range(5):
        x.post("/counters/a")
    x.post("/products", json={"sku": "keep", "title": "k", "stock": 3})
    return x


def starts(x):
    try:
        x.start(); return True
    except Fail as e:
        x.why = str(e); return False


x = fresh(); x.post("/counters/last"); x.stop()
big = files(x.dir)[-1]; data = big.read_bytes()
for cut in sorted({1, 2, 5, 17, len(data.rstrip(b"\n").rsplit(b"\n", 1)[-1])}):   # a torn last write
    big.write_bytes(data[:-cut])
    ok = starts(x)
    c(ok, f"a file cut by {cut} bytes at the end: the service starts", getattr(x, "why", ""))
    if ok:
        ctr = x.get("/counters").json()
        c(ctr.get("a") == 5 and ctr.get("last") in (None, 1), f"cut by {cut}: only the last change may be missing", ctr)
        x.stop()
    big.write_bytes(data)
x.close()

x = fresh(); x.stop(); big = files(x.dir)[-1]
with open(big, "ab") as f: f.write(b"\0" * 4096)        # a power failure can leave zeros at the end
ok = starts(x)
c(ok, "zeros after the last line: the service starts", getattr(x, "why", ""))
if ok:
    c(x.get("/counters").json() == {"a": 5}, "zeros after the last line: nothing is lost", x.get("/counters").json())
    c(x.post("/counters/a").text == "6", "and it goes on writing", "")
    x.restart(); c(x.get("/counters").json() == {"a": 6}, "and the new change is read back after the zeros", x.get("/counters").json())
x.close()

x = start(prog); x.stop()
for p in files(x.dir): p.write_bytes(b"")
c(starts(x), "empty data files: the service starts", getattr(x, "why", ""))
if x.proc.poll() is None: c(x.get("/counters").json() == {}, "with empty tables", x.get("/counters").text)
x.close()

x = fresh(); x.stop()
for p in files(x.dir): p.chmod(0o400)
ok = starts(x)
if os.geteuid() == 0: print("left out: a data file that cannot be written (root can write every file)"); [p.chmod(0o600) for p in files(x.dir)]
elif ok:      # starting is allowed, but a change that cannot be stored must not be confirmed
    a = x.post("/counters/a")
    c(a.status >= 500 or a.status == 0, "read-only file: a change is not confirmed", a.status)
    x.stop(); [p.chmod(0o600) for p in files(x.dir)]
    c(starts(x) and x.get("/counters").json().get("a") == 5, "read-only file: nothing confirmed was lost", "")
else:
    c("permission" in x.why.lower() or "read" in x.why.lower(), "read-only file: the message says why", x.why)
    [p.chmod(0o600) for p in files(x.dir)]
x.close()

x = fresh(); x.stop(); big = files(x.dir)[-1]
lines = big.read_bytes().split(b"\n")
big.write_bytes(b"\n".join(lines[:1] + [b"GARBAGE"] + lines[1:]))
ok = starts(x)
if ok:
    c(x.get("/counters").json() == {"a": 5}, "garbage in the middle: if it starts, then with all data", x.get("/counters").json())
else:       # refusing to start is right; how clear the message is, is checked in found/06
    c("stopped at start" in x.why, "garbage in the middle: the service refuses to start", x.why[:300])
x.close()

# --- a big data file ---
mb = int(opt.get("big-mb", 20 if quick else 200))
x = start(prog)
blob = "y" * 900000
for i in range(mb):
    x.put(f"/blobs/b{i % 50}", data=blob)
want = x.get("/blobs").json()
x.stop()
size = sum(p.stat().st_size for p in files(x.dir))
t0 = time.time(); ok = starts(x); took = time.time() - t0
c(ok, f"a data directory of {size >> 20} MB: the service starts", getattr(x, "why", ""))
if ok:
    c(x.get("/blobs").json() == want, "with all data", "")
    status = f"/proc/{x.proc.pid}/status" # only on Linux
    rss = int([l for l in open(status) if l.startswith("VmHWM")][0].split()[1]) // 1024 if os.path.exists(status) else "?"
    print(f"data {size >> 20} MB (rows {min(mb, 50) * len(blob) >> 20} MB): start {took:.1f} s, peak memory {rss} MB")
    c(took < 30, "it starts within 30 seconds", took)
x.close()
s.close()
c.done()
