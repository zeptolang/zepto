"""Long mixed load on hunt.zepto, with memory, threads, descriptors and goroutines measured over time.
Run it through bin/heavy: it keeps several cores busy for many minutes.

    python3 tests/web/hunt_soak.py path/to/zepto [--minutes=15] [--clients=16] [--every=15] [--quick]

Phase 1 ("steady", 60% of the time): the number of rows stays the same (changes of existing rows,
reads, pages, failed routes, rows added and deleted again). After the first quarter (warm-up) the
memory must not grow: the fitted slope of RSS is below 3% of the mean per 10 minutes.
Phase 2 ("growth"): as phase 1, but --grow-rate=300 requests a second add rows (orders, products, counters). Memory must grow about
linearly with the rows: the cost per new row in the second half of the phase is at most three times that
of the first half.
At the end the clients leave; descriptors and goroutines must go back to about where they started.
Linux only (it reads /proc).
"""
import http.client, json, os, random, re, signal, statistics, threading, time
from pathlib import Path
from hunt_lib import Checks, args, build, log_text, start

zepto, opt = args()
quick = "quick" in opt
minutes = float(opt.get("minutes", 0.6 if quick else 15))
clients = int(opt.get("clients", 16))
every = float(opt.get("every", 3 if quick else 15))
c = Checks("hunt_soak")
os.environ["GOTRACEBACK"] = "all"            # so that SIGQUIT at the end lists every goroutine
os.environ["GODEBUG"] = "gctrace=1"          # the live heap after each collection, in the log
s = start(build(zepto, "hunt.zepto"))
pid = s.proc.pid


def proc():
    st = {l.split(":")[0]: l.split(":")[1].strip() for l in open(f"/proc/{pid}/status")}
    return int(st["VmRSS"].split()[0]) / 1024, int(st["Threads"]), len(os.listdir(f"/proc/{pid}/fd"))


def heap():
    """The live heap after the last garbage collection, from the gctrace lines in the log (MB)."""
    s.log.flush()
    with open(s.log.name, "rb") as f:
        f.seek(max(0, os.path.getsize(s.log.name) - 20000))
        found = re.findall(rb"\d+->\d+->(\d+) MB", f.read())
    return int(found[-1]) if found else 0


def disk():
    return sum(p.stat().st_size for p in Path(s.dir).rglob("*") if p.is_file()) / 2**20


base_fds, base_threads = proc()[2], proc()[1]
toks = []
for i in range(clients):
    s.post("/register", json={"name": f"soak{i}", "password": "password1"})
    toks.append(s.post("/login", json={"name": f"soak{i}", "password": "password1"}).json()["token"])
for i in range(200):
    s.post("/products", json={"sku": f"base{i}", "title": f"product {i}", "stock": 10**6, "tags": ["a", "b"][: i % 3]})
for i in range(50):
    s.post(f"/counters/base{i}")

phase = ["steady"]
rate = float(opt.get("grow-rate", 300))      # new rows per second in the growth phase, so that memory stays modest
added, grow_start = [0], [0.0]
stop = threading.Event()
counts = {"requests": 0, "unexpected": 0}
lat = []                       # (time, seconds) of a sample of requests
bad = []
lock = threading.Lock()


def client(k):
    r = random.Random(k)
    h = http.client.HTTPConnection("127.0.0.1", s.port, timeout=60)
    auth = {"Authorization": f"Bearer {toks[k]}", "Content-Type": "application/json"}
    n = 0
    while not stop.is_set():
        x, p = r.random(), r.randint(1, 200)
        growing = phase[0] == "growth" and added[0] < rate * (time.time() - grow_start[0])
        if growing:
            with lock: added[0] += 1
        if not growing:
            if x < .25: m, path, body, ok = "POST", f"/counters/base{r.randint(0, 49)}", None, {200}
            elif x < .40: m, path, body, ok = "PATCH", f"/products/{p}", {"title": f"t{r.randint(0, 9999)}", "tags": ["x"] * r.randint(0, 5)}, {200}
            elif x < .55: m, path, body, ok = "GET", f"/products/{p}", None, {200}
            elif x < .62: m, path, body, ok = "GET", f"/products/{p}/page", None, {200}
            elif x < .66: m, path, body, ok = "GET", "/products?limit=50", None, {200}
            elif x < .70: m, path, body, ok = "GET", "/stats", None, {200}
            elif x < .80: m, path, body, ok = "POST", f"/mess/{p}?how={r.choice(['fail'] * 30 + ['unique'] * 19 + ['index'])}", None, {418, 500, 409}
            elif x < .90:
                sku = f"tmp{k}-{n}"; n += 1
                h.request("POST", "/products", body=json.dumps({"sku": sku, "title": "tmp", "stock": 1}), headers=auth)
                a = h.getresponse(); b = a.read()
                if a.status != 201: bad.append(f"add {a.status} {b[:100]}"); continue
                m, path, body, ok = "DELETE", f"/products/{json.loads(b)['id']}", None, {204}
            elif x < .995: m, path, body, ok = "POST", "/json", {"a": [1, 2, {"b": "c" * r.randint(0, 2000)}]}, {200}
            else: m, path, body, ok = "POST", "/login", {"name": f"soak{k}", "password": "wrongpass1"}, {401}
        else:
            if x < .5: m, path, body, ok = "POST", f"/products/{p}/buy", {"qty": 1}, {201, 402, 409}
            elif x < .7: m, path, body, ok = "POST", "/products", {"sku": f"g{k}-{n}", "title": "grow " * 10, "stock": 5, "tags": ["t"] * 3}, {201}
            elif x < .8: m, path, body, ok = "POST", f"/counters/g{k}-{n}", None, {200}
            else: m, path, body, ok = "GET", f"/products/{p}", None, {200}
            n += 1
        t = time.perf_counter()
        try:
            h.request(m, path, body=json.dumps(body) if body is not None else None, headers=auth)
            a = h.getresponse(); a.read()
        except Exception as e:
            bad.append(f"{m} {path}: {e!r}"); h = http.client.HTTPConnection("127.0.0.1", s.port, timeout=60); continue
        d = time.perf_counter() - t
        with lock:
            counts["requests"] += 1
            if a.status not in ok:
                counts["unexpected"] += 1; bad.append(f"{m} {path} {a.status}")
            if counts["requests"] % 50 == 0: lat.append((time.time(), d))
    h.close()


samples = []


def sample(t0):
    rss, threads, fds = proc()
    st = s.get("/stats").json()
    rows = st["products"] + st["orders"] + st["accounts"] * 2 + len(st["counters"])
    now = time.time()
    recent = [d for t, d in lat if t > now - every]
    samples.append(dict(t=now - t0, phase=phase[0], rss=rss, heap=heap(), threads=threads, fds=fds, disk=disk(), rows=rows, req=counts["requests"],
                        p50=statistics.median(recent) * 1000 if recent else 0, p99=sorted(recent)[int(len(recent) * .99)] * 1000 if recent else 0))
    x = samples[-1]
    print(f"{x['t']:6.0f}s {x['phase']:6} rss {x['rss']:7.1f} MB  heap {x['heap']:5} MB  threads {x['threads']:3}  fds {x['fds']:4}  file {x['disk']:8.1f} MB  "
          f"rows {x['rows']:7}  requests {x['req']:9}  p50 {x['p50']:6.2f} ms  p99 {x['p99']:7.2f} ms", flush=True)


T = [threading.Thread(target=client, args=(k,)) for k in range(clients)]
t0 = time.time()
[t.start() for t in T]
end_steady, end = t0 + minutes * 60 * .6, t0 + minutes * 60
while time.time() < end:
    time.sleep(every)
    if time.time() >= end_steady and phase[0] == "steady":
        sample(t0); grow_start[0] = time.time(); phase[0] = "growth"
    sample(t0)
stop.set(); [t.join() for t in T]
time.sleep(3)
rss_after, threads_after, fds_after = proc()

# goroutines: a SIGQUIT makes Go print them all and stop
os.kill(pid, signal.SIGQUIT); s.proc.wait(10)
goroutines = log_text(s).count("\ngoroutine ")

steady = [x for x in samples if x["phase"] == "steady"]
warm = [x for x in steady if x["t"] >= steady[-1]["t"] * .25]
if len(warm) >= 3:
    ts, rs = [x["t"] for x in warm], [x["rss"] for x in warm]
    mt, mr = statistics.mean(ts), statistics.mean(rs)
    slope = sum((a - mt) * (b - mr) for a, b in zip(ts, rs)) / sum((a - mt) ** 2 for a in ts)
    per10 = slope * 600 / mr * 100
    print(f"steady phase after warm-up: RSS {min(rs):.1f}..{max(rs):.1f} MB, slope {slope * 60:.3f} MB/min = {per10:.2f}% per 10 min; "
          f"rows {warm[0]['rows']}..{warm[-1]['rows']}; file grew {warm[-1]['disk'] - warm[0]['disk']:.1f} MB "
          f"({(warm[-1]['disk'] - warm[0]['disk']) / ((warm[-1]['t'] - warm[0]['t']) / 60):.1f} MB/min)")
    c(per10 < 3, "memory does not grow while the number of rows stays the same", f"{per10:.2f}% per 10 min")
grow = [x for x in samples if x["phase"] == "growth"]
if len(grow) >= 4:
    half = len(grow) // 2
    def cost(a, b): return (b["rss"] - a["rss"]) * 2**20 / max(1, b["rows"] - a["rows"])
    c1, c2 = cost(grow[0], grow[half]), cost(grow[half], grow[-1])
    live = (grow[-1]["heap"] - grow[0]["heap"]) * 2**20 / max(1, grow[-1]["rows"] - grow[0]["rows"])
    print(f"growth phase: live heap {grow[0]['heap']} -> {grow[-1]['heap']} MB, {live:.0f} bytes of live heap per new row")
    print(f"growth phase: rows {grow[0]['rows']} -> {grow[-1]['rows']}, RSS {grow[0]['rss']:.1f} -> {grow[-1]['rss']:.1f} MB; "
          f"{c1:.0f} then {c2:.0f} bytes of RSS per new row; file {grow[-1]['disk']:.1f} MB")
    c(c2 <= 3 * max(c1, 200), "memory grows about linearly with the rows (GC steps allowed: at most 3 times)", (c1, c2))
print(f"after the clients left: threads {base_threads} -> {threads_after}, descriptors {base_fds} -> {fds_after}, "
      f"goroutines at the end {goroutines}, RSS {rss_after:.1f} MB; {counts['requests']} requests, {counts['unexpected']} unexpected answers")
c(fds_after <= base_fds + 5, "descriptors go back after the clients leave", (base_fds, fds_after))
c(goroutines < 30, "goroutines go back after the clients leave", goroutines)
c(counts["unexpected"] == 0 and not bad, "no unexpected answer under load", bad[:5])
s.close()
c.done()
