"""Many clients read and write at once; the service is built with Go's race detector (ZEPTO_RACE=1 zepto build ...).
Every answer must be consistent: a route sees all changes of another route or none.

    python3 tests/web/test_parallel.py SERVICE        SERVICE: the compiled store.zepto
"""
import http.client, os, random, sys, threading, time
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from webtest import Server
s = Server([os.path.abspath(sys.argv[1])]).start()
ids = [s.post("/items", json={"name": f"n{i}", "group": i % 3, "tags": ["x"]}).json()["id"] for i in range(20)]
end, bad, n, incs = time.time() + 12, [], [0] * 16, [0] * 16
class Client:
    """One open connection for many requests: with a new one each time, macOS runs out of ports after 16,000."""
    def __init__(self): self.c = http.client.HTTPConnection("127.0.0.1", s.port, timeout=20)
    def __call__(self, method, path):
        self.c.request(method, path); a = self.c.getresponse()
        return a.status, a.read().decode()
def client(k):
    try: work(k)
    except Exception as e: bad.append(f"client {k} stopped: {e!r}")
def work(k):
    r, ask = random.Random(k), Client()
    while time.time() < end:
        n[k] += 1; i = r.choice(ids)
        if k % 4 == 0:
            status, text = ask("POST", f"/inc/{i}"); incs[k] += status == 200
            if status != 200: bad.append(f"{status} {text}")
        elif k % 4 == 1:
            status, text = ask("POST", f"/mess/{i}?how=" + r.choice(["fail", "crash"]))     # always undone
            if status not in (418, 500): bad.append(f"{status} {text}")
        else:
            status, text = ask("GET", r.choice(["/items", "/items?group=1", "/items?tag=x", "/events"]))
            if status != 200 or "~" in text or "renamed" in text or '"mess"' in text or '"tags": []' in text: bad.append(f"{status} {text[:300]}")
T = [threading.Thread(target=client, args=(k,)) for k in range(16)]; [t.start() for t in T]; [t.join() for t in T]
total = sum(x["n"] for x in s.get("/items").json()); log = s.output()
s.log.seek(0); races = s.log.read().count("DATA RACE"); s.close()
print(f"{sum(n)} requests, {sum(incs)} increments counted as {total}, {len(bad)} inconsistent answers, {races} data races")
if bad or races or total != sum(incs): print(log[-1500:], *bad[:3], sep="\n"); sys.exit(1)
