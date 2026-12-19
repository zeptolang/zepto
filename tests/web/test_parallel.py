"""Many clients read and write at once; the service is built with Go's race detector (ZEPTO_RACE=1 zepto build ...).
Every answer must be consistent: a route sees all changes of another route or none.

    python3 tests/web/test_parallel.py SERVICE        SERVICE: the compiled store.zepto
"""
import os, random, sys, threading, time
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from webtest import Server
s = Server([os.path.abspath(sys.argv[1])]).start()
ids = [s.post("/items", json={"name": f"n{i}", "group": i % 3, "tags": ["x"]}).json()["id"] for i in range(20)]
end, bad, n, incs = time.time() + 12, [], [0] * 16, [0] * 16
def client(k):
    r = random.Random(k)
    while time.time() < end:
        n[k] += 1; i = r.choice(ids)
        if k % 4 == 0:
            a = s.post(f"/inc/{i}"); incs[k] += a.status == 200
        elif k % 4 == 1:
            a = s.post(f"/mess/{i}?how=" + r.choice(["fail", "crash"]))     # always undone
            if a.status not in (418, 500): bad.append(a.text)
        else:
            l = s.get(r.choice(["/items", "/items?group=1", "/items?tag=x", "/events"]))
            if l.status != 200 or "~" in l.text or "renamed" in l.text or '"mess"' in l.text or '"tags": []' in l.text: bad.append(l.text[:300])
T = [threading.Thread(target=client, args=(k,)) for k in range(16)]; [t.start() for t in T]; [t.join() for t in T]
total = sum(x["n"] for x in s.get("/items").json()); log = s.output()
s.log.seek(0); races = s.log.read().count("DATA RACE"); s.close()
print(f"{sum(n)} requests, {sum(incs)} increments counted as {total}, {len(bad)} inconsistent answers, {races} data races")
if bad or races or total != sum(incs): print(bad[:2], log[-3000:]); sys.exit(1)
