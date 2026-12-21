#!/usr/bin/env python3
"""Memory must not grow over millions of changes: rows with texts, lists, maps and structs of changing size (model/main.zepto),
all rows changed again and again, then deleted and added again; then one row with a list of 100,000 texts changed 3,000 times in one
request, in three ways. Prints the memory along the way and the runtime's totals.
  churn.py SERVICE [--rows 20000] [--changes 4000000] [--port 8640] [--dir D] [--each 5000] [--turns 30]
The last line is CHURN OK if the memory for each byte in the rows is at most 5% more in the second half than in the first, and if at the end the
tables have at most 32 MB more of the system than twice what is in use (up to 16 MB may wait for the next collection), and if one
request never takes more than 100 MB."""
import argparse, http.client, json, os, re, shutil, signal, subprocess, sys, tempfile, threading, time

ap = argparse.ArgumentParser(); ap.add_argument("service"); ap.add_argument("--rows", type=int, default=20000); ap.add_argument("--changes", type=int, default=4000000)
ap.add_argument("--port", type=int, default=8640); ap.add_argument("--dir"); ap.add_argument("--each", type=int, default=5000); ap.add_argument("--turns", type=int, default=30); ap.add_argument("--again", type=int, default=3000); a = ap.parse_args()
folder = tempfile.mkdtemp(dir=a.dir); t0 = time.time()
p = subprocess.Popen([os.path.abspath(a.service), str(a.port), folder], stderr=subprocess.PIPE, env={**os.environ, "ZEPTO_GC_STATS": "1"})

def memory():
    if sys.platform == "darwin":
        m = re.search(r"Footprint:\s*([\d.]+)\s*(KB|MB|GB)", subprocess.run(["footprint", "-p", str(p.pid)], capture_output=True, text=True).stdout)
        return float(m[1]) * {"KB": 1 / 1024, "MB": 1, "GB": 1024}[m[2]]
    return int(re.search(r"VmRSS:\s*(\d+)", open(f"/proc/{p.pid}/status").read())[1]) / 1024

def ask(c, path, body=None, method="POST"):
    c.request(method, path, None if body is None else json.dumps(body), {"Content-Type": "application/json"}); r = c.getresponse(); b = r.read()
    if r.status not in (200, 201): raise Exception(f"{path}: {r.status} {b[:300]}")
    return json.loads(b)

ok = False
try:
    for _ in range(200):
        try: c = http.client.HTTPConnection("127.0.0.1", a.port, timeout=120); c.request("GET", "/health"); c.getresponse().read(); break
        except OSError: time.sleep(.05)
    ask(c, "/run", [{"k": "team", "s": f"team {i}"} for i in range(50)])
    for i in range(0, a.rows, 500): ask(c, "/run", [{"k": "doc", "id": j % 50 + 1, "s": f"key {j}", "t": f"title {j}", "n": j % 100} for j in range(i, i + 500)])
    seen = []; done = 0; part = 0
    print(f"{a.rows} rows: {memory():.1f} MB")
    while done < a.changes:
        assert ask(c, f"/churn?n={a.each}&seed={done * 31 + 7}&rows={a.rows}") == a.rows
        done += a.each
        if done >= (part + 1) * a.changes / 10: part += 1; m, n = memory(), ask(c, "/size", method="GET") / 2**20; seen.append(m / n); print(f"{done} changes, {time.time() - t0:.0f} s: {m:.1f} MB for {n:.1f} MB in the rows", flush=True)
    for k in range(a.turns):
        ask(c, f"/turnover?n={a.rows}")
        if k % 8 == 3: print(f"every row deleted and added {k + 1} times: {memory():.1f} MB", flush=True)
    print(f"every row deleted and added {a.turns} times, {time.time() - t0:.0f} s: {memory():.1f} MB")
    d = json.loads(ask(c, "/run", [{"k": "doc", "id": 1, "s": "long", "t": "long"}])[0]); ask(c, "/run", [{"k": "tags", "id": d, "n": 100000, "s": "t"}])
    before = most = memory()
    for way in range(3):
        t = threading.Thread(target=ask, args=(c, f"/again?id={d}&times={a.again}&way={way}")); t.start()
        while t.is_alive(): most = max(most, memory()); t.join(.05)
    alone = most - before
    print(f"one row of 100,000 texts changed 3 x {a.again} times, each in one request: {alone:.1f} MB more at most")
    p.send_signal(signal.SIGTERM); err = p.communicate(timeout=60)[1].decode(); print(err.strip())
    n = [int(x) for x in re.findall(r"\d+", next(l for l in err.splitlines() if l.startswith("tables:")))]
    ok = max(seen[5:]) <= max(seen[1:5]) * 1.05 and n[3] <= n[0] * 2 + (32 << 20) and alone < 100
    print(f"the tables: {n[0] / 2**20:.1f} MB in use of {n[3] / 2**20:.1f} MB of the system at the end, {n[1] / 2**20:.1f} MB at most")
finally:
    if p.poll() is None: p.kill()
    shutil.rmtree(folder, ignore_errors=True)
print("CHURN OK" if ok else "CHURN FAILED"); sys.exit(not ok)
