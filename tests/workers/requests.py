#!/usr/bin/env python3
"""The price of a request at one core: instructions and cycles of the service of ../memory/service and of its journal process (macOS counts them).
  requests.py LOAD DATA ROWS NAME=PROGRAM[:WORKERS]... [--seconds 2] [--rounds 3]     LOAD, DATA: ../memory/load.c and data.c, built
A closed loop of 16 connections, one kind of request at a time; the smallest of the rounds; the last column: the last one / the first one."""
import argparse, ctypes, json, os, re, shutil, subprocess, sys, tempfile, time, urllib.request
import ends
ap = argparse.ArgumentParser(); ap.add_argument("load"); ap.add_argument("data"); ap.add_argument("rows", type=int); ap.add_argument("what", nargs="+"); ap.add_argument("--seconds", type=int, default=2); ap.add_argument("--rounds", type=int, default=3); ap.add_argument("--port", type=int, default=8790)
a = ap.parse_args(); lib = ctypes.CDLL("/usr/lib/libproc.dylib"); KINDS = {"one row": "100,0,0,0,0,0", "by unique value": "0,100,0,0,0,0", "rows of one owner": "0,0,100,0,0,0", "change": "0,0,0,100,0,0", "add": "0,0,0,0,100,0", "mixed": "60,15,5,12,4,4"}
def spent(pid):
    b = (ctypes.c_uint64 * 64)()
    return (0, 0) if lib.proc_pid_rusage(pid, 4, ctypes.byref(b)) else (b[31], b[32])
def all_of(p): return [sum(x) for x in zip(*[spent(q) for q in [p.pid] + [int(x) for x in subprocess.run(["pgrep", "-P", str(p.pid)], capture_output=True, text=True).stdout.split()]])]
def mb(pid): m = re.search(r"Footprint:\s*([\d.]+)\s*(KB|MB|GB)", subprocess.run(["footprint", "-p", str(pid)], capture_output=True, text=True).stdout); return float(m[1]) * {"KB": 1 / 1024, "MB": 1, "GB": 1024}[m[2]]
def one(program, workers, rows, mix):
    d = ends.temp("requests-"); shutil.copy(rows, d + "/tables.jsonl"); t = time.time()
    p = subprocess.Popen([os.path.abspath(program), str(a.port), d], env={**os.environ, "ZEPTO_WORKERS": workers}, stderr=subprocess.DEVNULL)
    try:
        while True:
            try: urllib.request.urlopen(f"http://127.0.0.1:{a.port}/count", timeout=60).read(); break
            except OSError:
                if p.poll() is not None: sys.exit(f"{program} has ended")
                time.sleep(.005)
        t = time.time() - t; start = all_of(p); m = mb(p.pid); before = start
        x = json.loads(subprocess.run([a.load, str(a.port), str(a.rows), "2", "16", "0", str(a.seconds), "0", mix, "1"], capture_output=True, text=True).stdout.splitlines()[0]); after = all_of(p)
        n = x["rps"] * a.seconds; return {"instructions": (after[0] - before[0]) / n, "cycles": (after[1] - before[1]) / n, "per second": x["rps"], "start": start[0], "start, s": t, "MB": m, "bad": x["s5"] + x["errors"]}
    finally: p.kill(); p.wait(); shutil.rmtree(d)
f = tempfile.NamedTemporaryFile(); f.write(subprocess.run([a.data, str(a.rows)], capture_output=True, check=True).stdout); f.flush()
who = [(w.split("=", 1)[0], *(w.split("=", 1)[1].rsplit(":", 1) if ":" in w else (w.split("=", 1)[1], "0"))) for w in a.what]; load = []; first = {}
print(f"{a.rows} rows" + "".join(f"{n:>26}" for n, _, _ in who))
for kind, mix in KINDS.items():
    rs = {n: [] for n, _, _ in who}
    for _ in range(a.rounds):
        for n, p, w in who: rs[n].append(one(p, w, f.name, mix)); load.append(os.getloadavg()[0])
    least = {n: {k: (max if k == "per second" else min)(r[k] for r in rs[n]) for k in rs[n][0]} for n in rs}; first = first or least; names = list(least)
    for k in ("instructions", "cycles", "per second"): print(f"{kind + ', ' + k:32}" + "".join(f"{least[n][k]:>14,.0f}" for n in names) + f"   {least[names[-1]][k] / least[names[0]][k]:.3f}", flush=True)
    if any(least[n]["bad"] for n in names): print("  errors:", {n: least[n]["bad"] for n in names})
for k in ("start", "start, s", "MB"): print(f"{'at the start: ' + k:32}" + "".join(f"{first[n][k]:>14,.2f}" for n in names) + f"   {first[names[-1]][k] / first[names[0]][k]:.3f}")
print(f"load {min(load):.0f} to {max(load):.0f}")
