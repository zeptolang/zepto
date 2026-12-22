#!/usr/bin/env python3
"""One large table under a mixed load (service/main.zepto, gosvc/main.go): start-up, memory, pauses, throughput, latency.
  bench.py LOAD ROWS NAME=BINARY=DATAFILE... [--rate R] [--seconds S] [--rounds N] [--dir D] [--mix M] [--port P]
The servers take turns in every round. Closed loop first (throughput), then an open loop at R requests a second (latency
from the moment at which a request was due). Prints one JSON line per server and round, then the medians."""
import argparse, json, os, re, shutil, signal, statistics, subprocess, sys, tempfile, time, urllib.request

def usage(pid):
    if sys.platform != "darwin":
        t = open(f"/proc/{pid}/stat").read().rsplit(")", 1)[1].split()
        return int(t[21]) * os.sysconf("SC_PAGE_SIZE") / 1048576, (int(t[11]) + int(t[12])) / os.sysconf("SC_CLK_TCK")
    rss, cpu = subprocess.run(["ps", "-o", "rss=,time=", "-p", str(pid)], capture_output=True, text=True).stdout.split()
    s = 0.0
    for part in cpu.replace("-", ":").split(":"): s = s * 60 + float(part)
    return int(rss) / 1024, s

def footprint(pid):  # macOS: what the process really costs; Linux: RSS
    if sys.platform != "darwin": return usage(pid)[0]
    out = subprocess.run(["footprint", "-p", str(pid)], capture_output=True, text=True).stdout
    m = re.search(r"Footprint:\s*([\d.]+)\s*(KB|MB|GB)", out)
    return float(m[1]) * {"KB": 1 / 1024, "MB": 1, "GB": 1024}[m[2]] if m else usage(pid)[0]

def one(a, name, binary, data):
    folder = tempfile.mkdtemp(dir=a.dir)
    p = None
    try:
        to = os.path.join(folder, "items.jsonl" if "go" in name else "tables.jsonl")
        if data != "-": subprocess.run(["cp", *(["-c"] if sys.platform == "darwin" else []), data, to], check=True)
        t = time.time()
        p = subprocess.Popen([binary, str(a.port), folder], stderr=subprocess.PIPE, env={**os.environ, "ZEPTO_GC_STATS": "1"})
        while True:
            try: urllib.request.urlopen(f"http://127.0.0.1:{a.port}/health", timeout=600).read(); break
            except (ConnectionError, urllib.error.URLError):
                if p.poll() is not None: sys.exit(f"{name} ended: {p.stderr.read().decode()}")
                time.sleep(0.002)
        r = {"name": name, "rows": a.rows, "start_s": round(time.time() - t, 3), "load": round(os.getloadavg()[0], 1)}
        r["start_cpu_s"] = round(usage(p.pid)[1], 2)
        r["start_mb"] = round(footprint(p.pid))
        out = subprocess.Popen([a.load, str(a.port), str(a.rows), str(a.threads), str(a.conns), "1", str(a.seconds), f"0,{a.rate}", a.mix, "1"], stdout=subprocess.PIPE, text=True)
        before = r["start_cpu_s"]
        for kind in ("closed", "open"):
            x = json.loads(out.stdout.readline())
            after = usage(p.pid)[1]
            r[kind] = {"rps": x["rps"], "cpu_us": round((after - before) * 1e6 / (x["rps"] * (a.seconds + 1)), 1), **{f"{k}_{q}": x[k][q] for k in ("reads", "writes") for q in ("p50", "p99", "p999", "max")},
                       "s4": x["s4"], "bad": x["s5"] + x["errors"] + x["late"]}
            before = after
        r["end_mb"] = round(footprint(p.pid))
        p.send_signal(signal.SIGTERM)
        err = p.communicate(timeout=60)[1].decode()
        m = re.search(r"longest (?:pause )?(\d+) ns, p99 (\d+) ns, p50 (\d+) ns, all (?:pauses )?(\d+) ns", err)
        r["gc"] = {"n": int(re.search(r"gc: (\d+) coll", err)[1]), "max_ms": int(m[1]) / 1e6, "p99_ms": int(m[2]) / 1e6, "p50_ms": int(m[3]) / 1e6, "all_ms": round(int(m[4]) / 1e6)} if m else None
        return r
    finally:
        if p and p.poll() is None: p.kill(); p.wait()
        shutil.rmtree(folder)

def middle(rs):
    if isinstance(rs[0], dict): return {k: middle([r[k] for r in rs]) for k in rs[0]}
    if isinstance(rs[0], (int, float)): return round(statistics.median(rs), 3)
    return rs[0]

def main():
    q = argparse.ArgumentParser()
    q.add_argument("load"); q.add_argument("rows", type=int); q.add_argument("servers", nargs="+")
    q.add_argument("--rate", type=float, default=5000); q.add_argument("--seconds", type=float, default=8); q.add_argument("--rounds", type=int, default=1)
    q.add_argument("--dir", default=None); q.add_argument("--mix", default="60,15,5,12,4,4"); q.add_argument("--port", type=int, default=9310)
    q.add_argument("--threads", type=int, default=2); q.add_argument("--conns", type=int, default=16)
    a = q.parse_args()
    seen = {}
    for i in range(a.rounds):
        ss = a.servers if i % 2 == 0 else a.servers[::-1]
        for s in ss:
            r = one(a, *s.split("="))
            print(json.dumps(r), flush=True)
            seen.setdefault(r["name"], []).append(r)
    if a.rounds > 1:
        for rs in seen.values(): print("MEDIAN", json.dumps(middle(rs)))

main()
