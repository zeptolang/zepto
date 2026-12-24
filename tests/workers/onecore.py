#!/usr/bin/env python3
"""The price of single operations on a table at one core: instructions, cycles and memory of several builds of onecore/main.zepto (macOS counts them).
  onecore.py A=PROGRAM B=PROGRAM... [--rows 1000,100000,1000000] [--rounds 3]
Prints instructions for each operation (the smallest of the rounds; a row for kind and scan) and B / A. Build with a runtime without fsync."""
import argparse, ctypes, http.client, os, re, shutil, socket, subprocess, sys, tempfile, time
import ends
lib = ctypes.CDLL("/usr/lib/libproc.dylib")

def spent(pid):
    b = (ctypes.c_uint64 * 64)()
    if lib.proc_pid_rusage(pid, 4, ctypes.byref(b)): raise OSError("no such process")
    return b[31], b[32]

def footprint(pid):
    m = re.search(r"Footprint:\s*([\d.]+)\s*(KB|MB|GB)", subprocess.run(["footprint", "-p", str(pid)], capture_output=True, text=True).stdout)
    return float(m[1]) * {"KB": 1 / 1024, "MB": 1, "GB": 1024}[m[2]]

def one(program, rows, seed):
    folder = ends.temp("onecore-"); s = socket.socket(); s.bind(("127.0.0.1", 0)); port = s.getsockname()[1]; s.close()
    p = subprocess.Popen([os.path.abspath(program), str(port), folder], stderr=subprocess.DEVNULL, stdout=subprocess.DEVNULL); got, said = {}, []
    try:
        for _ in range(400):
            try: c = http.client.HTTPConnection("127.0.0.1", port, timeout=300); c.request("GET", "/health"); c.getresponse().read(); break
            except OSError: time.sleep(.02)
        def ask(path):
            c.request("POST", path); r = c.getresponse(); b = r.read()
            if r.status != 200: raise SystemExit(f"{path}: {r.status} {b[:200]}")
            said.append(b)
        def measure(name, paths, per):
            a = spent(p.pid)
            for x in paths: ask(x)
            b = spent(p.pid); got[name] = ((b[0] - a[0]) / per, (b[1] - a[1]) / per)
        each = min(rows, 1000)
        measure("add", [f"/add?from={i}&n={each}&rows={rows}" for i in range(0, rows, each)], rows)
        got["MB"] = (footprint(p.pid),) * 2
        for name, n in (("get", 1000), ("find", 1000), ("owner", 1000), ("change", 1000), ("move", 1000), ("sort", 1000), ("cut", min(1000, rows // 10))):
            measure(name, [f"/{name}?seed={seed + i}&n={n}&rows={rows}" for i in range(20 if name != "cut" else 5)], n * (20 if name != "cut" else 5))
        for name, turns in (("kind", 5), ("scan", 3)): measure(name, [f"/{name}?seed=0&n={turns}&rows={rows}"], rows * (1 if name == "kind" else turns))
    finally: p.kill(); p.wait(); shutil.rmtree(folder)
    return got, said

ap = argparse.ArgumentParser(); ap.add_argument("program", nargs="+"); ap.add_argument("--rows", default="1000,100000,1000000"); ap.add_argument("--rounds", type=int, default=3); a = ap.parse_args()
names = [x.split("=", 1) for x in a.program]
for rows in map(int, a.rows.split(",")):
    all_ = {n: [] for n, _ in names}; first = None
    for r in range(a.rounds):
        for n, prog in names:
            got, said = one(prog, rows, 7); all_[n].append(got); first = first or said
            if said != first: raise SystemExit(f"{n}: other answers")
    print(f"{rows} rows, load {os.getloadavg()[0]:.0f}")
    for k in all_[names[0][0]][0]:
        i, cyc = [min(g[k][0] for g in all_[n]) for n, _ in names], [min(g[k][1] for g in all_[n]) for n, _ in names]
        print(f"  {k:7}" + "".join(f" {x:9.1f}" for x in i) + (f"   {i[1] / i[0]:.3f}  cycles {cyc[1] / cyc[0]:.3f}" if len(names) > 1 and k != "MB" else f"   {i[-1] / i[0]:.3f}"), flush=True)
