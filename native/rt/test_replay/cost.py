#!/usr/bin/env python3
"""What recording costs: work per request, requests per second and p99 of the same service three ways, in turns: base (a
runtime without the hooks), off (hooks, not recording) and on (recording). In brackets: off against base, on against off.

  python3 native/rt/test_replay/cost.py --zc build/zc-mac --bench ../bench/bench --base build/rt_base.elf --only m01,s02 [--repeats 5]"""
import argparse, json, os, shutil, statistics, sys, tempfile
ap = argparse.ArgumentParser()
ap.add_argument("--zc", required=True); ap.add_argument("--bench", required=True); ap.add_argument("--base", required=True)
ap.add_argument("--only", default="m01,m08,s02,s05"); ap.add_argument("--repeats", type=int, default=5)
ap.add_argument("--seconds", type=float, default=0.8); ap.add_argument("--conns", type=int, default=16); ap.add_argument("--rows", type=int, default=200)
ap.add_argument("--rate", type=float, default=0.5, help="of the closed-loop speed, for p99")
A = ap.parse_args()
rt = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, A.bench); sys.dont_write_bytecode = True
import ctypes, subprocess
import run as B

def used(pid):
    """Instructions and cycles of a process, also in the kernel (macOS): on a busy computer the only steady numbers."""
    if sys.platform != "darwin": return 0, 0
    b = (ctypes.c_uint64 * 64)(); ctypes.CDLL(None).proc_pid_rusage(pid, 4, b)
    return b[31], b[32]

w = tempfile.mkdtemp(prefix="replay-cost-")
load = B.compile_load_binary(w + "/load")
names = [n for n in sorted(os.listdir(A.bench + "/services")) if any(n.startswith(x) for x in A.only.split(","))]
print(f"load {os.getloadavg()}")
for name in names:
    sc = json.load(open(f"{A.bench}/services/{name}/scenario.json")); app = {}
    for k, elf in (("base", A.base), ("off", rt + "/rt_arm64.elf")):
        app[k] = f"{w}/{name}-{k}"
        subprocess.run([A.zc, "build", f"{A.bench}/services/{name}/src", "-o", app[k], "--rt", elf], check=True)
    app["on"] = app["off"]
    up = url = None
    if "mock_server" in sc: up, url = B.start_mock_server(sc["mock_server"], load)
    seed = w + "/seed-" + name
    ctx, _ = B.prepare_seed_dir(app["base"], sc, seed, 1, A.rows, url)
    reqs = w + "/reqs-" + name
    B.write_requests_file(B.expand_load_requests(sc, ctx), reqs)
    res = {k: {"rps": [], "cpu": [], "ins": [], "cyc": [], "p50": [], "p99": []} for k in ("base", "off", "on")}; rate = None; kb = 0
    for r in range(A.repeats + 1):
        for k in (("base", "off", "on"), ("on", "off", "base"), ("off", "on", "base"))[r % 3]:
            data, rec = f"{w}/data", f"{w}/rec"
            for d in (data, rec): shutil.rmtree(d, ignore_errors=True)
            shutil.copytree(seed, data)
            s2 = dict(sc, env=dict(sc.get("env", {}), **({"ZEPTO_RECORD": rec} if k == "on" else {})))
            port = B.pick_free_port(); p, _ = B.start_server(app[k], port, data, s2, 1, url)
            try:
                c0 = B.proc_cpu_ms(p.pid); i0 = used(p.pid)
                a = B.invoke_load(load, port, reqs, A.conns, 2, 0.1, A.seconds, 0.0, 100 + r, 1)
                c1 = B.proc_cpu_ms(p.pid); i1 = used(p.pid)
                if rate is None: rate = max(50.0, a["rps"] * A.rate)
                b = B.invoke_load(load, port, reqs, A.conns, 2, 0.1, A.seconds, rate, 200 + r, 1)
            finally: B.stop_server_and_rusage(p)
            if r == 0: continue # warm up
            n = max(1, a.get("total_requests", a["requests"]))
            x = res[k]; x["ins"].append((i1[0] - i0[0]) / n); x["cyc"].append((i1[1] - i0[1]) / n); x["rps"].append(a["rps"]); x["cpu"].append((c1 - c0) / n * 1000); x["p50"].append(b["latency_us"]["p50"]); x["p99"].append(b["latency_us"]["p99"])
            if k == "on": kb = B.dir_size_bytes(rec) / 1024
    med = {k: {m: statistics.median(v) for m, v in x.items()} for k, x in res.items()}
    ratio = lambda a, b, m: statistics.median(y / max(x, 1e-9) for x, y in zip(res[b][m], res[a][m])) * 100 - 100
    f = lambda m, d: "/".join(f"{med[k][m]:.{d}f}" for k in ("base", "off", "on")) + f" ({ratio('off', 'base', m):+.1f}% {ratio('on', 'off', m):+.1f}%)"
    print(f"{name:13} instr {f('ins', 0)}  cycles {f('cyc', 0)}  cpu ms/1k {f('cpu', 2)}  rps {f('rps', 0)}  p99 us {f('p99', 0)}  {kb:.0f} KB", flush=True)
    if up: B.stop_mock_server(up)
print(f"load {os.getloadavg()}")
shutil.rmtree(w)
