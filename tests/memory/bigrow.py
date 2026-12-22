#!/usr/bin/env python3
"""What a change of one row costs when the row holds much (model/main.zepto, /again): milliseconds of processor time for each
change of an int, of an element of the list `tags` and of a text, many in one request, and for a request with one change.
  bigrow.py NAME=SERVICE...  [--port 8620]"""
import http.client, json, os, shutil, subprocess, sys, tempfile, time
port = int(sys.argv[sys.argv.index("--port") + 1]) if "--port" in sys.argv else 8620
for arg in [a for a in sys.argv[1:] if "=" in a]:
    name, exe = arg.split("=", 1); d = tempfile.mkdtemp(); p = subprocess.Popen([os.path.abspath(exe), str(port), d], stderr=subprocess.DEVNULL)
    c = http.client.HTTPConnection("127.0.0.1", port, timeout=100)
    def ask(path, body=None):
        c.request("POST" if path != "/health" else "GET", path, None if body is None else json.dumps(body), {"Content-Type": "application/json"} if body else {})
        r = c.getresponse(); b = r.read()
        if r.status >= 300: raise Exception(f"{path}: {r.status} {b[:200]}")
        return b
    def cpu():
        t = subprocess.run(["ps", "-o", "time=", "-p", str(p.pid)], capture_output=True, text=True).stdout.strip().replace("-", ":").split(":")
        return sum(float(x) * 60 ** i for i, x in enumerate(reversed(t)))
    try:
        for _ in range(200):
            try: ask("/health"); break
            except OSError: c.close(); time.sleep(.02)
        def cost(path, n): # milliseconds for each of n changes in a request
            t = cpu(); w = 0
            while cpu() - t < .25 and w < 4000: # cpu() is slow
                for _ in range(200 if n == 1 else 3): ask(path); w += 1
            return (cpu() - t) * 1000 / (n * w)
        fill = {"texts": lambda n: [{"k": "tags", "n": n, "s": "t"}], "map of lists": lambda n: [{"k": "by many", "n": n // 9 + 1, "s": "t"}], "structs": lambda n: [{"k": "part", "n": j, "s": f"part {j}", "t": "t"} for j in range(n)]}
        i = 0
        for what, size in (("texts", 10), ("texts", 1000), ("texts", 100000), ("map of lists", 10), ("map of lists", 1000), ("structs", 10), ("structs", 1000)):
            i += 1; ask("/run", [{"k": "team", "s": f"t{i}"}, {"k": "doc", "id": i, "s": f"k{i}", "t": f"t{i}"}]); ask("/run", [{**o, "id": i} for o in fill[what](size)])
            n = max(60, 300000 // size if size < 1000 else 1000000 // size); f = lambda way, n: cost(f"/again?id={i}&times={n}&way={way}", n)
            print(f"{name:5} {size:6} {what:12} in the row: int {f(0, n):.4f} ms, element of a list {f(1, n):.4f} ms, text {f(2, n):.4f} ms; a request that changes the int once {f(0, 1):.4f} ms", flush=True)
    finally: p.kill(); p.wait(); shutil.rmtree(d)
