#!/usr/bin/env python3
"""A sort takes twice the memory if there is plenty, because that is faster. Near the limit it has to do with less, and nobody sees
which way it was. usage: sorts.py path/to/zepto [--release]
Here is room for the list and as much again, but not for more, in main and in a route; the same in a service whose memory is full of
other things, where it is hard to say what one request holds; and one with much in its globals, where there is plenty."""
import http.client, os, re, socket, subprocess, sys, tempfile, time

here = os.path.dirname(os.path.abspath(__file__))
want = {"floats": 519660602, "odd": 870489161, "ints": 203116060}
bad = 0

def wrong(*what):
    global bad
    bad += 1
    print("FAIL sorts:", *what)

def run(exe, limit, *args, **env):
    return subprocess.run([exe, *map(str, args)], capture_output=True, text=True, timeout=300, env={**os.environ, "ZEPTO_MEMORY": limit, **env})

def service(exe, fills):  # what the first large sort is answered when the memory has been full, and what the service says
    with tempfile.TemporaryDirectory() as d, socket.socket() as s, open(d + "/log", "w+") as log:
        s.bind(("127.0.0.1", 0)); port = s.getsockname()[1]; s.close()
        p = subprocess.Popen([exe, str(port), d + "/data"], env={**os.environ, "ZEPTO_MEMORY": "64M"}, stderr=log)
        def ask(method, path):
            for _ in range(1000):
                try:
                    c = http.client.HTTPConnection("127.0.0.1", port, timeout=120); c.request(method, path); r = c.getresponse(); r.read()
                    return r.status
                except OSError: time.sleep(.01)
            return "nothing"
        try:
            for path in ["/keep?kb=10000"] * 2 + ["/fill?n=1000&size=2000"] * fills + ["/forget"]: ask("POST", path)
            ask("GET", "/sort?n=300&junk=30000&wait=0")
            got = ask("GET", "/sort?n=600000&junk=0&wait=0"); log.seek(0)
            return got, log.read()
        finally: p.kill(); p.wait()

with tempfile.TemporaryDirectory() as d:
    exe, full = d + "/sorts", d + "/full"
    for name, to in ("sorts", exe), ("sorts_full", full):
        subprocess.run([os.path.abspath(sys.argv[1]), "build", f"{here}/{name}.zepto", "-o", to] + sys.argv[2:], check=True)
    for how, limit in ("main", "36M"), ("main", "1G"), ("route", "72M"), ("route", "1G"):
        for kind, h in want.items():
            r = run(exe, limit, how, kind, 2000000)
            if (r.returncode, r.stdout) != (0, f"{h}\n" if how == "main" else f"200 {h}\n"):
                wrong(f"{how} {kind} with {limit}: exit {r.returncode}, {r.stdout[-300:]!r} {r.stderr[-300:]!r}")
    # Only the sort counts: append needs the old block and the new one, and what lies on the stack by chance decides whether they fit.
    sort = next(n for n, l in enumerate(open(here + "/sorts_full.zepto"), 1) if "xs.sort(" in l)
    for fills in 14, 15, 16, 17, 18:
        got, log = service(full, fills)
        if got != 200 and (got != 500 or f"sorts_full.zepto:{sort}\n" in log): wrong(f"with 64M, after {fills} times /fill: {got} {log[-300:]!r}")
    # a million ints: 8 MB for the copy, 16 to sort it the fast way, 8 the other way
    made = [int(re.search(r"(\d+) bytes allocated", run(exe, "384M", "beside", n, ZEPTO_GC_STATS="1").stderr)[1]) for n in (0, 20)]
    if made[1] - made[0] < 20 * 23000000: wrong("beside a large map a sort takes", (made[1] - made[0]) // 20, "bytes: not the fast way")
if bad: sys.exit(1)
print("SORTS OK")
