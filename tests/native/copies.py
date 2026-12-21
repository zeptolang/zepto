#!/usr/bin/env python3
"""A `str` method that changes something makes its route one that changes something, also when an f-string, `print`, `str(...)`
or an html string calls it; and `row.by.get(k, [])` and `row.by.setdefault(k, [])` give copies. Both were wrong in 0.2.6 (the
second also in its Go build), so the answers are written down here.
    python3 tests/native/copies.py ZEPTO        (`ZEPTO build --native FILE -o OUT`)       the last line is COPIES OK or COPIES FAILED"""
import http.client, os, shutil, socket, subprocess, sys, tempfile, time
here = os.path.dirname(os.path.abspath(__file__)); tmp = tempfile.mkdtemp(); bad = 0
x, y = "!" + "x" * 20, "!" + "y" * 20
ROW = '{"id": 1, "seen": 3, "by": {"k": [1], "new": []}, "sm": {"k": [1]}, "deep": {"d": {"k": [1]}}}'
SEEN = "[" + ", ".join(f'"{s}"' for s in ["a" + x, "b" + x, "b" + x, "c" + x, "d" + x, "e" + x, "f" + x, "f" + x, "color" + y]) + "]"
STEPS = [("GET /f/a", "<a>"), ("GET /junk", None), ("GET /nested/b", "<b><b>"), ("GET /str/c", "<c>"), ("GET /junk", None), ("GET /map/d", "<d>"),
    ("GET /html/e", "<b>&lt;e&gt;</b>"), ("GET /print/f", "ok"), ("GET /enum", "c"), ("GET /junk", None), ("GET /junk", None), ("GET /seen", SEEN),
    ("POST /make", ""), ("GET /row", "seen 1"), ("GET /junk", None), ("GET /row", "seen 2"), ("GET /row", "seen 3"), ("GET /get", "51"), ("GET /get", "51"),
    ("POST /keep", ""), ("GET /junk", None), ("POST /change", "[51, 51, 50, 51] [{1, 9}]"), ("GET /junk", None), ("GET /show", ROW)]
def port():
    s = socket.socket(); s.bind(("127.0.0.1", 0)); p = s.getsockname()[1]; s.close(); return p
def ask(at, step):
    for i in range(200):  # until the service listens (or this machine has a free port again)
        c = http.client.HTTPConnection("127.0.0.1", at, timeout=20)
        try: c.connect(); break
        except OSError: time.sleep(.05)
    c.request(*step.split()); b = c.getresponse().read().decode("utf8", "replace"); c.close(); return b
def service(steps):
    global bad
    at = port(); p = subprocess.Popen([tmp + "/svc", str(at), tmp + "/data"], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    try:
        for step, want in steps:
            try: got = ask(at, step)
            except (OSError, http.client.HTTPException) as e: bad += 1; print(f"{step}: {e!r}, the service ended with {p.poll()}"); return
            if want is not None and got != want: bad += 1; print(f"{step}:\n  got  {got[:400]}\n  want {want[:400]}")
    finally: p.terminate(); p.wait()
b = subprocess.run([os.path.abspath(sys.argv[1]), "build", "--native", here + "/web/copies.zepto", "-o", tmp + "/svc"], capture_output=True, text=True)
if b.returncode: bad = 1; print(b.stdout + b.stderr)
else: service(STEPS); service([("GET /show", ROW)])  # and what the data file holds
shutil.rmtree(tmp); print("COPIES", "FAILED" if bad else "OK"); sys.exit(bad > 0)
