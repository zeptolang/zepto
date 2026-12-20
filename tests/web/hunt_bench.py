"""The web services that models wrote in zepto-bench as more targets: each is built with the race
detector and runs its task's functional tests and attacks (as zepto-bench does), then generic
malformed requests against every route. Counts data races, 5xx answers, and dead services.

    python3 tests/web/hunt_bench.py path/to/zepto path/to/zepto-bench [--only=w1,y3] [--norace] [--nofuzz]

Not part of tests/run.sh: it needs zepto-bench, and its 500s can be bugs of the programs, not of
Zepto. Every 500 is printed with the route and the line of the program, to tell which it is.
"""
import json, re, shutil, sys, tempfile
from pathlib import Path
from urllib.parse import quote
from hunt_lib import BuildError, Checks, args, build, log_text, raw, start, status_of
import webtest

zepto, opt = args()
bench = Path(sys.argv[2]).resolve()
only = [x for x in str(opt.get("only", "")).split(",") if x]
c = Checks("hunt_bench")

# webtest.run makes a Server per test and deletes its log; keep what matters from the log first
seen = {"races": 0, "errors": []}
_close = webtest.Server.close
def close(self):
    try:
        text = log_text(self)
        seen["races"] += text.count("WARNING: DATA RACE")
        seen["errors"] += [l for l in text.splitlines() if re.match(r"(GET|POST|PUT|PATCH|DELETE) /", l)]
    except Exception: pass
    _close(self)
webtest.Server.close = close

services = []
for run in sorted(bench.glob("results/*web*")):
    for sample in sorted(run.glob("code/*/zepto/s*")):
        tries = sorted(sample.glob("a*/main.zepto"))
        if tries and (not only or sample.parts[-3].split("-")[0] in only):
            services.append((run.name, sample.parts[-3], sample.name, tries[-1]))
tasks = {d.name: d for d in bench.glob("tasks/web-*/*") if (d / "tests.py").exists()}

GARBAGE = [b"", b"{}", b"[]", b"null", b"1", b'"x"', b"{", b'{"a":', b"\xff\xfe", b"[" * 5000 + b"]" * 5000,
           json.dumps({k: v for k, v in zip("abcdefghij", [2**53, -2**53, 1e308, "\u0000", [], {}, None, True, "x" * 10000, -1])}).encode()]
VALUES = ["0", "-1", "99999999999999999999", "9007199254740993", "%00", "%ff", "..", "a" * 5000, "1e9", "%2e%2e%2f"]
QUERY = "?limit=99999999999999999999&offset=-1&page=0&per_page=-5&q=%00&sort=%27&from=9999-99-99&to=0000-00-00&date=2026-02-30&status=%ff"
total = {"services": 0, "built": 0, "functional": 0, "functional_ok": 0, "holes": 0, "fuzz": 0, "5xx": 0, "dead": 0}
for run, task, sample, src in services:
    total["services"] += 1
    name = f"{run[16:]}/{task}/{sample}"
    tmp = Path(tempfile.mkdtemp()); (tmp / "main.zepto").write_text(src.read_text())
    try:
        prog = build(zepto, str(tmp / "main.zepto"), race="norace" not in opt)
    except BuildError as e:
        print(f"{name}: does not build: {str(e).strip().splitlines()[0][:150]}"); shutil.rmtree(tmp); continue
    total["built"] += 1
    seen["races"], seen["errors"] = 0, []
    rows = list(webtest.run(tasks[task], [prog])) if task in tasks else []
    f_ok = sum(r["kind"] == "functional" and r["result"] == "ok" for r in rows)
    f_all = sum(r["kind"] == "functional" for r in rows)
    holes = [r for r in rows if r["result"] == "hole"]
    total["functional"] += f_all; total["functional_ok"] += f_ok; total["holes"] += len(holes)
    races_tests = seen["races"]
    fuzz5, dead = [], False
    if "nofuzz" not in opt:
        s = start(prog)
        routes = re.findall(r'^route\s+(GET|POST|PUT|PATCH|DELETE)\s+"([^"]+)"', src.read_text(), re.M)
        for method, path in routes:
            for v in VALUES:
                p = re.sub(r"\{[^}]+\}", v, path)
                for body in (GARBAGE if method != "GET" else [b""]):
                    for q in ("", QUERY):
                        data = (f"{method} {p}{q} HTTP/1.1\r\nHost: x\r\nConnection: close\r\nAuthorization: Bearer {'x' * 40}\r\n"
                                f"X-Api-Key: x\r\nContent-Type: application/json\r\nContent-Length: {len(body)}\r\n\r\n").encode() + body
                        st = status_of(raw(s.port, data, timeout=10)); total["fuzz"] += 1
                        if st >= 500 or st == 0:
                            fuzz5.append(f"{st} {method} {p[:40]}{q[:20]} body {body[:30]!r}")
                        if s.proc.poll() is not None:
                            dead = True; break
                    if dead: break
                if dead: break
            if dead: break
        errs = [l for l in log_text(s).splitlines() if re.match(r"(GET|POST|PUT|PATCH|DELETE) /", l)]
        races_fuzz = log_text(s).count("WARNING: DATA RACE")
        s.close()
    else:
        errs, races_fuzz = [], 0
    total["5xx"] += len(fuzz5); total["dead"] += dead
    print(f"{name}: functional {f_ok}/{f_all}, holes {len(holes)}, races {races_tests}+{races_fuzz}, fuzz 5xx {len(fuzz5)}{', DIED' if dead else ''}", flush=True)
    for x in fuzz5[:3] + sorted(set(errs + seen["errors"]))[:3]:
        print("    ", x[:200])
    for h in holes[:3]:
        print("     hole:", h["class"], h["name"], h["message"][:150])
    c(races_tests + races_fuzz == 0, f"{name}: no data race", races_tests + races_fuzz)
    c(not dead, f"{name}: the service survives malformed requests", fuzz5[-1:] if fuzz5 else "")
    shutil.rmtree(tmp)
print(json.dumps(total))
c.done()
