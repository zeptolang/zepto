"""every SECONDS { ... }: work on a schedule while serve runs. A run behaves like a route that changes
tables (alone, undone when it fails, fetch only first); a failure is logged and the next run comes as
planned; `zepto test` does not run the blocks; bad periods and places are refused. Also with the race
detector.

    python3 tests/web/test_every.py path/to/zepto
"""
import os, subprocess, tempfile, time
from hunt_lib import Checks, args, build, log_text, races, start

PROGRAM = r'''
table Tick { at: int }
table Bad { x: int }
table Fetched { status: int }

let PERIOD = 0.3
let runs = 0
let fails = 0

every PERIOD {
    runs += 1
    Tick.add(at=now_ms())
}

every 0.2 {
    Bad.add(x=1)
    fails += 1
    fail("this block always fails")
}

every 1 {
    let r = fetch(f"http://127.0.0.1:{args()[0]}/health")
    Fetched.add(status=r.status)
}

route GET "/stats" () -> {str: int} {
    return {"ticks": len(Tick), "runs": runs, "bad": len(Bad), "fails": fails, "fetched": len(Fetched)}
}

route GET "/health" () -> str { return "ok" }

test "every does not run in tests" {
    let t = now_ms()
    while now_ms() - t < 700 {}
    assert len(Tick) == 0 and runs == 0
}

fn main() {
    serve(port=int(args()[0]), data=args()[1])
}
'''

REFUSED = [   # source, words of the message
    ('every "often" {\n    print(1)\n}\n', "float"),
    ('every {\n    print(1)\n}\n', "expected the number of seconds"),
    ('fn f() {\n    every 3 {\n        print(1)\n    }\n}\n', ""),
    ('every 3 {\n    call("GET", "/")\n}\n', "call"),
]


def run(zepto, *a, src):
    with tempfile.TemporaryDirectory() as d:
        p = os.path.join(d, "p.zepto")
        open(p, "w").write(src)
        r = subprocess.run([zepto, *a, p], capture_output=True, text=True, timeout=300)
        return r.returncode, r.stdout + r.stderr, open(p).read()


def main():
    zepto, _ = args()
    zepto = os.path.abspath(zepto)
    c = Checks("test_every")
    for race in (False, True):
        tag = " (race detector)" if race else ""
        s = start(build(zepto, PROGRAM, race=race))
        t0 = time.time()
        time.sleep(2.2)
        st = s.get("/stats").json()
        alive = time.time() - t0
        c(st["ticks"] == st["runs"] and 4 <= st["runs"] <= alive / 0.3 + 1, "every 0.3 s ran about every 0.3 s" + tag, (st, round(alive, 2)))
        c(st["bad"] == 0 and st["fails"] >= 5, "a failing run is undone and the next one still comes" + tag, st)
        c(st["fetched"] >= 1, "a block may fetch before it changes a table" + tag, st)
        log = log_text(s)
        c("every (" in log and "this block always fails" in log and ".zepto:" in log, "a failure is logged with the place" + tag, log[-500:])
        s.restart()
        c(s.get("/stats").json()["ticks"] >= st["ticks"], "the rows of the blocks were stored" + tag)
        if race:
            c(races(s) == 0, "the race detector finds nothing" + tag, log_text(s)[-2000:])
        s.close()

    code, out, _ = run(zepto, "test", src=PROGRAM)
    c(code == 0 and "1 test, 0 failed" in out, "zepto test does not run the blocks", out)

    for src, words in REFUSED:
        code, out, _ = run(zepto, "check", src=src + '\nroute GET "/" () -> str { return "x" }\n\nfn main() {\n    serve(port=8000, data="d")\n}\n')
        c(code != 0 and words in out and "internal" not in out, f"refused: {src.splitlines()[0]}", out.strip())

    bad = PROGRAM.replace("let PERIOD = 0.3", "let PERIOD = 0.0")
    with tempfile.TemporaryDirectory() as d:
        b = build(zepto, bad)
        r = subprocess.run([b, "0", d], capture_output=True, text=True, timeout=30)
        c(r.returncode != 0 and "the period must be more than 0 seconds, not 0" in r.stderr, "a period of 0 stops the start", r.stderr)

    with tempfile.TemporaryDirectory() as d:   # a program of several files keeps its blocks
        open(os.path.join(d, "jobs.zepto"), "w").write("every 1 {\n    print(1)\n}\n")
        open(os.path.join(d, "main.zepto"), "w").write('fn main() {\n    serve(port=8000, data="d")\n}\n')
        r = subprocess.run([zepto, "emit", d], capture_output=True, text=True, timeout=300)
        c(r.returncode == 0 and "everyJob{" in r.stdout, "every in another file of a folder", r.stderr[-300:])

    code, out, text = run(zepto, "fmt", src="every   60*60   {\n  print(1)\n}\nfn main() {\n}\n")
    c(code == 0 and text.startswith("every 60 * 60 {\n    print(1)\n}\n"), "zepto fmt writes every in the standard style", text)
    c.done()


main()
