"""A route waits (sleep) in the middle of a method that reads a part of a row, while other requests change this row. The method keeps the
part as it was when the wait began, no change of anybody is lost, and after a restart the data is the same. Also when the wait fails, when
the method is left early, and with many requests at once."""
import json, os, shutil, subprocess, sys, tempfile, threading, time
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from hunt_lib import Checks
from webtest import Server

PROG = """
struct Conf {
    xs: [int] = []
    n: int = 0

    fn look(self, wait: fn(int) -> int) -> str {
        let a = str(self.xs)
        wait(1)
        let b = str(self.xs)
        wait(2)
        return f"{a} {b} {self.xs}"
    }

    fn add(self, k: int) -> int {
        self.xs.append(k)
        self.n += 1
        return self.n
    }
}

table Shop { conf: Conf, log: [str] = [] }

fn shop() -> Shop { return Shop.get(1)! }

route GET "/slow" () -> Events {
    let r = shop().conf.look((k: int) => {
        sleep(0.2)
        return 0
    })
    send(r)
}

route GET "/own" () -> Events {
    let r = shop().conf.look((k: int) => {
        shop().conf.add(k * 100)
        sleep(0.002)
        shop().conf.add(k * 1000)
        return 0
    })
    send(r)
}

route GET "/fails" () -> Events {
    let got = "none"
    try {
        got = shop().conf.look((k: int) => {
            try {
                sleep(0.002)
                shop().conf.add(7)
                fail("inner")
            } catch e {
                shop().log.append(e)
            }
            if k == 2 { fail("outer") }
            return 0
        })
    } catch e {
        shop().log.append(e)
    }
    shop().conf.add(8)
    send(got)
}

route GET "/leaves" () -> Events {
    fn inner(go: bool) -> str {
        for i in range(3) {
            shop().conf.look(if go and i == 1 { return "left" } else {
                (k: int) => {
                    sleep(0.002)
                    shop().conf.add(i)
                    return 0
                }
            })
        }
        return "end"
    }
    send(inner(true) + " " + inner(false))
}

route POST "/add/{k}" (k: int) -> int { return shop().conf.add(k) }
route POST "/new" () { Shop.add(conf=Conf([1])) }
route GET "/conf" () -> Conf { return shop().conf }
route GET "/log" () -> [str] { return shop().log }
route GET "/health" () -> str { return "ok" }
fn main() { serve(port=int(args()[0]), data=args()[1]) }
"""
c = Checks("16_held_while_waiting")
zepto = os.path.abspath(sys.argv[1])


def eq(what, got, want): c(got == want, what, f"{got!r}, expected {want!r}")


def sse(s, path):
    a = s.get(path)
    return a.text.strip() if a.status == 200 else (a.status, a.text)


def at_once(jobs):
    ts = [threading.Thread(target=j) for j in jobs]
    for t in ts: t.start()
    for t in ts: t.join()


def run(prog, way):
    s = Server([prog]).start()
    try:
        s.request("POST", "/new"); got = []
        t = threading.Thread(target=lambda: got.append(sse(s, "/slow"))); t.start()
        time.sleep(0.1); s.request("POST", "/add/5"); t.join()
        eq(f"{way}: what the method sees", got, ["data: [1] [1] [1]"])
        eq(f"{way}: the change of another request", s.get("/conf").json(), {"xs": [1, 5], "n": 1})
        eq(f"{way}: own changes", sse(s, "/own"), "data: [1, 5] [1, 5, 100] [1, 5, 100]")
        eq(f"{way}: own changes are in the row", s.get("/conf").json(), {"xs": [1, 5, 100, 1000, 200, 2000], "n": 5})
        eq(f"{way}: a wait and a failure", (sse(s, "/fails"), s.get("/log").json()), ("data: none", ["inner", "inner", "outer"]))
        eq(f"{way}: after the failure", s.get("/conf").json(), {"xs": [1, 5, 100, 1000, 200, 2000, 7, 7, 8], "n": 8})
        eq(f"{way}: left early", sse(s, "/leaves"), "data: left end")
        eq(f"{way}: after it was left", s.get("/conf").json()["xs"][9:], [0, 0, 0, 0, 1, 1, 2, 2])
        # each request adds a known number of elements: 4, 8 and 3, and the others 1
        paths = ["/own", "/leaves", "/fails", "/slow"]
        many = [lambda i=i: [sse(s, p) for p in paths[i % 4:]] for i in range(12)] + [lambda i=i: [s.request("POST", f"/add/{i}") for _ in range(30)] for i in range(4)]
        at_once(many)
        a = s.get("/conf").json(); n = 17 + 4 * 30 + 3 * (4 * 1 + 8 * 2 + 3 * 3)
        eq(f"{way}: every change of many requests", (len(a["xs"]), a["n"]), (n, n - 1))
        s.stop(); s.start()
        eq(f"{way}: the same after a restart", s.get("/conf").json(), a)
        c("panic" not in s.output() and "runtime error" not in s.output(), f"{way}: nothing went wrong", s.output()[-300:])
    finally:
        s.close()


ways = [("ordinary", [])]
system = Path(zepto).resolve().parent.parent.joinpath("lib/zepto/TARGET").read_text().strip()
if system == "darwin/amd64": print("left out: --release, it does not know Intel Macs")
elif shutil.which("clang") and (sys.platform == "darwin" or shutil.which("ld.lld")): ways.append(("release", ["--release"]))
else: print("left out: --release, there is no clang here")
with tempfile.TemporaryDirectory(prefix="t16-") as tmp:
    Path(tmp, "p.zepto").write_text(PROG)
    for way, more in ways:
        subprocess.run([zepto, "build", *more, f"{tmp}/p.zepto", "-o", f"{tmp}/{way}"], check=True)
        run(f"{tmp}/{way}", way)
c.done()
