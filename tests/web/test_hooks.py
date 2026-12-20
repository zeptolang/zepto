"""The switches of the runtime tests (ZEPTO_TEST_KILL, ZEPTO_TEST_FSYNC, ZEPTO_TEST_SECONDS, ZEPTO_TEST_RESUME)
do nothing in a program built the ordinary way: an environment variable must not kill a service, fail its
writes or skip tests. Only a build with ZEPTO_RUNTIME_TESTS=1 (or ZEPTO_RACE) obeys them.

    python3 tests/web/test_hooks.py path/to/zepto
"""
import os, subprocess, tempfile
from hunt_lib import Checks, args
from webtest import Server

V1 = '''table Item { name: str }

route POST "/items" (name: str = body) -> 201 {str: int} { return {"id": Item.add(name=name).id} }

route GET "/health" () -> str { return "ok" }

fn main() {
    serve(port=int(args()[0]), data=args()[1])
}
'''
V2 = V1.replace("table Item { name: str }", "table Item { name: str, n: int = 0 }")
TESTS = '''test "one" {
    assert true
}

test "two takes two seconds" {
    let t = now_ms()
    while now_ms() - t < 2000 {}
}

fn main() {}
'''
PLAIN = {k: v for k, v in os.environ.items() if k not in ("ZEPTO_RUNTIME_TESTS", "ZEPTO_RACE")}


def build(zepto, src, d, name, hooks):
    p = os.path.join(d, name + ".zepto")
    open(p, "w").write(src)
    env = dict(PLAIN, ZEPTO_RUNTIME_TESTS="1") if hooks else PLAIN
    r = subprocess.run([zepto, "build", p, "-o", os.path.join(d, name)], capture_output=True, text=True, env=env, timeout=300)
    assert r.returncode == 0, r.stderr
    return os.path.join(d, name)


def main():
    zepto, _ = args()
    zepto = os.path.abspath(zepto)
    c = Checks("test_hooks")
    with tempfile.TemporaryDirectory() as d:
        flag = os.path.join(d, "fail")
        open(flag, "w").close()
        for hooks in (False, True):
            v1, v2 = build(zepto, V1, d, f"v1{hooks}", hooks), build(zepto, V2, d, f"v2{hooks}", hooks)
            os.environ["ZEPTO_TEST_FSYNC"] = flag
            s = Server([v1]).start()
            st = s.post("/items", json={"name": "a"}).status
            del os.environ["ZEPTO_TEST_FSYNC"]
            s.stop()
            if hooks:
                c(st == 500, "a build for the runtime tests fails fsync while the flag file exists", st)
                continue
            c(st == 201, "an ordinary build ignores ZEPTO_TEST_FSYNC", st)
            try:   # a change of the schema passes the point "planned"
                p = subprocess.run([v2, "0", s.dir], capture_output=True, text=True, timeout=5, env=dict(os.environ, ZEPTO_TEST_KILL="planned"))
                c(False, "an ordinary build ignores ZEPTO_TEST_KILL", (p.returncode, p.stderr[-300:]))
            except subprocess.TimeoutExpired:   # it started and serves on a free port
                c(True, "an ordinary build ignores ZEPTO_TEST_KILL")
            s.close()
        _, v2 = build(zepto, V1, d, "k1", True), build(zepto, V2, d, "k2", True)
        s = Server([os.path.join(d, "k1")]).start()
        c(s.post("/items", json={"name": "a"}).status == 201, "a row for the kill")
        s.stop()
        p = subprocess.run([v2, "0", s.dir], capture_output=True, text=True, timeout=30, env=dict(os.environ, ZEPTO_TEST_KILL="planned"))
        c(p.returncode == -9, "a build for the runtime tests is killed at the point named", p.returncode)
        s.close()
        p = os.path.join(d, "t.zepto")
        open(p, "w").write(TESTS)
        r = subprocess.run([zepto, "test", p], capture_output=True, text=True, timeout=300,
                           env=dict(PLAIN, ZEPTO_TEST_RESUME="1 0 1", ZEPTO_TEST_SECONDS="1"))
        c(r.returncode == 0 and "2 tests, 0 failed" in r.stdout, "zepto test ignores ZEPTO_TEST_RESUME and ZEPTO_TEST_SECONDS from outside", r.stdout + r.stderr)
    c.done()


main()
