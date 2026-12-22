"""The switches of the runtime tests (ZEPTO_TEST_KILL, _FSYNC, _CUT and _NOBUFS, ZEPTO_TEST_SECONDS,
ZEPTO_TEST_RESUME) do nothing in a program built the ordinary way: an environment variable must not kill a
service, fail its writes or skip tests. The first four are not in the runtime of a release at all: only in
that of tests/test_runtime.sh (ZEPTO_TEST_RT); the other two are obeyed by a build with ZEPTO_RUNTIME_TESTS=1.

    python3 tests/web/test_hooks.py path/to/zepto
"""
import os, subprocess, tempfile
from hunt_lib import Checks, args, hooks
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
PLAIN = {k: v for k, v in os.environ.items() if k not in ("ZEPTO_RUNTIME_TESTS", "ZEPTO_RT")}


def build(zepto, src, d, name, env):
    p = os.path.join(d, name + ".zepto")
    open(p, "w").write(src)
    r = subprocess.run([zepto, "build", p, "-o", os.path.join(d, name)], capture_output=True, text=True, env=env, timeout=300)
    assert r.returncode == 0, r.stderr
    return os.path.join(d, name)


def main():
    zepto, _ = args()
    zepto = os.path.abspath(zepto)
    c = Checks("test_hooks")
    hooked = hooks()
    with tempfile.TemporaryDirectory() as d:
        lib = os.path.join(os.path.dirname(os.path.realpath(zepto)), "../lib/zepto")
        names = [(n, a) for n in ("KILL", "FSYNC", "CUT", "NOBUFS") for a in ("arm64", "amd64") if b"ZEPTO_TEST_" + n.encode() in open(f"{lib}/rt_{a}.elf", "rb").read()]
        c(names == [], "the runtime of a release does not know the switches", names)
        flag = os.path.join(d, "fail")
        open(flag, "w").close()
        for env in (PLAIN, hooked) if hooked else (PLAIN,):
            v1, v2 = build(zepto, V1, d, "v1", env), build(zepto, V2, d, "v2", env)
            os.environ["ZEPTO_TEST_FSYNC"] = flag
            if env is hooked: os.remove(flag)   # the start needs an fsync too
            s = Server([v1]).start()
            open(flag, "w").write("1")
            st = s.post("/items", json={"name": "a"}).status
            del os.environ["ZEPTO_TEST_FSYNC"]
            s.stop()
            if env is hooked:
                c(st == 500, "a build for the runtime tests fails one fsync if there is something in the flag file", st)
                continue
            c(st == 201, "an ordinary build ignores ZEPTO_TEST_FSYNC", st)
            try:   # a change of the schema passes the point "planned"
                p = subprocess.run([v2, "0", s.dir], capture_output=True, text=True, timeout=5, env=dict(os.environ, ZEPTO_TEST_KILL="planned"))
                c(False, "an ordinary build ignores ZEPTO_TEST_KILL", (p.returncode, p.stderr[-300:]))
            except subprocess.TimeoutExpired:   # it started and serves on a free port
                c(True, "an ordinary build ignores ZEPTO_TEST_KILL")
            s.close()
        if hooked:
            v1, v2 = build(zepto, V1, d, "k1", hooked), build(zepto, V2, d, "k2", hooked)
            s = Server([v1]).start()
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
