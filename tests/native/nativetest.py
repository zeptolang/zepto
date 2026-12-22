"""Comprehensive byte-for-byte differential test suite for `zepto test --native` vs Go `zepto test`.

Usage:
  Linux (inside container):
      python3 tests/native/nativetest.py build/zepto
  macOS (host native vs container Go reference):
      python3 tests/native/nativetest.py build/zepto-darwin --go-cmd "/path/to/bin/dx ./build/zepto"

Ends with NATIVETEST OK or NATIVETEST FAILED.
"""
import argparse, os, shlex, shutil, subprocess, sys, tempfile


def run_cmd(cmd, cwd, env=None, timeout=60):
    p = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, timeout=timeout)
    return p.returncode, p.stdout, p.stderr


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("zepto", help="path to native-capable zepto binary (Linux or macOS)")
    ap.add_argument("--go-cmd", default="", help="command prefix for Go reference zepto (default: same as zepto)")
    args = ap.parse_args()

    here = os.path.dirname(os.path.abspath(__file__))
    root = os.path.abspath(os.path.join(here, "..", ".."))
    nat_bin = os.path.abspath(args.zepto)
    go_cmd = shlex.split(args.go_cmd) if args.go_cmd else [nat_bin]

    # Temp dir inside build/ so both host macOS and container Linux share identical relative paths.
    build_dir = os.path.join(root, "build")
    os.makedirs(build_dir, exist_ok=True)
    tmp = tempfile.mkdtemp(prefix="nativetest-", dir=build_dir)
    tmp_rel = os.path.relpath(tmp, root)
    plain_env = {k: v for k, v in os.environ.items() if k not in ("ZEPTO_RUNTIME_TESTS", "ZEPTO_RACE", "ZEPTO_NATIVE", "ZEPTO_TEST_SECONDS", "ZEPTO_TEST_RESUME", "ZEPTO_TEST_NOTE")}

    passed = 0
    failed = 0

    def check(ok, label, detail=""):
        nonlocal passed, failed
        if ok:
            passed += 1
            print(f"  OK   {label}")
        else:
            failed += 1
            print(f"  FAIL {label}")
            if detail:
                for line in detail.splitlines()[:30]:
                    print(f"       {line}")

    def wrap_go(zepto_args, env_extra=None):
        if args.go_cmd and env_extra:
            # bin/dx does not inherit host env vars: inject via `bin/dx env K=V ...`
            idx = 1
            prefix = go_cmd[:idx] + ["env"] + [f"{k}={v}" for k, v in env_extra.items()] + go_cmd[idx:]
            return prefix + zepto_args
        return go_cmd + zepto_args

    def compare(label, go_args, nat_args, cwd=root, env_extra=None, timeout=60, same_err=True):
        g_env = dict(plain_env, **(env_extra or {}))
        n_env = dict(plain_env, **(env_extra or {}))
        # When running Go through bin/dx from a subdir, run from root or cd inside dx.
        if args.go_cmd and cwd != root:
            rel_cwd = os.path.relpath(cwd, root)
            e_parts = [f"{k}={shlex.quote(v)}" for k, v in (env_extra or {}).items()]
            go_bin = go_cmd[1]
            if not os.path.isabs(go_bin):
                go_bin = os.path.relpath(os.path.join(root, go_bin), cwd)
            cmd_str = " ".join(e_parts + [shlex.quote(x) for x in [go_bin] + go_cmd[2:] + go_args])
            gc, gout, gerr = run_cmd([go_cmd[0], "sh", "-c", f"cd {shlex.quote(rel_cwd)} && {cmd_str}"], root, g_env, timeout)
        else:
            gc, gout, gerr = run_cmd(wrap_go(go_args, env_extra), cwd, g_env, timeout)
        nc, nout, nerr = run_cmd([nat_bin] + nat_args, cwd, n_env, timeout)
        ok = (gc == nc) and (gout == nout) and (gerr == nerr or not same_err)
        if not ok:
            detail = (
                f"exit: go={gc} nat={nc}\n"
                f"--- go stdout ({len(gout)} B) ---\n{gout.decode('utf-8', 'replace')[:1200]}\n"
                f"--- nat stdout ({len(nout)} B) ---\n{nout.decode('utf-8', 'replace')[:1200]}\n"
                f"--- go stderr ---\n{gerr.decode('utf-8', 'replace')[:400]}\n"
                f"--- nat stderr ---\n{nerr.decode('utf-8', 'replace')[:400]}"
            )
            check(False, label, detail)
        else:
            check(True, label)

    try:
        # 1. Core differential test files: assert, web/call, events
        compare("test_assert.zepto (full)", ["test", "tests/native/test_assert.zepto"], ["test", "--native", "tests/native/test_assert.zepto"])
        compare("test_web.zepto (full)", ["test", "tests/native/test_web.zepto"], ["test", "--native", "tests/native/test_web.zepto"])
        compare("test_events.zepto (full)", ["test", "tests/native/test_events.zepto"], ["test", "--native", "tests/native/test_events.zepto"])

        # 2. All non-table tests/testing/* suites
        for name in ("answers", "page", "same", "text"):
            compare(f"tests/testing/{name}", ["test", f"tests/testing/{name}"], ["test", "--native", f"tests/testing/{name}"])

        # 3. Filter matching, flag positions, ZEPTO_NATIVE=1, implicit '.' and ZEPTO_TEST_NOTE
        compare("filter matching subset", ["test", "tests/native/test_assert.zepto", "globals"], ["test", "--native", "tests/native/test_assert.zepto", "globals"])
        compare("filter matching single test (1 test)", ["test", "tests/native/test_assert.zepto", "passes after"], ["test", "--native", "tests/native/test_assert.zepto", "passes after"])
        compare("filter matching none (exit 1)", ["test", "tests/native/test_assert.zepto", "no such test"], ["test", "--native", "tests/native/test_assert.zepto", "no such test"])
        compare("--native after PATH", ["test", "tests/testing/answers", "Html"], ["test", "tests/testing/answers", "--native", "Html"])
        compare("--native after FILTER", ["test", "tests/testing/answers", "Html"], ["test", "tests/testing/answers", "Html", "--native"])
        compare("ZEPTO_NATIVE=1 env flag", ["test", "tests/testing/text"], ["test", "tests/testing/text"], env_extra={"ZEPTO_NATIVE": "1"})

        # Implicit '.' in a folder, with and without filter
        cwd_dir = os.path.join(tmp, "cwdprog")
        os.makedirs(cwd_dir)
        open(os.path.join(cwd_dir, "a.zepto"), "w").write('fn helper() -> int { return 7 }\ntest "alpha one" { assert helper() == 7 }\n')
        open(os.path.join(cwd_dir, "b.zepto"), "w").write('fn main() {}\ntest "beta two" { assert helper() == 7 }\n')
        compare("implicit cwd '.' (multi-file)", ["test"], ["test", "--native"], cwd=cwd_dir)
        compare("implicit cwd '.' + matching filter", ["test", "alpha"], ["test", "--native", "alpha"], cwd=cwd_dir)
        compare("implicit cwd '.' + missing filter (ZEPTO_TEST_NOTE)", ["test", "nope"], ["test", "--native", "nope"], cwd=cwd_dir)
        compare("multi-file folder explicit path", ["test", f"{tmp_rel}/cwdprog"], ["test", "--native", f"{tmp_rel}/cwdprog"])

        # 4. 0-test program, CLI errors (exit 2), compile error (exit 1), own assert, early global, failing init
        notests = os.path.join(tmp, "notests.zepto")
        open(notests, "w").write('fn main() { print("should not run") }\n')
        compare("program with 0 tests", ["test", f"{tmp_rel}/notests.zepto"], ["test", "--native", f"{tmp_rel}/notests.zepto"])

        compare("CLI missing file (.zepto)", ["test", "does_not_exist.zepto"], ["test", "--native", "does_not_exist.zepto"])
        compare("CLI missing path (with /)", ["test", "no/such/folder"], ["test", "--native", "no/such/folder"])
        compare("CLI too many args (exit 2)", ["test", "a", "b", "c"], ["test", "--native", "a", "b", "c"], same_err=False)  # the usage: ours names more

        badprog = os.path.join(tmp, "bad.zepto")
        open(badprog, "w").write('fn main() {}\ntest "bad" { let x: int = "str" }\n')
        compare("compile error in test (exit 1)", ["test", f"{tmp_rel}/bad.zepto"], ["test", "--native", f"{tmp_rel}/bad.zepto"])

        own_assert = os.path.join(tmp, "own_assert.zepto")
        open(own_assert, "w").write('let hits = 0\nfn assert(x: int) { hits += x }\ntest "own assert fn" {\n    assert(3)\n    assert(4)\n    if hits != 7 { fail("wrong") }\n}\nfn main() {}\n')
        compare("own fn assert() shadowing", ["test", f"{tmp_rel}/own_assert.zepto"], ["test", "--native", f"{tmp_rel}/own_assert.zepto"])

        early = os.path.join(tmp, "early.zepto")
        open(early, "w").write('let a = get_b()\nlet b = 5\nfn get_b() -> int { return b }\ntest "first" { assert a == 5 }\ntest "second" { assert a == 5 }\nfn main() {}\n')
        compare("early global access reset across tests", ["test", f"{tmp_rel}/early.zepto"], ["test", "--native", f"{tmp_rel}/early.zepto"])

        badinit = os.path.join(tmp, "badinit.zepto")
        open(badinit, "w").write('let x = 1 // 0\ntest "one" { assert x == 0 }\ntest "two" { assert x == 0 }\nfn main() {}\n')
        compare("failing global init fails tests cleanly", ["test", f"{tmp_rel}/badinit.zepto"], ["test", "--native", f"{tmp_rel}/badinit.zepto"])

        # 5. Timeout & resume (ZEPTO_RUNTIME_TESTS=1 ZEPTO_TEST_SECONDS=1), plus last-test timeout, plus hooks security
        slow = os.path.join(tmp, "slow.zepto")
        open(slow, "w").write('''let rounds = 0

test "before" {
    assert rounds == 0
}

test "this one never ends" {
    print("started")
    while true {
        rounds += 1
    }
}

test "nor does this one, inside a route" {
    call("POST", "/spin")
}

test "after" {
    assert rounds == 0, "the globals are fresh, although the test before still ran"
}

test "the last one fails" {
    assert rounds == 1
}

route POST "/spin" () {
    while true {
        rounds += 1
    }
}

fn main() {}
''')
        compare("timeout + resume across stuck test and stuck route",
                ["test", f"{tmp_rel}/slow.zepto"], ["test", "--native", f"{tmp_rel}/slow.zepto"],
                env_extra={"ZEPTO_RUNTIME_TESTS": "1", "ZEPTO_TEST_SECONDS": "1"})

        slow_last = os.path.join(tmp, "slow_last.zepto")
        open(slow_last, "w").write('test "ok1" { assert true }\ntest "hangs last" { print("hi"); while true {} }\nfn main() {}\n')
        compare("timeout on last test",
                ["test", f"{tmp_rel}/slow_last.zepto"], ["test", "--native", f"{tmp_rel}/slow_last.zepto"],
                env_extra={"ZEPTO_RUNTIME_TESTS": "1", "ZEPTO_TEST_SECONDS": "1"})

        hooks_sec = os.path.join(tmp, "hooks_sec.zepto")
        open(hooks_sec, "w").write('''test "one" { assert true }
test "two takes two seconds" {
    let t = now_ms()
    while now_ms() - t < 1500 {}
}
fn main() {}
''')
        compare("ordinary build ignores ZEPTO_TEST_SECONDS and ZEPTO_TEST_RESUME",
                ["test", f"{tmp_rel}/hooks_sec.zepto"], ["test", "--native", f"{tmp_rel}/hooks_sec.zepto"],
                env_extra={"ZEPTO_TEST_SECONDS": "1", "ZEPTO_TEST_RESUME": "1 0 1"})

        # 6. Stack overflow in one test does NOT kill subsequent tests (native feature)
        ovf = os.path.join(tmp, "ovf.zepto")
        open(ovf, "w").write('''fn boom(n: int) -> int {
    return boom(n + 1) + 1
}

route GET "/ovf" () -> int { return boom(0) }
route GET "/ok" () -> str { return "fine" }

test "overflow in test" {
    print(boom(0))
}

test "survives after test overflow" {
    assert call("GET", "/ok").body == "fine"
}

test "overflow inside route returns 500" {
    assert call("GET", "/ovf").status == 500
    assert call("GET", "/ok").body == "fine"
}

fn main() {}
''')
        oc, oout, oerr = run_cmd([nat_bin, "test", "--native", f"{tmp_rel}/ovf.zepto"], root, dict(plain_env, ZEPTO_STACK_MB="8"))
        os_txt = oout.decode("utf-8", "replace")
        ovf_ok = (
            oc == 1
            and "FAIL  " in os_txt
            and "runtime error: stack overflow" in os_txt
            and "ok    " in os_txt
            and "survives after test overflow" in os_txt
            and "overflow inside route returns 500" in os_txt
            and "3 tests, 1 failed" in os_txt
        )
        check(ovf_ok, "stack overflow in test fails only that test and subsequent tests pass", f"exit={oc}\n{os_txt}\n{oerr.decode('utf-8', 'replace')}")

        # 7. call() in `zepto run --native` outside tests, and `zepto build --native` skips tests
        run_call = os.path.join(tmp, "run_call.zepto")
        open(run_call, "w").write('''route GET "/ping" () -> str { return "pong" }
test "not run by build or run" { fail("must not run") }
fn main() { print(call("GET", "/ping").body) }
''')
        rc1, ro1, re1 = run_cmd([nat_bin, "run", "--native", f"{tmp_rel}/run_call.zepto"], root, plain_env)
        check(rc1 == 0 and ro1 == b"pong\n" and re1 == b"", "call() works in `zepto run --native` and skips test blocks", f"exit={rc1} out={ro1!r} err={re1!r}")

        # 8. Unified cross-track regressions: tables + fake_fetch + post-mutation fetch guard + str(Html) + URL fragment/?
        unified = os.path.join(tmp, "unified.zepto")
        open(unified, "w").write('''table Item { name: str }

route POST "/good" (name: str) -> Item {
    let r = fetch("https://api.example/check")
    return Item.add(name=name + ":" + r.body)
}

route POST "/bad" (name: str) -> Item {
    let row = Item.add(name=name)
    let r = fetch("https://api.example/after")
    return row
}

route POST "/bad-catch" (name: str) -> str {
    let row = Item.add(name=name)
    try {
        let r = fetch("https://api.example/after")
        return "unexpected"
    } catch e {
        return e
    }
}

route GET "/items" () -> [Item] { return Item.all() }

route GET "/page" (q: str = "") -> Response {
    let h = html"<p>{q}</p>"
    return Response(str(h), status=200, type="text/html; charset=utf-8")
}

route GET "/whoami" (req: Request) -> str { return req.url }

test "fetch then mutate succeeds" {
    fake_fetch("https://api.example/check", Response("ok"))
    let r = call("POST", "/good?name=a")
    assert r.status == 200
    assert len(Item) == 1
    assert Item.get(1)!.name == "a:ok"
}

test "tables and fake_fetch reset between tests" {
    assert len(Item) == 0
    assert call("POST", "/good?name=b").status == 500
    assert len(Item) == 0
}

test "mutate then fetch fails and rolls back" {
    fake_fetch("https://api.example/after", Response("ok"))
    assert call("POST", "/bad?name=rolled").status == 500
    assert len(Item) == 0
    let caught = call("POST", "/bad-catch?name=kept")
    assert caught.status == 200
    assert caught.body == "fetch must come before the first change to a table: call fetch first, then change rows"
    assert len(Item) == 1
}

test "str(Html), print(Html), f-str(Html) unquoted" {
    let h = html"<b>{"hi & bye"}</b>"
    assert str(h) == "<b>hi &amp; bye</b>"
    assert f"x={h}" == "x=<b>hi &amp; bye</b>"
    print(h)
    assert call("GET", "/page?q=a<b").body == "<p>a&lt;b</p>"
}

test "call URL fragment and trailing query" {
    assert call("GET", "/whoami?a=1#frag").body == "http://localhost/whoami?a=1#frag"
    assert call("GET", "/whoami?").body == "http://localhost/whoami?"
    let err = ""
    try { call("GET", "/whoami#%ZZ") } catch e { err = e }
    assert "is not a method and a path" in err
}

fn main() { serve(port=0, data="data") }
''')
        compare("unified tables + fake_fetch + post-mutation fetch + str(Html) + URL fragment",
                ["test", f"{tmp_rel}/unified.zepto"], ["test", "--native", f"{tmp_rel}/unified.zepto"])

    finally:
        shutil.rmtree(tmp, ignore_errors=True)

    print(f"\n{passed} passed, {failed} failed")
    if failed == 0:
        print("NATIVETEST OK")
        sys.exit(0)
    print("NATIVETEST FAILED")
    sys.exit(1)


if __name__ == "__main__":
    main()
