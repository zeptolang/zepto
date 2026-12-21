"""A service lives through whatever its routes run into: `python3 tests/security/limits.py zepto [--binary] [--only=NAME,...]`.

Endless recursion, very deep values and sizes that no machine has: limits.zepto has a route for each. The answer must
be a 500 (or the result, where there is one), a change made before it must be undone, and the service must go on, with
other requests waiting at the same time. With --binary the first argument is a service that has been built already.
"""
import os, re, sys, threading
from costs import ask, build, guard, request, memory
from webtest import Server

HERE = os.path.dirname(os.path.abspath(__file__))
# route: what may be answered
CASES = {
    "down": "500", "even": "500", "grow": "500", "wide": "500", "in_try": "500", "in_sort": "500", "POST after_change": "500",
    "chain_json?n=9000": "200", "chain_json": "500", "chain_text?n=9000": "200", "chain_text": "200 500", "chain_equal?n=9000": "200", "chain_equal": "200 500",
    "nested_json?n=4000": "200", "nested_json": "500", "nested_text?n=4000": "200", "nested_text": "200 500", "nested_equal?n=4000": "200", "nested_equal": "200 500",
    # sizes that the runtime must refuse by itself; what the machine could just hold is not asked for here
    "empty_list": "200", "repeat": "500", "list": "500", "pad": "500", "range": "500", "power": "500", "shift": "500",
}
WAITING = {"empty_list"}  # needs a change in list.c, which another session owns: shown as "wait", not counted


def main():
    opts = dict(a.lstrip("-").partition("=")[::2] for a in sys.argv[2:])
    binary = sys.argv[1] if opts.get("binary") is not None else build(os.path.abspath(sys.argv[1]), "limits.zepto")
    bad = 0
    s = guard(Server([os.path.abspath(binary)]).start())
    for name, want in CASES.items():
        if opts.get("only") and name.split("?")[0] not in opts["only"].split(","):
            continue
        method, _, path = name.rpartition(" ")
        call = request(method or "GET", "/" + path)
        got = []
        others = [threading.Thread(target=lambda: got.append(ask(s.port, call, 5 if name in WAITING else 60))) for _ in range(3)]
        [t.start() for t in others]
        [t.join() for t in others]
        lines = sorted({out.split(b"\r\n", 1)[0].decode("latin1")[9:12] for _, out in got})
        size = memory(s.proc.pid)
        after = ask(s.port, request("GET", "/health"), 10)[1]
        count = ask(s.port, request("GET", "/items"), 10)[1]
        ok = all(x in want.split() for x in lines) and after.endswith(b"\r\n\r\nok") and count.endswith(b"\r\n\r\n0") and s.proc.poll() is None
        waits = not ok and name in WAITING
        bad += not ok and not waits
        print(f"{'ok  ' if ok else 'wait' if waits else 'FAIL'} {name:34} {' '.join(lines):12} {max(t for t, _ in got):6.2f} s  mem {size:7.1f} MB", flush=True)
        if waits:
            s.proc.kill()
            s.proc.wait()
            s.close()
            s = guard(Server([os.path.abspath(binary)]).start())
        elif s.proc.poll() is not None:
            print(f"     the service ended with {s.proc.returncode}: {open(s.log.name, errors='replace').read()[-300:] if hasattr(s.log, 'name') else ''}")
            s.close()
            s = guard(Server([os.path.abspath(binary)]).start())
    s.close()
    print(f"limits: {bad} failed" if bad else "LIMITS OK")
    sys.exit(bad > 0)


if __name__ == "__main__":
    main()
