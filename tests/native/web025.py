"""Byte-for-byte differential checks for Zepto 0.2.1-0.2.5 web parity on params025.zepto:
- full `= f` route parameters (Request, earlier params with int->float/big/opt conversions,
  path parts with rules, defaults, 0-arg, chained functions, partial body, Upload)
- 413 before `= f` that reads the body (`readsBody`), vs 401/403/404 before auth/own_item
- 400 bad query string deferred to first query param or route entry
- 400 for ENAMETOOLONG and NUL byte in file paths inside routes (vs 500 for missing dir)

Usage: ZEPTO_REF=path/to/zepto-026 python3 tests/native/web025.py path/to/zepto     (the frozen reference: reference.py)
"""
import hashlib, os, shutil, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import reference, webdiff

def req(method, path, body=b"", headers=None):
    hs = ["Host: example", "Connection: close"]
    if headers:
        for k, v in headers.items():
            hs.append("%s: %s" % (k, v))
    if body:
        hs.append("Content-Length: %d" % len(body))
    return ("%s %s HTTP/1.1\r\n%s\r\n\r\n" % (method, path, "\r\n".join(hs))).encode("utf-8") + body

def main():
    zepto = os.path.abspath(sys.argv[1])
    svc = os.path.join(os.path.dirname(os.path.abspath(__file__)), "web", "params025.zepto")
    t = reference.temp()
    bad = 0
    try:
        webdiff.build_both(zepto, svc, t)
        servers = [webdiff.Server(t + "/ref", t + "/rw"), webdiff.Server(t + "/nat", t + "/nw")]
        ann = {"Authorization": "Bearer ann"}
        bob = {"Authorization": "Bearer bob"}
        eve = {"Authorization": "Bearer eve"}
        good = b'{"title": "Coffee"}'
        bad_rule = b'{"title": ""}'
        broken = b'{"title'
        big = b'{"title": "' + b"x" * 2000 + b'"}'
        line = b'{"text": "hi"}'
        line_sig = {"X-Sum": hashlib.sha256(line).hexdigest()}
        big_line = b'{"text": "' + b"x" * 2000 + b'"}'
        big_sig = {"X-Sum": hashlib.sha256(big_line).hexdigest()}

        cases = [
            # (a) full `= f` filling & order of checks (401 -> 404 -> 403 -> 400/413 -> 200)
            ("patch no auth + bad path + big", req("PATCH", "/items/x", big), 401),
            ("patch no auth + missing + bad json", req("PATCH", "/items/9", broken), 401),
            ("patch eve + big", req("PATCH", "/items/1", big, eve), 401),
            ("patch bob + bad path + big", req("PATCH", "/items/x", big, bob), 404),
            ("patch bob + leading zero path", req("PATCH", "/items/01", good, bob), 404),
            ("patch bob + missing + bad query", req("PATCH", "/items/9?a=%zz", good, bob), 404),
            ("patch bob + not owner + bad query + big", req("PATCH", "/items/1?a=%zz", big, bob), 403),
            ("patch bob + not owner + broken json", req("PATCH", "/items/1", broken, bob), 403),
            ("patch ann + bad rule", req("PATCH", "/items/1", bad_rule, ann), 400),
            ("patch ann + broken json", req("PATCH", "/items/1", broken, ann), 400),
            ("patch ann + invalid utf8", req("PATCH", "/items/1", b"\xff", ann), 400),
            ("patch ann + big", req("PATCH", "/items/1", big, ann), 413),
            ("patch ann + bad query after valid body", req("PATCH", "/items/1?a=%zz", good, ann), 400),
            ("patch ann + valid", req("PATCH", "/items/1", good, ann), 200),
            ("upload bob + big", req("PUT", "/items/1/upload", big, bob), 403),
            ("upload ann + not multipart", req("PUT", "/items/1/upload", b"x", ann), 400),
            # mixed: int->float, int->big, User->User?, Request, path, defaults, int->int?
            ("mixed valid", req("GET", "/mixed/x%20y/3?n=2", headers=ann), 200),
            ("price float chain", req("GET", "/price/4?qty=3"), 200),
            ("mixed rule fail", req("GET", "/mixed/x/6?n=2", headers=ann), 400),
            ("mixed bad query before auth -> 401", req("GET", "/mixed/x/6?n=%zz"), 401),
            ("mixed bad query after auth + path -> 400", req("GET", "/mixed/x/3?n=%zz", headers=ann), 400),
            ("mixed bad query after auth + bad path rule -> 400 path rule", req("GET", "/mixed/x/6?n=%zz", headers=ann), 400),
            ("nothing 0-arg", req("GET", "/nothing"), 200),
            ("nothing bad query -> 400 at route entry", req("GET", "/nothing?a=%zz"), 400),
            ("twice path rule ok", req("GET", "/twice/4"), 200),
            ("twice path rule fail", req("GET", "/twice/10"), 400),
            ("twice path non-int", req("GET", "/twice/many"), 404),
            # chained `= f` with `= body` fields
            ("seen no auth", req("POST", "/seen", b'{"item_id": 1}'), 401),
            ("seen wrong field type", req("POST", "/seen", b'{"item_id": "1"}', bob), 400),
            ("seen missing item", req("POST", "/seen", b'{"item_id": 9}', bob), 404),
            ("seen missing later field", req("POST", "/seen", b'{"item_id": 1}', bob), 400),
            ("seen valid", req("POST", "/seen", b'{"item_id": 1, "note": "ok"}', bob), 201),
            ("seen form valid", req("POST", "/seen", b"item_id=1&note=hi", dict(bob, **{"Content-Type": "application/x-www-form-urlencoded"})), 201),
            # (b) 413 before `= f` that reads body (`req.text()` and `req.body`)
            ("hook big without sig -> 413", req("POST", "/hook", big_line), 413),
            ("hook big with sig -> 413", req("POST", "/hook", big_line, big_sig), 413),
            ("hook bad sig -> 401", req("POST", "/hook", line), 401),
            ("hook good sig -> 200", req("POST", "/hook", line, line_sig), 200),
            ("rawlen big -> 413", req("POST", "/rawlen", big), 413),
            ("rawlen big + bad query -> 413 before query", req("POST", "/rawlen?tag=%zz", big), 413),
            ("rawlen small + bad query -> 400", req("POST", "/rawlen?tag=%zz", b"abc"), 400),
            ("rawlen small -> 200", req("POST", "/rawlen?tag=ok", b"abc"), 200),
            # (c) deferred bad query string
            ("delete bob + bad query -> 403", req("DELETE", "/items/1?a=%zz", headers=bob), 403),
            ("delete ann + bad query -> 400", req("DELETE", "/items/1?a=%zz", headers=ann), 400),
            ("delete ann + semicolon query -> 400", req("DELETE", "/items/1?a=1;b=2", headers=ann), 400),
            ("qfirst bad query -> 400", req("GET", "/qfirst?a=%zz"), 400),
            ("qfirst ok", req("GET", "/qfirst?a=5&b=hi"), 200),
            # (d) 400 for ENAMETOOLONG / NUL byte in file name inside route, vs 500 missing dir
            ("file long name -> 400", req("GET", "/file/" + "a" * 300), 400),
            ("file nul byte -> 400", req("GET", "/file/a%00b"), 400),
            ("file try long name -> 200 caught", req("GET", "/file_try/" + "a" * 300), 200),
            ("file try nul byte -> 200 caught", req("GET", "/file_try/a%00b"), 200),
            ("file missing dir -> 500", req("GET", "/lost"), 500),
            # (e) `= f` default evaluation order & inside=true (F1 regressions 1a/1b/1c)
            ("f default plain fail -> 500", req("GET", "/def_plain"), 500),
            ("f default div0 -> 500", req("GET", "/fdiv0"), 500),
            ("f readsBody 413 before default 401", req("POST", "/def_413", big), 413),
            ("f readsBody 413 does not run default side effect", req("POST", "/def_inc", big), 413),
            ("f side_count still 0 after 413", req("GET", "/side"), 200),
            ("f readsBody small runs default side effect", req("POST", "/def_inc", b"ok"), 200),
            ("f side_count now 1", req("GET", "/side"), 200),
            ("f path rule 400 before earlier default 401", req("GET", "/def_path/99"), 400),
            ("f path non-int 404 before earlier default 401", req("GET", "/def_path/abc"), 404),
            ("f path ok then default 401", req("GET", "/def_path/3"), 401),
        ]

        for label, raw, want_status in cases:
            got = [webdiff.norm(webdiff.exchange(s.port, [raw])) for s in servers]
            status_ok = got[0].startswith(b"HTTP/1.1 %d " % want_status)
            if got[0] != got[1] or not status_ok:
                bad += 1
                print("FAIL %s (want %d):\n  ref: %r\n  nat: %r" % (label, want_status, got[0], got[1]))
        ends = [s.stop() for s in servers]
        if ends[0] != ends[1]:
            bad += 1
            print("FAIL after SIGTERM:\n  ref: %r\n  nat: %r" % (ends[0], ends[1]))
        print("web025 cases %d: bad %d" % (len(cases), bad))
    finally:
        shutil.rmtree(t, ignore_errors=True)
    print("WEB025 OK" if bad == 0 else "WEB025 FAILED")
    sys.exit(0 if bad == 0 else 1)

if __name__ == "__main__":
    main()
