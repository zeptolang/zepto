"""Regression tests for fetch.c and wait.c: password redaction, NET_STOP protocol,
arena memory amplification bounds, 10 MB incompressible gzip, empty Trailer/gzip UB,
and wait.c bounds clamping.

    python3 regress_test.py HARNESS_ASAN [HARNESS_NON_ASAN]

The last line is REGRESS OK or REGRESS FAILED."""
import gzip, random, socket, subprocess, sys, threading

SECRET = "TopSecretPw987654"


def hx(b):
    if isinstance(b, str):
        b = b.encode()
    return b.hex() or "-"


class Server:
    def __init__(self, handler):
        self.s = socket.socket()
        self.s.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        self.s.bind(("127.0.0.1", 0))
        self.s.listen(32)
        self.port = self.s.getsockname()[1]
        self.handler = handler
        self.stop_ev = threading.Event()
        threading.Thread(target=self._loop, daemon=True).start()

    def _loop(self):
        self.s.settimeout(0.1)
        while not self.stop_ev.is_set():
            try:
                c, _ = self.s.accept()
            except socket.timeout:
                continue
            except OSError:
                break
            threading.Thread(target=self._run, args=(c,), daemon=True).start()

    def _run(self, c):
        try:
            c.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
            self.handler(c, self)
        except OSError:
            pass
        finally:
            try:
                c.close()
            except OSError:
                pass

    def close(self):
        self.stop_ev.set()
        self.s.close()


def read_req(c):
    b = b""
    c.settimeout(2.0)
    while b"\r\n\r\n" not in b:
        x = c.recv(65536)
        if not x:
            return None
        b += x
    return b


def main():
    ha = sys.argv[1]
    h = sys.argv[2] if len(sys.argv) > 2 else None
    fails = []
    checked = 0

    def chk(cond, msg):
        nonlocal checked
        checked += 1
        if not cond:
            fails.append(msg)

    # 1. safe_url edge cases
    safe_cases = [
        ("http://alice:secret@127.0.0.1:80/a", "http://alice:xxxxx@127.0.0.1:80/a"),
        ("http://alice:p:w:d@127.0.0.1:80/", "http://alice:xxxxx@127.0.0.1:80/"),
        ("http://a@b:secret@127.0.0.1:80/", "http://a@b:xxxxx@127.0.0.1:80/"),
        ("http://a:b@c@127.0.0.1:80/", "http://a:xxxxx@127.0.0.1:80/"),
        ("http://:secret@127.0.0.1:80/", "http://:xxxxx@127.0.0.1:80/"),
        ("http://alice:@127.0.0.1:80/", "http://alice:xxxxx@127.0.0.1:80/"),
        ("http://alice:secret@[::1]:8080/x", "http://alice:xxxxx@[::1]:8080/x"),
        ("http://alice@[::1]:8080/a:b", "http://alice@[::1]:8080/a:b"),
        ("http://127.0.0.1:80/user:pass@host", "http://127.0.0.1:80/user:pass@host"),
        ("http://127.0.0.1:80?user:pass@host", "http://127.0.0.1:80?user:pass@host"),
        ("http://127.0.0.1:80#user:pass@host", "http://127.0.0.1:80#user:pass@host"),
        ("ftp://alice:secret@127.0.0.1:21/", "ftp://alice:xxxxx@127.0.0.1:21/"),
        ("//alice:secret@127.0.0.1/x", "//alice:xxxxx@127.0.0.1/x"),
        (" http://alice:secret@127.0.0.1/", " http://alice:xxxxx@127.0.0.1/"),
        ("http://alice:sec\r\nret@127.0.0.1/", "http://alice:xxxxx@127.0.0.1/"),
        ("mailto:a:b@example.com", "mailto:a:b@example.com"),
    ]
    inp = "".join(hx(u) + "\n" for u, _ in safe_cases).encode()
    p = subprocess.run([ha, "safeurl"], input=inp, capture_output=True, timeout=10)
    lines = p.stdout.decode().splitlines()
    chk(p.returncode == 0 and len(lines) == len(safe_cases), f"safeurl rc={p.returncode} lines={len(lines)}")
    for (raw, want), got_hex in zip(safe_cases, lines):
        got = bytes.fromhex(got_hex.replace("-", "")).decode("utf-8", "surrogateescape")
        chk(got == want, f"safe_url({raw!r}): got {got!r}, want {want!r}")

    # 2. Password never appears in any fetch or fake_fetch error
    tmp = socket.socket()
    tmp.bind(("127.0.0.1", 0))
    dead_port = tmp.getsockname()[1]
    tmp.close()
    stall = Server(lambda c, s: s.stop_ev.wait(10))
    bad_http = Server(lambda c, s: (read_req(c), c.sendall(b"NOT_HTTP\r\n\r\n")))
    big_srv = Server(lambda c, s: (read_req(c), c.sendall(b"HTTP/1.1 200 OK\r\nContent-Length: %d\r\n\r\n" % ((10 << 20) + 1) + b"x" * ((10 << 20) + 1))))
    try:
        err_cases = [
            ("conn-refused", f"http://alice:{SECRET}@127.0.0.1:{dead_port}/", "GET", "", "2", []),
            ("timeout", f"http://alice:{SECRET}@127.0.0.1:{stall.port}/", "GET", "", "0.15", []),
            ("bad-method", f"http://alice:{SECRET}@127.0.0.1:{dead_port}/", "BAD METHOD", "", "2", []),
            ("bad-hdr-name", f"http://alice:{SECRET}@127.0.0.1:{dead_port}/", "GET", "", "2", [("Bad Name", "1")]),
            ("bad-hdr-val", f"http://alice:{SECRET}@127.0.0.1:{dead_port}/", "GET", "", "2", [("X-A", "a\r\nb")]),
            ("bad-port", f"http://alice:{SECRET}@127.0.0.1:99999/", "GET", "", "2", []),
            ("bad-scheme", f"ftp://alice:{SECRET}@127.0.0.1:{dead_port}/", "GET", "", "2", []),
            ("bad-http", f"http://alice:{SECRET}@127.0.0.1:{bad_http.port}/", "GET", "", "2", []),
            ("over-10MB", f"http://alice:{SECRET}@127.0.0.1:{big_srv.port}/", "GET", "", "5", []),
        ]
        cin = b""
        for _, url, method, body, to, hdrs in err_cases:
            parts = [hx(url), hx(method), hx(body), to]
            for k, v in hdrs:
                parts += [hx(k), hx(v)]
            cin += (" ".join(parts) + "\n").encode()
        p = subprocess.run([ha, "cases"], input=cin, capture_output=True, timeout=15)
        out_lines = p.stdout.decode().splitlines()
        chk(p.returncode == 0 and len(out_lines) == len(err_cases), f"pw cases rc={p.returncode} lines={len(out_lines)}")
        for (name, *_), ln in zip(err_cases, out_lines):
            toks = ln.split()
            msg = bytes.fromhex(toks[1].replace("-", "")).decode(errors="replace") if len(toks) > 1 else ""
            chk(toks[:1] == ["ERR"] and SECRET not in msg and "alice:xxxxx@" in msg, f"pw-{name}: {ln!r} -> {msg!r}")

        for u in (f"http://alice:{SECRET}@127.0.0.1:8080/api", f"http://alice:{SECRET}@/bad"):
            pf = subprocess.run([ha, "fakeerr", u], capture_output=True, text=True, timeout=5)
            chk(pf.returncode == 0 and SECRET not in pf.stdout and "alice:xxxxx@" in pf.stdout, f"fakeerr({u}): {pf.stdout!r}")
    finally:
        stall.close()
        bad_http.close()
        big_srv.close()

    # 3. NET_STOP cancellation never calls rt_wait again and leaks 0 fds
    for label, fn in [
        ("before-first-byte", lambda c, s: s.stop_ev.wait(10)),
        ("obsfold-peek", lambda c, s: (read_req(c), c.sendall(b"HTTP/1.1 200 OK\r\nX-A: 1\r\n"), s.stop_ev.wait(10))),
        ("mid-body", lambda c, s: (read_req(c), c.sendall(b"HTTP/1.1 200 OK\r\nContent-Length: 100\r\n\r\nabc"), s.stop_ev.wait(10))),
        ("mid-chunk", lambda c, s: (read_req(c), c.sendall(b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n2\r\nab\r\n"), s.stop_ev.wait(10))),
    ]:
        srv = Server(fn)
        try:
            p = subprocess.run([ha, "netstop", "80", f"http://127.0.0.1:{srv.port}/s", "5"], capture_output=True, text=True, timeout=5)
            out = p.stdout.strip()
            chk(p.returncode == 0 and out.startswith("ERR ") and "fd_delta=0" in out and "calls_after_stop=0" in out and "the service stops" in out,
                f"netstop-{label}: rc={p.returncode} out={out!r}")
        finally:
            srv.close()

    # 4. Wire cases: memory amplification bounds, 10 MB incompressible gzip, empty gzip & empty Trailer UB
    rng = random.Random(42)
    gz10 = gzip.compress(rng.randbytes(10 << 20), compresslevel=1, mtime=0)
    assert len(gz10) > (10 << 20)
    gz0 = gzip.compress(b"", mtime=0)
    gz_bomb = gzip.compress(b"\x00" * (12 << 20), mtime=0)
    wire_cases = [
        ("1xx-flood-6MB", "GET", b"HTTP/1.1 100 \n\n" * 400000 + b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok", "OK 200 body=2", 32),
        ("103-headers-flood", "GET", b"HTTP/1.1 103 \nLink: <a>\n\n" * 200000 + b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok", "OK 200 body=2", 32),
        ("tiny-headers-dup-8.8MB", "GET", b"HTTP/1.1 200 OK\r\n" + b"A:1\n" * 2200000 + b"\r\n", "OK 200 body=0", 64),
        ("tiny-headers-distinct-over-cap", "GET", b"HTTP/1.1 200 OK\r\n" + b"".join(f"H{i}:1\n".encode() for i in range(70000)) + b"\r\n", "ERR too many response headers", 64),
        ("gzip-10MB-incompressible", "GET", b"HTTP/1.1 200 OK\r\nContent-Encoding: gzip\r\nContent-Length: %d\r\n\r\n" % len(gz10) + gz10, f"OK 200 body={10 << 20}", 96),
        ("gzip-empty-member", "GET", b"HTTP/1.1 200 OK\r\nContent-Encoding: gzip\r\nContent-Length: %d\r\n\r\n" % len(gz0) + gz0, "OK 200 body=0", 16),
        ("gzip-bomb-12MB", "GET", b"HTTP/1.1 200 OK\r\nContent-Encoding: gzip\r\nContent-Length: %d\r\n\r\n" % len(gz_bomb) + gz_bomb, "ERR the answer is larger than 10 MB", 64),
        ("empty-trailer-ub", "GET", b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\nTrailer:\r\n\r\n2\r\nok\r\n0\r\n\r\n", "OK 200 body=2", 16),
    ]
    bins = [("asan", ha)] + ([("non-asan", h)] if h else [])
    for tag, prog in bins:
        for name, method, payload, want, max_mb in wire_cases:
            p = subprocess.run([prog, "wire"], input=f"{method} {hx(payload)}\n".encode(), capture_output=True, timeout=30)
            out = p.stdout.decode().strip()
            if p.returncode != 0:
                chk(False, f"{tag}/{name}: rc={p.returncode} stderr={p.stderr.decode(errors='replace')[:200]}")
                continue
            toks = out.split()
            alloc = int([t for t in toks if t.startswith("alloc=")][0].split("=")[1]) if any(t.startswith("alloc=") for t in toks) else -1
            if want.startswith("OK "):
                chk(out.startswith(want + " ") and 0 <= alloc <= max_mb * (1 << 20), f"{tag}/{name}: got {out!r}, want {want!r} <= {max_mb}MB")
            else:
                want_err = want[4:]
                chk(out.startswith("ERR ") and want_err in out and 0 <= alloc <= max_mb * (1 << 20), f"{tag}/{name}: got {out!r}, want ERR containing {want_err!r} <= {max_mb}MB")

    # 5. wait.c bounds clamping
    pw = subprocess.run([ha, "waitbounds"], capture_output=True, text=True, timeout=5)
    chk(pw.returncode == 0 and "WAITBOUNDS r1=0 r2=0 r3=0 " in pw.stdout and int(pw.stdout.strip().split("ms=")[1]) < 200,
        f"waitbounds: rc={pw.returncode} out={pw.stdout!r}")

    print(f"regress_test: {checked} checks, {len(fails)} failed")
    for f in fails:
        print("  FAIL:", f)
    print("REGRESS OK" if not fails else "REGRESS FAILED")
    sys.exit(1 if fails else 0)


if __name__ == "__main__":
    main()
