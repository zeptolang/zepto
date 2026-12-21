"""Regression tests for fetch.c and wait.c: password redaction, NET_STOP protocol,
arena memory amplification bounds, 10 MB incompressible gzip, empty Trailer/gzip UB,
and wait.c bounds clamping.

    python3 regress_test.py HARNESS_ASAN [HARNESS_NON_ASAN]

The last line is REGRESS OK or REGRESS FAILED."""
import gzip, random, socket, struct, subprocess, sys, threading, time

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
        self.conns = 0
        self.lock = threading.Lock()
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
            with self.lock:
                self.conns += 1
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

    # 6. Early answers during upload (HTTP) and fast normal uploads (no artificial delay):
    #    - 200 KB & 10 MB early 413 (sendall before SHUT_RD/close/SO_LINGER=0 on all OSes;
    #      SHUT_RD before sendall with Expect: 100-continue on all OSes and without Expect on Linux)
    #    - mid-upload 413 after 256 KB of 10 MB (close/SHUT_RD and SO_LINGER=0 RST)
    #    - delayed 413, split 100 KB error body, early 200 close & keep-alive (no reuse)
    #    - full-duplex 200 streaming, 100/103 interim, Expect: 100-continue direct 200
    #    - malformed early reply, no-response close/reset, short timeout, fast 20 KB POST latency
    def read_cl_body(c, first):
        head, _, rest = first.partition(b"\r\n\r\n")
        cl = 0
        for ln in head.split(b"\r\n"):
            if ln.lower().startswith(b"content-length:"):
                cl = int(ln.split(b":", 1)[1].strip())
        got = len(rest)
        while got < cl:
            x = c.recv(65536)
            if not x:
                break
            got += len(x)
        return got

    def run_cases_batch(prog, reqs):
        p = subprocess.Popen([prog, "cases"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        out = []
        for url, method, body, to, hdrs in reqs:
            parts = [hx(url), hx(method), hx(body), to]
            for k, v in hdrs:
                parts += [hx(k), hx(v)]
            t0 = time.monotonic()
            p.stdin.write((" ".join(parts) + "\n").encode())
            p.stdin.flush()
            ln = p.stdout.readline().decode().strip()
            dt = time.monotonic() - t0
            toks = ln.split()
            if not toks:
                out.append(("CRASH", "", dt))
            elif toks[0] == "OK":
                out.append(("OK", int(toks[1]), bytes.fromhex(toks[3].replace("-", "")), dt))
            else:
                out.append(("ERR", bytes.fromhex(toks[1].replace("-", "")).decode(errors="replace"), dt))
        p.stdin.close()
        rc = p.wait(timeout=15)
        return rc, out

    def h_early_413_shut_rd_after(c, s):
        read_req(c)
        c.sendall(b"HTTP/1.1 413 Payload Too Large\r\nConnection: close\r\nContent-Length: 3\r\n\r\nbig")
        c.shutdown(socket.SHUT_RD)

    def h_shut_rd_before_413(c, s):
        read_req(c)
        c.shutdown(socket.SHUT_RD)
        c.sendall(b"HTTP/1.1 413 Payload Too Large\r\nConnection: close\r\nContent-Length: 3\r\n\r\nbig")

    def h_early_413_rst(c, s):
        read_req(c)
        c.sendall(b"HTTP/1.1 413 Payload Too Large\r\nConnection: close\r\nContent-Length: 3\r\n\r\nbig")
        c.setsockopt(socket.SOL_SOCKET, socket.SO_LINGER, struct.pack("ii", 1, 0))

    def h_mid_upload_413_rst(c, s):
        b = read_req(c)
        _, _, rest = b.partition(b"\r\n\r\n")
        got = len(rest)
        while got < (256 << 10):
            x = c.recv(65536)
            if not x:
                break
            got += len(x)
        c.sendall(b"HTTP/1.1 413 Payload Too Large\r\nConnection: close\r\nContent-Length: 3\r\n\r\nbig")
        c.setsockopt(socket.SOL_SOCKET, socket.SO_LINGER, struct.pack("ii", 1, 0))

    def h_mid_upload_413_shut_rd_after(c, s):
        b = read_req(c)
        _, _, rest = b.partition(b"\r\n\r\n")
        got = len(rest)
        while got < (256 << 10):
            x = c.recv(65536)
            if not x:
                break
            got += len(x)
        c.sendall(b"HTTP/1.1 413 Payload Too Large\r\nConnection: close\r\nContent-Length: 3\r\n\r\nbig")
        c.shutdown(socket.SHUT_RD)

    def h_delayed_413(c, s):
        read_req(c)
        time.sleep(0.04)
        c.sendall(b"HTTP/1.1 413 Payload Too Large\r\nConnection: close\r\nContent-Length: 3\r\n\r\nbig")
        c.shutdown(socket.SHUT_RD)

    def h_split_100kb_413(c, s):
        read_req(c)
        c.sendall(b"HTTP/1.1 413 Payload Too Large\r\nConnection: close\r\nContent-Length: 100000\r\n\r\n")
        for _ in range(5):
            time.sleep(0.01)
            c.sendall(b"e" * 20000)

    def h_early_200_close(c, s):
        read_req(c)
        c.sendall(b"HTTP/1.1 200 OK\r\nConnection: close\r\nContent-Length: 5\r\n\r\nearly")

    def h_early_200_ka(c, s):
        read_req(c)
        c.sendall(b"HTTP/1.1 200 OK\r\nContent-Length: 5\r\n\r\nearly")
        s.stop_ev.wait(2)

    def h_duplex_200_stream(c, s):
        b = read_req(c)
        c.sendall(b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n")
        got = read_cl_body(c, b)
        msg = str(got).encode()
        c.sendall(b"%x\r\n%s\r\n0\r\n\r\n" % (len(msg), msg))

    def h_early_100_drain(c, s):
        b = read_req(c)
        c.sendall(b"HTTP/1.1 100 Continue\r\n\r\n")
        got = read_cl_body(c, b)
        msg = str(got).encode()
        c.sendall(b"HTTP/1.1 200 OK\r\nContent-Length: %d\r\n\r\n%s" % (len(msg), msg))

    def h_early_103_drain(c, s):
        b = read_req(c)
        c.sendall(b"HTTP/1.1 103 Early Hints\r\nLink: <a>\r\n\r\n")
        got = read_cl_body(c, b)
        msg = str(got).encode()
        c.sendall(b"HTTP/1.1 200 OK\r\nContent-Length: %d\r\n\r\n%s" % (len(msg), msg))

    def h_early_103_then_413(c, s):
        read_req(c)
        c.sendall(b"HTTP/1.1 103 Early Hints\r\nLink: <a>\r\n\r\n")
        time.sleep(0.02)
        c.sendall(b"HTTP/1.1 413 Payload Too Large\r\nConnection: close\r\nContent-Length: 3\r\n\r\nbig")
        c.shutdown(socket.SHUT_RD)

    expect_direct_body = []
    def h_expect_direct_200(c, s):
        b = read_req(c)
        _, _, rest = b.partition(b"\r\n\r\n")
        c.sendall(b"HTTP/1.1 200 OK\r\nContent-Length: 6\r\n\r\ndirect")
        c.settimeout(0.05)
        extra = len(rest)
        try:
            while True:
                x = c.recv(4096)
                if not x:
                    break
                extra += len(x)
        except OSError:
            pass
        expect_direct_body.append(extra)

    def h_early_garbage(c, s):
        read_req(c)
        c.sendall(b"GARBAGE NOT HTTP\r\n\r\n")
        c.shutdown(socket.SHUT_RD)

    def h_close_no_resp(c, s):
        read_req(c)
        c.shutdown(socket.SHUT_RD)

    def h_mid_rst_no_resp(c, s):
        b = read_req(c)
        _, _, rest = b.partition(b"\r\n\r\n")
        got = len(rest)
        while got < (256 << 10):
            x = c.recv(65536)
            if not x:
                break
            got += len(x)
        c.setsockopt(socket.SOL_SOCKET, socket.SO_LINGER, struct.pack("ii", 1, 0))

    def h_silent(c, s):
        read_req(c)
        s.stop_ev.wait(5)

    def h_fast_post_ka(c, s):
        c.settimeout(2.0)
        buf = b""
        while not s.stop_ev.is_set():
            while b"\r\n\r\n" not in buf:
                x = c.recv(65536)
                if not x:
                    return
                buf += x
            head, _, rest = buf.partition(b"\r\n\r\n")
            cl = 0
            for ln in head.split(b"\r\n"):
                if ln.lower().startswith(b"content-length:"):
                    cl = int(ln.split(b":", 1)[1].strip())
            while len(rest) < cl:
                x = c.recv(65536)
                if not x:
                    return
                rest += x
            buf = rest[cl:]
            msg = str(cl).encode()
            c.sendall(b"HTTP/1.1 200 OK\r\nContent-Length: %d\r\n\r\n%s" % (len(msg), msg))

    body_20k = "A" * 20480
    body_200k = "A" * 200000
    body_2m = "A" * (2 << 20)
    body_10m = "A" * (10 << 20)
    is_linux = sys.platform.startswith("linux")
    for tag, prog in bins:
        srvs = {
            "e413": Server(h_early_413_shut_rd_after),
            "shut_before": Server(h_shut_rd_before_413),
            "e413_rst": Server(h_early_413_rst),
            "mid413_rst": Server(h_mid_upload_413_rst),
            "mid413_sh": Server(h_mid_upload_413_shut_rd_after),
            "delay413": Server(h_delayed_413),
            "split413": Server(h_split_100kb_413),
            "e200c": Server(h_early_200_close),
            "e200k": Server(h_early_200_ka),
            "duplex": Server(h_duplex_200_stream),
            "e100": Server(h_early_100_drain),
            "e103": Server(h_early_103_drain),
            "e103_413": Server(h_early_103_then_413),
            "exp200": Server(h_expect_direct_200),
            "garb": Server(h_early_garbage),
            "closenr": Server(h_close_no_resp),
            "midrst": Server(h_mid_rst_no_resp),
            "silent": Server(h_silent),
            "fast": Server(h_fast_post_ka),
        }
        try:
            expect_direct_body.clear()
            reqs = (
                [(f"http://127.0.0.1:{srvs['e413'].port}/s", "POST", body_200k, "2", [])] * 20
                + [(f"http://127.0.0.1:{srvs['e413'].port}/big", "POST", body_10m, "5", [])] * 3
                + [
                    (f"http://127.0.0.1:{srvs['e413_rst'].port}/r", "POST", body_10m, "5", []),
                    (f"http://127.0.0.1:{srvs['mid413_rst'].port}/mr", "POST", body_10m, "5", []),
                    (f"http://127.0.0.1:{srvs['mid413_sh'].port}/ms", "POST", body_10m, "5", []),
                    (f"http://127.0.0.1:{srvs['delay413'].port}/d", "POST", body_10m, "5", []),
                    (f"http://127.0.0.1:{srvs['split413'].port}/sp", "POST", body_10m, "5", []),
                    (f"http://127.0.0.1:{srvs['e200c'].port}/c", "POST", body_10m, "5", []),
                    (f"http://127.0.0.1:{srvs['e200k'].port}/k1", "POST", body_10m, "5", []),
                    (f"http://127.0.0.1:{srvs['e200k'].port}/k2", "GET", "", "5", []),
                    (f"http://127.0.0.1:{srvs['duplex'].port}/dx", "POST", body_2m, "5", []),
                    (f"http://127.0.0.1:{srvs['e100'].port}/100", "POST", body_2m, "5", []),
                    (f"http://127.0.0.1:{srvs['e103'].port}/103", "POST", body_2m, "5", []),
                    (f"http://127.0.0.1:{srvs['e103_413'].port}/103413", "POST", body_10m, "5", []),
                    (f"http://127.0.0.1:{srvs['exp200'].port}/e1", "POST", body_2m, "5", [("Expect", "100-continue")]),
                    (f"http://127.0.0.1:{srvs['exp200'].port}/e2", "GET", "", "5", []),
                    (f"http://127.0.0.1:{srvs['shut_before'].port}/exp413", "POST", body_200k, "2", [("Expect", "100-continue")]),
                    (f"http://127.0.0.1:{srvs['garb'].port}/g", "POST", body_10m, "5", []),
                    (f"http://127.0.0.1:{srvs['closenr'].port}/cnr", "POST", body_10m, "5", []),
                    (f"http://127.0.0.1:{srvs['midrst'].port}/mnr", "POST", body_10m, "5", []),
                    (f"http://127.0.0.1:{srvs['silent'].port}/to", "POST", body_200k, "0.005", []),
                ]
            )
            if is_linux:
                reqs += (
                    [(f"http://127.0.0.1:{srvs['shut_before'].port}/ls", "POST", body_200k, "2", [])] * 20
                    + [(f"http://127.0.0.1:{srvs['shut_before'].port}/lb", "POST", body_10m, "5", [])] * 3
                )
            rc, res = run_cases_batch(prog, reqs)
            chk(rc == 0 and len(res) == len(reqs), f"{tag}/early batch rc={rc} len={len(res)}/{len(reqs)}")
            if len(res) == len(reqs):
                chk(all(r[:3] == ("OK", 413, b"big") for r in res[:20]), f"{tag}/early-413-200KB: {res[:20]}")
                chk(all(r[:3] == ("OK", 413, b"big") for r in res[20:23]), f"{tag}/early-413-10MB: {res[20:23]}")
                (r_rst, r_mid_rst, r_mid_sh, r_del, r_spl, r_200c, r_200k1, r_200k2, r_dx, r_100, r_103,
                 r_103_413, r_exp1, r_exp2, r_exp413, r_garb, r_cnr, r_mr, r_to) = res[23:42]
                chk(r_rst[:3] == ("OK", 413, b"big"), f"{tag}/early-413-rst-10MB: {r_rst}")
                chk(r_mid_rst[:3] == ("OK", 413, b"big"), f"{tag}/mid-upload-413-rst-10MB: {r_mid_rst}")
                chk(r_mid_sh[:3] == ("OK", 413, b"big"), f"{tag}/mid-upload-413-shut-rd-10MB: {r_mid_sh}")
                chk(r_del[:3] == ("OK", 413, b"big"), f"{tag}/delayed-413-10MB: {r_del}")
                chk(r_spl[:3] == ("OK", 413, b"e" * 100000), f"{tag}/split-100kb-413-10MB: {(r_spl[0], r_spl[1], len(r_spl[2]) if r_spl[0] == 'OK' else r_spl[1])}")
                chk(r_200c[:3] == ("OK", 200, b"early"), f"{tag}/early-200-close-10MB: {r_200c}")
                chk(r_200k1[:3] == ("OK", 200, b"early") and r_200k2[:3] == ("OK", 200, b"early") and srvs["e200k"].conns == 2,
                    f"{tag}/early-200-ka-no-reuse: r1={r_200k1} r2={r_200k2} conns={srvs['e200k'].conns}")
                chk(r_dx[:3] == ("OK", 200, str(2 << 20).encode()), f"{tag}/duplex-200-2MB: {r_dx}")
                chk(r_100[:3] == ("OK", 200, str(2 << 20).encode()), f"{tag}/early-100-drain-2MB: {r_100}")
                chk(r_103[:3] == ("OK", 200, str(2 << 20).encode()), f"{tag}/early-103-drain-2MB: {r_103}")
                chk(r_103_413[:3] == ("OK", 413, b"big"), f"{tag}/early-103-then-413-10MB: {r_103_413}")
                chk(r_exp1[:3] == ("OK", 200, b"direct") and r_exp2[:3] == ("OK", 200, b"direct") and srvs["exp200"].conns == 2 and expect_direct_body[:1] == [0],
                    f"{tag}/expect-direct-200: r1={r_exp1} conns={srvs['exp200'].conns} body_sent={expect_direct_body}")
                chk(r_exp413[:3] == ("OK", 413, b"big"), f"{tag}/expect-shut-rd-before-413: {r_exp413}")
                chk(r_garb[0] == "ERR" and "malformed HTTP" in r_garb[1], f"{tag}/early-garbage-10MB: {r_garb}")
                chk(r_cnr[0] == "ERR" and r_cnr[2] < 1.0, f"{tag}/close-no-resp-10MB: {r_cnr}")
                chk(r_mr[0] == "ERR" and r_mr[2] < 1.0, f"{tag}/mid-rst-no-resp-10MB: {r_mr}")
                chk(r_to[0] == "ERR" and "no answer within 0.005 seconds" in r_to[1] and r_to[2] < 0.2, f"{tag}/short-timeout-200KB: {r_to}")
                if is_linux:
                    chk(all(r[:3] == ("OK", 413, b"big") for r in res[42:62]), f"{tag}/linux-shut-rd-before-413-200KB: {res[42:62]}")
                    chk(all(r[:3] == ("OK", 413, b"big") for r in res[62:65]), f"{tag}/linux-shut-rd-before-413-10MB: {res[62:65]}")

            # Fast 20 KB POST short-timeout (10ms, 10/10) and 50x sequential latency (<250ms)
            fast_url = f"http://127.0.0.1:{srvs['fast'].port}/ok"
            p = subprocess.Popen([prog, "cases"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            try:
                warm_line = f"{hx(fast_url)} {hx('GET')} - 2\n".encode()
                for _ in range(2):
                    p.stdin.write(warm_line)
                    p.stdin.flush()
                    p.stdout.readline()
                line_10ms = f"{hx(fast_url)} {hx('POST')} {hx(body_20k)} 0.01\n".encode()
                short_ok = 0
                short_bad = []
                for _ in range(10):
                    p.stdin.write(line_10ms)
                    p.stdin.flush()
                    toks = p.stdout.readline().decode().strip().split()
                    if toks[:2] == ["OK", "200"] and bytes.fromhex(toks[3].replace("-", "")) == b"20480":
                        short_ok += 1
                    else:
                        short_bad.append(toks[:2])
                chk(short_ok == 10, f"{tag}/fast-20KB-10ms: {short_ok}/10 bad={short_bad[:3]}")

                line_50 = f"{hx(fast_url)} {hx('POST')} {hx(body_20k)} 2\n".encode()
                t0 = time.monotonic()
                seq_ok = 0
                for _ in range(50):
                    p.stdin.write(line_50)
                    p.stdin.flush()
                    toks = p.stdout.readline().decode().strip().split()
                    if toks[:2] == ["OK", "200"]:
                        seq_ok += 1
                dt50 = time.monotonic() - t0
                chk(seq_ok == 50 and dt50 < 0.25, f"{tag}/fast-50x-20KB-latency: ok={seq_ok}/50 dt={dt50*1000:.1f}ms (limit 250ms)")
            finally:
                p.stdin.close()
                p.wait(timeout=10)
        finally:
            for srv in srvs.values():
                srv.close()

    # 7. NET_STOP during stalled POST and mid-upload never calls rt_wait again and leaks 0 fds
    for label, delay_ms, blen, fn in [
        ("post-stalled-200KB", "20", str(200000), h_silent),
        ("post-mid-upload-10MB", "40", str(10 << 20), h_silent),
    ]:
        srv = Server(fn)
        try:
            p = subprocess.run([ha, "netstop", delay_ms, f"http://127.0.0.1:{srv.port}/s", "5", blen], capture_output=True, text=True, timeout=5)
            out = p.stdout.strip()
            chk(p.returncode == 0 and out.startswith("ERR ") and "fd_delta=0" in out and "calls_after_stop=0" in out and "the service stops" in out,
                f"netstop-{label}: rc={p.returncode} out={out!r}")
        finally:
            srv.close()

    print(f"regress_test: {checked} checks, {len(fails)} failed")
    for f in fails:
        print("  FAIL:", f)
    print("REGRESS OK" if not fails else "REGRESS FAILED")
    sys.exit(1 if fails else 0)


if __name__ == "__main__":
    main()
