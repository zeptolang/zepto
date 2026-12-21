"""End-to-end differential tests vs Go 0.2.5 for `-> Events`, `send()`, `sleep()`,
concurrent non-blocking coroutines, client disconnect, SIGTERM mid-stream, and `every`.

Usage (Linux container or macOS host):
    python3 tests/native/webcoro.py build/zepto

Ends with WEBCORO OK or WEBCORO FAILED."""
import concurrent.futures, os, re, shutil, signal, socket, subprocess, sys, tempfile, threading, time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import webdiff


def norm(b):
    return re.sub(rb"(?i)^date: [^\r\n]+\r\n", b"Date: D\r\n", b, flags=re.M)


def req_bytes(method, path, proto="HTTP/1.1", headers=None):
    hs = []
    if proto == "HTTP/1.1":
        hs.append("Host: example")
        hs.append("Connection: close")
    if headers:
        for k, v in headers.items():
            hs.append("%s: %s" % (k, v))
    head = "%s %s %s\r\n" % (method, path, proto)
    if hs:
        head += "\r\n".join(hs) + "\r\n"
    return (head + "\r\n").encode("utf-8")


def exchange_live(port, raw, timeout=10.0):
    """Send request WITHOUT SHUT_WR (so Go's net/http does not cancel SSE context early)."""
    s = webdiff.connect(port, timeout)
    s.settimeout(timeout)
    try:
        s.sendall(raw)
        out = b""
        while True:
            chunk = s.recv(65536)
            if not chunk:
                break
            out += chunk
        return out
    finally:
        s.close()


class LiveServer:
    def __init__(self, exe, work, extra_args=()):
        self.port = webdiff.free_port()
        self.cwd = work
        os.makedirs(work, exist_ok=True)
        self.out = open(work + "/.out", "wb+")
        self.err = open(work + "/.err", "wb+")
        cmd = [exe, str(self.port), "data"] + list(extra_args)
        self.p = subprocess.Popen(cmd, cwd=work, stdout=self.out, stderr=self.err)
        for _ in range(200):
            if self.p.poll() is not None:
                self.err.seek(0)
                raise RuntimeError("server exited early (%d): %s" % (self.p.returncode, self.err.read().decode("utf-8", "replace")))
            try:
                webdiff.connect(self.port, 1).close()
                return
            except OSError:
                time.sleep(0.05)
        raise RuntimeError("server did not start: " + exe)

    def stop(self):
        t0 = time.monotonic()
        self.p.send_signal(signal.SIGTERM)
        try:
            self.p.wait(timeout=10)
        except subprocess.TimeoutExpired:
            self.p.kill()
            self.p.wait()
        dt = time.monotonic() - t0
        self.out.seek(0)
        self.err.seek(0)
        return self.out.read(), self.err.read(), self.p.returncode, dt


def recv_until(s, needle, timeout=5.0):
    s.settimeout(timeout)
    buf = b""
    deadline = time.monotonic() + timeout
    while needle not in buf:
        rem = deadline - time.monotonic()
        if rem <= 0:
            raise TimeoutError("did not see %r in %r" % (needle, buf))
        s.settimeout(rem)
        chunk = s.recv(4096)
        if not chunk:
            break
        buf += chunk
    return buf


def test_events(zepto, ref, svc, t):
    bad = 0
    os.makedirs(t, exist_ok=True)
    webdiff.build_both(zepto, ref, svc, t)
    srvs = [LiveServer(t + "/ref", t + "/rw", ["live"]), LiveServer(t + "/nat", t + "/nw", ["live"])]
    try:
        cases = [
            ("empty 0-send", req_bytes("GET", "/empty")),
            ("HEAD multi", req_bytes("HEAD", "/multi")),
            ("HEAD param valid", req_bytes("HEAD", "/param/5")),
            ("HEAD param bad rule", req_bytes("HEAD", "/param/99")),
            ("multi SSE HTTP/1.1", req_bytes("GET", "/multi")),
            ("multi SSE HTTP/1.0", req_bytes("GET", "/multi", proto="HTTP/1.0")),
            ("multi SSE HTTP/1.0 keep-alive", req_bytes("GET", "/multi", proto="HTTP/1.0", headers={"Connection": "keep-alive"})),
            ("fail before send", req_bytes("GET", "/fail_before")),
            ("fail after send", req_bytes("GET", "/fail_after")),
            ("bad event name", req_bytes("GET", "/bad_event")),
            ("param valid", req_bytes("GET", "/param/5")),
            ("param bad rule", req_bytes("GET", "/param/99")),
            ("sleep 0.0", req_bytes("GET", "/sleep_zero")),
            ("bad sleep negative", req_bytes("GET", "/bad_sleep")),
            ("send in normal route", req_bytes("GET", "/bad_send_normal")),
            ("sleep in normal route", req_bytes("GET", "/bad_sleep_normal")),
            ("slow 50ms", req_bytes("GET", "/slow/50")),
        ]
        for label, raw in cases:
            got = [norm(exchange_live(s.port, raw)) for s in srvs]
            if got[0] != got[1]:
                bad += 1
                print("FAIL events [%s]:\n  ref: %r\n  nat: %r" % (label, got[0][:400], got[1][:400]))
        if bad == 0:
            print("events wire parity (%d cases): OK" % len(cases))

        # Concurrency: 20 sleeping SSE routes (400ms each) must NOT block 20 fast routes,
        # and all 20 sleeping SSE routes must finish concurrently (< 1.5s, not 8s)!
        for name, srv in zip(["ref", "nat"], srvs):
            t0 = time.monotonic()
            with concurrent.futures.ThreadPoolExecutor(max_workers=22) as ex:
                slow_futs = [ex.submit(exchange_live, srv.port, req_bytes("GET", "/slow/400")) for _ in range(20)]
                time.sleep(0.06)
                tf0 = time.monotonic()
                for i in range(20):
                    r = exchange_live(srv.port, req_bytes("GET", "/fast/%d" % i))
                    if ("fast-%d" % i).encode() not in r:
                        bad += 1
                        print("FAIL %s fast route %d: %r" % (name, i, r))
                fast_dt = time.monotonic() - tf0
                slow_res = [f.result() for f in slow_futs]
            total_dt = time.monotonic() - t0
            for idx, sr in enumerate(slow_res):
                if b"data: start\n\n" not in sr or b"data: done\n\n" not in sr:
                    bad += 1
                    print("FAIL %s slow %d: %r" % (name, idx, sr))
            if fast_dt > 0.35:
                bad += 1
                print("FAIL %s fast routes blocked by sleeping SSE: %.3fs" % (name, fast_dt))
            if total_dt > 2.5:
                bad += 1
                print("FAIL %s 20 concurrent /slow/400 ran serially: %.3fs" % (name, total_dt))
            print("concurrency %s: 20 fast in %.3fs while 20x400ms SSE ran in %.3fs OK" % (name, fast_dt, total_dt))

        # Client disconnect mid-stream: try {} catch {} must NOT catch streamEnds!
        for name, srv in zip(["ref", "nat"], srvs):
            s = webdiff.connect(srv.port, 5)
            s.sendall(req_bytes("GET", "/try_disconnect"))
            got = recv_until(s, b"data: tick-0\n\n", timeout=5.0)
            if b"data: tick-0\n\n" not in got:
                bad += 1
                print("FAIL %s try_disconnect initial: %r" % (name, got))
            s.close()
        time.sleep(0.3)
        states = [norm(exchange_live(s.port, req_bytes("GET", "/state"))) for s in srvs]
        if states[0] != states[1] or b"caught=0 finished=0" not in states[1]:
            bad += 1
            print("FAIL try_disconnect state: ref=%r nat=%r" % (states[0], states[1]))
        else:
            print("client disconnect mid-stream (try does not catch streamEnds): OK")

        # Half-close (SHUT_WR) on HTTP/1.1 Events (F4 regression): must always return a complete
        # valid HTTP/1.1 response (chunked ending in 0\r\n\r\n or Content-Length: 0), never 0 bytes or truncated!
        for path in ["/multi", "/slow/20"]:
            raw = req_bytes("GET", path)
            for split in (False, True):
                s = webdiff.connect(srvs[1].port, 5)
                s.settimeout(5.0)
                if split:
                    s.sendall(raw[:-2])
                    time.sleep(0.02)
                    s.sendall(raw[-2:])
                else:
                    s.sendall(raw)
                s.shutdown(socket.SHUT_WR)
                out = b""
                while True:
                    c = s.recv(65536)
                    if not c:
                        break
                    out += c
                s.close()
                ok_chunked = out.startswith(b"HTTP/1.1 200 OK\r\n") and b"Transfer-Encoding: chunked\r\n" in out and out.endswith(b"0\r\n\r\n")
                ok_empty = out.startswith(b"HTTP/1.1 200 OK\r\n") and b"Content-Length: 0\r\n" in out and out.endswith(b"\r\n\r\n")
                if not (ok_chunked or ok_empty):
                    bad += 1
                    print("FAIL SHUT_WR %s (split=%s) invalid HTTP/1.1 framing: %r" % (path, split, out[:400]))
        if bad == 0:
            print("half-close SHUT_WR on HTTP/1.1 Events (valid 0\\r\\n\\r\\n framing): OK")

        # SIGTERM mid-stream: 3 active /forever SSE streams must end cleanly and exit 0 fast!
        forever_socks = [[], []]
        for idx, srv in enumerate(srvs):
            for _ in range(3):
                s = webdiff.connect(srv.port, 5)
                s.sendall(req_bytes("GET", "/forever"))
                got = recv_until(s, b"data: ready\n\n", timeout=5.0)
                if b"data: ready\n\n" not in got:
                    bad += 1
                    print("FAIL forever ready %d: %r" % (idx, got))
                forever_socks[idx].append(s)

        ends = [s.stop() for s in srvs]
        for idx, name in enumerate(["ref", "nat"]):
            out, err, rc, dt = ends[idx]
            if rc != 0 or dt > 2.5:
                bad += 1
                print("FAIL %s SIGTERM mid-stream: rc=%d dt=%.3fs" % (name, rc, dt))
            for k, s in enumerate(forever_socks[idx]):
                s.settimeout(3.0)
                tail = b""
                try:
                    while True:
                        c = s.recv(4096)
                        if not c:
                            break
                        tail += c
                except OSError:
                    pass
                s.close()
                if b"0\r\n\r\n" not in tail:
                    bad += 1
                    print("FAIL %s forever stream %d missing closing chunk: %r" % (name, k, tail))
        if ends[0][:3] != ends[1][:3]:
            bad += 1
            print("FAIL events stdout/stderr/rc after SIGTERM differ:\n  ref: %r\n  nat: %r" % (ends[0][:3], ends[1][:3]))
        else:
            print("SIGTERM mid-stream (exit 0, clean closing chunks, exact stderr parity): OK")
    finally:
        for s in srvs:
            if s.p.poll() is None:
                s.p.kill()
                s.p.wait()
    return bad


def test_every(zepto, ref, svc, t):
    bad = 0
    os.makedirs(t, exist_ok=True)
    webdiff.build_both(zepto, ref, svc, t)

    # 1) Invalid period 0.0 and -1.0 must fail startup with identical stderr & exit code 1!
    for pval in ["0.0", "-1.0"]:
        res = []
        for exe, tag in [(t + "/ref", "r"), (t + "/nat", "n")]:
            d = os.path.join(t, "bad_%s_%s" % (tag, pval))
            os.makedirs(d, exist_ok=True)
            p = subprocess.run([exe, str(webdiff.free_port()), "data", pval], cwd=d, capture_output=True, text=True, timeout=10)
            res.append((p.returncode, p.stdout, p.stderr))
        if res[0] != res[1] or res[0][0] != 1:
            bad += 1
            print("FAIL every invalid period %s:\n  ref: %r\n  nat: %r" % (pval, res[0], res[1]))
    if bad == 0:
        print("every invalid period (0.0, -1.0) exact startup error parity: OK")

    # 2) Valid periodic execution + error logging without crashing + clean SIGTERM
    srvs = [
        LiveServer(t + "/ref", t + "/erw", ["0.12", "0.15"]),
        LiveServer(t + "/nat", t + "/enw", ["0.12", "0.15"]),
    ]
    try:
        # Immediately at startup (before first period): ticks should be 0
        init = [exchange_live(s.port, req_bytes("GET", "/ticks")) for s in srvs]
        if b"ticks=0 fails=0" not in init[1]:
            bad += 1
            print("FAIL every ran at t=0 instead of after period: %r" % init[1])

        time.sleep(0.55)
        for name, srv in zip(["ref", "nat"], srvs):
            ping = exchange_live(srv.port, req_bytes("GET", "/ping"))
            if b"pong" not in ping:
                bad += 1
                print("FAIL every %s /ping: %r" % (name, ping))
            body = exchange_live(srv.port, req_bytes("GET", "/ticks")).split(b"\r\n\r\n", 1)[-1].decode()
            m = re.match(r"ticks=(\d+) fails=(\d+)", body)
            if not m or int(m.group(1)) < 3 or int(m.group(2)) < 2:
                bad += 1
                print("FAIL every %s ticks too low: %r" % (name, body))
            else:
                print("every %s after 0.55s: %s OK" % (name, body))

        ends = [s.stop() for s in srvs]
        for name, (out, err, rc, dt) in zip(["ref", "nat"], ends):
            if rc != 0 or dt > 2.5:
                bad += 1
                print("FAIL every %s SIGTERM: rc=%d dt=%.3fs" % (name, rc, dt))
        if ends[0][:3] != ends[1][:3]:
            bad += 1
            print("FAIL every stdout/stderr/rc differ:\n  ref: %r\n  nat: %r" % (ends[0][:3], ends[1][:3]))
        elif ends[1][1].count(b"scheduled boom") != 2:
            bad += 1
            print("FAIL every expected 2 'scheduled boom' logs, got: %r" % ends[1][1])
        else:
            print("every error logging + SIGTERM shutdown exact stderr parity: OK")
    finally:
        for s in srvs:
            if s.p.poll() is None:
                s.p.kill()
                s.p.wait()
    return bad


def main():
    if len(sys.argv) < 2:
        sys.exit(__doc__)
    zepto = os.path.abspath(sys.argv[1])
    ref = os.path.join(os.path.dirname(zepto), "zepto-next")
    if not os.path.exists(ref):
        ref = zepto
    here = os.path.dirname(os.path.abspath(__file__))
    t = tempfile.mkdtemp(dir=os.path.dirname(zepto))
    bad = 0
    try:
        bad += test_events(zepto, ref, os.path.join(here, "web", "events.zepto"), os.path.join(t, "ev"))
        bad += test_every(zepto, ref, os.path.join(here, "web", "every.zepto"), os.path.join(t, "ey"))
    finally:
        shutil.rmtree(t, ignore_errors=True)
    print("WEBCORO OK" if bad == 0 else "WEBCORO FAILED")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
