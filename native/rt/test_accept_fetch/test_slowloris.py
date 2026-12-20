"""Slowloris, never-ending answers, half-closed sockets, fd-leak and pool-poisoning tests."""
import socket, subprocess, sys, threading, time


class SlowServer:
    def __init__(self, handler):
        self.s = socket.socket()
        self.s.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        self.s.bind(("127.0.0.1", 0))
        self.s.listen(32)
        self.port = self.s.getsockname()[1]
        self.handler = handler
        self.stop_ev = threading.Event()
        self.conns = []
        self.th = threading.Thread(target=self._loop, daemon=True)
        self.th.start()

    def _loop(self):
        self.s.settimeout(0.1)
        while not self.stop_ev.is_set():
            try:
                c, _ = self.s.accept()
            except socket.timeout:
                continue
            except OSError:
                break
            self.conns.append(c)
            threading.Thread(target=self._run, args=(c,), daemon=True).start()

    def _run(self, c):
        try:
            c.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
            self.handler(c, self.stop_ev)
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
        for c in self.conns:
            try:
                c.close()
            except OSError:
                pass


def read_req_head(c):
    c.settimeout(1.0)
    b = b""
    while b"\r\n\r\n" not in b:
        x = c.recv(4096)
        if not x:
            break
        b += x
    return b


def hx(s):
    return s.encode().hex() or "-"


def main():
    harness = sys.argv[1]
    fails = []
    checked = 0

    # Good keep-alive server to verify pool is NOT poisoned after slowloris failures
    good_hits = [0]
    def good_handler(c, stop):
        try:
            while not stop.is_set():
                if not read_req_head(c):
                    break
                good_hits[0] += 1
                c.sendall(b"HTTP/1.1 200 OK\r\nContent-Length: 4\r\n\r\ngood")
        except OSError:
            pass
    good = SlowServer(good_handler)

    # Start persistent harness process so we check fd delta & pool across all scenarios
    p = subprocess.Popen([harness, "req"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE)

    def send_req(url, method="GET", body="", timeout="0.35"):
        line = f"{hx(url)} {hx(method)} {hx(body)} {timeout}\n"
        t0 = time.monotonic()
        p.stdin.write(line.encode())
        p.stdin.flush()
        resp = p.stdout.readline().decode().strip()
        dt = time.monotonic() - t0
        return resp, dt

    def parse_resp(resp):
        toks = resp.split()
        if not toks:
            return ("CRASH", 0, 0, "")
        if toks[0] == "OK":
            fd_d = int(toks[2].split("=")[1])
            pl = int(toks[3].split("=")[1])
            return ("OK", int(toks[1]), fd_d, pl)
        fd_d = int(toks[1].split("=")[1])
        pl = int(toks[2].split("=")[1])
        msg = bytes.fromhex(toks[3].replace("-", "")).decode(errors="replace")
        return ("ERR", msg, fd_d, pl)

    # Warm up good pool connection first
    r0, _ = send_req(f"http://127.0.0.1:{good.port}/warm", timeout="2")
    assert parse_resp(r0)[:2] == ("OK", 200), r0

    # Scenario definitions
    def h_sleep_forever(c, stop):
        stop.wait(10)

    def h_status_then_stall(c, stop):
        read_req_head(c)
        c.sendall(b"HTTP/1.1 200 OK\r\n")
        stop.wait(10)

    def h_hdr_then_stall(c, stop):
        read_req_head(c)
        c.sendall(b"HTTP/1.1 200 OK\r\nX-A: 1\r\n")
        stop.wait(10)

    def h_trickle_headers(c, stop):
        read_req_head(c)
        c.sendall(b"HTTP/1.1 200 OK\r\nX-Slow: ")
        while not stop.is_set():
            time.sleep(0.05)
            c.sendall(b"a")

    def h_trickle_body(c, stop):
        read_req_head(c)
        c.sendall(b"HTTP/1.1 200 OK\r\nContent-Length: 100000\r\n\r\n")
        while not stop.is_set():
            time.sleep(0.05)
            c.sendall(b"x")

    def h_inf_chunked_slow(c, stop):
        read_req_head(c)
        c.sendall(b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n")
        while not stop.is_set():
            c.sendall(b"1\r\na\r\n")
            time.sleep(0.05)

    def h_inf_chunked_fast(c, stop):
        read_req_head(c)
        c.sendall(b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n")
        chunk = b"10000\r\n" + (b"z" * 65536) + b"\r\n"
        while not stop.is_set():
            c.sendall(chunk)

    def h_half_close_mid_hdr(c, stop):
        read_req_head(c)
        c.sendall(b"HTTP/1.1 200 OK\r\nX-A: 1\r\n")
        c.shutdown(socket.SHUT_WR)
        stop.wait(10)

    def h_half_close_mid_body(c, stop):
        read_req_head(c)
        c.sendall(b"HTTP/1.1 200 OK\r\nContent-Length: 100\r\n\r\nhello")
        c.shutdown(socket.SHUT_WR)
        stop.wait(10)

    def h_half_close_shut_rd_reply_early(c, stop):
        read_req_head(c)
        c.shutdown(socket.SHUT_RD)
        c.sendall(b"HTTP/1.1 413 Payload Too Large\r\nConnection: close\r\nContent-Length: 3\r\n\r\nbig")

    scenarios = [
        ("accept-sleep-forever", h_sleep_forever, "GET", "", "0.35", "ERR", "no answer within 0.35 seconds", 0.30, 0.70),
        ("status-then-stall", h_status_then_stall, "GET", "", "0.35", "ERR", "no answer within 0.35 seconds", 0.30, 0.70),
        ("hdr-then-stall-obsfold", h_hdr_then_stall, "GET", "", "0.35", "ERR", "no answer within 0.35 seconds", 0.30, 0.70),
        ("trickle-1B-50ms-headers", h_trickle_headers, "GET", "", "0.35", "ERR", "no answer within 0.35 seconds", 0.30, 0.70),
        ("trickle-1B-50ms-body", h_trickle_body, "GET", "", "0.35", "ERR", "no answer within 0.35 seconds", 0.30, 0.70),
        ("infinite-chunked-slow", h_inf_chunked_slow, "GET", "", "0.35", "ERR", "no answer within 0.35 seconds", 0.30, 0.70),
        ("infinite-chunked-fast-10MB-cap", h_inf_chunked_fast, "GET", "", "3.0", "ERR", "the answer is larger than 10 MB", 0.0, 2.5),
        ("half-close-shut-wr-mid-hdr", h_half_close_mid_hdr, "GET", "", "2.0", "ERR", "unexpected EOF", 0.0, 0.5),
        ("half-close-shut-wr-mid-body", h_half_close_mid_body, "GET", "", "2.0", "ERR", "unexpected EOF", 0.0, 0.5),
        ("half-close-shut-rd-early-413", h_half_close_shut_rd_reply_early, "POST", "A" * 200000, "2.0", "OK", 413, 0.0, 1.0),
    ]

    for name, fn, method, body, to, exp_kind, exp_val, tmin, tmax in scenarios:
        checked += 1
        srv = SlowServer(fn)
        try:
            raw, dt = send_req(f"http://127.0.0.1:{srv.port}/test", method=method, body=body, timeout=to)
            kind, val, fd_d, pl = parse_resp(raw)
            if kind != exp_kind:
                fails.append(f"{name}: got {kind} {val!r}, expected {exp_kind} {exp_val!r}")
            elif exp_kind == "ERR" and exp_val not in val:
                fails.append(f"{name}: wrong error {val!r}, expected substring {exp_val!r}")
            elif exp_kind == "OK" and val != exp_val:
                fails.append(f"{name}: wrong status {val}, expected {exp_val}")
            if not (tmin <= dt <= tmax):
                fails.append(f"{name}: timing {dt:.3f}s outside [{tmin}, {tmax}]")
            # Open fds outside the connection pool must be 0!
            if fd_d != pl:
                fails.append(f"{name}: FD LEAK! fds_delta={fd_d} != pooled={pl}")
            # Good pooled server must still succeed cleanly
            graw, _ = send_req(f"http://127.0.0.1:{good.port}/check", timeout="2")
            gkind, gval, gfd, gpl = parse_resp(graw)
            if gkind != "OK" or gval != 200 or gfd != gpl:
                fails.append(f"{name}: pool poisoned or fd leak on follow-up: {graw}")
        finally:
            srv.close()

    # Final pool drain: verify 0 leaked fds in the entire process
    checked += 1
    p.stdin.write(b"DRAIN\n")
    p.stdin.flush()
    drain = p.stdout.readline().decode().strip()
    p.stdin.close()
    rc = p.wait(timeout=10)
    err = p.stderr.read().decode(errors="replace")
    good.close()
    if rc != 0 or "delta=0 " not in drain or "pooled=0" not in drain:
        fails.append(f"final drain: rc={rc} drain={drain!r} err={err[:200]}")

    print(f"test_slowloris: {checked} checks, {len(fails)} failed")
    for f in fails:
        print("  FAIL:", f)
    print("SLOWLORIS OK" if not fails else "SLOWLORIS FAILED")
    sys.exit(1 if fails else 0)


if __name__ == "__main__":
    main()
