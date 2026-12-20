"""Semantics & safety acceptance tests:
1. Userinfo password MUST NEVER appear in any error message
2. Redirects (301/302/303/307/308) are returned as-is and NEVER followed
3. POST reuse after 250ms / 2 answers (commit 813d4ed) and stale close right before POST
4. rt_fetch_changed refuses fetch after table mutation (live & fake_fetch modes)
5. NET_STOP cancellation at every wait point (including obs-fold peek at fetch.c:516)
"""
import os, shutil, socket, struct, subprocess, sys, tempfile, threading, time


def hx(s):
    return s.encode().hex() or "-"


class SimpleServer:
    def __init__(self, handler):
        self.s = socket.socket()
        self.s.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        self.s.bind(("127.0.0.1", 0))
        self.s.listen(64)
        self.port = self.s.getsockname()[1]
        self.handler = handler
        self.stop_ev = threading.Event()
        self.hits = 0
        self.conn_log = []
        threading.Thread(target=self._loop, daemon=True).start()

    def _loop(self):
        k = 0
        self.s.settimeout(0.1)
        while not self.stop_ev.is_set():
            try:
                c, _ = self.s.accept()
            except socket.timeout:
                continue
            except OSError:
                break
            threading.Thread(target=self._run, args=(c, k), daemon=True).start()
            k += 1

    def _run(self, c, k):
        try:
            c.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
            self.handler(c, k, self)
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
    head, _, rest = b.partition(b"\r\n\r\n")
    cl = 0
    for ln in head.split(b"\r\n")[1:]:
        if ln.lower().startswith(b"content-length:"):
            cl = int(ln.split(b":", 1)[1].strip())
    while len(rest) < cl:
        x = c.recv(65536)
        if not x:
            break
        rest += x
    return head + b"\r\n\r\n" + rest


def main():
    harness = sys.argv[1]
    fails = []
    checked = 0

    # --- 1. Userinfo password must NEVER appear in error messages ---
    SECRET = "TopSecretPw987654"
    # Find a closed port
    tmp_s = socket.socket()
    tmp_s.bind(("127.0.0.1", 0))
    dead_port = tmp_s.getsockname()[1]
    tmp_s.close()

    stall_srv = SimpleServer(lambda c, k, s: s.stop_ev.wait(10))
    bad_http_srv = SimpleServer(lambda c, k, s: (read_req(c), c.sendall(b"NOT_HTTP\r\n\r\n")))
    big_srv = SimpleServer(lambda c, k, s: (read_req(c), c.sendall(b"HTTP/1.1 200 OK\r\nContent-Length: %d\r\n\r\n" % ((10 << 20) + 1) + b"x" * ((10 << 20) + 1))))

    err_cases = [
        ("pw-conn-refused", f"http://alice:{SECRET}@127.0.0.1:{dead_port}/", "GET", "", "2", []),
        ("pw-timeout", f"http://alice:{SECRET}@127.0.0.1:{stall_srv.port}/", "GET", "", "0.2", []),
        ("pw-bad-method", f"http://alice:{SECRET}@127.0.0.1:{dead_port}/", "BAD METHOD", "", "2", []),
        ("pw-bad-hdr-name", f"http://alice:{SECRET}@127.0.0.1:{dead_port}/", "GET", "", "2", [("Bad Name", "1")]),
        ("pw-bad-hdr-val", f"http://alice:{SECRET}@127.0.0.1:{dead_port}/", "GET", "", "2", [("X-A", "a\r\nb")]),
        ("pw-bad-port", f"http://alice:{SECRET}@127.0.0.1:99999/", "GET", "", "2", []),
        ("pw-bad-scheme", f"ftp://alice:{SECRET}@127.0.0.1:{dead_port}/", "GET", "", "2", []),
        ("pw-bad-http", f"http://alice:{SECRET}@127.0.0.1:{bad_http_srv.port}/", "GET", "", "2", []),
        ("pw-over-10MB", f"http://alice:{SECRET}@127.0.0.1:{big_srv.port}/", "GET", "", "5", []),
    ]
    p = subprocess.Popen([harness, "req"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    for name, url, method, body, to, hdrs in err_cases:
        checked += 1
        parts = [hx(url), hx(method), hx(body), to]
        for k, v in hdrs:
            parts.extend([hx(k), hx(v)])
        p.stdin.write((" ".join(parts) + "\n").encode())
        p.stdin.flush()
        line = p.stdout.readline().decode().strip()
        toks = line.split()
        if not toks or toks[0] != "ERR":
            fails.append(f"{name}: expected ERR, got {line!r}")
        else:
            msg = bytes.fromhex(toks[3].replace("-", "")).decode(errors="replace")
            if SECRET in msg:
                fails.append(f"{name}: PASSWORD LEAKED in error message: {msg!r}")
    p.stdin.write(b"DRAIN\n")
    p.stdin.flush()
    p.stdout.readline()
    p.stdin.close()
    p.wait(timeout=5)
    stall_srv.close()
    bad_http_srv.close()
    big_srv.close()

    # 1b. Also check fake_fetch missing-fake error message (fetch.c:1485)
    checked += 1
    pf = subprocess.run([harness, "fakeerr", f"http://alice:{SECRET}@127.0.0.1:8080/api"], capture_output=True, text=True, timeout=5)
    if SECRET in pf.stdout:
        fails.append(f"pw-fake-missing: PASSWORD LEAKED in fake_fetch error: {pf.stdout.strip()!r}")

    # 1c. Adversarial safe_url edge cases (multiple :/ @, @ in path/query/fragment, NUL in pw, empty user/pw, scheme-relative)
    safe_cases = [
        ("http://alice:secret@127.0.0.1:80/a", "http://alice:xxxxx@127.0.0.1:80/a"),
        ("http://a:b:c@127.0.0.1:80/", "http://a:xxxxx@127.0.0.1:80/"),
        ("http://a:b@c:d@127.0.0.1:80/", "http://a:xxxxx@127.0.0.1:80/"),
        ("http://a@b:secret@127.0.0.1:80/", "http://a@b:xxxxx@127.0.0.1:80/"),
        ("http://:secret@127.0.0.1:80/", "http://:xxxxx@127.0.0.1:80/"),
        ("http://alice:@127.0.0.1:80/", "http://alice:xxxxx@127.0.0.1:80/"),
        ("http://alice:sec\x00ret@127.0.0.1:80/", "http://alice:xxxxx@127.0.0.1:80/"),
        ("http://alice:secret@", "http://alice:xxxxx@"),
        ("http://127.0.0.1:80/a:b@c", "http://127.0.0.1:80/a:b@c"),
        ("http://127.0.0.1:80?a:b@c", "http://127.0.0.1:80?a:b@c"),
        ("http://127.0.0.1:80#a:b@c", "http://127.0.0.1:80#a:b@c"),
        ("http://alice@[::1]:8080/a:b", "http://alice@[::1]:8080/a:b"),
        ("http://alice:secret@[::1]:8080/a:b", "http://alice:xxxxx@[::1]:8080/a:b"),
        ("//alice:secret@127.0.0.1/x", "//alice:xxxxx@127.0.0.1/x"),
        ("", ""),
    ]
    ps = subprocess.run([harness, "safeurl"], input="".join(hx(u) + "\n" for u, _ in safe_cases).encode(), capture_output=True, timeout=5)
    slines = ps.stdout.decode().splitlines()
    for (raw, want), got_hex in zip(safe_cases, slines):
        checked += 1
        got = bytes.fromhex(got_hex.replace("-", "")).decode("utf-8", "surrogateescape")
        if got != want:
            fails.append(f"safe_url({raw!r}): got {got!r}, want {want!r}")

    # --- 2. Redirects (301/302/303/307/308) returned as-is, NEVER followed ---
    trap = SimpleServer(lambda c, k, s: (setattr(s, "hits", s.hits + 1), read_req(c), c.sendall(b"HTTP/1.1 200 OK\r\nContent-Length: 4\r\n\r\ntrap")))
    redir_code = [301]
    def redir_h(c, k, s):
        if read_req(c):
            s.hits += 1
            loc = f"http://127.0.0.1:{trap.port}/secret-target".encode()
            c.sendall(f"HTTP/1.1 {redir_code[0]} Redirect\r\nLocation: ".encode() + loc + b"\r\nConnection: close\r\nContent-Length: 5\r\n\r\nmoved")
    redir = SimpleServer(redir_h)
    p = subprocess.Popen([harness, "req"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    for code in (301, 302, 303, 307, 308):
        checked += 1
        redir_code[0] = code
        p.stdin.write(f"{hx(f'http://127.0.0.1:{redir.port}/go')} {hx('POST')} {hx('secret-body')} 2\n".encode())
        p.stdin.flush()
        line = p.stdout.readline().decode().strip()
        toks = line.split()
        if not toks or toks[0] != "OK" or int(toks[1]) != code:
            fails.append(f"redirect-{code}: expected OK {code}, got {line!r}")
        elif bytes.fromhex(toks[5]) != b"moved":
            fails.append(f"redirect-{code}: wrong body {toks[5]}")
    p.stdin.close()
    p.wait(timeout=5)
    if trap.hits != 0:
        fails.append(f"redirects followed! trap server received {trap.hits} requests")
    trap.close()
    redir.close()

    # --- 3. POST reuse after 250ms / 2 answers (commit 813d4ed) ---
    OK = b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok"

    def run_post_seq(name, server_fn, reqs, exp_statuses, exp_conns):
        nonlocal checked
        checked += 1
        srv = SimpleServer(server_fn)
        try:
            p = subprocess.Popen([harness, "req"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            got = []
            for method, body, wait_s in reqs:
                if wait_s:
                    time.sleep(wait_s)
                p.stdin.write(f"{hx(f'http://127.0.0.1:{srv.port}/p')} {hx(method)} {hx(body)} 2\n".encode())
                p.stdin.flush()
                toks = p.stdout.readline().decode().strip().split()
                if toks[:1] == ["OK"]:
                    got.append(toks[1])
                else:
                    msg = bytes.fromhex(toks[3].replace("-", "")).decode(errors="replace")
                    got.append(msg.split("/p: ", 1)[-1])
            p.stdin.write(b"DRAIN\n")
            p.stdin.flush()
            drain = p.stdout.readline().decode().strip()
            p.stdin.close()
            p.wait(timeout=5)
            time.sleep(0.03)
            if got != exp_statuses or srv.conn_log != exp_conns or "delta=0 " not in drain:
                fails.append(f"{name}: got={got} (want {exp_statuses}) conns={srv.conn_log} (want {exp_conns}) drain={drain}")
        finally:
            srv.close()

    # 3a. Server closes after 1st answer with 20ms delay -> immediate 2nd POST must open new conn and succeed!
    def srv_close_delayed_after_1(c, k, s):
        if read_req(c):
            s.conn_log.append(k)
            c.sendall(OK)
            time.sleep(0.02)
            # closes without Connection: close!
    run_post_seq("post-immediate-after-1-close-delayed", srv_close_delayed_after_1,
                 [("POST", "a", 0), ("POST", "b", 0)], ["200", "200"], [0, 1])

    # 3b. Server keeps alive -> POST after 300ms reuses conn 0
    def srv_keep(c, k, s):
        while read_req(c):
            s.conn_log.append(k)
            c.sendall(OK)
    run_post_seq("post-reuse-after-300ms", srv_keep,
                 [("POST", "a", 0), ("POST", "b", 0.30)], ["200", "200"], [0, 0])

    # 3c. Server serves 2 answers -> 3rd immediate POST reuses proven conn 0
    run_post_seq("post-reuse-after-2-answers", srv_keep,
                 [("GET", "", 0), ("GET", "", 0), ("POST", "a", 0)], ["200", "200", "200"], [0, 0, 0])

    # 3d. Server closes idle proven conn RIGHT BEFORE POST -> fails cleanly, does NOT retry duplicate POST!
    def srv_close_on_3rd_req(c, k, s):
        if k == 0:
            for _ in range(2):
                if not read_req(c): return
                s.conn_log.append(k)
                c.sendall(OK)
            if read_req(c):
                s.conn_log.append(k)
                # close without answering!
        else:
            if read_req(c):
                s.conn_log.append(k)
                c.sendall(OK)
    run_post_seq("post-stale-close-no-dup-retry", srv_close_on_3rd_req,
                 [("GET", "", 0), ("GET", "", 0), ("POST", "charge=100", 0)],
                 ["200", "200", "http: server closed idle connection"], [0, 0, 0])

    # --- 4. rt_fetch_changed refuses fetch after table mutation ---
    ok_srv = SimpleServer(lambda c, k, s: (setattr(s, "hits", s.hits + 1), read_req(c), c.sendall(OK)))
    for mode_arg in ([], ["fake"]):
        checked += 1
        ok_srv.hits = 0
        p = subprocess.run([harness, "changed", f"http://127.0.0.1:{ok_srv.port}/"] + mode_arg, capture_output=True, text=True, timeout=5)
        lines = p.stdout.strip().splitlines()
        exp_msg = "fetch must come before the first change to a table: call fetch first, then change rows"
        if p.returncode != 0 or len(lines) < 2 or not lines[0].startswith("REFUSED fd_delta=0 msg=" + exp_msg) or "AFTER_CLEAR OK status=200" not in lines[1]:
            fails.append(f"rt_fetch_changed({mode_arg}): rc={p.returncode} lines={lines}")
        if not mode_arg and ok_srv.hits != 1: # 0 during refused, 1 after clear
            fails.append(f"rt_fetch_changed(live): expected 1 hit (only after clear), got {ok_srv.hits}")
    ok_srv.close()

    # --- 5. NET_STOP cancellation at every wait point (especially obs-fold peek fetch.c:516!) ---
    def h_obsfold_pause(c, k, s):
        read_req(c)
        c.sendall(b"HTTP/1.1 200 OK\r\nX-A: 1\r\n")
        s.stop_ev.wait(10)

    def h_body_pause(c, k, s):
        read_req(c)
        c.sendall(b"HTTP/1.1 200 OK\r\nContent-Length: 100\r\n\r\nabc")
        s.stop_ev.wait(10)

    def h_chunk_pause(c, k, s):
        read_req(c)
        c.sendall(b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n2\r\nab\r\n")
        s.stop_ev.wait(10)

    def h_silent(c, k, s):
        s.stop_ev.wait(10)

    for label, fn in [
        ("netstop-before-first-byte", h_silent),
        ("netstop-obsfold-peek-fetch516", h_obsfold_pause),
        ("netstop-mid-body", h_body_pause),
        ("netstop-mid-chunk", h_chunk_pause),
    ]:
        checked += 1
        srv = SimpleServer(fn)
        try:
            # Fire NET_STOP after 80ms so the server's initial bytes have been parsed and fetch is blocked in rt_wait
            p = subprocess.run([harness, "netstop", "0", "80", f"http://127.0.0.1:{srv.port}/s", "5"], capture_output=True, text=True, timeout=5)
            out = p.stdout.strip()
            if p.returncode != 0 or not out.startswith("ERR ") or "fd_delta=0" not in out or "the service stops" not in out:
                fails.append(f"{label}: bad netstop outcome: rc={p.returncode} out={out!r}")
            elif "calls_after_stop=0" not in out:
                fails.append(f"{label}: PROTOCOL VIOLATION: fetch called rt_wait AGAIN after rt_wait returned -1! ({out})")
        finally:
            srv.close()

    # --- 6. rerr on kept-alive connection: reset mid-header on reused conn must not poison pool or leak fd ---
    def srv_reuse_then_head_reset(c, k, s):
        if k == 0:
            for _ in range(2):
                if not read_req(c): return
                s.conn_log.append(k)
                c.sendall(OK)
            if read_req(c):
                s.conn_log.append(k)
                c.sendall(b"HTTP/1.1 200 OK\r\nX-A: 1\r\n")
                time.sleep(0.05)
                c.setsockopt(socket.SOL_SOCKET, socket.SO_LINGER, struct.pack("ii", 1, 0))
        else:
            if read_req(c):
                s.conn_log.append(k)
                c.sendall(OK)
    checked += 1
    rsrv = SimpleServer(srv_reuse_then_head_reset)
    try:
        p = subprocess.Popen([harness, "req"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        r_outs = []
        for _ in range(4):
            p.stdin.write(f"{hx(f'http://127.0.0.1:{rsrv.port}/p')} {hx('GET')} - 2\n".encode())
            p.stdin.flush()
            r_outs.append(p.stdout.readline().decode().strip())
        p.stdin.write(b"DRAIN\n")
        p.stdin.flush()
        drain = p.stdout.readline().decode().strip()
        p.stdin.close()
        p.wait(timeout=5)
        time.sleep(0.03)
        msg3 = bytes.fromhex(r_outs[2].split()[3]).decode(errors="replace") if r_outs[2].startswith("ERR") else r_outs[2]
        if (not r_outs[0].startswith("OK 200") or not r_outs[1].startswith("OK 200")
                or not r_outs[2].startswith("ERR") or "connection reset by peer" not in msg3
                or not r_outs[3].startswith("OK 200") or rsrv.conn_log != [0, 0, 0, 1] or "delta=0 " not in drain):
            fails.append(f"rerr-kept-alive-reset: outs={r_outs} msg3={msg3!r} conns={rsrv.conn_log} drain={drain}")
    finally:
        rsrv.close()

    # --- 7. rt_wait_poll negative/huge n & ms bounds clamping ---
    checked += 1
    pw = subprocess.run([harness, "waitpoll"], capture_output=True, text=True, timeout=5)
    wout = pw.stdout.strip()
    if pw.returncode != 0 or not wout.startswith("WAITPOLL r1=0 r2=0 r3=0 r4=8 r5=8 ready=1 ms=") or int(wout.split("ms=")[1]) >= 200:
        fails.append(f"waitpoll-bounds: rc={pw.returncode} out={wout!r}")

    print(f"test_semantics: {checked} checks, {len(fails)} failed")
    for f in fails:
        print("  FAIL:", f)
    print("SEMANTICS OK" if not fails else "SEMANTICS FAILED")
    sys.exit(1 if fails else 0)


if __name__ == "__main__":
    main()
