"""Adversarial injection and request-smuggling tests for native fetch.

Verifies CR, LF, CRLF, NUL, spaces, tabs, DEL, and C0 controls in URL components,
HTTP methods, header names, and header values cannot inject headers or smuggle a
second HTTP request on the wire. Optionally compares refusals against Go (--go PROG).
"""
import http.server, queue, socket, subprocess, sys, threading, time


class WireRecorder:
    """Raw TCP server on 127.0.0.1 that records every raw request received."""
    def __init__(self):
        self.s = socket.socket()
        self.s.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        self.s.bind(("127.0.0.1", 0))
        self.s.listen(64)
        self.port = self.s.getsockname()[1]
        self.reqs = []
        self.lock = threading.Lock()
        self.stop_flag = False
        self.th = threading.Thread(target=self._loop, daemon=True)
        self.th.start()

    def _loop(self):
        self.s.settimeout(0.2)
        while not self.stop_flag:
            try:
                c, _ = self.s.accept()
            except socket.timeout:
                continue
            except OSError:
                break
            threading.Thread(target=self._serve, args=(c,), daemon=True).start()

    def _serve(self, c):
        data = bytearray()
        try:
            c.settimeout(0.5)
            while b"\r\n\r\n" not in data:
                b = c.recv(65536)
                if not b:
                    break
                data.extend(b)
            head, sep, rest = bytes(data).partition(b"\r\n\r\n")
            cl = 0
            for ln in head.split(b"\r\n")[1:]:
                if ln.lower().startswith(b"content-length:"):
                    cl = int(ln.split(b":", 1)[1].strip())
            while sep and len(rest) < cl:
                b = c.recv(65536)
                if not b:
                    break
                rest += b
                data.extend(b)
            # Check briefly for any smuggled pipelined bytes
            c.settimeout(0.02)
            try:
                extra = c.recv(4096)
                if extra:
                    data.extend(extra)
            except (socket.timeout, OSError):
                pass
            c.sendall(b"HTTP/1.1 200 OK\r\nConnection: close\r\nContent-Length: 2\r\n\r\nok")
        except OSError:
            pass
        finally:
            with self.lock:
                if data:
                    self.reqs.append(bytes(data))
            c.close()

    def clear(self):
        with self.lock:
            self.reqs.clear()

    def take(self):
        time.sleep(0.02)
        with self.lock:
            out = list(self.reqs)
            self.reqs.clear()
            return out

    def close(self):
        self.stop_flag = True
        self.s.close()


class GoClient:
    def __init__(self, prog):
        self.lines, self.out = queue.Queue(), queue.Queue()
        me = self
        class H(http.server.BaseHTTPRequestHandler):
            protocol_version = "HTTP/1.1"
            def log_message(self, *a): pass
            def _ans(self, b):
                self.send_response(200)
                self.send_header("Content-Length", str(len(b)))
                self.end_headers()
                self.wfile.write(b)
            def do_GET(self): self._ans(me.lines.get().encode())
            def do_POST(self):
                me.out.put(self.rfile.read(int(self.headers["Content-Length"])).decode())
                self._ans(b"")
        self.srv = http.server.ThreadingHTTPServer(("127.0.0.1", 0), H)
        self.srv.daemon_threads = True
        threading.Thread(target=self.srv.serve_forever, daemon=True).start()
        self.url = f"http://127.0.0.1:{self.srv.server_address[1]}"
        self.p = subprocess.Popen([prog, self.url], stdout=subprocess.PIPE, stderr=subprocess.PIPE)

    def call(self, line):
        self.lines.put(line)
        return self.out.get(timeout=10).strip().split()

    def close(self):
        self.lines.put("")
        self.p.wait(timeout=5)
        self.srv.shutdown()
        self.srv.server_close()


def hx(s):
    if isinstance(s, str):
        b = s.encode("utf-8")
    else:
        b = s
    return b.hex() or "-"


def run_c_batch(harness, reqs):
    p = subprocess.Popen([harness, "req"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    out = []
    for url, method, body, headers in reqs:
        parts = [hx(url), hx(method), hx(body), "2"]
        for k, v in headers:
            parts.extend([hx(k), hx(v)])
        p.stdin.write((" ".join(parts) + "\n").encode())
        p.stdin.flush()
        out.append(p.stdout.readline().decode().strip())
    p.stdin.write(b"DRAIN\n")
    p.stdin.flush()
    drain_line = p.stdout.readline().decode().strip()
    p.stdin.close()
    rc = p.wait(timeout=10)
    err = p.stderr.read().decode(errors="replace")
    return out, drain_line, rc, err


def main():
    harness = sys.argv[1]
    go_prog = sys.argv[sys.argv.index("--go") + 1] if "--go" in sys.argv else None
    rec = WireRecorder()
    base = f"http://127.0.0.1:{rec.port}"
    go = GoClient(go_prog) if go_prog else None
    fails = []
    checked = 0

    def check_refused(name, url, method="GET", body="", headers=(), compare_go=True):
        nonlocal checked
        checked += 1
        rec.clear()
        lines, drain, rc, err = run_c_batch(harness, [(url, method, body, headers)])
        wire = rec.take()
        if rc != 0:
            fails.append(f"{name}: harness crashed rc={rc} err={err[:200]}")
            return
        res = lines[0]
        if not res.startswith("ERR "):
            fails.append(f"{name}: EXPECTED REFUSAL, got {res!r} wire={wire!r}")
        if wire:
            fails.append(f"{name}: BYTES HIT WIRE despite refusal: {wire!r}")
        if "delta=0 " not in drain:
            fails.append(f"{name}: fd leak after refusal: {drain}")
        if go and compare_go:
            parts = [hx(url), hx(method), hx(body), "2"]
            for k, v in headers:
                parts.extend([hx(k), hx(v)])
            rec.clear()
            gres = go.call(" ".join(parts))
            gwire = rec.take()
            if gres[0] != "ERR":
                fails.append(f"{name}: Go ACCEPTED while C refused (Go={gres[0]}, wire={gwire!r})")

    def check_safe_on_wire(name, url, method="GET", body="", headers=(), forbidden_substrs=(b"X-Smuggled", b"X-Evil", b"POST /smuggle")):
        nonlocal checked
        checked += 1
        rec.clear()
        lines, drain, rc, err = run_c_batch(harness, [(url, method, body, headers)])
        wire = rec.take()
        if rc != 0:
            fails.append(f"{name}: harness crashed rc={rc} err={err[:200]}")
            return
        if "delta=0 " not in drain:
            fails.append(f"{name}: fd leak: {drain}")
        for raw in wire:
            head, _, req_body = raw.partition(b"\r\n\r\n")
            lines_h = head.split(b"\r\n")
            first_line = lines_h[0]
            header_lines = b"\r\n".join(lines_h[1:])
            # First line must have exactly 2 spaces: METHOD SP TARGET SP HTTP/1.1
            if first_line.count(b" ") != 2 or not first_line.endswith(b" HTTP/1.1"):
                fails.append(f"{name}: malformed/smuggled request line: {first_line!r}")
            for bad in forbidden_substrs:
                if bad in header_lines:
                    fails.append(f"{name}: INJECTED HEADER {bad!r} appeared in request headers: {head!r}")
            # Must not contain bare CR, LF, or NUL inside any line
            for ln in lines_h:
                if b"\r" in ln or b"\n" in ln or b"\x00" in ln:
                    fails.append(f"{name}: raw CR/LF/NUL inside header line: {ln!r}")
        if len(wire) > 1:
            fails.append(f"{name}: SMUGGLED SECOND REQUEST ({len(wire)} requests on wire!)")

    # 1. URL scheme injections
    for label, u in [
        ("scheme-cr", f"ht\rtp://127.0.0.1:{rec.port}/"),
        ("scheme-lf", f"ht\ntp://127.0.0.1:{rec.port}/"),
        ("scheme-crlf", f"http\r\nX-Evil: 1://127.0.0.1:{rec.port}/"),
        ("scheme-nul", f"ht\x00tp://127.0.0.1:{rec.port}/"),
        ("scheme-space", f"http ://127.0.0.1:{rec.port}/"),
        ("scheme-tab", f"http\t://127.0.0.1:{rec.port}/"),
        ("scheme-lead-space", f" http://127.0.0.1:{rec.port}/"),
    ]:
        check_refused(label, u)

    # 2. URL host / port / userinfo injections
    for label, u in [
        ("host-crlf", f"http://127.0.0.1:{rec.port}\r\nX-Evil: 1/"),
        ("host-lf", f"http://127.0.0.1:{rec.port}\nX-Evil: 1/"),
        ("host-cr", f"http://127.0.0.1:{rec.port}\rX-Evil: 1/"),
        ("host-nul", f"http://127.0.0.1\x00:{rec.port}/"),
        ("host-space", f"http://127.0.0.1 :{rec.port}/"),
        ("host-tab", f"http://127.0.0.1\t:{rec.port}/"),
        ("host-del", f"http://127.0.0.1\x7f:{rec.port}/"),
        ("host-pct-crlf", f"http://127.0.0.1%0d%0aX-Evil:1/"),
        ("host-v6-zone-crlf", f"http://[::1%25%0d%0a]:{rec.port}/"),
        ("port-crlf", f"http://127.0.0.1:{rec.port}\r\nX-Evil: 1/"),
        ("port-space", f"http://127.0.0.1:{rec.port} /"),
        ("port-nul", f"http://127.0.0.1:{rec.port}\x00/"),
        ("user-crlf", f"http://u\r\nX-Evil: 1:p@127.0.0.1:{rec.port}/"),
        ("pass-crlf", f"http://u:p\r\nX-Evil: 1@127.0.0.1:{rec.port}/"),
        ("user-nul", f"http://u\x00:p@127.0.0.1:{rec.port}/"),
        ("user-space", f"http://u s:p@127.0.0.1:{rec.port}/"),
        ("user-tab", f"http://u\t:p@127.0.0.1:{rec.port}/"),
    ]:
        check_refused(label, u)

    # 3. URL path & query control char injections
    for label, u in [
        ("path-crlf", f"{base}/a\r\nX-Evil: 1"),
        ("path-lf", f"{base}/a\nX-Evil: 1"),
        ("path-cr", f"{base}/a\rX-Evil: 1"),
        ("path-nul", f"{base}/a\x00b"),
        ("path-tab", f"{base}/a\tb"),
        ("path-del", f"{base}/a\x7fb"),
        ("path-c0-01", f"{base}/a\x01b"),
        ("path-c0-1f", f"{base}/a\x1fb"),
        ("query-crlf", f"{base}/?a=1\r\nX-Evil: 1"),
        ("query-lf", f"{base}/?a=1\nX-Evil: 1"),
        ("query-cr", f"{base}/?a=1\rX-Evil: 1"),
        ("query-nul", f"{base}/?a=1\x00b"),
        ("query-tab", f"{base}/?a=1\tb"),
        ("query-del", f"{base}/?a=1\x7f"),
    ]:
        check_refused(label, u)

    # 4. URL path/query/userinfo/fragment characters that ARE accepted must NEVER inject on wire
    for label, u in [
        ("path-space-smuggle", f"{base}/a HTTP/1.1\x20X-Evil:1"),
        ("query-space-smuggle", f"{base}/?a=1 HTTP/1.1"),
        ("path-pct-crlf", f"{base}/a%0d%0aX-Evil:%201"),
        ("path-pct-crlf-and-space", f"{base}/a%0d%0aX-Evil: 1"),
        ("query-pct-crlf", f"{base}/?a=%0d%0aX-Evil:%201"),
        ("user-pct-crlf", f"http://u%0d%0aX-Evil:p@127.0.0.1:{rec.port}/"),
        ("frag-crlf", f"{base}/ok#\r\nX-Evil: 1"),
        ("frag-nul", f"{base}/ok#\x00X-Evil: 1"),
    ]:
        check_safe_on_wire(label, u)

    # 5. HTTP method injections
    for label, m in [
        ("method-crlf", "GET\r\nX-Evil: 1"),
        ("method-lf", "GET\nX-Evil: 1"),
        ("method-cr", "GET\rX-Evil: 1"),
        ("method-nul", "GET\x00"),
        ("method-space", "GET / HTTP/1.1"),
        ("method-lead-space", " GET"),
        ("method-trail-space", "GET "),
        ("method-tab", "GET\t"),
        ("method-colon", "GET:1"),
        ("method-del", "GET\x7f"),
        ("method-c0", "GET\x01"),
        ("method-smuggle-full", "GET / HTTP/1.1\r\nHost: 127.0.0.1\r\n\r\nPOST /smuggle HTTP/1.1"),
    ]:
        check_refused(label, base + "/", method=m)

    # 6. Header name injections
    for label, k in [
        ("hname-crlf", "X-A\r\nX-Evil"),
        ("hname-lf", "X-A\nX-Evil"),
        ("hname-cr", "X-A\rX-Evil"),
        ("hname-nul", "X-A\x00B"),
        ("hname-space", "X A"),
        ("hname-lead-space", " X-A"),
        ("hname-trail-space", "X-A "),
        ("hname-tab", "X\tA"),
        ("hname-colon", "X-A:1"),
        ("hname-empty", ""),
        ("hname-del", "X-A\x7f"),
        ("hname-c0", "X-\x01A"),
    ]:
        check_refused(label, base + "/", headers=[(k, "1")])

    # 7. Header value injections (custom, Host, User-Agent, Content-Type, Content-Length, Transfer-Encoding)
    for hdr in ["X-Test", "Host", "User-Agent", "Content-Type", "Content-Length", "Transfer-Encoding", "Authorization"]:
        for label, v in [
            ("crlf", "ok\r\nX-Evil: 1"),
            ("lf", "ok\nX-Evil: 1"),
            ("cr", "ok\rX-Evil: 1"),
            ("nul", "ok\x00evil"),
            ("del", "ok\x7f"),
            ("c0-01", "ok\x01"),
            ("c0-0b", "ok\x0b"),
            ("c0-0c", "ok\x0c"),
            ("c0-1b", "ok\x1b"),
        ]:
            check_refused(f"hval-{hdr}-{label}", base + "/", headers=[(hdr, v)])

    # 8. Header smuggling via forbidden framing headers (Host, Content-Length, Transfer-Encoding, Trailer)
    smuggle_body = "POST /smuggle HTTP/1.1\r\nHost: 127.0.0.1\r\nContent-Length: 0\r\n\r\n"
    for label, method, body, hdrs in [
        ("override-host", "GET", "", [("Host", "evil.example"), ("host", "evil2.example")]),
        ("override-cl-zero", "POST", smuggle_body, [("Content-Length", "0")]),
        ("override-te-chunked", "POST", "0\r\n\r\n" + smuggle_body, [("Transfer-Encoding", "chunked")]),
        ("override-trailer", "POST", "abc", [("Trailer", "X-Evil")]),
        ("get-with-smuggle-body", "GET", smuggle_body, []),
        ("head-with-smuggle-body", "HEAD", smuggle_body, []),
        ("delete-with-smuggle-body", "DELETE", smuggle_body, []),
        ("canon-collision-clean-wins", "GET", "", [("x-a", "bad\r\nX-Evil: 1"), ("X-A", "clean")]),
    ]:
        check_safe_on_wire(label, base + "/", method=method, body=body, headers=hdrs)
        # Verify forbidden Host/CL/TE did NOT override framing
        rec.clear()
        lines, _, rc, _ = run_c_batch(harness, [(base + "/", method, body, hdrs)])
        wire = rec.take()
        if rc == 0 and wire:
            head, _, wbody = wire[0].partition(b"\r\n\r\n")
            if b"evil.example" in head or b"evil2.example" in head:
                fails.append(f"{label}: Host header override leaked onto wire: {head!r}")
            if b"Transfer-Encoding:" in head:
                fails.append(f"{label}: Transfer-Encoding header leaked onto wire: {head!r}")
            if body and (f"Content-Length: {len(body)}".encode() not in head or wbody != body.encode()):
                fails.append(f"{label}: body framing mismatch head={head!r} body_len={len(wbody)}")

    # 9. Canonical collision where bad value is second MUST be refused
    check_refused("canon-collision-bad-wins", base + "/", headers=[("x-a", "clean"), ("X-A", "bad\r\nX-Evil: 1")])

    # 10. Tab in header value IS valid per RFC 7230 / Go and must not inject headers
    check_safe_on_wire("hval-tab-valid", base + "/", headers=[("X-Tab", "a\tb")])

    rec.close()
    if go:
        go.close()
    print(f"test_injection: {checked} checks, {len(fails)} failed")
    for f in fails:
        print("  FAIL:", f)
    print("INJECTION OK" if not fails else "INJECTION FAILED")
    sys.exit(1 if fails else 0)


if __name__ == "__main__":
    main()
