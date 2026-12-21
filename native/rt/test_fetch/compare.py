"""fetch of Zepto 0.2.6, which was Go's net/http, against fetch.c, over real connections on 127.0.0.1 and ::1.

    python3 compare.py GO_PROGRAM HARNESS [--random N] [--seed S]

GO_PROGRAM is prog.zepto built by the frozen zepto-026, HARNESS is harness.c (or, with --native, prog.zepto
built by the compiler of this repository). Both get the same requests. A server in
this file records the bytes of every request and gives the answer that the case prescribes, in pieces and
slowly where the case says so. What must be the same: status, type, headers, body, the text of an error
and the request as it was received. Ports of this side differ by nature and are written as PORT.
Known differences are named at their cases (`differs=`): there both outcomes are fixed here.
Cases with a name or an address that is not this computer run only with --names, and only where there is no
network (the dev container): Go on macOS asks the system, which takes 01.1.1.1 for 1.1.1.1 and asks real
DNS servers. Nothing here may leave the computer.
The last line is COMPARE OK or COMPARE FAILED."""
import gzip, http.server, os, queue, random, re, socket, struct, subprocess, sys, tempfile, threading, time

OK = b"HTTP/1.1 200 OK\r\nContent-Type: text/plain\r\nContent-Length: 2\r\n\r\nok"
R = random.Random(int(sys.argv[sys.argv.index("--seed") + 1]) if "--seed" in sys.argv else 1)

class Case:
    """answer: bytes, or a list of bytes, numbers (seconds to wait) and the words reset, hold (keep the connection
    open until the client goes), read (the rest of the request first). early: do not read the request first."""
    def __init__(self, name, url="{base}/", method="GET", body="", headers=None, timeout="10", answer=OK, early=False, differs=None, v6=False, names=False):
        self.name, self.url, self.method, self.body, self.headers, self.timeout = name, url, method, body, headers or {}, timeout
        self.answer = answer if isinstance(answer, list) else [answer]
        self.early, self.differs, self.v6, self.names = early, differs, v6, names

class Server:
    """One listener for one client program: the answer of the case that runs now, and what came."""
    def __init__(self):
        self.case, self.got, self.open, self.lock = None, [], 0, threading.Lock()
        while True:    # the same port for both families; five digits, so that lengths agree
            a, b = socket.socket(), socket.socket(socket.AF_INET6)
            b.setsockopt(socket.IPPROTO_IPV6, socket.IPV6_V6ONLY, 1)
            a.bind(("127.0.0.1", 0))
            self.port = a.getsockname()[1]
            try:
                b.bind(("::1", self.port))
                break
            except OSError: a.close(), b.close()
        for s in (a, b):
            s.listen(128)
            threading.Thread(target=self.accept, args=(s,), daemon=True).start()

    def accept(self, s):
        while True:
            c, _ = s.accept()
            self.open += 1
            threading.Thread(target=self.serve, args=(c, self.case), daemon=True).start()

    def serve(self, c, case):
        c.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
        data = bytearray()
        def more():
            b = c.recv(65536)
            data.extend(b)
            return b
        def rest():
            while b"\r\n\r\n" not in data:
                if not more(): return
            head, _, _ = bytes(data).partition(b"\r\n\r\n")
            m = re.search(rb"\r\nContent-Length: (\d+)", head)
            while m and len(data) < len(head) + 4 + int(m.group(1)):
                if not more(): return
        try:
            if b"Expect: 100-continue" in b"".join(k.encode() + b": " + v.encode() for k, v in case.headers.items()):
                while b"\r\n\r\n" not in data: more()
            elif not case.early: rest()
            for step in case.answer:
                if isinstance(step, (int, float)): time.sleep(step)
                elif step == "read": rest()
                elif step == "hold":
                    while more(): pass
                elif step == "reset": c.setsockopt(socket.SOL_SOCKET, socket.SO_LINGER, struct.pack("ii", 1, 0))
                else: c.sendall(step)
            if "reset" not in case.answer:
                c.shutdown(socket.SHUT_WR)
                c.settimeout(0.02)   # a client that keeps the connection for later closes it only then
                while more(): pass
        except OSError: pass
        with self.lock: self.got.append(bytes(data))
        c.close()

class Control:
    """Gives the Go program its lines and takes what it prints: two queues over HTTP."""
    def __init__(self):
        self.lines, self.out = queue.Queue(), queue.Queue()
        me = self
        class H(http.server.BaseHTTPRequestHandler):
            protocol_version = "HTTP/1.1"
            def log_message(self, *a): pass
            def answer(self, b):
                self.send_response(200), self.send_header("Content-Length", str(len(b))), self.end_headers()
                self.wfile.write(b)
            def do_GET(self): self.answer(me.lines.get().encode())
            def do_POST(self):
                me.out.put(self.rfile.read(int(self.headers["Content-Length"])).decode())
                self.answer(b"")
        self.s = http.server.ThreadingHTTPServer(("127.0.0.1", 0), H)
        self.s.daemon_threads = True
        threading.Thread(target=self.s.serve_forever, daemon=True).start()
        self.url = "http://127.0.0.1:%d" % self.s.server_address[1]

class Client:
    def __init__(self, cmd, go):
        self.control = Control() if go else None
        self.p = subprocess.Popen(cmd + ([self.control.url] if go else []), stdin=subprocess.PIPE, stdout=subprocess.PIPE)
        self.server = Server()

    def send(self, line):
        if self.control: self.control.lines.put(line)
        elif line: self.p.stdin.write((line + "\n").encode()), self.p.stdin.flush()
        else: self.p.stdin.close()

    def receive(self):
        if not self.control: return self.p.stdout.readline().decode()
        while True:
            try: return self.control.out.get(timeout=1)
            except queue.Empty:
                if self.p.poll() is not None: return ""

    def run(self, case, dead):
        s = self.server
        s.case, s.got, s.open = case, [], 0
        base = "http://%s:%d" % ("[::1]" if case.v6 else "127.0.0.1", s.port)
        def fill(t): return t.replace("{base}", base).replace("{port}", str(s.port)).replace("{dead}", str(dead))
        enc = lambda t: (t.encode("utf-8", "surrogateescape").hex() or "-")
        line = [enc(fill(case.url)), enc(case.method), enc(case.body), case.timeout]
        for k, v in case.headers.items(): line += [enc(k), enc(v)]
        t = time.time()
        self.send(" ".join(line))
        return line, t

    def result(self, t, dead):
        out = self.receive().split()
        self.took = time.time() - t
        if not out: return "THE PROGRAM HAS ENDED"
        f = [bytes.fromhex(x.replace("-", "")).decode("utf-8", "surrogateescape") if i > 0 and not (out[0] == "OK" and i == 1) else x for i, x in enumerate(out)]
        return tuple(re.sub(r"(127\.0\.0\.1|\[::1\]|localhost):\d+", lambda m: m.group(0) if m.group(0).endswith(":%d" % dead) else m.group(1) + ":PORT", x) for x in f)

    def requests(self):
        for k in range(1500):   # the threads of the server write down what they got when the connection is closed
            with self.server.lock:
                if len(self.server.got) >= max(self.server.open, k < 5): break
            time.sleep(0.002)
        with self.server.lock: got = list(self.server.got)
        return tuple(re.sub(rb":0?%d\b" % self.server.port, b":PORT", g) for g in got)

def resp(status=b"200 OK", *lines, body=b"", length=True, version=b"HTTP/1.1"):
    h = b"".join(l + b"\r\n" for l in lines)
    if length: h += b"Content-Length: %d\r\n" % len(body)
    return version + b" " + status + b"\r\n" + h + b"\r\n" + body

def chunked(*parts, trailer=b"", last=b"0\r\n"):
    return b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n" + b"".join(b"%x\r\n%s\r\n" % (len(p), p) for p in parts) + last + trailer + b"\r\n"

def pieces(b, r, slow=0.0):
    out = []
    while b:
        n = r.choice([1, 1, 2, 3, 7, 50, 1000, 5000])
        out += [b[:n], slow]
        b = b[n:]
    return out

def cases():
    C = []
    def c(name, **k): C.append(Case(name, **k))
    # addresses
    for u in ["{base}", "{base}/", "{base}/a/b", "{base}/a%20b", "{base}/a b", "{base}/é", "{base}/%c3%a9", "{base}/a%2Fb", "{base}//a", "{base}/a/../b", "{base}/./a", "{base}?q=1", "{base}/?", "{base}/a??b",
              "{base}/a?q=%zz", "{base}/a?q=é", "{base}/a?x=1&y=2;z", "{base}/a#frag", "{base}/a?q#f?g", "{base}/#", "{base}/(a)'!*", "{base}/a\"b", "{base}/[x]", "{base}/a|b", "{base}/a\\b", "{base}/a^b", "{base}/%41",
              "{base}/:@&=+$,;", "{base}/%7e~", "HTTP://127.0.0.1:{port}/", "http://127.0.0.1:0{port}/", "http://LOCALHOST:{port}/", "http://localhost:{port}/x", "http://[::1]:{port}/", "http://[0:0:0:0:0:0:0:1]:{port}/",
              "http://[::ffff:127.0.0.1]:{port}/", "http://[::FFFF:7f00:1]:{port}/", "http://:{port}/", "http://0.0.0.0:{port}/", "http://u:p@127.0.0.1:{port}/", "http://u@127.0.0.1:{port}/", "http://:p@127.0.0.1:{port}/",
              "http://u:p:q@127.0.0.1:{port}/", "http://a%40b:%2f%3a@127.0.0.1:{port}/", "http://a@b:c@127.0.0.1:{port}/", "http://%0a%0d:x@127.0.0.1:{port}/", "http://u p@127.0.0.1:{port}/"]:
        c("address " + u, url=u)
    c("address http://é:x@127.0.0.1:{port}/", url="http://é:x@127.0.0.1:{port}/", differs="redacted")
    for u in ["", " ", "/", "a", "127.0.0.1", "localhost:80", "http:", "http:/", "http://", "http:///", "http:///a", "http:a", "http:/a", "//127.0.0.1/", "://x", "ftp://127.0.0.1/", "file:///etc/hosts", " http://127.0.0.1/",
              "http ://127.0.0.1/", "http://127.0.0.1:x/", "http://127.0.0.1:80x/", "http://127.0.0.1:-1/", "http://127.0.0.1: 80/", "http://127.0.0.1:1:2/", "http://a b/", "http://127.0.0.1 /", "http://[::1", "http://::1/",
              "http://[::1]x/", "http://[::1]:x/", "http://[127.0.0.1]/", "http://[::g]/", "http://[]/", "http://[1:2]/", "http://x[::1]/", "http://%41/", "http://127.0.0.1/%", "http://127.0.0.1/%4", "http://127.0.0.1/%zz",
              "http://127.0.0.1/a\nb", "http://127.0.0.1/a\r\nX-Evil: 1", "http://127.0.0.1/a\tb", "http://127.0.0.1/\x00", "http://127.0.0.1/?a\r\nX-Evil: 1", "http://127.0.0.1/?\x7f", "http://127.0.0.1\r\nX-Evil: 1/",
              "http://127.0.0.1/#\n%", "http://127.0.0.1/#%zz", "http://@/", "http://{{a}}/", "http://a\\b/", "httpss://127.0.0.1/", "ws://127.0.0.1/", "mailto:a@b", "javascript:alert(1)"]:
        c("refused address " + repr(u), url=u, names=True)
    c("refused address with password", url="http://a:b@/", names=True, differs="redacted")
    for u in ["http://127.0.0.1:{dead}/", "http://[::1]:{dead}/", "http://localhost:{dead}/", "http://127.0.0.1:99999/", "http://127.0.0.1:65536/", "http://127.0.0.1:4294967297/", "http://127.0.0.1:99999999999999999999/",
              "http://:{dead}/"]:
        c("no connection " + u[:40], url=u, timeout="3")
    for u in ["http://a..b/", "http://-a/", "http://a-/", "http://1.2.3/", "http://127.0.0.1.1/", "http://256.1.1.1/", "http://01.1.1.1/", "http://1/", "http://a%25b/", "http://<a>/", "http://\"/", "http://a,b/",
              "http://x.onion/", "http://" + "a" * 64 + ".b/", "http://" + "a." * 127 + "b/", "http://x.test/", "http://x.test.:81/", "http://x/"]:
        c("no such name " + u[:40], url=u, timeout="3", names=True)
    c("a space in the query", url="{base}/a?q=x y", differs="query")
    c("https", url="https://127.0.0.1:{dead}/", differs="https")
    # methods
    for m in ["GET", "POST", "PUT", "PATCH", "DELETE", "OPTIONS", "HEAD", "TRACE", "CONNECT", "get", "post", "PROPFIND", "X-Y_z", "", "!#$%&'*+-.^_`|~"]:
        c("method " + repr(m), method=m)
        c("method with a body " + repr(m), method=m, body="{}")
    for m in ["G ET", "GET ", " GET", "GET\r\nX: 1", "GET /x HTTP/1.1\r\nX: 1\r\n\r\n", "GÉT", "\n", "(", "GET\x00", "a/b", "`x`"]: c("bad method " + repr(m), method=m)
    # headers
    for h in [{"X-A": "1"}, {"x-a": "1", "X-B": "2", "a": "3"}, {"x-a": "1", "X-A": "2"}, {"X-A": ""}, {"X-A": "  a  b  "}, {"X-A": "\ta\t"}, {"X-A": "é"}, {"X-A": "a, b"}, {"x_a": "1"}, {"123": "1"}, {"ETAG": "x"},
              {"Host": "evil.test"}, {"host": "a"}, {"Content-Length": "5"}, {"content-length": "0"}, {"Transfer-Encoding": "chunked"}, {"Trailer": "X"}, {"User-Agent": "me/1"}, {"user-agent": ""}, {"User-Agent": "  "},
              {"User-Agent": " a "}, {"Accept-Encoding": "identity"}, {"Accept-Encoding": ""}, {"accept-encoding": "gzip"}, {"Range": "bytes=0-1"}, {"Range": ""}, {"Connection": "close"}, {"Connection": "keep-alive"},
              {"Connection": "upgrade", "Upgrade": "x"}, {"Authorization": "Bearer t"}, {"Cookie": "a=1; b=2"}, {"Content-Type": "text/plain"}, {"content-type": ""}, {"Expect": "x"}, {"Referer": "x"}, {"Accept": "*/*"},
              {"Proxy-Authorization": "x"}, {"Keep-Alive": "1"}, {"Z": "1", "A": "2", "M": "3", "b": "4"}]:
        c("headers %r" % h, headers=h)
        c("headers with a body %r" % h, headers=h, method="POST", body="hello")
    for h in [{"X A": "1"}, {"": "1"}, {"X:": "1"}, {"X\r\nY": "1"}, {"X\n": "1"}, {"É": "1"}, {"X-A": "a\r\nX-Evil: 1"}, {"X-A": "a\nb"}, {"X-A": "a\rb"}, {"X-A": "\x00"}, {"X-A": "a\x7f"}, {"X-A": "a\x1b"}, {"x-a": "\n"},
              {"Host": "a\nb"}, {"(x)": "1"}, {"X-\u200bA": "1"}, {"X\x85": "1"}, {"a\"b\\": "1"}, {"User-Agent": "a\r\nX: 1"}]:
        c("bad headers %r" % h, headers=h)
    c("user and password with a header of one's own", url="http://u:p@127.0.0.1:{port}/", headers={"authorization": "x"})
    c("user and password with an empty header", url="http://u:p@127.0.0.1:{port}/", headers={"Authorization": ""})
    c("headers and a user", url="http://u:p@127.0.0.1:{port}/", headers={"Accept": "a", "B": "1"})
    # bodies of requests
    for n in [1, 100, 4096, 70000, 1000000, 5000000]: c("a body of %d bytes" % n, method="POST", body="x" * n)
    c("a body with other letters", method="POST", body="é€😀\x00\r\n")
    c("an answer before the body has been read", method="POST", body="x" * 3000000, early=True, answer=[0.05, resp(b"413 Too Large", body=b"no"), "read"])
    c("100 Continue", method="POST", body="hello", headers={"Expect": "100-continue"}, answer=[b"HTTP/1.1 100 Continue\r\n\r\n", "read", OK])
    c("100 Continue that never comes", method="POST", body="hello", headers={"Expect": "100-continue"}, answer=["read", OK])
    c("a refusal instead of 100 Continue", method="POST", body="hello", headers={"Expect": "100-Continue"}, answer=resp(b"417 No", b"Connection: close"))
    c("Expect without a body", headers={"Expect": "100-continue"})
    # answers
    for s in [b"200 OK", b"200", b"200 ", b"201 Created", b"204 No Content", b"299 x", b"300 x", b"301 x", b"302 x", b"303 x", b"307 x", b"308 x", b"400 Bad", b"404 Not Found", b"500 x", b"503 x", b"599 x", b"600 x", b"999 x", b"099 x", b"+20 x"]:
        c("status %r" % s, answer=resp(s, b"X: 1", body=b"" if s[:3] == b"204" else b"body"))
    for s in [b"20 x", b"2000 x", b"abc x", b"-20 x", b"2 0 x", b"0x1 x", b""]: c("bad status %r" % s, answer=resp(s))
    for v in [b"HTTP/1.0", b"HTTP/2.0", b"HTTP/0.9", b"HTTP/1.2", b"http/1.1", b"HTTP/1", b"HTTP/11", b"HTTP/a.b", b"ICY", b""]: c("version %r" % v, answer=resp(version=v, body=b"x"))
    for l in [b"Location: /x", b"Location: http://example.invalid/", b"Location: ", b"Location: /a b"]:
        for s in [b"301 x", b"302 x", b"303 x", b"307 x", b"308 x"]: c("redirect %r %r" % (s, l), method="POST", body="{}", answer=resp(s, l, body=b"moved"))
    c("a redirect with a Location that Go cannot read", answer=resp(b"302 x", b"Location: http://h/%zz", body=b"moved"), differs="location")
    for l in [(b"X-A: 1", b"x-a: 2", b"X-A: 3"), (b"Set-Cookie: a=1; Expires=Wed, 21 Oct 2026 07:28:00 GMT", b"Set-Cookie: b=2"), (b"x-lower: v",), (b"X A: v",), (b"X-A : v",), (b"X-A:v",), (b"X-A:    v   ",), (b"X-A:",),
              (b"X-A: a", b" folded", b"\tmore"), (b"X-A: caf\xe9",), (b"X-A: \xff\xfe",), (b"Content-Type: text/html", b"Content-Type: b"), (b"Pragma: no-cache",), (b"Pragma: no-cache", b"Cache-Control: x"), (b"Connection: close",),
              (b"Connection: keep-alive",), (b"Connection: Close, x",), (b"Trailer: X",), (b"X" * 300 + b": 1",), (b"X-Long: " + b"v" * 9000,), (b"Content-Encoding: deflate",), (b"Date: x", b"Server: y")]:
        c("answer with %r" % (l,), answer=resp(b"200 OK", *l, body=b"body")) if len(str(l)) < 200 else c("answer with a long line", answer=resp(b"200 OK", *l, body=b"body"))
    for l in [b"no colon", b": v", b"X\x00: v", b"X-A: a\x00b", b"X-A: a\rb", b"X(: v", b" first: v", b"\xc3\xa9: v", b"X-A: \x7f", b" " + b"x" * 90]: c("bad line %r" % l, answer=resp(b"200 OK", l, body=b"body"))
    c("lines that end with LF alone", answer=b"HTTP/1.1 200 OK\nX-A: 1\nContent-Length: 2\n\nok")
    for l, b in [((b"Content-Length: 3",), b"abcdef"), ((b"Content-Length: 5",), b"abc"), ((b"Content-Length: 3", b"Content-Length: 3"), b"abc"), ((b"Content-Length: 3", b"Content-Length: 4"), b"abc"), ((b"Content-Length: x",), b"a"),
                 ((b"Content-Length: -1",), b"a"), ((b"Content-Length: +1",), b"a"), ((b"Content-Length: ",), b"a"), ((b"Content-Length: 9223372036854775808",), b"a"), ((b"Content-Length: 1, 1",), b"a"), ((b"Content-Length: 0",), b"junk"),
                 ((b"Transfer-Encoding: gzip",), b"a"), ((b"Transfer-Encoding: chunked", b"Transfer-Encoding: chunked"), b"0\r\n\r\n"), ((b"Transfer-Encoding: chunked, gzip",), b""), ((b"Transfer-Encoding: identity",), b"a"),
                 ((b"Transfer-Encoding: chunked", b"Content-Length: 3"), b"2\r\nab\r\n0\r\n\r\n"), ((), b"until the end"), ((), b"")]:
        c("length: %r %r" % (l, b), answer=resp(b"200 OK", *l, length=False, body=b))
    c("HTTP/1.0 until the end", answer=resp(length=False, body=b"abc", version=b"HTTP/1.0"))
    c("HTTP/1.0 with chunks is no chunks", answer=resp(b"200 OK", b"Transfer-Encoding: chunked", length=False, body=b"1\r\na\r\n0\r\n\r\n", version=b"HTTP/1.0"))
    for s in [b"204 x", b"304 x"]: c("%r with a body" % s, answer=resp(s, b"Content-Length: 5", length=False, body=b"hello"))
    for a in [resp(b"200 OK", b"Content-Length: 500", length=False), resp(b"200 OK", b"Transfer-Encoding: chunked", length=False), resp(length=False), resp(b"200 OK", b"Content-Encoding: gzip", b"Content-Length: 30", length=False),
              resp(b"404 x", b"Content-Length: x", length=False)]: c("HEAD %r" % a, method="HEAD", answer=a)
    # chunks
    for a in [chunked(b"abc", b"def"), chunked(), chunked(b"x" * 100000), chunked(b"a", trailer=b"X-T: 1\r\n"), chunked(b"a", trailer=b"bad\r\n"), chunked(b"a", trailer=b"X: " + b"v" * 5000 + b"\r\n"), chunked(b"a", last=b""), chunked(b"a", last=b"0\n"),
              chunked(*[b"a"] * 3000)]: c("chunks %r" % a[:80], answer=a)
    H = b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n"
    for b in [b"", b"3", b"3\r\n", b"3\r\nab", b"3\r\nabc", b"3\r\nabcd\r\n", b"3\nabc\r\n0\r\n\r\n", b"3;x=y\r\nabc\r\n0\r\n\r\n", b"3 \r\nabc\r\n0\r\n\r\n", b" 3\r\nabc\r\n0\r\n\r\n", b"0x3\r\nabc\r\n0\r\n\r\n", b"-3\r\nabc\r\n", b"g\r\n", b"\r\n",
              b"FFFFFFFFFFFFFFFF\r\nabc", b"7FFFFFFFFFFFFFFF\r\nabc", b"10000000000000000\r\nabc", b"00000000000000003\r\nabc\r\n", b"3\r\nabc\r\n0\r\n", b"3\r\nabc\r\n0\r\n\r", b"3\r\nabc\r\n0\r\nX", b"1;" + b"x" * 5000 + b"\r\na\r\n0\r\n\r\n",
              (b"1;" + b"x" * 4000 + b"\r\na\r\n") * 5 + b"0\r\n\r\n", (b"1;" + b"x" * 4000 + b"\r\na\r\n") * 4 + b"1;" + b"x" * 600 + b"\r\na\r\n0\r\n\r\n",
              (b"1;" + b"x" * 4000 + b"\r\na\r\n") * 4 + b"1;" + b"x" * 440 + b"\r\na\r\n0\r\n\r\n"]: c("chunks %r (%d bytes)" % (b[:60], len(b)), answer=H + b)
    # gzip
    z = gzip.compress(b"hello " * 50, mtime=0)
    G = b"Content-Encoding: gzip"
    for n, b in [("", z), (" two members", z + z), (" junk behind", z + b"junk"), (" zeros behind", z + b"\0" * 20), (" cut", z[:-9]), (" cut in the checksum", z[:-3]), (" wrong checksum", z[:-8] + b"\0\0\0\0" + z[-4:]),
                 (" none", b""), (" not gzip", b"hello hello"), (" short", b"\x1f\x8b"), (" damaged", z[:15] + b"\xff\xff" + z[17:])]:
        c("gzip" + n, answer=resp(b"200 OK", G, body=b))
        c("gzip in chunks" + n, answer=b"HTTP/1.1 200 OK\r\nContent-Encoding: gzip\r\nTransfer-Encoding: chunked\r\n\r\n%x\r\n%s\r\n0\r\n\r\n" % (len(b), b) if b else chunked().replace(b"\r\n\r\n", b"\r\nContent-Encoding: gzip\r\n\r\n", 1))
    c("gzip that the program asked for stays as it is", headers={"Accept-Encoding": "gzip"}, answer=resp(b"200 OK", G, body=b"\x1f\x8bxyz"))
    c("gzip of 11 MB", answer=resp(b"200 OK", G, body=gzip.compress(b"\0" * (11 << 20))))
    c("gzip of 10 MB", answer=resp(b"200 OK", G, body=gzip.compress(b"a" * (10 << 20))))
    # answers before the answer
    c("103 first", answer=b"HTTP/1.1 103 Early Hints\r\nLink: x\r\n\r\n" * 3 + OK)
    c("100 unasked", answer=b"HTTP/1.1 100 Continue\r\n\r\n" + OK)
    c("103 and nothing more", answer=b"HTTP/1.1 103 Early Hints\r\nLink: x\r\n\r\n")
    c("101", answer=resp(b"101 x", length=False, body=b"raw"))
    c("101 with an upgrade", answer=resp(b"101 x", b"Connection: Upgrade", b"Upgrade: y", length=False, body=b"raw"))
    # the end of the connection
    c("no answer at all", answer=[])
    c("a reset instead of an answer", answer=["reset"])
    for k in [1, 5, 12, 15, 17, 30, 45, 62, 63, 64]: c("cut after %d bytes" % k, answer=OK[:k])
    c("a reset in the body", answer=[OK[:-1], 0.1, "reset"])
    c("a reset in the head", answer=[b"HTTP/1.1 200 OK\r\nX-A: 1\r\n", 0.1, "reset"], differs="head reset")
    c("a reset of a body without length", answer=[b"HTTP/1.1 200 OK\r\n\r\nabc", 0.1, "reset"])
    c("silence", answer=["hold"], timeout="0.3")
    for t in ["0.25", "0.1", "1e-06", "0.001"]: c("silence for " + t, answer=["hold"], timeout=t)
    c("half a head, then silence", answer=[OK[:20], "hold"], timeout="0.3")
    c("half a body, then silence", answer=[OK[:-1], "hold"], timeout="0.3")
    c("chunks, then silence", answer=[H + b"1\r\na\r\n", "hold"], timeout="0.3")
    c("slow drops past the timeout", answer=[b"HTTP/1.1 200 OK\r\nContent-Length: 100\r\n\r\n"] + [b"x", 0.1] * 20, timeout="0.45")
    c("slow drops within the timeout", answer=[b"HTTP/1.1 200 OK\r\nContent-Length: 10\r\n\r\n"] + [b"x", 0.05] * 10, timeout="5")
    c("an answer that is complete although the connection stays", answer=[OK, 0.6])
    c("chunks that are complete although the connection stays", answer=[chunked(b"abc"), 0.6])
    for t in ["0", "-1", "nan", "0.0"]: c("timeout " + t, timeout=t)
    # limits
    c("10 MB", answer=resp(body=b"x" * (10 << 20)))
    c("10 MB and a byte", answer=resp(body=b"x" * ((10 << 20) + 1)))
    c("10 MB and a byte without length", answer=resp(length=False, body=b"x" * ((10 << 20) + 1)))
    c("10 MB and a byte in chunks", answer=chunked(b"x" * (5 << 20), b"y" * ((5 << 20) + 1)))
    c("a head of 9 MB", answer=resp(b"200 OK", *[b"X-%d: %s" % (i, b"v" * 9000) for i in range(1000)], body=b"x"))
    c("a head of 11 MB", answer=resp(b"200 OK", *[b"X-%d: %s" % (i, b"v" * 11000) for i in range(1050)], body=b"x"))
    # over ::1
    for a in [OK, b"", ["reset"], resp(b"404 x", body=b"no")]: c("::1 %r" % (a,), v6=True, answer=a)
    # the same in pieces, at random places
    for k in range(60):
        base = R.choice([OK, chunked(b"abc" * 50, b"d", b"e" * 3000, trailer=b"X: 1\r\n"), resp(b"200 OK", b"X-A: a", b" b", b"X-B: c", G, body=z), resp(length=False, body=b"abc" * 1000), b"HTTP/1.1 103 x\r\n\r\n" + OK])
        c("in pieces %d" % k, answer=pieces(base, R, R.choice([0, 0.001])), method=R.choice(["GET", "POST"]), body=R.choice(["", "hi"]))
    return C

LOCAL = re.compile(r"(\{base\}|https?://([^/]*@)?(127\.0\.0\.1:0?\{|localhost:\{|0\.0\.0\.0:\{|:\{|\[::1\]:\{|\[0:0:0:0:0:0:0:1\]:\{|\[::ffff:(127\.0\.0\.1|7f00:1)\]:\{|127\.0\.0\.1:(99999|65536|4294967297|99999999999999999999)/))", re.I)

def stays_here(case):
    """No address of another computer and no name that would be asked for, unless --names says that there is no network."""
    if not case.names and not LOCAL.match(case.url): sys.exit("this case would leave the computer: %r" % case.url)

def random_cases(n):
    sys.argv[1:] = ["answers", str(n), str(R.randrange(1 << 30))]
    import io, contextlib
    here = os.path.dirname(os.path.abspath(__file__))
    text = io.StringIO()
    with contextlib.redirect_stdout(text): exec(compile(open(os.path.join(here, "gen.py")).read(), "gen.py", "exec"), {"__name__": "gen"})
    for k, l in enumerate(text.getvalue().splitlines()):
        method, _, data = l.split()
        b = bytes.fromhex(data.replace("-", ""))
        yield Case("random %d" % k, method=method, answer=pieces(b, R) if k % 3 == 0 else [b], timeout="5")

KNOWN = {   # what the Go build gives, what fetch.c gives, for the cases where they differ on purpose
    "query": lambda g, c, gr, cr: g == c and b"?q=x y HTTP" in gr[0] and b"?q=x%20y HTTP" in cr[0],
    "https": lambda g, c, gr, cr: c == ("ERR", "native: fetch with https is not supported yet") and "connection refused" in g[1],
    "unread location": lambda g, c, gr, cr: gr == cr,    # fetch.c reads the body, whatever comes of it
    "location": lambda g, c, gr, cr: "failed to parse Location header" in g[1] and c[1] == "302" and gr == cr,
    "redacted": lambda g, c, gr, cr: g[0] == "ERR" and c[0] == "ERR" and re.sub(r":[^:@/]+@", ":xxxxx@", g[1]) == c[1] and gr == cr,
    "head reset": lambda g, c, gr, cr: g[0] == "ERR" and c[0] == "ERR" and "unexpected EOF" in g[1] and "connection reset by peer" in c[1] and gr == cr,
}

def main():
    go, harness = sys.argv[1:3]
    os.environ["FETCH_RESOLV"] = "/dev/null" if "--names" not in sys.argv else "/etc/resolv.conf"
    for k in list(os.environ):
        if k.lower().endswith("_proxy"): del os.environ[k]
    n = int(sys.argv[sys.argv.index("--random") + 1]) if "--random" in sys.argv else 0
    while True:    # a port where nothing listens, below those the system gives out. (macOS drops what comes to a port that is only bound.)
        dead = R.randrange(20000, 30000)
        with socket.socket() as t, socket.socket(socket.AF_INET6) as t6:
            if t.connect_ex(("127.0.0.1", dead)) and t6.connect_ex(("::1", dead)): break
    native = "--native" in sys.argv    # HARNESS is prog.zepto too, compiled to machine code
    clients = [Client([go], True), Client([harness] + ([] if native else ["cases"]), native)]
    bad = count = known = 0
    names = "--names" in sys.argv
    only = sys.argv[sys.argv.index("--only") + 1] if "--only" in sys.argv else ""
    if names:
        probe = socket.socket()
        probe.settimeout(2)
        if probe.connect_ex(("192.0.2.1", 9)) != 101: sys.exit("--names is only for a computer without a network")
    for case in cases() + list(random_cases(n)):
        if case.names and not names or only not in case.name: continue
        stays_here(case)
        count += 1
        ts = [c.run(case, dead)[1] for c in clients]
        g, c = [cl.result(t, dead) for cl, t in zip(clients, ts)]
        late = [cl.took for cl in clients]
        gr, cr = [cl.requests() for cl in clients]
        if case.name.startswith("random") and "failed to parse Location header" in g[1]: case.differs = "unread location"
        if case.differs:
            known += 1
            same = KNOWN[case.differs](g, c, gr, cr)
        else:
            same = g == c and (gr == cr or case.early) and abs(late[0] - late[1]) < 1.5
        if same: continue
        bad += 1
        print("DIFFERENT: " + case.name[:200])
        print("   answer  %s" % repr(case.answer)[:300])
        for who, x, r, t in (("Go", g, gr, late[0]), ("C ", c, cr, late[1])): print("   %s %.2f s %s\n      request %s" % (who, t, repr(x)[:400], repr(r)[:300]))
    for cl in clients: cl.send("")
    codes = [cl.p.wait() for cl in clients]
    print("%d cases, %d the same, %d with a known difference, %d different; exit codes %s" % (count, count - bad - known, known, bad, codes))
    print("COMPARE FAILED" if bad or codes != [0, 0] else "COMPARE OK")
    sys.exit(bool(bad or codes != [0, 0]))

main()
