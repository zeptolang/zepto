"""more.py SERVER BLOB HARNESS [only=NAME,..] [damage=N] [loop=N]: what a list of cases cannot show."""
import collections, concurrent.futures, hashlib, os, socket, ssl, struct, subprocess, sys, threading, time
from common import Server, ask, hx, request

opts = dict(a.split("=") for a in sys.argv[4:])
server, blob, harness = [os.path.abspath(a) for a in sys.argv[1:4]]
only = opts["only"].split(",") if "only" in opts else None
failed = []
s = Server(server)


def check(name, ok, text):
    print("%-12s %s  %s" % (name, "ok    " if ok else "FAILED", text))
    if not ok:
        failed.append(name)


def run(*args, env=None, **kw):
    r = subprocess.run([harness, blob, *map(str, args)], capture_output=True, text=True, env=env or s.env, **kw)
    return r.returncode, (r.stdout + r.stderr).strip()


def damage():
    """Every connection gets one damage at a random place. Never a wrong body, never a crash."""
    n = int(opts.get("damage", 20000))
    body = b"0123456789abcdef" * 20
    t = time.time()
    line = request("https://localhost:%d/" % s.port("=damage"), timeout="5", close=True)
    with concurrent.futures.ThreadPoolExecutor(8) as pool:
        parts = pool.map(lambda i: ask([harness, blob, "cases"], [line] * (n // 8), s.env), range(8))
        got = [a for part in parts for a in part]
    n = n // 8 * 8
    texts = collections.Counter(a[1].split(": ", 1)[1].split(" (")[0].split("->")[0].split(" 127")[0] if a[0] == "ERR" else "OK" for a in got)
    wrong = [a for a in got if a[0] == "OK" and a[2] != body]
    silent = sum(v for k, v in texts.items() if k.startswith("no answer"))
    check("damage", len(got) == n and not wrong and texts["OK"] < n / 2, "%d runs in %.0f s: %d whole, %d refused, %d silent, %d wrong" % (n, time.time() - t, texts["OK"], n - texts["OK"], silent, len(wrong)))
    for k, v in texts.most_common():
        print("      %6d %s" % (v, k))


def many():
    code, text = run("many", s.port("=many"), 100, 900)
    check("many", code == 0 and "MANY OK" in text, text.replace("\n", " "))


def upload():
    """Bodies of many sizes; the second server has small buffers and starts to read late, so the client has to wait in
    the middle of a record."""
    sizes = [1, 16383, 16384, 16385, 100000] + [3000000]
    for name in ("=sum", "=slow-sum"):
        if name == "=slow-sum": # with such small buffers Linux takes seconds for a megabyte, for Go's client too
            sizes[-1] = 200000
        bodies = ["".join(chr(97 + (i * i + n) % 26) for i in range(1000)) * (n // 1000 + 1) for n in sizes]
        bodies = [b[:n] for b, n in zip(bodies, sizes)]
        got = ask([harness, blob, "cases"], [request("https://localhost:%d/sum" % s.port(name), "POST", b, "10") for b in bodies], s.env)
        good = [a[0] == "OK" and a[2].decode() == "%d %s" % (len(b), hashlib.sha256(b.encode()).hexdigest()) for a, b in zip(got, bodies)]
        check("upload", all(good) and len(good) == len(sizes), "%s: %d of %d bodies arrived whole%s" % (name[1:], sum(good), len(sizes), "" if all(good) else ", " + str([a[1] for a in got if a[0] == "ERR"])[:200]))


def push():
    got = [run("push", "127.0.0.1", "localhost", s.port("=slow-sum"), 200000 + 1500 * i) for i in range(12)]
    good = sum(c == 0 and t == "HTTP/1.1 200 OK" for c, t in got)
    check("push", good == 12, "%d of 12 bodies through a small socket are answered" % good)


def echo():
    code, text = run("echo", "127.0.0.1", "localhost", s.port("=echo"), 20)
    check("echo", code == 0 and "ECHO OK" in text, text[-300:].replace("\n", " "))


def hold():
    code, text = run("hold", "127.0.0.1", "localhost", s.port("good"), 200)
    check("hold", code == 0 and "HOLD OK" in text and "after closing 256 KB" in text, text.replace("\n", " "))


def loop():
    n = int(opts.get("loop", 10000))
    for name, close in (("good", 1), ("expired", 1), ("good", 0)): # a connection that works, one that is refused, one that is kept
        code, text = run("loop", "https://localhost:%d/" % s.port(name), n, close)
        check("loop " + name + ("" if close else " kept"), code == 0 and "LOOP OK" in text, "")
        print("      " + text.replace("\n", "\n      "))


def raw():
    """Without HTTP: what the four functions of Wire say at the end of a connection."""
    for name, want in [("end-cut-no-length", "a cut"), ("end-orderly", "an orderly end")]:
        for v in ("-1.2", "-1.3"):
            code, text = run("raw", "127.0.0.1", "localhost", s.port(name + v))
            check("raw", want in text and "library: 1 heaps" in text, "%s: %s" % (name + v, text.replace("\n", ", ")))


def openssl():
    """What Go's server cannot do: change keys, and ask for a new handshake in the middle (TLS 1.2)."""
    pem = s.dir + "/localhost.pem"
    for what, args, commands, want in [
        ("key update", ["-tls1_3"], ["k", "K", "K", "k"], "cut|orderly|silence"),
        ("new handshake", ["-tls1_2"], ["r"], "cut|orderly|silence|rules|refuses"),
    ]:
        port = 20000 + os.getpid() % 20000
        p = subprocess.Popen(["openssl", "s_server", "-accept", "127.0.0.1:%d" % port, "-cert", pem, "-key", pem, *args], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        while b"ACCEPT" not in p.stdout.readline():
            pass
        h = subprocess.Popen([harness, blob, "raw", "127.0.0.1", "localhost", str(port)], stdout=subprocess.PIPE, text=True, env=s.env)
        time.sleep(0.4)
        sent = 0
        for c in commands:
            line = b"x" * 999 + b"\n"
            p.stdin.write(line)
            p.stdin.flush()
            time.sleep(0.05)
            p.stdin.write(c.encode() + b"\n")
            p.stdin.flush()
            time.sleep(0.05)
            p.stdin.write(line)
            sent += 2000
            p.stdin.flush()
            time.sleep(0.05)
        p.stdin.write(b"Q\n")
        p.stdin.flush()
        text = h.communicate()[0].strip().replace("\n", ", ")
        p.kill()
        got = int(text.split()[0])
        ok = got == sent if what == "key update" else got < sent and "refuses" in text
        check("openssl", ok, "%s: sent %d, client got %s" % (what, sent, text))


def variant(**env):
    """A harness built from changed sources (build.sh)."""
    out = s.dir + "/variant"
    subprocess.run(["sh", os.path.dirname(os.path.abspath(__file__)) + "/build.sh", out], check=True, stderr=subprocess.DEVNULL, env=dict(os.environ, **env))
    return out


def fresh():
    """The first message of every connection has random numbers of its own."""
    l = socket.create_server(("127.0.0.1", 0))
    p = subprocess.Popen([harness, blob, "cases"], stdin=subprocess.PIPE, stdout=subprocess.DEVNULL, text=True, env=s.env)
    p.stdin.write((request("https://localhost:%d/" % l.getsockname()[1]) + "\n") * 20)
    p.stdin.close()
    seen = set()
    for _ in range(20):
        c = l.accept()[0]
        m = c.recv(5000)
        c.close()
        at = m.index(b"\x00\x33", 100) + 4 # the extension key_share
        seen |= {m[11:43], m[44:76], m[-32:] if b"\x00\x1d\x00\x20" not in m[at:] else m[m.index(b"\x00\x1d\x00\x20", at) + 4:][:32]}
    l.close()
    p.wait()
    weak = [x for x in seen if len(set(x)) < 16]
    check("fresh", len(seen) == 60 and not weak, "20 connections: %d different random numbers of 60 (client random, session, key)" % len(seen))


def norandom():
    r = subprocess.run([variant(NORANDOM="1"), blob, "cases"], input=request("https://localhost:%d/" % s.port("good")) + "\n", capture_output=True, text=True, env=s.env)
    check("norandom", r.returncode == 2 and r.stdout == "" and "no random numbers" in r.stderr, "exit %d, %s" % (r.returncode, r.stderr.strip()))


def pem():
    code, text = run("pem", s.dir + "/ca.pem", s.dir + "/damaged.pem", 3000)
    check("pem", code == 0 and "PEM OK" in text, text[-300:].replace("\n", " "))


def blocked():
    """One key more in the list."""
    out = variant(BLOCK=open(s.dir + "/blocked").read())
    a = ask([out, blob, "cases"], [request("https://localhost:%d/" % s.port(n)) for n in ("blocked-issuer", "good-intermediate")], s.env)
    check("blocked", a[0][0] == "ERR" and "blocked" in a[0][1] and a[1][0] == "OK", str(a[0][1]))


def roots():
    """Where the roots come from, and that they are read again."""
    port = s.port("good")
    d = s.dir
    none = dict(s.env, SSL_CERT_FILE=d + "/nothing", SSL_CERT_DIR=d + "/none")
    line = request("https://localhost:%d/" % port, close=True)
    a = ask([harness, blob, "cases"], [line], none)[0]
    check("roots", a[0] == "ERR" and "no root certificates found in SSL_CERT_FILE" in a[1], "no file: " + a[1])
    open(d + "/empty.pem", "w").write("nothing here\n")
    a = ask([harness, blob, "cases"], [line], dict(none, SSL_CERT_FILE=d + "/empty.pem"))[0]
    check("roots", a[0] == "ERR" and "no root certificates found" in a[1], "empty file: " + a[1])
    os.makedirs(d + "/dir")
    pem = open(d + "/ca.pem").read()
    open(d + "/dir/a.pem", "w").write(pem)
    env = dict(none, SSL_CERT_DIR=d + "/none:" + d + "/dir")
    a = ask([harness, blob, "cases"], [line], env)[0]
    check("roots", a[0] == "OK", "a folder, the second of two: " + a[0])
    # junk around a good certificate
    first = pem[pem.index("-----BEGIN"):pem.index("-----END CERTIFICATE-----") + 26]
    junk = "-----BEGIN CERTIFICATE-----\nAAAA\n" + first + "-----BEGIN CERTIFICATE-----\n!!!!\n-----END CERTIFICATE-----\n-----BEGIN CERTIFICATE-----\nMII=\n-----END CERTIFICATE-----\n-----BEGIN CERTIFICATE-----\n"
    open(d + "/junk.pem", "w").write(junk.replace("\n", "\r\n"))
    a = ask([harness, blob, "cases"], [line], dict(none, SSL_CERT_FILE=d + "/junk.pem"))[0]
    check("roots", a[0] == "OK", "between junk, with CRLF: " + a[0])
    # the file changes while the program runs
    live = d + "/live.pem"
    open(live, "w").write(open(d + "/other.pem").read())
    p = subprocess.Popen([harness, blob, "cases"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, env=dict(none, SSL_CERT_FILE=live))
    said = []
    for text in (None, pem, "broken", open(d + "/other.pem").read()):
        if text:
            open(live, "w").write(text)
            time.sleep(1.1)
        p.stdin.write(line + "\n")
        p.stdin.flush()
        said.append(p.stdout.readline().split(" ")[0])
    p.stdin.close()
    p.wait()
    check("roots", said == ["ERR", "OK", "OK", "ERR"], "unknown, then added, then broken (the old ones stay), then taken out: " + " ".join(said))


def early():
    """Early answers over HTTPS during 200 KB and 10 MB uploads (TLS 1.3 and TLS 1.2), plus fast 20 KB POST latency."""
    pem = s.dir + "/localhost.pem"
    is_linux = sys.platform.startswith("linux")

    def read_head(c):
        c.settimeout(3.0)
        b = b""
        while b"\r\n\r\n" not in b:
            x = c.recv(4096)
            if not x:
                break
            b += x
        return b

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

    class EarlySrv:
        def __init__(self, handler, tls_ver=None):
            self.ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
            self.ctx.load_cert_chain(pem, pem)
            if tls_ver is not None:
                self.ctx.minimum_version = tls_ver
                self.ctx.maximum_version = tls_ver
            self.sock = socket.socket()
            self.sock.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
            self.sock.bind(("127.0.0.1", 0))
            self.sock.listen(32)
            self.port = self.sock.getsockname()[1]
            self.handler = handler
            self.stop_ev = threading.Event()
            self.conns = 0
            self.lock = threading.Lock()
            threading.Thread(target=self._loop, daemon=True).start()

        def _loop(self):
            self.sock.settimeout(0.1)
            while not self.stop_ev.is_set():
                try:
                    raw, _ = self.sock.accept()
                except socket.timeout:
                    continue
                except OSError:
                    break
                with self.lock:
                    self.conns += 1
                threading.Thread(target=self._run, args=(raw,), daemon=True).start()

        def _run(self, raw):
            c = None
            try:
                raw.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
                c = self.ctx.wrap_socket(raw, server_side=True)
                self.handler(c, self.stop_ev)
            except OSError:
                pass
            finally:
                try:
                    if c:
                        c.close()
                    else:
                        raw.close()
                except OSError:
                    pass

        def close(self):
            self.stop_ev.set()
            self.sock.close()

    def h_413_close(c, stop):
        read_head(c)
        c.sendall(b"HTTP/1.1 413 Payload Too Large\r\nConnection: close\r\nContent-Length: 3\r\n\r\nbig")
        socket.socket.shutdown(c, socket.SHUT_RD)

    def h_413_shut_rd_before(c, stop):
        read_head(c)
        socket.socket.shutdown(c, socket.SHUT_RD)
        c.sendall(b"HTTP/1.1 413 Payload Too Large\r\nConnection: close\r\nContent-Length: 3\r\n\r\nbig")

    def h_413_rst(c, stop):
        read_head(c)
        c.sendall(b"HTTP/1.1 413 Payload Too Large\r\nConnection: close\r\nContent-Length: 3\r\n\r\nbig")
        c.setsockopt(socket.SOL_SOCKET, socket.SO_LINGER, struct.pack("ii", 1, 0))

    def h_413_mid(c, stop):
        b = read_head(c)
        _, _, rest = b.partition(b"\r\n\r\n")
        got = len(rest)
        while got < (256 << 10):
            x = c.recv(65536)
            if not x:
                break
            got += len(x)
        c.sendall(b"HTTP/1.1 413 Payload Too Large\r\nConnection: close\r\nContent-Length: 3\r\n\r\nbig")
        socket.socket.shutdown(c, socket.SHUT_RD)

    def h_413_split(c, stop):
        read_head(c)
        c.sendall(b"HTTP/1.1 413 Payload Too Large\r\nConnection: close\r\nContent-Length: 100000\r\n\r\n")
        for _ in range(5):
            time.sleep(0.01)
            c.sendall(b"e" * 20000)

    def h_200_close(c, stop):
        read_head(c)
        c.sendall(b"HTTP/1.1 200 OK\r\nConnection: close\r\nContent-Length: 5\r\n\r\nearly")

    def h_200_ka(c, stop):
        read_head(c)
        c.sendall(b"HTTP/1.1 200 OK\r\nContent-Length: 5\r\n\r\nearly")
        stop.wait(2)

    def h_duplex_200(c, stop):
        b = read_head(c)
        c.sendall(b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n")
        got = read_cl_body(c, b)
        msg = str(got).encode()
        c.sendall(b"%x\r\n%s\r\n0\r\n\r\n" % (len(msg), msg))

    def h_100_drain(c, stop):
        b = read_head(c)
        c.sendall(b"HTTP/1.1 100 Continue\r\n\r\n")
        got = read_cl_body(c, b)
        msg = str(got).encode()
        c.sendall(b"HTTP/1.1 200 OK\r\nContent-Length: %d\r\n\r\n%s" % (len(msg), msg))

    def h_103_413(c, stop):
        read_head(c)
        c.sendall(b"HTTP/1.1 103 Early Hints\r\nLink: <a>\r\n\r\n")
        time.sleep(0.02)
        c.sendall(b"HTTP/1.1 413 Payload Too Large\r\nConnection: close\r\nContent-Length: 3\r\n\r\nbig")
        socket.socket.shutdown(c, socket.SHUT_RD)

    def h_close_no_resp(c, stop):
        read_head(c)

    def h_fast_post_ka(c, stop):
        c.settimeout(3.0)
        buf = b""
        while not stop.is_set():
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

    b20k = "A" * 20480
    b200k = "A" * 200000
    b2m = "A" * (2 << 20)
    b10m = "A" * (10 << 20)
    tls13 = ssl.TLSVersion.TLSv1_3 if getattr(ssl, "HAS_TLSv1_3", False) else None
    srvs = {
        "413_13": EarlySrv(h_413_close, tls13),
        "413_12": EarlySrv(h_413_close, ssl.TLSVersion.TLSv1_2),
        "shut_before": EarlySrv(h_413_shut_rd_before),
        "rst": EarlySrv(h_413_rst),
        "mid_13": EarlySrv(h_413_mid, tls13),
        "mid_12": EarlySrv(h_413_mid, ssl.TLSVersion.TLSv1_2),
        "split": EarlySrv(h_413_split),
        "200c": EarlySrv(h_200_close),
        "200k": EarlySrv(h_200_ka),
        "duplex": EarlySrv(h_duplex_200),
        "e100": EarlySrv(h_100_drain),
        "e103_413": EarlySrv(h_103_413),
        "cnr": EarlySrv(h_close_no_resp),
        "fast": EarlySrv(h_fast_post_ka),
    }
    try:
        lines = [
            request("https://localhost:%d/a" % srvs["413_13"].port, "POST", b200k, "5"),
            request("https://localhost:%d/a10" % srvs["413_13"].port, "POST", b10m, "5"),
            request("https://localhost:%d/b10" % srvs["413_12"].port, "POST", b10m, "5"),
            request("https://localhost:%d/exp" % srvs["shut_before"].port, "POST", b200k, "5") + " " + hx("Expect") + " " + hx("100-continue"),
            request("https://localhost:%d/e" % srvs["rst"].port, "POST", b10m, "5"),
            request("https://localhost:%d/f13" % srvs["mid_13"].port, "POST", b10m, "5"),
            request("https://localhost:%d/f12" % srvs["mid_12"].port, "POST", b10m, "5"),
            request("https://localhost:%d/g" % srvs["split"].port, "POST", b10m, "5"),
            request("https://localhost:%d/h" % srvs["200c"].port, "POST", b10m, "5"),
            request("https://localhost:%d/i1" % srvs["200k"].port, "POST", b10m, "5"),
            request("https://localhost:%d/i2" % srvs["200k"].port, "GET", "", "5"),
            request("https://localhost:%d/j" % srvs["duplex"].port, "POST", b2m, "5"),
            request("https://localhost:%d/k" % srvs["e100"].port, "POST", b2m, "5"),
            request("https://localhost:%d/l" % srvs["e103_413"].port, "POST", b10m, "5"),
            request("https://localhost:%d/m" % srvs["cnr"].port, "POST", b10m, "5"),
        ]
        if is_linux:
            lines += [
                request("https://localhost:%d/ls1" % srvs["shut_before"].port, "POST", b200k, "5"),
                request("https://localhost:%d/ls2" % srvs["shut_before"].port, "POST", b10m, "5"),
            ]
        got = ask([harness, blob, "cases"], lines, s.env)
        bad = []
        if len(got) != len(lines):
            bad.append("count=%d/%d" % (len(got), len(lines)))
        else:
            checks = [
                ("413-200KB-tls13", got[0][:3] == ("OK", 413, b"big"), got[0]),
                ("413-10MB-tls13", got[1][:3] == ("OK", 413, b"big"), got[1]),
                ("413-10MB-tls12", got[2][:3] == ("OK", 413, b"big"), got[2]),
                ("413-200KB-expect-shut-rd", got[3][:3] == ("OK", 413, b"big"), got[3]),
                ("413-10MB-rst", got[4][:3] == ("OK", 413, b"big"), got[4]),
                ("413-10MB-mid-tls13", got[5][:3] == ("OK", 413, b"big"), got[5]),
                ("413-10MB-mid-tls12", got[6][:3] == ("OK", 413, b"big"), got[6]),
                ("413-10MB-split-100KB", got[7][:3] == ("OK", 413, b"e" * 100000), got[7][:2]),
                ("200-10MB-close", got[8][:3] == ("OK", 200, b"early"), got[8]),
                ("200-10MB-ka-no-reuse", got[9][:3] == ("OK", 200, b"early") and got[10][:3] == ("OK", 200, b"early") and srvs["200k"].conns == 2, (got[9], got[10], srvs["200k"].conns)),
                ("duplex-200-2MB", got[11][:3] == ("OK", 200, str(2 << 20).encode()), got[11]),
                ("100-drain-2MB", got[12][:3] == ("OK", 200, str(2 << 20).encode()), got[12]),
                ("103-then-413-10MB", got[13][:3] == ("OK", 413, b"big"), got[13]),
                ("close-no-resp-10MB", got[14][0] == "ERR" and "rules of TLS ()" not in got[14][1], got[14]),
            ]
            if is_linux:
                checks += [
                    ("linux-413-200KB-shut-rd-before", got[15][:3] == ("OK", 413, b"big"), got[15]),
                    ("linux-413-10MB-shut-rd-before", got[16][:3] == ("OK", 413, b"big"), got[16]),
                ]
            for label, ok, val in checks:
                if not ok:
                    bad.append("%s: %r" % (label, val))

        # Fast 20 KB HTTPS POST: 10/10 with timeout=15ms + 25x sequential keep-alive latency guard (<350ms)
        fast_url = "https://localhost:%d/ok" % srvs["fast"].port
        p = subprocess.Popen([harness, blob, "cases"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=s.env)
        try:
            warm = (request(fast_url, "GET", "", "5") + "\n").encode()
            for _ in range(2):
                p.stdin.write(warm)
                p.stdin.flush()
                p.stdout.readline()
            line_15ms = (request(fast_url, "POST", b20k, "0.015") + "\n").encode()
            short_ok = 0
            short_bad = []
            for _ in range(10):
                p.stdin.write(line_15ms)
                p.stdin.flush()
                toks = p.stdout.readline().decode().strip().split()
                if toks[:2] == ["OK", "200"] and bytes.fromhex(toks[3].replace("-", "")) == b"20480":
                    short_ok += 1
                else:
                    short_bad.append(toks[:2])
            if short_ok != 10:
                bad.append("fast-20KB-15ms: %d/10 bad=%r" % (short_ok, short_bad[:3]))

            line_25 = (request(fast_url, "POST", b20k, "5") + "\n").encode()
            t0 = time.monotonic()
            seq_ok = 0
            for _ in range(25):
                p.stdin.write(line_25)
                p.stdin.flush()
                toks = p.stdout.readline().decode().strip().split()
                if toks[:2] == ["OK", "200"]:
                    seq_ok += 1
            dt25 = time.monotonic() - t0
            if seq_ok != 25 or dt25 >= 0.35:
                bad.append("fast-25x-20KB: ok=%d/25 dt=%.1fms" % (seq_ok, dt25 * 1000))
        finally:
            p.stdin.close()
            p.wait(timeout=10)

        check("early", not bad, "%d HTTPS early-answer & fast-upload cases (25x 20KB in %.0f ms)" % (len(checks) + 2, dt25 * 1000) if not bad else "; ".join(bad)[:240])
    finally:
        for srv in srvs.values():
            srv.close()


for f in (fresh, norandom, blocked, roots, pem, raw, openssl, upload, early, push, echo, hold, many, damage, loop):
    if not only or f.__name__ in only:
        f()
s.stop()
print("MORE OK" if not failed else "MORE FAILED: " + " ".join(failed))
sys.exit(bool(failed))
