"""The same bytes to two builds of one service (tests/verify-web/svc.zepto, built with two runtimes), the
answers compared byte for byte (Date aside): requests cut at every byte, pipelined batches cut at random
places, bodies and heads around 4 KB, 64 KB, 256 KB and max_body with Content-Length and chunked, Expect,
HTTP/1.0 keep-alive, HEAD, malformed heads, routes that wait while more requests come, clients that vanish.

    python3 tests/verify-web/webab.py BEFORE AFTER [--seed N] [--n N] [--only NAME] [--short 1: a line for each difference] [--rt0 RT_BEFORE.elf --rt RT_AFTER.elf (Linux)]

Ends with WEBAB OK or WEBAB FAILED."""
import asyncio, hashlib, os, random, re, resource, shutil, signal, socket, subprocess, sys, tempfile, time, zlib

MAXB = 3000000
sha = lambda b: hashlib.sha256(b).hexdigest().encode()

def norm(b): return re.sub(rb"\r\nDate: [^\r]*", b"\r\nDate: -", b)

def free_port():
    s = socket.socket(); s.bind(("127.0.0.1", 0)); p = s.getsockname()[1]; s.close(); return p

async def upstream(r, w):
    """Answers a POST after 0 to 40 ms with its body backwards."""
    try:
        while True:
            head = await r.readuntil(b"\r\n\r\n")
            m = re.search(rb"(?i)content-length: (\d+)", head)
            body = await r.readexactly(int(m.group(1))) if m else b""
            await asyncio.sleep(zlib.crc32(body) % 40 / 1000)
            w.write(b"HTTP/1.1 200 OK\r\nContent-Length: %d\r\n\r\n" % len(body) + body[::-1])
            await w.drain()
    except (asyncio.IncompleteReadError, ConnectionError): pass
    finally: w.close()

class Server:
    def __init__(self, exe, work, up):
        self.port = free_port(); os.makedirs(work); self.errf = open(work + "/err", "wb+")
        self.p = subprocess.Popen([exe, str(self.port), work + "/data", "http://127.0.0.1:%d/x" % up], stdout=self.errf, stderr=self.errf)
        for _ in range(200):
            try: socket.create_connection(("127.0.0.1", self.port), 1).close(); return
            except OSError: time.sleep(0.05)
        raise SystemExit("no start: " + exe)
    def rss(self):
        return int(subprocess.run(["ps", "-o", "rss=", "-p", str(self.p.pid)], capture_output=True, text=True).stdout or 0) if sys.platform == "darwin" \
            else int(re.search(r"VmRSS:\s+(\d+)", open("/proc/%d/status" % self.p.pid).read()).group(1))
    def stop(self):
        self.p.send_signal(signal.SIGTERM)
        try: self.p.wait(20)
        except subprocess.TimeoutExpired: self.p.kill(); self.p.wait(); return "killed", b""
        self.errf.seek(0); return self.p.returncode, self.errf.read()

async def talk(port, parts, gap, end):
    """Sends the parts with gaps (seconds) between; end: 'eof' closes the writing side, 'read' waits for the server
    to close, 'rst' and 'fin' go away at once."""
    for _ in range(100):
        try: r, w = await asyncio.open_connection("127.0.0.1", port, limit=1 << 22); break
        except OSError: await asyncio.sleep(0.1)
    out = []
    async def reader():
        while True:
            b = await r.read(1 << 18)
            if not b: return
            out.append(b)
    rt = asyncio.ensure_future(reader())
    try:
        w.get_extra_info("socket").setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
        for i, p in enumerate(parts):
            if i and gap: await asyncio.sleep(gap[i % len(gap)])
            w.write(p); await w.drain()
        if end in ("rst", "fin"):
            if end == "rst": w.get_extra_info("socket").setsockopt(socket.SOL_SOCKET, socket.SO_LINGER, b"\1\0\0\0\0\0\0\0")
            rt.cancel(); w.close(); return b"gone"
        if end == "eof": w.write_eof()
        await asyncio.wait_for(rt, 40)
        return b"".join(out)
    except asyncio.TimeoutError: return b"".join(out) + b"(timeout)"
    except OSError: return b"(reset)"
    finally: rt.cancel(); w.close()

def H(m, path, body=None, proto=b"HTTP/1.1", *hs, chunk=0, r=None):
    h = [m + b" " + path + b" " + proto]
    if proto == b"HTTP/1.1": h.append(b"Host: h")
    h += hs
    if body is None: return b"\r\n".join(h) + b"\r\n\r\n"
    if not chunk: return b"\r\n".join(h + [b"Content-Length: %d" % len(body)]) + b"\r\n\r\n" + body
    out, i = [b"\r\n".join(h + [b"Transfer-Encoding: chunked"]) + b"\r\n\r\n"], 0
    while i < len(body):
        k = r.randrange(1, chunk + 1) if r else chunk
        out.append(b"%x\r\n%s\r\n" % (len(body[i:i + k]), body[i:i + k])); i += k
    return b"".join(out) + b"0\r\n\r\n"

END = H(b"GET", b"/hdr", None, b"HTTP/1.1", b"Connection: close", b"X-A: last")
J = b"Content-Type: application/json"; F = b"Content-Type: application/x-www-form-urlencoded"
def multi(data, name=b"f.png"):
    return b"--bb\r\nContent-Disposition: form-data; name=\"note\"\r\n\r\nhi \xc3\xa9\r\n--bb\r\nContent-Disposition: form-data; name=\"photo\"; filename=\"" + name + b"\"\r\nContent-Type: image/png\r\n\r\n" + data + b"\r\n--bb--\r\n"
M = b"Content-Type: multipart/form-data; boundary=bb"

def small(r):
    """One request that is answered, of every kind of route."""
    t = bytes(r.choice(b"abcXYZ019 +%&=;\n\xc3") for _ in range(r.choice([0, 1, 3, 10, 60, 300])))
    t8 = t.decode("latin-1").encode()
    q = b"".join(b"%%%02x" % c for c in t8[:20])
    ch = r.choice([0, 0, 0, 5, 100])
    pick = r.randrange(24)
    if pick == 0: return H(b"POST", b"/echo?q=" + q, t8, chunk=ch, r=r)
    if pick == 1: return H(b"PUT", b"/sha", t, chunk=ch, r=r)
    if pick == 2: return H(b"GET", b"/hdr", None, b"HTTP/1.1", b"X-A: " + b"v" * r.randrange(50), b"x-b:\t " + b"w" * r.randrange(9) + b" ", b"cookie: a=1", b"COOKIE: b=2", b"x-a: 2")
    if pick == 3: return H(b"GET", b"/q?a=" + q + b"&b=" + r.choice([b"3", b"x", b""]) + r.choice([b"&c=true", b"&c", b"", b"&%zz", b"&a;b=1"]))
    if pick == 4: return H(b"GET", r.choice([b"/p/x/y", b"/p/a/y", b"/p/x/%79", b"/p/a/b", b"/p/x/z", b"/p/%41+/b?q=+%2b", b"/p//y", b"/p/x/", b"/p/%ff/b", b"/p/x", b"//p/x/y", b"/p/x/y/", b"/", b"/p/%78/q?"]))
    if pick == 5: return H(r.choice([b"PUT", b"OPTIONS", b"HEAD", b"get", b"DELETE"]), r.choice([b"/p/x/y", b"/p/x/q", b"/", b"/hdr", b"/none"]))
    if pick == 6: return H(b"POST", b"/json?q=" + q, r.choice([b'{"a":"\\u00e9x","b":3,"c":["1","2"]}', b'{"a":1}', b'{"a":"', b'[]', b'{"a":"x","b":9007199254740993}', b""]), b"HTTP/1.1", J, chunk=ch, r=r)
    if pick == 7: return H(b"POST", b"/form", r.choice([b"a=1+2%20&b=4", b"a=x", b"b=1&a=", b"a=%zz&b=1", b"a=1&b=2&a=3"]), b"HTTP/1.1", F, chunk=ch, r=r)
    if pick == 8: return H(b"POST", b"/up", multi(t * r.choice([1, 9, 200])), b"HTTP/1.1", M, chunk=ch * 50, r=r)
    if pick == 9: return H(b"POST", b"/upkeep", multi(t, b"n%d.png" % r.randrange(99)), b"HTTP/1.1", M, chunk=ch, r=r)
    if pick in (10, 11): return H(b"POST", b"/keep", t8, chunk=ch, r=r)
    if pick in (12, 13): return H(b"POST", b"/fetch?q=" + q, t8 * r.choice([1, 1, 40]), chunk=ch * 9, r=r)
    if pick == 14: return H(b"GET", b"/ev?n=%d&q=" % r.randrange(4) + q)
    if pick == 15: return H(r.choice([b"GET", b"HEAD"]), b"/evnone")
    if pick == 16: return H(b"POST", b"/fail/%d" % r.choice([400, 404, 418, 503, 200, 599]), t8, chunk=ch, r=r)
    if pick == 17: return H(b"GET", b"/head/%d" % r.choice([0, 1, 2047, 2048, 2049, 4096, 9000]))
    if pick == 18: return H(b"HEAD", b"/head/%d" % r.choice([0, 1, 2048, 2049]))
    if pick == 19: return H(b"GET", b"/many/%d" % r.choice([0, 13, 14, 15, 16, 17, 31, 33, 70]))
    if pick == 20: return H(b"GET", b"/page?v=" + q + b"&w=" + r.choice([b"http:%2f%2fx", b"java%09script:1", b"%26colon;x", b"a%26%23x3a;b", q]))
    if pick == 21: return H(b"POST", b"/deep/%d" % r.choice([1, 100, 3000]), t8, chunk=ch, r=r)
    if pick == 22: return H(r.choice([b"POST", b"GET"]), b"/none" + q, t if r.random() < .5 else None, chunk=ch, r=r)
    return H(b"POST", b"/keep", t8, b"HTTP/1.1", b"Expect: 100-continue")

HAND = [H(b"POST", b"/echo?q=%41b+c&x=1", b"hello \xc3\xa9 body"), H(b"POST", b"/echo", b"hello chunked", chunk=5), H(b"POST", b"/keep", b"kept"), H(b"POST", b"/keep", b"kept2", chunk=2),
    H(b"POST", b"/json", b'{"a":"x","b":3}', b"HTTP/1.1", J), H(b"POST", b"/form", b"a=1&b=2", b"HTTP/1.1", F), H(b"POST", b"/up", multi(b"\x00\xffdata"), b"HTTP/1.1", M),
    H(b"POST", b"/fetch?q=zz", b"abc" * 20), H(b"GET", b"/ev?n=2"), H(b"POST", b"/keep", b"cont", b"HTTP/1.1", b"Expect: 100-continue"), H(b"POST", b"/none", b"x" * 40), H(b"PUT", b"/p/x/y", b"y" * 30, chunk=9),
    H(b"GET", b"/p/x/%79?q=1"), H(b"HEAD", b"/head/3000"), b"POST /echo HTTP/1.1\r\nHost: h\r\nContent-Length: 3\r\n\r\nabc\r\n\r\n", H(b"GET", b"/hdr", None, b"HTTP/1.1", b"X-A: 1", b" folded", b"x-a:2  ", b"X-Long:")]

BAD = [b"GET / HTTP/1.1\r\nHost: h\r\n%s\r\n\r\n" % x for x in [b":", b": v", b" : v", b"A", b"A b: c", b"A\x01: c", b"A: \x01", b"\xc3: x", b"A : c", b" x", b"\tx: y", b"A:b\r\n\x00", b"A:b\r\n c\x7f", b"\x00:x", b"\x00", b"a\x7fb:\x01", b"Content-Length: 1x", b"Transfer-Encoding: x", b"(a): b", b"A:", b"\x01", b" :", b"A\rB: c", b"A: b\rc", b"Host: b"]] + \
      [x + b"\r\n\r\n" for x in [b"", b" ", b"GET", b"GET /", b"GET / HTTP/1.1", b"GET / HTTP/1.1 ", b" GET / HTTP/1.1", b"GET  / HTTP/1.1", b"GET / HTTP/3.0\r\nHost: h", b"GET / http/1.1", b"G:T / HTTP/1.1", b"GET x HTTP/1.1", b"GET * HTTP/1.1\r\nHost: h",
       b"OPTIONS * HTTP/1.1\r\nHost: h", b"GET http://u:p@a/p/x/y HTTP/1.1\r\nHost: h", b"GET http://a HTTP/1.1\r\nHost: h", b"GET http://a? HTTP/1.1\r\nHost: h", b"GET a:b HTTP/1.1\r\nHost: h", b"CONNECT a:1 HTTP/1.1", b"CONNECT / HTTP/1.1\r\nHost: h", b"GET /%0 HTTP/1.1\r\nHost: h", b"GET / HTTP/1.1\r\nHost: a b"]] + \
      [x.replace(b"\r\n", b"\n") for x in (b"GET /hdr HTTP/1.1\r\nHost: h\r\nX-A: b\r\n\r\n", b"GET /hdr HTTP/1.1\r\n:\r\n\r\n")]

# chunked bodies as they should not be, and at the limits of net/http: a line of 4,096 bytes, a trailer of 4,096, 16 KB
# more in lines than in data, 500 header lines, 10,000 parameters. For BEFORE = the service built with 0.2.6. Left out
# is what the native server refuses on purpose: an empty line after the last chunk that ends with LF alone.
def ext(n): return b"1;" + b"e" * (n - 4) + b"\r\n"          # a size line of n bytes
CHUNKS = [x + b"0\r\n\r\n" for x in [b"", b"5\r\nhello\r\n", b"5\nhello\r\n", b"5\r\nhello\n", b"5\r\nhelloX\r\n", b"5\r\nhell", b"5 \r\nhello\r\n", b"5\t \r\nhello\r\n", b" 5\r\nhello\r\n", b"5;a=b\r\nhello\r\n",
    b"5 ;a=b\r\nhello\r\n", b"5;a\rb\r\nhello\r\n", b"5;a\r\r\nhello\r\n", b";a\r\nhello\r\n", b"\r\n", b"0x5\r\nhello\r\n", b"+5\r\nhello\r\n", b"-5\r\nhello\r\n", b"5g\r\nhello\r\n", b"A\r\n0123456789\r\n", b"a\r\n0123456789\r\n",
    b"0000000000000005\r\nhello\r\n", b"00000000000000005\r\nhello\r\n", b"7fffffffffffffff\r\nhello\r\n", b"ffffffffffffffff\r\nhello\r\n", b"4000000000000001\r\nhello\r\n", b"5\0\r\nhello\r\n", b"5;\0\xff\r\nhello\r\n"]] + \
    [ext(k) + b"x\r\n0\r\n\r\n" for k in (4000, 4094, 4095, 4096, 4097, 4098, 5000)] + [(ext(k) + b"x\r\n") * m + b"0\r\n\r\n" for k, m in ((4000, 4), (4000, 5), (4000, 6), (19, 3000), (20, 3000), (21, 3000), (30, 900), (30, 1400), (1000, 16), (1000, 17), (1000, 18))] + \
    [b"1\r\nx\r\n" * 3000 + b"0\r\n\r\n", b"1\r\nx\r\n" * 3000 + ext(4000) + b"x\r\n" + ext(4000) + b"x\r\n0\r\n\r\n", b"2000\r\n" + b"d" * 8192 + b"\r\n" + (ext(4000) + b"x\r\n") * 4 + b"0\r\n\r\n"] + \
    [b"3\r\nabc\r\n" + x for x in [b"0", b"0\r", b"0\r\n", b"0\r\n\r", b"0\n\r\n", b"0;x\r\n\r\n", b"000\r\n\r\n", b"0\r\nA: b\r\n\r\n", b"0\r\nA: b\r\nB: c\r\n\r\n", b"0\r\nA: b\nB: c\r\n\r\n",
    b"0\r\nA\r\n\r\n", b"0\r\n: b\r\n\r\n", b"0\r\n A: b\r\n\r\n", b"0\r\nA: b\r\n c\r\n\r\n", b"0\r\nA b: c\r\n\r\n", b"0\r\nA\x01: c\r\n\r\n", b"0\r\nA: \x01\r\n\r\n", b"0\r\n\xc3: c\r\n\r\n", b"0\r\nHost: z\r\n\r\n", b"0\r\nContent-Length: 5\r\n\r\n"]] + \
    [b"3\r\nabc\r\n0\r\nA: " + b"t" * (k - 7) + b"\r\n\r\n" for k in (4000, 4094, 4095, 4096, 4097, 4098, 4100, 9000)]
def heads():
    for k in (497, 498, 499, 500, 501, 600):
        for path in (b"/hdr", b"/none"):
            yield b"GET " + path + b" HTTP/1.1\r\nHost: h\r\n" + b"X-A: 1\r\n" * k + b"\r\n"
            yield b"GET " + path + b" HTTP/1.1\r\nHost: h\r\n" + b"X-A: 1\r\n" * (k - 1) + b"X-A: 2\r\n  more \r\n\tand more\r\n\r\n"
            yield b"GET " + path + b" HTTP/1.1\r\nHost: h\r\n" + b"".join(b"X-%d: 1\r\n" % i for i in range(k)) + b"\r\n"
    for f in (b"X-A: a\r\n b\r\n\t \r\n c \r\nX-B: d\r\n", b"X-A:\r\n  b\r\nX-A:\r\n \r\n", b"X-A:\r\n \r\n x\r\nCookie: a=1;\r\n b=2\r\n", b"X-A: a\r\n" + b" c\r\n" * 5000, b"Content-Length:\r\n 3\r\n", b"Transfer-Encoding:\r\n chunked\r\n", b"Connection:\r\n close\r\n", b"X-A: a\r\n \x01\r\n", b"X-A: a\n b\n"):
        yield b"POST /hdr HTTP/1.1\r\nHost: h\r\n" + f + b"\r\n3\r\nabc\r\n0\r\n\r\n"; yield b"GET /hdr HTTP/1.1\r\nHost:\r\n h\r\n" + f + b"\r\n"
    for k in (1, 14, 15, 16, 17, 18, 40, 9999, 10000, 10001):
        for sep in (b"a=%d", b"b%d=1", b"", b"a%%"):
            q = b"a=q&b=4&" + b"&".join(sep % i if b"%d" in sep else sep for i in range(k - 2)) + (b"&a=last" if k > 3 else b"")
            yield H(b"GET", b"/q?" + q); yield H(b"POST", b"/form", q, b"HTTP/1.1", F); yield H(b"GET", b"/none?" + q)

def cases(r, n, only):
    """(name, parts, gaps, end, texts the answer of the second must hold)"""
    def want(name): return not only or only == name
    if want("cut"):
        for k, h in enumerate(HAND):
            raw = h + END
            step = 1 if len(raw) < 700 else 3
            for i in range(1, len(raw), step): yield "cut", [raw[:i], raw[i:]], [0.003], "read", []
        for h in HAND: yield "cut", [bytes([c]) for c in h + END], [0.001], "read", []
    if want("bad"):
        for b in BAD:
            for tail in (b"", END):
                yield "bad", [b + tail], [], "eof", []
                for i in range(1, len(b), 1 + len(b) // 25): yield "bad", [b[:i], b[i:] + tail], [0.003], "eof", []
    if want("chunks"):
        for b in CHUNKS:
            for path in (b"/echo", b"/keep", b"/none", b"/fetch"):
                h = b"POST " + path + b" HTTP/1.1\r\nHost: h\r\nTransfer-Encoding: chunked\r\n\r\n"; raw = h + b
                yield "chunks", [raw], [], "eof", []; yield "chunks", [raw + H(b"PUT", b"/sha", b"next", chunk=r.choice([0, 3])) + END], [], "eof", []
                for _ in range(2):
                    cuts = sorted(r.randrange(1, len(raw)) for _ in range(r.choice([1, 2, 5]))); all_ = raw + END
                    yield "chunks", [all_[a:b] for a, b in zip([0] + cuts, cuts + [len(all_)]) if a < b], [0.003], "eof", []
                if len(b) < 60:
                    for i in range(len(b)): yield "chunks", [h + b[:i], b[i:] + END], [0.003], "eof", []
    if want("heads"):
        for h in heads():
            yield "heads", [h + END], [], "eof", []
            cuts = sorted(r.randrange(1, len(h)) for _ in range(3)); raw = h + END
            yield "heads", [raw[a:b] for a, b in zip([0] + cuts, cuts + [len(raw)]) if a < b], [0.003], "eof", []
    if want("parts"):
        def path(n, first=b"w0", last=b"w%d"): return b"/" + b"/".join([first] + [b"w%d" % i for i in range(1, n - 1)] + [last % (n - 1) if b"%" in last else last])
        for k in (1, 2, 3, 63, 64, 65, 66, 300):
            for f in (b"w0", b"zz", b"%77%30"):
                for l in (b"w%d", b"end", b"", b"%2f"):
                    p = path(k, f, l) if l != b"%2f" else path(k, f, b"L").replace(b"/L", b"/%2f")
                    for m in (b"GET", b"HEAD", b"POST"): yield "parts", [H(m, p) + END], [], "read", []
    if want("mix"):
        for _ in range(n):
            raw = b"".join(small(r) + (b"\r\n" if r.random() < .03 else b"") for _ in range(r.choice([1, 2, 3, 5, 12])))
            if r.random() < .12:
                big = bytes([r.randrange(97, 123)]) * r.choice([70000, 200000, 262144, 400000])
                raw = H(b"POST", r.choice([b"/echo", b"/keep", b"/fetch", b"/none"]), big, chunk=r.choice([0, 0, 9000]), r=r) + raw
            raw += END
            cuts = sorted(r.randrange(len(raw)) for _ in range(r.choice([0, 0, 1, 2, 4, 8])))
            parts = [raw[a:b] for a, b in zip([0] + cuts, cuts + [len(raw)]) if a < b]
            yield "mix", parts, [r.choice([0, 0.001, 0.004, 0.012])], "read", []
    if want("ten"):
        for _ in range(n // 5):
            ka = r.choice([[b"Connection: keep-alive"], [], [b"Connection: close"], [b"connection: Keep-Alive, x"]])
            raw = b"".join(H(r.choice([b"GET", b"HEAD"]), r.choice([b"/hdr", b"/head/3000", b"/none", b"/evnone", b"/ev?n=1"]), None, b"HTTP/1.0", *ka) if r.random() < .6 else H(b"POST", b"/echo", b"ten", b"HTTP/1.0", *ka) for _ in range(3))
            i = r.randrange(len(raw)); yield "ten", [raw[:i], raw[i:]], [0.003], "eof", []
    if want("size"):
        head = len(H(b"PUT", b"/sha", b"x" * 65536)) - 65536
        sizes = {1, 2, 4095, 4096, 4097, 8192}
        for c in (4096, 65536, 262144): sizes |= {c - head + d for d in (-1, 0, 1)} | {c - 1, c, c + 1, c - 4096, c - 4095}
        sizes |= {255 << 10, 257 << 10, 258048, 266240, 300000, 1 << 20, (1 << 20) + 1, 2500000, MAXB - 1, MAXB, MAXB + 1, MAXB + 300000}
        for z in sorted(x for x in sizes if x > 0):
            body = r.randbytes(min(z, 1000)) * (z // min(z, 1000) + 1); body = body[:z]
            ok = [b"%s %d" % (sha(body), z)] if z <= MAXB else [b"413"]
            for ch in (0, 70000) if z > 300000 else (0, 1000, 70000):
                raw = H(b"PUT", b"/sha", body, chunk=ch, r=r)
                more = small(r) + small(r)
                yield "size", [raw + more + END], [], "read", ok
                yield "size", [raw[:head], raw[head:] + more + END], [0.003], "read", ok
                yield "size", [raw[:head + 1], raw[head + 1:head + 2], raw[head + 2:-1], raw[-1:] + more + END], [0.003], "read", ok
                cuts = sorted(r.randrange(len(raw)) for _ in range(12))
                yield "size", [raw[a:b] for a, b in zip([0] + cuts, cuts + [len(raw)])] + [END], [0.002], "read", ok
            yield "size", [H(b"POST", b"/keep", b"small"), H(b"PUT", b"/sha", body) + END], [0.02], "read", ok       # the buffer is used again
            yield "size", [H(b"PUT", b"/sha", body), H(b"PUT", b"/sha", body[::-1]), H(b"PUT", b"/sha", body, chunk=4096), END], [0.03], "read", ok if z > MAXB else ok + [sha(body[::-1])]
            yield "size", [H(b"PUT", b"/sha", body, b"HTTP/1.1", b"Expect: 100-continue") + small(r) + END], [], "read", ok
        for z in (4000, 4096, 65400, 65536, 262000, 262144, 300000, 1000000, 1052000, 1060000):
            for tail in (b"", small(r)): yield "size", [H(b"GET", b"/hdr", None, b"HTTP/1.1", b"X-Long: " + b"l" * z) + tail + END], [], "read", []
            yield "size", [H(b"POST", b"/echo?q=" + b"q" * z, b"b" * 70000)[:z], H(b"POST", b"/echo?q=" + b"q" * z, b"b" * 70000)[z:] + END], [0.01], "read", []
    if want("over"):
        for k in range(24): yield "over", [H(b"POST", b"/over", b"o" * 1000) + H(b"POST", b"/deep/20000", b"d" * (k * 500)) + small(r) + END], [], "read", []
    if want("queue"):  # answers behind a row that goes to the disk hold their arenas until it is there: more than there are
        for k in range(n // 10):
            m = r.choice([5, 63, 64, 65, 90, 150])
            bodies = [b"%d:" % j + bytes([r.randrange(97, 123)]) * r.choice([1, 50, 3000]) for j in range(m)]
            raw = b"".join((H(b"POST", b"/keep", b) if j % r.choice([1, 40, 200]) == 0 else H(b"POST", b"/echo?q=%d" % j, b)) for j, b in enumerate(bodies))
            i = r.randrange(len(raw)); yield "queue", [raw[:i], raw[i:] + END], [r.choice([0, 0.002])], "read", []
            yield "queue", [raw[:i]], [], r.choice(["rst", "fin"]), []
    if want("gone"):
        for _ in range(n // 2):
            raw = r.choice([H(b"POST", b"/fetch", b"f" * r.choice([5, 90000])), H(b"PUT", b"/sha", b"s" * r.choice([5, 200000, 500000]), chunk=r.choice([0, 7000])), H(b"GET", b"/ev?n=20"), H(b"POST", b"/echo", b"e" * 300000), H(b"GET", b"/head/100000") * 9])
            i = r.choice([len(raw), r.randrange(1, len(raw))]); yield "gone", [raw[:i]], [], r.choice(["rst", "fin"]), []

def inside(pid, blob, show):
    """Linux: the runtime's own books when nothing runs: no arena held, none current, no coroutine left."""
    at = {l.split()[2]: int(l.split()[0], 16) + 0x400000 for l in subprocess.run(["nm", blob], capture_output=True, text=True).stdout.splitlines() if len(l.split()) == 3}
    with open("/proc/%d/mem" % pid, "rb") as f:
        def rd(n, k): f.seek(at[n]); return f.read(k)
        num = lambda n: int.from_bytes(rd(n, 8), "little", signed=True)
        held, cur, on, coros, conns, pool = sum(rd("ar_held", 64)), num("rt_arena_cur"), rd("rt_arena_on", 1)[0], num("ncoros"), num("nconns"), num("pool_n")
    if show: print("inside: arenas held %d, current %d, on %d, coroutines %d, connections %d, stacks in the pool %d" % (held, cur, on, coros, conns, pool))
    return (held, cur, on, coros) != (0, -1, 0, 0) or conns > 1

async def main():
    a = sys.argv[1:]; opt = dict(zip(a[2::2], a[3::2]))
    seed, n, only = int(opt.get("--seed", 1)), int(opt.get("--n", 800)), opt.get("--only")
    soft, hard = resource.getrlimit(resource.RLIMIT_NOFILE); resource.setrlimit(resource.RLIMIT_NOFILE, (min(hard, 8192), hard))
    up = await asyncio.start_server(upstream, "127.0.0.1", 0, limit=1 << 22); upp = up.sockets[0].getsockname()[1]
    t = tempfile.mkdtemp(); sv = [Server(os.path.abspath(x), t + "/%d" % i, upp) for i, x in enumerate(a[:2])]
    bad, count, seen, skipped, sem = 0, {}, {}, [0], asyncio.Semaphore(48)
    async def one(c):
        nonlocal bad
        name, parts, gap, end, ok = c
        async with sem:
            got = [norm(x) for x in await asyncio.gather(*(talk(s.port, parts, gap, end) for s in sv))]
            for _ in range(4):  # a timing of the client (an early answer, a reset) must not count: only what differs five times
                if got[0] == got[1] != b"(reset)": break
                got = [norm(x) for x in await asyncio.gather(*(talk(s.port, parts, gap, end) for s in sv))]
        count[name] = count.get(name, 0) + 1
        for x in re.findall(rb"HTTP/1.[01] (\d+)", got[1]) or [got[1][:9]]: seen[x] = seen.get(x, 0) + 1
        if b"(reset)" in got: skipped[0] += 1; return  # the client wrote after the server had closed: the answer may be lost on the way
        miss = [x for x in ok if x not in got[1]]
        if got[0] != got[1] or miss or b"(timeout)" in got[1]:
            bad += 1
            if "--short" in opt:
                raw = b"".join(parts); st = [b" ".join(re.findall(rb"HTTP/1.[01] (\d+)", x)).decode() for x in got]
                print("DIFFERENT %s %d parts, %s | %s | %r" % (name, len(parts), *st, raw[raw.find(b"\r\n\r\n") + 4:][:70] + b" ... " + raw[-150:-110] if name == "chunks" else raw[:120]))
            elif bad <= 12:
                k = next((i for i, (x, y) in enumerate(zip(*got)) if x != y), min(map(len, got)))
                print("DIFFERENT %s: %d parts %s, %r...\n  lengths %d %d, first at %d\n  before %r\n  after  %r%s" % (name, len(parts), [len(p) for p in parts][:14], b"".join(parts)[:160], len(got[0]), len(got[1]), k, got[0][max(0, k - 80):k + 160], got[1][max(0, k - 80):k + 160], "\n  missing %r" % miss if miss else ""))
    batch = []
    for c in cases(random.Random(seed), n, only):
        batch.append(asyncio.ensure_future(one(c)))
        if len(batch) >= 400: await asyncio.gather(*batch); batch = []
    await asyncio.gather(*batch); await asyncio.sleep(0.5)
    ends = [await talk(s.port, [H(b"GET", b"/items", None, b"HTTP/1.1", b"Connection: close")], [], "read") for s in sv]
    if "mix" in count and norm(ends[0]) != norm(ends[1]): print("rows %r %r (retries of a write count twice)" % tuple(x[-80:] for x in ends))
    if b"200 OK" not in ends[1]: bad += 1
    print("answers", " ".join("%s:%d" % (k.decode(), v) for k, v in sorted(seen.items())))
    print("cases", count, "not compared (reset)", skipped[0], "different", bad, "rss KB", [s.rss() for s in sv])
    for k, o in enumerate(("--rt0", "--rt")):
        if o in opt:
            until = time.time() + 5  # a connection that lingers is closed after 0.5 s
            while inside(sv[k].p.pid, opt[o], False) and time.time() < until: await asyncio.sleep(0.2)
            bad += inside(sv[k].p.pid, opt[o], True)
    st = [s.stop() for s in sv]
    errs = [sorted(re.sub(rb"0x[0-9a-f]+", b"", e).split(b"\n")) for _, e in st]
    print("exit", [c for c, _ in st], "stderr lines", [len(e) for e in errs], "same kinds" if set(errs[0]) == set(errs[1]) else "KINDS DIFFER %r" % list(set(errs[0]) ^ set(errs[1]))[:6])
    if st[1][0] != 0: bad += 1
    shutil.rmtree(t, ignore_errors=True)
    print("WEBAB OK" if not bad else "WEBAB FAILED"); sys.exit(bool(bad))

asyncio.run(main())
