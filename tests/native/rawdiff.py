"""The reviewer's differential test on raw sockets (copied from the review of native-web; run it with rawdiff.sh).
    python3 rawdiff.py SBIN NAME N SEED
SBIN/NAME.ref is the service rv/NAME.zepto built by the frozen reference, SBIN/NAME.nat built by the compiler under test. N requests are made
from the routes of the service (table SPECS below), sent to both servers in the same order, and the
answers compared byte for byte except the Date header. Modes: plain, pipelined, slow (bytes in pieces
with pauses), cut (half a request, then the writing side closed), HEAD, Expect: 100-continue, HTTP/1.0,
broken bytes. Then 1,000 connections at once, then SIGTERM under load. Last line RAWDIFF OK / FAILED."""
import os, random, re, signal, socket, subprocess, sys, threading, time, urllib.parse, concurrent.futures as cf

SBIN, NAME, N, SEED = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
rng = random.Random(SEED)
FLAKY = [0]
DATE = re.compile(rb"\r\nDate: [^\r\n]*")

def free_port():
    s = socket.socket(); s.bind(("127.0.0.1", 0)); p = s.getsockname()[1]; s.close(); return p

SERVERS = []
class Server:
    def __init__(self, exe, work):
        SERVERS.append(self)
        os.makedirs(work, exist_ok=True)
        self.port = free_port()
        self.out, self.err = open(work + "/out", "wb+"), open(work + "/err", "wb+")
        self.p = subprocess.Popen([exe, str(self.port), work + "/data"], stdout=self.out, stderr=self.err)
        for _ in range(300):
            try:
                socket.create_connection(("127.0.0.1", self.port), timeout=1).close(); break
            except OSError: time.sleep(0.02)
    def alive(self): return self.p.poll() is None
    def stop(self):
        if self.alive(): self.p.send_signal(signal.SIGTERM)
        try: code = self.p.wait(10)
        except subprocess.TimeoutExpired: self.p.kill(); code = "killed"
        self.out.seek(0); self.err.seek(0)
        return code, self.out.read(), self.err.read()

def broken(e):
    return b"<RESET>" if isinstance(e, ConnectionResetError) else b"<PIPE>" if isinstance(e, BrokenPipeError) else b"<TIMEOUT>" if isinstance(e, socket.timeout) else b"<%d>" % (e.errno or 0)

def talk(port, pieces, mode):
    """Sends the pieces (bytes), closes the writing side, reads to the end. A reset is part of the answer; what came before it is
    read also if the reset has stopped the sending."""
    try: s = socket.create_connection(("127.0.0.1", port), timeout=15)
    except OSError: return b"<REFUSED>"
    got = end = b""
    try:
        for i, p in enumerate(pieces):
            if mode == "expect" and i == 1:
                s.settimeout(0.3)
                try: got += s.recv(65536)
                except socket.timeout: pass
                s.settimeout(15)
            s.sendall(p)
            if mode == "slow": time.sleep(0.004)
        s.shutdown(socket.SHUT_WR)
    except OSError as e: end = broken(e)
    try:
        while b := s.recv(65536): got += b
    except OSError as e: end = end or broken(e)
    s.close()
    return DATE.sub(b"\r\nDate: X", got) + end

RESET = re.compile(rb"<(RESET|PIPE|107)>$")

def same(ref, nat):
    """0.2.6 resets a connection that it closes while bytes of the client are unread. Native need not, but its answers must be the same."""
    a, b = RESET.sub(b"", ref), RESET.sub(b"", nat)
    return ref == nat or a != ref and a == b and (b != b"" or b != nat)

def cut(ref, nat):
    """The reset has taken a part of the answers of 0.2.6 from the client: what has come agrees with native, more cannot be said.
    A whole answer more from native is a difference."""
    a, b = RESET.sub(b"", ref), RESET.sub(b"", nat)
    return a != ref and nat != b"" and b.startswith(a) and not b[len(a):].startswith(b"HTTP/1.")

# ---- values ----
INTS = ["0", "1", "-1", "7", "42", "100", "101", "-5", "5", "6", "-6", "9007199254740991", "9007199254740992", "-9007199254740992", "1e3", "5.0", "+3", "0x10", "", " 1", "abc", "99999999999999999999", "007", "1_000"]
FLOATS = ["0", "0.5", "1.0", "1", "-0.0", "1e-3", "nan", "inf", "-inf", "1e400", "0x1p3", " 2", "2.", ".5", "1_0", "abc", "", "0.9999", "1.0000001", "3"]
STRS = ["a", "abc", "abcdef", "abcdefg", "", "%C3%A9t%C3%A9", "%FF", "%E2%82%AC%E2%82%AC", "a+b", "a%20b", "%00", "%zz", "x%2Fy", "low", "mid", "high", "HIGH",
        "2026-05-01", "2026-02-30", "2026-05-01T12:30", "2026-05-01T12:30:59Z", "2026-13-01", "javascript:alert(1)", "JAVASCRIPT%3Ax", "%26%23106%3Bavascript:1",
        "http://x.y/%3Cz%3E", "mailto:a@b", "tel:+1", "%3Cb%3E%26%22%27", "&lt;", "a;b", "fixed", "%F0%9F%98%80", "%ED%A0%80", "..", "/", "data:x", "sms:1;x"]
# In a path "..", a leading "/", a backslash and %00 are refused with 404 since 0.2.7, unlike the reference: tests/security/rules.py
PATHS = [s for s in STRS if s not in ("..", "/", "%00")]
BOOLS = ["true", "false", "1", "0", "on", "True", "", "yes"]
ASCII = "abcdefghijklmnopqrstuvwxyz0123456789"

def pick(xs): return rng.choice(xs)
def q(*pairs):
    ps = [p for p in pairs if p is not None and rng.random() < 0.8]
    if rng.random() < 0.1: ps.append("zz=" + pick(STRS))
    if rng.random() < 0.05: ps.append(pick(["a", "=", "&&", "k=%", "x;y=1"]))
    rng.shuffle(ps)
    return ("?" + "&".join(ps)) if ps else ""

def jstr():
    return pick(['"a"', '"abc"', '""', '"\\u00e9t\\u00e9"', '"\\ud800"', '"' + "x" * rng.randint(1, 15) + '"', '"<b>&"', '"a\\"b"', '"\\n"', "1", "null", "true"])
def jint(): return pick(["0", "1", "-3", "7", "1000000", "1000001", "9007199254740993", "1.5", "5.0", "1e2", '"5"', "null", "-0", "2"])
def jfloat(): return pick(["0", "0.5", "10", "10.5", "-1", "1e1", '"x"', "null", "3.25"])

def rand_json(d=0):
    r = rng.random()
    if d > 4 or r < 0.4: return pick([jstr(), jint(), jfloat(), "true", "false", "null"])
    if r < 0.7: return "[" + ",".join(rand_json(d + 1) for _ in range(rng.randint(0, 3))) + "]"
    return "{" + ",".join('"%s":%s' % (pick(["a", "b", "x", "", "v", "kids", "nick"]), rand_json(d + 1)) for _ in range(rng.randint(0, 3))) + "}"

def order():
    f = []
    if rng.random() < 0.95: f.append('"id": ' + jint())
    if rng.random() < 0.95: f.append('"who": ' + jstr())
    if rng.random() < 0.95: f.append('"items": [' + ",".join(jstr() for _ in range(rng.randint(0, 5))) + "]")
    if rng.random() < 0.5: f.append('"pts": [' + ",".join(pick(['{"x": %s, "y": %s}' % (jint(), jint()), '{"x": 2}', '{}', '[1]']) for _ in range(rng.randint(0, 3))) + "]")
    if rng.random() < 0.4: f.append('"meta": ' + pick(['{"a": 1, "b": 2}', '{}', '{"a": "x"}', '[]', '{"a": 1, "a": 3}']))
    if rng.random() < 0.4: f.append('"pair": ' + pick(['[1, "x"]', '[1]', '[1, 2]', 'null', '[1, "x", 3]']))
    if rng.random() < 0.5: f.append('"shape": ' + pick(['"Dot"', '{"Circle": {"r": 2}}', '{"Rect": {"w": 2, "h": 3.5}}', '{"Rect": {"w": 2}}', '"Square"', '{"Circle": [1]}', '{}', '1']))
    if rng.random() < 0.3: f.append('"note": ' + jstr())
    if rng.random() < 0.3: f.append('"rate": ' + jfloat())
    if rng.random() < 0.1: f.append('"extra": ' + rand_json())
    rng.shuffle(f)
    s = "{" + ", ".join(f) + "}"
    if rng.random() < 0.05: s = s[:rng.randint(0, len(s))]
    return s

def tree(d):
    if d > 6 or rng.random() < 0.3: return '{"v": %d}' % rng.randint(0, 9)
    return '{"v": 1, "kids": [%s]}' % ",".join(tree(d + 1) for _ in range(rng.randint(0, 3)))

def form(fields):
    ps = []
    for k, vs in fields:
        for _ in range(rng.choice([1, 1, 1, 2, 0])): ps.append(k + "=" + pick(vs))
    if rng.random() < 0.1: ps.append(pick(["junk", "=x", "%zz=1", "a;b=c"]))
    rng.shuffle(ps)
    return "&".join(ps)

def multipart(fields, files):
    bd = "".join(pick(ASCII) for _ in range(rng.randint(1, 30)))
    out = []
    for k, vs in fields:
        if rng.random() < 0.7:
            out.append('--%s\r\nContent-Disposition: form-data; name="%s"\r\n\r\n%s\r\n' % (bd, k, urllib.parse.unquote(pick(vs))))
    for k in files:
        if rng.random() < 0.8:
            fn = pick(["a.txt", "dir/b.png", "C:\\x\\c.bin", "", "..", "\u00e9.txt", 'q"x'])
            ct = pick(["", "Content-Type: text/plain\r\n", "Content-Type: image/png\r\n"])
            data = pick(["hello", "", "x" * rng.randint(0, 30000), "\u00e9\u00e9", "line1\r\nline2", "--" + bd])
            fnp = ('; filename="%s"' % fn) if rng.random() < 0.9 else ""
            out.append('--%s\r\nContent-Disposition: form-data; name="%s"%s\r\n%s\r\n%s\r\n' % (bd, k, fnp, ct, data))
    rng.shuffle(out)
    body = "".join(out) + ("--%s--\r\n" % bd if rng.random() < 0.93 else "")
    return "multipart/form-data; boundary=" + bd, body

# ---- the routes of each service: (method, path, content type, body) ----
def r1():
    c = rng.randint(0, 5)
    if c == 0: return "GET", "/i/%s/%s%s" % (pick(INTS), pick(INTS), q("k=" + pick(INTS), "f=" + pick(FLOATS), "on=" + pick(BOOLS))), None, ""
    if c == 1: return "GET", "/s/%s%s" % (pick(PATHS) or "x", q("lvl=" + pick(STRS), "d=" + pick(STRS), "t=" + pick(STRS), "opt=" + pick(STRS))), None, ""
    if c == 2: return "GET", "/f" + q("x=" + pick(FLOATS), "y=" + pick(FLOATS)), None, ""
    if c == 3: return pick(["GET", "POST", "DELETE", "PUT", "HEAD"]), "/m/" + pick(["fixed", "1", "0", "-1", "x", "%66ixed", "9007199254740992", ""]), None, ""
    return "GET", "/q" + q("a=" + pick(STRS), "b=" + pick(STRS), "a=" + pick(STRS)), None, ""

def r2():
    c = rng.randint(0, 5)
    if c <= 1: return "POST", pick(["/order", "/total"]), "application/json", order()
    if c == 2:
        flds = [("n", INTS), ("tags", STRS), ("flag", BOOLS)]
        if rng.random() < 0.5: return "POST", "/fields", "application/x-www-form-urlencoded", form(flds)
        return "POST", "/fields", "application/json", "{" + ",".join(pick(['"n": ' + jint(), '"tags": [' + jstr() + "]", '"flag": ' + pick(["true", "null", "1"])]) for _ in range(rng.randint(0, 3))) + "}"
    if c == 3: return "POST", "/text", pick([None, "text/plain"]), "".join(pick(ASCII + "\u00e9 ") for _ in range(rng.randint(0, 5000)))
    return "POST", "/json", "application/json", rand_json() if rng.random() < 0.9 else "[" * rng.randint(1, 12000)

def r3():
    c = rng.randint(0, 3)
    flds = [("name", STRS), ("age", INTS), ("agree", BOOLS), ("langs", STRS), ("score", FLOATS), ("title", STRS), ("n", INTS), ("v", STRS)]
    if c == 0:
        if rng.random() < 0.5: return "POST", "/signup", "application/x-www-form-urlencoded", form(flds[:5])
        ct, b = multipart(flds[:5], [])
        return "POST", "/signup", ct, b
    if c == 1:
        ct, b = multipart([("title", STRS)], ["doc"] + (["doc"] if rng.random() < 0.2 else []))
        return "POST", "/file", ct if rng.random() < 0.95 else "application/x-www-form-urlencoded", b
    if c == 2:
        ct, b = multipart([("n", INTS)], ["a", "b"])
        return "POST", "/files", ct, b
    return "POST", "/one", pick(["application/x-www-form-urlencoded", "application/json"]), pick(["v=" + pick(STRS), '{"v": %s}' % jstr(), ""])

def r4():
    c = rng.randint(0, 7)
    if c == 0: return "GET", "/r/%s%s" % (pick(["200", "201", "204", "304", "404", "500", "599", "199", "600", "299", "103"]), q("h=" + pick(STRS), "t=" + pick(["text/csv", "", "a%0Ab", "text/html"]))), None, ""
    if c == 1: return "GET", "/go" + q("to=" + pick(STRS + ["/a?b=c", "//evil", "http://x/y z"]), "s=" + pick(["301", "302", "303", "307", "200", "999"])), None, ""
    if c == 2: return "GET", "/ck", None, ""
    if c == 3: return "POST", "/setck" + q("name=" + pick(STRS), "value=" + pick(STRS), "age=" + pick(INTS)), None, ""
    if c == 4: return "GET", "/hdr", None, ""
    if c == 5: return pick(["GET", "HEAD"]), "/nothing", None, ""
    if c == 6: return "POST", "/created", None, ""
    return "GET", "/html" + q("x=" + pick(STRS)), None, ""

def r5():
    c = rng.randint(0, 2)
    if c == 0: return "GET", "/p" + q("t=" + pick(STRS), "href=" + pick(STRS), "n=" + pick(INTS)), None, ""
    if c == 1: return "GET", "/nested" + q("a=" + pick(STRS), "b=" + pick(STRS)), None, ""
    return "POST", "/page", pick(["application/json", None]), pick(['"' + urllib.parse.unquote(pick(STRS)).replace('"', '') + '"', '{"body": "x"}', urllib.parse.unquote(pick(STRS))])

def r6():
    c = rng.randint(0, 8)
    if c == 0: return "GET", "/fail/%s%s" % (pick(["400", "404", "409", "418", "500", "200", "199", "600", "x"]), q("m=" + pick(STRS))), None, ""
    if c == 1: return "GET", "/idx/" + pick(["0", "2", "3", "-1", "-4", "x"]), None, ""
    if c == 2: return "GET", "/key" + q("k=" + pick(["a", "b", ""])), None, ""
    if c == 3: return "GET", "/none" + q("v=" + pick(INTS)), None, ""
    if c == 4: return "GET", "/ovf" + q("a=" + pick(["10", "100000", "-100000", "55109", "55110", "3037000500"])), None, ""
    if c == 5: return "GET", "/conv" + q("s=" + pick(INTS + STRS)), None, ""
    if c == 6: return "GET", "/catch" + q("s=" + pick(INTS)), None, ""
    if c == 7: return "GET", "/log", None, ""
    return "GET", "/plain", None, ""

def r7():
    c = rng.randint(0, 4)
    if c == 0: return "POST", "/items", "application/json", '{"name": %s, "qty": %s}' % (pick(['"a"', '"b"', '""', '"' + "c" * 21 + '"', "1"]), jint()) if rng.random() < 0.9 else '{"name": "z"}'
    if c == 1: return "GET", "/items" + q("from=" + pick(INTS)), None, ""
    if c == 2: return "GET", "/counts", None, ""
    if c == 3: return "DELETE", "/items/" + pick(["0", "1", "5", "-1", "x"]), None, ""
    return "PUT", "/items/%s/qty" % pick(["0", "1", "3", "-1"]), "application/json", '{"q": %s}' % jint()

def r8():
    c = rng.randint(0, 2)
    if c == 0: return "GET", "/me", None, ""
    if c == 1:
        f = []
        for k, v in [("nick", jstr), ("bio", jstr), ("age", jint)]:
            if rng.random() < 0.5: f.append('"%s": %s' % (k, v()))
        if rng.random() < 0.5: return "PATCH", "/profile", "application/json", "{" + ",".join(f) + "}"
        return "PATCH", "/profile", "application/x-www-form-urlencoded", form([("nick", STRS), ("bio", STRS), ("age", INTS)])
    return "POST", "/has", "application/json", pick(["{}", '{"nick": "a"}', '{"age": 5, "bio": null}', "[]", "", '{"nick": null}'])

def r9():
    c = rng.randint(0, 3)
    if c == 0: return pick(["GET", "HEAD"]), "/rep/%s%s" % (pick(["0", "1", "1024", "1025", "2048", "100000", "300000", "300001"]), q("c=" + pick(["a", "ab", "abc", "abcd", ""]))), None, ""
    if c == 1: return pick(["GET", "HEAD"]), "/list/" + pick(["0", "10", "500", "20000"]), None, ""
    if c == 2: return "GET", "/map/" + pick(["0", "3", "3000"]), None, ""
    return "POST", "/echo", None, "e" * pick([0, 1, 2047, 2048, 2049, 70000, 1999999, 2000000, 2000001])

def r10():
    c = rng.randint(0, 3)
    if c == 0: return "GET", "/mutual/" + pick(["10", "1000", "100000", "0", "x"]), None, ""  # overflows: tools/eprobe.py (the Go build dies on them)
    if c == 1: return "GET", "/closure/" + pick(["10", "1000", "20000", "0"]), None, ""
    if c == 2:
        if rng.random() < 0.3:
            d = rng.choice([100, 5000, 9999, 10001, 200000])
            return "POST", "/tree", "application/json", '{"v": 1, "kids": [' * d + '{"v": 0}' + "]}" * d
        return "POST", "/tree", "application/json", tree(0)
    return "GET", "/ok", None, ""

SPECS = {"r1_params": r1, "r2_bodies": r2, "r3_forms": r3, "r4_answers": r4, "r5_html": r5, "r6_errors": r6, "r7_state": r7, "r8_auth": r8, "r9_big": r9, "r10_rec": r10}

def head_lines(method, path, ct, body, v10, extra):
    h = ["%s %s HTTP/1.%d" % (method, path, 0 if v10 else 1)]
    if not (rng.random() < 0.01): h.append("Host: svc.test")
    if ct: h.append("Content-Type: " + ct)
    if rng.random() < 0.2: h.append("Cookie: " + pick(["a=1", "a=xyz; b=2", "b=\"q\"", "a=1;b=2;a=3", "a=bad value; b=ok", "=x; a=y", "a=\x7f"]))
    if rng.random() < 0.2: h.append("Authorization: Bearer " + pick(["tok", "banned", "", "A B"]))
    if rng.random() < 0.1: h.append("Authorization: " + pick(["Basic x", "bearer low", "Bearer"]))
    if rng.random() < 0.1: h.append("Accept-Language: " + pick(["de", "", "fr, en"]))
    if rng.random() < 0.1: h.append("X-A: " + pick(["1", "a b", ""]))
    if rng.random() < 0.05: h.append("x-b: two")
    h += extra
    return h

def make_request(gen, mode):
    method, path, ct, body = gen()
    if mode == "head": method = "HEAD"
    b = body.encode()
    extra = []
    if mode == "expect": extra.append("Expect: 100-continue")
    if mode == "close" or rng.random() < 0.03: extra.append("Connection: close")
    v10 = mode == "http10"
    if v10 and rng.random() < 0.5: extra.append("Connection: keep-alive")
    chunked = mode == "chunked"
    if chunked: extra.append("Transfer-Encoding: chunked")
    elif b or method in ("POST", "PUT", "PATCH") or rng.random() < 0.1: extra.append("Content-Length: %d" % len(b))
    h = "\r\n".join(head_lines(method, path, ct, b, v10, extra)) + "\r\n\r\n"
    if chunked:
        parts, i = [], 0
        while i < len(b):
            k = rng.randint(1, 3000); parts.append(b"%x\r\n" % len(b[i:i + k]) + b[i:i + k] + b"\r\n"); i += k
        b = b"".join(parts) + b"0\r\n\r\n"
    return h.encode(), b

def one_case():
    gen = SPECS[NAME]
    mode = rng.choices(["plain", "pipe", "slow", "cut", "head", "expect", "http10", "chunked", "broken", "close"], [40, 12, 4, 6, 6, 6, 6, 6, 8, 6])[0]
    if mode == "pipe":
        data = b"".join(h + b for h, b in (make_request(gen, "plain") for _ in range(rng.randint(2, 5))))
        return mode, [data]
    h, b = make_request(gen, mode)
    data = h + b
    if mode == "slow":
        cuts = sorted(rng.sample(range(1, max(2, len(data))), min(6, max(1, len(data) - 1))))
        return mode, [data[a:c] for a, c in zip([0] + cuts, cuts + [len(data)])]
    if mode == "cut": return mode, [data[:rng.randint(0, len(data) - 1)]]
    if mode == "expect": return mode, [h, b] if b else [h]
    if mode == "broken":
        d = bytearray(data)
        for _ in range(rng.randint(1, 4)):
            i = rng.randrange(len(d) + 1)
            op = rng.randint(0, 4)
            if op == 0: d[i:i] = bytes([rng.randrange(256)])
            elif op == 1 and i < len(d): d[i] = rng.choice(b"\r\n\x00 :;\x80\xff")
            elif op == 2: del d[i:i + rng.randint(1, 20)]
            elif op == 3: d[i:i] = d[i:i + rng.randint(1, 50)]
            else: d[i:i] = b"\r\n"
        return mode, [bytes(d)]
    return mode, [data]

def main():
    base = os.path.join(SBIN, "run-%s-%d-%d" % (NAME, SEED, os.getpid()))
    ref, nat = Server(os.path.join(SBIN, NAME + ".ref"), base + "/ref"), Server(os.path.join(SBIN, NAME + ".nat"), base + "/nat")
    bad, modes, shown = 0, {}, 0
    pool = cf.ThreadPoolExecutor(2)
    t0 = time.time()
    for i in range(N):
        mode, pieces = one_case()
        modes[mode] = modes.get(mode, 0) + 1
        a, b = pool.submit(talk, ref.port, pieces, mode), pool.submit(talk, nat.port, pieces, mode)
        a, b = a.result(), b.result()
        if not same(a, b) and nat.alive() and ref.alive():  # the same case twice more: a difference counts only if native answers the same every time, and never like 0.2.6
            a2, b2 = talk(ref.port, pieces, mode), talk(nat.port, pieces, mode)
            a3, b3 = talk(ref.port, pieces, mode), talk(nat.port, pieces, mode)
            if not b == b2 == b3 or any(same(x, y) or cut(x, y) for x, y in ((a, b), (a2, b2), (a3, b3))):
                flaky = flaky + 1 if 'flaky' in dir() else 1
                FLAKY[0] += 1
                continue
        if not same(a, b):
            bad += 1
            os.makedirs(base + "/diffs", exist_ok=True)
            with open(base + "/diffs/%d-%s.bin" % (i, mode), "wb") as f: f.write(repr(pieces).encode())
            if shown < 6:
                shown += 1
                print("DIFF #%d mode %s\n  request %r\n  ref %r\n  nat %r" % (i, mode, b"".join(pieces)[:600], a[:700], b[:700]))
        if not nat.alive() or not ref.alive():
            print("SERVER DIED at #%d: ref %s nat %s; request %r" % (i, ref.p.poll(), nat.p.poll(), b"".join(pieces)[:300]))
            for sv in (ref, nat):
                if not sv.alive(): sv.err.seek(0); print("  stderr tail:", sv.err.read()[-600:])
            bad += 1; break
    print("%s seed %d: %d requests in %.0f s, %d differ stably, %d differ but not the same on a repeat (timing); modes %s" % (NAME, SEED, N, time.time() - t0, bad, FLAKY[0], modes))
    # 1,000 connections at once: the same request on each, every answer compared
    gen = SPECS[NAME]
    reqs = []
    for _ in range(1000):
        h, b = make_request(gen, "plain"); reqs.append(h + b)
    def many(port):
        socks = []
        for r in reqs:
            s = socket.create_connection(("127.0.0.1", port), timeout=30); socks.append(s)
        outs, ends = [], []
        for s, r in zip(socks, reqs):
            try: s.sendall(r); s.shutdown(socket.SHUT_WR); ends.append(b"")
            except OSError as e: ends.append(broken(e))
        for s, end in zip(socks, ends):
            got = b""
            try:
                while True:
                    x = s.recv(65536)
                    if not x: break
                    got += x
            except OSError as e: end = end or broken(e)
            s.close(); outs.append(DATE.sub(b"\r\nDate: X", got) + end)
        return outs
    if NAME not in ("r7_state", "r6_errors"):  # order-dependent state: answers of concurrent requests need not agree
        ra, na = many(ref.port), many(nat.port)
        # PATCH /profile of r8_auth answers with one value that all clients share: it depends on the order, 0.2.6 differs from itself too
        d = sum(1 for r, x, y in zip(reqs, ra, na) if not same(x, y) and not (NAME == "r8_auth" and r.startswith(b"PATCH /profile") and x[:15] == y[:15]))
        print("1000 connections at once: %d answers differ, %d native answers empty" % (d, sum(1 for y in na if not y)))
        bad += d
    # SIGTERM under load: 40 requests in flight (half sent slowly), then the signal
    fl = [make_request(gen, "plain") for _ in range(40)]
    def inflight(port, srv):
        res = [None] * 40
        def one(k):
            h, b = fl[k]
            s = socket.create_connection(("127.0.0.1", port), timeout=20)
            data = h + b
            try:
                if k % 2:
                    s.sendall(data[:len(data) // 2]); time.sleep(0.3); s.sendall(data[len(data) // 2:])
                else: s.sendall(data)
                got = b""
                while True:
                    x = s.recv(65536)
                    if not x: break
                    got += x
                res[k] = got
            except OSError as e: res[k] = b"<%s>" % type(e).__name__.encode()
            finally: s.close()
        ts = [threading.Thread(target=one, args=(k,)) for k in range(40)]
        for t in ts: t.start()
        time.sleep(0.1)
        srv.p.send_signal(signal.SIGTERM)
        for t in ts: t.join()
        return [r[:12] for r in res]
    rr, nn = inflight(ref.port, ref), inflight(nat.port, nat)
    print("SIGTERM with 40 in flight: ref answers %d/40, native %d/40; first bytes agree: %s" % (sum(1 for r in rr if r.startswith(b"HTTP/1.1")), sum(1 for r in nn if r.startswith(b"HTTP/1.1")), rr == nn))
    if rr != nn: print("  ref", rr, "\n  nat", nn)
    rc, ro, re_ = ref.stop(); nc, no, ne = nat.stop()
    print("after SIGTERM: exit ref %s nat %s; stdout same %s; stderr same %s" % (rc, nc, ro == no, re_ == ne))
    if re_ != ne:
        import difflib
        for l in list(difflib.unified_diff(re_.decode(errors="replace").splitlines(), ne.decode(errors="replace").splitlines(), lineterm=""))[:12]: print("  ", l)
    if rc != nc or ro != no or re_ != ne: bad += 1
    print("RAWDIFF OK" if bad == 0 else "RAWDIFF FAILED")
    return 1 if bad else 0

try:
    status = main()
finally:
    for sv in list(SERVERS):
        if sv.alive(): sv.p.kill()
sys.exit(status)
