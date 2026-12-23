"""The differential test of web services: a service is built by the compiler under test and by the frozen
reference (reference.py), both run on ports of their own, the same requests go to both, and the answers
must be the same byte for byte (the Date header aside). After SIGTERM their stdout, stderr and exit
status must be the same too. In the dev container or on a Mac, from the working copy:

    ZEPTO_REF=path/to/zepto-026 python3 tests/native/webdiff.py ZEPTO SERVICE.zepto... [--random N] [--seed S]

A service takes its port and its data folder as args()[0] and args()[1]; one that names them itself, such as
compiler/front/tests/_cases/html-*.zepto (--random 300 is enough for these), is changed so. The requests: protocol cases written by
hand (keep-alive, pipelining, HEAD, chunked bodies, Expect, limits, malformed requests), then N
random requests (default 50,000) made from the routes of the service, a part of them broken
(truncated, wrong Content-Length, huge lines, binary garbage, sent byte by byte, cut off), then
1,000 connections at once. Every request is sent, the writing side closed, and the answer read up
to the end. The last line is WEBDIFF OK or WEBDIFF FAILED."""
import concurrent.futures, errno, os, random, resource, re, shutil, signal, socket, subprocess, sys, threading, time
import reference

def build_both(zepto, svc, t):
    """The service built by the compiler under test (t/nat) and by the reference (t/ref)."""
    return reference.both(zepto, svc, t + "/nat", t + "/ref", may_refuse=True)

def connect(port, timeout):
    """A connection to the server; when the ports of this side are used up (macOS keeps closed ones for
    30 s), it waits for some to come free."""
    for _ in range(120):
        try:
            return socket.create_connection(("127.0.0.1", port), timeout=timeout)
        except OSError as e:
            if e.errno != errno.EADDRNOTAVAIL: raise
            time.sleep(1)
    return socket.create_connection(("127.0.0.1", port), timeout=timeout)

def free_port():
    s = socket.socket()
    s.bind(("127.0.0.1", 0))
    p = s.getsockname()[1]
    s.close()
    return p

class Server:
    def __init__(self, exe, work):
        self.port = free_port()
        self.cwd = work
        os.makedirs(work)
        self.out, self.err = open(work + "/.out", "wb+"), open(work + "/.err", "wb+")  # not pipes: a full pipe would stop the server
        self.p = subprocess.Popen([exe, str(self.port), "data"], cwd=work, stdout=self.out, stderr=self.err)
        for _ in range(200):
            try:
                connect(self.port, 1).close()
                return
            except OSError:
                time.sleep(0.05)
        raise RuntimeError("the server did not start: " + exe)

    def stop(self):
        self.p.send_signal(signal.SIGTERM)
        try:
            self.p.wait(timeout=30)
        except subprocess.TimeoutExpired:
            self.p.kill()
            self.p.wait()
        self.out.seek(0), self.err.seek(0)
        return self.out.read(), self.err.read(), self.p.returncode

RESET = b"(reset)"

def exchange(port, parts, slow=0.0, cut=False):
    """Sends the parts (bytes), closes the writing side and reads the answer to the end. RESET stands behind what came before a reset."""
    s = connect(port, 15)
    out = end = b""
    try:
        try:
            for part in parts:
                if slow:
                    for i in range(len(part)):
                        s.sendall(part[i:i + 1])
                        time.sleep(slow)
                else:
                    s.sendall(part)
            if cut:
                s.close()
                time.sleep(0.2)  # the server runs the route after the client has gone: before the next request
                return b"(cut)"
            s.shutdown(socket.SHUT_WR)
        except (ConnectionResetError, BrokenPipeError):
            end = RESET  # what the server has sent before is still there to be read
        except OSError as e:  # shutdown of a connection that was reset meanwhile
            if e.errno != errno.ENOTCONN: raise
            end = RESET
        while b := s.recv(1 << 16): out += b
        return out + end
    except (ConnectionResetError, BrokenPipeError):
        return out + RESET
    except socket.timeout:
        return b"(timeout)"
    except OSError as e:
        if e.errno != errno.ENOTCONN: raise
        return out + RESET
    finally:
        s.close()

def norm(b):
    return re.sub(rb"\r\nDate: [^\r]*", b"\r\nDate: -", b)

# --- requests ---

def routes_of(src):
    """(method, path, params) of every route of the source: params as (name, type, has default)."""
    out = []
    for m in re.finditer(r'^route (\w+) "([^"]*)" \(([^)]*)\)', src, re.M):
        params = []
        for p in re.split(r",\s*(?![^()\[\]{}]*[)\]}])", m.group(3)):
            if not p.strip(): continue
            name, _, rest = p.partition(":")
            typ, _, dflt = rest.partition("=")
            params.append((name.strip(), typ.strip(), dflt.strip()))
        out.append((m.group(1), m.group(2), params))
    return out

WORDS = ["a", "ab", "abc", "x y", "é", "%41", "%zz", "+", "1", "0", "-3", "007", "9007199254740993", "red", "green", "blue", "", "true", "false", "on", "1.5", "1e3", "nan", "inf", " 2", "%00"]

def value(r, typ):
    t = typ.split("(")[0].rstrip("?")
    if t == "int": return r.choice(["0", "1", "5", "-4", "42", "007", "+3", "1.0", "x", "9007199254740991", "9007199254740992", "-9007199254740992", str(r.randrange(-10**6, 10**6))])
    if t == "float": return r.choice(["0.5", "1", "-2.25", "1e3", "inf", "nan", " 1", "x", "1_0", "0x10", str(r.uniform(-100, 100))])
    if t == "bool": return r.choice(["true", "false", "True", "1", "", "on"])
    return r.choice(WORDS)

# pieces of the values put into pages (parameters named v and w): links, schemes, references, controls
HPIECES = ["javascript:", "JaVaScRiPt:", "java\tscript:", "java\nscript:", " javascript:", "\x01javascript:", "&#106;avascript:", "&#x6A;avascript:", "&#X6a", "&colon;", "&#58;",
           "&#0000058;", "&#x3a;", "&#x3A", "&#58", "&#4294967354;", "&#x10000003a;", "&#x;", "&#;", "&#", "&#128;", "&#xD800;", "&#0;", "http://x", "https:", "HTTPS://y/", "mailto:a@b",
           "tel:1", "sms:", "data:", "vbscript:", "ftp:", "//evil", "/rel", "?q", "#f", "&amp;", "&ampx", "&amp", "&lt;", "&notin;", "&notit;", "&semi;", "&Tab;", "&NewLine;", "&sol;",
           "&quest;", "&num;", "&fjlig;", "&nbsp;", "&unknown;", "&", ";", ":", "/", "?", "#", "\x00", "\x01", "\x7f", " ", "\t", "\u00a0", "\u00e9", "\u212a", "\udcff",
           "<script>", '"', "'", ">", "<", "a", "b", "h", "t", "p", "s", "x", "1", "%41", "\u2028"]

HCOUNT = 0  # values for pages made

def hvalue(r):
    return "".join(r.choice(HPIECES) for _ in range(r.randrange(1, 6)))

def quote_all(v):
    return "".join("%%%02X" % b for b in v.encode("utf-8", "surrogateescape"))

def jvalue(r, depth=0):
    k = r.randrange(9 if depth < 3 else 6)
    if k == 0: return r.choice(["0", "1", "-7", "2.5", "1e400", "9007199254740993", "5.0"])
    if k == 1: return r.choice(['"a"', '"ab"', '""', '"x\\u00e9"', '"2026-05-01"', '"2026-02-30"', '"red"', '"Small"', '"' + "w" * r.randrange(30) + '"'])
    if k == 2: return r.choice(["true", "false", "null"])
    if k < 6: return '"%s"' % r.choice(["Small", "Large", "open", "a", "b"])
    if k < 8: return "[" + ", ".join(jvalue(r, depth + 1) for _ in range(r.randrange(4))) + "]"
    keys = ["customer", "lines", "name", "qty", "price", "size", "notes", "gift", "when", "rush", "a", "b", "xs", "Large", "weight", "x"]
    return "{" + ", ".join('"%s": %s' % (r.choice(keys), jvalue(r, depth + 1)) for _ in range(r.randrange(5))) + "}"

FIELDS = ["photo", "a", "b", "note", "title", "name", "age", "tags", "agree", "n", "x", "body", "stars", "tag"]
DATA = [b"", b"hello", b"x" * 3000, b"line\r\nline\n", b"\x00\xff\xfe binary", b"caf\xc3\xa9", b"\xc3", b"--b", b"\r\n--b", b"\r\n--bx", b"--b--", b"30", b"on", b"-1", b"ann", b"a=b", b"=41=42", b"=4", b"=zz", b"soft=\r\nbreak", b"tab\there ", b"\x7f"]

def multipart(r, upload):
    """A multipart/form-data body and its Content-Type, often broken in one of the ways Go's reader notices."""
    b = r.choice(["b", "XyZ", "----WebKitFormBoundary7MA4YWxkTrZu0gW", "a b", "b" * 80])
    nl = b"\r\n" if r.random() < 0.9 else b"\n"
    ct = r.choice(["multipart/form-data; boundary=%s", 'multipart/form-data; boundary="%s"', "Multipart/Form-Data; Boundary=%s", "multipart/form-data;boundary=%s; charset=utf-8",
                   "multipart/form-data; boundary*=utf-8''%s", "multipart/form-data; boundary*0=%s; boundary*1=", "multipart/form-data", "multipart/form-data; boundary=%s; boundary=other",
                   " multipart/form-data ; boundary=%s", "multipart/form-data; boundary=%s;", "multipart/form-data; boundary=%s; x", "multipart/mixed; boundary=%s"])
    if "%s" in ct: ct = ct % b
    if " " in b and '"' not in ct: ct = 'multipart/form-data; boundary="%s"' % b if r.random() < 0.7 else ct
    out = b""
    if r.random() < 0.1: out += r.choice([b"preamble" + nl, nl, b"--" + b.encode() + b"x" + nl])
    for _ in range(r.choice([0, 1, 1, 2, 2, 3, 4, 6])):
        name = r.choice(FIELDS)
        disp = r.choice(['form-data; name="%s"', "form-data; name=%s", 'form-data; name="%s"; filename="f.txt"', 'form-data; name="%s"; filename="dir/sub/p.png"',
                         'form-data; name="%s"; filename="C:\\\\x\\\\y.jpg"', 'form-data; name="%s"; filename=""', 'form-data; name="%s"; filename=".."', "form-data; name=\"%s\"; filename*=utf-8''%%C3%%A9.txt",
                         'form-data; name="%s"; filename="a.txt"; filename="b.txt"', 'attachment; name="%s"', 'form-data; name*="%s"', "form-data", 'form-data; name="%s"; filename="\xff.bin"', 'form-data;name="%s";filename="/"'])
        if "%s" in disp: disp = disp % name
        hs = [b"Content-Disposition: " + disp.encode("utf-8", "surrogateescape")] if r.random() < 0.95 else []
        if r.random() < 0.4: hs.append(b"Content-Type: " + r.choice([b"image/png", b"text/plain; charset=utf-8", b"", b"application/octet-stream"]))
        qp = r.random() < 0.1
        if qp: hs.append(b"Content-Transfer-Encoding: " + r.choice([b"quoted-printable", b"Quoted-Printable", b"base64"]))
        if r.random() < 0.03: hs.append(r.choice([b" folded", b"Bad Header: x", b"X-A: \x01", b"NoColon"]))
        r.shuffle(hs)
        data = b"".join(r.choice(DATA) for _ in range(r.randrange(3)))
        if r.random() < 0.02: data = b"y" * r.choice([4095, 4096, 5000, 70000])
        out += b"--" + b.encode() + r.choice([nl, nl, nl, b" " + nl]) + nl.join(hs) + nl + nl + data + nl
    end = r.random()
    if end < 0.85: out += b"--" + b.encode() + b"--" + r.choice([nl, b"", b"  " + nl, b" x"])
    elif end < 0.92: out += b"--" + b.encode() + nl
    if r.random() < 0.05: out += b"epilogue"
    return out, ct

COOKIES = ["a=1; b=2", "sid=abc", 'a="q"', "bad cookie; a=1", "a=1;;b=2", "=x; a=2", "a=x y", "a=caf\xc3\xa9", "b=2, a=3", "a=1; a=2", " sid = s ", "sid=\x7f", "a=\\", "\x0ba=5", "theme=dark; sid=" + "s" * 100, "", ";", "a"]

def body_for(r, params):
    """A JSON body or a form for the parameters that come from the body."""
    fields = [p for p in params if p[2] == "body" or p[0] == "body"]
    upload = any(p[1].startswith("Upload") for p in params)
    if upload and r.random() < 0.85 or fields and r.random() < 0.15:
        return multipart(r, upload)
    if not fields: return None, None
    if r.random() < 0.3:  # a form
        names = ["name", "age", "height", "agree", "tags", "city", "ok", "a", "b"]
        kv = ["%s=%s" % (r.choice(names), r.choice(["ann", "30", "1.75", "on", "true", "", "x", "%41", "a+b", "151", "%zz", "1e3"])) for _ in range(r.randrange(6))]
        return "&".join(kv).encode(), "application/x-www-form-urlencoded"
    if r.random() < 0.25:
        return jvalue(r).encode(), "application/json"
    if fields[0][0] == "body" and fields[0][1] == "Order":
        lines = ", ".join('{"name": %s, "qty": %s, "price": %s}' % (r.choice(['"pen"', '"x"', '""', '"' + "n" * 25 + '"']), r.choice(["1", "2", "0", "100", "1.5"]), r.choice(["1.5", "0", "-1", "2"])) for _ in range(r.randrange(7)))
        extra = r.choice(['', ', "size": {"Large": {"weight": 3}}', ', "size": "Large"', ', "gift": true', ', "when": "2026-05-01"', ', "when": "2026-13-01"', ', "rush": 9007199254740993', ', "notes": {"a": "b"}'])
        return ('{"customer": "c", "lines": [%s]%s}' % (lines, extra)).encode(), "application/json"
    obj = {}
    for name, typ, d in fields:
        if name == "body": return jvalue(r).encode(), "application/json"
        if r.random() < 0.8: obj[name] = jvalue(r) if r.random() < 0.3 else ("[" + ", ".join(str(r.randrange(-5, 50)) for _ in range(r.randrange(6))) + "]" if "[" in typ else str(r.randrange(-10, 10)))
    return ("{" + ", ".join('"%s": %s' % kv for kv in obj.items()) + "}").encode(), "application/json"

def request(r, routes):
    method, path, params = r.choice(routes)
    if r.random() < 0.1: method = r.choice(["GET", "POST", "PUT", "DELETE", "PATCH", "HEAD", "OPTIONS"])
    names = {p[0]: p for p in params}
    def part(m):
        p = names.get(m.group(1))
        v = value(r, p[1] if p else "str")
        return "a" if v == "%00" else v  # refused with 404 since 0.2.7, unlike the reference: tests/security/rules.py
    def qvalue(p):
        global HCOUNT
        if p[0] in ("v", "w") and r.random() < 0.95:
            HCOUNT += 1
            return quote_all(hvalue(r))
        return value(r, p[1])
    url = re.sub(r"\{(\w+)\}", part, path)
    if r.random() < 0.05: url = r.choice(["/", "/nope", url + "/", url + "/x", url.upper(), "//" + url, url.replace("/", "%2F", 1)])
    q = [(p[0], qvalue(p)) for p in params if p[2] not in ("body",) and p[0] != "body" and p[1] not in ("Request",) and not p[1].startswith("Upload") and "{%s}" % p[0] not in path and r.random() < 0.7]
    if r.random() < 0.1: q.append((r.choice(["x", "q", "a;b", "%zz"]), r.choice(WORDS)))
    if q: url += "?" + "&".join("%s=%s" % kv for kv in q)
    headers = ["Host: example"]
    if r.random() < 0.3: headers.append("Authorization: Bearer " + r.choice(["Tok", "", "a b", "XYZ"]))
    if r.random() < 0.2: headers.append("X-A: " + r.choice(["1", "two", ""]))
    if r.random() < 0.06:  # the variants of Connection that net/http reads in two ways
        headers += r.choice([["Connection: a close"], ["Connection: a", "Connection: close"], ["Connection: keep-alive, close"], ["Connection: a keep-alive"],
                             ["Connection: keep-alive"], ["Connection: Close"], ["Connection: closed"], ["Connection: x,close"]])
    for _ in range(r.choice([0, 0, 0, 1, 1, 2])): headers.append("Cookie: " + r.choice(COOKIES))
    body, kind = body_for(r, params)
    if body is None and r.random() < 0.05: body, kind = b"stray", "text/plain"
    chunked = body is not None and r.random() < 0.15
    if kind: headers.append("Content-Type: " + kind)
    if body is not None and not chunked: headers.append("Content-Length: %d" % len(body))
    if chunked: headers.append("Transfer-Encoding: chunked")
    if r.random() < 0.05: headers.append("Expect: 100-continue")
    proto = "HTTP/1.1" if r.random() < 0.95 else "HTTP/1.0"
    raw = ("%s %s %s\r\n%s\r\n\r\n" % (method, url, proto, "\r\n".join(headers))).encode("utf-8", "surrogateescape")
    if body is not None:
        if chunked:
            cut = r.randrange(len(body) + 1)
            raw += b"".join(b"%x\r\n%s\r\n" % (len(c), c) for c in [body[:cut], body[cut:]] if c) + b"0\r\n\r\n"
        else:
            raw += body
    return raw

def broken(r, raw):
    k = r.randrange(10)
    if k == 0: return raw[:r.randrange(len(raw))]
    if k == 1: return re.sub(rb"Content-Length: \d+", b"Content-Length: %d" % r.randrange(0, 40), raw)
    if k == 2: return raw.replace(b"\r\n", b"\n")
    if k == 3: return bytes(r.randrange(256) for _ in range(r.randrange(1, 200)))
    if k == 4: i = r.randrange(len(raw)); return raw[:i] + bytes([r.randrange(256)]) + raw[i + 1:]
    if k == 5: return raw.replace(b"Host: example\r\n", b"Host: example\r\nX-Long: " + b"z" * r.choice([5000, 70000, 1 << 20]) + b"\r\n")
    if k == 6: return raw.replace(b"Host: example\r\n", b"")
    if k == 7: return raw.replace(b" HTTP/1.", b" HTTP/" + r.choice([b"2.", b"1.", b"x.", b"0."]))
    if k == 8: return raw.replace(b"\r\n\r\n", b"\r\nContent-Length: 3\r\nContent-Length: 4\r\n\r\n", 1)
    if r.random() < 0.5: return raw + r.choice([b"\r\n", b"\n", b"\r\n\r\n", b"\r", b" ", b"x"]) + raw  # bytes between two requests
    return raw + raw  # two requests in one go

HAND = [
    [b"GET / HTTP/1.1\r\nHost: a\r\n\r\nGET /nope HTTP/1.1\r\nHost: a\r\n\r\n"],
    [b"GET /nope HTTP/1.0\r\n\r\n"],
    [b"GET /nope HTTP/1.0\r\nConnection: keep-alive\r\n\r\n"],
    [b"HEAD /nope HTTP/1.1\r\nHost: a\r\n\r\n"],
    [b"GET /nope HTTP/1.1\r\nHost: a\r\nConnection: close\r\n\r\nGET / HTTP/1.1\r\nHost: a\r\n\r\n"],
    [b"POST /nope HTTP/1.1\r\nHost: a\r\nContent-Length: 5\r\n\r\nhello"],
    [b"POST /nope HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: gzip\r\n\r\n"],
    [b"POST /nope HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nhello\r\n0\r\n\r\n"],
    [b"POST /nope HTTP/1.1\r\nHost: a\r\nExpect: 100-continue\r\nContent-Length: 2\r\n\r\nhi"],
    [b"POST /nope HTTP/1.1\r\nHost: a\r\nExpect: something\r\n\r\n"],
    [b"GET /nope HTTP/1.1\r\nHost: a\r\nHost: b\r\n\r\n"],
    [b"GET /nope HTTP/1.1\r\nHost: a b\r\n\r\n"],
    [b"GET /nope HTTP/1.1\r\nHost: a\r\nBad Header: x\r\n\r\n"],
    [b"GET /nope HTTP/1.1\r\nHost: a\r\n folded\r\n\r\n"],
    [b"GET /nope HTTP/1.1\r\n Host: a\r\n\r\n"],
    [b"GET /nope HTTP/1.1\r\nHost: a\r\nX: \x01\r\n\r\n"],
    [b"GET /no\x7fpe HTTP/1.1\r\nHost: a\r\n\r\n"],
    [b"GET nope HTTP/1.1\r\nHost: a\r\n\r\n"],
    [b"GET /%zz HTTP/1.1\r\nHost: a\r\n\r\n"],
    [b"G@T /nope HTTP/1.1\r\nHost: a\r\n\r\n"],
    [b"GET /nope HTTP/2.0\r\nHost: a\r\n\r\n"],
    [b"GET /nope HTTP/1.9\r\nHost: a\r\n\r\n"],
    [b"GET /nope\r\nHost: a\r\n\r\n"],
    [b"GET /nope HTTP/1.1\r\nHost: a\r\nContent-Length: -1\r\n\r\n"],
    [b"GET /nope HTTP/1.1\r\nHost: a\r\nContent-Length: 1, 1\r\n\r\nx"],
    [b"GET /nope HTTP/1.1\r\nHost: a\r\nContent-Length: \r\n\r\n"],
    [b"GET /nope HTTP/1.1\r\nHost: a\r\nX-Big: " + b"y" * (1 << 20) + b"\r\n\r\n"],
    [b"GET /" + b"p" * 100000 + b" HTTP/1.1\r\nHost: a\r\n\r\n"],
    [b"\r\nGET /nope HTTP/1.1\r\nHost: a\r\n\r\n"],
    [b"GET /nope HTTP/1.1\r\nHost: a\r\n\r\n" * 20],
    [b"GET /nope HTTP/1.1\r\nHost: a\r\n", b"\r\n"],
    [b""],
    [b"GET /nope HTTP/1.1\r\nHost: a\r\nConnection: a close\r\n\r\nGET /nope HTTP/1.1\r\nHost: a\r\n\r\n"],
    [b"GET /nope HTTP/1.1\r\nHost: a\r\nConnection: a\r\nConnection: close\r\n\r\nGET /nope HTTP/1.1\r\nHost: a\r\n\r\n"],
    [b"GET /nope HTTP/1.0\r\nConnection: a keep-alive\r\n\r\nGET /nope HTTP/1.0\r\n\r\n"],
    [b"POST /nope HTTP/1.1\r\nHost: a\r\nContent-Length: 3\r\n\r\nv=1\r\nGET /nope HTTP/1.1\r\nHost: a\r\n\r\n"],
    [b"PUT /nope HTTP/1.1\r\nHost: a\r\nContent-Length: 3\r\n\r\nv=1\r\nGET /nope HTTP/1.1\r\nHost: a\r\n\r\n"],
    [b"POST /nope HTTP/1.1\r\nHost: a\r\nContent-Length: 2000001\r\n\r\nabc"],
    [b"POST /nope HTTP/1.1\r\nHost: a\r\nContent-Length: 10\r\n\r\nabc"],
    [b"POST /nope HTTP/1.1\r\nHost: a\r\nContent-Length: 2\r\n\r\nabcdefGET /nope HTTP/1.1\r\nHost: a\r\n\r\n"],
    [b"POST /nope HTTP/1.1\r\nHost: a\r\nConnection: a close\r\nContent-Length: 70381\r\n\r\n" + b"a" * 70381],
    [b"POST /nope HTTP/1.1\r\nHost: a\r\nContent-Length: 262143\r\n\r\n" + b"a" * 262143],
    [b"POST /nope HTTP/1.1\r\nHost: a\r\nContent-Length: 262144\r\n\r\n" + b"a" * 262144],
    [b"POST /nope HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\nContent-Length: abc\r\n\r\n5\r\nhello\r\n0\r\n\r\n"],
    [b"POST /nope HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\nContent-Length: \r\n\r\n5\r\nhello\r\n0\r\n\r\n"],
    [b"POST /nope HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: gzip\r\nContent-Length: abc\r\n\r\n"],
    [b"GET /hdr/cl HTTP/1.1\r\nHost: a\r\nConnection: close\r\n\r\n"],
    [b"GET /hdr/date HTTP/1.1\r\nHost: a\r\nConnection: close\r\n\r\n"],
    [b"GET /hdr/close HTTP/1.1\r\nHost: a\r\n\r\n"],
    [b"GET /hdr/te HTTP/1.1\r\nHost: a\r\n\r\n"],
    [b"GET /hdr/emptydate HTTP/1.1\r\nHost: a\r\nConnection: close\r\n\r\n"],
]

ONLY = None

def main():
    soft, hard = resource.getrlimit(resource.RLIMIT_NOFILE)
    resource.setrlimit(resource.RLIMIT_NOFILE, (min(hard, 8192), hard))
    a = sys.argv[1:]
    if not a: sys.exit(__doc__)
    zepto = os.path.abspath(a[0])
    n, seed, services = 50000, 1, []
    global ONLY
    i = 1
    while i < len(a):
        if a[i] == "--random": n = int(a[i + 1]); i += 2
        elif a[i] == "--seed": seed = int(a[i + 1]); i += 2
        elif a[i] == "--only": ONLY = int(a[i + 1]); i += 2  # one case, sent 5 times, the whole request and answers shown
        else: services.append(a[i]); i += 1
    bad = 0
    for svc in services:
        t = reference.temp()
        try:
            bad += one(zepto, svc, t, n, seed)
        finally:
            shutil.rmtree(t, ignore_errors=True)
    print("WEBDIFF OK" if bad == 0 else "WEBDIFF FAILED")
    sys.exit(1 if bad else 0)

def one(zepto, svc, t, n, seed):
    text = open(svc, "rb").read(); new = reference.service(text)
    if new != text:
        svc = os.path.join(t, os.path.basename(svc)); open(svc, "wb").write(new)
    if not build_both(zepto, svc, t):
        print("%s: refused by both with the same text" % svc)
        return 0
    r = random.Random(seed)
    routes = routes_of(open(svc).read())
    cases = [(c, 0.0, False) for c in HAND]
    for _ in range(n):
        raw = request(r, routes)
        k = r.random()
        if k < 0.15: raw = broken(r, raw)
        cases.append(([raw], 0.001 if r.random() < 0.0005 else 0.0, r.random() < 0.003))
    servers = [Server(t + "/ref", t + "/rw"), Server(t + "/nat", t + "/nw")]
    diffs, shown, resets = 0, 0, 0
    if ONLY is not None:
        parts, slow, cut = cases[ONLY]
        print("request %d: %r ... %r (%d bytes), slow %s, cut %s" % (ONLY, b"".join(parts)[:300], b"".join(parts)[-300:], len(b"".join(parts)), slow, cut))
        for _ in range(5):
            for name, s in zip(["reference", "native"], servers):
                print("  %s %r" % (name, norm(exchange(s.port, parts, slow, cut))[:1000]))
        for s in servers: s.stop()
        return 0
    with concurrent.futures.ThreadPoolExecutor(2) as ex:
        for i, (parts, slow, cut) in enumerate(cases):
            try:
                got = list(ex.map(lambda s: norm(exchange(s.port, parts, slow, cut)), servers))
            except OSError as e:
                print("DIFFERENT %s: %r at request %d: %r" % (svc, e, i, parts[0][:300]))
                for name, s in zip(["reference", "native"], servers):
                    if s.p.poll() is not None:
                        s.err.seek(0)
                        print("DIFFERENT %s: the %s server ended (status %s) at request %d: %r\n  stderr: %r" % (svc, name, s.p.returncode, i, parts[0][:300], s.err.read()[-2000:]))
                for s in servers:
                    s.p.kill()
                return diffs + 1
            # 0.2.6 resets a connection that it closes while bytes of the client are unread, native does not: the answers must be the
            # same. If the reset has taken a part of the answer from the client, both are asked again until it is whole.
            for again in range(20):
                if got[0] == got[1] or not got[0].endswith(RESET) or got[1].endswith(RESET): break
                resets += again == 0
                if got[0] == got[1] + RESET and got[1]: got[0] = got[1]
                else: got = [norm(exchange(s.port, parts, slow, cut)) for s in servers]
            if got[0] != got[1]:
                diffs += 1
                if shown < 8:
                    shown += 1
                    print("DIFFERENT %s, request %d: %r\n  reference %r\n  native    %r" % (svc, i, parts[0][:300], got[0][:400], got[1][:400]))
    # 1,000 connections at once, each with a request; the answers as a whole must agree
    def many(port):
        socks = []
        for k in range(1000):
            s = connect(port, 30)
            socks.append(s)
        for k, s in enumerate(socks):
            s.sendall(b"GET /nope%d HTTP/1.1\r\nHost: a\r\nConnection: close\r\n\r\n" % (k % 7))
        outs = []
        for s in socks:
            b, out = True, b""
            while b:
                b = s.recv(1 << 16)
                out += b
            outs.append(norm(out))
            s.close()
        return outs
    got = [many(s.port) for s in servers]
    if got[0] != got[1]:
        diffs += 1
        print("DIFFERENT %s: the answers to 1,000 connections at once" % svc)
    # a request that has only begun when SIGTERM comes: net/http closes it without an answer within 1 s
    partial = []
    for s in servers:
        c = connect(s.port, 15)
        c.sendall(b"GET /nope HTTP/1.1\r\nHost: a\r\nX-Slow: ")
        partial.append(c)
    time.sleep(0.2)
    ends = [s.stop() for s in servers]
    late = []
    for c in partial:
        try:
            c.settimeout(5)
            b, got = True, b""
            while b:
                b = c.recv(65536)
                got += b
        except OSError as e:
            got = b"(%s)" % type(e).__name__.encode()
        late.append(got)
        c.close()
    if late[0] != late[1]:
        diffs += 1
        print("DIFFERENT %s: a request begun before SIGTERM: reference %r, native %r" % (svc, late[0][:200], late[1][:200]))
    if ends[0] != ends[1]:
        diffs += 1
        for name, w, g in zip(["stdout", "stderr", "exit status"], ends[0], ends[1]):
            if w != g and isinstance(w, bytes):
                k = next((j for j, (x, y) in enumerate(zip(w, g)) if x != y), min(len(w), len(g)))
                print("DIFFERENT %s after SIGTERM: %s from byte %d\n  reference %r\n  native    %r" % (svc, name, k, w[max(0, k - 200):k + 300], g[max(0, k - 200):k + 300]))
            elif w != g:
                print("DIFFERENT %s after SIGTERM: %s: reference %r, native %r" % (svc, name, w, g))
    global HCOUNT
    extra = ", %d random values for pages" % HCOUNT if HCOUNT else ""
    HCOUNT = 0
    print("%s: %d requests (%d random, seed %d%s) and 1,000 connections at once: %d differ%s" % (svc, len(cases), n, seed, extra, diffs, ", %d with a reset by 0.2.6" % resets if resets else ""))
    return diffs

if __name__ == "__main__": main()
