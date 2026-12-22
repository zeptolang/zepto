"""base64_encode and base64_decode against Python's base64: every length from 0 to 300 in both alphabets, and for the decoder
every kind of wrong text and random damage, with the exact message; texts of 100 MB; a service that reads `Authorization:
Basic`. The programs are built the ordinary way and, where there is clang, with --release.

    python3 tests/test_base64.py path/to/zepto [SEED [TIMES]]      TIMES: so many times the random cases, default 1
"""
import base64, hashlib, http.client, os, random, shutil, subprocess, sys, tempfile
from pathlib import Path
from urllib.parse import quote
sys.path.insert(0, str(Path(__file__).resolve().parent / "web"))
from webtest import free_port

zepto, seed, times = os.path.abspath(sys.argv[1]), int((sys.argv + ["1"])[2]), int((sys.argv + ["1", "1"])[3])
r = random.Random(seed)

CASES = r'''
let hex = "0123456789abcdef"

fn unhex(s: str) -> str {
    return bytes([hex.find(s[i]) * 16 + hex.find(s[i + 1]) for i in range(0, len(s), 2)])
}

fn to_hex(s: str) -> str {
    return "".join([hex[b >> 4] + hex[b & 15] for b in s.bytes()])
}

fn big() {
    let t = "0123456789abcdefg" * 6000000
    for url in [false, true] {
        let e = base64_encode(t, url=url)
        print(len(e), sha256(e), base64_decode(e, url=url) == t)
        try { print(len(base64_decode(e + "\n", url=url))) } catch why { print(why) }
        try { print(len(base64_decode(e[:99999999] + "." + e[100000000:], url=url))) } catch why { print(why) }
    }
}

fn main() {
    if len(args()) > 0 { big(); return }
    for line in read_lines() {
        let how, url, given = line.split(" ")
        let s = unhex(given)
        try {
            if how == "e" {
                print(to_hex(if url == "u" { base64_encode(s, url=true) } else { base64_encode(s) }))
            } else {
                print(to_hex(if url == "u" { base64_decode(s, url=true) } else { base64_decode(s) }))
            }
        } catch why {
            print("!", to_hex(why))
        }
    }
}
'''

SERVICE = r'''
let users = {"ann": sha256("s3cret:with:colons"), "Jürgen": sha256("пароль")}

fn basic(req: Request) -> str {
    let h = req.header("Authorization") ?? ""
    if not h.startswith("Basic ") { fail(401, "log in first") }
    let pair = ""
    try { pair = base64_decode(h[6:]) } catch e { fail(400, e) }
    let name, _, password = pair.partition(":")
    if users.get(name) != sha256(password) { fail(401, "wrong name or password") }
    return name
}

route GET "/health" () -> str { return "ok" }

route GET "/me" (name: str = basic) -> str { return name }

route GET "/claims" (token: str) -> str { return base64_decode(token.split(".")[1], url=true) }

fn main() { serve(port=int(args()[0]), data=args()[1]) }
'''

def encode(b, url):
    return base64.urlsafe_b64encode(b).rstrip(b"=") if url else base64.b64encode(b)

LETTERS = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789"

def show(byte):
    c = chr(byte)
    if c in "\n\t\r\\": return {"\n": r"'\n'", "\t": r"'\t'", "\r": r"'\r'", "\\": r"'\\'"}[c]
    if c == "'": return "\"'\""
    return f"'{c}'" if 32 <= byte < 127 else f"'\\x{byte:02x}'"

def decode(t, url):
    """The bytes, or the message as a str: read from left to right, the first place at which t cannot be right any more."""
    fail = lambda i, what: f"base64_decode: {show(t[i])} at position {i} {what}" + (": take out white space first" if t[i] in b" \t\n\v\f\r" else "")
    ours, other = (b"-_", b"+/") if url else (b"+/", b"-_")
    i = 0
    while i < len(t) and t[i] in LETTERS + ours: i += 1
    ends = i                                                     # the padding begins here
    if i < len(t) and t[i] in other: return fail(i, "is not in the alphabet of URLs: leave out url=true" if url else "is not in the standard alphabet: use url=true")
    if i < len(t) and t[i] != ord("="): return fail(i, "is not Base64")
    if i < len(t) and i % 4 < 2: return fail(i, "is misplaced")
    if ends % 4 == 1: return f"base64_decode: the text ends too early, at position {ends}"
    value = base64.b64decode(t[:ends].translate(bytes.maketrans(b"-_", b"+/")) + b"=" * (-ends % 4), validate=True)
    if encode(value, url).rstrip(b"=") != t[:ends]: return fail(ends - 1, "has bits set that belong to no byte")
    while i < len(t) and i % 4 and t[i] == ord("="): i += 1
    if i < len(t): return fail(i, "stands behind the padding")
    if i % 4 and not (url and i == ends): return f"base64_decode: padding is missing at position {i}" + ("" if url or i > ends else " (only with url=true it may be left out)")
    return value

def damaged(t):
    """t with one to three changes"""
    t = bytearray(t)
    for _ in range(r.choice((1, 1, 1, 2, 3))):
        i, c = r.randrange(len(t) + 1), r.choice((r.randrange(256), r.choice(b"=+/-_ \n\r\tAz9.~\0\xff"), r.choice(LETTERS)))
        k = r.randrange(5)
        if k == 0: t[i:i + 1] = bytes([c])
        elif k == 1: t[i:i] = bytes([c])
        elif k == 2: del t[i:i + r.randrange(1, 4)]
        elif k == 3: t[i:] = b""
        else: t += r.choice((b"=", b"==", b"===", b"\n", b"\r\n", b" ", b"A", bytes([c])))
    return bytes(t)

cases = []
def add(how, url, s): cases.append((how, url, s))
def both(b):
    for url in (False, True):
        add("e", url, b)
        t = encode(b, url)
        add("d", url, t)
        add("d", not url, t)
        add("d", url, t + b"=" * (-len(t) % 4))
        add("d", url, t.rstrip(b"="))

for b in (b"", b"f", b"fo", b"foo", b"foob", b"fooba", b"foobar"): both(b) # RFC 4648, section 10
for n in range(301):
    for b in [r.randbytes(n) for _ in range(2 * times)] + [bytes([r.choice((0, 255, 251, 63, 62))]) * n]: both(b)
for c in range(256):                                              # every byte at every place of a group, in short and long texts
    for i in (0, 1, 2, 3, 5, 63, 64, 100, 127, 128, 130, 131):
        t = bytearray(encode(b"\0" * (3 if i < 4 else 99), False)); t[i] = c
        add("d", False, bytes(t)); add("d", True, bytes(t))
for n in range(7):                                                # every text of up to 6 of these characters is too many: of up to 4, and samples
    for _ in range(1 if n == 0 else 700 * times): add("d", r.random() < 0.5, bytes(r.choice(b"AQgw/_-+==\n") for _ in range(n)))
for _ in range(8000 * times):
    url = r.random() < 0.5
    add("d", url, damaged(encode(r.randbytes(r.choice((1, 2, 3, 4, 5, 10, 47, 48, 49, 96, 100, r.randrange(300)))), url)))

d, bad = Path(tempfile.mkdtemp()), 0
def fail(what):
    global bad
    bad += 1
    if bad <= 10: print("FAIL", what)

def try_cases(exe, name):
    given = "".join(f"{how} {'u' if url else 's'} {s.hex()}\n" for how, url, s in cases)
    p = subprocess.run([exe], input=given, capture_output=True, text=True)
    got = p.stdout.split("\n")
    if p.returncode or len(got) != len(cases) + 1: return fail(f"{name}: exit {p.returncode}, {len(got) - 1} answers for {len(cases)} cases, {p.stderr[-300:]}")
    refused = 0
    for (how, url, s), g in zip(cases, got):
        want = encode(s, url) if how == "e" else decode(s, url)
        if isinstance(want, str): refused += 1; want = "! " + want.encode().hex()
        else: want = want.hex()
        if g != want:
            text = lambda x: bytes.fromhex(x[2:]).decode() if x[:2] == "! " else bytes.fromhex(x)
            fail(f"{name}: {'encode' if how == 'e' else 'decode'}({s!r}, url={url}) gives {text(g)!r} instead of {text(want)!r}")
    print(f"{name}: {len(cases)} cases, {refused} of them refused")

def try_big(exe, name):
    p = subprocess.run([exe, "big"], capture_output=True, text=True)
    t, want = b"0123456789abcdefg" * 6000000, ""
    for url in (False, True):
        e = encode(t, url)
        want += f"{len(e)} {hashlib.sha256(e).hexdigest()} true\nbase64_decode: '\\n' at position {len(e)} is not Base64: take out white space first\n"
        want += "base64_decode: '.' at position 99999999 is not Base64\n"
    if (p.returncode, p.stdout) != (0, want): fail(f"{name}: 102 MB: exit {p.returncode}, {p.stdout!r} instead of {want!r}, {p.stderr[-300:]}")

def try_service(exe, name):
    port, data = free_port(), d / ("data-" + name)
    with open(d / "log", "wb") as log: p = subprocess.Popen([exe, str(port), str(data)], stdout=log, stderr=log)
    def ask(path, head={}):
        for wait in range(200):
            try:
                c = http.client.HTTPConnection("127.0.0.1", port, timeout=10); c.request("GET", path, headers=head)
                a = c.getresponse(); return a.status, a.read().decode()
            except ConnectionRefusedError:
                if p.poll() is not None: break
                subprocess.run(["sleep", "0.05"])
        return 0, "no answer"
    basic = lambda b: ask("/me", {"Authorization": "Basic " + base64.b64encode(b).decode()})
    raw = lambda t: ask("/me", {"Authorization": "Basic " + t})
    error = lambda e: '{"error": "base64_decode: %s"}' % e
    try:
        for got, want in (
            (basic(b"ann:s3cret:with:colons"), (200, "ann")), (basic("Jürgen:пароль".encode()), (200, "Jürgen")),
            (basic(b"ann:wrong"), (401, None)), (basic(b"\xff\0\xfe"), (401, None)), (ask("/me"), (401, None)), (raw(""), (401, None)),
            (raw("YW5uOng"), (400, error("padding is missing at position 7 (only with url=true it may be left out)"))),
            (raw("YW5u%Ong="), (400, error("'%' at position 4 is not Base64"))), (raw("="), (400, error("'=' at position 0 is misplaced"))),
            (raw("A" * 5001), (400, error("the text ends too early, at position 5001"))),
            (ask("/claims?token=e30.eyJzdWIiOiJhPz8-In0.x"), (200, '{"sub":"a??>"}')),
            (ask("/claims?token=" + quote("e30.eyJzdWIiOiJhPz8+In0.x")), (500, None)),      # nobody catches it: an error of the program
            (ask("/health"), (200, "ok"))):
            if got[0] != want[0] or want[1] not in (None, got[1]): fail(f"{name}: a service answers {got}, not {want}")
        if p.poll() is not None: fail(f"{name}: the service has ended: {(d / 'log').read_text()[-300:]}")
    finally:
        p.terminate(); p.wait()

try:
    for name, text in (("cases", CASES), ("service", SERVICE)): (d / f"{name}.zepto").write_text(text)
    ways = [("ordinary", [])]
    if shutil.which("clang") and (sys.platform == "darwin" or shutil.which("ld.lld")): ways.append(("release", ["--release"]))
    else: print("left out: --release, there is no clang here")
    for way, flags in ways:
        for name in ("cases", "service"):
            p = subprocess.run([zepto, "build", *flags, d / f"{name}.zepto", "-o", d / f"{name}-{way}"], capture_output=True, text=True)
            if p.returncode: sys.exit(f"FAIL {way}: {name} does not compile: {p.stdout}{p.stderr}")
        try_cases(d / f"cases-{way}", way)
        try_big(d / f"cases-{way}", way)
        try_service(d / f"service-{way}", way)
finally:
    shutil.rmtree(d)
sys.exit(f"base64: {bad} FAILED" if bad else 0)
