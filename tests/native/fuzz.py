"""Random differential test of JSON, files, and dates, CSV, sha256 and quote_url: random input for a
Zepto program that runs every case it reads (fuzz_json.zepto, fuzz_files.zepto, fuzz_misc.zepto),
built through Go and natively; both outputs
must be the same, line by line. In the dev container from the working copy:

    python3 tests/native/fuzz.py ZEPTO json|files|misc [N [SEED]]

N cases (default 20000). The reference is the Go build of build/zepto-next if it exists (see
ref.sh), else of ZEPTO. On a Mac (python3 tests/native/fuzz.py build/zepto json) both programs are
built for macOS in the dev container (bin/dx; ZEPTO is then the Linux compiler) and run on the Mac.
The last line is FUZZ OK or FUZZ FAILED."""
import os, random, shutil, subprocess, sys, tempfile

here = os.path.dirname(os.path.abspath(__file__))

# --- JSON ---

def jstr(r):
    """A JSON string: plain text, escapes of every kind, surrogates whole and half, raw bytes."""
    parts = []
    for _ in range(r.randrange(6)):
        k = r.randrange(14)
        if k == 0: parts.append(r.choice(["\\n", "\\t", "\\\"", "\\\\", "\\/", "\\b", "\\f", "\\r"]))
        elif k == 1: parts.append("\\u%04x" % r.randrange(0x10000))
        elif k == 2: parts.append("\\u%04X\\u%04x" % (r.randrange(0xD800, 0xDC00), r.randrange(0xDC00, 0xE000)))
        elif k == 3: parts.append("\\u%04x" % r.randrange(0xD800, 0xE000))  # half a character
        elif k == 4: parts.append(r.choice(["é", "€", "😀", "\u2028", "\u2029", "\x7f", "\u00a0", "ü"]))
        elif k == 5: parts.append(chr(r.randrange(0x20, 0x7f)))
        elif k == 6: parts.append(r.choice(["\\x", "\\u12", "\\uZZZZ", "\\", "\\u+123"]))  # bad escapes
        else: parts.append("".join(r.choice("abcxyz _-:,{}[]0123") for _ in range(r.randrange(1, 5))))
    return '"' + "".join(parts) + '"'

def jnum(r):
    k = r.randrange(12)
    if k == 0: return str(r.randrange(-10**20, 10**20))
    if k == 1: return r.choice(["9223372036854775807", "-9223372036854775808", "9223372036854775808", "-0", "0", "9007199254740993"])
    if k == 2: return r.choice(["5.0", "1e3", "1E+2", "-1.5e-3", "1e400", "-1e400", "1e-400", "0.1", "2.5e-324", "1.7976931348623157e308"])
    if k == 3: return r.choice(["01", "-", "1.", ".5", "1e", "+1", "1.5e+", "--1", "0x10", "1_000", "00"])  # bad numbers
    if k == 4: return repr(r.uniform(-1e6, 1e6))
    if k == 5: return "%de%d" % (r.randrange(-99, 99), r.randrange(-330, 330))
    return str(r.randrange(-1000, 1000))

KEYS = ["id", "name", "tags", "score", "parts", "next", "Circle", "Pair", "Dot", "Box", "r", "w", "h", "1", "-2", "007", "+3", "x", ""]

def jvalue(r, depth):
    k = r.randrange(10 if depth < 6 else 5)
    if k == 0: return jnum(r)
    if k == 1: return jstr(r)
    if k == 2: return r.choice(["true", "false", "null", "nul", "True", "tru"])
    if k == 3: return jnum(r)
    if k == 4: return '"' + r.choice(KEYS) + '"'
    if k < 7:
        return "[" + sep(r).join(jvalue(r, depth + 1) for _ in range(r.randrange(4))) + "]"
    items = []
    for _ in range(r.randrange(4)):
        key = '"' + r.choice(KEYS) + '"' if r.random() < 0.8 else jstr(r)
        items.append(key + ws(r) + ":" + ws(r) + jvalue(r, depth + 1))
    return "{" + sep(r).join(items) + "}"

def ws(r): return r.choice(["", "", " ", "\n", "\t ", "\r\n  "])
def sep(r): return ws(r) + "," + ws(r)

def shaped(r):
    """A document close to one of the types of fuzz_json.zepto, so that conversions get far."""
    k = r.randrange(8)
    if k == 0: return "[" + ", ".join(jnum(r) for _ in range(r.randrange(5))) + "]"
    if k == 1: return "{" + ", ".join('"%s": %s' % (r.choice(KEYS), jnum(r)) for _ in range(r.randrange(4))) + "}"
    if k == 2:
        rec = ['"id": %s' % jnum(r)]
        for f, v in [("name", jstr), ("tags", lambda r: "[" + ", ".join(jstr(r) for _ in range(2)) + "]"),
                     ("score", jnum), ("parts", lambda r: '{"a": %s}' % jnum(r)), ("next", lambda r: '{"id": 2}')]:
            if r.random() < 0.5: rec.append('"%s": %s' % (f, v(r)))
        r.shuffle(rec)
        if r.random() < 0.2: rec = rec[1:]
        return "{" + ", ".join(rec) + "}"
    if k == 3:
        sh = r.choice(['{"Circle": {"r": %s}}' % jnum(r), '{"Pair": [%s, %s]}' % (jnum(r), jstr(r)), '"Dot"', '{"Dot": 1}',
                       '{"Box": {"w": 1}}', '{"Box": {"h": 2, "w": %s}}' % jnum(r), '"Circle"', '{"Pair": [1]}', '"Square"', '{"Circle": 1, "Dot": 2}'])
        return "[" + sh + "]"
    if k == 4: return "[%s, %s]" % (jnum(r), jstr(r))
    if k == 5: return '{"%s": [true, null, %s]}' % (r.choice(KEYS), r.choice(["false", "1", "null"]))
    if k == 6: return "[" * r.choice([9999, 10000, 10001]) + "]" * r.randrange(2)
    return "[" + ", ".join(jstr(r) for _ in range(r.randrange(4))) + "]"

def mutate(r, b):
    k = r.randrange(6)
    if not b: return b
    i = r.randrange(len(b) + 1)
    if k == 0: return b[:i]
    if k == 1: return b[:i] + bytes([r.randrange(256)]) + b[i:]
    if k == 2: return b[:i] + b[i + 1:]
    if k == 3: return b[:i] + r.choice([b"\xff", b"\xc3", b"\xed\xa0\x80", b"\x00", b"\x1f", b"\xe2\x82"]) + b[i:]
    if k == 4: return ws(r).encode() + b + ws(r).encode() + r.choice([b"", b" x", b"]", b"1"])
    return b

def json_cases(r, n):
    out = []
    for _ in range(n):
        k = r.random()
        if k < 0.15:  # a string for to_json: any bytes
            s = jstr(r)[1:-1].encode() if r.random() < 0.5 else bytes(r.randrange(256) for _ in range(r.randrange(12)))
            out.append("S" + s.hex())
            continue
        doc = (shaped(r) if k < 0.55 else jvalue(r, 0)).encode()
        if r.random() < 0.3: doc = mutate(r, doc)
        out.append("J" + doc.hex())
    return out

# --- files ---

NAMES = ["a", "b.txt", "d", "d/e", "d/e/f.txt", "", ".", "d/..", "a/x", "x\x00y", "é", "n" * 300, "d//e/", "/", "/nonexistent/a", "d/e/../e/g"]

def file_cases(r, n):
    out = []
    for _ in range(n):
        op = r.choice(["w", "a", "r", "l", "m", "rm", "x", "e"])
        path = r.choice(NAMES) if r.random() < 0.8 else "/".join(r.choice(NAMES[:6]) for _ in range(r.randrange(1, 4)))
        k = r.randrange(4)
        data = (bytes(r.randrange(256) for _ in range(r.randrange(20))) if k == 0 else
                "".join(r.choice(["x", "\n", "\r\n", "é", "😀", "\x00", " "]) for _ in range(r.randrange(10))).encode() if k == 1 else
                b"y" * r.randrange(70000) if k == 2 else b"")
        out.append("%s %s %s" % (op, path.encode().hex() or "-", data.hex() or "-"))
    return out

# --- dates, CSV, sha256, quote_url ---

def date_text(r):
    k = r.randrange(6)
    y = r.choice(["%04d" % r.randrange(0, 10000), "0000", "0001", "9999", "+999", "-999", "20 6", "1970"])
    m = "%02d" % r.randrange(1, 13) if r.random() < 0.7 else r.choice(["%02d" % r.randrange(0, 14), "1", "02", "12"])
    d = "%02d" % r.randrange(1, 29) if r.random() < 0.6 else r.choice(["%02d" % r.randrange(0, 33), "29", "28", "31", "5"])
    s = "%s-%s-%s" % (y, m, d)
    if k >= 2: s += "T%02d:%02d" % (r.randrange(26 if r.random() < 0.2 else 24), r.randrange(62 if r.random() < 0.2 else 60))
    if k >= 3: s += ":%02d" % r.randrange(62 if r.random() < 0.2 else 60)
    if k >= 4: s += r.choice(["Z", "ZZ", "", ".5", "x"])
    if k == 5: s = s[:r.randrange(len(s) + 1)]
    return s

def misc_cases(r, n):
    out = []
    for _ in range(n):
        k = r.randrange(6)
        if k == 0: kind, a = "date", date_text(r)
        elif k == 1: kind, a = "add", str(r.choice([r.randrange(-4000001, 4000002), r.randrange(-3000000, 3000000), r.randrange(-1000, 1000)]))
        elif k == 2: kind, a = "iso", str(r.choice([r.randrange(-2**63, 2**63), r.randrange(-10**11, 10**12), r.randrange(0, 2**31), -62135596801, 253402300800]))
        elif k == 3: kind, a = "csv", "".join(r.choice(['a', 'b,', '"', '""', ',', '\n', '\r\n', '\r', '=1+2', '-5', '+x', '@', ' ', '\t', 'é', '\ufeff']) for _ in range(r.randrange(12))).encode().decode("unicode_escape").encode("utf-8", "surrogatepass")
        elif k == 4: kind, a = "sha", bytes(r.randrange(256) for _ in range(r.choice([0, 1, 55, 56, 63, 64, 65, 119, 120, r.randrange(300)])))
        else: kind, a = "url", "".join(r.choice(["a", " ", "+", "%", "&", "=", "é", "~", "-", "_", ".", "/", "?", "#", "\x00"]) for _ in range(r.randrange(10))).encode().decode("unicode_escape").encode("utf-8")
        if isinstance(a, str): a = a.encode()
        out.append("%s %s" % (kind, a.hex()))
    return out

# --- running ---

def find_dx():
    """bin/dx of the night's folder: $ZEPTO_DX, else the nearest bin/dx above this clone, wherever it lies."""
    if os.environ.get("ZEPTO_DX"): return os.environ["ZEPTO_DX"]
    d = here
    while True:
        if os.path.isfile(os.path.join(d, "bin", "dx")) and not os.path.isfile(os.path.join(d, "go.mod")): return os.path.join(d, "bin", "dx")
        if os.path.dirname(d) == d: sys.exit("FUZZ FAILED: no bin/dx above %s; set ZEPTO_DX" % here)
        d = os.path.dirname(d)

def build(cmd, out, env=()):
    if sys.platform == "darwin":  # build in the container, for macOS
        cmd = [find_dx(), "env"] + list(env) + cmd
    p = subprocess.run(cmd + ["-o", out], capture_output=True, text=True, cwd=os.path.dirname(out))
    if p.returncode != 0: sys.exit("FUZZ FAILED: %s\n%s" % (" ".join(cmd), p.stderr))

def run(exe, data, cwd):
    os.makedirs(cwd)
    p = subprocess.run([exe], input=data, capture_output=True, cwd=cwd, timeout=1200)
    return p.stdout.decode("utf-8", "surrogateescape").split("\n"), p.returncode, p.stderr.decode("utf-8", "surrogateescape")

def main():
    a = sys.argv[1:]
    if len(a) < 2 or a[1] not in ("json", "files", "misc"): sys.exit(__doc__)
    zepto = os.path.abspath(a[0])
    n = int(a[2]) if len(a) > 2 else 20000
    seed = int(a[3]) if len(a) > 3 else 1
    ref = os.path.join(os.path.dirname(zepto), "zepto-next")
    if not os.path.exists(ref): ref = zepto
    r = random.Random(seed)
    cases = {"json": json_cases, "files": file_cases, "misc": misc_cases}[a[1]](r, n)
    data = ("\n".join(cases) + "\n").encode()
    prog = os.path.join(here, "fuzz_%s.zepto" % a[1])
    t = tempfile.mkdtemp(dir=os.path.dirname(zepto))
    try:
        build([zepto, "build", "--native", prog], t + "/nat", ["ZEPTO_TARGET=darwin/arm64"])
        build([ref, "build", prog], t + "/ref", ["GOOS=darwin", "GOARCH=arm64"])
        want, got = run(t + "/ref", data, t + "/rw"), run(t + "/nat", data, t + "/nw")
    finally:
        shutil.rmtree(t, ignore_errors=True)
    bad = 0
    if want[1:] != got[1:]:
        print("exit status or stderr: reference %r, native %r" % (want[1:], got[1:]))
        bad += 1
    case = ""
    for i, (w, g) in enumerate(zip(want[0], got[0])):
        if w.startswith("#"): case = w
        if w != g:
            bad += 1
            if bad <= 10:
                k = int(case[1:]) - 1 if case[1:].isdigit() else 0
                print("case %s (input line %r):\n  reference %r\n  native    %r" % (case, cases[k][:300], w[:300], g[:300]))
    if len(want[0]) != len(got[0]):
        print("lines: reference %d, native %d" % (len(want[0]), len(got[0])))
        bad += 1
    print("%s: %d cases (seed %d), %d lines of output, %d differ" % (a[1], n, seed, len(want[0]), bad))
    print("FUZZ OK" if bad == 0 else "FUZZ FAILED")
    sys.exit(1 if bad else 0)

if __name__ == "__main__": main()
