"""The checks of run_journal.sh:  test_journal.py FOLDER [seeds] [lines] [damaged], with ref, refm and harness in FOLDER."""
import atexit, fcntl, http.client, json, os, random, re, resource, shutil, signal, socket, subprocess, sys, tempfile, threading, time

T = os.path.abspath(sys.argv[1])
SEEDS, LINES, DAMAGED = (int(x) for x in (sys.argv[2:] + ["4", "400", "150"][len(sys.argv) - 2:]))
BOX = tempfile.mkdtemp(prefix="journal-")
FLAG = os.path.join(BOX, "fsync-fails")
ENV = dict(os.environ, ZEPTO_TEST_FSYNC=FLAG)
WORKERS = os.environ.get("ZEPTO_WORKERS", "0") != "0"  # the server has a journal process
bad = []
counts = {}
started = []


@atexit.register
def clean(): # also when a check stops in the middle
    for p in started:
        if p.poll() is None: p.kill()
    shutil.rmtree(BOX, ignore_errors=True)


def count(what, n=1): counts[what] = counts.get(what, 0) + n


def check(ok, what, *more):
    count("checks")
    if not ok:
        bad.append(what)
        more = [repr(m) for m in more]; at = 0
        if len(more) > 1: # the last two are what differs
            at = next((i for i, (x, y) in enumerate(zip(more[-2], more[-1])) if x != y), 0)
        print("DIFFERS:", what, *(m[max(0, at - 250):at + 400] for m in more), sep="\n    ", flush=True)
        if len(bad) > 12: finish()
    return ok


def finish():
    print(", ".join(f"{v} {k}" for k, v in counts.items()))
    print("JOURNAL OK" if not bad else f"JOURNAL FAILED: {len(bad)} differences")
    sys.exit(1 if bad else 0)


class Build:
    """A running program on a folder. start gives None, or (exit code, stderr) if it has ended."""
    def __init__(self, d, jail=None, env=ENV): self.d, self.p, self.env = d, None, env; self.jail = [f"{T}/harness", "jail", str(jail)] if jail else []

    def spawn(self, cmd, **kw):
        self.err = tempfile.TemporaryFile(dir=BOX)
        self.p = subprocess.Popen(self.jail + cmd, stderr=self.err, env=self.env, cwd=BOX, **kw); started.append(self.p)

    def stderr(self): self.err.seek(0); return self.err.read().decode("utf-8", "replace")

    def ended(self): code = self.p.wait(); p, self.p = self.p, None; return code, self.stderr()

    def kill(self):
        if self.p: self.p.kill(); self.p.wait(); self.p = None

    def limit(self, n): resource.prlimit(self.p.pid, resource.RLIMIT_FSIZE, (n, resource.RLIM_INFINITY))


class Go(Build):
    name = "Go"

    def start(self, program="ref"):
        with socket.socket() as k: k.bind(("127.0.0.1", 0)); self.port = k.getsockname()[1]
        self.spawn([f"{T}/{program}", str(self.port), self.d], stdout=subprocess.DEVNULL, stdin=subprocess.DEVNULL)
        while True:
            try: socket.create_connection(("127.0.0.1", self.port), timeout=5).close(); break
            except OSError:
                if self.p.poll() is not None: return self.ended()
                time.sleep(0.003)
        self.c = http.client.HTTPConnection("127.0.0.1", self.port, timeout=60)

    def run(self, line):
        self.c.request("POST", "/run", line); r = self.c.getresponse(); body = r.read()
        return r.status, body if r.status == 200 else json.loads(body)["error"].encode()

    def stop(self): self.c.close(); self.p.terminate(); return self.ended()


class Native(Build):
    name = "native"
    arena = False
    trace = None

    def start(self, program="ref"):
        self.spawn(([f"{T}/trace", self.trace] if self.trace else []) + [f"{T}/harness", self.d] + ["arena"] * self.arena, stdin=subprocess.PIPE, stdout=subprocess.PIPE)
        if self.answer() != (0, b"ready"): self.p.stdin.close(); return self.ended()

    def answer(self):
        head = self.p.stdout.readline().split()
        if len(head) != 2: return None
        return int(head[0]), self.p.stdout.read(int(head[1]))

    def send(self, line): self.p.stdin.write(line + b"\n"); self.p.stdin.flush()

    def run(self, line): self.send(line); return self.answer()

    def stop(self):
        self.send(b"@close"); self.p.stdin.close(); e = self.ended()
        if self.arena: count("turns whose memory was wiped", int(e[1].split("wiped ")[-1]))
        return e


def folder(name="d"): d = os.path.join(BOX, name); shutil.rmtree(d, ignore_errors=True); return d


def data(d):
    with open(os.path.join(d, "tables.jsonl"), "rb") as f: return f.read()


def put(d, b):
    shutil.rmtree(d, ignore_errors=True); os.makedirs(d)
    with open(os.path.join(d, "tables.jsonl"), "wb") as f: f.write(b)


EPOCH = re.compile(rb'^\["zepto-data", 2, \{"file": "([0-9a-f]{16})"')


def same_file(b): return EPOCH.sub(b'EPOCH', b, count=1)


def epoch(b): m = EPOCH.match(b); return m and m[1]


def rows_of(dump):
    text, at, lists = dump.decode(), 0, []
    for _ in range(3): l, at = json.JSONDecoder().raw_decode(text, at); lists.append(l)
    return lists


# --- random operations ---

DUMP = b'[{"k": "dump"}]'
NASTY = ["", "a", '"', "\\", "/", "\n", "\r", "\t", "\b", "\f", "\0", "\x01\x1f", "\x7f", "\u0080", "\u2028", "\u2029", "\u2027", "é", "漢字", "😀", "\ufffd",
         "</script>&'", "\u00a0", "\ufeff", "x y", "null", "x" * 70]
INTS = [0, 1, -1, 7, 2**31, -2**31, 2**53 + 1, 2**63 - 1, -2**63]
FLOATS = ["0.0", "-0.0", "1", "1.5", "0.1", "1e21", "1e20", "1e-7", "1e16", "123456789012345680.0", "5e-324", "1.7976931348623157e308", "-2.5e-5", "3.0e0"]


class Raw(str): pass


class Script:
    def __init__(self, r): self.r, self.live = r, {"All": [], "Key": [], "Ref": []}; self.calm = False # calm: few new rows

    def text(self): r = self.r; return "".join(r.choice(NASTY) for _ in range(r.choice([0, 1, 1, 2, 5])))
    def int(self): r = self.r; return r.choice(INTS) if r.random() < .5 else r.randint(-99, 99)
    def big(self): r = self.r; return r.choice([self.int(), r.randint(-10**r.choice([5, 30, 200]), 10**40)])
    def float(self): r = self.r; return Raw(r.choice(FLOATS)) if r.random() < .6 else r.random() * 10**r.randint(-30, 30)
    def list(self, f, n=4): return [f() for _ in range(self.r.randint(0, n))]
    def map(self, k, f): return {k(): f() for _ in range(self.r.randint(0, 4))}
    def opt(self, f): return None if self.r.random() < .4 else f()
    def addr(self): return {"city": self.text(), "zip": self.r.randint(0, 99999), "tags": self.list(self.text, 2)}

    def shape(self):
        return self.r.choice([lambda: "Dot", lambda: {"Circle": {"r": self.float()}}, lambda: {"Pair": [self.int(), self.int()]},
                              lambda: {"At": {"a": self.addr(), "note": self.opt(self.text)}}])()

    def json(self, deep=3):
        f = [lambda: None, lambda: True, lambda: False, self.int, self.float, self.text]
        if deep: f += [lambda: self.list(lambda: self.json(deep - 1)), lambda: self.map(self.text, lambda: self.json(deep - 1))] * 2
        return self.r.choice(f)()

    def column(self, c):
        flip = lambda: self.r.random() < .5
        return {"i": self.int, "f": self.float, "g": self.big, "b": flip, "s": self.text, "li": lambda: self.list(self.int), "ls": lambda: self.list(self.text),
                "lb": lambda: self.list(flip), "lf": lambda: self.list(self.float), "si": lambda: self.list(self.int, 6), "ss": lambda: self.list(self.text, 6),
                "ms": lambda: self.map(self.text, self.float), "mi": lambda: self.map(lambda: str(self.int()), lambda: self.list(self.text)),
                "tu": lambda: [self.int(), self.text()], "to": lambda: self.opt(lambda: [self.float(), flip()]), "oi": lambda: self.opt(self.int),
                "os": lambda: self.opt(self.text), "ol": lambda: self.opt(lambda: self.list(self.big)), "ad": self.addr, "oa": lambda: self.opt(self.addr),
                "la": lambda: self.list(self.addr, 2), "sh": self.shape, "oh": lambda: self.opt(self.shape), "side": lambda: self.r.choice(["Left", "Right"]),
                "j": self.json, "mj": lambda: self.map(self.text, self.json)}[c]()

    COLS = "i f g b s li ls lb lf si ss ms mi tu to oi os ol ad oa la sh oh side j mj".split()

    def id(self, t): l, r = self.live[t], self.r; return r.randint(0, 99) if r.random() < .05 or not l else r.choice(l[-20:])
    def look(self, text): self.live = {t: [x["id"] for x in l] for t, l in zip(self.live, rows_of(text))}

    def op(self):
        r = self.r
        k = r.choice(["all"] * 2 + ["set"] * 6 + ["app", "appi", "put", "city"] + ["key"] * 4 + ["name", "n", "f", "ref", "ref", "ref", "up", "note"] + ["del"] * 3 + ["nan"] * (r.random() < .2))
        if self.calm and k in ("all", "key", "ref") and r.random() < .9: k = r.choice(["set", "name", "note", "del"])
        o = {"k": k}
        if k == "all": o["v"] = {c: self.column(c) for c in self.COLS if r.random() < .5}
        if k == "set": c = r.choice(self.COLS); o.update(id=self.id("All"), t=c, v={c: self.column(c)})
        if k in ("app", "appi", "put", "city"): o.update(id=self.id("All"), s=self.text(), n=self.int())
        if k == "key": o.update(s=r.choice("abcdefgh") + str(r.randint(0, 99)) + self.text(), n=r.randint(0, 10 if r.random() < .1 else 9), x=r.choice(["a", "b", "漢", "é\n", "\"x", "long", ""]))
        if k == "name": o.update(id=self.id("Key"), s=r.choice("abcdefgh") + str(r.randint(0, 99)))
        if k == "n": o.update(id=self.id("Key"), n=r.randint(-1, 10))
        if k == "f": o.update(id=self.id("Key"), v={"f": self.float()})
        if k == "nan": o.update(id=self.id("Key"))
        if k == "ref": o.update(id=self.id("Key"), up=self.opt(lambda: self.id("Ref")), s=self.text())
        if k == "up": o.update(id=self.id("Ref"), up=self.opt(lambda: self.id("Ref")))
        if k == "note": o.update(id=self.id("Ref"), s=self.text() + ("\ue000" if r.random() < .1 else ""))
        if k == "del": t = r.choice(["All", "Key", "Ref"]); o.update(t=t, id=self.id(t))
        if r.random() < .9: o["try_"] = True
        return o

    def line(self):
        ops = [self.op() for _ in range(self.r.randint(1, 4))]
        if self.r.random() < .1: ops.append({"k": "fail"})
        elif self.r.random() < .2: ops.append({"k": "dump"})
        return self.bytes(ops)

    def bytes(self, ops):
        raw = []
        def mark(x):
            if isinstance(x, Raw): raw.append(x); return f"<<{len(raw) - 1}>>"
            if isinstance(x, list): return [mark(y) for y in x]
            if isinstance(x, dict): return {k: mark(v) for k, v in x.items()}
            return x
        s = json.dumps(mark(ops), ensure_ascii=self.r.random() < .5)
        s = re.sub(r'"<<(\d+)>>"', lambda m: raw[int(m[1])], s)
        return s.replace("\\ue000", "\ue000").encode().replace("\ue000".encode(), b"\xff")


# --- the parts ---

def log(b): return [l.replace(b.d, "DIR") for l in b.stderr().splitlines() if "cannot store" in l]


def scripts(seed, arena):
    """The same lines to both; restarts, kills, half lines, folders that change hands, and fsyncs that fail."""
    r = random.Random(seed); s = Script(r)
    g, n = Go(folder("go")), Native(folder("native")); n.arena = arena
    name = f"seed {seed}{' with arenas' if arena else ''}"
    s.calm = r.random() < .6
    if s.calm: # a file that is nearly mostly history
        check(g.start() is None and g.stop(), f"{name}: a new folder")
        b = data(g.d) + b'[["Key", {"id": 1, "name": "a", "n": 1, "x": "b", "f": 0.5}]]\n' * r.randint(960, 1010)
        put(g.d, b); put(n.d, b)
    def start():
        if os.path.exists(FLAG): os.remove(FLAG) # native refuses to start on a disk without fsync: see disk()
        a, b = g.start(), n.start()
        if not check(a is None and b is None, f"{name}: both start", a, b): finish()
        x, y = g.run(DUMP), n.run(DUMP)
        check(x == y, f"{name}: the rows after a start", x, y); s.look(y[1])
    def compare(where):
        a, b = same_file(data(g.d)), same_file(data(n.d))
        if a != b:
            i = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
            check(False, f"{name}: the files after {where}", a[max(0, i - 200):i + 100], b[max(0, i - 200):i + 100]); finish()
        count("files compared")
    start(); compare("the start"); last = epoch(data(n.d)), len(data(n.d))
    logs = []
    for i in range(LINES):
        if r.random() < .02: open(FLAG, "w").close()
        elif r.random() < .2 and os.path.exists(FLAG): os.remove(FLAG)
        if i % 4 == 0: s.look(n.run(DUMP)[1])
        line = s.line()
        a, b = g.run(line), n.run(line)
        count("transactions"); count(f"answers {a[0]}")
        if not check(a == b, f"{name}: the answer to line {i}", line, a, b): finish()
        compare(f"line {i}")
        now = epoch(data(n.d)), len(data(n.d))
        if now[1] < last[1] - 50000: check(now[0] != last[0], f"{name}: another epoch at line {i}"); count("files written anew while running")
        last = now
        if r.random() < .03:
            if r.random() < .5: ends = (g.stop(), n.stop()); count("stops"); check((ends[0][0], ends[1][0]) == (0, 0), f"{name}: the end", ends)
            else: g.kill(); n.kill(); count("kills")
            a, b = log(g), log(n)
            check(a == b, f"{name}: what is logged about the disk", a, b)
            if r.random() < .4: # the last line was not written completely
                half = [b'[["Key", {"id": 500, "name": "half"', b'[["Key", 5', b"\n[", b'[["Ref", 1]]'][r.randrange(4)]
                for d in (g.d, n.d):
                    with open(d + "/tables.jsonl", "ab") as f: f.write(half)
            if r.random() < .5: g.d, n.d = n.d, g.d; count("folders exchanged")
            start(); compare(f"a restart at line {i}"); last = epoch(data(n.d)), len(data(n.d))
    if os.path.exists(FLAG): os.remove(FLAG)
    g.stop(); n.stop()


def outcome(b, raw, program="ref"):
    """What a build makes of a file: how it ends, or its rows; and the file afterwards."""
    d = folder("d"); put(d, raw); b.d = d
    e = b.start(program)
    if e is None: rows = b.run(DUMP); more = b.run(b'[{"k": "key", "s": "new", "n": 0, "x": "new", "try_": true}, {"k": "appi", "id": 1, "n": 5, "try_": true}, {"k": "dump"}]'); b.kill(); e = ("starts", rows, more)
    when = lambda s: re.sub(r"\.before-\d+", ".before-T", s) # the seconds of the clock are in the name of the old file
    return e, when(b.stderr()), same_file(data(d)), [when(f) for f in sorted(os.listdir(d))]


CHANGE = "native: changing stored tables is not supported yet\n"


def compare_file(what, raw, program="ref", env=ENV):
    a, b = outcome(Go(None, env=env), raw, program), outcome(Native(None, env=env), raw)
    count("odd files")
    if b[0] == (4, CHANGE):
        ok = a[0][0] == "starts" or "is damaged" not in a[1] and "newer Zepto" not in a[1] and a[0][0] == 1
        check(ok and b[2] == same_file(raw), f"{what}: left for a change of tables", raw[-300:], a, b); count("of them for schema.c")
    else: check(a == b, f"{what}: both builds on the same file", raw[-300:], a, b); count("of them refused", a[0][0] != "starts")
    return a, b


def base_file():
    g = Go(folder("base")); g.start(); s = Script(random.Random(5))
    g.run(b'[{"k": "key", "s": "ann", "n": 1, "x": "a"}, {"k": "key", "s": "bob", "n": 2, "x": "b"}]')
    g.run(b'[{"k": "ref", "id": 1}, {"k": "ref", "id": 2, "up": 1, "s": "\\u2028\\"q\\""}]')
    g.run(s.bytes([{"k": "all", "v": {c: s.column(c) for c in s.COLS}}]))
    g.run(b'[{"k": "key", "s": "cid", "n": 1, "x": "c"}, {"k": "note", "id": 1, "s": "n"}]'); g.run(b'[{"k": "del", "t": "Key", "id": 3}]')
    g.run(b'[{"k": "all"}]')
    g.stop(); return data(g.d)


HISTORY = b'[["Key", {"id": 1, "name": "ann", "n": 1, "x": "a", "f": 0.5}]]\n'
KEY = b'[["Key", {"id": %d, "name": "%s", "n": %d, "x": "%s", "f": 1.5}]]\n'


def damaged(b):
    ls = b.splitlines(True); head = ls[0]; body = b"".join(ls[1:])
    key = KEY % (9, b"zed", 3, b"z")
    def h(old, new): assert old in head, old; return head.replace(old, new, 1) + body
    cases = {
        "nothing wrong": b, "blank lines": head + b"\n \t\n" + body + "\u00a0\u2028\n".encode() + b"\r\n", "line ends of Windows": b.replace(b"\n", b"\r\n"),
        "an empty transaction": b + b"[]\n[ ]\n", "spaces": b + b' [ [ "Key" , { "id" : 9 , "name" : "z" , "n" : 1 , "x" : "q" , "f" : 1 } ] , [ "Key" , 1000 ] ] \n',
        "no end of the header": head[:-1], "an empty file": b"", "only a line end": b"\n", "no header": body, "half a header": head[:80] + b"\n" + body,
        "junk after the header": head[:-1] + b" x\n" + body, "a second header": b + head, "a second header after a blank line": b"\n" + b,
        "a newer format": h(b"2, {", b"3, {"), "a much newer format": h(b"2, {", b"99999999999999999999, {"), "format 1": h(b"2, {", b"1, {"), "format 2.0": h(b"2, {", b"2.0, {"),
        "format -2": h(b"2, {", b"-2, {"), "another name": h(b"zepto-data", b"zepto-date"), "two in the header": b'["zepto-data", 2]\n' + body, "one in the header": b'["zepto-data"]\n' + body,
        "a list in the header": b'["zepto-data", 2, []]\n' + body, "no file in the header": h(b'"file"', b'"fil"'), "no tables": h(b'"tables"', b'"table"'), "no types": h(b'"types"', b'"typ"'),
        "no migrated": h(b'"migrated"', b'"migrate"'), "file is a number": b'["zepto-data", 2, {"file": 5, "tables": {}, "types": {}, "migrated": []}]\n',
        "tables is a list": b'["zepto-data", 2, {"file": "a", "tables": [1], "types": {}, "migrated": []}]\n', "tables is a text": b'["zepto-data", 2, {"file": "a", "tables": "T", "types": {}, "migrated": []}]\n' + body,
        "an empty column": h(b'["id", "int"]', b'[]'), "a column without a type": h(b'["id", "int"]', b'["id"]'), "a column of numbers": h(b'["id", "int"]', b'[1, 2]'),
        "types is a list": b'["zepto-data", 2, {"file": "a", "tables": {}, "types": ["x"], "migrated": []}]\n', "a type is a number": b'["zepto-data", 2, {"file": "a", "tables": {}, "types": {"x": 1}, "migrated": []}]\n',
        "migrated of numbers": h(b'"migrated": []', b'"migrated": [1]'), "migrated of short lists": h(b'"migrated": []', b'"migrated": [["a"]]'), "a migrate of another program": h(b'"migrated": []', b'"migrated": [["gone", "0"]]'),
        "a migrate without a name": h(b'"migrated": []', b'"migrated": ["0"]'), "another type of the same length": h(b'["n", "int"]', b'["n", "big"]'), "another type": h(b'["f", "float"]', b'["f", "int"]'), "a type twice": h(b'"types": {', b'"types": {"Side": "x", '),
        "types in another order": h(b'"types": {', b'"types": {"Side": "enum{Left, Right}", '), "the epoch is any text": re.sub(rb'"file": "\w+"', lambda m: b'"file": "x\\u00e9"', head) + body, "spaces in the header": h(b'"tables"', b'  "tables"'),
        "unique is gone": h(b', "unique"]', b']'), "unique is another word": h(b'"unique"', b'0'), "an unknown table": b + b'[["Nope", 1]]\n', "an unknown table, then damage": b + b'[["Nope", {"id": 1}]]\n[x\n',
        "an unknown table and another schema": h(b'["f", "float"]', b'["f", "int"]') + b'[["Nope", 1]]\n', "damage and another schema": h(b'["f", "float"]', b'["f", "int"]') + b'[["Nope", 1]]\nx\n',
        "no list": b + b"5\n", "a list of numbers": b + b"[5]\n", "a name alone": b + b'[["Key"]]\n', "a number as the name": b + b"[[1, 2]]\n", "a text as the row": b + b'[["Key", "x"]]\n', "a list as the row": b + b'[["Key", [1]]]\n', "a list with an id as the row": b + b'[["Key", [{"id": 1}]]]\n', "a row without id": b + b'[["Key", {"name": "x"}]]\n',
        "an id of text": b + b'[["Key", {"id": "1"}]]\n', "an id of null": b + b'[["Key", null]]\n', "a float id": b + b'[["Key", 1.0]]\n', "a float id in a row": b + key.replace(b'"id": 9', b'"id": 9.0'), "an exp id": b + b'[["Key", 1e3]]\n',
        "a huge id": b + b'[["Key", 9999999999999999999]]\n', "a huge id in a row": b + b'[["Key", {"id": 9999999999999999999}]]\n',
        "id 2^63": b + b'[["Key", 9223372036854775808]]\n', "id 2^63 in a row": b + KEY % (2**63, b"zed", 3, b"z"),
        "id -2^63-1": b + b'[["Key", -9223372036854775809]]\n', "id -2^63-1 in a row": b + KEY % (-2**63 - 1, b"zed", 3, b"z"),
        "three in a change": b + b'[["Key", 1, 2]]\n', "no comma": b + b'[["Key", 1] ["Key", 2]]\n', "a comma at the end": b + b'[["Key", 1],]\n', "not closed": b + b'[["Key", 1]\n', "text after the end": b + b'[["Key", 1]] x\n',
        "a bad number": b + b'[["Key", 01]]\n', "a bad word": b + b'[["Key", nul]]\n', "a bad escape": b + b'[["Key", {"id": 1, "name": "\\x"}]]\n', "half a character": b + b'[["Key", {"id": 1, "name": "\\ud800"}]]\n', "a tab in a text": b + b'[["Key", {"id": 1, "name": "\t"}]]\n',
        "two lines in one": b[:-1] + key, "a line break in a line": b + key.replace(b", ", b",\n", 1), "bytes that are no text": b + key.replace(b"zed", b"\xff\xfe"), "nested deeply": b + b'[["Key", ' + b"[" * 10001 + b"]" * 10001 + b"]]\n",
        "a text for an int": b + key.replace(b'"n": 3', b'"n": "3"'), "a float for an int": b + key.replace(b'"n": 3', b'"n": 3.0'), "an int for a float": b + key.replace(b"1.5", b"15"), "a float that is too large": b + key.replace(b"1.5", b"1e999"),
        "a column is missing": b + key.replace(b'"name"', b'"nome"'), "a column with a default is missing": b + key.replace(b', "f": 1.5', b""), "a default that is a list": re.sub(rb', "li": \[[^]]*\]', b"", b), "a column twice": b + key.replace(b'"n": 3', b'"n": 3, "n": 4'), "a column too many": b + key.replace(b'"n": 3', b'"n": 3, "m": 4'),
        "null for an int": b + key.replace(b'"n": 3', b'"n": null'), "a bad variant": b.replace(b'"side": "Left"', b'"side": "Up"').replace(b'"side": "Right"', b'"side": "Up"'), "a bad map key": b.replace(b'"mi": {', b'"mi": {"x": [], '),
        "a map key with a sign": b.replace(b'"mi": {', b'"mi": {"+5": [], '), "a short tuple": re.sub(rb'"tu": \[[^]]*\]', b'"tu": [1]', b), "a rule inside a struct": re.sub(rb'"zip": \d+', b'"zip": 100000', b), "defaults of a struct": re.sub(rb', "zip": \d+, "tags": \[[^]]*\]', b"", b),
        "rows out of order": head + b"".join(reversed(ls[1:])), "the same row twice": b + key + key, "an id used twice": b + key + key.replace(b"zed", b"zoe"), "deleted twice": b + b'[["Key", 1], ["Key", 1]]\n'.replace(b"1]", b"7]"),
        "a high id": b + key.replace(b'"id": 9', b'"id": 900000000000'), "a low id": b + key.replace(b'"id": 9', b'"id": -900000000000'), "id 2^63-1": b + KEY % (2**63 - 1, b"zed", 3, b"z"), "drop 2^63-1": b + b'[["Key", 9223372036854775807]]\n', "id 2^63-2": b + KEY % (2**63 - 2, b"zed", 3, b"z"), "drop -2^63": b + b'[["Key", -9223372036854775808]]\n', "id -2^63 deleted": head + KEY % (-2**63, b"zed", 3, b"z") + b'[["Key", -9223372036854775808]]\n', "id 0": b + key.replace(b'"id": 9', b'"id": 0'), "id -3": b + key.replace(b'"id": 9', b'"id": -3') * 2, "ids -3 and 0 go": b + (key.replace(b'"id": 9', b'"id": -3') + b'[["Key", -3]]\n'),
        "id 0 breaks a rule": b + KEY % (0, b"zed", 10, b"z"), "id -3 breaks a rule": b + KEY % (-3, b"zed", 10, b"z"),
        # rows that break what the tables say
        "a name twice": b + KEY % (9, b"ann", 3, b"z"), "names twice": b + b"".join(KEY % (i, b"ann", i % 10, b"u%d" % i) for i in range(10, 25)), "a pair twice": b + KEY % (9, b"zed", 1, b"a"), "pairs twice": b + b"".join(KEY % (i, b"u%d" % i, 1, b'\\"\\u00e9') for i in range(10, 13)),
        "a name and a pair twice": b + KEY % (9, b"ann", 1, b"a"), "a number out of range": b + KEY % (9, b"zed", 10, b"z"), "a text that is too long": b + KEY % (9, b"zed", 1, b"zzzz"), "two rules broken": b + KEY % (9, b"zed", -1, b"zzzz"),
        "refers to nothing": b + b'[["Ref", {"id": 9, "key": 77, "up": null, "note": ""}]]\n', "refers to a deleted row": b + b'[["Key", 1]]\n', "an optional one refers to nothing": b + b'[["Ref", {"id": 9, "key": 1, "up": 99, "note": ""}]]\n',
        "refers to itself": b + b'[["Ref", {"id": 9, "key": 1, "up": 9, "note": ""}]]\n',
    }
    for n in (999, 1000, 1001, 1002, 1007, 1008, 1012): cases[f"{n} lines of history"] = b + key * n
    for what, raw in cases.items(): compare_file(what, raw)
    r = random.Random(1)
    for i in range(DAMAGED): # anything
        x = bytearray(b); kind = r.randrange(4)
        for _ in range(r.randint(1, 3)):
            at = r.randrange(len(head) if r.random() < .9 else 0, len(x))
            if kind == 0: x[at] = r.choice(b'{}[]",:0123456789ntfKR \n\\.-e\xff')
            elif kind == 1: del x[at:at + r.randint(1, 12)]
            elif kind == 2: x[at], x[at - 1] = x[at - 1], x[at]
            else: x[at:at] = x[at - r.randint(1, 20):at]
        compare_file(f"random damage {i}", bytes(x))


def cut_lines(b):
    """A last line that is cut anywhere never happened."""
    ls = b.splitlines(True); last = KEY % (9, "é\\n".encode(), 3, b"z")
    g, n = Go(None), Native(None)
    want = outcome(g, b)
    for k in range(len(last)):
        got = outcome(n, b + last[:k])
        check(got == want, f"a last line cut at byte {k}", want, got); count("cut lines")
        if k % 8 == 0: check(outcome(g, b + last[:k]) == want, f"Go: a last line cut at byte {k}")
    check(outcome(n, b + last) == outcome(g, b + last) != want, "the whole last line counts")


def kills(writer, reader, seed):
    """kill -9 while transactions are running: what was answered stays, and nothing has happened by half."""
    r = random.Random(seed); w = writer(folder("k")); done = []
    for _ in range(3):
        if not check(w.start() is None, "starts after kill -9"): return
        first = len(done)
        def work():
            try:
                for i in range(first, first + 100000):
                    a = w.run(b'[{"k": "key", "s": "n%d", "n": %d, "x": "%d"}, {"k": "ref", "id": %d, "s": "%s"}]' % (i, i % 10, i // 10, i + 1, b"x" * r.choice([0, 50, 5000])))
                    if not a or a[0] != 200: return
                    done.append(i)
            except (OSError, http.client.HTTPException): pass
        t = threading.Thread(target=work); t.start(); time.sleep(r.random() * .3); w.p.kill(); t.join(); w.kill(); count("kills in the middle")
        x = reader(w.d)
        if WORKERS and reader is Go: # it does not wait for the journal process of the one before, as a new build does
            fd = os.open(w.d, os.O_RDONLY); fcntl.flock(fd, fcntl.LOCK_EX); os.close(fd)
        if not check(x.start() is None, f"{x.name} opens what {w.name} left after kill -9", x.err and x.stderr()): return
        lists = rows_of(x.run(DUMP)[1])
        n = len(lists[1])
        check(len(done) <= n <= len(done) + 1 and len(lists[2]) == n and [k["id"] for k in lists[1]] == list(range(1, n + 1)), "what was answered is there, and whole transactions only", len(done), n, len(lists[2]))
        done[:] = range(n); x.stop()


def disk(base):
    d = folder("d"); g, n = Go(d), Native(d)
    # a second program on the folder
    for a in (g, n):
        a.start(); before = data(d); got = [b.start() for b in (Go(d), Native(d))]; a.stop()
        check(got[0] == got[1] and got[0][0] == 1 and "another program is running" in got[0][1] and data(d) == before, "a second program on the folder", got)
    # a new folder, its path, and the rights of what is made
    for path in ("a/b", "./a//c/", "x/../y/z", "."):
        seen = []
        for b in (Go, Native):
            shutil.rmtree(BOX + "/a", ignore_errors=True); shutil.rmtree(BOX + "/y", ignore_errors=True); os.makedirs(BOX + "/x", exist_ok=True)
            if os.path.exists(BOX + "/tables.jsonl"): os.remove(BOX + "/tables.jsonl")
            p = b(path); e = p.start(); f = os.path.join(BOX, path, "tables.jsonl"); two = b(path).start()
            seen.append((e, two, os.stat(f).st_mode, os.stat(os.path.dirname(f)).st_mode if path != "." else 0, same_file(data(os.path.join(BOX, path))))); p.kill()
        check(seen[0] == seen[1], f"a new folder {path}", *seen)
    os.remove(BOX + "/tables.jsonl")
    # a folder that cannot be made, a file that cannot be read, left-over files
    def both(what, prepare, path=d):
        got = []
        for b in (Go, Native):
            shutil.rmtree(d, ignore_errors=True); prepare(); p = b(path); e = p.start()
            if e is None: e = ("starts", p.run(DUMP)); p.kill()
            else: e = (e[0], "\n".join(l for l in e[1].splitlines() if not l.startswith("    at ")))
            got.append((e, sorted(os.listdir(d)) if os.path.isdir(d) else None))
        check(got[0] == got[1], what, *got)
    both("the folder is a file", lambda: open(d, "w").close()); os.remove(d)
    both("the parent is a file", lambda: open(BOX + "/f", "w").close(), BOX + "/f/d")
    both("the path is empty", lambda: None, "")
    both("the data file is a folder", lambda: os.makedirs(d + "/tables.jsonl"))
    both("files of a start that was killed", lambda: (put(d, base), open(d + "/tables.jsonl.new", "w").close(), open(d + "/tables.jsonl.keep", "w").close()))
    both("folders in their place", lambda: (put(d, base), os.mkdir(d + "/tables.jsonl.new"), os.mkdir(d + "/tables.jsonl.keep")))
    def nothing_at_all(): put(d, base); os.makedirs(d + "/tables.jsonl.new/x"); put_history(d)
    def put_history(d):
        with open(d + "/tables.jsonl", "ab") as f: f.write(KEY % (9, b"zed", 3, b"z") * 1100)
    both("the file cannot be written anew at the start", nothing_at_all)
    # bytes that are no text reach a row only through the program
    got = []
    for b in (Go, Native):
        put(d, base); p = b(d); p.start(); a = [p.run(b'[{"k": "note", "id": 1, "s": "%s"}]' % x) for x in (b"\xff", b"a\xc3", b"\xed\xa0\x80", b"\xf4\x90\x80\x80", b"\xc0\x80", b"\xe2\x80\xa8")]
        a += [p.run(b'[{"k": "app", "id": 1, "s": "\xfe"}]'), p.run(b'[{"k": "name", "id": 1, "s": "\xfe"}]'), p.run(b'[{"k": "nan", "id": 1}]'), p.run(DUMP), data(d)]; p.kill(); got.append(a)
    check(got[0] == got[1] and [a[0] for a in got[0][:9]] == [400] * 5 + [200, 400, 400, 500], "a text that is not UTF-8", *got)
    # no room for a line; no room for a second file
    got = []
    for b in (Go, Native):
        put(d, base); p = b(d); p.start(); size = len(data(d)); a = []
        p.limit(size + 20); a += [p.run(b'[{"k": "key", "s": "full", "n": 0, "x": "f"}]') for _ in range(2)]; a += [p.run(DUMP), data(d) == base]
        p.limit(resource.RLIM_INFINITY); a += [p.run(b'[{"k": "key", "s": "room", "n": 0, "x": "f"}]')]
        a += [log(p), data(d)]; p.kill(); got.append(a)
    check(got[0] == got[1] and got[0][0][0] == 500, "a full disk", *got)
    got = []
    for b in (Go, Native):
        put(d, base); p = b(d); p.start(); os.makedirs(d + "/tables.jsonl.new/x"); a = []
        for i in range(1050): p.run(b'[{"k": "name", "id": 1, "s": "n%d"}]' % i)
        a += [same_file(data(d)), sorted(os.listdir(d))]; shutil.rmtree(d + "/tables.jsonl.new")
        for i in range(1020): p.run(b'[{"k": "name", "id": 1, "s": "m%d"}]' % i); a.append(len(data(d)))
        p.kill(); got.append(a)
    check(got[0] == got[1] and min(got[0][2:]) < len(got[0][0]), "no second file can be made, and then it can", *got)
    # an fsync that fails for real. Go started on such a disk; here a start makes last what it is going to show, or refuses
    put(d, base); p = Native(d, jail=82); e = p.start(); p.kill()
    check(e and e[0] == 1 and e[1] == f"runtime error: cannot store the data: sync {d}/tables.jsonl: input/output error\n" and data(d) == base, "a start without fsync", e)
    def broken_later(b):
        p = b(d) if b is Native else b(d, jail=82); e = p.start()
        if b is Native: p.send(b"@jail 82")
        if b is Native and WORKERS: open(FLAG, "w").close() # the journal process was there before: its fsync fails by the flag
        return p, e
    def works_again(p):
        p.kill()
        if os.path.exists(FLAG): os.remove(FLAG)
    got = []
    for b in (Go, Native):
        put(d, base); p, e = broken_later(b)
        if e is not None: check(False, "a start before the disk fails", p.stderr()); break
        a = [p.run(b'[{"k": "key", "s": "one", "n": 0, "x": "f"}]'), p.run(b'[{"k": "key", "s": "two", "n": 0, "x": "f"}]'), p.run(DUMP), data(d) == base]
        e = [l.replace("fsync failed (test)", "sync DIR/tables.jsonl: input/output error") if WORKERS and b is Native else l for l in log(p)]
        works_again(p); got.append(a + [e])
    check(len(got) == 2 and got[0] == got[1] and got[0][0][0] == 500 and got[0][1][0] == 503 and "sync DIR/tables.jsonl: input/output error" in got[0][4][0], "an fsync that fails", *got)
    got = []
    for b in (Go, Native): # neither can the file be written anew then, at the start or while it runs
        a = []
        for raw in (base + HISTORY * 1010, b""): put(d, raw); p = b(d, jail=82); e = p.start(); a += [e and (e[0], e[1].split("\n")[0]), sorted(os.listdir(d)), data(d) == raw]; p.kill()
        n = Go(d); put(d, base); n.start(); rows = n.run(DUMP)[1].count(b'{"id": '); n.kill() # the first change goes over the limit
        put(d, base + HISTORY * (2 * rows + 1000 - base.count(b"\n") + 1)); p, e = broken_later(b); check(len(data(d)) > 50000, "not yet written anew"); fds = len(os.listdir(f"/proc/{p.p.pid}/fd"))
        for i in range(2): a += [p.run(b'[{"k": "name", "id": 1, "s": "n%d"}]' % i), p.run(DUMP), len(data(d)), sorted(os.listdir(d))]
        if b is Native: check(len(os.listdir(f"/proc/{p.p.pid}/fd")) == fds, "no file stays open when the file cannot be written anew")
        a += [[l.replace("fsync failed (test)", "sync DIR/tables.jsonl: input/output error") if WORKERS and b is Native else l for l in log(p)]]; works_again(p); got.append(a)
    check(got[0] == got[1] and "tables.jsonl.new: input/output error" in got[0][0][1], "a new file that cannot be synced", *got)
    # when the file is written anew: after the start of a new folder, after lines were lost, and with a disk that fails at that moment
    for what, raw, steps in (("a new folder", None, 1010), ("lost lines", base + HISTORY * 980, 40), ("a disk that fails then", base + HISTORY * 980, 80),
                             ("a disk that fails then, and no second file", base + HISTORY * 980, 80)):
        got = []
        for b in (Go, Native):
            put(d, raw or b""); p = b(d); p.start(); a = []
            if raw is None: a += [p.run(b'[{"k": "key", "s": "ann", "n": 1, "x": "a"}]')]
            for i in range(steps):
                if raw and (i in (5, 6, 9) if "lost" in what else i % 2): open(FLAG, "w").close()
                if "second" in what and i % 2: os.makedirs(d + "/tables.jsonl.new/x") # the lines are counted again after the loss
                a += [p.run(b'[{"k": "name", "id": 1, "s": "n%d"}]' % i), len(data(d))]
                if os.path.exists(FLAG): os.remove(FLAG)
                shutil.rmtree(d + "/tables.jsonl.new", ignore_errors=True)
            a += [same_file(data(d))]; p.kill(); got.append(a)
        check(got[0] == got[1], f"when the file is written anew: {what}", *got); sizes = [x for x in got[0] if isinstance(x, int)]
        check(any(y < x - 20000 for x, y in zip(sizes, sizes[1:])), f"it is written anew: {what}", sizes)
    # the new epoch
    for b in (Go, Native):
        put(d, base + KEY % (9, b"zed", 3, b"z") * 1010); p = b(d); p.start(); x = epoch(data(d)); small = len(data(d)); p.kill()
        p.start(); p.kill(); put(d, b""); p.start(); p.kill(); check(x != epoch(data(d)), f"{p.name}: every new file has another epoch", x)
        check(x and x != epoch(base) and small < 10000, f"{p.name}: the file is written anew at the start, with another epoch", x)
    # killed while the file is written anew
    for point in ("half-written", "written", "kept", "renamed", "planned"):
        got = []
        for b in (Go, Native):
            put(d, base + KEY % (9, b"zed", 3, b"z") * 1010); p = b(d, env=dict(ENV, ZEPTO_TEST_KILL=point)); e = p.start()
            if e is None: p.kill()
            left = (e, sorted(os.listdir(d)), len(data(d))); p = Native(d); p.start(); got.append((left, p.run(DUMP), sorted(os.listdir(d)))); p.kill()
        check(got[0] == got[1] and (got[0][0][0] == (-9, "")) == (point != "planned"), f"killed at {point}", *got)


def calls(base):
    """Only here: the order of writing, making it last, and answering, as the system sees it."""
    d = folder("d"); put(d, base + HISTORY * 998); n = Native(d); n.trace = BOX + "/log"; n.start(); opened = len(open(n.trace).readlines())
    name = lambda i: b'[{"k": "name", "id": 1, "s": "n%d"}]' % i
    n.run(name(1)); n.run(DUMP); n.send(b"~" + name(2)); n.send(b"~" + DUMP); n.run(name(3)); n.answer(); n.answer()
    seen = open(n.trace).read().splitlines()[opened:]
    line = ["write tables.jsonl", "fsync tables.jsonl", "write answer"]
    # with the journal process the lines of a turn are one write
    check(seen[:8 - WORKERS] == line + ["write answer"] + line[:1] * (2 - WORKERS) + line[1:], "the calls of a transaction, of a reader, and of three in one turn", seen)
    at = len(seen) + opened; put_to = [n.run(name(i)) for i in range(4, 12)]
    seen = open(n.trace).read().splitlines()[at:]; i = seen.index("rename ") if "rename " in seen else 0
    new = [x for x in seen if x.endswith("tables.jsonl.new")]
    check(i and seen[i - 1] == "fsync tables.jsonl.new" and seen[i + 1:i + 2] == ["fsync d"] and new.index("fsync tables.jsonl.new") == len(new) - 1 and
          seen[i + 2:i + 4] == ["cut tables.jsonl", "write answer"], "the calls when the file is written anew", seen)
    n.kill(); count("system calls read", at + len(seen))


def turns(base, arena=False):
    """Only here: several answers wait for one fsync."""
    key = lambda s: b'[{"k": "key", "s": "%s", "n": 0, "x": "%s"}]' % (s, s)
    d = folder("d"); put(d, base); n = Native(d); n.arena = arena; n.start(); rows = n.run(DUMP)
    def turn(*lines):
        for l in lines[:-1]: n.send(b"~" + l)
        n.send(lines[-1]); return [n.answer() for _ in lines]
    open(FLAG, "w").close()
    got = turn(DUMP, b'[{"k": "fail"}]', key(b"a1"), DUMP, key(b"a2"), b'[{"k": "fail"}]', b'[{"k": "name", "id": 1, "s": "a1"}]')
    check(got[:2] == [rows, (418, b"undone")] and {a for a in got[2:]} == {(500, b"internal error")}, "answers that could know of lost lines are 500, the others are sent", got)
    check(data(d) == base and n.run(DUMP) == rows, "the lost lines are gone", data(d)[len(base):])
    check(n.run(b"@losses") == (200, b"1"), "the tables were read back once")
    check(turn(DUMP, key(b"a3"), DUMP, b'[{"k": "fail"}]') == [rows, (503, b"the data cannot be stored at the moment"), rows, (418, b"undone")], "503 while the disk does not work, and reading goes on")
    os.remove(FLAG)
    check(n.run(b"@losses") == (200, b"1"), "and not again while the disk does not work")
    got = turn(key(b"a4"), key(b"a5"), DUMP); check([a[0] for a in got] == [200] * 3 and b"a4" in got[2][1] and b"a1" not in got[2][1], "the disk works again", got)
    ids = got[:2]; now = n.run(DUMP); n.kill(); n.start(); check(n.run(DUMP) == now and ids == [(200, b"4"), (200, b"5")], "after a restart", ids)
    # the disk takes neither the line nor the cut: the rows are still those that the disk has confirmed
    n.kill(); put(d, base); n.start(); n.send(b"@jail 46"); open(FLAG, "w").close()
    got = [n.run(key(b"b1")), n.run(DUMP), n.run(key(b"b2")), n.run(DUMP)]; os.remove(FLAG); got += [n.run(key(b"b3"))]
    check(got == [(500, b"internal error"), rows, (503, b"the data cannot be stored at the moment"), rows, (503, b"the data cannot be stored at the moment")], "the file cannot be cut either", got)
    n.kill()


def votes():
    """Unique clashes on enums, optionals, and floats (matches Go 0.2.5 g.show/fmt.Sprint)."""
    env = dict(ENV, VOTES="1"); d = folder("d"); n = Native(d, env=env); n.start(); n.stop(); new = data(d)
    def rows(*rs): return new + b"".join(b'[["Vote", {"id": %d, "user": %s, "side": "%s", "to": %s, "name": %s, "w": %s}]]\n' % (i + 1, *r) for i, r in enumerate(rs))
    for what, want, raw in (
        ("sides that differ", None, rows((b"1", b"Left", b"5", b'"a"', b"1"), (b"1", b"Right", b"6", b'"b"', b"2"), (b"2", b"Left", b"null", b"null", b"3"))),
        ("a pair with a side", b"`user, side` (1, Right), and the table says `unique(user, side)`", rows((b"1", b"Right", b"5", b'"a"', b"1"), (b"1", b"Right", b"6", b'"b"', b"2"))),
        ("a pair with none", b"`user, to` (1, none), and the table says `unique(user, to)`", rows((b"1", b"Left", b"null", b'"a"', b"1"), (b"1", b"Right", b"null", b'"b"', b"2"))),
        ("a text that may be none", b"`name` ('a'), and the column is `unique`", rows((b"1", b"Left", b"1", b'"a"', b"1"), (b"2", b"Right", b"2", b'"a"', b"2"))),
        ("a float", b"`w` (1e+06), and the column is `unique`", rows((b"1", b"Left", b"1", b'"a"', b"1000000.0"), (b"2", b"Right", b"2", b'"b"', b"1000000")))):
        e = outcome(Native(None, env=env), raw)
        check(e[0][0] == "starts" if want is None else e[0][0] == 1 and want in e[1].encode(), what, want, e)


def migrates():
    d = folder("d"); g = Go(d); g.start("refm"); g.stop(); fresh = data(d)
    ran = json.loads(fresh.split(b"\n")[0])[2]["migrated"]
    check([m[0] for m in ran] == ['first "one"', "second"], "a new folder records the migrates", ran)
    env = dict(ENV, MIGRATES=" ".join(m[1] for m in ran))
    d = folder("d"); n = Native(d, env=env); n.start(); n.stop()
    check(same_file(data(d)) == same_file(fresh), "a new folder of a program with migrates", fresh, data(d))
    line = b'[["Key", {"id": 1, "name": "a", "n": 5, "x": "b", "f": 0.5}]]\n'
    for what, raw in {"migrates that have run": fresh + line, "one has changed": fresh.replace(ran[0][1].encode(), b"other") + line, "both have changed": fresh.replace(ran[0][1].encode(), b"x").replace(ran[1][1].encode(), b"y") + line,
                      "one is new": re.sub(rb', \["second", "\w+"\]', b"", fresh) + line, "one name is not recorded": re.sub(rb'"migrated": .*?\]\]', b'"migrated": ["x"]', fresh) + line,
                      "the names are not recorded": re.sub(rb'"migrated": .*?\]\]', b'"migrated": ["x", "y"]', fresh) + line}.items(): compare_file(what, raw, "refm", env)


def nested_rules():
    """Rules of fields of structs inside a column (struct, optional, list, tuple, enum, map, mutual recursion): Go vs C."""
    for arena in (False, True):
        g, n = Go(folder("nr_go")), Native(folder("nr_native")); n.arena = arena
        check(g.start() is None and n.start() is None, f"nested_rules start (arena={arena})")
        check(g.run(b'[{"k": "all"}]') == n.run(b'[{"k": "all"}]') == (200, b"1"), "nested_rules init")
        cases = [
            ("add", {"k": "nest", "t": "add", "s": "x", "n": 100000}),
            ("ad", {"k": "nest", "t": "ad", "id": 1, "n": 100000}),
            ("oa", {"k": "nest", "t": "oa", "id": 1, "s": "x", "n": -1}),
            ("la", {"k": "nest", "t": "la", "id": 1, "s": "x", "n": 100000}),
            ("sh_at", {"k": "nest", "t": "sh_at", "id": 1, "s": "x", "n": 100000}),
            ("sh_wrap", {"k": "nest", "t": "sh_wrap", "id": 1, "s": "x", "n": 100000}),
            ("oh", {"k": "nest", "t": "oh", "id": 1, "s": "x", "n": 100000}),
            ("ta", {"k": "nest", "t": "ta", "id": 1, "s": "x", "n": 100000}),
            ("ma", {"k": "nest", "t": "ma", "id": 1, "s": "x", "x": "home", "n": 100000}),
            ("mia", {"k": "nest", "t": "mia", "id": 1, "s": "x", "n": 100000}),
            ("rb", {"k": "nest", "t": "rb", "id": 1, "n": 9}),
            ("ok_rb", {"k": "nest", "t": "rb", "id": 1, "n": 5}),
            ("ok_ad", {"k": "nest", "t": "ad", "id": 1, "n": 12345}),
        ]
        for what, op in cases:
            line = json.dumps([op]).encode()
            a, b = g.run(line), n.run(line)
            want_status = 200 if what.startswith("ok_") else 409
            check(a == b and a[0] == want_status, f"nested_rules {what} (arena={arena})", a, b)
        check(g.run(DUMP) == n.run(DUMP), f"nested_rules dump (arena={arena})")
        check(same_file(data(g.d)) == same_file(data(n.d)), f"nested_rules file (arena={arena})")
        g.stop(); n.stop()
        # Both must restart cleanly on what was written.
        check(g.start() is None and n.start() is None, f"nested_rules restart (arena={arena})")
        check(g.run(DUMP) == n.run(DUMP), f"nested_rules dump after restart (arena={arena})")
        g.stop(); n.stop()


def deep_json():
    """Values nested too deeply to read back are refused at the exact same depth as Go, without crashing or corrupting the file."""
    for arena in (False, True):
        g, n = Go(folder("dj_go")), Native(folder("dj_native")); n.arena = arena
        check(g.start() is None and n.start() is None, f"deep_json start (arena={arena})")
        check(g.run(b'[{"k": "all"}]') == n.run(b'[{"k": "all"}]') == (200, b"1"), "deep_json init")
        for kind, depth, want in (("list", 9994, 200), ("list", 9995, 200), ("list", 9996, 500), ("list", 9997, 500), ("list", 10000, 500),
                                  ("map", 9995, 200), ("map", 9996, 500), ("rec", 50000, 500)):
            line = json.dumps([{"k": "deep", "id": 1, "t": kind, "n": depth}]).encode()
            a, b = g.run(line), n.run(line)
            check(a == b and a[0] == want, f"deep_json {kind} {depth} (arena={arena})", a, b)
            check(same_file(data(g.d)) == same_file(data(n.d)), f"deep_json file {kind} {depth} (arena={arena})")
        check(g.run(DUMP) == n.run(DUMP), f"deep_json dump (arena={arena})")
        g.stop(); n.stop()
        gerr = [l for l in g.stderr().splitlines() if "cannot be stored" in l]
        nerr = [l for l in n.stderr().splitlines() if "cannot be stored" in l]
        check(gerr == nerr and len(gerr) == 5 and all("a value nested more than 9990 deep cannot be stored" in l for l in gerr),
              f"deep_json stderr (arena={arena})", gerr, nerr)
        check(g.start() is None and n.start() is None, f"deep_json restart (arena={arena})")
        check(g.run(DUMP) == n.run(DUMP), f"deep_json dump after restart (arena={arena})")
        g.stop(); n.stop()


def max_id(base):
    """Reaching INT64_MAX stops assigning ids with the exact Go 0.2.5 message, without corrupting the table or file."""
    for arena in (False, True):
        raw = base + KEY % (2**63 - 2, b"zed", 3, b"z")
        dg, dn = folder("id_go"), folder("id_native")
        put(dg, raw); put(dn, raw)
        g, n = Go(dg), Native(dn); n.arena = arena
        check(g.start() is None and n.start() is None, f"max_id start (arena={arena})")
        for what, line, want in (
            ("add 2^63-1", b'[{"k": "key", "s": "last", "n": 4, "x": "l"}]', (200, b"9223372036854775807")),
            ("add past max", b'[{"k": "key", "s": "over", "n": 5, "x": "o"}]', (500, b"internal error")),
            ("caught past max", b'[{"k": "key", "s": "over", "n": 5, "x": "o", "try_": true}]', (200, b"caught `Key` has used every id up to 9223372036854775807")),
        ):
            a, b = g.run(line), n.run(line)
            check(a == b == want, f"max_id {what} (arena={arena})", want, a, b)
        check(g.run(DUMP) == n.run(DUMP), f"max_id dump (arena={arena})")
        check(same_file(data(dg)) == same_file(data(dn)), f"max_id file (arena={arena})")
        g.stop(); n.stop()
        gerr = [l for l in g.stderr().splitlines() if "has used every id" in l]
        nerr = [l for l in n.stderr().splitlines() if "has used every id" in l]
        check(gerr == nerr and len(gerr) == 1, f"max_id stderr (arena={arena})", gerr, nerr)
    # C orders INT64_MIN before positive ids without subtraction overflow (unlike Go 0.2.5's *t.id(r) - id).
    dn = folder("id_min"); put(dn, base + KEY % (-2**63, b"zed", 3, b"z")); n = Native(dn)
    check(n.start() is None, "min_id start")
    ks = rows_of(n.run(DUMP)[1])[1]
    check([k["id"] for k in ks] == [-2**63, 1, 2], "min_id sorted before positive ids", [k["id"] for k in ks])
    n.stop()


base = base_file()
migrates(); votes(); nested_rules(); deep_json(); max_id(base); disk(base); calls(base); turns(base); turns(base, True); cut_lines(base); damaged(base)
for seed in range(2):
    for w, r in ((Native, Go), (Go, Native), (Native, Native)): kills(w, r, seed)
for seed in range(1, SEEDS + 1): scripts(seed, seed % 2 == 0)
finish()
