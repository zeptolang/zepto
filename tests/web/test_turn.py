#!/usr/bin/env python3
"""The lines of one turn of the loop go to the data file in one write (native/rt/jproc.c, jproc_keep). On macOS and Linux.
  test_turn.py ZEPTO [--only NAME,NAME]     ZEPTO_TEST_RT=FILE: a runtime with the switches of the tests, for synced, write and sync; without it they are left out
stored  an answer comes only when its line is in the file; the lines are in the order of their numbers
long    lines longer than what is kept, among short ones
full    the file may not grow any more: only who finds no room is refused, and the file holds exactly what was answered
write   half of a write arrives, then the disk fails: all that wait get 500, nothing of it stays, and later changes are taken
sync    the same with an fsync that fails
compact the file is written anew in the middle of a turn
outside lines that no turn of a loop would write
blocks  room that is reserved is used
synced  an answer comes only after an fsync that covers its line
exit    a route ends the program: what others did before is in the file
kill    kill -9 under load: whatever was answered is there
The last line is TURN OK or TURN FAILED."""
import http.client, json, os, re, resource, shutil, signal, socket, struct, subprocess, sys, tempfile, threading, time
only = sys.argv[sys.argv.index("--only") + 1].split(",") if "--only" in sys.argv else None
rt = os.environ.get("ZEPTO_TEST_RT"); zepto = os.path.abspath(sys.argv[1]); bad = 0; d = tempfile.mkdtemp(prefix="turn-"); running = []
SOURCE = '''table T { who: int, n: int, text: str }
route POST "/add" (who: int, n: int, size: int = 3) -> int { return T.add(who=who, n=n, text="x" * size).id }
route POST "/two" (who: int, n: int) -> int {
    let a = T.add(who=who, n=n, text="first")
    a.text = "second"
    return T.add(who=who, n=n, text="other").id
}
route POST "/set" (n: int) -> int {
    T.get(1)!.n = n
    return n
}
route GET "/n" () -> int { return T.get(1)!.n }
route GET "/rows" () -> int { return len(T) }
route GET "/hold" (ms: int) -> str { # the loop stands still, so that the next turn has many requests
    let end = now_ms() + ms
    while now_ms() < end { }
    return "held"
}
route POST "/exit" () -> str { exit(7) }
fn add_it(n: int) { print(call("POST", f"/add?who=1&n={n}").status) }
fn main() {
    if len(args()) == 2 { serve(port=int(args()[0]), data=args()[1]) }
    else { for a in args()[1:] { step(a) } }
}
fn step(a: str) { # outside
    if a == "add" { add_it(1) }
    elif a == "clear" { for t in T { t.delete() } }
    elif a == "sleep" { sleep(20.0) }
    elif a == "boom" { fail("boom") }
    else { try { serve(port=int(args()[0]), data=a) } catch e { eprint(e) } }
}
'''
def check(ok, what, *seen):
    global bad
    if not ok: bad += 1; print("FOUND:", what, *(str(x)[-300:] for x in seen), flush=True)

open(d + "/t.zepto", "w").write(SOURCE)
def build(out, env={}):
    r = subprocess.run([zepto, "build", d + "/t.zepto", "-o", d + "/" + out], capture_output=True, text=True, env={**os.environ, **env})
    if r.returncode: sys.exit(r.stdout + r.stderr)
    return d + "/" + out

class Service:
    def __init__(self, exe, folder, env={}, limit=None):
        self.folder = folder; self.file = folder + "/tables.jsonl"; self.log = open(d + "/log", "w+")
        with socket.socket() as s: s.bind(("127.0.0.1", 0)); self.port = s.getsockname()[1]
        def before():
            signal.signal(signal.SIGXFSZ, signal.SIG_IGN)
            if limit: resource.setrlimit(resource.RLIMIT_FSIZE, (limit, resource.getrlimit(resource.RLIMIT_FSIZE)[1]))
        self.p = subprocess.Popen([exe, str(self.port), folder], stdout=self.log, stderr=self.log, env={**os.environ, **env}, preexec_fn=before); running.append(self.p)
        while self.p.poll() is None:
            try: socket.create_connection(("127.0.0.1", self.port), 1).close(); return
            except OSError: time.sleep(.01)
        sys.exit("it does not start: " + self.said())
    def said(self): self.log.flush(); return open(d + "/log").read()
    def ask(self, path, method="POST", c=None):
        k = c or http.client.HTTPConnection("127.0.0.1", self.port, timeout=30); k.request(method, path); r = k.getresponse(); b = r.read().decode()
        if not c: k.close()
        return r.status, b
    def end(self): self.p.send_signal(signal.SIGTERM); self.p.wait(30)

def together(s, paths, look=None):
    """All of them wait while a route holds the loop, so they come in one turn or two. The answers; look(i, answer) runs as each one comes."""
    socks = []
    for p in paths: k = socket.create_connection(("127.0.0.1", s.port)); socks.append(k)
    h = threading.Thread(target=s.ask, args=("/hold?ms=80", "GET")); h.start(); time.sleep(.03)
    for k, p in zip(socks, paths): k.sendall(f"POST {p} HTTP/1.1\r\nHost: x\r\nConnection: close\r\nContent-Length: 0\r\n\r\n".encode())
    out = [None] * len(paths)
    def read(i):
        got = b""
        try:
            while x := socks[i].recv(65536):
                got += x
                if look and b"\r\n\r\n" in got: look(i)
        except OSError: pass
        socks[i].close(); m = re.match(rb"HTTP/1.1 (\d+)", got); out[i] = (int(m[1]) if m else 0, got.split(b"\r\n\r\n", 1)[-1].decode())
    ts = [threading.Thread(target=read, args=(i,)) for i in range(len(paths))]
    for t in ts: t.start()
    for t in ts: t.join()
    h.join(); return out

def rows(file):
    """The rows by id; the file has to be whole lines, and new ids come in order."""
    data = open(file, "rb").read(); check(data == b"" or data.endswith(b"\n"), "the file ends in the middle of a line", data[-80:]); got = {}; last = 0
    for l in data.split(b"\n")[:-1]:
        try: x = json.loads(l)
        except ValueError: check(False, "a line that cannot be read", l[:100]); continue
        for c in x if isinstance(x, list) else []:
            if isinstance(c, list) and len(c) == 2 and isinstance(c[1], dict):
                i = c[1]["id"]; check(i in got or i > last, "the lines are out of order", i, last); last = max(last, i); got[i] = c[1]
    return got

def same(s, answers, asked, what):
    """The file holds what was answered with 200 and nothing else, also after a restart."""
    ok = {int(b): q for (st, b), q in zip(answers, asked) if st == 200}; got = {i: (r["who"], r["n"]) for i, r in rows(s.file).items()}
    check(got == ok, what + ": the file is not what was answered", f"{len(got)} rows, {len(ok)} answers", sorted(set(got) ^ set(ok))[:9])

def folder(): return tempfile.mkdtemp(dir=d) + "/data"
def add(i, n=0, size=3): return f"/add?who={i}&n={n}&size={size}"
def many(N, r=0): return [add(i, r) for i in range(N)], [(i, r) for i in range(N)]

def stored(exe):
    s = Service(exe, folder()); all_a, all_q = [], []; late = []
    for r in range(8):
        p, q = many(100, r)
        def look(i): # the answer is there: is its line?
            if f'"who": {i}, "n": {r},'.encode() not in open(s.file, "rb").read(): late.append((i, r))
        all_a += together(s, p, look); all_q += q
    check(not late, "answered before the line was in the file", late[:5]); check(all(a[0] == 200 for a in all_a), "answers", all_a[:3])
    same(s, all_a, all_q, "stored"); a = together(s, [f"/two?who={i}&n=99" for i in range(60)]); got = rows(s.file)
    check(all(got[int(b) - 1]["text"] == "second" and got[int(b)]["text"] == "other" for st, b in a), "several changes of one request")
    check(sum(b'"second"' in l and b'"other"' in l for l in open(s.file, "rb").read().split(b"\n")) == 60, "several changes of one request are not one line")
    n = s.ask("/rows", "GET"); before = open(s.file, "rb").read(); s.end(); check(open(s.file, "rb").read() == before, "the end changes the file")
    s = Service(exe, s.folder); check(s.ask("/rows", "GET") == n, "rows after a restart"); s.end()

def long(exe):
    s = Service(exe, folder()); sizes = [3, 300000, 5, 262100, 262144, 90000, 90000, 90000, 7, 600000] * 4; a = together(s, [add(i, 0, z) for i, z in enumerate(sizes)])
    check(all(x[0] == 200 for x in a), "long lines", [x[0] for x in a]); same(s, a, [(i, 0) for i in range(len(sizes))], "long")
    check(all(len(r["text"]) == sizes[r["who"]] for r in rows(s.file).values()), "a long text has another length"); s.end()

def full(exe):
    for limit in (9000, 70000, 300001):
        s = Service(exe, folder(), limit=limit); a, q = [], []
        for r in range(20 if limit < 100000 else 60): p, x = many(100, r); a += together(s, p); q += x
        codes = {st for st, b in a}; check(codes == {200, 500}, f"full at {limit}", codes); same(s, a, q, f"full at {limit}")
        size = os.path.getsize(s.file); check(limit - 120 < size <= limit, f"full at {limit}: room is left, or too much is there", size)
        check(s.ask("/rows", "GET")[0] == 200, "it goes on"); check("too large" in s.said(), "the log does not say why", s.said()); s.end()

def fails(exe, switch):
    flag = d + "/flag"; s = Service(exe, folder(), {switch: flag}); a, q = [], []
    for r in range(4):
        p, x = many(60, r); a += together(s, p); q += x; open(flag, "w").close()
        p, x = many(60, 100 + r); b = together(s, p); os.unlink(flag); check(all(st in ((500, 503) if switch.endswith("WRITE") else (0, 500, 503)) for st, _ in b), f"{switch}: answers", {st for st, _ in b}); a += b; q += x
        check("cannot store the data" in s.said(), f"{switch}: nothing is said"); same(s, a, q, switch)
        check(int(s.ask("/rows", "GET")[1]) == sum(st == 200 for st, _ in a), f"{switch}: the tables are not what the file holds")
    if switch.endswith("WRITE"): # it fails in the middle of a turn, because more comes than is kept
        open(flag, "w").close(); b = together(s, [add(i, 200, 90000) for i in range(12)]); os.unlink(flag); check(all(st in (500, 503) for st, _ in b), "a turn of long lines", {st for st, _ in b}); same(s, a, q, "a turn of long lines")
    p, x = many(60, 9); a += together(s, p); q += x; check(all(st == 200 for st, _ in a[-60:]), f"{switch}: no change is taken afterwards", {st for st, _ in a[-60:]}); same(s, a, q, switch); s.end()

def synced(exe):
    """An answer comes only after an fsync that found its line in the file (the runtime writes down how long the file was)."""
    log = d + "/syncs"; s = Service(exe, folder(), {"ZEPTO_TEST_SYNC_LOG": log, "ZEPTO_TEST_SYNC_MS": "20"}); early = []
    for r in range(6):
        p, q = many(60, r)
        def look(i):
            b = open(log, "rb").read(); size = max(struct.unpack(f"<{len(b) // 8}q", b)[1::2], default=0); at = open(s.file, "rb").read().find(f'"who": {i}, "n": {r},'.encode())
            if at < 0 or at >= size: early.append((i, r, at, size))
        together(s, p, look)
    check(not early, "answered before the fsync", len(early), early[:3]); s.end()

def compact(exe):
    """The file is written anew in the middle of a turn: the lines that were kept then are in it already, and must not come behind it."""
    s = Service(exe, folder()); s.ask(add(1)); small = 0; size = 0
    for r in range(45):
        a = together(s, [f"/set?n={r * 100 + i + 1}" for i in range(97)]); check(all(st == 200 for st, _ in a), "compact: answers"); now = os.path.getsize(s.file)
        small += now < size; size = now; got = rows(s.file); n = int(s.ask("/n", "GET")[1]); check(got[1]["n"] == n, "compact: the file holds another value than the table", got[1]["n"], n)
        ns = re.findall(rb'"n": (\d+)', open(s.file, "rb").read()); check(len(set(ns)) == len(ns), "compact: a line is there twice", len(ns), len(set(ns)))
    check(small >= 2, "it was never written anew", small); s.end(); s = Service(exe, s.folder); check(int(s.ask("/n", "GET")[1]) == n, "compact: another value after a restart"); s.end()

def outside(exe):
    """call() after a serve() that did not come to its loop: nobody writes later, so the line is written at once; and never into the file of a folder before."""
    busy = socket.socket(); busy.bind(("127.0.0.1", 0)); busy.listen(); port = str(busy.getsockname()[1])
    f = folder(); r = subprocess.run([exe, port, f, "add", "boom"], capture_output=True, text=True, timeout=30); check(r.returncode == 1 and "200" in r.stdout and len(rows(f + "/tables.jsonl")) == 1, "outside: an error ends the program", r.stdout, r.stderr)
    f = folder(); p = subprocess.Popen([exe, port, f, "add", "sleep"]); running.append(p); end = time.time() + 5
    while time.time() < end and not (os.path.exists(f + "/tables.jsonl") and b'{"id"' in open(f + "/tables.jsonl", "rb").read()): time.sleep(.02) # opening it writes two lines without a row
    p.kill(); p.wait(); check(len(rows(f + "/tables.jsonl")) == 1, "outside: kill -9")
    if os.getuid() == 0: return # may open everything
    f, g = folder(), folder(); os.makedirs(g); os.chmod(g, 0o300)
    r = subprocess.run([exe, port, f, "add", "clear", g, "add", "add"], capture_output=True, text=True, timeout=30); os.chmod(g, 0o700)
    check(r.stdout.split()[:1] == ["200"] and set(r.stdout.split()[1:]) <= {"500", "503"} and len(r.stdout.split()) == 3, "outside: a folder that cannot be opened", r.stdout, r.stderr)

def blocks(exe):
    """Long lines do not make the file take more of the disk than it needs."""
    s = Service(exe, folder()); [s.ask(add(1, 0, 1000000)) for _ in range(30)]; s.ask(add(1)); st = os.stat(s.file); check(st.st_blocks * 512 < st.st_size + (4 << 20), "blocks", st.st_blocks * 512, st.st_size); s.end()

def exits(exe):
    for r in range(5):
        s = Service(exe, folder()); together(s, [add(i) for i in range(40)] + ["/exit"] + [add(40)]); s.p.wait(30); check(s.p.returncode == 7, "exit code", s.p.returncode)
        n = len(rows(s.file)); check(n >= 20, "changes before exit() are gone", n) # those that came before it

def kills(exe):
    f = folder(); told = {}
    for r in range(12):
        s = Service(exe, f); stop = []
        def client(w):
            k = http.client.HTTPConnection("127.0.0.1", s.port, timeout=30); n = 0
            try:
                while True:
                    st, b = s.ask(add(w, r * 100000 + n), c=k); n += 1
                    if st == 200: told[int(b)] = (w, r * 100000 + n - 1)
            except (OSError, http.client.HTTPException): pass
        ts = [threading.Thread(target=client, args=(w,)) for w in range(24)]
        for t in ts: t.start()
        time.sleep(.15 + .013 * r); s.p.kill(); s.p.wait()
        for t in ts: t.join()
        s = Service(exe, f); got = {i: (x["who"], x["n"]) for i, x in rows(s.file).items()}; lost = [i for i in told if got.get(i) != told[i]]
        check(not lost, "kill -9: an answered change is gone", len(lost), lost[:5]); s.p.kill(); s.p.wait()
    check(len(told) > 200, "too few changes to say anything", len(told))

try:
    exe = build("plain"); tests = {"stored": lambda: stored(exe), "long": lambda: long(exe), "full": lambda: full(exe), "compact": lambda: compact(exe), "outside": lambda: outside(exe), "blocks": lambda: blocks(exe), "exit": lambda: exits(exe), "kill": lambda: kills(exe)}
    if rt:
        hooks = build("hooks", {"ZEPTO_RT": os.path.abspath(rt)}); tests |= {"synced": lambda: synced(hooks), "write": lambda: fails(hooks, "ZEPTO_TEST_WRITE"), "sync": lambda: fails(hooks, "ZEPTO_TEST_FSYNC")}
    else: print("left out: synced, write and sync, which need the runtime of tests/test_runtime.sh (ZEPTO_TEST_RT)")
    for name, f in tests.items():
        if only and name not in only: continue
        t = time.time(); f(); print(f"  {name}: {time.time() - t:.1f} s", flush=True)
finally:
    for p in running:
        if p.poll() is None: p.kill(); p.wait()
    shutil.rmtree(d)
print("TURN FAILED" if bad else "TURN OK"); sys.exit(bad > 0)
