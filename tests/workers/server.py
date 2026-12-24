"""The whole server with its journal process (ZEPTO_WORKERS=1) and without it, on macOS and Linux.
     server.py ZC RT RT_TEST [--rounds N] [--only NAME] [--workers N]    N: one process that changes data and N - 1 that only read
RT_TEST is the runtime built with HOOKS=RT_TEST sh native/rt/build.sh: there the disk can be made slow or fail."""
import ctypes, http.client, http.server, json, os, platform, random, re, shutil, signal, socket, struct, subprocess, sys, tempfile, threading, time
import ends

HERE = os.path.dirname(os.path.abspath(__file__)); LINUX = sys.platform == "linux"
ARGS = sys.argv[1:]
def option(name, default):
    if name not in ARGS: return default
    i = ARGS.index(name); v = ARGS[i + 1]; del ARGS[i:i + 2]; return v
ROUNDS, ONLY, MANY = int(option("--rounds", 4)), option("--only", ""), int(option("--workers", 1))
ZC, RT, RT_TEST = (os.path.abspath(a) for a in ARGS)
BOX = ends.temp("workers-"); servers = []; bad = []; checks = [0]

def check(ok, what, *more):
    checks[0] += 1
    if not ok: bad.append(what); print("FAILED:", what, *[str(m)[:600] for m in more], flush=True)
    return ok

def alive(pid): # Z: it has ended; X, for a moment behind it: somebody has just asked how
    try: return open(f"/proc/{pid}/stat").read().rsplit(")", 1)[1].split()[0] not in "ZX" if LINUX else "Z" not in (subprocess.run(["ps", "-o", "stat=", "-p", str(pid)], capture_output=True, text=True).stdout or "Z")
    except OSError: return False

def command(pid):
    try: return open(f"/proc/{pid}/cmdline").read() if LINUX else subprocess.run(["ps", "-o", "command=", "-p", str(pid)], capture_output=True, text=True).stdout
    except OSError: return ""

def dead_children(pid): # that nobody has asked for how they ended
    if not LINUX: return [x.split()[0] for x in subprocess.run(["ps", "-axo", "pid=,ppid=,stat="], capture_output=True, text=True).stdout.splitlines() if x.split()[1] == str(pid) and "Z" in x.split()[2]]
    return [k for k in children(pid) if not alive(k)]

def files_of(pid): return len(os.listdir(f"/proc/{pid}/fd")) if LINUX else subprocess.run(["lsof", "-a", "-p", str(pid), "-d", "0-999"], capture_output=True, text=True).stdout.count("\n")

def children(pid):
    if not LINUX: return [int(x) for x in subprocess.run(["pgrep", "-P", str(pid)], capture_output=True, text=True).stdout.split()]
    out = []
    for q in os.listdir("/proc"):
        try:
            if q.isdigit() and open(f"/proc/{q}/stat").read().rsplit(")", 1)[1].split()[1] == str(pid): out.append(int(q))
        except OSError: pass
    return out

def free_port(): # not one of those that the system gives to connections: another program could get it before ours listens
    while True:
        p = random.SystemRandom().randrange(10000, 32000)
        with socket.socket() as s:
            try: s.bind(("127.0.0.1", p)); return p
            except OSError: pass

class Server:
    def __init__(self, exe, folder, workers, pre=(), args=(), **env): # workers None: ZEPTO_WORKERS is in env, and how many processes there are is not checked
        for go in range(5):
            try: return self.start(exe, folder, workers, pre, args, env)
            except RuntimeError as e:
                if "address already in use" not in str(e) or go == 4: raise # else another program took the port before this one listened

    def start(self, exe, folder, workers, pre, args, env):
        self.folder, self.file, self.port = folder, folder + "/tables.jsonl", free_port()
        self.log = open(folder + ".log", "ab+"); self.log.seek(0, 2); self.log_from = self.log.tell()
        self.p = subprocess.Popen([*pre, exe, str(self.port), folder, *args], start_new_session=True, env={**os.environ, "ZEPTO_WORKERS": str(workers), **({"ZEPTO_TEST_PASS": "1"} if workers is None or workers > 1 else {}), **{k: str(v) for k, v in env.items()}}, stdout=subprocess.DEVNULL, stderr=self.log)
        servers.append(self); end = time.time() + 60
        while True:
            if self.p.poll() is not None: raise RuntimeError(f"the server ended with {self.p.returncode}: {self.said()}")
            try: self.ask("GET", "/health"); break
            except (OSError, http.client.HTTPException):
                if time.time() > end: raise
                time.sleep(.01)
        if workers is None: self.kids = children(self.p.pid); return
        self.kids = self.family(workers); check(len(self.kids) == (0 if not workers else 1 if workers == 1 else workers + 1), f"{workers}: number of processes", self.kids)

    def family(self, workers): # the journal process, then the one that starts readers, then the readers
        end = time.time() + 5
        while True:
            kids = children(self.p.pid); more = {k: children(k) for k in kids}
            if workers < 2 or len(kids) == 2 and sum(map(len, more.values())) == workers - 1 or time.time() > end: return sorted(kids, key=lambda k: bool(more[k])) + sum(more.values(), [])
            time.sleep(.02)

    def said(self): self.log.flush(); self.log.seek(self.log_from); return self.log.read().decode("utf-8", "replace")
    def conn(self): return http.client.HTTPConnection("127.0.0.1", self.port, timeout=60)
    def ask(self, method, path, body=None, c=None):
        k = c or self.conn(); k.request(method, path, None if body is None else json.dumps(body), {"Content-Type": "application/json"}); r = k.getresponse(); t = r.read().decode()
        if not c: leave(k)
        return r.status, t
    def add(self, key, c=None, text=""): return self.ask("POST", "/items", {"key": key, "text": text}, c)
    def items(self): return json.loads(self.ask("GET", "/items")[1])
    def kill(self): self.p.kill(); self.p.wait()
    def stop(self):
        self.p.send_signal(signal.SIGTERM); r = self.p.wait(20)
        check(r == 0, "exit code after SIGTERM", r, self.said()); self.gone(); return r
    def gone(self):
        """The journal process does not outlive the server."""
        end = time.time() + 5
        while any(alive(k) for k in self.kids) and time.time() < end: time.sleep(.01)
        check(not any(alive(k) for k in self.kids), "a process is left over", self.kids)

def folder(name): d = tempfile.mkdtemp(prefix=name + "-", dir=BOX); return d

def translated(exe): # an x86-64 program on a Mac with ARM64. There MADV_FREE_REUSABLE does nothing and says that it has: memory given back still counts
    return not LINUX and platform.machine() == "arm64" and open(exe, "rb").read(8)[4:] == b"\x07\0\0\1"

def leave(k): # an answer has come, so nothing is lost. A connection that is closed the usual way keeps its port for 30 s, and a Mac has 16,000 of them
    if k.sock: k.sock.setsockopt(socket.SOL_SOCKET, socket.SO_LINGER, struct.pack("ii", 1, 0))
    k.close()

def at_once(n, f):
    out = [None] * n
    def run(i):
        try: out[i] = f(i)
        except Exception as e: out[i] = e
    ts = [threading.Thread(target=run, args=(i,)) for i in range(n)]; [t.start() for t in ts]; [t.join() for t in ts]; return out

def kinds(answers): return {x[0] if isinstance(x, tuple) else None if isinstance(x, http.client.RemoteDisconnected) else repr(x) for x in answers} # None: the connection was closed without an answer

class Load:
    """Clients that add items and count one up; `done` holds what was answered."""
    def __init__(self, s, n=6, big=False): self.s, self.done, self.bumps, self.other, self.stop, self.big = s, [], 0, [], False, big; self.lock = threading.Lock(); self.ts = [threading.Thread(target=self.run, args=(i,)) for i in range(n)]; [t.start() for t in self.ts]
    def run(self, i):
        c = self.s.conn(); k = 0; tag = os.urandom(4).hex(); r = random.Random(tag)
        while not self.stop:
            k += 1; key = f"{tag}-{k}"
            try:
                if self.big and r.random() < .1: a = self.s.ask("POST", f"/big?key={key}&size={r.choice([70000, 1048000, 1048576, 1500000, 3000000])}", {}, c)
                elif i == 0: a = self.s.ask("POST", "/bump/1", {}, c); key = None
                else: a = self.s.add(key, c, "t" * r.choice([0, 10, 300, 5000]))
            except (OSError, http.client.HTTPException): return
            with self.lock:
                if a[0] in (200, 201): self.done.append(key) if key else setattr(self, "bumps", max(self.bumps, int(a[1])))
                else: self.other.append(a)
    def end(self): self.stop = True; [t.join() for t in self.ts]

def holds(s, load, what):
    now = s.items(); lost = [k for k in load.done if k not in now]
    check(not lost, f"{what}: {len(lost)} of {len(load.done)} answered items are lost", lost[:5])
    check(not load.bumps or now.get("one", 0) in (load.bumps, load.bumps + 1), f"{what}: the counter", now.get("one"), load.bumps)
    return len(load.done)

# --- the tests: exe, test build, workers ---

def order(exe, test, w):
    """With an fsync of 300 ms: nothing that tells of a change leaves before the change is on the disk. The disk itself says when that was."""
    told = []
    class Other(http.server.BaseHTTPRequestHandler):
        protocol_version = "HTTP/1.1"
        def do_POST(self):
            told.append((time.time(), int(self.rfile.read(int(self.headers["Content-Length"]))))); self.send_response(200); self.send_header("Content-Length", "2"); self.end_headers(); self.wfile.write(b"ok")
        def log_message(self, *a): pass
    other = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Other); threading.Thread(target=other.serve_forever, daemon=True).start(); port = other.server_address[1]
    d = folder("order"); s = Server(test, d, w, ZEPTO_TEST_SYNC_MS=300, ZEPTO_TEST_SYNC_LOG=d + ".synced"); s.add("first")
    s.ask("POST", f"/tell?port={port}", {})  # from here on the connection to the other service is open
    for i in range(3):
        told.clear(); start = time.time(); when = {}
        def one(k):
            time.sleep([0, .05, .1, .1, .1][k]); a = s.add(f"a{i}{k}") if k < 2 else s.ask("POST", f"/tell?port={port}", {}) if k == 2 else s.ask("GET", "/events") if k == 3 else s.ask("GET", "/items"); when[k] = time.time(); return a
        a = at_once(5, one); n = 2 * i + 3
        check([x[0] for x in a] == [201, 201, 200, 200, 200], f"{w}: answers while the disk is slow", a)
        text, synced = open(s.file, "rb").read(), list(struct.iter_unpack("qq", open(d + ".synced", "rb").read())); end = [text.find(b"\n", text.find(f'"a{i}{k}"'.encode())) + 1 if f'"a{i}{k}"'.encode() in text else float("inf") for k in (0, 1)]
        disk = [min((ms / 1000 for ms, size in synced if size >= e), default=float("inf")) for e in end]; first, second = sorted(disk) # when each of the two was on the disk
        for k in (0, 1): check(when[k] >= disk[k], f"{w}: change {k} is answered {disk[k] - when[k]:.3f} s before it is on the disk")
        for what, count, at in (("fetch", told[0][1], told[0][0]), ("stream", int(re.search(r"data: (\d+)", a[3][1])[1]), when[3]), ("answer", len(json.loads(a[4][1])), when[4])):
            if count >= n - 1: check(at >= first, f"{w}: a {what} told of the first item {first - at:.3f} s too early")
            if count >= n: check(at >= second, f"{w}: a {what} told of the second item {second - at:.3f} s too early")
        last = max(when.values()); check(sum(start < ms / 1000 <= last for ms, _ in synced) <= 3, f"{w}: at most three fsyncs", start, last, synced); check(last - second < .9, f"{w}: an answer waits though the disk has all", last - second)
    a = at_once(20, lambda i: (s.add(f"b{i}"), time.time())); check(all(x[0][0] == 201 for x in a), f"{w}: 20 at once", a); s.stop(); other.shutdown()

def failing(exe, test, w):
    """fsync fails while requests wait, also when the lost lines are to be cut off for good, and works again. Nobody can say that such a change did not happen: it gets no answer."""
    flag = BOX + f"/fails{w}"; d = folder("failing"); s = Server(test, d, w, ZEPTO_TEST_FSYNC=flag, ZEPTO_TEST_SYNC_MS=30); s.add("one"); s.add("two")
    for i in range(3):
        open(flag, "w").close(); a = at_once(8, lambda k: s.add(f"lost{i}{k}")); check(kinds(a) <= {None, 503} and None in kinds(a), f"{w}: the disk fails", a)
        check(s.items().keys() == {"one", "two"} | {f"back{k}" for k in range(i)}, f"{w}: only what is stored can be read", s.items())
        a = s.add("no"); check(a[0] == 503, f"{w}: 503 while the disk fails", a); os.remove(flag)
        a = s.add(f"back{i}"); check(a == (201, str(3 + i)), f"{w}: the disk works again, and ids have no gap", a)
    a = at_once(8, lambda k: s.add(f"more{k}")); check(sorted(int(x[1]) for x in a) == list(range(6, 14)), f"{w}: ids afterwards", a)
    before = s.items(); s.kill(); s = Server(test, d, w); check(s.items() == before, f"{w}: the same after a restart"); s.stop()

def once(exe, test, w):
    """fsync fails once. What was refused is cut off for good before anybody hears of it, and the next change is stored."""
    flag = BOX + f"/once{w}"; d = folder("once"); s = Server(test, d, w, ZEPTO_TEST_FSYNC=flag, ZEPTO_TEST_SYNC_MS=30); s.add("one"); have = {"one"}; n = 0
    for i in range(4): # an index that is built while the line is on its way goes back with it
        with open(flag + "-", "w") as f: f.write("once")
        os.rename(flag + "-", flag); a = at_once(2, lambda k: (time.sleep(.01 * k), s.ask("GET", "/with/0") if k else s.add(f"w{i}"))[1]); check(a[0][0] == 500, f"{w}: the disk fails while an index is built", a)
        a = s.ask("GET", "/with/0"); check(a == (200, '["one"]'), f"{w}: found by the index after the disk has failed", a)
    for i in range(6):
        with open(flag + "-", "w") as f: f.write("once")
        os.rename(flag + "-", flag); a = at_once(8, lambda k: s.add(f"x{i}{k}")); check(kinds(a) <= {500, 201} and 500 in kinds(a), f"{w}: the disk fails once", a)
        have |= {f"x{i}{k}" for k in range(8) if a[k][0] == 201}; check(s.items().keys() == have, f"{w}: what is answered can be read, and nothing else", s.items(), have)
        with open(flag + "-", "w") as f: f.write("once") # changes of the same row, and others between them; only the first ones are on the disk
        os.rename(flag + "-", flag); a = at_once(16, lambda k: s.add(f"z{i}{k}") if k % 4 else s.ask("POST", "/bump/1")); have |= {f"z{i}{k}" for k in range(16) if k % 4 and a[k][0] == 201}; check(kinds(a) <= {500, 200, 201} and 500 in kinds(a), f"{w}: the disk fails while a row changes", a)
        n += sum(x[0] == 200 for x in a if isinstance(x, tuple)); check(s.items()["one"] == n and s.items().keys() == have, f"{w}: as many changes as were answered", s.items()["one"], n, a)
        a = s.add(f"y{i}"); have.add(f"y{i}"); check(a[0] == 201, f"{w}: the next one is stored", a)
    check("the journal process has ended" not in s.said() and len(children(s.p.pid)) == min(w, 2), f"{w}: the journal process is still there", s.said())
    s.kill(); s = Server(test, d, w); check(s.items().keys() == have and s.items()["one"] == n, f"{w}: the same after a restart", s.items(), have, n); s.stop()

def piles(exe, test, w):
    """Values of all sizes, up to those that have a piece of memory of their own, are read, changed, undone and deleted."""
    d = folder("piles"); s = Server(exe, d, w); want = {}
    def look(what): a = s.ask("GET", "/piles"); check(a[0] == 200 and json.loads(a[1]) == [[len(v), v[0] if v else -1, sum(v)] for v in want.values()], f"{w}: {what}", a, s.said())
    for n in (3, 5000, 100000, 700000):
        i = int(s.ask("POST", f"/piles?name=p{n}&n={n}")[1]); want[i] = list(range(n)); look(f"{n} numbers")
        for how in ("add", "more", "undo", "add", "add", "none", "gone") if n % 200000 else ("add", "undo", "more"):
            a = s.ask("POST", f"/piles/{i}?how={how}"); check(a[0] == (418 if how == "undo" else 200), f"{w}: {how}, {n} numbers", a, s.said())
            if how == "add": want[i][0] += 1
            if how == "more": want[i].append(1)
            if how == "none": want[i] = []
            if how == "gone": del want[i]
            look(f"after {how}, {n} numbers")
    s.kill(); s = Server(exe, d, w); look("after a restart"); s.stop()

def journal_killed(exe, test, w):
    if not w: return
    total = 0
    for i in range(ROUNDS):
        d = folder("jk"); s = Server(exe, d, w); s.add("one"); l = Load(s, big=i % 2); time.sleep(random.random() * .5); os.kill(s.kids[0], 9); time.sleep(.3); l.end()
        check(not l.other, "answers after the journal process was killed", l.other[:3]); total += holds(s, l, "journal process killed")
        check("the journal process has ended" in s.said() and s.said().count("\n") == 1, "the log says it once", s.said())
        if i % 2: s.kill()
        else: s.stop()
        s = Server(exe, d, w); holds(s, l, "journal process killed, after a restart"); s.stop()
    return f"{total} answers"

def server_killed(exe, test, w):
    d = folder("sk"); s = Server(exe, d, w); s.add("one"); total = 0; slow = 0; done = []
    for i in range(ROUNDS * 2):
        l = Load(s, big=i % 2); time.sleep(.05 + random.random() * .4); s.kill(); l.end(); t = time.time()
        old = s; s = Server(exe if i % 3 else test, d, w if i % 4 else MANY - w); slow = max(slow, time.time() - t); old.gone(); done += l.done; l.done = done; total = holds(s, l, "server killed")
    s.stop(); return f"{total} answers, start after a kill at most {slow:.2f} s"

def big_lines(exe, test, w):
    """Lines longer than the ring between short ones, and the data after a restart."""
    d = folder("big"); s = Server(test, d, w, ZEPTO_TEST_SYNC_MS=20); s.add("one"); sizes = [10, 1048400, 1048576, 1048600, 5, 2500000, 9000000, 0, 1048500, 1, 3000000, 3000000]
    a = at_once(len(sizes), lambda i: s.ask("POST", f"/big?key=k{i}&size={sizes[i]}", {})); check(all(x[0] == 200 for x in a), f"{w}: big lines", a)
    want = {int(x[1]): z for x, z in zip(a, sizes)}; got = lambda: {i: int(s.ask("GET", f"/len/{i}")[1]) for i in want}
    check(got() == want, f"{w}: big rows"); s.stop(); s = Server(exe, d, w); check(got() == want, f"{w}: big rows after a restart"); s.stop()

def no_line(exe, test, w):
    """Every seventh change is not stored, because memory or the disk is full at that moment: nobody sees anything of it, and it can be made again."""
    d = folder("line"); s = Server(test, d, w, ZEPTO_TEST_LINE=7, ZEPTO_TEST_PASS=1); end = time.time() + ROUNDS ** .5
    def one(k):
        c = s.conn(); mine = {}; lost = [0, 0]; i = 0
        while time.time() < end or i < 60:
            i += 1; key = f"k{k}-{i}"
            while (a := s.ask("POST", "/items", {"key": key, "text": "t"}, c))[0] != 201: assert a[0] == 500, a; lost[0] += 1
            id = a[1]; n = 0
            for _ in range(5):
                a = s.ask("POST", f"/bump/{id}", {}, c); assert a[0] == 500 or a == (200, str(n + 1)), (a, n); n += a[0] == 200; lost[1] += a[0] != 200
                a = s.ask("GET", f"/n/{id}", None, c); assert a == (200, str(n)), (a, n)
            mine[key] = n
        return mine, lost
    a = at_once(8, one); check(all(isinstance(x, tuple) for x in a), f"{w}: clients", [x for x in a if not isinstance(x, tuple)][:1])
    all_ = {k: n for x in a if isinstance(x, tuple) for k, n in x[0].items()}; lost = [sum(x[1][i] for x in a if isinstance(x, tuple)) for i in (0, 1)]; now = s.items(); check(now == all_ and min(lost) > 20, f"{w}: the rows", len(now), len(all_), lost)
    s.stop(); s = Server(exe, d, w); now = s.items(); check(now == all_, f"{w}: the rows after a new start", len(now), len(all_)); s.stop(); return f"{len(all_)} rows, {lost} changes were not stored"

def rewritten(exe, test, w):
    """The file is written anew under load, three times (however slow the disk is), and the server is killed at some moment."""
    d = folder("re"); s = Server(exe, d, w); s.add("one"); most = 0; anew = 0; size = 0; end = time.time() + 90; c = [s.conn() for _ in range(64)]; done = [0]; go = lambda: anew < 3 and time.time() < end
    def bump(k):
        best = 0
        while go(): a = s.ask("POST", "/bump/1", {}, c[k]); assert a[0] == 200, a; best = max(best, int(a[1])); done[0] += 1
        return best
    seen = []
    def look():
        nonlocal anew, size
        while go():
            n = os.path.getsize(s.file); anew += n < size; size = n; time.sleep(.002)
    t = threading.Thread(target=look); t.start(); best = at_once(64, bump); t.join(); check(all(isinstance(b, int) for b in best), f"{w}: counting", best); most = max(best); s.kill()
    s = Server(exe, d, w); n = s.items()["one"]; check(n in (most, most + 1), f"{w}: the counter after {anew} new files", n, most); s.stop()
    check(anew >= 3, f"{w}: the file was written anew three times", anew, most)
    return f"{most} changes, {anew} new files"

def stopped(exe, test, w):
    """SIGTERM under load: what was answered is stored, nobody is left, and the folder is free at once."""
    d = folder("st"); s = Server(exe, d, w); s.add("one"); done = []
    for i in range(ROUNDS): l = Load(s); time.sleep(random.random() * .3); s.stop(); l.end(); s = Server(exe, d, w); done += l.done; l.done = done; holds(s, l, "stopped")
    a = None
    try: a = s.ask("POST", "/leave?key=last", {})
    except (OSError, http.client.HTTPException): pass
    check(s.p.wait(10) == 3 and a is None, f"{w}: exit(3) in a route", a, s.p.returncode); s.gone(); s = Server(exe, d, w); check(set(done) <= s.items().keys(), f"{w}: after exit"); s.stop()
    s = Server(exe, d, w); t = time.time(); r = subprocess.run([exe, str(s.port + 1), d], env={**os.environ, "ZEPTO_WORKERS": str(w)}, capture_output=True, text=True, timeout=60); took = time.time() - t
    check(r.returncode == 1 and "another program is running" in r.stderr, f"{w}: a second one", r); check(took < 2, f"{w}: a second one gives up at once", took); s.stop(); return f"a second one gives up after {took:.1f} s"

def bell(exe, test, w):
    """Lines that fill the ring all the time: a route takes the byte of the bell that the loop has been told of. Once both slept for ever."""
    s = Server(exe, folder("bell"), w); end = time.time() + 6; n = [0]
    def run(i):
        c = s.conn(); k = 0; c.timeout = 20
        while time.time() < end: k += 1; a = s.add(f"{i}-{k}", c, "t" * 40000); assert a[0] == 201, a; n[0] += 1
        return True
    a = at_once(64, run); check(a == [True] * 64, f"{w}: 64 clients with lines of 40 KB", [x for x in a if x is not True][:3]); s.kill() if any(x is not True for x in a) else s.stop(); return f"{n[0]} answers"

def used(pid):
    if LINUX: x = open(f"/proc/{pid}/stat").read().rsplit(")", 1)[1].split(); return (int(x[11]) + int(x[12])) / os.sysconf("SC_CLK_TCK")
    m, x = subprocess.run(["ps", "-o", "cputime=", "-p", str(pid)], capture_output=True, text=True).stdout.strip().rsplit(":", 1); return 60 * int(m.split(":")[-1]) + float(x)

def gone(exe, test, w):
    """The disk stands still while clients leave, say that they send no more, or go on asking. That costs no processor time and no memory without end."""
    if not w: return
    s = Server(exe, folder("gone"), w); s.add("one"); add = lambda k: (b := json.dumps({"key": k, "text": ""})) and f"POST /items HTTP/1.1\r\nHost: x\r\nContent-Length: {len(b)}\r\n\r\n{b}".encode()
    c = {k: socket.create_connection(("127.0.0.1", s.port), timeout=20) for k in ("stays", "closes", "resets", "half", "asks", "last", "stream")}; c["stream"].sendall(b"GET /ticks HTTP/1.1\r\nHost: x\r\n\r\n"); time.sleep(.1); os.kill(s.kids[0], signal.SIGSTOP)
    try:
        for k in c:
            if k != "stream": c[k].sendall(add(k) if k != "last" else add(k).replace(b"Host: x", b"Host: x\r\nConnection: close") + add("not taken"))
        time.sleep(.3); c["closes"].close(); c["stream"].close(); c["resets"].setsockopt(socket.SOL_SOCKET, socket.SO_LINGER, struct.pack("ii", 1, 0)); c["resets"].close(); c["half"].shutdown(socket.SHUT_WR)
        c["asks"].settimeout(1); one = b"GET /items HTTP/1.1\r\nHost: x\r\n\r\n"; sent = 0
        try:
            while sent < 200_000 * len(one): sent += c["asks"].send((one * 200)[sent % len(one):])
        except socket.timeout: pass
        asked = sent // len(one)
        time.sleep(.3); t = used(s.p.pid); time.sleep(1.5); t = used(s.p.pid) - t; mb = int(subprocess.run(["ps", "-o", "rss=", "-p", str(s.p.pid)], capture_output=True, text=True).stdout) / 1024 if not LINUX else int(re.search(r"VmRSS:\s*(\d+)", open(f"/proc/{s.p.pid}/status").read())[1]) / 1024
    finally: os.kill(s.kids[0], signal.SIGCONT)
    check(t < .15, f"the server computes for {t:.2f} of 1.5 s while the disk stands still"); check(asked < 200_000 and mb < 100, "a connection may ask on without end", asked, mb); c["asks"].settimeout(20)
    end = lambda: c["asks"].sendall((one[sent % len(one):] if sent % len(one) else b"") + one.replace(b"Host: x", b"Host: x\r\nConnection: close")); t = threading.Thread(target=end); t.start(); got = b""; n = 0
    try:
        while (b := c["asks"].recv(1 << 20)): n += (got + b).count(b"HTTP/1.1 ") - got.count(b"HTTP/1.1 "); got = (got + b)[-20:]
    except socket.timeout: pass
    t.join(); want = 1 + sent // len(one) + (sent % len(one) > 0) + 1; check(n == want, "the server listens again, and every request behind the slow one has its answer", n, want)
    for k in ("stays", "half", "last"): a = c[k].recv(4000); check(a.startswith(b"HTTP/1.1 201"), f"the answer of `{k}`", a[:200])
    check(s.items().keys() == {"one", "stays", "closes", "resets", "half", "asks", "last"}, "what is stored", s.items()); s.stop(); return f"{asked} requests until it did not listen, {mb:.0f} MB"

def mixed(exe, test, w):
    """Room can be reserved for some lines and not for others: the ring and the server itself write in turn."""
    if not w: return
    total = 0
    for i in range(ROUNDS):
        d = folder("mixed"); s = Server(test, d, w, ZEPTO_TEST_NO_ROOM=3, ZEPTO_TEST_SYNC_MS=3 * (i % 3)); s.add("one"); l = Load(s, big=i % 2); time.sleep(.3)
        if i % 4 == 1: os.kill(s.kids[0], 9)
        elif i % 4 == 3: s.kill()
        time.sleep(.1); l.end(); total += holds(s, l, "mixed") if i % 4 != 3 else 0; s.kill(); s = Server(exe, d, w); holds(s, l, "mixed, after a restart"); s.stop()
    return f"{total} answers"

def twice(exe, test, w):
    """Two failures, one after the other. Once the service answered 503 for ever afterwards."""
    if not w: return
    for how in ("the process dies", "the file cannot be opened again"):
        flag = BOX + "/twice"; d = folder("twice"); s = Server(test, d, w, ZEPTO_TEST_FSYNC=flag); s.add("one"); open(flag, "w").close(); a = at_once(1, lambda i: s.add("two")); check(kinds(a) == {None}, f"{how}: the disk fails", a)
        if how == "the process dies": os.kill(s.kids[0], 9); time.sleep(.2)
        else: os.chmod(s.file, 0)
        os.remove(flag); a = [s.add(f"a{i}")[0] for i in range(2)]; os.chmod(s.file, 0o600); a += [s.add(f"b{i}")[0] for i in range(4)]
        if how == "the process dies" or os.getuid(): check("the journal process has ended" in s.said(), f"{how}: the log says so", s.said())
        check(a == [201] * 6, f"{how}: the disk works again", a); s.stop(); s = Server(exe, d, w); check(len(s.items()) == 7, f"{how}: after a restart", s.items()); s.stop()

def closed(exe, test, w):
    """Started without stdin, stdout and stderr (`<&- >&-`): the lock of the folder must not be one of them, or the journal process gives it up."""
    if not w: return
    d = folder("closed"); s = Server(test, d, w, pre=("sh", "-c", 'exec "$@" <&- >&-', "x"), ZEPTO_TEST_SYNC_MS=20); s.add("one"); os.kill(s.kids[0], signal.SIGSTOP); t = threading.Thread(target=lambda: at_once(1, lambda i: s.add("old"))); t.start(); time.sleep(.2); s.kill()
    try: r = subprocess.run([exe, str(s.port + 1), d], env={**os.environ, "ZEPTO_WORKERS": str(w)}, capture_output=True, text=True, timeout=30); check("another program is running" in r.stderr, "a second server while the old journal process writes", r)
    except subprocess.TimeoutExpired: check(False, "a second server starts while the old journal process still writes")
    finally: os.kill(s.kids[0], signal.SIGCONT)
    t.join(); s.gone(); s = Server(exe, d, w); check({"one"} <= s.items().keys() <= {"one", "old"}, "what is there", s.items()); s.stop()

def full(exe, test, w):
    """A disk that is really full (Linux: /dev/shm): only the request that finds it full fails."""
    if not LINUX or os.statvfs("/dev/shm").f_bavail * 4096 > 1 << 30: return "not here"
    d = tempfile.mkdtemp(prefix="workers-full-", dir="/dev/shm"); fill = d + ".fill"
    try:
        s = Server(exe, d + "/data", w) if os.mkdir(d + "/data") is None else None; s.add("one"); v = os.statvfs(d)
        with open(fill, "wb") as f: f.write(b"x" * (v.f_bavail * v.f_bsize - 600000))
        n = 0; keys = ["one"]
        while n < 400:
            a = s.add(f"f{n}", text="y" * 5000); n += 1
            if a[0] == 201: keys.append(f"f{n - 1}")
            else: break
        check(a[0] == 500 and n > 20, f"{w}: the disk is full", a, n); check(list(s.items()) == keys, f"{w}: the others stay")
        a = [s.add(f"g{i}", text="z" * 5000) for i in range(3)]; check(all(x[0] in (500, 503) for x in a) and s.items(), f"{w}: still full", a)
        os.remove(fill); a = s.add("room"); check(a[0] == 201, f"{w}: room again", a); keys.append("room"); s.kill(); s.gone(); s = Server(exe, d + "/data", w); check(list(s.items()) == keys, f"{w}: after a restart", len(keys)); s.stop()
        return f"{n} lines until it was full"
    finally: shutil.rmtree(d, ignore_errors=True); shutil.rmtree(d + "/data", ignore_errors=True); [os.remove(x) for x in (fill, d + "/data.log") if os.path.exists(x)]

# --- several processes: w is the number that serve ---

def readers(s): return children(s.kids[1])

class Reads:
    """Clients that read while others change: no answer may be wrong, but a connection may break. `least` is what every later answer must show."""
    def __init__(self, s, n=8): self.s, self.wrong, self.n, self.broken, self.stop, self.least, self.hold, self.idle = s, [], 0, 0, False, 0, False, set(); self.ts = [threading.Thread(target=self.run, args=(i,), daemon=True) for i in range(n)]; [t.start() for t in self.ts]
    def run(self, i):
        c = self.s.conn(); c.timeout = 20; best = 0
        while not self.stop:
            if self.hold: self.idle.add(i); time.sleep(.002); continue
            least = self.least; path = ("/n/1", "/slow/1?millions=1", "/len/1")[i % 3]
            try: a = self.s.ask("GET", path, None, c)
            except (OSError, http.client.HTTPException): self.broken += 1; c.close(); c = self.s.conn(); c.timeout = 20; time.sleep(.002); continue
            self.n += 1; got = json.loads(a[1]) if a[0] == 200 else a
            if a[0] != 200 or i % 3 == 0 and got < max(best, least) or i % 3 == 1 and (got[0] != got[1] or got[0] < least or got[2] != 0): self.wrong.append((path, a, best, least))
            elif i % 3 == 0: best = got
    def end(self): self.stop = True; [t.join() for t in self.ts]; return self.n
    def quiet(self, do): # while none of them asks; their connections stay
        self.idle.clear(); self.hold = True; end = time.time() + 20
        while len(self.idle) < len(self.ts) and time.time() < end: time.sleep(.002)
        check(len(self.idle) == len(self.ts), "the clients rest", self.idle); do(); self.hold = False

def who(s, c=None): # which process has answered (with ZEPTO_TEST_POS)
    k = c or s.conn(); k.request("GET", "/n/1"); r = k.getresponse(); r.read(); c or k.close(); return int(r.headers["X-Who"])

def all_answer(s, w): # each reader has a request. Not beside clients that ask: a reader that is in a route leaves new connections to the others
    end = time.time() + 5; seen = set(); all = [] # these stay open: a new connection goes to who has the fewest
    while time.time() < end and len(seen - {0}) < w - 1 and len(all) < 200: all.append(s.conn()); seen.add(who(s, all[-1]))
    [c.close() for c in all]; check(seen - {0} == set(range(1, w)), "each reader answers", seen, len(all))

def slow_ones(s, n, millions): # that many slow routes at the same time, each in a reader of its own
    out = []; t = threading.Thread(target=lambda: out.extend(at_once(n, lambda _: s.ask("GET", f"/slow/1?millions={millions}"))), daemon=True); t.start(); time.sleep(.3); return t, out

def held(exe, test, w):
    """What nobody looks at any more goes: beside readers that rest, after readers have died in a route, and when nobody replaces those."""
    if w < 2: return
    s = Server(test, folder("held"), w, ZEPTO_MEMORY="64M", ZEPTO_TEST_POS="1"); n = 0
    for i in range(10): s.add(f"k{i}"); s.ask("POST", f"/text/{i + 1}?size=3000000", {})
    def change(what): # each of the large rows twice: with an old version of all of them there is no room
        nonlocal n; a = []
        for i in range(20): n += 1; a.append(s.ask("POST", f"/text/{i % 10 + 1}?size={3000000 + n}", {}))
        check(all_ok(a), what, sum(x[0] != 200 for x in a), [x for x in a if x[0] != 200][:1])
    all_answer(s, w); change("changes beside readers that rest")
    t, out = slow_ones(s, w - 1, 100000); old = readers(s); [os.kill(k, 9) for k in old]; t.join(); end = time.time() + 5
    while time.time() < end and (len(now := readers(s)) < w - 1 or set(now) & set(old)): time.sleep(.01)
    check(not kinds(out) & {200}, "the slow routes have ended with their readers", out); change("changes after the death of readers that looked at the version before")
    all_answer(s, w); change("changes beside new readers that rest"); os.kill(s.kids[1], 9); time.sleep(.1); old = [k for k in now if alive(k)]
    t, out = slow_ones(s, w - 1, 100000); [os.kill(k, 9) for k in old]; t.join(); time.sleep(.2); change("changes after the death of readers that nobody replaces")
    check(who(s) == 0, "main answers alone"); s.stop(); return f"{n} changes of 3 MB beside 30 MB of rows"

def count_up(s, r, n):
    c = s.conn()
    for _ in range(n): a = s.ask("POST", "/bump/1", {}, c); assert a[0] == 200, a; r.least = int(a[1])

def readers_killed(exe, test, w):
    """A reader ends at any moment: its connections break, another one comes at once, no answer is wrong, and what it held of the shared memory is free again."""
    if w < 2: return
    s = Server(test, folder("rk"), w, ZEPTO_MEMORY="64M", ZEPTO_TEST_POS="1"); s.add("one"); s.add("large"); r = Reads(s); slowest = 0
    for i in range(ROUNDS * 2):
        if i == 0: time.sleep(1.1) # one that has lived for more than a second is replaced on another path
        if i != 1: count_up(s, r, 100) # and once two die one after the other
        old = readers(s); victims = random.sample(old, 1 if i % 3 else len(old)); [os.kill(k, (9, 6)[i % 2]) for k in victims]; t = time.time()
        while time.time() < t + 5 and (len(now := readers(s)) != w - 1 or set(now) & set(victims)): time.sleep(.005)
        check(len(now) == w - 1 and not set(now) & set(victims), "a new reader in the place of the one that ended", old, victims, now); slowest = max(slowest, time.time() - t)
        if i: r.quiet(lambda: all_answer(s, w)); time.sleep(random.random() * .1)
    a = [s.ask("POST", f"/text/2?size={3000000 + i}", {}) for i in range(60)]; check(all_ok(a), "180 MB of changes: nobody who has died holds old versions", [x for x in a if x[0] != 200][:2], s.said()[-300:])
    n = r.end(); check(not r.wrong, "answers of readers", r.wrong[:3]); check(s.said().count("was ended by signal") >= ROUNDS * 2, "the log says so", s.said()); s.kids = s.family(w); s.stop(); return f"{n} reads, {r.broken} broken, a new one after at most {slowest * 1000:.0f} ms"

def template_killed(exe, test, w):
    """The process that starts readers ends: the service goes on, also when the readers end one after the other, and stops as it should."""
    if w < 2: return
    s = Server(test, folder("tk"), w, ZEPTO_MEMORY="64M"); s.add("one"); s.add("large"); r = Reads(s); count_up(s, r, 50); all = readers(s); os.kill(s.kids[1], 9)
    for k in all: count_up(s, r, 50); os.kill(k, 9)
    count_up(s, r, 50); time.sleep(.2); a = [s.ask("POST", f"/text/2?size={3000000 + i}", {}) for i in range(60)]; check(all_ok(a), "180 MB of changes: nobody who has died holds old versions", [x for x in a if x[0] != 200][:2], s.said()[-300:])
    n = r.end(); check(not r.wrong and s.ask("GET", "/n/1") == (200, str(50 * (len(all) + 2))), "answers", r.wrong[:3]); check(s.said().count("none of them is replaced") == 1, "the log says so once", s.said()); s.stop(); return f"{n} reads, {r.broken} broken"

def all_ok(a): return all(x[0] in (200, 201) for x in a)

def slow_holds(exe, test, w):
    """A reader looks at one version for seconds, while the same row is changed again and again: it sees what it saw, and only that version stays in memory."""
    if w < 2: return
    s = Server(test, folder("slow"), w, ZEPTO_MEMORY="64M"); s.add("one"); s.ask("POST", "/text/1?size=3000000", {}); out = []; n = 0
    t = threading.Thread(target=lambda: out.append(at_once(2, lambda k: (*s.ask("GET", f"/slow/1?millions={(200, 400)[k]}"), time.time() - t0)))); t0 = time.time(); t.start(); time.sleep(.2); a = []
    while t.is_alive() or n < 60: n += 1; a.append(s.ask("POST", f"/text/1?size={3000000 + n}", {})); time.sleep(.01)
    took = time.time() - t0; t.join(); seen = [x[0] == 200 and json.loads(x[1]) for x in out[0]]; check(all(x and x[:2] == [0, 0] and x[2] >= 3000000 and x[3] == 0 for x in seen) and 3000000 in (seen[0][2], seen[1][2]), "what the slow routes have seen", out); check(all_ok(a), "changes beside a slow reader", [x for x in a if x[0] != 200][:2], len(a)); s.stop(); return f"{n} changes of 3 MB in {took:.1f} s, a slow route of {out[0][1][2]:.1f} s"

def early(port): # only until somebody listens: the stop comes while the processes begin
    end = time.time() + 20
    while time.time() < end:
        try: socket.create_connection(("127.0.0.1", port), 5).close(); return []
        except ConnectionError: time.sleep(.0002)

def first_ones(exe, test, w):
    """Clients that are there before the readers are. Once a connection that came to a reader together with its first message had no answer."""
    if w < 2: return
    most = 0
    for i in range(20 * ROUNDS):
        d = folder("first"); port = free_port(); p = subprocess.Popen([test, str(port), d], env={**os.environ, "ZEPTO_WORKERS": str(w), "ZEPTO_TEST_PASS": "1"}, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL); s = Server.__new__(Server); s.port, s.p = port, p; servers.append(s); end = time.time() + 20
        def one(k):
            while time.time() < end:
                c = http.client.HTTPConnection("127.0.0.1", port, timeout=5); t = time.time()
                try: a = s.ask("GET", "/health", None, c); return a[0], time.time() - t
                except ConnectionError: time.sleep(.001)
        a = at_once(6, one) if i % 2 else early(port); check(i % 2 == 0 or kinds(a) == {200}, "the first requests of all", a); most = max([most] + [x[1] for x in a if isinstance(x, tuple)]); p.terminate(); r = p.wait(20); check(r == 0, "the end", r)
    return f"{20 * ROUNDS} starts, the first answers after at most {most * 1000:.0f} ms"

def memory_of(s): # MB of all processes together: what several have counts once (Linux), or in each one that looks at it
    kb = 0
    if not LINUX:
        for k in (s.p.pid, *s.kids): b = (ctypes.c_uint64 * 64)(); kb += b[9] / 1024 if ctypes.CDLL("/usr/lib/libproc.dylib").proc_pid_rusage(k, 4, ctypes.byref(b)) == 0 else 0
        return kb / 1024
    for k in {s.p.pid, *s.kids, *(readers(s) if len(s.kids) > 1 else ())}:
        try: kb += int(re.search(r"Pss:\s*(\d+)", open(f"/proc/{k}/smaps_rollup").read())[1])
        except OSError: pass
    return kb / 1024

def limited(exe, test, w):
    """One limit for all processes: tables that fill 5/8 of it, and routes that need an eighth each. What one process can do, several can, too, and none gets more than the limit allows."""
    out = []
    for n in (MANY, 1, 0) if w else ():
        s = Server(test, folder("limited"), n, ZEPTO_MEMORY="64M", ZEPTO_TEST_COUNTS=1); s.add("one")
        for i in range(40): a = s.add(f"k{i}", text="t" * 1000000); assert a[0] == 201, a
        end = time.time() + (4 if n > 1 else 2) * ROUNDS ** .5; most = [0]; good = [0, 0]; other = []
        def one(k):
            c = s.conn(); i = 0
            while time.time() < end:
                i += 1; a = s.ask("GET", f"/heap/1?mb=8", None, c) if k > 1 else s.ask("POST", f"/text/{2 + i % 40}?size={1000000 + i}", {}, c); good[k > 1] += a[0] == 200
                if a[0] != 200: other.append((k > 1, a))
        def look():
            while LINUX and time.time() < end: most[0] = max(most[0], memory_of(s)); time.sleep(.02)
        t = threading.Thread(target=look); t.start(); a = at_once(8, one); t.join(); check(a == [None] * 8, f"{n}: clients", a); check(most[0] < 64 * 20 / 16 + 8, f"{n}: more memory than the limit allows: {most[0]:.0f} MB")
        check(not n or (len(other) - 9) * (200 if n > 1 else 50) < sum(good), f"{n}: {len(other)} of {sum(good)} refused", other[:2]); s.stop(); held = re.findall(r"held (\d+) KB", s.said()); left = sum(int(x) for x in re.findall(r"process [1-9]\d*: .*?left (\d+)", s.said())); check(left < 10 or left * 8 < good[1], f"{n}: a route that has found no room in readers {left} times is still tried there"); out.append(f"{n}: {good[0]} changes, {good[1]} reads, {len(other)} refused, {left} left, {most[0]:.0f} MB, KB of each at most: {held}, {''.join(re.findall('the tables: .*', s.said()))}")
    return "; ".join(out)

def starved(exe, test, w):
    """Little memory, and processes that have no core for 100 ms again and again: who asks for memory waits for them, and they do not wait for each other."""
    if w < 2: return
    s = Server(test, folder("starved"), MANY, ZEPTO_MEMORY="64M", ZEPTO_TEST_COUNTS=1); s.add("one"); a = [s.add(f"k{i}", text="t" * 1000000) for i in range(40)]; check(all_ok(a), "the rows", a[-1]); pids = [s.p.pid, *readers(s)]; end = time.time() + 3; good = [0, 0]; other = []
    def one(k):
        c = s.conn(); i = 0
        while time.time() < end: i += 1; a = s.ask("GET", "/heap/1?mb=8", None, c) if k > 1 else s.ask("POST", f"/text/{2 + i % 40}?size={1000000 + i}", {}, c); good[k > 1] += a[0] == 200; other.extend([(k > 1, a)] * (a[0] != 200))
    def stops():
        r = random.Random(1)
        while time.time() < end: p = r.choice(pids); os.kill(p, signal.SIGSTOP); time.sleep(.1); os.kill(p, signal.SIGCONT); time.sleep(.02)
    t = threading.Thread(target=stops); t.start(); a = at_once(8, one); t.join(); check(a == [None] * 8, "clients", a); check(good[1] > 20 and len(other) - 2 < sum(good) / 50, f"{len(other)} refused beside", good, other[:1]); s.stop(); return f"{good[0]} changes, {good[1]} reads, {len(other)} refused"

def asked(exe, test, w):
    """Readers that keep what their routes have left behind, until main asks for it: main asks before it refuses a row, or a route of its own."""
    if w < 2: return "" # there are no readers
    out = []; slowest = []
    for i in range(3):
        s = Server(test, folder("asked"), MANY, ZEPTO_MEMORY="64M", ZEPTO_TEST_KEEP=1, ZEPTO_TEST_COUNTS=1); s.add("one"); cs = [s.conn() for _ in range(4 * MANY)]
        a = [s.add(f"k{k}", text="t" * 500000) for k in range(28 + i)]; check(all_ok(a), "the rows", a[:1])
        a = at_once(len(cs), lambda k: s.ask("GET", "/heap/1?mb=6", None, cs[k])[0]); check(set(a) <= {200}, f"{i}: the reads", a)
        c = cs[0]; long = []; a = [] # on one connection: no reader hears of anything because a client comes
        for go in [("POST", "/parts/1?n=150", {})] + [("POST", "/items", {"key": f"l{k}", "text": "t" * 1000000}) for k in range(20)]: t = time.time(); a.append(s.ask(*go, c)); long.append(time.time() - t)
        check(a[0] == (200, "150"), f"{i}: a route of main was refused", a[0]); check(all_ok(a[1:]), f"{i}: 20 more rows of 1 MB", sum(x[0] != 201 for x in a[1:]), a[1:2]); slowest.append(max(long)); s.stop()
        held = [int(x) >> 10 for x in re.findall(r"held (\d+) KB", s.said())]; check(sum(held) > 64, "the readers held too little for this test", held); out.append(sum(held))
    check(sorted(slowest)[1] < .8, "readers that have nothing to do give back at once, and not after a second", slowest)
    return f"{out} MB held at most, the slowest change took {', '.join(f'{x:.2f}' for x in slowest)} s"

def large_bodies(exe, test, w):
    """A request of 5 MB beside readers that keep what their routes have left behind. Main asks them for more several times while it comes, for a larger piece each time."""
    if w < 2: return ""
    s = Server(test, folder("bodies"), MANY, ZEPTO_MEMORY="64M", ZEPTO_TEST_KEEP=1); s.add("one"); a = [s.add(f"k{k}", text="t" * 500000) for k in range(28)]; check(all_ok(a), "the rows", a[:1]); cs = [s.conn() for _ in range(4 * MANY)]; no = []
    for i in range(20):
        a = at_once(len(cs), lambda k: s.ask("GET", "/heap/1?mb=6", None, cs[k])[0]); check(set(a) == {200}, f"{i}: the reads", a)
        try: a = s.ask("POST", "/items", {"key": f"x{i}", "text": "t" * 5000000}, cs[0])
        except OSError as e: a = (0, str(e)); cs[0] = s.conn() # refused in the middle of it
        if a[0] == 201: s.ask("POST", f"/gone/{a[1]}", {}, cs[0])
        else: no.append(a)
    s.stop(); check(not no, f"{len(no)} of 20 refused", no[:1]); return "20 of 5 MB"

def main_gives(exe, test, w):
    """What a route of main has left behind is there for the routes of readers: none of them has to be left to main."""
    if w < 2: return "" # there are no readers
    s = Server(test, folder("gives"), MANY, ZEPTO_MEMORY="64M", ZEPTO_TEST_PASS=1, ZEPTO_TEST_COUNTS=1); s.add("one"); a = [s.add(f"k{k}", text="t" * 1000000) for k in range(36)]; check(all_ok(a), "the rows", a[-1]); a = []
    for i in range(10): a += [*[s.ask("POST", "/parts/1?n=60", {}) for _ in range(7)], s.ask("GET", "/heap/1?mb=6")]
    check(set(x[0] for x in a) == {200}, "the routes", [x for x in a if x[0] != 200][:1]); s.stop(); did = [(int(x), int(y)) for x, y in re.findall(r"answered (\d+), passed on \d+, left (\d+)", s.said())]
    check(sum(x for x, _ in did[1:]) >= 10 and not sum(y for _, y in did[1:]), "readers left routes to main, answered and left", did); return f"held at most {re.findall(r'held (.*?) at most', s.said())}"

def emptied(exe, test, w):
    """Tables that were full and are empty again: what they had is there for the routes of all processes, as soon as they need it."""
    out = []
    for n in (MANY, 1) if w else (0,):
        s = Server(test, folder("emptied"), n, ZEPTO_MEMORY="64M", ZEPTO_TEST_COUNTS=1); s.add("one"); k = 0
        while k < 100 and s.add(f"k{k}", text="t" * 1000000)[0] == 201: k += 1
        full = memory_of(s) if LINUX else 0; a = [s.ask("POST", f"/gone/{i + 2}", {}) for i in range(k)]; check(all_ok(a) and k > 40, f"{n}: {k} rows come and go", [x for x in a if x[0] != 200][:1])
        work = work_for(s, 60); a = [x for y in at_once(4, lambda _: [s.ask("GET", f"/heap/1?mb=11&work={work}") for _ in range(10)]) for x in y]; check(a == [(200, a[0][1])] * 40, f"{n}: large routes afterwards", sum(x[0] != 200 for x in a), [x for x in a if x[0] != 200][:1])
        a = [s.add(f"l{i}", text="u" * 1000000) for i in range(k - 4)]; check(all_ok(a), f"{n}: as many rows once more", sum(x[0] != 201 for x in a), a[-1]); s.stop()
        did = [sum(int(x[i]) for x in re.findall(r"process [1-9]\d*: answered (\d+), passed on \d+, left (\d+)", s.said())) for i in (0, 1)]; check(n == 1 or n == 0 or did[0] >= 15 and did[1] <= 3, f"{n}: readers have room for large routes: answered, left to main", did)
        out.append(f"{n}: {k} rows, {full:.0f} MB, readers answered and left {did}, {''.join(re.findall('the tables: .*', s.said()))}")
    return "; ".join(out)

def streams_hold(exe, test, w):
    """Full tables, and streams that hold memory as long as they run, beside changes and reads: each has only what it uses, so there is room for all."""
    if w < 2: return
    s = Server(test, folder("streams"), MANY, ZEPTO_MEMORY="64M"); s.add("one"); n = 1; good = [0, 0, 0]; bad = [0, 0]; most = 24
    while s.add(f"k{n}", text="t" * 20000)[0] == 201: n += 1
    end = time.time() + 3; ran = threading.Event()
    def one(k):
        c = s.conn(); r = random.Random(k)
        if k < most:
            for go in range(3): # who is refused comes again
                c.request("GET", "/hold?n=4000"); a = c.getresponse()
                if a.status == 200 and a.fp.readline() != b"": good[2] += 1; ran.wait(30); return c.close()
                last = a.status, a.read(200); time.sleep(.1)
            return last
        while time.time() < end:
            i = r.randint(2, n); a = s.ask("GET", f"/pieces/{i}?n=4000", None, c) if k % 2 else s.ask("POST", f"/text/{i}?size=20000", {}, c); (good if a[0] == 200 else bad)[k % 2] += 1
        if k == most: time.sleep(1); ran.set()
    a = at_once(most + 12, one); check(a == [None] * (most + 12) and good[2] == most, f"{good[2]} of {most} streams have begun", [x for x in a if x][:2], s.said()[-300:]); check(good[0] > 50 and good[1] > 50 and bad[0] * 100 < good[0] and not bad[1], "beside them", good, "and refused", bad); s.stop()
    return f"{n} rows, {good[0]} changes, {good[1]} reads"

def large_waits(exe, test, w):
    """Large answers that wait for a slow disk while there is little memory: some are refused, but each request has an answer."""
    out = []
    for n in (MANY, 1) if w else ():
        s = Server(test, folder("lw"), n, ZEPTO_MEMORY="64M", ZEPTO_TEST_SYNC_MS=1000); a = [x for i in range(0, 30, 6) for x in at_once(6, lambda k: s.add(f"k{i + k}", text="t" * 1000000))]; check(all_ok(a), "30 rows of 1 MB", a[:3]); # about 20 answers have to wait at once: that takes a busy machine a while
        end = time.time() + 1.5; short = [n > 1] # one process alone: until one was refused, which takes longer on a busy machine
        def one(k):
            c = s.conn(); got = []
            while time.time() < end + (not short[0]) * 10:
                a = (0,)
                try: a = s.ask("POST", "/bump/1", {}, c) if k == 0 else s.ask("GET", f"/whole/{1 + k % 30}", None, c); got.append((k > 0, a[0], a[0] == 200 and k > 0 and a[1] != "t" * 1000000))
                finally: short[0] |= a[0] != 200
            return got
        a = at_once(50, one); check(all(isinstance(g, list) for g in a), f"{n}: each request has an answer", [g for g in a if not isinstance(g, list)][:2], sum(not isinstance(g, list) for g in a)); a = [x for g in a if isinstance(g, list) for x in g]
        check({x[1] for x in a} <= {200, 500} and not any(x[2] for x in a) and sum(x[:2] == (True, 200) for x in a) > 20, f"{n}: the answers", {x[1] for x in a}, len(a)); check(s.ask("GET", "/len/2") == (200, "1000000"), f"{n}: it goes on"); s.stop(); out.append(f"{n}: {sum(x[1] == 200 for x in a)} answers, {sum(x[1] != 200 for x in a)} refused")
    return "; ".join(out)

def serve_twice(exe, test, w):
    """serve() again with another folder: new processes, that see what main has done in between."""
    cpu = "arm64" if platform.machine() in ("arm64", "aarch64") else "amd64"; two = f"{BOX}/twice"
    if not os.path.exists(two): subprocess.run([ZC, "build", HERE + "/twice.zepto", "-o", two, "--target", f"{'linux' if LINUX else 'darwin'}/{cpu}", "--rt", RT_TEST, "--tls", os.path.dirname(RT) + "/tls_arm64.elf"], check=True)
    d = folder("twice"); port = free_port(); p = subprocess.Popen([two, str(port), d + "/a", d + "/b"], env={**os.environ, "ZEPTO_WORKERS": str(w), "ZEPTO_TEST_PASS": "1"}, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    s = Server.__new__(Server); s.port, s.p = port, p; servers.append(s); kids = []; files = ()
    for go in (1, 2):
        end = time.time() + 20; up = None
        while time.time() < end and (not up or json.loads(up[1])[0] < go): # in the first moment after the signal the first one may still answer
            try: up = s.ask("GET", "/which")
            except (OSError, http.client.HTTPException): time.sleep(.005)
        check(up and json.loads(up[1]) == [go, 0, go - 1], f"{w}: what a route sees of the globals, service {go}", up); now = s.family(w); check(len(now) == (0 if not w else 1 if w == 1 else w + 1) and not any(alive(k) for k in kids), f"{w}: only the processes of service {go}", now, kids); kids += now
        time.sleep(.1); files = (0, *files[-1:], files_of(p.pid)); check(not dead_children(p.pid) and (go == 1 or files[2] <= files[1] + 1), f"{w}: main keeps nothing of the processes of the first service (one file more is its folder)", dead_children(p.pid), files)
        for i in range(3): new = s.ask("POST", f"/items?key=k{i}", {}); a = [(new[0], ""), s.ask("GET", f"/n/{new[1]}"), s.ask("POST", f"/bump/{new[1]}", {}), s.ask("GET", f"/n/{new[1]}"), s.ask("POST", "/mark", {}), s.ask("GET", "/marks")]; n = 3 * (go - 1) + i + 1; check(a == [(201, ""), (200, "0"), (200, "1"), (200, "1"), (200, str(n)), (200, f"[{n}, {n}]")] , f"{w}: service {go}, item {i}", a)
        if w > 1: threading.Thread(target=lambda: at_once(1, lambda _: s.ask("GET", "/slow?millions=1000000")), daemon=True).start(); time.sleep(.2) # its reader does not see the second one
        p.send_signal(signal.SIGTERM)
    out, err = p.communicate(timeout=20); check((out, err, p.returncode) == ("between 3\nafter 3\n", "", 0), f"{w}: the end of both", out, err, p.returncode); s.kids = kids; s.gone()

def port_taken(exe, test, w):
    """serve() has failed because its port is taken, and the program goes on with call(): what was answered is in the file, however the program ends."""
    cpu = "arm64" if platform.machine() in ("arm64", "aarch64") else "amd64"; prog = f"{BOX}/taken"
    if not os.path.exists(prog): subprocess.run([ZC, "build", HERE + "/taken.zepto", "-o", prog, "--target", f"{'linux' if LINUX else 'darwin'}/{cpu}", "--rt", RT_TEST, "--tls", os.path.dirname(RT) + "/tls_arm64.elf"], check=True)
    env = {k: v for k, v in os.environ.items() if k != "ZEPTO_WORKERS"} | ({"ZEPTO_WORKERS": str(w)} if w else {})
    with socket.socket() as taken:
        taken.bind(("127.0.0.1", 0)); taken.listen()
        for how, code in (("fail", 1), ("end", 0), ("wait", -9)):
            d = folder(f"taken-{how}"); p = subprocess.Popen([prog, str(taken.getsockname()[1]), d, how], env=env, stderr=subprocess.PIPE, text=True); said = []
            for line in p.stderr:
                said.append(line)
                if line == "ready\n": break
            if how == "wait": p.kill()
            said += p.stderr.readlines(); p.wait(timeout=20) # to the end: then its other processes are gone, too
            text = "".join(said); check("address already in use" in text and text.count("answer 201") == 3 and p.returncode == code, f"{w}: the port is taken, {how}", p.returncode, text)
            got = open(d + "/tables.jsonl").read(); check(all(f'"k{k}"' in got for k in range(3)), f"{w}: rows are lost that call() has answered, {how}", got)

def left_early(exe, test, w):
    """Loops over a table that are left early do not stay on its list, whichever way they are left: each row that goes has to look at all of them. (deep: so many of its 200 frames lie beside those of the runtime, up to 60.)"""
    if w < 2: return
    said = []
    for way, times, most in (("break", 2000, 1), ("return", 2000, 1), ("inside", 2000, 2), ("fail", 2000, 1), ("outer", 2000, 1), ("deep", 2000, 100), ("failed", 300, 2), ("return", 190000, 1)):
        s = Server(test, folder("le"), w, ZEPTO_TEST_COUNTS=1); rows = 0
        while rows < 200 + (times if way != "failed" else 0): check((a := s.ask("POST", f"/visits?from={100 + rows}&n=5000", {}))[0] == 200, "rows", a); rows += 5000
        check((a := s.ask("POST", "/left/some", {})) == (200, "100"), "the rows that the loops go over", a); t = time.time()
        if way == "failed": a = [s.ask("POST", "/left/failed", {}) for _ in range(times)]; check(all(x[0] == 409 for x in a), way, a[0])
        else: a = s.ask("POST", f"/left?way={way}&times={times}&from=101", {}); check(a == (200, {"inside": "2", "outer": "3"}.get(way, "1")), way, a)
        took = time.time() - t; s.stop(); m = re.search(r"at most (\d+) loops", s.said()); check(m and int(m[1]) <= most, f"loops left by {way} stay on the list", m and m[0], s.said()); said.append(f"{way} {m[1]}")
    check(took < 5, "190,000 of them take", took)
    s = Server(test, folder("lw"), w); s.ask("POST", "/visits?from=100&n=300", {}); s.ask("POST", "/left/some", {}); c = s.conn(); c.request("GET", "/left/slow"); r = c.getresponse(); got = r.fp.readline() # the loop of this one waits, and rows go that it has not had yet
    while b"begun" not in got: got += r.fp.readline()
    check((a := s.ask("POST", "/left?way=break&times=30&from=66", {}))[0] == 200, "beside a loop that waits", a); end = time.time() + 5
    while b"rows" not in got and time.time() < end: got += r.fp.readline()
    check(b"rows 100" in got, "a loop that waits has all of its rows", got); c.close(); s.stop()
    return ", ".join(said) + f", 190,000 in {took:.2f} s"

def old_ones_go(exe, test, w):
    """The tables are full. A route that goes over all rows of a table still has room, whether it changes a few of them or deletes many."""
    if not w: return # one process, once full, refuses every delete until something else has gone
    s = Server(test, folder("oo"), w, ZEPTO_MEMORY="32M"); n = 0
    while True:
        a = s.ask("POST", f"/visits?from={n}&n=200", {})
        if a[0] != 200: break
        n += 200
    check(a[0] == 500 and n > 30000, "the tables are full", n, a); was = memory_of(s)
    check(all_ok(a := [s.ask("POST", f"/visits/{k}", {}) for k in range(5)]), "a few change", a)
    check((a := s.ask("POST", "/visits/gone?before=2000", {})) == (200, "2000"), "some rows go", a)
    check((a := s.ask("POST", "/visits/kept?keep=false", {})) == (200, str(n - 2000)), "a list of all ids", a); a = s.ask("POST", "/visits/kept?keep=true", {}); end = time.time() + 3
    while "rows of Visit that" not in s.said() and time.time() < end: time.sleep(.02) # the log may come after the answer
    check(a[0] == 500 and re.search(r"holds \d{4,} rows of Visit that it has not changed", s.said()), "a list of all rows, and the log says what to do", a, s.said()[-400:])
    cuts = [2000, n // 10, n // 10 + n // 5, n // 2, n * 3 // 4, n]
    for part, whole in zip(cuts[1:], [b - a for a, b in zip(cuts, cuts[1:])]):
        check((a := s.ask("POST", f"/visits/gone?before={part}", {})) == (200, str(whole)), "old rows go", a, part, whole)
    check((a := s.ask("POST", f"/visits?from=0&n=200", {})) == (200, "200"), "new ones come", a); s.stop(); return f"{n} rows, {was} MB"

def main_killed(exe, test, w):
    """The program is killed while readers are in long routes: nobody is left, and it starts again at once on the same port and the same folder."""
    if w < 2: return
    slowest = 0; d = folder("mk"); s = Server(test, d, w); s.add("one")
    for i in range(ROUNDS):
        ts = [threading.Thread(target=lambda: at_once(1, lambda _: s.ask("GET", "/slow/1?millions=100"))) for _ in range(2 * w)]; [t.start() for t in ts]; time.sleep(.1 + random.random() * .1); s.kill(); t = time.time()
        p = subprocess.Popen([test, str(s.port), d], env={**os.environ, "ZEPTO_WORKERS": str(w), "ZEPTO_TEST_PASS": "1"}, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True); up = None
        while p.poll() is None and time.time() < t + 10 and not up:
            try: up = s.ask("GET", "/n/1")
            except (OSError, http.client.HTTPException): time.sleep(.005)
        slowest = max(slowest, time.time() - t); check(up == (200, "0"), "it starts again at once", up, p.poll() is not None and p.stderr.read()); check(time.time() - t < 1, f"it starts again within a second, not {time.time() - t:.2f} s"); s.gone(); [t.join() for t in ts]; p.send_signal(signal.SIGTERM); p.wait(20); p.stderr.close(); s = Server(test, d, w)
    ts = [threading.Thread(target=lambda: at_once(1, lambda _: s.ask("GET", "/slow/1?millions=1000000"))) for _ in range(2 * w)]; [t.start() for t in ts]; time.sleep(.2); first = s; os.kill(s.kids[0], signal.SIGKILL); time.sleep(.2); os.kill(s.kids[1], signal.SIGSTOP); s.kill() # the journal process would end them, too
    try: s = Server(test, d, w); up = s.ask("GET", "/n/1") # nobody ends the readers yet, but the folder is free
    except RuntimeError as e: up = str(e)
    check(any(alive(k) for k in first.kids[2:]), "this is no test: the readers have ended"); os.kill(first.kids[1], signal.SIGCONT); first.gone(); check(up == (200, "0"), "readers that are left over do not keep the folder", up); s.stop()
    return f"again after at most {slowest * 1000:.0f} ms"

def stop_slow(exe, test, w):
    """SIGTERM while readers are in routes: a short one gets its answer, a very long one does not hold the service up. If only main ended the readers, the stop would take a second longer."""
    if w < 2: return
    def stop(long): # a short route and maybe a long one, each in a reader, and the stop while they run
        s = Server(test, folder("ss"), w); s.add("one"); t = time.time(); s.ask("GET", "/slow/1?millions=20"); n = max(1, int(20 * .3 / (time.time() - t))); out = {}
        def one(k): out[k] = at_once(1, lambda _: s.ask("GET", f"/slow/1?millions={(n, 1000000)[k]}"))[0]
        ts = [threading.Thread(target=one, args=(k,)) for k in range(1 + long)]; [t.start() for t in ts]; time.sleep(.1); t = time.time(); s.stop(); took = time.time() - t; [x.join() for x in ts]
        return took, out[0]
    def one_of(long, most): # on a busy machine one of ten has to do it
        for _ in range(10):
            took, a = stop(long); good = isinstance(a, tuple) and a[0] == 200
            if good and took < most: break
        check(good, "the short one has its answer", a, f"{took:.2f} s"); check(took < most, f"{'beside a long one' if long else 'with only the short one'} the stop took {took:.2f} s"); return took
    return f"stopped after {one_of(True, 1.7):.2f} s, with only the short route after {one_of(False, .9):.2f} s"

def stop_behind(exe, test, w):
    """SIGTERM while main is in a route. Many requests for main have come before it, more than a socket between two processes takes: all of them get their answers, and what is told is there after the next start."""
    s = Server(test, folder("sb"), w); s.add("one"); t = time.time(); s.ask("POST", "/clock/1?work=300", {}); work = int(300 * .6 / (time.time() - t)) + 1; n = 800 if LINUX else 200; pad = "t" * (20000 if LINUX else 600); head = {"Content-Type": "application/json"}
    first = s.conn(); cs = [s.conn() for _ in range(n)]; [s.ask("GET", "/n/1", None, c) for c in [first, *cs]]; first.request("POST", f"/clock/1?work={work}", "{}", head); time.sleep(.1)
    for i, c in enumerate(cs): c.request("POST", "/items", json.dumps({"key": f"k{i}", "text": pad}), head)
    time.sleep(.3); s.p.send_signal(signal.SIGTERM)
    def answer(c):
        try: return c.getresponse().status
        except (OSError, http.client.HTTPException) as e: return type(e).__name__
    a = answer(first); got = [answer(c) for c in cs]; took = time.time(); check(s.p.wait(20) == 0, "exit code after SIGTERM", s.said()); s.gone(); check(a == 200 and got.count(201) == n, f"{got.count(201)} of {n} requests that came before SIGTERM are answered", a, sorted(set(map(str, got))))
    s = Server(test, s.folder, w); there = s.items(); check(all(f"k{i}" in there for i, x in enumerate(got) if x == 201), "what was told is there after the next start"); s.stop()
    # one after the other on the same connection: the first one in a reader, the second one for main
    if w: s = Server(test, folder("sb"), w); s.add("one"); t = time.time(); s.ask("GET", "/slow/1?millions=20"); m = int(20 * .3 / (time.time() - t)) + 1; c = socket.create_connection(("127.0.0.1", s.port), timeout=20); c.sendall(f"GET /slow/1?millions={m} HTTP/1.1\r\nHost: x\r\n\r\nPOST /clock/1 HTTP/1.1\r\nHost: x\r\nContent-Length: 0\r\n\r\n".encode()); time.sleep(.1); s.stop(); b = until_end(c); check(b is not None and b.count(b"HTTP/1.1 200") == 2, "two on one connection are answered", b)
    return f"{n} answered"

def until_end(c): # all that comes until the server closes the connection; None: it does not
    out = b""
    try:
        while b := c.recv(1 << 16): out += b
        return out
    except TimeoutError: return None

def large_heads(exe, test, w):
    """A request whose head does not fit into a socket between two processes, on a connection that ends with it. The client sees the end, and so do those who come later."""
    s = Server(test, folder("lh"), w); s.add("one"); ends = {}
    for what, size, n in (("small", 100, 10), ("large", 40000, 12), ("small, later", 100, 20), ("very large", 400000, 6), ("small, at the end", 100, 20)):
        def one(k):
            with socket.create_connection(("127.0.0.1", s.port), timeout=3) as c: c.sendall(b"POST /clock/1 HTTP/1.1\r\nHost: x\r\nConnection: close\r\nContent-Length: 0\r\nX-Pad: " + b"p" * size + b"\r\n\r\n"); return until_end(c)
        a = at_once(n, one); good = sum(isinstance(x, bytes) and x.startswith(b"HTTP/1.1 200") for x in a); check(good == n, f"{what}: {good} of {n} see their answer and the end of the connection", [x for x in a if not isinstance(x, bytes)][:2])
    s.stop()

def logged(exe, test, w):
    """What a route writes to the log is there once, also if a reader has left it to main, and before the error with which it ends."""
    s = Server(test, folder("lg"), w, ZEPTO_TEST_COUNTS=1); n = 30
    a = [s.ask("GET", f"/said?what=a{k}.&work={k % 3 * 3}") for k in range(n)] + [s.ask("GET", f"/said?what=b{k}.&size={(3000, 5000, 70000)[k % 3]}") for k in range(n)] + [s.ask("GET", f"/said?what=c{k}.&fails=true&work={k % 2 * 3}") for k in range(n)]
    check([x[0] for x in a] == [200] * 2 * n + [500] * n, "answers", {x[0] for x in a}); s.stop(); text = s.said(); count = {f"{x}{k}": text.count(f"said {x}{k}. ") for x in "abc" for k in range(n)}; check(set(count.values()) == {1}, "each line is there once", {k: v for k, v in count.items() if v != 1})
    lines = text.split("\n"); wrong = [k for k in range(n) if "GET /said" not in lines[next(i for i, l in enumerate(lines) if l.startswith(f"said c{k}.")) + 1]]; check(not wrong, "the error stands behind what the route has written", wrong[:3], text[-600:])
    if w > 1: left = sum(int(x) for x in re.findall(r"process [1-9]\d*: .*?left (\d+)", text)); check(left >= 5, "this is no test: readers have left only", left, "routes"); return f"{left} left to main"

def days(exe, test, w):
    """Nobody who has not seen a change tells a later day than this change has. (Here each second is another day.)"""
    if w < 2: return
    s = Server(test, folder("dy"), w, ZEPTO_TEST_SYNC_MS=50, ZEPTO_TEST_DAY=1); s.add("one"); end = time.time() + 3; told = {}; reads = []
    def one(k):
        c = s.conn()
        while time.time() < end: n, day = json.loads(s.ask(*(("GET", "/day/1", None) if k else ("POST", "/day/1", {})), c)[1]); reads.append((int(n), day)) if k else told.update({int(n): day})
    a = at_once(6, one); s.stop(); wrong = [r for r in reads if r[1] > told.get(r[0] + 1, "9")]; check(a == [None] * 6 and len(told) > 5 and len(reads) > 200 and not wrong, f"{len(wrong)} of {len(reads)} beside {len(told)} changes tell a day that is too late", wrong[:2], [x for x in a if x][:1])
    return f"{len(told)} changes, {len(reads)} reads"

def template_first(exe, test, w):
    """The process that starts readers is killed, and then the program ends. Nobody is left over, also not in a long route, and the port is free."""
    if w < 2: return
    deaf = (sys.executable, "-c", "import os, signal, sys; signal.signal(signal.SIGCHLD, signal.SIG_IGN); os.execv(sys.argv[1], sys.argv[1:])") # who starts the program does not want to hear of its children: that holds for this one, too
    for sig, busy, pre in ((signal.SIGTERM, False, ()), (signal.SIGKILL, False, ()), (signal.SIGKILL, True, ()), (signal.SIGTERM, False, deaf)):
        s = Server(test, folder("tf"), w, pre); s.add("one"); long = threading.Thread(target=lambda: at_once(1, lambda _: s.ask("POST", f"/clock/1?work={work}", {})))
        if pre: k = s.kids.pop(); os.kill(k, signal.SIGKILL); time.sleep(.3); check("ended by signal 9" in s.said(), "the log of a killed reader", s.said()); s.kids = s.family(w)
        if busy: work = work_for(s, 3000); long.start(); time.sleep(.1)
        os.kill(s.kids[1], signal.SIGKILL); time.sleep(.2); check(busy or "the process that starts readers has ended" in s.said(), "main says so", s.said())
        ts = [threading.Thread(target=lambda: at_once(1, lambda _: s.ask("GET", "/slow/1?millions=1000000"))) for _ in range(2 * w)]; [t.start() for t in ts]; time.sleep(.3); s.p.send_signal(sig); s.p.wait(20); t = time.time()
        while time.time() < t + 5:
            with socket.socket() as c:
                c.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
                try: c.bind(("127.0.0.1", s.port)); c.listen(); break
                except OSError: time.sleep(.005)
        took = time.time() - t; s.gone(); [t.join() for t in (*ts, *([long] if busy else []))]; check(took < (.1 if sig == signal.SIGTERM else 1), f"after {sig.name} the port is free after {took:.2f} s", busy, pre); s = Server(test, s.folder, w); check(s.ask("GET", "/n/1") == (200, "0"), "the next start"); s.stop()
    s = Server(test, folder("tf"), w); s.add("one") # all of them are gone: main does not wait for one of them to take a new connection
    def many(): t = time.time(); [s.ask("GET", "/n/1") for _ in range(200)]; return time.time() - t
    before = min(many() for _ in range(3)); os.kill(s.kids[1], signal.SIGKILL); [os.kill(k, signal.SIGKILL) for k in s.kids[2:]]; time.sleep(.2); after = min(many() for _ in range(3)); check(after < 3 * before, f"200 connections took {before:.2f} s, and {after:.2f} s without readers"); s.stop(); shown = f"200 connections: {before:.2f} s, without readers {after:.2f} s"
    for _ in range(12): # killed as soon as it answers: that readers end then is nothing for the log. And nobody else in the group ends with them
        s = Server(test, folder("tf"), w, ("sh", "-c", '(sleep 30 & echo "beside $!" >&2); exec "$@"', "-")); s.kill(); s.gone(); o = s.said(); k = int(re.search(r"beside (\d+)", o)[1]); there = alive(k); there and os.kill(k, signal.SIGKILL)
        check("reader process" not in o, "the log after kill -9", o); check(there, "a process beside the service was ended, too")
    # The same without the journal process, which would end the one that starts readers first: that one sees all ends at once. A reader that ends by itself is never in the log, one that is killed is.
    s = Server(test, folder("tf"), w); s.add("one"); os.kill(s.kids[0], signal.SIGKILL); time.sleep(.1); [os.kill(k, signal.SIGSTOP) for k in s.kids[1:]]; s.kill(); [os.kill(k, signal.SIGKILL) for k in s.kids[2:]]; time.sleep(.3); os.kill(s.kids[1], signal.SIGCONT); s.gone()
    check("reader process" not in s.said(), "the log when all end at once", s.said())
    for sig in (signal.SIGTERM, signal.SIGKILL): # somebody has stopped that process: it does not hold the end up, and does not keep the port
        s = Server(test, s.folder, w); ts = [threading.Thread(target=lambda: at_once(1, lambda _: s.ask("GET", "/slow/1?millions=1000000"))) for _ in range(w)]; [t.start() for t in ts]; time.sleep(.2); os.kill(s.kids[1], signal.SIGSTOP); t = time.time(); s.p.send_signal(sig)
        try: s.p.wait(10); took = time.time() - t
        except subprocess.TimeoutExpired: took = 10; os.kill(s.kids[1], signal.SIGCONT)
        s.gone(); [t.join() for t in ts]; check(took < (4 if sig == signal.SIGTERM else 1), f"{sig.name} beside a stopped process that starts readers: the end took {took:.1f} s"); port = s.port
        with socket.socket() as c:
            c.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
            try: c.bind(("127.0.0.1", port)); c.listen(); free = True
            except OSError: free = False
        check(free, f"{sig.name}: the port is free"); shown += f", {sig.name} beside a stopped one {took:.1f} s"
    return shown

def by(s, method, path, c=None): # the answer, and which process gave it (ZEPTO_TEST_POS)
    k = c or s.conn(); k.request(method, path, "{}" if method == "POST" else None, {"Content-Type": "application/json"}); r = k.getresponse(); r.read(); c or leave(k); return r.status, int(r.headers["X-Who"])

def work_for(s, ms): # so many times 100,000 steps take a route so long, here and now
    t = time.time(); s.ask("GET", "/heap/1?mb=0&work=100"); return int(100 * ms / 1000 / (time.time() - t)) + 1

def service_inside(exe, test, w):
    """A migrate that calls serve() itself: refused with the switch, before anything is changed. Without it the service inside runs."""
    text = open(HERE + "/inner.zepto").read(); at, to = text.index("// from here"), text.index("// to here"); cpu = "arm64" if platform.machine() in ("arm64", "aarch64") else "amd64"; exes = []
    for name, t in (("before", text[:at] + text[to:]), ("inside", text)):
        exes.append(f"{BOX}/{name}"); open(exes[-1] + ".zepto", "w").write(t)
        subprocess.run([ZC, "build", exes[-1] + ".zepto", "-o", exes[-1], "--target", f"{'linux' if LINUX else 'darwin'}/{cpu}", "--rt", RT_TEST, "--tls", os.path.dirname(RT) + "/tls_arm64.elf"], check=True)
    d = folder("inside"); s = Server(exes[0], d, 0); a = [s.ask("POST", f"/items?key=k{i}", {}) for i in range(3)]; check([x[0] for x in a] == [200] * 3, "the rows", a); s.stop(); was = open(s.file, "rb").read()
    for n in {w, 1} if w else ():
        try: Server(exes[1], d, n, args=("1", d + "-in")).kill(); said = "it runs"
        except RuntimeError as e: said = str(e)
        check("serve() inside a migrate runs only in one process: start once without ZEPTO_WORKERS" in said and open(s.file, "rb").read() == was, f"{n}: a service inside a migrate", said)
    port, inner = free_port(), free_port(); p = subprocess.Popen([exes[1], str(port), d, str(inner), d + "-in"], env={**os.environ, "ZEPTO_WORKERS": "0"}, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL); s.p = p; servers.append(s)
    s.port = inner; end = time.time() + 8; got = None
    while time.time() < end and not got:
        try: got = s.ask("GET", "/keys")
        except (OSError, http.client.HTTPException): time.sleep(.01)
    p.send_signal(signal.SIGTERM); check(got == (200, "[]") and p.wait(20) == 0 and b'"after"' in open(s.file, "rb").read(), "one process: the service inside answers; one signal ends both, and what the migrate has done is stored", got, p.returncode)

def rows_with_maps(exe, test, w):
    """Rows with maps near the limit: what one process answers, several answer, too. (A reader looks into the shared maps themselves. It may not write there.)"""
    out = []
    for n in (MANY, 1) if w else (0,):
        s = Server(test, folder("maps"), n, ZEPTO_MEMORY="64M"); a = [s.ask("POST", f"/docs?name=d{i}&n=2000", {}) for i in range(40)] + [s.add(f"k{i}", text="t" * 1000000) for i in range(40)]; check(all_ok(a), "the rows", a[-1]); end = time.time() + 2 * ROUNDS ** .5; got = {True: [], False: []}
        def one(k):
            c = s.conn(); i = k
            while time.time() < end: i += 2; got[k < 2].append(s.ask("POST", f"/text/{i % 40 + 1}?size={900000 + i}", {}, c) if k < 2 else s.ask("GET", "/docs", None, c))
        a = at_once(8, one); check(a == [None] * 8, "clients", [x for x in a if x][:1]); s.stop()
        for change, l in got.items(): no = [x for x in l if x[0] != 200]; check(len(l) > 20 and len(no) <= 1 + len(l) / 200, f"{n}: {len(no)} of {len(l)} {'changes' if change else 'reads'} refused", no[:1], s.said()[-300:])
        out.append(f"{n}: {len(got[False])} reads, {len(got[True])} changes")
    return "; ".join(out)

def asks_again(exe, test, w):
    """Changes beside many short routes that need 2 MB each: a reader that has given back what it could holds the memory of the next route at once. Main asks again
    when that has ended, so nearly no change is refused, and none if there is one process."""
    if w < 2: return
    s = Server(test, folder("again"), w, ZEPTO_MEMORY="64M", ZEPTO_TEST_POS=1); a = [s.ask("POST", f"/docs?name=d{i}&n=2000", {}) for i in range(40)] + [s.add(f"k{i}", text="t" * 1000000) for i in range(40)]; check(all_ok(a), "the rows", a[-1]); end = time.time() + 2 * ROUNDS ** .5; changes = []; reads = []
    def one(k):
        c = s.conn(); i = k
        while time.time() < end: i += 2; changes.append(s.ask("POST", f"/text/{i % 40 + 1}?size={900000 + i}", {}, c)) if k < 2 else reads.append(by(s, "GET", "/heap/1?mb=2", c))
    a = at_once(14, one); check(a == [None] * 14, "clients", [x for x in a if x][:1]); s.stop(); no = [x for x in changes if x[0] != 200]; share = sum(x[1] > 0 for x in reads) * 100 // len(reads)
    check(len(changes) > 50 and share > 50 and len(no) <= 1 + len(changes) / 200, f"{len(no)} of {len(changes)} changes refused, readers answered {share}% of {len(reads)} reads", no[:1]); return f"{len(changes)} changes, {len(no)} refused, readers answered {share}% of {len(reads)} reads"

def recording_stops(exe, test, w):
    """A recording whose file is full while the program starts: it stops, and the program goes on. Were there readers from here on, they would look at tables that nobody shares."""
    if w < 2 or not LINUX: return # on macOS the shared memory counts as a file, and would be too large for the limit
    small = (sys.executable, "-c", "import os, resource, sys; resource.setrlimit(resource.RLIMIT_FSIZE, (1 << 18, 1 << 18)); os.execv(sys.argv[1], sys.argv[1:])"); seen = {}
    def go(size): # so many bytes of arguments, which the recording holds. True: it has stopped
        f = folder("rs"); s = Server(test, f, None, small, ["x" * min(60000, size - i) for i in range(0, size, 60000)], ZEPTO_WORKERS=w, ZEPTO_RECORD=f + "-rec"); early = "recording stopped" in s.said(); s.add("one"); [s.ask("POST", "/bump/1", {}) for _ in range(3)]
        got = {s.ask("GET", "/n/1") for _ in range(12)}; check(got == {(200, "3")}, f"{size} bytes: the answers", got, s.kids); k = early, len(s.kids); seen[k] = seen.get(k, 0) + 1; s.kill(); return early
    least, most = 100000, 1 << 18; check(not go(least) and go(most), "a recording that stops during the start only if its file is full")
    while most - least > 1: size = (least + most) // 2; least, most = (least, size) if go(size) else (size, most)
    for size in range(most, most + 1500, 25): go(size)
    check({k[1] > 0 for k in seen if k[0]} == {False, True}, "it has stopped before the data was opened, and later", seen); return str(seen)

def together(exe, test, w):
    """Routes in several processes that hold a large block each, begun one after the other: all together stay within the limit, not each one for itself. (In main a
    route that reads may take most of the eighth above it, as without the switch.)"""
    if w < 2: return
    kept = 16 if translated(test) else 0
    s = Server(test, folder("together"), w, ZEPTO_MEMORY="128M"); s.add("one"); a = [s.add(f"k{i}", text="t" * 1000000) for i in range(75)]; check(all_ok(a), "the rows", a[-1]); before = memory_of(s); work = work_for(s, 1000); done = threading.Event(); most = [0]
    def look():
        while not done.is_set(): most[0] = max(most[0], memory_of(s)); time.sleep(.02)
    t = threading.Thread(target=look); t.start(); a = at_once(w, lambda k: time.sleep(.12 * k) or s.ask("GET", f"/block?mb=30&work={work}")[0]); done.set(); t.join(); s.stop()
    check(most[0] < 128 + 16 + 6 + kept and 200 in a and set(a) <= {200, 500}, f"at most {most[0]:.0f} MB, and the limit is 128 MB", a); return f"{before:.0f} MB before, {most[0]:.0f} at most, {a.count(200)} of {w} answered"

def short_once(exe, test, w):
    """Requests of a route for which a reader has no memory go to main: after one of them the readers go on with this route, after many a moment later. (30 MB: less
    than one request may hold, a quarter of the limit, and more than there is beside the tables.)"""
    if w < 2: return
    s = Server(test, folder("once"), w, ZEPTO_MEMORY="128M", ZEPTO_TEST_POS=1); s.add("one"); a = [s.add(f"k{i}", text="t" * 1000000) for i in range(105)]; check(all_ok(a), "the rows", a[-1])
    def share():
        def one(_): c = s.conn(); return [by(s, "GET", "/block?mb=1&work=0", c) for _ in range(30)]
        a = sum(at_once(8, one), []); check({x[0] for x in a} == {200}, "small ones", a[:3]); return sum(x[1] > 0 for x in a)
    before = share(); a = by(s, "GET", "/block?mb=30&work=0"); one = share(); check(a == (200, 0) and one > .85 * before, f"after one large one, answered by main {a}, readers answered {one} of 240, before {before}")
    time.sleep(1.1); a = at_once(6 * w, lambda _: by(s, "GET", "/block?mb=30&work=0")); check({x[1] for x in a} == {0} and {x[0] for x in a} <= {200, 500}, "large ones", a); soon = share(); time.sleep(1.2); after = share(); s.stop()
    check(before > 100 and after > before / 2, f"readers answered {before} of 240 before, and {after} afterwards"); return f"by readers {before}, after one large one {one}, after many {soon}, a second later {after}"

def main_is_free(exe, test, w):
    """All readers are in long routes. Short reads on connections of main do not wait for them, and main does not take a long one itself while others want something."""
    if w < 2: return
    s = Server(test, folder("free"), w, ZEPTO_TEST_POS=1); s.add("one"); at = {}
    for _ in range(300):
        c = s.conn(); at.setdefault(by(s, "GET", "/n/1", c)[1], []).append(c)
        if len({*at} - {0}) == w - 1: break
    check(len({*at} - {0}) == w - 1, "a connection in each reader", sorted(at)); work = work_for(s, 1500); cs = [s.conn() for _ in range(8)]; [by(s, "POST", "/bump/1", c) for c in cs]; ran = []; slowest = 0
    ts = [threading.Thread(target=lambda c=l[0]: ran.append((by(s, "GET", f"/heap/1?mb=0&work={work}", c), time.time()))) for k, l in at.items() if k]; [t.start() for t in ts]; time.sleep(.3)
    def one(k): t = time.time(); a = by(s, "GET", "/n/1", cs[k]); return a, time.time() - t
    for _ in range(5): a = at_once(8, one); slowest = max(slowest, *(x[1] for x in a))
    end = time.time(); [t.join() for t in ts]; check(all(x[0][1] > 0 for x in ran), "the long ones ran in readers", ran); check(min(x[1] for x in ran) > end and slowest < .3, f"a short read waited {slowest:.2f} s, and {sum(x[1] < end for x in ran)} of the long ones have ended before"); s.stop()
    s = Server(test, folder("free"), w, ZEPTO_TEST_POS=1, ZEPTO_TEST_PASS=""); s.add("one"); c = s.conn(); by(s, "POST", "/bump/1", c); work = work_for(s, 800); path = f"/heap/1?mb=0&work={work}"; first = by(s, "GET", path, c); by(s, "POST", "/bump/1", c); got = []
    t = threading.Thread(target=lambda: got.append(by(s, "GET", path, c))); t.start(); time.sleep(.15); t0 = time.time(); a = s.ask("POST", "/bump/1", {}); took = time.time() - t0; ran = t.is_alive(); t.join(); s.stop()
    check(first[0] == 200 and got[0][0] == 200 and got[0][1] > 0 and a[0] == 200 and ran and took < .3, f"a change beside a long read took {took:.2f} s", first, got, "still runs:", ran); return f"at most {slowest * 1000:.0f} ms, a change {took * 1000:.0f} ms"

def refused_changes(exe, test, w):
    """Full tables: a client adds rows, and each one is refused. The changes of the others do not wait for readers in routes that hold memory."""
    if w < 2: return
    s = Server(test, folder("refused"), w, ZEPTO_MEMORY="128M"); s.add("one"); n = 0
    while s.add(f"k{n}", text="t" * 200000)[0] == 201: n += 1
    check(n > 100, "rows", n); out = []; no = [0]; first = iter(range(2, n))
    for adds, work, long in (False, work_for(s, 90), 1.5 * ROUNDS ** .5), (True, work_for(s, 90), 1.5 * ROUNDS ** .5), (True, work_for(s, 6000), 5):
        for _ in range(30): s.ask("POST", f"/gone/{next(first)}", {}) # there would be room for some, if the readers did not hold so much
        mine = [s.conn() for _ in range(2)]; [s.ask("POST", "/bump/1", {}, c) for c in mine] # main has these two now: a new one can come to a reader that begins a long route (design-2.md, Who accepts)
        end = time.time() + long; took = []
        def one(k):
            c = mine[k] if k < 2 else s.conn()
            while time.time() < end:
                t = time.time()
                if k == 0: a = s.ask("POST", "/bump/1", {}, c); took.append(time.time() - t); assert a[0] == 200, a; time.sleep(.005)
                elif k == 1 and adds: no[0] += s.add(f"x{t}", c, "t" * 200000)[0] != 201
                elif k > 1: s.ask("GET", f"/heap/1?mb=2&work={work}", None, c)
                else: return
        a = at_once(w + 1, one); check(a == [None] * (w + 1), "clients", [x for x in a if x][:1]); out.append(sorted(took)[len(took) // 2])
    check(max(took) < 1.2, f"beside routes of 6 s a change took {max(took):.2f} s") # main asks more often than anybody hears it
    # Beside routes of 90 ms many rows find room after all, and each has waited for it, up to 0.1 s; beside those of 6 s nearly all are refused.
    s.stop(); check(no[0] > 50 and out[1] < 3 * out[0] + .15 and out[2] < 3 * out[0] + .07, f"small changes took {[round(x * 1000) for x in out]} ms, alone and twice beside others of which {no[0]} were refused"); return f"{out[0] * 1000:.0f} and {out[1] * 1000:.0f} ms"

def stands_still(exe, test, w):
    """Full tables, readers in long routes that hold memory, and now and then a change that is refused: main waits long for them only about once in a second."""
    if w < 2: return
    s = Server(test, folder("stands"), w, ZEPTO_MEMORY="128M", ZEPTO_TEST_COUNTS=1); s.add("one"); n = no = 0
    while s.add(f"k{n}", text="t" * 200000)[0] == 201: n += 1
    for i in range(60): s.ask("POST", f"/gone/{i + 2}", {}) # there would be room for 8 MB more, if the readers held nothing
    work = work_for(s, 6000); ts = [threading.Thread(target=lambda: s.ask("GET", f"/heap/1?mb=3&work={work}")) for _ in range(w - 1)]; [t.start() for t in ts]; time.sleep(.5); end = time.time() + 4; c = s.conn()
    while time.time() < end: no += s.ask("POST", "/text/1?size=8000000", {}, c)[0] != 200; time.sleep(.12)
    [t.join() for t in ts]; s.stop(); stood = int(re.search(r"stood still (\d+) times", s.said())[1]); check(no > 10 and 1 < stood < 8, f"main has waited {stood} times for more than 50 ms in 4 s, and {no} changes were refused"); return f"{stood} times, {no} refused"

def reader_writes(exe, test, w):
    """What a reader can write to and others see: small words, and not the lines on their way to the file."""
    if w < 2 or not LINUX: return
    s = Server(test, folder("rw"), w); s.add("one"); most = 0
    for k in readers(s):
        for a, b in re.findall(r"^(\w+)-(\w+) rw.s ", open(f"/proc/{k}/maps").read(), re.M): most = max(most, int(b, 16) - int(a, 16) >> 10)
    s.stop(); check(0 < most <= 64, f"a reader can write to {most} KB in one piece that others see"); return f"{most} KB"

def main_hears_nothing(exe, test, w):
    """Main is in a long route. A reader that needs memory gets what the others have left behind: they sleep, and hear it at once."""
    if w < 2: return
    s = Server(test, folder("hears"), w, ZEPTO_MEMORY="128M", ZEPTO_TEST_POS=1, ZEPTO_TEST_KEEP=1); s.add("one"); a = [s.add(f"k{i}", text="t" * 1000000) for i in range(75)]; check(all_ok(a), "the rows", a[-1]); worst = 0; at = {}
    for _ in range(300):
        c = s.conn(); at.setdefault(by(s, "GET", "/n/1", c)[1], []).append(c)
        if len({*at} - {0}) == w - 1: break
    for go in range(3):
        a = [by(s, "GET", f"/heap/1?mb={24 // w}", at[k][0]) for k in range(1, w)]; work = work_for(s, 1500); t = threading.Thread(target=lambda: s.ask("POST", f"/clock/1?work={work}", {})); t.start(); time.sleep(.2)
        t0 = time.time(); a = by(s, "GET", "/heap/1?mb=15", at[1 + go % (w - 1)][0]); worst = max(worst, time.time() - t0); check(a[0] == 200 and a[1] > 0 and t.is_alive(), "a reader answers it while main works", a, t.is_alive()); t.join()
    s.stop(); check(worst < .6, f"it took {worst:.2f} s"); return f"at most {worst * 1000:.0f} ms"

def settings(exe, test, w):
    """ZEPTO_WORKERS that is no number, or too large a one: the program says so and does not start."""
    if w: return
    for v in ("four", "65", "-1", "4x", "1" * 30): r = subprocess.run([test, str(free_port()), folder("set"), "it starts"], env={**os.environ, "ZEPTO_WORKERS": v}, capture_output=True, text=True, timeout=20); check(r.returncode == 2 and r.stdout == "it starts\n" and f"ZEPTO_WORKERS={v} is not a number up to 64" in r.stderr, f"ZEPTO_WORKERS={v}", r.returncode, r.stdout, r.stderr)
    for v in ("", "0"): s = Server(test, folder("set"), 0, ZEPTO_WORKERS=v); s.stop()

def chunked(f):
    n = 0
    while size := int(f.readline(), 16): n += len(f.read(size)); f.readline()
    f.readline(); return n

def in_turn(exe, test, w):
    """One connection reads and changes in turn, with all requests sent at once: each answer shows the changes before it. No descriptor is left behind."""
    if w < 2: return
    s = Server(test, folder("turn"), w); s.add("one"); n = 0; pids = [s.p.pid, s.kids[1], *readers(s)]
    def open_files(): return [len(os.listdir(f"/proc/{p}/fd")) if LINUX else subprocess.run(["lsof", "-a", "-p", str(p), "-d", "0-999"], capture_output=True, text=True).stdout.count("\n") for p in pids]
    def go(k):
        c = socket.create_connection(("127.0.0.1", s.port), 60); f = c.makefile("rb"); r = random.Random(k); left = 40; got = []
        while left > 0:
            ops = [r.choice("GGGP") for _ in range(r.randint(1, 30))]; left -= 1; c.sendall(b"".join((f"GET /n/{k + 2} HTTP/1.1\r\nHost: x\r\n\r\n" if o == "G" else f"POST /bump/{k + 2} HTTP/1.1\r\nHost: x\r\nContent-Type: application/json\r\nContent-Length: 2\r\n\r\n{{}}").encode() for o in ops))
            for o in ops:
                head = b""
                while not head.endswith(b"\r\n\r\n"):
                    x = f.readline(); head += x
                    if not x: return got + [("closed", head)]
                got.append((o, int(f.read(int(re.search(rb"(?i)content-length: (\d+)", head)[1])))))
        c.close(); return got
    def large(k): # the client reads late: with one of these numbers of large answers the last one still waits in the reader when requests for main come
        c = socket.socket(); c.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, 4096); c.settimeout(60); c.connect(("127.0.0.1", s.port)); c.sendall(b"GET /whole/1 HTTP/1.1\r\nHost: x\r\n\r\n" * (k + 1) + b"POST /tell?port=0 HTTP/1.1\r\nHost: x\r\nContent-Length: 0\r\n\r\n" * 3)
        time.sleep(.2); f = c.makefile("rb"); out = []
        for _ in range(k + 4): line = f.readline(); h = http.client.parse_headers(f); out.append((int(line.split()[1]) if line else None, len(f.read(int(h["Content-Length"]))) if "Content-Length" in h else chunked(f)))
        c.close(); return out
    s.ask("POST", "/text/1?size=900000", {}); got = at_once(8, large); check(all(isinstance(g, list) and g[:k + 1] == [(200, 900000)] * (k + 1) and [x[0] for x in g[k + 1:]] == [500] * 3 for k, g in enumerate(got)), "large answers of a reader before those of main", got)
    [s.add(f"k{k}") for k in range(24)]; go_before = at_once(24, go); before = open_files(); a = at_once(24, go); want = [max([x[1] for x in g if x[0] == "P"], default=0) for g in go_before if isinstance(g, list)]
    for k, got in enumerate(a):
        at = want[k]
        if not isinstance(got, list): check(False, "a connection", got); continue
        for i, (o, v) in enumerate(got):
            at += o == "P"
            if v != at: check(False, f"answer {i} on connection {k}", o, v, at); break
        n += len(got)
    time.sleep(.2); after = open_files(); check(all(y <= x + 3 for x, y in zip(before, after)), "open files of each process before and after", before, after); checks[0] += n; s.stop(); return f"{n} answers, open files {after}"

def full_pipe(exe, test, w):
    """Readers that stand still while main gives them connections until nothing more fits in the socket to them, and that go on: each request has its answer."""
    if w < 2: return
    s = Server(test, folder("pipe"), w, ZEPTO_TEST_PASS=1); s.add("one"); n = 0
    for size in (512 - 16 - 48, 256 - 16 - 48, 500, 700): # with its message and the descriptor the first two are a part of 8,192 bytes: there is nothing left
        stopped = readers(s); [os.kill(k, signal.SIGSTOP) for k in stopped]; cs = []; head = b"GET /n/1 HTTP/1.1\r\nHost: x\r\nX-Pad: "
        for _ in range(140): cs.append(socket.create_connection(("127.0.0.1", s.port), 30)); cs[-1].sendall(head + b"p" * (size - len(head) - 4) + b"\r\n\r\n"); time.sleep(.002) # not more than wait for accept at once
        time.sleep(.1); [os.kill(k, signal.SIGCONT) for k in stopped]; a = at_once(len(cs), lambda k: cs[k].recv(1000)[:12]); [c.close() for c in cs]; bad = sum(x != b"HTTP/1.1 200" for x in a); check(not bad, f"requests of {size} bytes: {bad} of {len(a)} have no answer", {repr(x) for x in a}, s.said()); n += len(a)
    s.stop(); return f"{n} answers"

def few_files(exe, test, w):
    """More connections than the processes may have open files: some have to wait or are closed, but nobody gets an answer that belongs to another one, and all processes go on."""
    if w < 2: return
    s = Server(test, folder("few"), w, ("sh", "-c", 'ulimit -n 40; exec "$@"', "-"), ZEPTO_TEST_PASS=1, ZEPTO_TEST_POS="1"); a = [s.add(f"k{k}", text="t" * (1000 + k)) for k in range(60)]; check(all_ok(a), "the rows", a[-1]); before = readers(s); got = [0, 0]; wrong = []; end = time.time() + 2
    def one(k):
        while time.time() < end:
            c = s.conn(); c.timeout = 5
            try:
                for i in range(20):
                    a = s.ask("GET", f"/len/{k % 60 + 1}", None, c); got[0] += 1
                    if a != (200, str(1000 + k % 60)): wrong.append((k, a))
                    time.sleep(.002)
            except (OSError, http.client.HTTPException): got[1] += 1
            c.close()
    a = at_once(300, one); check(a == [None] * 300, "clients", [x for x in a if x][:1]); check(not wrong and got[0] > 1000, f"{len(wrong)} of {got[0]} answers belong to others", wrong[:3]); check(s.said().count("more open files") <= w, "it says so once in each process", s.said()[-300:]); check(readers(s) == before, "the readers go on", before, readers(s), s.said()[-300:]); all_answer(s, w); s.stop(); return f"{got[0]} answers, {got[1]} connections closed"

def clocks(exe, test, w):
    """Nobody who has not seen a change tells a time that is later than the one that this change has told. Without a clock in it, a change stands between those who asked before and after it."""
    if w < 2: return
    out = []
    for ms in (0, 4):
        s = Server(test, folder("clocks"), w, ZEPTO_TEST_SYNC_MS=ms, ZEPTO_TEST_COUNTS=1); s.add("one"); begun = time.time(); end = begun + 1.5 * ROUNDS ** .5; stamps = []; reads = []; made = [0]
        def one(k):
            c = s.conn(); mine = []; change = k < 2 + 4 * (ms > 0)
            while time.time() < end or made[0] < 600 and time.time() < begun + 20: # a busy machine needs longer
                made[0] += not change; a = s.ask(*(("POST", "/clock/1?looks=" + ("false" if len(mine) % 3 == 1 else "true&work=5" if len(mine) % 3 else "true"), {}) if change else ("GET", f"/clock/1?seconds={'true' if k % 3 == 0 else 'false'}&work={(0, 0, 0, 5)[len(mine) % 4]}", None)), c); assert a[0] == 200, a; mine.append(json.loads(a[1]))
                if change and not ms: time.sleep(random.random() * .004)
            (stamps if change else reads).extend(mine)
        a = at_once(16, one); check(a == [None] * 16, "clients", a); told = {n: t for n, t, _ in stamps if t}; best = float("inf"); least = {}
        for n, last, *_ in reads: told[n] = min(last, told.get(n, last)) # who has seen n comes behind everybody who has not
        for n in range(max(told) + 1, -1, -1): least[n] = best; best = min(best, told.get(n, best)) # of all changes after n
        wrong = [r for r in reads if r[2] > least[r[0]]]; check(len(told) > 50 and len(reads) > 500 and not wrong, f"{len(wrong)} of {len(reads)} tell a time that is too late", wrong[:3], [least[r[0]] for r in wrong[:3]])
        s.stop(); left = [int(x) for x in re.findall(r"process [1-9]\d*: answered (?:\d+), passed on \d+, left (\d+)", s.said())]; did = [int(x) for x in re.findall(r"process [1-9]\d*: answered (\d+)", s.said())]; out.append(f"disk +{ms} ms: {len(stamps)} changes, {len(reads)} reads, the readers answered {sum(did)} and left {sum(left)}")
    s = Server(test, folder("clocks"), w, ZEPTO_TEST_COUNTS=1); s.add("one") # nothing changes, and routes look twice: a run stands after another one if it has seen a moment behind one that the other has seen
    def two(k): c = s.conn(); return [time.sleep(random.random() * .03) or tuple(json.loads(s.ask("GET", f"/clock/1?work={5 + k % 3 * 10}", None, c)[1])[1:3]) for _ in range(100)] # with pauses: while main tells a time, readers leave these routes to it
    runs = [x for y in at_once(6, two) for x in y]; wrong = [(x, y) for x in runs for y in runs if x < y and x[0] < y[1] and y[0] < x[1]]; check(not wrong, f"{len(wrong)} pairs of routes that fit into no order", wrong[:3]); s.stop()
    return "; ".join(out + [f"{sum(a < b for a, b in runs)} of {len(runs)} have seen the clock move"]) + s.said().replace("\n", "; ")

def tokens(exe, test, w):
    """No two processes draw the same random numbers, and all find the same by an index."""
    if w < 2: return
    s = Server(test, folder("tokens"), w); a = at_once(16, lambda k: [(c := s.conn()) and s.ask("GET", "/token", None, c)[1] for _ in range(50)]); a = [y for x in a for y in x]; check(len(set(a)) == 800, "all tokens are different", len(set(a)))
    for k in range(8): s.add(f"k{k}"); [s.ask("POST", f"/bump/{k + 1}", {}) for _ in range(k)]
    a = at_once(16, lambda k: [s.ask("GET", f"/with/{k % 8}") for _ in range(8)]); check(all(x == [(200, f'["k{k % 8}"]')] * 8 for k, x in enumerate(a)), "each process finds rows by a value", a[:3]); s.stop()

try:
    cpu = "arm64" if platform.machine() in ("arm64", "aarch64") else "amd64"; exes = []
    for rt, name in ((RT, "service"), (RT_TEST, "service-test")):
        exes.append(f"{BOX}/{name}"); subprocess.run([ZC, "build", HERE + "/service.zepto", "-o", exes[-1], "--target", f"{'linux' if LINUX else 'darwin'}/{cpu}", "--rt", rt, "--tls", os.path.dirname(RT) + "/tls_arm64.elf"], check=True)
    for f in (order, failing, once, twice, big_lines, piles, bell, gone, full, closed, mixed, no_line, rewritten, stopped, journal_killed, server_killed, in_turn, full_pipe, few_files, clocks, tokens, settings, recording_stops, service_inside, rows_with_maps, asks_again, large_bodies, together, short_once, main_is_free, refused_changes, stands_still, reader_writes, main_hears_nothing, days, logged, large_heads, stop_slow, stop_behind, template_first, first_ones, limited, starved, asked, main_gives, emptied, streams_hold, large_waits, serve_twice, port_taken, slow_holds, held, old_ones_go, left_early, main_killed, template_killed, readers_killed):
        if ONLY and f.__name__ != ONLY: continue
        for w in (MANY, 0):
            t = time.time(); n = len(bad)
            try: r = f(*exes, w)
            except Exception as e: check(False, f"{f.__name__}, workers {w}", type(e).__name__, e); r = ""
            print(f"{f.__name__}, workers {w}: {'ok' if len(bad) == n else 'FAILED'} {r or ''} ({time.time() - t:.1f} s)", flush=True)
finally:
    for s in servers:
        if s.p.poll() is None: s.p.kill(); s.p.wait()
    for k in {k for s in servers for k in getattr(s, "kids", [])}: # with a planted mistake some may be left over
        if BOX in command(k): os.kill(k, signal.SIGKILL)
    shutil.rmtree(BOX, ignore_errors=True)
print(f"{checks[0]} checks, load {os.getloadavg()[0]:.0f}\n" + ("WORKERS OK" if not bad else f"WORKERS FAILED: {len(bad)}")); sys.exit(bool(bad))
