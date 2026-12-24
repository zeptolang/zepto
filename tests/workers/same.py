"""The same requests to the same program (same.zepto) with the tables of one process and with the shared ones (ZEPTO_WORKERS=1): every answer,
what it prints, the exit code and the data file must be the same. On macOS and Linux.
     same.py ZC RT_TEST [--seeds 1-6] [--only NAME] [--but NAME] [--jobs 2] [--first: ends at the first difference]
               [--workers N: so many processes in place of one with shared tables]
RT_TEST is the runtime built with HOOKS=RT_TEST sh native/rt/build.sh, or that of view.sh. The random requests start the program again and
again, so that the first search in a column, which makes its index, often comes in the middle of a transaction."""
import errno, http.client, json, os, random, re, resource, shutil, signal, socket, struct, subprocess, sys, tempfile, threading, time
import ends
from concurrent.futures import Future, ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__)); ARGS = sys.argv[1:]
def option(name, default):
    if name not in ARGS: return default
    i = ARGS.index(name); v = ARGS[i + 1]; del ARGS[i:i + 2]; return v
SEEDS, ONLY, BUT, JOBS, MANY, FIRST = option("--seeds", "1-6"), option("--only", ""), option("--but", "?"), int(option("--jobs", 2)), option("--workers", "1"), "--first" in ARGS
ARGS = [a for a in ARGS if a != "--first"]
ZC, RT = (os.path.abspath(a) for a in ARGS)
BOX = ends.temp("same-"); running = set(); resource.setrlimit(resource.RLIMIT_CORE, (0, 0))

class Different(Exception): pass

def free_port(): # not one of those that the system gives to connections: another program could get it before ours listens
    while True:
        p = random.SystemRandom().randrange(10000, 32000)
        with socket.socket() as s:
            try: s.bind(("127.0.0.1", p)); return p
            except OSError: pass

class Client(http.client.HTTPConnection):
    def connect(self):
        end = time.time() + 90
        while True: # with no free port left on this machine nothing has reached the service: that is no answer of it
            try: super().connect(); break
            except OSError as e:
                if e.errno != errno.EADDRNOTAVAIL or time.time() > end: raise
                time.sleep(.2)
        self.sock.setsockopt(socket.SOL_SOCKET, socket.SO_LINGER, struct.pack("ii", 1, 0)) # and this one takes none away for the next 30 s

class Server:
    def __init__(self, exe, folder, workers, more=(), **env):
        self.folder, self.file, self.flag, self.workers = folder, folder + "/tables.jsonl", folder + ".flag", workers
        if os.path.exists(self.flag): os.remove(self.flag) # nothing had to be stored any more
        self.out, self.err = open(folder + ".out", "ab"), open(folder + ".err", "ab")
        for go in range(5): # another program may take the port before this one listens: that says nothing
            before = os.path.getsize(folder + ".err")
            if self.start(exe, folder, workers, more, env): return
            if "address already in use" not in open(folder + ".err", errors="replace").read()[before:]: break
        raise Different(f"workers {workers}: it does not start ({self.p.poll()}): {self.said()}")

    def start(self, exe, folder, workers, more, env):
        self.port = free_port()
        os.makedirs(folder, exist_ok=True); self.p = subprocess.Popen([BOX + "/" + exe, str(self.port), folder] + [*more], stdout=self.out, stderr=self.err,
                                  env={**os.environ, "ZEPTO_WORKERS": MANY if workers else "0", "ZEPTO_TEST_PASS": "1", "ZEPTO_TEST_FSYNC": self.flag, **{k: str(v) for k, v in env.items()}})
        running.add(self.p); self.c = None; end = time.time() + 60
        while self.p.poll() is None and time.time() < end:
            try: self.c = self.conn(); self.c.connect(); return True
            except OSError: time.sleep(.004)
        return False

    def until(self, there): # until somebody listens, or nobody does
        end = time.time() + 30
        while self.p.poll() is None and time.time() < end:
            with socket.socket() as k:
                if (k.connect_ex(("127.0.0.1", self.port)) == 0) == there: return
            time.sleep(.004)
    def said(self): return open(self.folder + ".err", errors="replace").read()[-500:]
    def conn(self): return Client("127.0.0.1", self.port, timeout=60)
    def ask(self, method, path, body=None, c=None):
        k = c or self.c
        try: k.request(method, path, None if body is None else json.dumps(body), {"Content-Type": "application/json"} if body is not None else {}); r = k.getresponse(); return r.status, r.read().decode("utf-8", "replace")
        except (OSError, http.client.HTTPException) as e:
            k.close(); time.sleep(.05); return type(e).__name__, self.p.poll()
    def run(self, *ops): return self.ask("POST", "/run", list(ops))
    def run2(self, c, *ops): return self.ask("POST", "/run", list(ops), c)
    def rows(self): return [self.ask("GET", p) for p in ("/nodes", "/leaves", "/logs", "/held", "/held2")]
    def lose(self): open(self.flag, "w").write("x") # the next fsync fails
    def stop(self):
        self.mb = 0
        if self.p.poll() is None:
            self.p.send_signal(signal.SIGTERM); late = threading.Timer(60, self.p.kill); late.start(); done = 0
            while sys.platform == "linux" and not done: # ru_maxrss begins there with what this program once had. The program may go on for long after serve()
                self.mb = next((int(l.split()[1]) >> 10 for l in open(f"/proc/{self.p.pid}/status") if l.startswith("VmHWM")), self.mb)
                done, code, used = os.wait4(self.p.pid, os.WNOHANG); time.sleep(0 if done else .002)
            if not done: _, code, used = os.wait4(self.p.pid, 0)
            late.cancel()
            self.p.returncode = os.waitstatus_to_exitcode(code); self.mb = self.mb or used.ru_maxrss >> 20 # at most
        running.discard(self.p); self.out.close(), self.err.close(); return self.p.returncode

def lines(path): return open(path, "rb").read().split(b"\n", 1)[-1] # the first one has a key of its own in every folder

def two(name): # a folder for each of the two
    d = tempfile.mkdtemp(prefix=name + "-", dir=BOX); out = [f"{d}/{w}" for w in (0, 1)]; [os.mkdir(x) for x in out]; return out

def both(what, folders, f, exe="new", shared={}, **env): # f(server) with both side by side; returns what it gives without the switch. shared: only for the other one
    def one(w):
        s = Server(exe, folders[w], w, **env, **(shared if w else {}))
        try: a = f(s)
        finally: code = s.stop(); getattr(s, "end", int)()
        return a, code, open(folders[w] + ".out").read(), lines(s.file)
    with ThreadPoolExecutor(2) as pool: x, y = pool.map(one, (0, 1))
    for part, a, b in zip(("answers", "exit code", "output", "file"), x, y):
        if a == b: continue
        if part == "answers" and isinstance(a, list): i = next((i for i, (p, q) in enumerate(zip(a, b)) if p != q), 0); part, a, b = f"answer {i}", a[i], b[i]
        raise Different(f"{what}: {part}\n    without: {str(a)[-300:]}\n    with:    {str(b)[-300:]}\n    {open(folders[1] + '.err', errors='replace').read()[-300:]}")
    return x[0]

# --- one case for each fault that was found here ---

def o(k, id=0, n=0, m=0, s="", o=None, t=None): return {"k": k, "id": id, "n": n, "m": m, "s": s, "o": o, "t": t}
FIVE = [o("node", s=f"p{i}", n=i) for i in range(1, 6)]

def first_search(): # the index of a column is made inside of the transaction that has changed the column
    for what, before, then in (
            ("a new row takes the value of one that goes", [o("plain", s="x")], [o("replace", 1, 5), o("by w"), o("by qty")]),
            ("a new row takes the reference of one that goes", [o("plain", s="x"), o("leaf", 1, 1)], [o("leaf", 1, 2), o("leaf gone", 1), o("others"), o("by n", n=2)]),
            ("two rows change places", FIVE, [o("kind", 1, 2), o("kind", 2, 1), o("by kind", n=1), o("by kind", n=2), o("node gone", 1), o("by kind", n=2)]),
            ("all move on by one", FIVE, [o("qty", i, i % 5) for i in range(1, 6)] + [o("by qty", n=i) for i in range(5)]),
            ("a delete searches first, and the reference may be none", FIVE + [o("link", 5, o=1)], [o("link", 3, o=1), o("link", 4, o=1), o("link", 5, o=2), o("try node gone", 1), o("by link", o=1)]),
            ("a delete searches first, and takes the others with it", FIVE + [o("parent", 5, o=1)], [o("parent", 3, o=1), o("parent", 4, o=1), o("parent", 5, o=2), o("try node gone", 1), o("by parent", o=1)])):
        d = two("first"); got = both(what, d, lambda s: [s.run(*before)]); got += both(what, d, lambda s: [s.run(*then)] + s.rows()); both(what + ", and a new start", d, Server.rows)
        if [a for a in got if a[0] != 200]: raise Different(f"{what}: this is no test: {got}")

def migrated(): # rows that a migrate has put into variables can be changed
    d = two("migrated"); both("the old data", d, lambda s: [s.run(*FIVE, o("leaf", 1, 1), o("spot", 2, 3, s="x"))], exe="old")
    got = both("rows from a migrate", d, lambda s: s.rows() + [s.run(o("last name", s="new name"), o("held qty", n=1), o("held spot", n=2, s="y"), o("hold", 3), o("in", 3), o("by name", s="new name")), s.run(o("held gone", n=4), o("held name", n=5, s="z"))] + s.rows())
    if got[5][0] != 200: raise Different(f"rows from a migrate: this is no test: {got[5]}")
    both("rows from a migrate, and a new start", d, Server.rows)
    d = two("many"); both("many rows of the old version", d, lambda s: [s.run(*FIVE, *[o("leaf", 1 + i % 5, i, 1, s="x") for i in range(3000)], *[o("log", s="x")] * 3000)], exe="old")
    for stress in (31, 47): # what was read is let go row by row, and memory is collected in between
        e = [shutil.copytree(x, f"{x}.{stress}") for x in d]; both("many rows and a migrate", e, Server.rows, STRESS=stress)

def far_apart(): # own rows whose ids are far from each other come and go, and memory is collected in between: the tree that finds them changes all the time
    d = two("apart"); r = random.Random(1); both("rows for it", d, lambda s: [s.run(*FIVE, *[o("log", s="x")] * 5000, *[o("mark", n=i % 3) for i in range(300)])])
    ops = [[o(r.choice(["try log text", "try log text", "try log gone"]), i, s=f"{i}") for i in r.sample(range(1, 5200), r.choice([1, 3, 40]))] for _ in range(250)]
    got = both("ids far apart", d, lambda s: [s.run(*x) for x in ops] + s.rows() + [s.ask("GET", "/seen")] * 2, STRESS=3)
    if [a for a in got if a[0] != 200]: raise Different(f"ids far apart: this is no test: {[a for a in got if a[0] != 200][0]}")

def long_values(): # they have blocks of their own, which stay when a row changes elsewhere
    d = two("long"); r = random.Random(3); n = 12; plan = []
    first = [*FIVE, *[o("leaf", 1 + i % 5, i, 3, s="data") for i in range(n)], *[o("big", 1 + i, 100 * i, s="x") for i in range(n)], *[o("memo long", 1 + i, 30 * i, s="key") for i in range(5)]]
    for i in range(120):
        some = [o("try big", r.randint(1, n), r.choice([0, 200, 230, 240, 300, 5000, 70000]), s=r.choice("ab")), o("try n", r.randint(1, n), 1000 + i), o("try data", r.randint(1, n), s="d" * r.choice([1, 40, 300])),
                o("try other", r.randint(1, n), o=r.randint(1, 5)), o("try memo turned", r.randint(1, 5)), o("try qty", r.randint(1, 5), i % 100)]
        if i % 40 == 39: some = [o("try leaf gone", r.randint(1, n)), o("try leaf", 1, 5000 + i), o("try memo long", 2, 50, s="new")]
        plan.append((i % 7 == 3, r.sample(some, r.randint(1, len(some))), i % 5 == 0))
    def steps(s):
        out = [s.run(*first)]
        for lose, ops, look in plan:
            if lose: s.lose()
            out.append(s.run(*ops))
            if look: out += s.rows() + [s.ask("GET", "/memos")]
        return out + s.rows()
    for stress in ({}, {"STRESS": 9}):
        ok = [a[0] == 200 for a in both("long values", d, steps, **stress)]
        if sum(ok) < 100 or not stress and all(ok): raise Different(f"long values: this is no test: {sum(ok)} of {len(ok)} requests did something")
        first = [o("node", s=f"again {stress}")]
    both("long values, and a new start", d, Server.rows)

def like_addresses(): # numbers that would be addresses in the shared memory (16 GB)
    ns = Future()
    def numbers(s): # both get the same. Linux says where it lies; macOS puts it at the bottom
        if not s.workers: return ns.result(30)
        at = [k << 33 for k in range(256)]
        if sys.platform == "linux": maps = [[int(x, 16) for x in l.split()[0].split("-")] for l in open(f"/proc/{s.p.pid}/maps")]; at = [a for lo, hi in maps if hi - lo > 1 << 33 for a in range(lo, hi, 1 << 26)][:600]
        ns.set_result([a | 64 for a in at]); return ns.result()
    def f(s): n = numbers(s); return [s.run(*FIVE), s.run(*[o("leaf", 1, x, 3, s="data") for x in n]), *[s.run(*[o("data", i + 1, s=t) for i in range(len(n))]) for t in "abc"], s.run(*[o("leaf gone", i + 1) for i in range(0, len(n), 2)])] + s.rows()
    both("numbers like addresses", two("numbers"), f)

def after_serve(): # what the program changes when serve() has returned lives on in the memory
    d = two("after"); both("after serve()", d, lambda s: [s.run(*FIVE)]); both("after serve(), rows that were read", d, lambda s: s.rows())
    mb = []; both("after serve(), 600 MB of changes", two("much"), lambda s: [s.run(*FIVE), s.ask("POST", "/set?n=-3000"), setattr(s, "end", lambda: mb.append((s.workers, s.mb)))])
    if len(mb) != 2 or max(mb)[1] > min(mb)[1] + 200: raise Different(f"after serve(), 600 MB of changes: with and without the switch it took so many MB: {mb}")
    if len(open(d[0] + ".out").read().split("\n")) != 13: raise Different("after serve(): this is no test: " + open(d[0] + ".out").read())

def half_stored(): # one line is on the disk, the fsync of the next one fails, and the server, which was busy, hears of both at once
    for go in range(6):
        d = two("half")[1]; s = Server("new", d, 1, ZEPTO_TEST_SYNC_MS=200); s.ask("POST", "/run", [o("node", s="zero")]); got = {}
        def call(at, name, *a): time.sleep(at); got[name] = s.ask(*a, c=s.conn())
        ts = [threading.Thread(target=call, args=a) for a in ((0, "A", "POST", "/run", [o("node", s="A")]), (.06, "B", "POST", "/run", [o("node", s="B")]), (.1, "slow", "GET", "/slow?ms=700"))]
        [t.start() for t in ts]; time.sleep(.26); s.lose(); [t.join() for t in ts]
        there = [r["name"] for r in json.loads(s.ask("GET", "/nodes")[1])]; want = ["zero"] + [n for n in "AB" if got[n][0] == 200]
        more = s.run(o("node", s="C")); want += ["C"] * (more[0] == 200); code = s.stop(); s = Server("new", d, 1); rows = json.loads(s.ask("GET", "/nodes")[1]); s.stop()
        if there != want[:len(there)] or [r["name"] for r in rows] != want or len({r["id"] for r in rows}) != len(rows) or code: raise Different(f"half stored: answered {got}, {more}; there were {there}, after a new start {rows} ({code})")
        if got["A"][0] == 200 != got["B"][0]: return
    raise Different("half stored: this is no test: the fsync did not fail at the right moment in 6 goes")

def second_folder(): # serve() again with another folder, on which the migrates have to run, and with one more in between that fails
    last = o("node", s="newer", n=8), o("by kind", n=0), o("node gone", 2)
    with socket.socket() as taken:
        taken.bind(("127.0.0.1", 0)); taken.listen(); port = taken.getsockname()[1]
        for what, first in (("nothing before", []), ("one row before", [o("node", s="p1")]), ("many before", FIVE + [o("leaf", 1, 1), o("link", 2, o=1), o("log", s="x", o=1)])):
            for lose, refused in ((False, False), (True, False), (False, True), (True, True)): # the first change of the second folder is lost; one is refused
                name = f"a second folder, {what}, disk fails {lose}, one refused {refused}"; d, b, c = (two("second") for _ in "123")
                for x in (b, c): both("the old data", x, lambda s: [s.run(*FIVE, o("leaf", 1, 1), o("link", 3, o=5))], exe="old")
                def go(w):
                    s = Server("new", d[w], w, more=[b[w]] + [c[w], str(port)] * refused, **({"ZEPTO_TEST_SYNC_MS": 100} if lose else {})); out = [s.run(*first)] if first else []
                    if lose: out.append(s.ask("POST", "/set?n=-1"))
                    s.ask("GET", "/seen") # between listen() and the first turn of the loop a SIGTERM still ends the program as if it knew nothing of it
                    s.p.send_signal(signal.SIGTERM); end = time.time() + 40; s.c.close(); a = (0, "")
                    if lose: s.until(False), s.until(True), s.lose() # at once: an fsync for nothing would meet it
                    while s.p.poll() is None and time.time() < end and "from migrate" not in str(a[1]): time.sleep(.02); a = s.ask("GET", "/nodes")
                    out += s.rows() + [s.run(o("node", s="new", n=7))] + s.rows() + [s.run(*last)] + s.rows(); code = s.stop(); files = []
                    for x in [b] + [c] * refused: s = Server("new", x[w], w); out += s.rows(); s.stop(); files.append(lines(x[w] + "/tables.jsonl"))
                    return out, code, open(d[w] + ".out").read(), files
                with ThreadPoolExecutor(2) as pool: x, y = pool.map(go, (0, 1))
                if x != y:
                    i = next((i for i, (p, q) in enumerate(zip(x[0], y[0])) if p != q), -1); raise Different(f"{name}: answer {i}, exit codes {x[1], y[1]}\n    without: {str(x[0][i])[:300]} {x[2][-200:]}\n    with:    {str(y[0][i])[:300]} {y[2][-200:]}\n    {open(d[1] + '.err').read()[-300:]}")
                names = lambda a: [r["name"] for r in json.loads(a[1])]; old = ["p1", "p2", "p3", "p4", "p5", "from migrate"]; at = -10 if refused else -5
                for got, want in [(names(x[0][at]), old[:1] + old[2:] + ["new"] * (not lose) + ["newer"])] + [(names(x[0][-5]), old)] * refused:
                    if got != want: raise Different(f"{name}: there are {got}, not {want}")
                if refused and [r["text"] for r in json.loads(x[0][-3][1])][-1:] != ["7"]: raise Different(f"{name}: what was answered after a serve() that was refused is not stored: {x[0][-3]}")

def unwritable(): # serve() again, with folders that are taken and then have no file: no change may be answered as if it were stored
    b, none, ro, more, c = (two("cannot") for _ in "12345"); both("the old data", c, lambda s: [s.run(*FIVE)], exe="old"); both("a file to read only", ro, lambda s: [s.run(*FIVE)])
    if os.geteuid() == 0: raise Different("unwritable: this is no test: root can write everything")
    for w in (0, 1): os.chmod(ro[w] + "/tables.jsonl", 0o400), os.chmod(none[w], 0o500), os.chmod(more[w], 0o500)
    def go(w):
        s = Server("new", b[w], w, more=["cannot", none[w], ro[w], more[w], c[w]]); out = [s.run(*FIVE)]
        s.p.send_signal(signal.SIGTERM); end = time.time() + 40; s.c.close(); a = (0, "")
        while s.p.poll() is None and time.time() < end and "from migrate" not in str(a[1]): time.sleep(.02); a = s.ask("GET", "/nodes")
        out += [s.run(o("node", s="new", n=7))] + s.rows(); code = s.stop(); said = open(b[w] + ".out").read()
        for x in (b, c): s = Server("new", x[w], w); out += s.rows(); s.stop()
        return out, code, said, [lines(x[w] + "/tables.jsonl") for x in (b, ro, c)], os.listdir(none[w]) + os.listdir(more[w])
    with ThreadPoolExecutor(2) as pool: x, y = pool.map(go, (0, 1))
    for what, p, q in zip(("answers", "exit code", "output", "files", "the folder without a file"), x, y):
        if p != q: raise Different(f"unwritable: {what}\n    without: {str(p)[-600:]}\n    with:    {str(q)[-600:]}\n    {open(b[1] + '.err').read()[-300:]}")
    said = [l for l in x[2].splitlines() if l[:1].isdigit()]; names = [[r["name"] for r in json.loads(x[0][i][1])] if x[0][i][0] == 200 else x[0][i] for i in (2, 7, 12)]; five = ["p1", "p2", "p3", "p4", "p5"]
    if said != ["500 503", "503 503", "503 503", "200 200"]: raise Different(f"unwritable: the changes were answered with {said}: {x[2]}")
    if names[1] != five or names[2] != five + ["from migrate", "new"] or names[0] != names[2]: raise Different(f"unwritable: there are {names}")

def far_back(): # the disk loses several changes at once, and one of the later ones has changed a row that was stored long before: it must be there as it was
    for go in range(8):
        d = two("far")[1]; s = Server("new", d, 1, ZEPTO_TEST_SYNC_MS=250); s.run(*FIVE); before = s.rows(); got = [None] * 9; s.lose()
        def call(i): time.sleep(.015 * i); got[i] = s.ask("POST", "/run", [o("name", 2, s="another name")] if i == 3 else [o("node", s=f"new{i}{k}") for k in range(1 if i < 3 else 12)], c=s.conn())
        ts = [threading.Thread(target=call, args=(i,)) for i in range(9)]; [t.start() for t in ts]; [t.join() for t in ts]
        after = s.rows(); more = s.run(o("node", s="C")); there = s.rows(); code = s.stop(); s = Server("new", d, 1); again = s.rows(); s.stop()
        if 200 in [a[0] for a in got]: continue # it came too late, and the disk worked again
        names = [r["name"] for r in json.loads(there[0][1])] if there[0][0] == 200 else there[0]
        if after != before or again != there or more[0] != 200 or names != ["p1", "p2", "p3", "p4", "p5", "C"] or code: raise Different(f"far back: {got}\n    before: {before[0]}\n    after:  {after[0]}\n    {more}, {names}, exit code {code}\n    {s.said()}")
        return
    raise Different("far back: this is no test: the changes never met in one loss")

def let_go(): # what a change replaces is given back as soon as the disk has the change: 120 MB of changes, one after the other
    mb = []; text = "0123456789" * 7
    both("120 MB of changes", two("let"), lambda s: [s.run(*FIVE, o("leaf", 1, 1))] + [s.run(o("big", 1, 17000 + i % 9, s=text)) for i in range(100)] + [setattr(s, "end", lambda: mb.append((s.workers, s.mb)))])
    if len(mb) != 2 or max(mb)[1] > min(mb)[1] + 60: raise Different(f"120 MB of changes: with and without the switch it took so many MB: {mb}")

def full_at_once(): # what the requests before have left behind must not count
    s = Server("new", two("batches")[1], 1, ZEPTO_MEMORY="48M"); n, no = 0, []
    while no[-3:] != [n] * 3:
        if s.run(*[o("log", s="x" * 3000)] * 300)[0] == 200: n += 1
        else: no.append(n)
    s.stop()
    if no[0] < n - 1 or n < 30: raise Different(f"full: {n} times 300 rows, and there was no room for some after {no}")

def full(size, kind, limit): # the memory is full: everything but new rows must go on, for many clients at once, too, and the next start at the same limit must work. The
    # rows are changed in another order than their ids. kind: "log"; "wide", a row with several long texts; "key", many small rows with several unique columns: all of them are filed while what reading the file has left is still there
    d = two("full")[1]; env = {"ZEPTO_MEMORY": f"{limit}M"}; s = Server("new", d, 1, **env, ZEPTO_TEST_SYNC_MS=30); s.run(*FIVE); wide = kind == "wide"; n, some = 0, 5000 if size < 99 else 20 if wide else 100; many = some
    def new(i): return o("wide", n=i, m=size) if wide else o("key", n=i + 9, s="x" * size) if kind == "key" else o("log", s="x" * size)
    while some: # as many at once as still go
        if s.run(*[new(n + i) for i in range(some)])[0] == 200: n += some
        else: some //= 10
    first, gone, again = {"wide": (7, "node gone", "wide again"), "log": (2, "log gone", "log text"), "key": (2, "key gone", "key text")}[kind]
    few = many // 10 # so much fits at once, also when nearly nothing is left
    def other(i, n): return o(again, i, m=n, s="" if wide else "y" * n)
    def patient(s, ops, c=None): # 503: too many large requests at the moment
        for _ in range(100):
            if (a := s.run2(c, *ops))[0] != 503: return a
            time.sleep(.02)
        return a
    def works(s, id, one=16, room=True): # one row in 16 goes, and there is room for some new ones
        much = [("last", [o("last", s="p1")]), ("256 KB", [o("much", n=1 << 18)]), *[("delete", [o(gone, i) for i in range(at, min(at + few, id + n // one))]) for at in range(id, id + n // one, few)],
                ("change", [other(id + n // one, size)]), *[("new", [new(n + id + at + i) for i in range(few)]) for at in range(0, n // one // 4, few)],
                *[("much", [o("much", n=1 << 18)])] * 4, ("longer", [other(id + n // one + 1 + i, size + 90) for i in range(few)])]
        bad = [(what, a) for what, ops in much if (room or what not in ("new", "longer")) and (a := patient(s, ops))[0] != 200]
        if bad: raise Different(f"full, rows of {size}: {n} rows, {len(bad)} of {len(much)} requests fail: {bad[0]}\n    {s.said()}")
    works(s, first, 64 if size > 99 else 16); works(s, first + n // 16 + 1); turn = n // 8 + 2; part = 50 if size < 99 else 8 if wide else 100; ids = list(range(first + turn, first + n)) if size != 3000 else list(range(first + turn, first + n - part, part)); random.Random(size).shuffle(ids); ids = ids[:100000]; ks = [s.conn() for _ in range(64 if size == 3000 else 16)] # 64: 20 MB wait for the disk
    parts = [[o("logs text", i, n=part, m=size - 13, s="y")] for i in ids] * 3 if size == 3000 else [[other(i, size) for i in ids[at:at + part]] for at in range(0, len(ids), part)]
    def change(k): return [a for ops in parts[k::len(ks)] if (a := patient(s, ops, ks[k]))[0] != 200]
    with ThreadPoolExecutor(64) as pool: bad = sum(pool.map(change, range(len(ks))), [])
    if bad: raise Different(f"full, rows of {size}: {len(bad)} of {len(parts)} changes at the same time fail: {bad[0]}\n    {s.said()}")
    [k.close() for k in ks]; works(s, first + turn); count = s.run(o("count")); code = s.stop()
    for mb in range(32, limit): # with less it starts, or says that it cannot
        try: Server("new", d, 1, ZEPTO_MEMORY=f"{mb}M").stop()
        except Different as e:
            if "not start (1)" not in str(e) or "the data was not changed" not in str(e): raise
    s = Server("new", d, 1, **env); same = s.run(o("count")); find = [s.run(*[o("much", n=1 << 18)] * 30, x)[0] for x in (o("by code", o=3), o("logs index", s="nowhere"))] # the first search makes an index, and what the request has made before must not count
    works(s, first + 2 * turn, room=kind != "key"); code = code or s.stop() # (without the switch such a service refuses every change by now)
    if n < many or same != count or code or find != [200, 200]: raise Different(f"full, rows of {size}: {n} rows, {count}, after the start {same}, first searches {find}, exit code {code}\n    {s.said()}")

def full_long(): # full of long texts: one request gives hundreds of them another one of the same length, because the old ones go. macOS has larger pages, and room for fewer
    s = Server("new", two("full")[1], 1, ZEPTO_MEMORY="48M"); s.run(*FIVE); n = 0
    while s.run(*[o("log", s="x" * 3000)] * 100)[0] == 200: n += 100
    bad = [k for k in range(100, 441 if sys.platform == "linux" else 321, 20) if s.run(o("logs text", 2, n=k, m=2990, s="zu"[k // 20 % 2]))[0] != 200]; code = s.stop()
    if n < 10000 or bad or code: raise Different(f"full of long texts: {n} rows, refused: {bad} rows at once, exit code {code}\n    {s.said()}")

def full_beside(): # two thirds are full, some change rows, others read: what requests hold while they wait must not take the room from the changes
    s = Server("new", two("beside")[1], 1, ZEPTO_MEMORY="64M"); s.run(*FIVE); n = 13000; [s.run(*[o("log", s="x" * 3400)] * 100) for _ in range(n // 100)]; over = time.time() + 5; out = []
    def go(k):
        r = random.Random(k); c = s.conn()
        while time.time() < over: out.append((k % 2, s.run2(c, o("logs text", r.randint(2, n - 50), n=40, m=3387, s="z")) if k % 2 else s.ask("GET", f"/line?id={r.randint(2, n)}", c=c)))
    with ThreadPoolExecutor(32) as pool: list(pool.map(go, range(32)))
    code = s.stop(); bad = [a for _, a in out if a[0] != 200]; changes = sum(k for k, _ in out)
    if len(bad) > changes // 50 or changes < 200 or code: raise Different(f"full, and others read: {len(bad)} of {changes} changes and {len(out) - changes} reads fail: {bad[:1]}, exit code {code}\n    {s.said()}")

def full_lines(): # memory runs out while a line is made, at any place of it. The service goes on, and what it has confirmed is there after the next start
    for k in (19, 20):
        d = two("lines")[1]; env = {"ZEPTO_MEMORY": "64M"}; s = Server("new", d, 1, **env); s.run(*FIVE, o("log", s="b" * 1000)); [s.run(*[o("log", s="x" * 2900)] * 100) for _ in range(135)]; no = 0
        s.run(o("log text", 1, s="c" * 1000)); size = (1 << k) - len(open(s.file, "rb").read().splitlines(True)[-1]) + 1000 # so the line is as long as the room that its text has when it grows
        for i in range(400):
            if s.run(o("ballast", n=100000 if i % 2 else 28000))[0] != 200 and (no := no + 1) > 9: break
            a = s.run(o("logs text", 1, n=1, m=size + i % 5 - 1, s=chr(100 + i % 9)))
            if a[0] == 200: last = chr(100 + i % 9) * (size + i % 5)
            elif a[0] != 500: raise Different(f"a line of 2^{k} bytes: {a}, {s.said()}")
        s.run(o("forget")); a = [s.ask("GET", "/line?id=1")]; codes = [s.stop()]; s = Server("new", d, 1, **env); a.append(s.ask("GET", "/line?id=1")); codes.append(s.stop())
        if codes != [0, 0] or no < 9 or a != [(200, json.dumps(last))] * 2 and a != [(200, last)] * 2: raise Different(f"a line of 2^{k} bytes: exit codes {codes}, refused {no}, {[(x, y[:9], len(y)) for x, y in a]} but not {last[:9]}, {len(last)}\n    {s.said()}")

def refused(): # the tables of the next version need more memory. Whether its start has changed the file is what it says
    d = two("refused")[1]; s = Server("old", d, 0); [s.run(*[o("log", s="x" * 20)] * 10000) for _ in range(48)]; s.stop(); was = open(d + "/tables.jsonl", "rb").read(); seen = set()
    for mb in (32, 47, 62, 77, 92):
        e = f"{d}.{mb}"; shutil.copytree(d, e); said = ""
        try: Server("new", e, 1, ZEPTO_MEMORY=f"{mb}M").stop()
        except Different as x: said = str(x)
        same = open(e + "/tables.jsonl", "rb").read() == was; seen.add((bool(said), same)); shutil.rmtree(e)
        if said and ("not start (1)" not in said or ("the data was not changed" in said) != same): raise Different(f"refused with {mb} MB, the file is as before: {same}: {said}")
    if not {(True, True), (False, False)} <= seen: raise Different(f"refused: this is no test: {seen}")

def tried(): # the first folder cannot be written anew. That says nothing about the second one, whose file is mostly history
    a, b = two("tried")
    if os.geteuid() == 0: raise Different("tried: this is no test: root can write everything")
    for w in (0, 1):
        x, y = f"{a}/{w}", f"{b}/{w}"; os.mkdir(x), os.mkdir(y); s = Server("new", y, w); s.ask("POST", "/set?n=1"); s.p.kill(); s.stop(); last = open(y + "/tables.jsonl", "rb").readlines()[-1]
        open(y + "/tables.jsonl", "ab").write(last * 1300); s = Server("new", x, w, more=[y]); s.run(*FIVE); os.chmod(x, 0o500)
        def some(k): c = s.conn(); [s.ask("POST", f"/set?n={n}", c=c) for n in range(k, 1300, 16)]; c.close()
        with ThreadPoolExecutor(16) as pool: list(pool.map(some, range(16)))
        os.chmod(x, 0o700); first = len(open(x + "/tables.jsonl", "rb").readlines()); s.p.send_signal(signal.SIGTERM); s.c.close(); end = time.time() + 40
        while s.p.poll() is None and time.time() < end and s.ask("GET", "/nodes") != (200, "[]"): time.sleep(.02) # until the second folder answers
        n = len(open(y + "/tables.jsonl", "rb").readlines()); s.stop()
        if first < 1300 or n > 1000: raise Different(f"tried, workers {w}: the first file has {first} lines, the second one {n}")

def waits(): # an answer waits for the disk and is a text of a row. This row changes, the disk has it, and before the answer goes out others commit
    def text(n): return f"{n}:" + chr(97 + n % 26) * (1900 + n % 50)
    def path(m, id, n): return "line" if m == "GET" and n % 5 == 0 and id < 41 else "text"
    def ask(k, all): k.sendall(b"".join(f"{m} /{path(m, id, i)}?id={id}{n} HTTP/1.1\r\nHost: x\r\nContent-Length: 0\r\n\r\n".encode() for i, (m, id, n) in enumerate(all)))
    def answer(f):
        status, head, l = f.readline(), {}, b"x"
        while l.strip(): l = f.readline(); head.update([l.lower().split(b":", 1)] if b":" in l else [])
        if b"transfer-encoding" not in head:
            a = f.read(int(head.get(b"content-length", 0))); parts = {a} | ({head[b"content-type"].strip(), head[b"x-text"].strip()} if b"x-text" in head else set())
            return status.split()[1:2], b" and ".join(parts).decode("utf-8", "replace") # all three are the text
        while (n := int(f.readline() or b"0", 16)): f.read(n + 2)
        return status.split()[1:2], "large" * (f.readline() == b"\r\n")
    s = Server("new", two("waits")[1], 1, STRESS=50, ZEPTO_MEMORY="32M"); [s.ask("POST", f"/text?id={i}&n={i}") for i in range(1, 42)]
    ks = [socket.create_connection(("127.0.0.1", s.port), 60) for _ in range(3)]; bad, seen, over = [], set(), time.time() + 5
    def one(i): # the answers go out from the last connection to the first. The last one asks for more than 1 MB, so what it changes then runs only when that is on its way
        k, n = ks[i], i; f = k.makefile("rb")
        def change(): nonlocal n; n += 3; return "POST", random.randint(1, 40), f"&n={n}"
        while time.time() < over and not bad:
            some = [change() for _ in range(5)] if i == 0 else [("GET", random.randint(1, 40), "") for _ in range(8)] if i == 1 else [change()] + [("GET", 41, "")] * 7 + [change() for _ in range(20)]
            ask(k, some)
            for at, (m, id, _) in enumerate(some):
                status, a = answer(f); n0 = a.split(":")[0]; must = "large" if id > 40 else text(int(n0)) if n0.isdigit() else ""
                if path(m, id, at) == "text" and id % 2 and id < 41: must = must[:-1] # a part of the text of the row; "/line" gives another one, which happens to be all of it
                if status != [b"200"] or m == "GET" and a != must: bad.append((status, a[:200]))
                if i == 1: seen.add(n0)
    with ThreadPoolExecutor(3) as pool: list(pool.map(one, range(3)))
    [k.close() for k in ks]; code = s.stop()
    if bad or code or len(seen) < 20: raise Different(f"answers that wait: {len(seen)} different texts, exit code {code}, {bad[:2]}\n    {s.said()}")
    return len(seen)

def moving(): # at the start all rows move, but never more than some are there twice, also if the program may have as much as it likes
    d = two("moving")[1]; s = Server("new", d, 1); s.run(*FIVE); [s.run(*[o("log", s="x" * 3000)] * 1000) for _ in range(40)]; s.stop(); mb = []; ids = []
    for w in (0, 1): # what the program itself counts: macOS counts shared memory once for each address that it has
        s = Server("new", d, w, ZEPTO_GC_STATS=1); ids.append(json.loads(s.run(o("node", s="n"))[1])[0]); s.run(o("node gone", int(ids[-1]))); s.stop(); mb.append(int(re.search(r"(\d+) bytes of the system at most", s.said())[1]) >> 20)
    s = Server("new", d, 1); ids.append(json.loads(s.run(o("node", s="n"))[1])[0]); s.stop() # the last lines have used up an id and left no row
    if ids != ["6", "7", "8"]: raise Different(f"after the start: ids {ids}")
    if mb[0] < 120 or mb[1] > mb[0] + 40: raise Different(f"a start with 120 MB of rows: without and with the switch the program had so many MB: {mb}")

def loops(): # over more rows than come at once, while they are changed, deleted, added, by the loop itself or by requests that commit on its way
    fill = [[o("node", s=f"p{i}", n=i) for i in range(1, 6)]] + [[o("leaf", 1 + i % 5, n=i, m=i, s="d") for i in range(k, k + 200)] for k in range(0, 1000, 200)]
    ways = ["walk", "walk all", "walk some", "walk two", "walk numbers", "walk twice", "walk until"]; does = ["leaf gone", "leaves gone", "leaves gone, fail", "leaves n", "leaves moved", "leaf new", "node gone", "clear", "loop gone"]
    def run(s):
        got = [s.run(*x) for x in fill]
        for i, (way, do) in enumerate((w, d) for w in ways for d in does):
            for m in (0, 1):
                k = 0 if do in ("node gone", "clear") else (3, 130, 0, 60)[(i + m) % 4]
                got += [s.run(o(way, k, 700 if way == "walk until" else 2, m, do), o("slices", 60, 20), o("walk list")), s.ask("GET", "/leaves")]
                if m or i % 5 == 0: got += [s.run(o("clear")), s.ask("GET", "/leaves")] + [s.run(*x) for x in [[{**p, "s": f"{p['s']} {i} {m}"} for p in fill[0]]]]; first = json.loads(got[-1][1])[0] if got[-1][0] == 200 else 1; got += [s.run(*[{**p, "id": int(first) + p["id"] - 1} for p in x]) for x in fill[1:]]
        return got
    got = both("loops", two("loops"), run)
    if len([1 for a in got if a[0] == 200]) < len(got) * .8: raise Different(f"loops: this is no test: {[a for a in got if a[0] != 200][:3]}")

def full_fits(): # as many rows as with one process, though each request leaves a copy of its own rows behind. Without the collection for a commit it is that many at times, but not on average
    fit = [[], []]
    for w in (0, 1, 1, 1, 1, 1):
        s = Server("new", two("fits")[w], w, ZEPTO_MEMORY="48M"); s.run(*FIVE); fit[w].append(0)
        while s.run(*[o("log", s="x" * 20000)] * 30)[0] == 200: fit[w][-1] += 30
        s.stop()
    if fit[0][0] < 1000 or sum(fit[1]) / 5 < fit[0][0] * .98: raise Different(f"full_fits: without and with the switch so many rows fit: {fit}")

PARTS = """struct Conf {
    xs: [int] = []
    fn look(self, f: fn() -> int) -> int { let a = sum(self.xs); f(); return a * 7 + sum(self.xs) }
}
table Row { k: int, up: Row.id? cascade, by: Row.id?, conf: Conf }
route POST "/fill" (n: int, m: int) -> int { for i in range(n) { Row.add(k=i, conf=Conf(xs=[x for x in range(m)])) }; return len(Row) }
route GET "/look" (id: int) -> Events { let r = Row.get(id)!; send(str(r.conf.look(() => { sleep(0.0001); return 0 }))) }
route POST "/more" (id: int) -> int { let r = Row.get(id)!; r.conf.xs.append(1); return len(r.conf.xs) }
route POST "/link" (id: int, to: int, along: bool) -> int { let r = Row.get(id)!; if along { r.up = to } else { r.by = to }; return r.id }
route POST "/undone" (id: int, other: int) -> int { let r = Row.get(id)!; r.up = none; r.by = none; Row.get(other)!.delete(); fail(418, "undone") }
route POST "/gone" (id: int) -> int { Row.get(id)!.delete(); return len(Row) }
route GET "/rows" () -> [(int, int?, int?)] { return [(r.id, r.up, r.by) for r in Row] }
fn main() { serve(port=int(args()[0]), data=args()[1]) }
"""

def held_parts(): # a method that only looks at a row waits: what the row had until then must go, and once
    build("parts", PARTS)
    def f(s): # 3,000 times 32 KB do not fit
        out = [s.ask("POST", "/fill?n=3&m=4000")]; c = s.conn()
        for i in range(3000):
            out.append(s.ask("GET", f"/look?id={1 + i % 3}", c=c))
            if i % 100 == 0: out.append(s.ask("POST", f"/more?id={1 + i % 3}"))
        if [a for a in out if a[0] != 200]: raise Different(f"held_parts, workers {s.workers}: {[a for a in out if a[0] != 200][:2]} {s.said()}")
        return out
    return len(both("held_parts", two("parts"), f, "parts", ZEPTO_MEMORY="32M"))

SLICES = """table T { k: int, s: str = "", n: int = 0 }
fn some(n: int) -> int { let c = 0; let l = T[0:n]; for t in l { c += len(t.s) }; return c }
route POST "/fill" () -> int { for i in range(1000) { T.add(k=i, s="x" * 900) }; return len(T) }
route POST "/slices" (n: int, keep: int) -> int {
    let c = some(n)
    let out: [str] = []
    for i in range(keep) { out.append("y" * 40 + str(i)) }
    T.get(1)!.n += 1
    return c + len(out)
}
fn main() { serve(port=int(args()[0]), data=args()[1]) }
"""

def full_slices(): # a request takes a quarter of the limit for copies of rows, and then as much for texts: the copies have to go back before it is refused
    build("slices", SLICES); got = []
    for fill in (48, 49):
        s = Server("slices", f"{BOX}/slices-{fill}", 1, ZEPTO_MEMORY="64M"); got += [s.ask("POST", "/fill")[0] for _ in range(fill)]
        got += [s.ask("POST", f"/slices?n={n}&keep=90000")[0] for n in (12000, 13000) for _ in range(8)]; s.stop()
    if got.count(200) < len(got) - 1: raise Different(f"full_slices: {len(got) - got.count(200)} of {len(got)} requests are refused: {set(got)} {s.said()}")

def undone_names(): # with no room for an index the tables know which ids a column names: a route that fails gives a row its reference back
    build("names", PARTS); d = two("names")
    def f(s): return [s.ask("POST", p) if "?" in p else s.ask("GET", p) for p in ("/fill?n=9&m=1", "/link?id=5&to=2&along=true", "/link?id=6&to=3&along=false", "/undone?id=5&other=2", "/gone?id=2", "/undone?id=6&other=3", "/gone?id=3", "/rows")]
    got = both("undone_names", d, f, "names", {"ZEPTO_TEST_NO_INDEX": 1})
    if [a[0] for a in got] != [200, 200, 200, 418, 200, 418, 409, 200] or [r[0] for r in json.loads(got[-1][1])] != [1, 3, 4, 6, 7, 8, 9]: raise Different(f"undone_names: this is no test: {got}")

def full_index(): # full tables: the index that a delete asks for leaves room for the deletes. It takes too much only with some numbers of rows
    build("index", """table Row { k: int, up: Row.id?, by: Row.id?, at: Row.id?, s: str }
route POST "/fill" (n: int) -> int { let m = len(Row); for i in range(n) { Row.add(k=m + i, s="x{i}") }; return len(Row) }
route POST "/gone" (id: int) -> int { Row.get(id)!.delete(); return len(Row) }
fn main() { serve(port=int(args()[0]), data=args()[1]) }
"""); d = two("index"); slow = 0
    for rows in range(230000, 290000, 2500):
        s = Server("index", d[0], 0, ZEPTO_MEMORY="1G")
        for n in [2500] if rows > 230000 else [10000] * 23: s.ask("POST", f"/fill?n={n}")
        s.stop(); shutil.rmtree(d[1]); shutil.copytree(d[0], d[1]); s = Server("index", d[1], 1, ZEPTO_MEMORY="32M")
        got = [s.ask("POST", f"/gone?id={i}") for i in range(3, 33, 3)]; s.stop(); slow += "goes through all rows" in s.said()
        if [a for a in got if a[0] != 200]: raise Different(f"full_index: with {rows} rows a delete is refused: {got[:2]}\n    {s.said()}")
    if not 0 < slow < 24: raise Different(f"full_index: this is no test: {slow} of 24 without an index")

def anew(): # at which change is the file written anew, if lines are lost before, or the new file cannot take the place?
    def fill(s, k):
        def some(i): c = s.conn(); return [s.ask("POST", f"/set?n={n}", c=c)[0] for n in range(i, k, 16)]
        with ThreadPoolExecutor(16) as pool: return [a for x in pool.map(some, range(16)) for a in x if a != 200]
    def go(s, loss, away):
        out, n, size = [], 0, 0
        while n < 1050:
            n += 1
            if n in loss: s.lose()
            if n == away[0]: os.rename(s.file, s.file + ".away"), os.mkdir(s.file)
            if n == away[1]: os.rmdir(s.file), os.rename(s.file + ".away", s.file)
            a = s.ask("POST", f"/set?n={n}")[0]
            if a != 200: out.append((n, a))
            if n == 8: out += fill(s, 978); n += 978
            now = os.path.getsize(s.file) if os.path.isfile(s.file) else size
            if now < size - 5000: return out + [("anew", n)]
            size = now
        return out
    for what, loss, away in (("a loss in a new folder", (5,), (0, 0)), ("no rename, and then a loss", (1012,), (990, 1008))):
        got = both("written anew: " + what, two("anew"), lambda s: go(s, loss, away))
        if not got or got[-1][0] != "anew" or len(got) != 1 + len(loss): raise Different(f"written anew: {what}: this is no test: {got}")

# --- random requests ---

TEXT = ["", "a", "b", "tag", "long text of more than sixteen bytes", "x" * 70]
WRITE = "node|node|plain|clone|leaf|leaf|leaf|log|node gone|leaf gone|replace|replace|name|parent|link|tag|w|pos|kind|qty|qty more|code|spot|spot set|spot hit|spots hit|spot name|memo|swap|move|other|n|data|big|held name|held qty|held spot|held gone|held leaf|last name|loop|loop gone|loop add".split("|")
READ = "hold|hold leaf|hold all|last|same|in|by tag|by kind|by parent|by link|by w|by pos|by qty|by code|by name|leaves|others|by n|logs|count".split("|")
LEAF = {"leaf gone", "move", "other", "n", "data", "big", "hold leaf"}

def some_op(r, nodes, leaves):
    k = r.choice(WRITE if r.random() < .6 else READ); x = r.random(); k = "clear" if x < .01 else "fail" if x < .03 else "forget" if x < .04 else k
    def pick(ids): return 100000 if r.random() < .03 else r.choice(ids) if r.random() < .8 else max(ids) + r.randint(1, 6)
    a = o(k, pick(leaves if k in LEAF else nodes), pick(nodes) if k in ("move", "swap") else r.choice([0, 0, 1, 2, 3, r.randint(0, 40), pick(nodes)]), r.choice([0, 0, 1, 50, 100, 101]), r.choice(TEXT) if r.random() < .3 else f"n{r.randint(0, 30)}")
    if r.random() < .6: a["o"] = pick(leaves if k in ("log", "logs") else nodes)
    if r.random() < .6: a["t"] = r.choice(["a", "b", "c", "a longer tag of the row"])
    if k != "fail" and r.random() < .97: a["k"] = "try " + k
    return a

def play(seed): # with every second seed the disk fails, too, and memory is collected all the time
    r = random.Random(seed); d = two(f"seed{seed}"); nodes, leaves, asked = [1], [1], 0; env = {"STRESS": 9} if seed % 2 == 0 else {}
    for life in range(12):
        ss = [Server("new", d[w], w, **env) for w in (0, 1)]
        try:
            for turn in range(r.choice([1, 1, 1, 2, 3, 20])):
                body = [some_op(r, nodes, leaves) for _ in range(r.choice([1, 2, 6, 15, 30]))]
                if env and r.random() < .2: [s.lose() for s in ss]
                for i, (x, y) in enumerate(zip(*([s.run(*body)] + s.rows() + [s.ask("GET", "/memos")] for s in ss))):
                    asked += 1
                    if x != y: raise Different(f"seed {seed}, life {life}, turn {turn}, answer {i} to {json.dumps(body)[:1500]}\n    without: {str(x)[:300]}\n    with:    {str(y)[:300]}\n    {ss[1].said()}")
                    if i in (1, 2) and x[0] == 200: ids = [q["id"] for q in json.loads(x[1])] or [1]; nodes, leaves = (ids, leaves) if i == 1 else (nodes, ids)
        finally: codes = [s.stop() for s in ss]
        if codes[0] != codes[1] or codes[0] < 0: raise Different(f"seed {seed}, life {life}: exit codes {codes}: {ss[1].said()}")
        if lines(ss[0].file) != lines(ss[1].file): raise Different(f"seed {seed}, life {life}: the files differ")
        if open(d[0] + ".out").read() != open(d[1] + ".out").read(): raise Different(f"seed {seed}, life {life}: they print something else")
    return asked

def build(name, t): os.mkdir(f"{BOX}/{name}.src"); open(f"{BOX}/{name}.src/main.zepto", "w").write(t); subprocess.run([ZC, "build", f"{BOX}/{name}.src", "-o", f"{BOX}/{name}", "--rt", RT, "--tls", TLS], check=True)

def main():
    text = open(HERE + "/same.zepto").read(); old = "\n".join(l for l in text.split("\n") if not l.startswith("migrate "))
    for name, t in (("new", text), ("old", old)): build(name, t)
    lo, hi = map(int, SEEDS.split("-")); cases = [(f.__name__, f) for f in (first_search, migrated, far_apart, long_values, like_addresses, after_serve, second_folder, unwritable, half_stored, far_back, let_go, waits, full_at_once, full_long, full_beside, held_parts, undone_names, full_lines, full_slices, refused, tried, moving, loops, full_fits, full_index, anew)] + [(f"full {a}", lambda a=a: full(*a)) for a in ((20, "log", 48), (3000, "log", 48), (10000, "wide", 48), (30, "key", 32))] + [(f"seed {s}", lambda s=s: play(s)) for s in range(lo, hi + 1)]
    cases = [c for c in cases if ONLY in c[0] and BUT not in c[0]]; bad = []
    def one(c):
        if FIRST and bad: return
        t = time.time()
        try: n = c[1](); print(f"{c[0]}: ok" + f", {n} answers" * bool(n) + f" ({time.time() - t:.0f} s)", flush=True)
        except Different as e: bad.append(c[0]); print(f"DIFFERENT: {e}", flush=True)
    with ThreadPoolExecutor(JOBS) as pool: list(pool.map(one, cases))
    print("SAME FAILED: " + ", ".join(bad) if bad else "SAME OK"); return bool(bad)

def end(*_): [p.kill() for p in list(running)]; shutil.rmtree(BOX, ignore_errors=True)
TLS = os.path.join(HERE, "../../native/rt/tls_arm64.elf")
if __name__ == "__main__":
    signal.signal(signal.SIGTERM, lambda *_: (end(), os._exit(1)))
    try: code = main()
    finally: end()
    sys.exit(code)
