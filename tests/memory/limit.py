#!/usr/bin/env python3
"""The limit for memory (native/rt/limit.c), with the service of limit/main.zepto: every request that wants too much gets 500 and
leaves nothing behind, all others go on, the process stays below its limit, and data that is too large is refused at the start.
  limit.py SERVICE [--port 8650] [--mb 256] [--dir D] [--only NAME]
The last line is LIMIT OK or LIMIT FAILED."""
import argparse, http.client, json, os, re, shutil, socket, subprocess, sys, tempfile, threading, time, urllib.parse

ap = argparse.ArgumentParser(); ap.add_argument("service"); ap.add_argument("--port", type=int, default=8650); ap.add_argument("--mb", type=int, default=256); ap.add_argument("--dir"); ap.add_argument("--only")
a = ap.parse_args(); bad = 0; MB = 1 << 20
emulated = sys.platform == "linux" and open(a.service, "rb").read(20)[18] != open(sys.executable, "rb").read(20)[18] # another processor
shared = os.environ.get("ZEPTO_WORKERS", "0") not in ("", "0") # the tables lie in memory that the system shows twice (native/rt/shared.c)
one, tables = a.mb // 4, a.mb - a.mb // 8 # what one request and what the tables may have

def check(ok, what, *seen):
    global bad
    if not ok: bad += 1; print("FOUND:", what, *(str(x)[:400] for x in seen), flush=True)
    return ok

running = []
class Service:
    def __init__(self, folder, **env):
        self.log = tempfile.TemporaryFile(dir=a.dir)
        while True:
            self.p = subprocess.Popen([os.path.abspath(a.service), str(a.port), folder], stderr=self.log, env={**os.environ, "ZEPTO_MEMORY": f"{a.mb}M", **env})
            if not emulated: break
            time.sleep(.2) # QEMU itself dies at 2 to 6 of 1,000 starts, of any program: again
            if self.p.poll() != -11 or self.said(): break
        self.most = 0; running.append(self.p)
        for _ in range(2000):
            if self.p.poll() is not None: return
            try: self.ask("/health", method="GET"); return
            except OSError: time.sleep(.01)
    def ask(self, path, method="POST", timeout=120, body=None, **query):
        c = http.client.HTTPConnection("127.0.0.1", a.port, timeout=timeout)
        c.request(method, path + ("?" + urllib.parse.urlencode(query) if query else ""), body, {"Content-Type": "application/json"} if body else {}); r = c.getresponse(); b = r.read(); c.close()
        return r.status, json.loads(b) if r.status == 200 and b[:1] in b"{[0123456789-" else b.decode()
    def said(self): self.log.seek(0); return self.log.read().decode("utf8", "replace")
    def memory(self): # megabytes, as the system counts them
        if emulated: return 0 # QEMU gives nothing back to the system
        if shared: # each page once; macOS does not say that
            return 0 if sys.platform == "darwin" else sum(int(x) for x in re.findall(r"Pss_(?:Anon|Shmem):\s*(\d+)", open(f"/proc/{self.p.pid}/smaps_rollup").read())) / 1024
        if sys.platform == "darwin":
            m = re.search(r"Footprint:\s*([\d.]+)\s*(KB|MB|GB)", subprocess.run(["footprint", "-p", str(self.p.pid)], capture_output=True, text=True).stdout)
            return float(m[1]) * {"KB": 1 / 1024, "MB": 1, "GB": 1024}[m[2]] if m else 0
        return int(re.search(r"RssAnon:\s*(\d+)", open(f"/proc/{self.p.pid}/status").read())[1]) / 1024
    def watch(self):
        while self.p.poll() is None and not self.stopped: self.most = max(self.most, self.memory()); time.sleep(.02)
    def watched(self, f):
        self.stopped = False; t = threading.Thread(target=self.watch); t.start()
        try: return f()
        finally: self.stopped = True; t.join()
    def end(self):
        self.p.terminate()
        try: return self.p.wait(20)
        except subprocess.TimeoutExpired: self.p.kill(); return "killed"

def whole(s, rows=None): # the table is whole: every way to count it says the same
    st, x = s.ask("/seen", "GET")
    if check(st == 200, "the table cannot be read", st, x, s.said()[-300:]):
        check(x["rows"] == x["items"] == x["by_group"] == x["by_key"] and x["notes"] == x["counted"], "the table is not whole", x)
        if rows is not None: check(x["rows"] == rows, "rows of a request that failed", x["rows"], "not", rows)

def requests(d):
    """Every way to want too much: 500 with a line in the log, soon, and the service goes on."""
    s = Service(d); s.ask("/begin")
    ways = [("/much", "POST", w) for w in ("huge", "large", "zeros", "double", "plus", "list", "ints", "map", "nodes", "global")] + [("/read", "GET", w) for w in ("list", "nodes")]
    def run():
        for path, method, w in ways:
            t = time.time(); st, x = s.ask(path, method, way=w); took = time.time() - t; said = s.said()
            check(st == 500 and "internal error" in x, f"{path} {w}", st, x)
            check(f"{path}: out of memory: " in said and f"ZEPTO_MEMORY={a.mb}M" in said and "main.zepto:" in said, f"{path} {w}: the log", said[-300:])
            check(("one request may hold" in said) == (w != "global"), f"{path} {w}: which limit", said[-300:])
            check(s.ask("/health", "GET")[0] == 200 and s.p.poll() is None, f"the service after {w}")
            st, x = s.ask("/garbage", "GET", mb=20); check(st == 200 or w == "global", f"an ordinary request after {w}", st, x, s.said()[-300:])
            if w == "global": check(s.ask("/forget")[1] > 1000, "the global list"); check(s.ask("/garbage", "GET", mb=20)[0] == 200, "after the global list is empty")
            print(f"  {path} {w}: 500 after {took*1000:.0f} ms, {s.most:.0f} MB at most so far", flush=True)
            s.log.seek(0); s.log.truncate()
        check(s.ask("/much", way="caught") == (200, 3), "a route that catches the error goes on")
    s.watched(run)
    check(s.most < a.mb * 1.125 + 24, f"more than the limit of {a.mb} MB", s.most)
    s.end()

def garbage(d):
    """What a request throws away does not count, nor what others hold: long streams and waiting requests beside large ones."""
    s = Service(d); got = {}
    def ask(name, *q, **k): got[name] = s.ask(*q, **k)
    def run():
        ts = [threading.Thread(target=ask, args=("stream", "/stream", "GET"), kwargs=dict(turns=400))]
        ts += [threading.Thread(target=ask, args=(f"hold {i}", "/hold", "GET"), kwargs=dict(mb=one * 6 // 10, seconds=1.5)) for i in range(3)]
        for t in ts: t.start()
        for i in range(8): check(s.ask("/garbage", "GET", mb=2 * a.mb)[0] == 200, "a request with much garbage", s.said()[-300:])
        for t in ts: t.join()
    s.watched(run)
    check(got["stream"][0] == 200 and got["stream"][1].count("data: ") == 400, "a stream that lives long", got["stream"], s.said()[-300:])
    for i in range(3): check(got[f"hold {i}"] == (200, f"data: {one * 6 // 10 * MB}\n\n"), "a request that holds less than it may", got[f"hold {i}"], s.said()[-300:])
    st, x = s.ask("/hold", "GET", mb=one * 5 // 4, seconds=0); check(st == 500, "a request that holds a quarter more than it may", st, x)
    # many at once, more than the limit together: some get 500, nobody dies
    ts = [threading.Thread(target=ask, args=(f"many {i}", "/hold", "GET"), kwargs=dict(mb=one * 7 // 10, seconds=1)) for i in range(12)]
    s.watched(lambda: ([t.start() for t in ts], [t.join() for t in ts])); st = [got[f"many {i}"][0] for i in range(12)]
    check(set(st) == {200, 500} and st.count(200) >= 2, "twelve that together want twice the limit", st)
    check(s.ask("/health", "GET")[0] == 200, "after them"); check(s.most < a.mb * 1.125 + 24, f"more than the limit of {a.mb} MB", s.most)
    print(f"  twelve at once: {st.count(200)} answers, {st.count(500)} times 500; {s.most:.0f} MB at most"); s.end()

def fill(d):
    """A table that grows up to the limit: the request that does not fit is undone, reading goes on, deleting makes room."""
    s = Service(d); s.ask("/begin"); rows = 0
    def run():
        nonlocal rows
        for size, n in ((3000, 5000), (20, 20000), (200000, 40)):
            before = s.ask("/seen", "GET")[1]["rows"]; k = 0
            while True:
                st, x = s.ask("/fill", n=n, size=size); k += 1
                if st != 200: break
                rows = x
            check(st == 500 and k > 1, f"a table that is full, rows of {size}", st, x)
            check("out of memory" in s.said(), "the log", s.said()[-300:]); whole(s, rows)
            st, x = s.ask("/fill", n=0, size=size); check(st == 500, "adding without end", st, x); whole(s, rows)
            st, x = s.ask("/grow", size=size * 2 + 500); check(st == 500, "all rows grow", st, x); whole(s, rows)
            check(s.ask("/garbage", "GET", mb=one)[0] == 200, "reading while the tables are full", s.said()[-300:])
            print(f"  rows of {size}: {rows} rows, then 500; {s.most:.0f} MB at most", flush=True)
            half, part = rows // 2, rows
            if shared: # a route that changes tables gets a copy of each row that it looks at: what goes in one request has to fit into the last eighth
                st, x = s.ask("/drop", n=half); check(st == 500 or st == 200 and x == rows - half, "deleting half of a full table", st, x)
                if st == 200: rows = x
                whole(s, rows); half, part = rows // 2, max(a.mb * MB // 32 // (size + 300), 1)
            while half > 0:
                st, x = s.ask("/drop", n=min(part, half)); half -= part
                if not check(st == 200, "deleting makes room", st, x, s.said()[-300:]): break
                rows = x
            whole(s, rows)
            st, x = s.ask("/fill", n=n, size=size); check(st == 200, "and then there is room", st, x, s.said()[-300:]); rows = x
        while s.ask("/fill", n=300, size=3000)[0] == 200: pass
        rows = s.ask("/seen", "GET")[1]["rows"]
    s.watched(run); whole(s, rows)
    check(s.most < a.mb * 1.125 + 24, f"more than the limit of {a.mb} MB", s.most); s.end()
    s = Service(d); check(s.p.poll() is None, "a start with full tables", s.said()); whole(s, rows); check("soon nothing can be added" in s.said(), "a start with full tables says so", s.said()); s.end() # what was accepted can be loaded again
    before = open(d + "/tables.jsonl", "rb").read()
    s = Service(d, ZEPTO_MEMORY=f"{a.mb // 2}M"); said = s.said(); print("  " + said.replace("\n", "\n  ").rstrip())
    m = re.search(r"ZEPTO_MEMORY=(\d+)M if", said)
    if check(s.p.poll() == 1 and m and "needs more memory than the program may use, ZEPTO_MEMORY=" in said and "The program did not start and the data was not changed." in said, "a start with too much data", s.p.poll(), said):
        check(open(d + "/tables.jsonl", "rb").read() == before, "the data after a refused start")
        s = Service(d, ZEPTO_MEMORY=m[1] + "M"); check(s.p.poll() is None, "a start with the memory that was asked for", s.said()); whole(s, rows); check(s.ask("/fill", n=100, size=100)[0] == 200, "and there is room", s.said())
    s.end()

def holes(d):
    """Rows that go leave holes in pages that others still use: there is room for new ones, although no page goes back to the system."""
    got = []
    def add(s, n): # until the table is full
        rows = 0
        while (x := s.ask("/bits", n=n, size=100))[0] == 200: rows = x[1]
        return rows
    for step in (1, 16, 512):
        s = Service(d); s.ask("/begin")
        def run():
            rows = add(s, 5000)
            for at in range(0, s.ask("/bits", "GET")[1] + 1, 50000):
                st, left = s.ask("/thin", to=at + 50000, step=step, **{"from": at})
                if not check(st == 200, "rows go", st, left, rows, s.said()[-300:]): return
            again = add(s, 2900); got.append((again - left) * 100 // (rows - left)); check(got[-1] >= 60, "the room of the rows that went, in percent", got[-1], s.said()[-300:])
            check(s.ask("/garbage", "GET", mb=one)[0] == 200, "reading while the table is full", s.said()[-300:])
        s.watched(run); check(s.most < a.mb * 1.125 + 24, f"more than the limit of {a.mb} MB", s.most); most = s.most; s.end(); os.remove(d + "/tables.jsonl")
    print(f"  room for {got} percent of the rows that went; {most:.0f} MB at most")

def again(d):
    """Who tries again after the first refusal gets no further: others can read, and the same limit is enough for the next start."""
    for size, by in ((100000, "requests"), (3000, "requests"), (100000, "every")):
        s = Service(d); s.ask("/begin"); bits = lambda: s.ask("/push", size=0)[1]; n = a.mb * MB // 200 // size + 1
        def run():
            while s.ask("/bits", n=n, size=size)[0] == 200: pass
            while s.ask("/bits", n=1, size=size)[0] == 200: pass
            first = bits()
            if by == "every": s.ask("/push", size=size); time.sleep(3)
            else:
                for _ in range(400): s.ask("/bits", n=1, size=size)
            last = bits(); print(f"  rows of {size} by {by}: {first} rows at the first 500, {last} later", flush=True); check(last <= first * 1.05, "the table went on growing", first, last)
            check(s.ask("/garbage", "GET", mb=one)[0] == 200, "reading while the table is full", s.said()[-300:]); return last
        last = s.watched(run); check(s.most < a.mb * 1.125 + 24, f"more than the limit of {a.mb} MB", s.most); s.end()
        s = Service(d); check(s.p.poll() is None and bits() == last and s.ask("/garbage", "GET", mb=one)[0] == 200, "the next start", s.p.poll(), s.said()[-300:]); s.end(); os.remove(d + "/tables.jsonl")

def after(d):
    """What requests have left behind, answered or failed, takes nothing from the tables: they grow as far as in a new process."""
    rows = {}
    for steps in ("", "double", "list", "map global forget", "hold nodes", "double plus list global forget hold"):
        os.mkdir(d + "/" + (steps or "new")); s = Service(d + "/" + (steps or "new")); s.ask("/begin"); n = 0
        for w in steps.split():
            if w == "hold":
                ts = [threading.Thread(target=s.ask, args=("/hold", "GET"), kwargs=dict(mb=one * 6 // 10, seconds=.3)) for _ in range(10)]
                for t in ts: t.start()
                for t in ts: t.join()
            elif w == "forget": s.ask("/forget")
            else: s.ask("/much", way=w)
        while s.ask("/fill", n=1000, size=3000)[0] == 200: n += 1000
        rows[steps or "new"] = n; s.end()
    print("  rows that fit after:", rows); check(min(rows.values()) >= rows["new"] * .93, "less room for tables after large requests", rows)

def answers(d):
    """An answer is copied for its connection after the route has ended. If there is no room for that, it is 500 and the change is undone."""
    s = Service(d); s.ask("/begin")
    def run():
        sizes = (one // 4, one * 6 // 10, one * 9 // 10, one * 9 // 10) # all fit, with their copies; the one before must not count
        for mb in sizes:
            for m in ("GET", "POST"): st, x = s.ask("/answer", m, mb=mb); check((st, len(x)) == (200, mb * MB), f"{m} an answer of {mb} MB", st, len(x), s.said()[-300:])
        notes = s.ask("/seen", "GET")[1]["notes"]; check(notes == len(sizes), "the changes", notes)
        for w in ("double", "plus", "list", "ints", "map", "nodes"): # what a request had that failed must not count for the next one either
            st, _ = s.ask("/much", way=w); check(st == 500, w, st); st, x = s.ask("/answer", "GET", mb=one * 9 // 10); check(st == 200, f"a large answer after too much of {w}", st, x)
        while s.ask("/much", way="global")[0] != 500: pass # little is left now
        for m in ("GET", "POST"): st, x = s.ask("/answer", m, mb=one // 2); check(st == 500, f"{m} an answer that finds no memory", st, len(x))
        check(f"POST /answer: out of memory: " in s.said(), "the log", s.said()[-300:]); check(s.ask("/health", "GET")[0] == 200, "the service after that"); s.ask("/forget")
        check(s.ask("/seen", "GET")[1]["notes"] == notes, "the change of a request that failed")
        st, x = s.ask("/body", body=b"[" + b"1," * 900000 + b"1]"); check(st == (500 if a.mb <= 256 else 200), "a body that wants too much", st, x)
        # clients that ask for much and read nothing
        cs = []
        for i in range(60):
            c = socket.create_connection(("127.0.0.1", a.port), timeout=30); c.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, 4096); cs.append(c)
            c.sendall(f"GET /answer?mb={max(one // 12, 1)} HTTP/1.1\r\nHost: x\r\n\r\n".encode()); time.sleep(.01)
        time.sleep(.5); check(s.ask("/health", "GET")[0] == 200, "the service beside clients that do not read"); st = [c.recv(12)[-3:] for c in cs]
        check(set(st) <= {b"200", b"500", b""} and st.count(b"200") >= 5, "their answers", {x: st.count(x) for x in set(st)})
        for c in cs: c.close()
        time.sleep(.2); st, x = s.ask("/answer", "GET", mb=one // 2); check(st == 200, "after they have gone", st, x)
        # ever less room for the copy: at some point the text fits and its copy does not
        seen = s.ask("/seen", "GET")[1]; notes, rows, sizes = seen["notes"], seen["rows"], []
        while s.ask("/fill", n=a.mb // 32 * 10, size=100000)[0] == 200:
            st = [s.ask("/answer", m, mb=one * 9 // 10)[0] for m in ("GET", "POST")]; sizes.append(st); rows += a.mb // 32 * 10; notes += a.mb // 32 * 1000000 + (st[1] == 200)
            if not check(set(st) <= {200, 500} and s.ask("/health", "GET")[0] == 200, "an answer beside full tables", st): return
        x = s.ask("/seen", "GET")[1]; check((x["rows"], x["notes"]) == (rows, notes), "what the answers have changed", x, rows, notes, sizes)
        full = len(sizes) * (a.mb // 32 * 10) * 100000 / MB; check(full > a.mb * .7, "answers that were sent hold memory: the tables found no more room at that many MB", full)
        print(f"  60 clients that do not read: 200 afterwards; beside {len(sizes)} sizes of tables {sum(x[0] == 200 for x in sizes)} and {sum(x[1] == 200 for x in sizes)} answers; {s.most:.0f} MB at most", flush=True)
    s.watched(run); check(s.p.poll() is None, "the service", s.said()[-500:]); check(s.most < a.mb * 1.125 + 24, f"more than the limit of {a.mb} MB", s.most); s.end()

def long_rows(d):
    """A row that was accepted can be read again with the same limit, however long its line is; data that alone needs more is refused with numbers."""
    s = Service(d); s.ask("/begin"); n = 0
    for k in (100000, a.mb * 6000):
        while s.ask("/series", n=k)[0] == 200:
            n += k; s.end(); s = Service(d)
            if not check(s.p.poll() is None, f"a start after a row with {k} numbers", s.p.poll(), s.said()[-600:]): return
            check(s.ask("/series", "GET") == (200, n), "the numbers", n, s.said()[-300:])
            if n > a.mb * 24000: break
    print(f"  {n} numbers in the rows, {os.path.getsize(d + '/tables.jsonl') / MB:.0f} MB in the file"); s.end()

def stream(n, times): # a chunked answer to its end, and whether the connection is still good; None if it was closed; an error if it is broken
    with socket.create_connection(("127.0.0.1", a.port), timeout=30) as c:
        c.sendall(f"GET /chunks?n={n}&times={times} HTTP/1.1\r\nHost: x\r\n\r\nGET /health HTTP/1.1\r\nHost: x\r\nConnection: close\r\n\r\n".encode()); f = c.makefile("rb")
        st = f.readline(); size = 0
        if not st: return None
        head = b"".join(iter(f.readline, b"\r\n")).lower()
        if b"chunked" not in head: f.read(int(re.search(rb"content-length: (\d+)", head)[1])); return st[9:12], 0, f.readline()[9:12]
        while True:
            k = f.readline()
            if not k: return None
            k = int(k, 16); b = f.read(k + 2); size += k
            if b[-2:] != b"\r\n" or len(b) != k + 2: raise ValueError("a broken chunk")
            if not k: return st[9:12], size, f.readline()[9:12]

def upload(size): # the status, or "closed" if there was none
    with socket.create_connection(("127.0.0.1", a.port), timeout=30) as c:
        try: c.sendall(f"POST /text HTTP/1.1\r\nHost: x\r\nContent-Length: {size}\r\n\r\n".encode() + b"u" * size)
        except OSError: pass # the answer may have come before
        try: return int(c.recv(12)[9:] or 0) or "closed"
        except OSError: return "closed"

def edges(d):
    """Less and less room: an upload, a chunk of a stream and a deep recursion each get an answer that is whole, or none, and the service goes on."""
    s = Service(d, ZEPTO_MEMORY="64M"); s.ask("/begin"); got = {} # so little that the copy of one body can be too much
    def note(what, x): got.setdefault(what, {}).setdefault(x, 0); got[what][x] += 1
    def run():
        for depth in (200, 1000, 5000): # what a deep call has left on the stack must not count for the next request
            st = [s.ask("/deep", "GET", depth=depth, n=16 * MB * 9 // 10)[0] for _ in range(4)]; check(st == [200] * 4, f"{depth} calls deep, four times", st)
        full = 0
        for _ in range(2): s.ask("/keep", kb=12000)
        while full < 6:
            full += s.ask("/keep", kb=600)[0] == 500
            for size in (1000000, 7900000): note("uploads", upload(size))
            try: x = stream(2088960, 3); note("streams", x and (int(x[0]), int(x[2]), x[1] // 2088960)); check(not x or x[2] == b"200", "the request behind a stream", x)
            except (ValueError, OSError) as e: check(False, "a stream", repr(e))
            if not check(s.p.poll() is None and s.ask("/health", "GET")[0] == 200, "the service", s.p.poll(), s.said()[-300:]): return
        u = got["uploads"]; check(u.get(200) and (u.get(500) or u.get(503)), "uploads with and without room", got) # 503: refused before its end
    s.watched(run); print("  answers with less and less room:", got); s.end()

def waiting(d):
    """Thousands of requests that wait: their stacks count too, so some get 500 and the process stays near its limit."""
    import resource
    soft, hard = resource.getrlimit(resource.RLIMIT_NOFILE); resource.setrlimit(resource.RLIMIT_NOFILE, (12000 if hard < 0 else min(12000, hard), hard))
    s = Service(d, ZEPTO_MEMORY="64M"); s.ask("/begin"); cs = []
    def run():
        for _ in range(5000):
            c = socket.socket(); c.settimeout(30)
            try: c.connect(("127.0.0.1", a.port)); c.sendall(b"GET /hold?mb=0&seconds=4 HTTP/1.1\r\nHost: x\r\n\r\n"); cs.append(c)
            except OSError: c.close()
        got = {}
        for c in cs:
            try: x = c.recv(12)[9:].decode() or "closed"
            except OSError: x = "closed"
            got[x] = got.get(x, 0) + 1
            c.close()
        check(got.get("200", 0) >= 1000, "answers", got); time.sleep(1); check(s.ask("/health", "GET")[0] == 200, "the service after them", s.said()[-300:])
        print(f"  5000 requests that wait: {len(cs)} connections, {got}; {s.most:.0f} MB at most", flush=True)
    s.watched(run); check(s.most < 64 * 1.125 + 24, "more than the limit of 64 MB", s.most); s.end(); resource.setrlimit(resource.RLIMIT_NOFILE, (soft, hard))

def refs(d):
    """Full tables: whatever makes no row larger goes on. A delete looks for the rows that refer to its row, and a change for others with the same values, and
    there may be no room for the indexes of these columns. Then the same after a start with the least limit that the service accepts."""
    s = Service(d, ZEPTO_MEMORY="64M"); s.ask("/owners", n=1000); n, step = 0, 5000
    owners = [s.ask("/owner_comes", n=k)[1] for k in (500, 500, 1000)][:2] # the first thousand parts are the next ones of nobody
    while step:
        if (x := s.ask("/parts", n=step))[0] == 200: n = x[1]
        else: step //= 10
    check(n > 250000, "rows until 64 MB are full", n); last = n
    def work(s, what):
        nonlocal n, last
        def ok(name, *q, most=2, **k):
            t = time.time(); x = s.ask(*q, **k); took = time.time() - t; check(x[0] == 200, f"{what}: {name}", x, s.said()[-300:]); check(took < most or emulated, f"{what}: {name} took {took:.1f} s"); return x[1]
        def gone(name, k, *q, **kw): nonlocal n; n -= k; x = ok(name, *q, **kw); check(x == n, f"{what}: {name}: rows", x, "not", n)
        for i in range(100): gone("a row goes", 1, "/parts_go", **{"from": last - i}, n=1)
        gone("a thousand rows go", 1000, "/parts_go", **{"from": last - 1100}, n=1000, most=20)
        gone("an owner goes with 500 parts", 500, "/owner_goes", id=owners.pop(), most=1) # who refers to one of them is one question, not 500
        for i in range(50): ok("a value of a unique group", "/renumber", id=last - 2000 - i, n=10 ** 9 + last + i)
        x = s.ask("/renumber", id=last - 2100, n=last - 3101); check(x[0] == 409, f"{what}: a value that is taken in the group", x) # the part 1000 before it has the same owner
        for i in range(60): ok("a change", "/mark", id=last - 3000 - i, mark=last)
        check(sorted(ok("a search in a column that was never searched", "/marked", "GET", mark=last)) == list(range(last - 3059, last - 2999)), f"{what}: what the search finds")
        gone("rows that a search has found go", 60, "/marked_go", mark=last)
        s.ask("/cut", **{"from": last - 4000}); time.sleep(.5); left = s.ask("/cut", **{"from": 0})[1]; check(left < n, f"{what}: rows that an `every` deletes", left, n, s.said()[-300:]); n = s.ask("/parts_go", **{"from": last - 1101}, n=1)[1]
        check(s.ask("/garbage", "GET", mb=20)[0] == 200, f"{what}: an ordinary request", s.said()[-300:]); last -= 20000
    s.watched(lambda: work(s, "full")); check(s.most < 64 * 1.125 + 24, "more than the limit of 64 MB", s.most); s.end()
    no, kb = 31 << 10, 64 << 10 # to the last pages: a service that starts must have room for a delete
    while kb - no > 32:
        s = Service(d, ZEPTO_MEMORY=f"{(m := (no + kb) // 2)}K")
        if s.p.poll() is None: kb = m
        else: check("the data was not changed" in s.said() or m < 32 << 10, f"a start with {m} KB", s.said()); no = m
        s.end()
    print(f"  {n} rows at 64 MB; the least limit for them is {kb} KB", flush=True); s = Service(d, ZEPTO_MEMORY=f"{kb}K")
    s.watched(lambda: work(s, f"after a start with {kb} KB")); check(s.most < kb / 1024 * 1.125 + 24, f"more than the limit of {kb} KB", s.most); s.end()

def settings(d):
    for v in ("12", "31M", "5x", "64MB", "-1", "1e9", "M", " 64M", "99999999999999999999G", "OFF"):
        s = Service(d, ZEPTO_MEMORY=v); check(s.p.poll() == 2 and f"ZEPTO_MEMORY={v} is not a size of at least 32M" in s.said(), f"ZEPTO_MEMORY={v}", s.p.poll(), s.said()); s.end()
    for v, text in (("32M", "ZEPTO_MEMORY=32M;"), ("33554432", "ZEPTO_MEMORY=33554432;"), ("1g", "ZEPTO_MEMORY=1g;"), ("off", "ZEPTO_MEMORY=off;"), ("", ": 75% of the ")):
        s = Service(d, ZEPTO_MEMORY=v, ZEPTO_GC_STATS="1"); check(s.ask("/garbage", "GET", mb=30)[0] == 200, f"ZEPTO_MEMORY={v}", s.said()); s.end(); check(text in s.said(), f"ZEPTO_MEMORY={v}: the statistics", s.said())

for f in (settings, requests, garbage, answers, edges, waiting, long_rows, after, fill, holes, refs, again):
    if a.only and f.__name__ not in a.only.split(","): continue
    d = tempfile.mkdtemp(dir=a.dir); t = time.time(); n = bad
    try: f(d)
    except Exception as e: check(False, f"{f.__name__}: {e!r}")
    finally:
        for p in running: p.kill(); p.wait()
        running.clear(); shutil.rmtree(d, ignore_errors=True)
    print(f"{f.__name__}: {'as it should be' if bad == n else 'FAILED'} ({time.time() - t:.0f} s)", flush=True)
print("LIMIT FAILED" if bad else "LIMIT OK"); sys.exit(bad > 0)
