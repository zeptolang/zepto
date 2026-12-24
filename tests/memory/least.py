#!/usr/bin/env python3
"""The least limit for memory with which a service starts on its data: from there on rows can be changed and deleted, also with some clients
connected; and a start that is refused has not changed the file, also if the tables of the program are not those of the file.
  least.py ZEPTO [--rows 400000] [--dir D]
The last line is LEAST OK or LEAST FAILED."""
import argparse, hashlib, http.client, os, shutil, socket, subprocess, sys, tempfile, time

ap = argparse.ArgumentParser(); ap.add_argument("zepto"); ap.add_argument("--rows", type=int, default=400000); ap.add_argument("--dir"); a = ap.parse_args(); bad = 0
SOURCE = '''table T { name: str, k: int }
table R { t_id: T.id cascade, k: int }
route POST "/fill" (n: int) -> int {
    for _ in range(n) {
        let i = len(T) + 1
        T.add(name=f"the name of {i}", k=i % 7)
        if i % 3 == 0 { R.add(t_id=i, k=i) }
    }
    return len(T)
}
route POST "/set" (id: int, k: int) -> str {
    T.get(id)!.k = k
    return "set"
}
route POST "/name" (id: int, name: str) -> str {
    T.get(id)!.name = name
    return "named"
}
route POST "/del" (id: int) -> str {
    T.get(id)!.delete()
    return "gone"
}
route GET "/health" () -> str { return "ok" }
fn main() { serve(port=int(args()[0]), data=args()[1]) }
'''
OTHER = "k: int, more: int? = none }\ntable R" # a column more

def check(ok, what, *seen):
    global bad
    if not ok: bad += 1; print("FOUND:", what, *(str(x)[-400:] for x in seen), flush=True)

d = tempfile.mkdtemp(prefix="least-", dir=a.dir); running = []
def build(name, source):
    open(f"{d}/{name}.zepto", "w").write(source); r = subprocess.run([os.path.abspath(a.zepto), "build", f"{d}/{name}.zepto", "-o", f"{d}/{name}"], capture_output=True, text=True)
    if r.returncode: sys.exit(r.stdout + r.stderr)
    return f"{d}/{name}"

class Service:
    def __init__(self, exe, folder, kb):
        with socket.socket() as s: s.bind(("127.0.0.1", 0)); self.port = s.getsockname()[1]
        self.log = open(f"{d}/log", "w+"); self.up = False
        self.p = subprocess.Popen([exe, str(self.port), folder], stdout=self.log, stderr=self.log, env={**os.environ, "ZEPTO_MEMORY": f"{kb}K"}); running.append(self.p)
        while self.p.poll() is None and not self.up:
            try: socket.create_connection(("127.0.0.1", self.port), 1).close(); self.up = True
            except OSError: time.sleep(.005)
    def ask(self, method, path, k=None):
        c = k or http.client.HTTPConnection("127.0.0.1", self.port, timeout=60); c.request(method, path); r = c.getresponse(); r.read()
        if not k: c.close()
        return r.status
    def end(self):
        self.p.kill() if not self.up else self.p.terminate(); self.p.wait(30); self.log.seek(0); return self.log.read()

digest = lambda: hashlib.sha256(open(f"{d}/data/tables.jsonl", "rb").read()).hexdigest()
def fresh(): shutil.rmtree(f"{d}/data", ignore_errors=True); shutil.copytree(f"{d}/base", f"{d}/data")

def least(what, exe, was, uneven=0):
    """Finds the least limit to 16 KB; looks at every start on the way, and at some limits above it. Less than uneven KB above it a start may be refused."""
    def at(kb):
        fresh(); s = Service(exe, f"{d}/data", kb)
        if not s.up:
            said = s.end(); check(("the data needs more memory" in said or "out of memory" in said) and "the data was not changed" in said, f"{what}: refused with {kb} KB", f"exit {s.p.returncode}:", said)
            check(digest() == was, f"{what}: refused with {kb} KB, but the file is another one"); return False
        ks = [http.client.HTTPConnection("127.0.0.1", s.port, timeout=60) for _ in range(8)] # clients that stay
        got = [s.ask("GET", "/health", k) for k in ks] + [s.ask("POST", q) for q in ("/set?id=9&k=3", "/del?id=8", "/del?id=9", "/name?id=11&name=other", "/set?id=12&k=3")] + [s.ask("POST", f"/del?id={100 + i}", k) for i, k in enumerate(ks)]
        for k in ks: k.close()
        check(set(got) == {200}, f"{what}: starts with {kb} KB, and then", got, s.end()); return True
    no, yes = 32 << 10, 256 << 10
    if at(no): check(False, f"{what}: more rows are needed: they start with the smallest limit there is"); return
    while yes - no > 16:
        m = (no + yes) // 2
        if at(m): yes = m
        else: no = m
    upto = 0 # the most above it that is refused
    for more in (16, 32, 64, 128, 256, 384, 512, 1024, 2048, 3072, 4096, 5120, 6144, 8192):
        if at(yes + more): continue
        upto = more; check(more < uneven, f"{what}: starts with {yes} KB, but not with {more} KB more")
    print(f"  {what}: starts from {yes} KB on" + (f", but not with {upto} KB more" if upto else ""), flush=True)

def again(what, exe, kb):
    """What a service has taken with a limit it takes again with the same one, also after rows went and others came."""
    shutil.rmtree(f"{d}/data", ignore_errors=True); s = Service(exe, f"{d}/data", kb); n = 5000; rows = 0
    for going in range(2):
        while n:
            if s.ask("POST", f"/fill?n={n}") == 200: rows += n
            else: n //= 5
        s.end(); s = Service(exe, f"{d}/data", kb)
        if not s.up: said = s.end(); check(False, f"{what}: no start with the same limit", f"exit {s.p.returncode}:", said); return
        k = http.client.HTTPConnection("127.0.0.1", s.port, timeout=60)
        for i in range(1, 6000, 3): check(s.ask("POST", f"/del?id={i + going}", k) == 200, f"{what}: a delete after the start"); rows -= 1
        k.close()
        n = 0 if going else 500
    s.end(); print(f"  {what}: {rows} rows, and it starts again", flush=True)

try:
    exe = build("p", SOURCE); s = Service(exe, f"{d}/base", 1 << 20)
    for _ in range(a.rows // 20000): check(s.ask("POST", "/fill?n=20000") == 200, "the rows")
    s.end(); fresh(); was = digest()
    least("the same program", exe, was)
    # Rows read into another table leave garbage. How much of it is still there at the end depends on where the collections fall, and so on the limit: some
    # limits above the least one are refused, by measurement up to 0.3 MB above it. Until December 2026 it was up to 9 MB in rare places: a pointer left on
    # the stack kept all rows of a line that had been read.
    least("a column more", build("other", SOURCE.replace("k: int }\ntable R", OTHER)), was, uneven=1024)
    keyed = build("keyed", SOURCE.replace("name: str, k: int }", "name: str unique, k: int }"))
    for mb in (32, 45): again(f"full with {mb} MB", keyed, mb << 10)
finally:
    for p in running: p.kill()
    shutil.rmtree(d)
print("LEAST FAILED" if bad else "LEAST OK"); sys.exit(bad > 0)
