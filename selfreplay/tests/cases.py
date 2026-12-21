#!/usr/bin/env python3
"""zepto replay and zepto diff from the outside: what they say about small services, one case for each fault that a review
found. ZEPTO_ZC and ZEPTO_RT name the compiler and the runtime.  cases.py [NAME...]"""
import concurrent.futures, http.client, http.server, json, os, re, shutil, signal, socket, subprocess, sys, tempfile, threading, time

zc, rt = os.environ["ZEPTO_ZC"], os.environ["ZEPTO_RT"]
sh = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "replay.sh")
top = tempfile.mkdtemp(prefix="replay-cases-")

class Service:
    def __init__(self, name, src, env=None, mb=None, pre=(), rec=None):
        self.w = f"{top}/{name}"; os.makedirs(self.w); self.main = self.w + "/main.zepto"; open(self.main, "w").write(src)
        p = subprocess.run([zc, "build", self.main, "-o", self.w + "/app", "--rt", rt], capture_output=True, text=True)
        assert p.returncode == 0, p.stdout + p.stderr
        self.rec = rec or self.w + "/rec"; self.pre = list(pre)
        self.env = {"ZEPTO_RECORD": self.rec, **({"ZEPTO_RECORD_MB": str(mb)} if mb else {}), **(env or {})}
    def __enter__(self):
        with socket.socket() as s: s.bind(("127.0.0.1", 0)); self.port = s.getsockname()[1]
        self.p = subprocess.Popen(self.pre + [self.w + "/app", str(self.port), self.w + "/data"], env=self.env, cwd=self.w, stderr=open(self.w + "/err", "a"), stdout=subprocess.DEVNULL)
        for _ in range(500):
            try: socket.create_connection(("127.0.0.1", self.port), 1).close(); break
            except OSError: time.sleep(0.02)
        return self
    def __exit__(self, *a):
        if self.p.poll() is None: self.p.send_signal(signal.SIGTERM)
        self.p.wait(30)
    def ask(self, method, path, body=None, headers=None):
        c = http.client.HTTPConnection("127.0.0.1", self.port, timeout=30)
        if body is not None and not isinstance(body, bytes): body = json.dumps(body).encode()
        c.request(method, path, body, headers or {}); r = c.getresponse(); return r.status, r.read().decode()
    def other(self, *changes):
        s = open(self.main).read()
        for a, b in changes: assert a in s, a; s = s.replace(a, b)
        p = f"{self.w}/other{len(os.listdir(self.w))}.zepto"; open(p, "w").write(s); return p

def tool(*a, **env):
    p = subprocess.run(["sh", sh, *a], capture_output=True, text=True, env={**os.environ, **env}, timeout=110)
    return p.returncode, p.stdout + p.stderr

def has(out, *texts):
    for t in texts: assert t in out, f"{t!r} is not in:\n{out}"

def lacks(out, *texts):
    for t in texts: assert t not in out, f"{t!r} is in:\n{out}"

MAIN = "\nfn main() { serve(port=int(args()[0]), data=args()[1]) }\n"
NOTES = "table Note { text: str, at: int = now() }\nroute POST \"/n\" (text: str) -> int { return Note.add(text=text).id }\n" + MAIN

def rows():  # the same answers, other rows
    s = Service("rows", NOTES)
    with s: [s.ask("POST", f"/n?text=a{i}") for i in range(3)]
    code, out = tool("replay", s.rec, s.main); assert code == 0, out; has(out, "Every answer and every stored row is the one of the recording")
    code, out = tool("replay", s.rec, s.other(("Note.add(text=text)", 'Note.add(text=text + "!")'))); assert code == 3, out; has(out, "stores other rows")

def killed():  # the end of the recording is no failure of the request that was running
    s = Service("killed", 'route POST "/slow" () -> int {\n    let k = 0\n    for i in range(500000000) {\n        k += len(random_token(4))\n        if i % 1000 == 0 { write_file("out.txt", str(i)) }\n    }\n    return k\n}\nroute GET "/" () -> int { return 1 }\n' + MAIN)
    with s:
        s.ask("GET", "/")
        def slow():
            try: s.ask("POST", "/slow")
            except (OSError, http.client.HTTPException): pass
        t = threading.Thread(target=slow); t.start(); time.sleep(0.7); s.p.kill(); t.join()
    code, out = tool("replay", s.rec, s.main); assert code == 0, out; has(out, "1 x cut off", "still running when the recording ended"); lacks(out, "error:", "500")

BUGS = '''table User { name: str, password: str, n: int }
let count = 0
route POST "/user" (name: str, password: str) -> int { return User.add(name=name, password=hash_password(password), n=0).id }
route POST "/login" (name: str, password: str) -> int {
    for u in User { if u.name == name and check_password(password, u.password) { return 10 // u.n } }
    fail(401, "no")
}
route GET "/global" () -> int {
    count += 1
    if count == 2 { fail("second time") }
    return count
}
route GET "/env" () -> int { return 10 // len(env("EMPTY") ?? "") }
route GET "/args" () -> str {
    let r = fetch(env("OTHER")!)
    if r.status != 200 { fail("no answer") }
    return args()[len(args()) + len(User)]
}
'''.replace("for u in User { if", "for u in User {\n        if").replace("u.n } }", "u.n }\n    }") + MAIN

def tests():  # what is said about a generated test is true
    s = Service("tests", BUGS, env={"OTHER": f"http://127.0.0.1:{upstream}/x"})
    with s:
        s.ask("POST", "/user?name=ann&password=Sesame-42"); s.ask("POST", "/login?name=ann&password=Sesame-42")
        s.ask("GET", "/global"); s.ask("GET", "/global"); s.ask("GET", "/env"); s.ask("GET", "/args")
    for run, good in ((2, True), (4, False), (5, True), (6, False)):
        t = f"{s.w}/t{run}.zepto"; code, out = tool("replay", "--at", str(run), "--test", t, s.rec, s.main); assert code == 0, out
        has(out, "a test that fails as the run did, with the same error" if good else "IT DOES NOT DO WHAT THE RUN DID")

SECRETS = '''table Session { token: str, hash: str }
route POST "/login" () -> str {
    let t = random_token(24)
    Session.add(token=t, hash=sha256(t))
    return t
}
route GET "/me" (req: Request, token: str) -> str {
    for x in Session { if x.hash == sha256(token) { fail("known " + token) } }
    return "none"
}
route POST "/any" (req: Request) -> str { fail("broken") }
'''.replace("for x in Session { if", "for x in Session {\n        if").replace('+ token) } }', '+ token) }\n    }') + MAIN

def secrets():  # nothing that opens a door is printed, or stands in a test
    s = Service("secrets", SECRETS)
    with s:
        _, t = s.ask("POST", "/login"); s.ask("GET", "/me?token=" + t, headers={"X-Auth": "auth-SECRET-1", "Cookie": "sid=cookie-SECRET-2"})
        s.ask("POST", "/any", {"refresh_token": "refresh-SECRET-3", "client": {"secret": "client-SECRET-4"}, "password": "pw-SECRET-5"})
        s.ask("POST", "/any?api_key=key-SECRET-6", b"a=1&password=pw-SECRET-7&otp=otp-SECRET-8")
    raw = b"".join(open(f"{s.rec}/{f}", "rb").read() for f in os.listdir(s.rec) if f.endswith(".zrec")); assert b"SECRET" not in raw and t.encode() not in raw
    for run in (1, 2, 3, 4):
        p = f"{s.w}/t{run}.zepto"; code, out = tool("replay", "--at", str(run), "--test", p, s.rec, s.main); assert code == 0, out
        lacks(out + open(p).read(), "SECRET", t, s.ask.__doc__ or "\0")
        if run > 1: has(out, "with the same error")
    code, out = tool("diff", s.main, s.other(("sha256(t))", "sha256(t + t))"), ("return t\n", 'return t + "."\n')), s.rec); assert code == 1, out; lacks(out, "SECRET", t); has(out, "POST /login", "(hidden)")

LOGIN = '''table User { name: str, password: str }
route POST "/reg" (name: str, password: str) -> int {
    if password == name { fail(400, "the name is no password") }
    return User.add(name=name, password=hash_password(password)).id
}
route POST "/pass-on" (name: str, password: str) -> str { return fetch(env("OTHER")!, method="POST", body=name + ":" + password).body }
''' + MAIN

def passwords():  # used for more than hash_password and check_password
    s = Service("passwords", LOGIN, env={"OTHER": f"http://127.0.0.1:{upstream}/x"})
    with s: s.ask("POST", "/pass-on?name=ann&password=Sesame-42"); s.ask("POST", "/reg?name=annannann&password=annannann")
    code, out = tool("replay", s.rec, s.main); assert code == 3, out; has(out, "This request held a password", "run 2" if "run 2" in out else "request 2", "1 x 200")
    code, out = tool("diff", s.main, s.main, s.rec); assert code == 3, out; has(out, "no difference in 2 runs", "NOT JUDGED: 1 run of 2", "POST /reg: 1 of 1")
    code, out = tool("diff", s.main, s.other((").body }", ").body + \"!\" }")), s.rec); assert code == 1, out; has(out, "POST /pass-on: 1 answer of 1 differs")

BODY = 'route POST "/b" (req: Request) -> int { return len(req.body) + req.body.count("a") }\n' + MAIN.replace("data=args()[1]", "data=args()[1], max_body=20000000")

def bodies():  # large ones are kept; one that is too large for the recording is told
    s = Service("bodies", BODY)
    with s: assert s.ask("POST", "/b", b"ab" * 4500000) == (200, "13500000")
    code, out = tool("replay", s.rec, s.main); assert code == 0, out; has(out, "Every answer")
    s = Service("bodies4", BODY, mb=4)
    with s: s.ask("POST", "/b", b"ab" * 1500000)
    code, out = tool("replay", s.rec, s.main); assert code == 3, out; has(out, "too large for the recording")
    code, out = tool("diff", s.main, s.main, s.rec); assert code == 3, out; has(out, "NOT JUDGED: 1 run of 1")

FILES = '''route GET "/w" (v: str) -> str {
    write_file("state.txt", "is " + v)
    append_file("state.txt", ".")
    return "ok"
}
route GET "/r" () -> int { return len(read_file("state.txt")) }
route GET "/big" () -> int { return len(read_file("big.bin")) }
''' + MAIN

def files():
    s = Service("files", FILES, mb=4); open(s.w + "/big.bin", "wb").write(b"x" * 3000000)
    with s: s.ask("GET", "/w?v=one"); s.ask("GET", "/r"); s.ask("GET", "/w?v=two"); s.ask("GET", "/big"); s.ask("GET", "/r")
    code, out = tool("replay", s.rec, s.main); assert code == 0, out; has(out, "The playback ends early: the file big.bin (3000000 bytes) was too large", "up to there")
    code, out = tool("diff", s.main, s.other(('"is " + v', '"was " + v')), s.rec); assert code == 1, out; has(out, "GET /r: 1 answer of 1 differs", "7 -> 8" if "7 -> 8" in out else "\"7\" -> \"8\"")

def limit():  # ulimit -f must not end the service
    s = Service("limit", NOTES, pre=["sh", "-c", 'ulimit -f 200; exec "$0" "$@"'])
    with s: assert s.ask("POST", "/n?text=a") == (200, "1"), open(s.w + "/err").read()
    has(open(s.w + "/err").read(), "recording stopped")

def folder():  # two processes in one folder
    a = Service("folder", 'table N { v: str }\nroute POST "/n" (req: Request) -> int { return N.add(v=req.body).id }\n' + MAIN, mb=4); b = Service("folder2", open(a.main).read(), mb=4, rec=a.rec)
    with a, b:
        a.ask("POST", "/n", b"first")
        for i in range(250): b.ask("POST", "/n", os.urandom(30000).hex().encode())
        a.ask("POST", "/n", b"last")
    code, out = tool("replay", a.rec, a.main); has(out, "2 processes are recorded"); assert code == 0, out
    first = min(f for f in os.listdir(a.rec) if f.endswith(".zrec")); code, out = tool("replay", f"{a.rec}/{first}", a.main); assert code == 0, out; has(out, "2 x 200", "Every answer")

def endless():
    s = Service("endless", 'route GET "/" (n: int) -> int {\n    let i = 0\n    while i != n { i += 2 }\n    return i\n}\n' + MAIN)
    with s: s.ask("GET", "/?n=4")
    t = time.time(); code, out = tool("replay", s.rec, s.other(("i += 2", "i += 0")), ZEPTO_REPLAY_WAIT="2"); assert time.time() - t < 40; has(out, "without progress", "GET /?n=4", "never answered")

def later():  # a test for a run before the place where the playback stops
    s = Service("later", 'route GET "/a" () -> str { fail("first") }\nroute GET "/b" () -> str { return "b" }\n' + MAIN)
    with s: s.ask("GET", "/a"); s.ask("GET", "/b")
    o = s.other(('"b" }', '"c" }')); t = s.w + "/t.zepto"
    code, out = tool("replay", s.rec, o); assert code == 3, out; has(out, "another text")
    code, out = tool("replay", "--at", "1", "--test", t, s.rec, o); assert code == 0, out; has(out, "The playback stopped at run 2", "with the same error")

def everys():
    e1 = 'every 0.05 {\n    T.add(a="one")\n}\n'; e2 = 'every 0.07 {\n    T.add(a="two")\n}\n'; e3 = 'every 0.01 {\n    T.add(a="new")\n}\n'
    s = Service("everys", "table T { a: str }\n" + e1 + e2 + MAIN)
    with s: time.sleep(0.6)
    for new in (("swapped", ((e1 + e2, e2 + e1),)), ("one more", ((e1, e3 + e1),))):
        code, out = tool("diff", s.main, s.other(*new[1]), s.rec); assert code == 0, new[0] + ": " + out
    code, out = tool("diff", s.main, s.other((e1, "")), s.rec); assert code == 1, out

def exported():  # ZEPTO_RECORD in the environment of the tools
    s = Service("exported", NOTES)
    with s: s.ask("POST", "/n?text=a")
    n = os.listdir(s.rec); code, out = tool("replay", s.rec, s.main, ZEPTO_RECORD=s.rec); assert code == 0 and os.listdir(s.rec) == n, out

def itself():  # the program itself differs, before any request
    s = Service("itself", NOTES.replace("fn main() {", "fn main() {\n    print(random_token(3))\n   "))
    with s: s.ask("POST", "/n?text=a")
    code, out = tool("replay", s.rec, s.other(("random_token(3)", "now()"))); assert code == 3, out; has(out, "The program itself, not a request:"); lacks(out, "There is no run")

def pauses():  # the time before and after a pause: a run that waits must not get the time of what comes behind it
    s = Service("pauses", 'table Tick { n: int, at: int }\nroute GET "/live" () -> Events {\n    for i in range(4) {\n        Tick.add(n=i, at=now_ms())\n        send(str(i))\n        sleep(0.02 * i)\n    }\n}\nroute POST "/far" (url: str) -> str {\n    Tick.add(n=10, at=now_ms())\n    let r = fetch(url).body\n    Tick.add(n=11, at=now_ms())\n    return r\n}\n' + MAIN)
    with s:
        ts = [threading.Thread(target=s.ask, args=a) for _ in range(4) for a in (("GET", "/live"), ("POST", "/far", {"url": f"http://127.0.0.1:{upstream}/"}))]
        for t in ts: t.start(); time.sleep(0.007)
        for t in ts: t.join()
    code, out = tool("replay", s.rec, s.main); assert code == 0, out
    code, out = tool("diff", s.main, s.main, s.rec); assert code == 0, out; lacks(out, "NOT JUDGED")

class Up(http.server.BaseHTTPRequestHandler):
    def do_GET(self):
        n = int(self.headers.get("Content-Length") or 0); b = str(len(self.rfile.read(n))).encode()
        self.send_response(200); self.send_header("Content-Length", str(len(b))); self.end_headers(); self.wfile.write(b)
    do_POST = do_GET
    def log_message(self, *a): pass
up = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Up); upstream = up.server_address[1]; threading.Thread(target=up.serve_forever, daemon=True).start()

ALL = [rows, killed, tests, secrets, passwords, bodies, files, limit, folder, endless, later, everys, exported, itself, pauses]
def one(f):
    for k in range(8):
        try: f(); return None
        except OSError as e:
            if e.errno not in (48, 49, 99) or k == 7: return f"{f.__name__}: {e}"
            shutil.rmtree(f"{top}/{f.__name__}", ignore_errors=True); shutil.rmtree(f"{top}/{f.__name__}2", ignore_errors=True); shutil.rmtree(f"{top}/{f.__name__}4", ignore_errors=True); time.sleep(5 + k)  # no port is free: closed connections keep theirs for some seconds
        except Exception as e: return f"{f.__name__}: {type(e).__name__}: {e}"
with concurrent.futures.ThreadPoolExecutor(5) as ex: bad = [b for b in ex.map(one, [f for f in ALL if not sys.argv[1:] or f.__name__ in sys.argv[1:]]) if b]
for b in bad: print("FAILED " + b[:3000])
print("CASES FAILED" if bad else f"CASES OK ({len(sys.argv[1:]) or len(ALL)})")
if not bad: shutil.rmtree(top)
sys.exit(bool(bad))
