#!/usr/bin/env python3
"""zepto replay and zepto diff from the outside: what they say about small services, one case for each fault that a review
found. ZEPTO_ZC and ZEPTO_RT name the compiler and the runtime.  cases.py [NAME...]"""
import concurrent.futures, http.client, http.server, json, os, random, re, resource, select, shutil, signal, socket, struct, subprocess, sys, tempfile, threading, time, urllib.parse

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

def hashes():  # more passwords than may wait: 503, or the prepared 500 if there is no memory for that answer; and streams whose clients leave
    # ZEPTO_TEST_FULL is a switch of the runtime of tests/test_runtime.sh: there is no memory for the 503. The ordinary one does not know it.
    for k, refused in enumerate(("503", "500") if b"ZEPTO_TEST_FULL" in open(rt, "rb").read() else ("503",)):
        s = Service("hashes" + "2" * k, 'route POST "/login" (password: str) -> int { return len(hash_password(password)) }\n'
                    'route GET "/ev" () -> Events { while true { sleep(0.02) } }' + MAIN, {"ZEPTO_TEST_FULL": "1"} if k else None)
        with s:
            for _ in range(3):
                c = socket.create_connection(("127.0.0.1", s.port), 20); c.sendall(b"GET /ev HTTP/1.1\r\nHost: a\r\n\r\n"); c.recv(100); c.close()
            ks = [socket.create_connection(("127.0.0.1", s.port), 60) for _ in range(300)]; got = []
            for i, c in enumerate(ks): c.sendall(b"POST /login?password=%d HTTP/1.1\r\nHost: a\r\nContent-Length: 0\r\n\r\n" % i)
            while ks and not (k and refused in got):  # the second time only until the first is refused: to hash the others takes long
                ready = select.select(ks, [], [], 60)[0]; assert ready, "no answer for a minute"
                for c in ready: got.append(c.recv(12)[-3:].decode()); c.close(); ks.remove(c)
        [c.close() for c in ks]; full = got.count(refused); assert full and (k or got.count("200") == 300 - full >= 256), {x: got.count(x) for x in set(got)}
        code, out = tool("replay", s.rec, s.main); assert code == 0, out; lacks(out, "DIFFERENT")
        has(out, *((" x 500", "it is recorded that it ran out") if k else (f"{full} x 503", "Every answer")))
        code, out = tool("diff", s.main, s.main, s.rec); assert code == 3 * k, out; has(out, *["NOT JUDGED"] * k)

def killed():  # the end of the recording is no failure of the request that was running
    # (tokens of 16: of so many short ones one may be a word of the report, "when", and the report hides it)
    s = Service("killed", 'route POST "/slow" () -> int {\n    let k = 0\n    for i in range(500000000) {\n        k += len(random_token(16))\n        if i % 1000 == 0 { write_file("out.txt", str(i)) }\n    }\n    return k\n}\nroute GET "/" () -> int { return 1 }\n' + MAIN)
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
    code, out = tool("replay", s.rec, s.main); assert code == 0, out; has(out, "the playback ends early: the file big.bin (3000000 bytes) was too large", "2 recorded answers were not reached", "that was played")
    code, out = tool("diff", s.main, s.other(('"is " + v', '"was " + v')), s.rec); assert code == 1, out; has(out, "GET /r: 1 answer of 1 differs", "7 -> 8" if "7 -> 8" in out else "\"7\" -> \"8\"")

def limit():  # ulimit -f must not end the service
    s = Service("limit", NOTES, pre=["sh", "-c", 'ulimit -f 200; exec "$0" "$@"'])
    with s: assert s.ask("POST", "/n?text=a") == (200, "1"), open(s.w + "/err").read()
    has(open(s.w + "/err").read(), "recording stopped")

def window():  # the file may not grow just where a route is thrown away for its password, or begins again: no error of the route would be caught there
    # (the runtime of tests/test_runtime.sh ends a service that allocates there; the ordinary one would do so only without memory)
    s = Service("window", 'route POST "/b" (req: Request) -> int { return len(req.body) }\nroute POST "/login" (password: str) -> int { return len(hash_password(password)) }\n' + MAIN)
    most = 256 << 10; runs = 0  # the file grows by so much at a time
    s.pre = [sys.executable, "-c", f"import os, resource, sys; resource.setrlimit(resource.RLIMIT_FSIZE, ({most}, {most})); os.execv(sys.argv[1], sys.argv[1:])"]
    def run(n, login):  # how long the log is then
        nonlocal runs; runs += 1; s.rec = s.env["ZEPTO_RECORD"] = f"{s.w}/rec{runs:03}"
        with s:
            assert s.ask("POST", "/b", b"z" * n) == (200, str(n))
            if login: assert s.ask("POST", "/login?password=q")[0] == 200
            assert s.p.poll() is None
        assert s.p.returncode == 0, open(s.w + "/err").read(); return os.path.getsize(s.rec + "/000001.zrec")
    before, behind = (run(100000, login) - 100000 for login in (False, True)); assert before < behind < 4000, (before, behind)
    sizes = range(most - behind // 8 * 8 - 64, most - before + 64, 8)  # the login lies over the end of the window, each time 8 bytes later
    for n in sizes: run(n, True)
    err = open(s.w + "/err").read(); stopped = err.count("recording stopped: file too large; the program goes on without it"); assert 5 < stopped < len(sizes), (stopped, len(sizes), err[-2000:])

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

def pruned():  # requests that began in a log that is gone store rows: the playback has these rows too, and goes on
    s = Service("pruned", 'table N { v: str }\nroute GET "/slow" () -> Events {\n    send("a")\n    sleep(0.4)\n    N.add(v="slow")\n    send("b")\n}\nroute POST "/n" (req: Request) -> int { return N.add(v=req.body).id }\nroute GET "/bug" () -> int { return [1][len(N)] }\n' + MAIN, mb=4)
    with s:
        ts = []
        for i in range(260):
            if i % 6 == 0: ts.append(threading.Thread(target=s.ask, args=("GET", "/slow"))); ts[-1].start()
            s.ask("POST", "/n", os.urandom(20000).hex().encode())
        for t in ts: t.join()
        s.ask("GET", "/bug")
    assert "000001.zrec" not in os.listdir(s.rec), "nothing was deleted"
    code, out = tool("replay", s.rec, s.main); assert code == 0, out; has(out, "GET /bug  (route", "index out of range"); lacks(out, "NOT ALL")
    code, out = tool("diff", s.main, s.main, s.rec); assert code == 0, out
    code, out = tool("diff", s.main, s.other(("return N.add(v=req.body).id", "return N.add(v=req.body).id + 1")), s.rec); assert code == 1, out; lacks(out, "NOT ALL"); m = re.search(r"POST /n: (\d+) answers of (\d+) differ", out); assert m and m[1] == m[2], out

def places():  # a test is good only if it fails at the same place, and for fail(500, "text") with this text
    s = Service("places", 'let rates: [int] = []\ntable Order { items: [int] = [] }\nroute POST "/o" () -> int { return Order.add().id }\nroute GET "/total" (id: int) -> int {\n    let o = Order.get(id)!\n    let rate = rates[0]\n    return rate * o.items[0]\n}\nroute GET "/disk" () -> int { fail(500, "the disk is gone") }\n' + MAIN.replace("{ serve", "{\n    rates = [3]\n    serve").replace(" }", "\n}"))
    with s: s.ask("POST", "/o"); s.ask("GET", "/total?id=1"); s.ask("GET", "/disk")
    code, out = tool("replay", "--at", "2", "--test", s.w + "/a_test.zepto", s.rec, s.main); has(out, "IT DOES NOT DO WHAT THE RUN DID")
    code, out = tool("replay", "--at", "3", "--test", s.w + "/b_test.zepto", s.rec, s.main); has(out, "with the same error at the same place (tried)")

def open_stream():  # the new program asks for more in a stream that was open to the end: only this run ends there
    s = Service("open_stream", 'route GET "/live" () -> Events {\n    send("a")\n    sleep(60.0)\n    send("b")\n}\nroute GET "/a" (n: int) -> int { return n }\n' + MAIN)
    with s:
        c = socket.create_connection(("127.0.0.1", s.port)); c.sendall(b"GET /live HTTP/1.1\r\nHost: x\r\n\r\n"); c.recv(1000); time.sleep(0.2)
        for i in range(20): s.ask("GET", f"/a?n={i}")
        s.p.kill()
    code, out = tool("diff", s.main, s.other(('send("a")\n', 'send("a")\n    let x = random_token(5)\n')), s.rec); assert code == 0, out; has(out, "no difference in 21 runs")

def kept():  # a password that is stored as it is, and a later request that changes the same row
    s = Service("kept", 'table Mail { host: str = "", smtp_password: str = "" }\nstruct MailIn { host: str, smtp_password: str = "" }\nroute PUT "/mail" (body: MailIn) -> str {\n    if len(Mail) == 0 { Mail.add() }\n    let m = Mail.get(1)!\n    m.host = body.host\n    if body.smtp_password != "" { m.smtp_password = body.smtp_password }\n    return m.host\n}\nroute GET "/bug" () -> int { return [1][len(Mail)] }\n' + MAIN)
    with s: s.ask("PUT", "/mail", {"host": "a", "smtp_password": "Plain-Text-77"}); s.ask("PUT", "/mail", {"host": "b"}); s.ask("GET", "/bug")
    code, out = tool("replay", s.rec, s.main); assert code == 0, out; has(out, "2 runs stored other rows", "GET /bug  (route"); lacks(out, "Is this its source", "Plain-Text-77")

def forms():  # secrets in other forms than whole JSON: not printed, and not in a test
    s = Service("forms", 'table Code { otp: int, at: int = 0 }\nroute GET "/reset" (token: str) -> int { fail(f"no {token}") }\nroute GET "/reset/{token}" (token: str) -> int { fail(f"no {token}") }\nroute POST "/raw" (req: Request) -> int { fail("cannot read " + req.body) }\nroute POST "/otp" (otp: int = body) -> int {\n    let c = Code.add(otp=otp)\n    fail(f"wrong {c.otp}")\n}\nroute GET "/out" (key: str) -> int { return fetch(f"http://127.0.0.1:1/x?api_key={key}").status }\nroute GET "/pw/{password}" (password: str) -> int { fail("no " + password) }\nroute GET "/db" (id: str) -> int { fail(f"postgres://app:{id}@db/x is down") }\n' + MAIN)
    F = {"Content-Type": "application/x-www-form-urlencoded"}; M = {"Content-Type": "multipart/form-data; boundary=B"}; J = {"Content-Type": "application/json"}
    A = [(("GET", "/reset?token=ab%2Fcd%2Bq9"), ["ab/cd+q9", "ab%2Fcd%2Bq9"]), (("GET", "/reset/PATHTOK7"), ["PATHTOK7"]), (("POST", "/raw", b'{"token": "BROKEN77x", "x": }', J), ["BROKEN77x"]), (("POST", "/raw", b"token=FORMTOK77&note=a b", F), ["FORMTOK77"]),
         (("POST", "/raw", b'--B\r\nContent-Disposition: form-data; name="token"\r\n\r\nMULTITOK77\r\n--B--\r\n', M), ["MULTITOK77"]), (("POST", "/raw", b'{"a":1}\n{"token":"LINETOK77"}', J), ["LINETOK77"]), (("POST", "/otp", {"otp": 482913}), ["482913"]), (("GET", "/db?id=DBPW4711"), ["DBPW4711"]), (("GET", "/out?key=OUTKEY77"), ["OUTKEY77"]),
         (("POST", "/raw", json.dumps({"p": json.dumps({"password": "Nested-77x"})}).encode(), J), ["Nested-77x"]), (("GET", "/pw/Path-Pw%2F77"), ["Path-Pw"]),
         (("POST", "/raw", b"payload=" + urllib.parse.quote('{"password": "Zk\\/pw9+Qr", "token": "q\\u0026Tk7w"}').encode(), F), ["Zk", "Qr", "Tk7w"]), (("GET", "/reset/x", None, {"X-Data": '{"token": "Hd\\/Tok5"}'}), ["Hd", "Tok5"]),
         (("POST", "/raw", b'--B\r\nContent-Disposition: form-data; name="j"\r\n\r\n{"token": "Mu\\/Tok5"}\r\n--B--\r\n', M), ["Mu\\", "Tok5"]),
         (("POST", "/raw", b"a=1&payload=+" + urllib.parse.quote(urllib.parse.quote('{"token": "Two\\/Tim5"}')).encode(), F), ["Two", "Tim5"]), (("GET", "/reset/x", None, {"X-Data": urllib.parse.quote(json.dumps('{"token": "Tx\\/Tim6"}'))}), ["Tx", "Tim6"])]
    with s:
        for a, _ in A: assert s.ask(*a)[0] == 500, a
    for i, (a, words) in enumerate(A):
        t = f"{s.w}/{i}_test.zepto"; code, out = tool("replay", "--at", str(i + 1), "--test", t, s.rec, s.main); assert code == 0, out; lacks(out + open(t).read(), *words)
    code, out = tool("diff", s.main, s.other(('fail(f"no {token}")', 'fail(400, f"nope {token}")'), ('"cannot read "', '"cannot use "'), ('fail(f"wrong', 'fail(400, f"wrong'), ('fail(f"postgres', 'fail(400, f"postgres')), s.rec); assert code == 1, out; lacks(out, *[w for _, ws in A for w in ws])

def whole(s, path):  # the length of the first record of a log. Its length is encrypted: the first word of the key stream comes from the file key
    def block(key, ctr, nonce):
        v = [*struct.unpack("<4I", b"expand 32-byte k"), *struct.unpack("<8I", key), ctr, *struct.unpack("<3I", nonce)]; w = v[:]
        def q(a, b, c, d):
            for x, y, z, r in ((a, b, d, 16), (c, d, b, 12), (a, b, d, 8), (c, d, b, 7)): w[x] = (w[x] + w[y]) & 0xffffffff; t = w[z] ^ w[x]; w[z] = (t << r | t >> 32 - r) & 0xffffffff
        for _ in range(10): q(0, 4, 8, 12); q(1, 5, 9, 13); q(2, 6, 10, 14); q(3, 7, 11, 15); q(0, 5, 10, 15); q(1, 6, 11, 12); q(2, 7, 8, 13); q(3, 4, 9, 14)
        return struct.pack("<16I", *[(a + b) & 0xffffffff for a, b in zip(v, w)])
    f = open(path, "rb").read(200); n = struct.unpack("<I", bytes(a ^ b for a, b in zip(f[32:36], block(bytes.fromhex(open(s.rec + ".key").read().strip()), 0, f[8:20])[32:36])))[0]
    assert 0 < n < 300, n; return (8 + n + 7) // 8 * 8

def holes():  # a log in the middle is missing, empty or damaged: never "all is well"; and one that was killed before it wrote anything
    s = Service("holes", 'route POST "/n" (req: Request) -> int { return len(req.body) }\nroute GET "/bug" () -> int { return [1][len(args())] }\n' + MAIN, mb=4)
    with s: [s.ask("POST", "/n", os.urandom(4000).hex().encode()) for _ in range(250)]; s.ask("GET", "/bug")
    logs = sorted(f for f in os.listdir(s.rec) if f.endswith(".zrec")); assert len(logs) > 3, logs
    other = s.other(("[1][len(args())]", "7")); second = f"{s.rec}/{logs[1]}"; keep = open(second, "rb").read()
    code, out = tool("diff", s.main, other, s.rec); assert code == 1, out; lacks(out, "NOT ALL")
    for what in (None, b"", bytes(8) + keep[8:], keep[:24] + bytes(8) + keep[32:], keep[:32], keep[:32] + bytes(len(keep) - 32)):
        if os.path.exists(second): os.remove(second)
        if what is not None: open(second, "wb").write(what)
        code, out = tool("replay", s.rec, s.main); has(out, "NOT ALL OF THE RECORDING WAS PLAYED", "is missing or cannot be read"); lacks(out, "Every answer and every stored row is the one")
        code, out = tool("diff", s.main, other, s.rec); assert code == 3, out; has(out, "NOT ALL OF THE RECORDING WAS PLAYED")
        code, out = tool("replay", f"{s.rec}/{logs[2]}", s.main); has(out, "GET /bug  (route")
    open(second, "wb").write(keep); n = 32 + whole(s, second)
    for cut in (keep[:n], keep[:n] + bytes(len(keep) - n)):  # its end is lost, exactly behind a record
        open(second, "wb").write(cut); code, out = tool("diff", s.main, other, s.rec); assert code == 3, out; has(out, "the end of log 2 is missing")
        code, out = tool("replay", second, s.main); assert code == 0, out; has(out, "0 requests", "the end of log 2 is missing"); lacks(out, "1970", "request 0")
        alone = s.w + "/alone"; shutil.rmtree(alone, ignore_errors=True); os.mkdir(alone); shutil.copy(s.rec + ".key", alone + ".key"); shutil.copy(second, alone)  # killed when it had just begun it
        code, out = tool("replay", alone, s.main); assert code == 0, out; has(out, "0 requests", "killed before it got a request"); lacks(out, "1970", "request 0")
    open(second, "wb").write(keep); first = f"{s.rec}/{logs[0]}"; keep = open(first, "rb").read()
    open(first, "wb").write(keep[:32] + bytes(5000) + keep[5032:])  # its beginning is lost
    code, out = tool("diff", s.main, s.main, s.rec); assert code == 3, out; has(out, "000001.zrec is not played: its beginning is lost")
    open(first, "wb").write(b"ZREC0001" + keep[8:])  # of another version
    code, out = tool("diff", s.main, other, s.rec); assert code == 1, out; has(out, "000001.zrec is not played", "GET /bug: 1 answer of 1 differs")
    code, out = tool("diff", s.main, s.main, s.rec); assert code == 3, out
    open(first, "wb").write(keep); last = f"{s.rec}/{logs[-1]}"; keep = open(last, "rb").read(); os.remove(last)
    code, out = tool("diff", s.main, other, s.rec); assert code == 3, out; has(out, f"the log that followed {int(logs[-2][:6])} is missing")
    alone = s.w + "/begun"; os.mkdir(alone); shutil.copy(s.rec + ".key", alone + ".key"); open(alone + "/000001.zrec", "wb").write(keep[:32])
    code, out = tool("replay", alone + "/000001.zrec", s.main); assert code == 2, out; has(out, "nothing is in this log")
    end = f"{s.rec}/{int(logs[-1][:6]) + 1:06d}.zrec"; open(last, "wb").write(keep); open(end, "wb").write(b"")  # killed when it had just created it
    code, out = tool("diff", s.main, s.main, s.rec); assert code == 0, out; lacks(out, "NOT ALL", "not played"); os.remove(end)
    for what in (keep[:32], keep[:32] + bytes((256 << 10) - 32)):  # killed when it had just begun this log: nothing is missing
        open(last, "wb").write(what); code, out = tool("diff", s.main, other, s.rec); assert code == 0, out; lacks(out, "NOT ALL")
    open(last, "wb").write(keep[:32] + bytes(len(keep) + (256 << 10))); code, out = tool("diff", s.main, other, s.rec); assert code == 3, out
    open(last, "wb").write(keep); open(f"{s.rec}/{int(logs[-1][:6]) + 1:06d}.zrec", "wb").write(keep[:24] + b"another!" + bytes(5000))
    code, out = tool("replay", s.rec, s.main); assert code == 0, out; has(out, "GET /bug  (route"); lacks(out, "NOT ALL")

def two():  # the logs of two processes that take turns: those of one follow each other although their numbers do not
    src = 'route POST "/n" (req: Request) -> int { return len(req.body) }\nroute GET "/bug" () -> int { return [1][len(args())] }\n' + MAIN
    a = Service("two", src, mb=8); b = Service("two2", src, mb=8, rec=a.rec)
    with a, b:
        for i in range(420): (a if i % 3 else b).ask("POST", "/n", os.urandom(4000).hex().encode())
        a.ask("GET", "/bug")
    code, out = tool("replay", a.rec, a.main); assert code == 0, out; has(out, "2 processes are recorded", "GET /bug  (route"); lacks(out, "NOT ALL")

def overtaken():  # a service that still records deletes every log of the list before the first one is copied: the list is taken again
    s = Service("overtaken", NOTES)
    with s: s.ask("POST", "/n?text=a")
    log, away, bin = s.rec + "/000001.zrec", s.w + "/away", s.w + "/bin"; os.mkdir(bin)
    def program(name, first):  # does something first
        open(f"{bin}/{name}", "w").write(f'#!/bin/sh\n{first}\nexec {shutil.which(name)} "$@"\n'); os.chmod(f"{bin}/{name}", 0o755)
    program("dd", f'[ -f "{away}.was" ] || {{ mv "{log}" "{away}"; : > "{away}.was"; }}')
    program("ls", f'[ ! -f "{away}" ] || mv "{away}" "{log}"')  # the service has gone on, and there is a log again
    code, out = tool("replay", s.rec, s.main, PATH=bin + ":" + os.environ["PATH"]); assert code == 0, out; has(out, "1 x 200", "Every answer")
    os.remove(away + ".was"); open(s.rec + "/000002.zrec", "wb").write(open(log, "rb").read(32))  # the same with a log that has only a head
    code, out = tool("replay", s.rec, s.main, PATH=bin + ":" + os.environ["PATH"]); assert code == 0, out; has(out, "1 x 200")
    os.remove(s.rec + "/000002.zrec")
    program("dd", f'rm -f "{log}"'); program("ls", f'[ -f "{log}" ] || cp "{s.w}/kept" "{log}"'); shutil.copy(log, s.w + "/kept")  # and so on for ever
    code, out = tool("replay", s.rec, s.main, PATH=bin + ":" + os.environ["PATH"]); assert code == 2, out; has(out, "faster than"); lacks(out, "holds no recording")

def live():  # the tools beside a service that records on: they see a beginning of the run, and nothing is missing in it
    s = Service("live", 'table N { v: str }\nroute POST "/n" (req: Request) -> int { return N.add(v=req.body[:20]).id }\n' + MAIN, mb=4); end = False
    def load():
        c = http.client.HTTPConnection("127.0.0.1", s.port, timeout=30)  # one connection: a new one for each request takes all free ports
        while not end: c.request("POST", "/n", os.urandom(20000).hex()); c.getresponse().read()
    with s:
        ts = [threading.Thread(target=load) for _ in range(2)]; [t.start() for t in ts]
        try:
            n, until = 0, time.time() + 90
            while n < 8 or ("000001.zrec" in os.listdir(s.rec) and time.time() < until): n += 1; code, out = tool("replay", s.rec, s.main); assert code == 0, out; has(out, "POST /n"); lacks(out, "NOT ALL", "DIFFERENT", "stored other rows")
        finally: end = True; [t.join() for t in ts]
    assert "000001.zrec" not in os.listdir(s.rec), "nothing was deleted"

def first_env():  # a run that began in a log that is gone is the first in a later log that asks for a variable
    s = Service("first_env", 'table N { v: str }\nlet go = false\nroute GET "/slow" () -> Events {\n    send("a")\n    while not go { sleep(0.02) }\n    N.add(v=env("GREETING") ?? "none")\n    send("b")\n}\nroute POST "/n" (req: Request) -> int { return N.add(v=req.body).id }\nroute POST "/go" () -> int {\n    go = true\n    return 1\n}\nroute GET "/g" () -> str { return env("GREETING") ?? "none" }\n' + MAIN, mb=4, env={"GREETING": "hello"})
    with s:
        t = threading.Thread(target=s.ask, args=("GET", "/slow")); t.start(); time.sleep(0.3); n = 0
        while n < 40 or "000001.zrec" in os.listdir(s.rec): s.ask("POST", "/n", os.urandom(20000).hex().encode()); n += 1
        s.ask("POST", "/go"); t.join(); assert s.ask("GET", "/g")[1] == "hello"
    code, out = tool("replay", s.rec, s.main); assert code == 0, out; has(out, "Every answer and every stored row is the one"); lacks(out, "NOT ALL")
    code, out = tool("diff", s.main, s.main, s.rec); assert code == 0, out; lacks(out, "asked for what")

def asked():  # the new program asks for a variable that is not in the recording: said also when nothing differs
    s = Service("asked", 'route GET "/a" (n: int) -> int { return n }\n' + MAIN)
    with s: s.ask("GET", "/a?n=1")
    code, out = tool("diff", s.main, s.other(("{ return n }", '{\n    if (env("LIMIT") ?? "") != "" { return 0 }\n    return n\n}')), s.rec); assert code == 0, out; has(out, "no difference in 1 run", "the environment variable LIMIT")

def chain():  # the error comes from a function that two places call, and in the test the other place fails
    s = Service("chain", 'let rates: [int] = []\ntable Order { items: [int] = [] }\nfn first(xs: [int]) -> int { return xs[0] }\nroute POST "/o" () -> int { return Order.add().id }\nroute GET "/total" (id: int) -> int {\n    let o = Order.get(id)!\n    let rate = first(rates)\n    return rate * first(o.items)\n}\nroute GET "/items" (id: int) -> int { return first(Order.get(id)!.items) }\n' + MAIN.replace("{ serve", "{\n    rates = [3]\n    serve").replace(" }", "\n}"))
    with s: s.ask("POST", "/o"); s.ask("GET", "/total?id=1"); s.ask("GET", "/items?id=1")
    code, out = tool("replay", "--at", "2", "--test", s.w + "/a_test.zepto", s.rec, s.main); has(out, "IT DOES NOT DO WHAT THE RUN DID")
    code, out = tool("replay", "--at", "3", "--test", s.w + "/b_test.zepto", s.rec, s.main); has(out, "with the same error at the same place (tried)")

NESTED = '''struct Smtp { host: str, password: str }
struct Key { name: str, token: str }
struct New { name: str, smtp: Smtp?, settings: {str: str} = {}, keys: [Key] = [], totp: str = "", accessKey: str = "", passphrase: str = "" }
table Conf { name: str unique, smtp: Smtp?, settings: {str: str} = {}, keys: [Key] = [], totp: str = "", accessKey: str = "", passphrase: str = "" }
route POST "/conf" (body: New) -> int { return Conf.add(name=body.name, smtp=body.smtp, settings=body.settings, keys=body.keys, totp=body.totp, accessKey=body.accessKey, passphrase=body.passphrase).id }
route GET "/send" (name: str) -> int { return [1][len(Conf.find(name=name)!.name)] }
route GET "/vault" () -> int { return [1][len(fetch("http://127.0.0.1:PORT/vault").body)] }
route POST "/raw" (req: Request) -> int { fail("cannot read this") }
route GET "/live" () -> Events {
    for c in Conf { send(to_json({"token": c.keys[0].token[:8], "session": "s9-kd72", "name": c.name})) }
}
''' + MAIN

def nested():  # secrets inside of columns, answers of fetch, forms, headers and events, and under names in other spellings
    s = Service("nested", NESTED.replace("PORT", str(upstream))); J = {"Content-Type": "application/json"}; F = {"Content-Type": "application/x-www-form-urlencoded"}
    words = ["Sommer-2026!", "Winter#77x", "tok_9f3kQ82mZx71LpQe0aBc", "gho_16C7e42F292c6912E7710c838", "JBSWY3DPEHPK3PXP", "AKIAIOSFODNN7EXAMPLE1", "correct-horse-9", *VAULT.values(), "Herbst+5zz", "Fruehl%5zz", "ya29.a0AfH6SMBx81kQz77PlmNq", "r7Kd2mQ9", "583920", "48151", "s9-kd72", "Graph-Pw-77"]
    s.env.pop("ZEPTO_RECORD")
    with s: assert s.ask("POST", "/conf", {"name": "a", "smtp": {"host": "h", "password": words[0]}, "settings": {"password": words[1], "api_token": words[2]}, "keys": [{"name": "gh", "token": words[3]}], "totp": words[4], "accessKey": words[5], "passphrase": words[6]}, J)[0] == 200
    s.env["ZEPTO_RECORD"] = s.rec
    with s:
        s.ask("GET", "/send?name=a"); s.ask("GET", "/vault"); s.ask("POST", "/raw", b'payload={"password":"Herbst+5zz"}', F); s.ask("POST", "/raw", b"payload=%7B%22password%22%3A%22Fruehl%255zz%22%7D", F)
        s.ask("POST", "/raw", b"x", {"Referer": "https://a.example/cb?access_token=ya29.a0AfH6SMBx81kQz77PlmNq&token=r7Kd2mQ9"}); s.ask("POST", "/raw", {"otpCode": "583920", "loginPin": 48151}, J)
        s.ask("POST", "/raw", {"query": 'mutation { login(name: "a", password: "Graph-Pw-77") { id } }'}, J); s.ask("GET", "/live")
    for i in range(1, 8):
        t = f"{s.w}/{i}_test.zepto"; code, out = tool("replay", "--at", str(i), "--test", t, s.rec, s.main); assert code == 0, out; lacks(out + open(t).read(), *words)
        if i < 3: has(out, "with the same error at the same place (tried)")
    code, out = tool("replay", "--at", "8", s.rec, s.main); lacks(out, *words)
    code, out = tool("diff", s.main, s.other(('"name": c.name}', '"name": c.name + "!"}'), ('"cannot read this"', '400, "cannot"')), s.rec); assert code == 1, out; has(out, "GET /live"); lacks(out, *words)

def shapes():  # what the tools put in the place of a secret fits: an enum stays, a date stays, a PIN keeps its length; places and times are not hidden
    s = Service("shapes", 'enum State { Open, Shut }\ntable Talk { session: str, session_state: State = State.Open, day: str, pin: str }\nroute POST "/talk" (session: str, day: str, pin: str) -> int { return Talk.add(session=session, day=day, pin=pin).id }\nroute GET "/day" (id: int) -> int {\n    let t = Talk.get(id)!\n    let year = int(t.day.split("-")[0])\n    if t.session_state != State.Open or len(t.pin) != 4 { fail(400, "no") }\n    return [1][year - 2000]\n}\n' + MAIN)
    with s: s.ask("POST", "/talk?session=2026&day=2026-12-22&pin=7391"); s.ask("POST", "/talk?session=main&day=2026-12-23&pin=7392"); s.ask("GET", "/day?id=1"); s.ask("GET", "/day?id=2")
    made = set()
    for run in (3, 4, 4):
        t = f"{s.w}/{run}_test.zepto"; code, out = tool("replay", "--at", str(run), "--test", t, s.rec, s.main); test = open(t).read(); has(out, "with the same error at the same place (tried)", "at main.zepto:", f"{time.gmtime().tm_year}-"); has(test, "2026-12-2"); lacks(test, "7391", "7392"); made.add(re.search(r'pin="(\d{4})"', test)[1])
    assert len(made) > 1, "a made-up PIN is always the same: it can be found by trying"

def letters():  # passwords and tokens in any alphabet, in each way in which a client may write them
    s = Service("letters", """table User { name: str, password: str, token: str }
struct In { name: str, password: str, token: str = "-" }
route POST "/json" (body: In) -> str {
    let u = User.add(name=body.name, password=body.password, token=body.token)
    return f"{[1][len(body.name) + 5]} {u.name}"
}
route POST "/form" (name: str, password: str) -> str { return f"{[1][len(name) + 5]} {len(password)}" }
route POST "/body" (body: In) -> str { return f"{[1][len(body.name) + 5]} {len(body.password)}" }
route GET "/old" (id: int) -> str { return f"{User.get(id)!.password} {[1][id + 5]}" }
""" + MAIN)
    J = {"Content-Type": "application/json"}; F = {"Content-Type": "application/x-www-form-urlencoded"}; run = 0
    words = ["пароль-Тайна7", "密码是这个吗", "Grüße-an-Müller", "zażółć gęślą", "🔑🗝🔐🔒🔓", "!!??**()"]; token = "ключ/от/двери/ab12"
    quote = lambda t: "".join(f"%{b:02X}" for b in t.encode())
    plain = lambda t: urllib.parse.unquote(re.sub(r"(?:\\+u[0-9a-fA-F]{4})+", lambda m: "".join(re.findall(r"u(.{4})", m[0])) and bytes.fromhex("".join(re.findall(r"u(.{4})", m[0]))).decode("utf-16-be", "replace"), t))
    with s:
        for pw in words:
            for ascii in (True, False):
                b = json.dumps({"name": "ann", "password": pw, "token": token}, ensure_ascii=ascii); s.ask("POST", "/json", (b.replace("/", "\\/") if ascii else b).encode(), J)
            s.ask("POST", "/body", f"name=ann&password={quote(pw)}".encode(), F); s.ask("POST", f"/form?name=ann&password={quote(pw).lower()}")
            s.ask("GET", f"/old?id={run // 5 * 2 + 1}"); run += 5
    rec = s.w + "/told"; subprocess.run([s.w + "/app", "0", s.w + "/x"], env={"ZEPTO_REPLAY": s.rec + "/000001.zrec", "ZEPTO_REPLAY_DATA": s.w + "/x", "ZEPTO_REPLAY_OUT": rec, "ZEPTO_REPLAY_SHOW": "all"}, capture_output=True)
    told = plain("\n".join(l for l in open(rec).read().split("\n") if l.startswith('{"shown"'))); assert told.count("password") >= 24, told[:2000]
    for i, pw in enumerate(words):
        pieces = [pw[k:k + 4] for k in range(len(pw) - 3)]; lacks(told, *pieces)  # (three may come back by chance: a space stays, a letter is one of 26 or 64)
        for k in range(1, 6):
            t = f"{s.w}/{i}_{k}_test.zepto"; code, out = tool("replay", "--at", str(i * 5 + k), "--test", t, s.rec, s.main); assert code == 0, out
            has(out, "with the same error at the same place (tried)"); lacks(plain(out + open(t).read()), "ключ", "двер", "ab12", *pieces)

def ends():  # a log that ends anywhere, as after a kill: the same program never seems to do something else there
    s = Service("ends", """table N { v: str, at: int = now(), t: str = "" }
route POST "/n" (v: str) -> int { return N.add(v=v, t=random_token(12)).id }
route POST "/two" (v: str) -> str {
    let a = N.add(v=v)
    write_file("ends.txt", f"{a.id} {now()} {random_token(8)}")
    let r = fetch(f"http://127.0.0.1:%d/x?v={v}", method="POST", body=random_token(6))
    N.add(v=v + (env("ENDS_NAME") ?? "-") + r.body + read_file("ends.txt"))
    return f"{len(N)} {now()}"
}
route GET "/live" () -> Events {
    for i in range(3) {
        N.add(v=f"live {i}", t=random_token(5))
        send(f"{i} {len(N)} {now()} {random_token(4)}")
        sleep(0.01)
    }
}
every 0.05 { N.add(v="every") }
""" % upstream + MAIN)
    with s:
        for i in range(2): s.ask("POST", f"/n?v=a{i}"); s.ask("POST", f"/two?v=b{i}"); s.ask("GET", "/live")
        ts = [threading.Thread(target=s.ask, args=a) for a in [("POST", "/two?v=c"), ("GET", "/live"), ("POST", "/two?v=d"), ("POST", "/n?v=e"), ("GET", "/live")]]; [t.start() for t in ts]; [t.join() for t in ts]
    f = s.rec + "/000001.zrec"; b = open(f, "rb").read(); at = s.w + "/cut"; os.mkdir(at); shutil.copy(s.rec + ".key", at + ".key"); seen = [0, 0]
    def play(n):
        d = f"{at}/{n}"; os.mkdir(d); shutil.copy(s.rec + ".key", d + "/rec.key"); os.mkdir(d + "/rec"); open(d + "/rec/000001.zrec", "wb").write(b[:n])
        out = {}
        for mode in ("check", "strict"):
            p = subprocess.run([s.w + "/app", "0", d + "/x"], env={"ZEPTO_REPLAY": d + "/rec/000001.zrec", "ZEPTO_REPLAY_DATA": d + "/" + mode, "ZEPTO_REPLAY_OUT": d + "/out", "ZEPTO_REPLAY_MODE": mode}, capture_output=True, text=True, timeout=60)
            out[mode] = open(d + "/out").read() if os.path.exists(d + "/out") else p.stderr
        shutil.rmtree(d); return n, out
    with concurrent.futures.ThreadPoolExecutor(6) as ex:
        for n, out in ex.map(play, range(40, len(b) + 1, 7)):
            for mode, t in out.items():
                bad = [l for l in t.split("\n") if '"same": 0' in l or '"missing"' in l or '"differs"' in l]; assert not bad, (n, len(b), mode, bad[:3])
            seen['"request"' in out["check"]] += 1
    assert seen[1] > 200, seen

def more():  # the new program does more than the recorded one: that is told, and nothing else is lost by it
    s = Service("more", """table Kv { k: str }
table Hit { path: str }
route GET "/ev" () -> Events {
    #ev
    send("a")
    sleep(60.0)
}
route GET "/n" (i: int = 0) -> int {
    #n
    return i * 2
}
route GET "/len" () -> int { return len(Kv) }
fn main() {
    #main
    serve(port=int(args()[0]), data=args()[1])
}
""")
    with s:
        c = socket.create_connection(("127.0.0.1", s.port)); c.sendall(b"GET /ev HTTP/1.1\r\nHost: x\r\n\r\n"); c.recv(1000); time.sleep(0.2)
        for i in range(6): s.ask("GET", f"/n?i={i}")
        s.ask("GET", "/len"); s.p.kill()
    def new(*changes): return tool("diff", s.main, s.other(*changes), s.rec)
    code, out = new(("#main", 'print(env("HOME") ?? random_token(4))')); assert code == 0, out; has(out, "no difference in 8 runs")
    code, out = new(("#main", "print(random_token(4))"), ("i * 2", "i * 3")); assert code == 1, out; has(out, "GET /n: 5 answers of 6 differ"); lacks(out, "no answer")
    code, out = new(("#ev", 'Kv.add(k=random_token(4))\n    send("more")')); assert code == 1, out; has(out, "GET /ev: 1 answer of 1 differs", "GET /len: 1 answer of 1 differs")
    code, out = new(("#n", 'Hit.add(path="n")')); assert code == 1, out; has(out, "GET /n: 6 runs stored something else"); lacks(out, "no answer", "answers of")

def bounded():  # the folder stays within ZEPTO_RECORD_MB, the log that is written included
    s = Service("bounded", 'route POST "/n" (req: Request) -> int { return len(req.body) }\n' + MAIN, mb=8); most = 0
    with s:
        for i in range(700):
            assert s.ask("POST", "/n", os.urandom(20000).hex().encode())[0] == 200
            if i % 5: continue
            try: most = max(most, sum(e.stat().st_size for e in os.scandir(s.rec)))
            except FileNotFoundError: pass  # the service has just deleted an old log
    assert 6 << 20 < most <= (8 << 20) + (300 << 10), most  # and one window of the file, or one request

def outrun():  # a service that still records deletes all logs that it began since the list was taken, before one of them is looked at
    s = Service("outrun", 'route POST "/n" (req: Request) -> int { return len(req.body) }\n' + MAIN, mb=4)
    with s: [s.ask("POST", "/n", os.urandom(20000).hex().encode()) for _ in range(30)]
    logs = sorted(f for f in os.listdir(s.rec) if f.endswith(".zrec")); assert len(logs) > 1, logs
    kept, bin = s.w + "/kept", s.w + "/bin"; shutil.copytree(s.rec, kept); os.mkdir(bin); real = shutil.which("ls")
    # The first ls sees the first log alone. Before the second one, or just behind it, that is gone, and so is all that followed.
    for second in (f'rm -f "{s.rec}"/*.zrec; {real} "$@"', f'cp "{kept}/{logs[1]}" "{s.rec}"; {real} "$@"; rm -f "{s.rec}"/*.zrec'):
        for other in (False, True):  # the next number belongs to another process, which has just begun
            shutil.rmtree(s.rec); os.mkdir(s.rec); shutil.copy(f"{kept}/{logs[0]}", s.rec); first = open(f"{kept}/{logs[0]}", "rb").read(24)
            if other: open(f"{s.rec}/{logs[1]}", "wb").write(first + b"another!")
            open(bin + "/ls", "w").write(f'#!/bin/sh\nif [ -f "{s.w}/was" ]; then {second}; else : > "{s.w}/was"; {real} "$@"; fi\n'); os.chmod(bin + "/ls", 0o755)
            code, out = tool("replay", s.rec, s.main, PATH=bin + ":" + os.environ["PATH"]); assert code == 0, out; has(out, "POST /n"); lacks(out, "NOT ALL", "not played"); os.remove(s.w + "/was")
    shutil.copy(f"{kept}/{logs[0]}", s.rec); code, out = tool("replay", s.rec, s.main); has(out, "NOT ALL", f"the log that followed {int(logs[0][:6])} is missing")  # nothing goes on here: it is missing

def unread():  # a log that this user may not read is told, and diff does not end with 0
    s = Service("unread", 'route GET "/a" (n: int) -> int { return n }\n' + MAIN)
    for k in range(2):
        with s: s.ask("GET", f"/a?n={k}")
    f = s.rec + "/000001.zrec"; os.chmod(f, 0)
    try: code, out = tool("diff", s.main, s.main, s.rec)
    finally: os.chmod(f, 0o600)
    if os.getuid(): assert code == 3, out; has(out, "000001.zrec is not played: it cannot be read")

def unlisted():  # a folder that can be written but not listed any more: the recording stops, the service does not
    s = Service("unlisted", 'route POST "/n" (req: Request) -> int { return len(req.body) }\n' + MAIN, mb=4)
    with s:
        s.ask("POST", "/n", b"a"); os.chmod(s.rec, 0o300)
        try: assert all(s.ask("POST", "/n", os.urandom(4000).hex().encode()) == (200, "8000") for _ in range(300))
        finally: os.chmod(s.rec, 0o700)
    has(open(s.w + "/err").read(), "recording stopped: ", "the program goes on without it")

HOARD = '''table Row { text: str }
let kept: [str] = []
fn hoard() -> int {
    let xs: [str] = []
    while true { xs.append(str(len(xs)) * 200) }
    return len(xs)
}
route POST "/big" () -> int {
    Row.add(text="big")
    return hoard()
}
route GET "/caught" () -> str { try { return str(hoard()) } catch e { return f"no: {e[:13]}" } }
route GET "/rows" () -> int { return len(Row) }
route POST "/keep" (kb: int) -> int {
    let s = "k" * (kb * 1024)
    let t = now_ms()
    kept.append(s)
    return len(kept) + t % 2
}
route GET "/wait" () -> Events {
    sleep(1)
    send(str(len(kept)))
}
''' + "\nfn main() { serve(port=int(args()[0]), data=args()[1], max_body=6000000) }\n"

def memory():  # a request over the limit fails in the playback too, the machine is not filled, and diff sees a program that needs less
    s = Service("memory", HOARD, {"ZEPTO_MEMORY": "64M"})
    with s:
        for _ in range(3): assert s.ask("POST", "/keep?kb=11000")[0] == 200
        for _ in range(2): assert s.ask("POST", "/big")[0] == 500 and s.ask("GET", "/caught") == (200, "no: out of memory") and s.ask("GET", "/rows") == (200, "0")
    code, out = tool("replay", s.rec, s.main); assert code == 0, out
    has(out, "2 x 500", "2 x 200", "error: out of memory: one request may hold 16 MB, a quarter of the limit (ZEPTO_MEMORY=64M)", "main.zepto:5", "main.zepto:10"); lacks(out, "DIFFERENT", "NOT ALL", "enough memory")
    code, out = tool("replay", "--at", "5", s.rec, s.main); assert code == 0, out; has(out, "answered 200: no: out of memory", "it caught: out of memory: one request may hold")
    for run in "4", "5":
        t = f"{s.w}/m{run}_test.zepto"; code, out = tool("replay", "--test", t, "--at", run, s.rec, s.main); assert code == 0 and not os.path.exists(t), out; has(out, "the limit of the service")
    code, out = tool("diff", s.main, s.main, s.rec); assert code == 0, out
    code, out = tool("diff", s.main, s.other(("while true { xs.append", "while len(xs) < 9 { xs.append")), s.rec); assert code == 1, out; has(out, "POST /big", "500", "200"); lacks(out, "NOT JUDGED")
    code, out = tool("diff", s.main, s.other(("{ return len(Row) }", "{ return hoard() }")), s.rec); assert code == 1, out; has(out, "GET /rows", "ZEPTO_MEMORY=64M"); lacks(out, "of this machine")
    code, out = tool("replay", s.rec, s.other(("    return hoard()\n", "    return 7\n"))); assert code == 0, out; has(out, "There was enough memory in the playback", "this program needs less")
    subprocess.run([s.w + "/app"], env={"ZEPTO_REPLAY": s.rec + "/000001.zrec", "ZEPTO_REPLAY_DATA": s.w + "/d", "ZEPTO_REPLAY_OUT": s.w + "/o", "ZEPTO_MEMORY": "32M"}, capture_output=True, timeout=60)
    last = [l for l in map(json.loads, open(s.w + "/o", encoding="utf-8")) if "differs" in l]; assert last and last[0]["held"] & 32 and last[0]["what"].endswith("it may take 32 MB on this machine, and the service might take 64 MB"), last  # less memory than the service had

def unwritten():  # the data file cannot be written anew for want of memory: nobody notices, the service goes on, and so does the playback, which has the memory
    s = Service("unwritten", '''table Text { t: str }
table Tick { n: int }
every 0.02 { if len(Text) == 0 { Text.add(t=chr(1) * 2000000) } }  # 12 MB in the file
route GET "/ready" () -> int { return len(Text) }
route POST "/tick" () -> int {
    if len(Tick) == 0 { Tick.add(n=0) }
    Tick[0].n += 1
    return Tick[0].n
}
route GET "/large" () -> str { return "k" * 3000000 }
''' + MAIN, {"ZEPTO_MEMORY": "100M"})
    def ticks(_):
        c = http.client.HTTPConnection("127.0.0.1", s.port, timeout=30); got = []
        for _ in range(90): c.request("POST", "/tick"); r = c.getresponse(); r.read(); got.append(r.status)
        c.close(); return got
    with s:
        for _ in range(200):
            if s.ask("GET", "/ready") == (200, "1"): break
            time.sleep(0.05)
        cs = []
        for _ in range(27):  # clients that do not read hold the memory: 80 of the 100 MB
            c = socket.create_connection(("127.0.0.1", s.port), 10); c.sendall(b"GET /large HTTP/1.1\r\nHost: x\r\n\r\n"); assert c.recv(12)[9:] == b"200"; cs.append(c)
        with concurrent.futures.ThreadPoolExecutor(24) as ex: assert set(sum(ex.map(ticks, range(24)), [])) == {200}
        for c in cs: c.close()
    n = open(s.w + "/data/tables.jsonl", "rb").read().count(b"\n"); assert n > 2160, n  # it was not written anew, both times
    code, out = tool("replay", s.rec, s.main); assert code == 0, out[-900:]; has(out, "2160 x 200"); lacks(out, "DIFFERENT", "NOT ALL")
    code, out = tool("diff", s.main, s.main, s.rec); assert code == 0, out[-900:]

def filling():  # killed while a request, or an `every`, fills the memory and asks for nothing: the playback must not fill this machine
    big = lambda: resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss >> (20 if sys.platform == "darwin" else 10)
    for name, more in ("filling", ""), ("filling2", "let n = 0\nevery 0.05 {\n    n += 1\n    hoard()\n}\n"):
        slow = HOARD.replace("while true { xs.append(str(len(xs)) * 200) }", "while true {\n        if len(xs) < 50000 or len(xs) % 9 != 0 { xs.append(str(len(xs)) * 200) } else { xs[7] = str(sum([i for i in range(400000000)])) }\n    }") if not more else HOARD
        s = Service(name, slow + more, {"ZEPTO_MEMORY": "64M"})
        with s:
            assert s.ask("GET", "/rows")[0] == 200
            if more: time.sleep(0.4)
            else:
                c = socket.create_connection(("127.0.0.1", s.port), 5); c.sendall(b"POST /big HTTP/1.1\r\nHost: x\r\nContent-Length: 0\r\n\r\n"); time.sleep(0.15)
            s.p.kill()
        other = s.other(('Row.add(text="big")', 'Row.add(text="large")'))
        for a in ("replay", s.rec, s.main), ("diff", s.main, s.main, s.rec), ("diff", s.main, other, s.rec):
            code, out = tool(*a); assert code in (0, 1, 3), (a[0], out[-900:]); lacks(out, "DIFFERENT")
    assert big() < 1500, f"{big()} MB"

def crowded():  # a global holds nearly all of the memory, and so many requests wait that there is no stack for the next one: its route cannot begin
    soft, hard = resource.getrlimit(resource.RLIMIT_NOFILE); resource.setrlimit(resource.RLIMIT_NOFILE, (max(soft, 4096 if hard < 0 else min(4096, hard)), hard))
    s = Service("crowded", HOARD, {"ZEPTO_MEMORY": "64M"}, mb=500); got = {}; cs = []
    def ask(*a):  # a connection for which there is no memory is reset
        t0 = time.time(); n = 0
        while True:
            try: return s.ask(*a)
            except (OSError, http.client.HTTPException) as e: n += 1; time.sleep(0.05); assert s.p.poll() is None and time.time() - t0 < 20, f"no connection for {a} {n} times, {len(cs)} opened: {e}, exit {s.p.poll()}"
    with s:
        for kb in 12000, 3000, 300:
            while ask("POST", f"/keep?kb={kb}")[0] == 200: pass
        for _ in range(1200):
            try: c = socket.create_connection(("127.0.0.1", s.port), 10); c.settimeout(20); cs.append(c); c.sendall(b"GET /wait HTTP/1.1\r\nHost: x\r\n\r\n")
            except OSError: pass
        for c in cs:
            try: st = int(c.recv(12)[9:] or 0) or "closed"
            except OSError: st = "closed"
            got[st] = got.get(st, 0) + 1; c.close()
        end = time.time() + 20  # until the memory of those that have gone is free again
        while ask("GET", "/rows") != (200, "0"): assert time.time() < end, got; time.sleep(0.1)
    assert got.get(200) and got.get(500), got
    subprocess.run([s.w + "/app"], env={"ZEPTO_REPLAY": s.rec + "/000001.zrec", "ZEPTO_REPLAY_DATA": s.w + "/d", "ZEPTO_REPLAY_OUT": s.w + "/o"}, capture_output=True, timeout=60)
    bad = [l["failed"] for l in map(json.loads, open(s.w + "/o", encoding="utf-8")) if "had not begun" in l.get("why", "")]; assert bad, got
    code, out = tool("replay", s.rec, s.main); assert code == 0, out[-900:]; has(out, "error: out of memory"); lacks(out, "DIFFERENT", "NOT ALL")
    code, out = tool("replay", "--at", str(bad[0]), s.rec, s.main); assert code == 0, out[-900:]; has(out, "GET /wait", "the route had not begun", "answered 500")
    code, out = tool("diff", s.main, s.main, s.rec); assert code in (0, 3), out[-900:]; lacks(out, "different")

def hashed():  # routes that are thrown away while their password is hashed beside others: once in the report, with the values of their last run
    s = Service("hashed", '''table User { name: str unique, hash: str, token: str }
table Step { what: str }
route POST "/user" (name: str, password: str) -> str {
    let n = Step.add(what="user").id
    let t = random_token(9)
    if User.find(name=name) != none { fail(409, f"taken at {n}") }
    User.add(name=name, hash=hash_password(password), token=t)
    return f"{n} {t} {now_ms()} {random_token(3)}"
}
route POST "/login" (name: str, password: str) -> str {
    let u = User.find(name=name) ?? fail(401, f"nobody at {len(Step)}")
    if not check_password(password, u.hash) { fail(401, f"no at {len(Step)}") }
    return f"{u.token} {Step.add(what="login").id}"
}
''' + MAIN)
    got = []
    with s:
        def user(i): got.append(s.ask("POST", f"/user?name=u{i % 5}&password=Pass-{i % 5}")); got.append(s.ask("POST", f"/login?name=u{i % 5}&password=Pass-{i % 4}"))
        ts = [threading.Thread(target=user, args=(i,)) for i in range(10)]
        for t in ts: t.start()
        for t in ts: t.join()
    assert sorted(st for st, _ in got).count(200) >= 9 and not any(st >= 500 for st, _ in got), got
    code, out = tool("replay", s.rec, s.main); assert code == 0, out; has(out, "Every answer and every stored row is the one of the recording", "20 requests", "5 x 200, 5 x 409"); lacks(out, "Pass-")
    code, out = tool("diff", s.main, s.main, s.rec); assert code == 0, out
    code, out = tool("diff", s.main, s.other(('    let n = Step.add(what="user").id\n', '    let n = Step.add(what="user").id + 1\n')), s.rec); assert code == 1, out; has(out, "POST /user"); lacks(out, "NOT JUDGED", "Pass-")

def refused():  # more than 256 passwords wait: 503 there, and 503 in the playback; those that waited when the service was killed are told
    s = Service("refused", '''table User { name: str unique, hash: str }
route POST "/user" (name: str, password: str) -> int { return User.add(name=name, hash=hash_password(password)).id }
''' + MAIN); cs = []
    with s:
        for i in range(300):
            c = socket.create_connection(("127.0.0.1", s.port), 10); c.settimeout(10); c.sendall(f"POST /user?name=a{i}&password=secret{i} HTTP/1.1\r\nHost: x\r\n\r\n".encode()); cs.append(c)
        assert b" 503 " in cs[-1].recv(100); cs[0].settimeout(60); assert b" 200 " in cs[0].recv(100); s.p.kill()  # one is done, most still wait
    for c in cs: c.close()
    code, out = tool("replay", s.rec, s.main); assert code == 0, out; has(out, "x 503", "x 200", "x no answer"); lacks(out, "DIFFERENT", "x 500")
    code, out = tool("diff", s.main, s.main, s.rec); assert code in (0, 3), out; lacks(out, "DIFFERENT")

VAULT = {"db_password": "kT7-vault-pw", "passphrase": "Horse-9-staple", "api_key": "AKq83nxJ20fKz81LmQpe77Yt"}
class Up(http.server.BaseHTTPRequestHandler):
    def do_GET(self):
        n = int(self.headers.get("Content-Length") or 0); b = str(len(self.rfile.read(n))).encode() if self.path != "/vault" else json.dumps(VAULT).encode()
        self.send_response(200); self.send_header("Content-Length", str(len(b))); self.end_headers(); self.wfile.write(b)
    do_POST = do_GET
    def log_message(self, *a): pass
up = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Up); upstream = up.server_address[1]; threading.Thread(target=up.serve_forever, daemon=True).start()
def near():  # rows almost as large as the service can store: what the player says about them must not use up the memory of the program
    src = '''table Big { text: str }
route POST "/put" (kb: int) -> int {
    let other = "fedcba9876543210" * (kb * 64)
    let id = Big.add(text="0123456789abcdef" * (kb * 64)).id
    return id + len(other) - kb * 1024
}
route DELETE "/all" () -> int {
    for b in Big.all() { b.delete() }
    return len(Big)
}
''' + MAIN
    s = Service("near", src, {"ZEPTO_MEMORY": "32M"})
    with s:
        lo, hi = 100, 9000  # the most that it stores, in KB
        while hi - lo > 20:
            kb = (lo + hi) // 2; st, out = s.ask("POST", f"/put?kb={kb}"); assert st in (200, 500), out
            if st == 200: lo = kb; assert s.ask("DELETE", "/all") == (200, "0")
            else: hi = kb
    code, out = tool("replay", s.rec, s.main); assert code == 0, out; lacks(out, "DIFFERENT", "NOT ALL")
    code, out = tool("diff", s.main, s.main, s.rec); assert code == 0, f"{lo} KB: {out}"; has(out, "no difference"); lacks(out, "NOT JUDGED")
    s = Service("near2", src, {"ZEPTO_MEMORY": "32M"})  # nothing fails here, so a program that needs less memory does the same
    with s:
        for part in (0.1, 0.8, 0.9, 0.97, 0.1): assert s.ask("POST", f"/put?kb={int(lo * part)}")[0] == 200 and s.ask("DELETE", "/all") == (200, "0")
    less = s.other(('    let other = "fedcba9876543210" * (kb * 64)\n', ""), (" + len(other) - kb * 1024", ""))
    for new in s.main, less: code, out = tool("diff", s.main, new, s.rec); assert code == 0, f"{lo} KB: {out}"; has(out, "no difference"); lacks(out, "NOT JUDGED")

def cuts():  # long texts go into the report in parts: no character is cut, and bytes that are not UTF-8 become U+FFFD one by one
    s = Service("cuts", 'route POST "/n" (req: Request) -> int { return len(req.body) }\n' + MAIN); rnd = random.Random(7)
    bits = [b"a", b"bc ", b'"', b"\\", b"\n", b"\x01", "\u00e9".encode(), "\u20ac".encode(), "\u2028".encode(), "\U0001f600".encode(), b"\x80", b"\xe2\x82", b"\xf0\x9f\x98", b"\xff"]
    def text(b):
        out, i = [], 0
        while i < len(b):
            for n in 1, 2, 3, 4:
                try: out.append(b[i:i + n].decode()); i += n; break
                except UnicodeDecodeError: pass
            else: out.append("\ufffd"); i += 1
        return "".join(out)
    sent = [b"".join(rnd.choice(bits[:1 + k % len(bits)] + bits[-1 - k % 9:]) for _ in range(rnd.randrange(1500, 5000))) for k in range(80)] + [b"x" * n for n in range(1996, 2005)]
    with s:
        for b in sent: assert s.ask("POST", "/n", b)[0] in (200, 400)
    subprocess.run([s.w + "/app"], env={"ZEPTO_REPLAY": s.rec + "/000001.zrec", "ZEPTO_REPLAY_DATA": s.w + "/d", "ZEPTO_REPLAY_OUT": s.w + "/o", "ZEPTO_REPLAY_SHOW": "all"}, capture_output=True, timeout=60)
    got = [l["body"] for l in map(json.loads, open(s.w + "/o", encoding="utf-8")) if "shown" in l]
    assert len(got) == len(sent), len(got)
    for g, b in zip(got, sent): assert g == text(b), (len(b), [(k, x, y) for k, (x, y) in enumerate(zip(g, text(b))) if x != y][:3])

def interrupted():  # Ctrl-C and TERM at any moment: no folder with a copy of the key stays, and no program goes on
    s = Service("interrupted", 'route POST "/n" (req: Request) -> int { return len(req.body) }\n' + MAIN)
    with s: [s.ask("POST", "/n", b"x") for _ in range(20)]
    tmp = s.w + "/tmp"; os.mkdir(tmp); rnd = random.Random(3); env = {**os.environ, "TMPDIR": tmp}; bad = []; ended = 0
    # Most signals come just as the playbacks begin, where a new process may still make a file: the compiler is a cache then, for speed.
    fast = s.w + "/zc"; open(fast, "w").write(f'#!/bin/sh\nif [ "$1" = build ]; then ln "{s.w}/app" "$4"; elif [ "$2" != everys ]; then exec "{os.path.abspath(zc)}" "$@"; fi\n'); os.chmod(fast, 0o755)
    bin = s.w + "/bin"; os.mkdir(bin); open(bin + "/mktemp", "w").write(f'#!/bin/sh\nd=$({shutil.which("mktemp")} "$@") && sleep 0.3 && echo "$d"\n'); os.chmod(bin + "/mktemp", 0o755)  # slow to say the name
    def once(shell, sig, args, wait, aimed=None, **more):  # aimed: the signal comes when there is this file, or with "" the folder
        p = subprocess.Popen([shell, sh, *args], env={**env, **({"ZEPTO_ZC": fast} if aimed else {}), **more}, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, start_new_session=True, preexec_fn=lambda: signal.signal(signal.SIGINT, signal.SIG_DFL))
        while aimed is not None and p.poll() is None and not any(os.path.exists(f"{tmp}/{d}/{aimed}") for d in os.listdir(tmp)): time.sleep(0.0005)
        time.sleep(wait); early = p.poll() is None
        try: os.killpg(p.pid, sig) if sig == signal.SIGINT else p.send_signal(sig)  # Ctrl-C reaches every program of the terminal
        except ProcessLookupError: pass
        return early, p.wait(30)
    for shell in [x for x in ("/bin/sh", "/bin/dash") if os.path.exists(x)]:
        t = time.time(); assert once(shell, 0, ["diff", s.main, s.main, s.rec], 0)[1] == 0; whole = time.time() - t
        for k in range(122):
            sig, args, aimed = (signal.SIGINT, signal.SIGTERM)[k % 2], ["diff", s.main, s.main, s.rec], "sorted" if k >= 20 else None
            early, code = once(shell, sig, args, 0, "", PATH=bin + ":" + env["PATH"]) if k >= 120 else once(shell, sig, args, rnd.random() * (0.05 if aimed else whole), aimed); ended += early
            left = os.listdir(tmp); bad += [(shell, k, code, left)] if left else []; [shutil.rmtree(tmp + "/" + d, ignore_errors=True) for d in left]
            assert code in (0, 130, 143, -2, -15), code
    assert not bad, f"{len(bad)} left something: {bad[:3]}"; assert ended > 100, ended
    def running():  # programs of this case; without ps where there is /proc
        if not os.path.isdir("/proc/self"): return [l for l in subprocess.run(["ps", "-axo", "command"], capture_output=True, text=True).stdout.split("\n") if s.w in l]
        out = []
        for p in os.listdir("/proc"):
            try: c = open(f"/proc/{p}/cmdline", "rb").read().decode(errors="replace") if p.isdigit() else ""
            except OSError: continue
            out += [c] if s.w in c else []
        return out
    end = time.time() + 20
    while running() and time.time() < end: time.sleep(0.2)
    assert not running(), running()

ALL = [near, cuts, interrupted, hashes, rows, killed, tests, secrets, passwords, bodies, files, limit, window, folder, endless, later, everys, exported, itself, pauses, pruned, places, open_stream, kept, forms, holes, two, overtaken, outrun, live, first_env, asked, chain, nested, shapes, letters, ends, more, bounded, unread, unlisted, memory, unwritten, filling, crowded, hashed, refused]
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
