"""fetch: a request to another service. While a route waits in it, other requests run; it is allowed only
before the first change to a table; a network error or a timeout is a fail that try catches; any status
is a result. A route that hashes a password also gives up the lock, and runs once more if others wrote
meanwhile, so a check before the hash still holds. Run with the race detector too.

    python3 tests/web/test_fetch.py path/to/zepto
"""
import json, os, subprocess, sys, threading, time
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import parse_qs, urlparse
from hunt_lib import Checks, args, build, log_text, races, start

PROGRAM = r'''
table Note { text: str }
table User { name: str, password: str }

fn up(path: str) -> str { return f"http://127.0.0.1:{env("UPSTREAM")!}{path}" }

route GET "/slow" (secs: float) -> str {
    let r = fetch(up(f"/sleep?secs={secs}"))
    return f"{r.status} {r.body}"
}

route POST "/slow-then-add" (secs: float) -> 201 {str: int} {
    let r = fetch(up(f"/sleep?secs={secs}"))
    return {"id": Note.add(text=r.body).id}
}

route POST "/notes" (text: str = body) -> 201 {str: int} {
    return {"id": Note.add(text=text).id}
}

route GET "/notes/count" () -> int { return len(Note) }

route POST "/add-then-fetch" () -> str {
    Note.add(text="must be undone")
    return fetch(up("/sleep?secs=0")).body
}

fn helper() -> str { return fetch(up("/sleep?secs=0")).body }

route POST "/add-then-helper" () -> str {
    Note.add(text="must be undone too")
    return helper()
}

table Chat {
    log: [str] = []
    seen: int = 0
}

route POST "/chats" () -> 201 int { return Chat.add().id }

route POST "/chats/{id}/ask" (id: int) -> [str] {
    let chat = Chat.get(id)!
    chat.log.append(fetch(up("/sleep?secs=0.7")).body)
    return chat.log
}

route POST "/chats/{id}/see" (id: int) -> int {
    let chat = Chat.get(id)!
    chat.seen += 1
    chat.log.append("seen")
    return chat.seen
}

route POST "/timeout" () -> str {
    try {
        return fetch(up("/sleep?secs=3"), timeout=0.3).body
    } catch e {
        return f"caught: {e}"
    }
}

route GET "/bad-address" (url: str) -> str {
    try {
        return fetch(url).body
    } catch e {
        return f"caught: {e}"
    }
}

route GET "/status/{n}" (n: int) -> {str: str} {
    let r = fetch(up(f"/status/{n}"))
    return {"status": str(r.status), "body": r.body, "type": r.type, "x": r.headers.get("X-Upstream", "?")}
}

route POST "/echo" (how: str) -> str {
    if how == "json" {
        return fetch(up("/echo"), method="POST", body=to_json({"a": 1})).body
    }
    if how == "text" {
        return fetch(up("/echo"), method="PUT", body="hi", headers={"content-type": "text/plain", "X-Key": "k1"}).body
    }
    return fetch(up("/echo?q=1"), "DELETE").body
}

route POST "/register" (name: str = body, password: str = body) -> 201 str {
    if User.find(name=name) != none { fail(409, "this name is taken") }
    User.add(name=name, password=hash_password(password))
    return "ok"
}

route GET "/users/count" (name: str) -> int { return len(User.all(name=name)) }

route POST "/signup" (name: str = body) -> 201 str {
    User.add(name=name, password=hash_password("password1"))
    return "ok"
}

route GET "/signup/stats" () -> {str: int} { return {"users": len(User)} }

let busy = false
let attempts: {str: int} = {}

route POST "/busy" (name: str = body) -> str {
    if busy { fail(409, "busy") }
    busy = true
    attempts[name] = attempts.get(name, 0) + 1
    let h = hash_password("password1")
    busy = false
    return str(attempts[name])
}

route POST "/salts" () -> int {
    return len(set([hash_password("welcome1") for _ in range(5)]))
}

route POST "/pay-then-hash" () -> str {
    let r = fetch(up("/count"), method="POST", body="{}")
    User.add(name="payer" + r.body, password=hash_password("password1"))
    return r.body
}

route POST "/bad-status" (n: int) -> Response {
    Note.add(text="bad status")
    return Response("x", status=n)
}

route POST "/hours" (hours: int = body) -> int { return hours }

route GET "/redirect" () -> str {
    let r = fetch(up("/moved"), method="POST", body="{}")
    return f"{r.status} {r.headers.get("Location", "")}"
}

route GET "/health" () -> str { return "ok" }

fn main() {
    serve(port=int(args()[0]), data=args()[1])
}
'''


LOCK, COUNT = threading.Lock(), [0]


# A default value of a field that changes a global: every route of such a program neither runs twice nor
# reads alongside others (readOnly and mayRepeat look at all defaults).
TICKETS = r'''
table Note { text: str }

let tickets = 0

fn next_no() -> int {
    tickets += 1
    return tickets
}

struct Ticket { no: int = next_no(), who: str = "" }

route POST "/ticket" (password: str = body) -> int {
    let t = Ticket(who="x")
    let h = hash_password(password)
    Note.add(text=str(t.no))
    return t.no
}

route POST "/ticket-body" (body: Ticket) -> int {
    let h = hash_password("password1")
    Note.add(text=str(body.no))
    return body.no
}

route GET "/t" () -> int { return Ticket().no }

route POST "/notes" () -> 201 str {
    Note.add(text="busy")
    return "ok"
}

route GET "/health" () -> str { return "ok" }

fn main() {
    serve(port=int(args()[0]), data=args()[1])
}
'''


def tickets(c, s, tag):
    start = int(s.get("/t").text)
    stop = [False]
    def writer():
        while not stop[0]:
            s.post("/notes")
    W = threading.Thread(target=writer, daemon=True)
    W.start()
    seq = [int(s.post("/ticket", json={"password": "password1"}, timeout=120).text) for _ in range(4)]
    seq += [int(s.post("/ticket-body", json={"who": "y"}, timeout=120).text) for _ in range(2)]
    stop[0] = True
    W.join()
    c(seq == list(range(start + 1, start + 7)), "a default that counts runs once per request" + tag, (start, seq))
    got = s.parallel([lambda: int(s.get("/t").text) for _ in range(20)])
    c(sorted(got) == list(range(start + 7, start + 27)), "a GET whose default changes a global runs alone" + tag, sorted(got))


# Every place of the language with a default value, each alone in a program: a default that changes a
# global makes both routes neither repeat nor read alongside others.
DEFAULTS = {
    "field of a struct": ("struct D { no: int = next_no() }", "D().no"),
    "field of an enum variant": ("enum D {\n    Numbered(no: int = next_no())\n    Plain\n}\n\nfn no_of(d: D) -> int {\n    return match d {\n        Numbered(n) => n\n        Plain => 0\n    }\n}", "no_of(Numbered())"),
    "parameter of a function": ("fn g(n: int = next_no()) -> int { return n }", "g()"),
    "parameter of a method": ("struct D {\n    x: int\n    fn m(self, n: int = next_no()) -> int { return n }\n}", "D(1).m()"),
    "field of a partial body": ("struct D { no: int = next_no(), x: int = 0 }", "PARTIAL"),
}


def defaults_program(decl, use):
    write, read = f"let n = {use}", f"return {use}"
    params = ""
    if use == "PARTIAL":
        write, read, params = "let n = 1", "return 1", "body: partial D"
    return f"""table Note {{ text: str }}

let counter = 0

fn next_no() -> int {{
    counter += 1
    return counter
}}

{decl}

route POST "/w" ({params}) -> int {{
    {write}
    let h = hash_password("password1")
    Note.add(text="x")
    return 1
}}

route GET "/r" ({params}) -> int {{
    {read}
}}

route GET "/q" (limit: int = next_no()) -> int {{ return limit }}

fn main() {{
    serve(port=8000, data="d")
}}
"""


def defaults(c, zepto):
    import re, tempfile
    for what, (decl, use) in DEFAULTS.items():
        with tempfile.TemporaryDirectory() as d:
            p = os.path.join(d, "p.zepto")
            open(p, "w").write(defaults_program(decl, use))
            r = subprocess.run([zepto, "emit", p], capture_output=True, text=True, timeout=300)
            flags = re.findall(r'splitPath\("(/\w)"\), run: bind_\d+, reads: (\w+), repeat: (\w+)\}', r.stdout)
            c(r.returncode == 0 and flags == [("/w", "false", "false"), ("/r", "false", "false"), ("/q", "false", "false")],
              f"a {what} that changes a global: no repeat, no reading alongside", (r.stderr[-300:], flags))


ENUM = defaults_program(*DEFAULTS["field of an enum variant"])


def enum(c, s, tag):
    start_n = s.get("/r").text
    stop = [False]
    def writer():
        while not stop[0]:
            s.get("/health")
            s.post("/w", timeout=120)
    W = threading.Thread(target=writer, daemon=True)
    W.start()
    seq = [int(s.get("/r", timeout=120).text) for _ in range(4)]
    stop[0] = True
    W.join()
    c(all(b - a >= 1 for a, b in zip(seq, seq[1:])) and int(start_n) >= 1, "the enum default runs alone" + tag, seq)
    got = s.parallel([lambda: int(s.get("/r").text) for _ in range(20)])
    c(len(set(got)) == 20, "a GET whose enum default changes a global runs alone" + tag, sorted(got))


class Upstream(BaseHTTPRequestHandler):
    def log_message(self, *a): pass

    def answer(self, status, body, kind="text/plain"):
        b = body.encode()
        self.send_response(status)
        self.send_header("Content-Type", kind)
        self.send_header("X-Upstream", "yes")
        self.send_header("Content-Length", str(len(b)))
        self.end_headers()
        try:
            self.wfile.write(b)
        except BrokenPipeError:   # the route stopped waiting (the timeout test)
            pass

    def any(self):
        u = urlparse(self.path)
        n = int(self.headers.get("Content-Length") or 0)
        body = self.rfile.read(n).decode() if n else ""
        if u.path == "/sleep":
            time.sleep(float(parse_qs(u.query)["secs"][0]))
            return self.answer(200, "slept")
        if u.path == "/moved":
            self.send_response(307); self.send_header("Location", "http://example.invalid/"); self.send_header("Content-Length", "0"); self.end_headers()
            return
        if u.path == "/count":
            with LOCK:
                COUNT[0] += 1
            return self.answer(200, str(COUNT[0]))
        if u.path.startswith("/status/"):
            return self.answer(int(u.path.split("/")[2]), "from upstream", "application/json")
        if u.path == "/echo":
            h = {k.lower(): v for k, v in self.headers.items()}
            return self.answer(200, json.dumps({"method": self.command, "path": self.path, "body": body,
                                                "type": h.get("content-type", ""), "key": h.get("x-key", "")}))
        self.answer(404, "no")

    do_GET = do_POST = do_PUT = do_DELETE = any


def main():
    zepto, opts = args()
    global IN_GO  # the published compiler loses a change of a row that is made while a value for the same row is calculated
    IN_GO = subprocess.run([zepto, "version"], capture_output=True, text=True).stdout.strip() == "Zepto 0.2.6"
    up = ThreadingHTTPServer(("127.0.0.1", 0), Upstream)
    threading.Thread(target=up.serve_forever, daemon=True).start()
    os.environ["UPSTREAM"] = str(up.server_address[1])
    c = Checks("test_fetch")
    for race in (False, True):
        s = start(build(zepto, PROGRAM, race=race))
        try:
            check(c, s, race)
        finally:
            if race:
                c(races(s) == 0, "the race detector finds nothing", log_text(s)[-2000:])
            s.close()
        s = start(build(zepto, TICKETS, race=race))
        try:
            tickets(c, s, " (race detector)" if race else "")
        finally:
            if race:
                c(races(s) == 0, "the race detector finds nothing (tickets)", log_text(s)[-2000:])
            s.close()
        s = start(build(zepto, ENUM.replace('serve(port=8000, data="d")', "serve(port=int(args()[0]), data=args()[1])")
                        .replace('route GET "/q"', 'route GET "/health" () -> str { return "ok" }\n\nroute GET "/q"'), race=race))
        try:
            enum(c, s, " (race detector)" if race else "")
        finally:
            if race:
                c(races(s) == 0, "the race detector finds nothing (enum)", log_text(s)[-2000:])
            s.close()
    defaults(c, os.path.abspath(zepto))
    up.shutdown()
    c.done()


def timed(f):
    t = time.time()
    r = f()
    return r, time.time() - t


def check(c, s, race):
    tag = " (race detector)" if race else ""
    # other requests run while a route waits in fetch, also ones that change tables
    out = {}
    slow = threading.Thread(target=lambda: out.update(a=s.get("/slow?secs=2", timeout=10)))
    slow2 = threading.Thread(target=lambda: out.update(b=s.post("/slow-then-add?secs=2", timeout=10)))
    slow.start(); slow2.start()
    time.sleep(0.3)
    r, t = timed(lambda: s.post("/notes", json={"text": "while waiting"}))
    c(r.status == 201 and t < 1.0, "a change runs while two routes wait in fetch" + tag, (r.status, round(t, 2)))
    r, t = timed(lambda: s.get("/health"))
    c(r.status == 200 and t < 1.0, "a read runs while two routes wait in fetch" + tag, round(t, 2))
    slow.join(); slow2.join()
    c(out["a"].status == 200 and out["a"].text == "200 slept", "the slow fetch gives the answer" + tag, (out["a"].status, out["a"].text))
    c(out["b"].status == 201, "a change after fetch is stored" + tag, out["b"].status)
    c(s.get("/notes/count").text == "2", "both notes are stored" + tag, s.get("/notes/count").text)

    # the row whose list gets the answer is changed by somebody else while the route waits for it
    s.post("/chats")
    ask = threading.Thread(target=lambda: out.update(ask=s.post("/chats/1/ask", timeout=10)))
    ask.start()
    time.sleep(0.3)
    r = s.post("/chats/1/see")
    ask.join()
    if IN_GO: print("  left out, only for the compiler in Zepto: an answer goes into the list that the row has by then")
    else: c(r.text == "1" and out["ask"].json() == ["seen", "slept"], "an answer goes into the list that the row has by then", (r.text, out["ask"].text))

    # fetch after a change: a runtime error, and the change is undone
    for path in ("/add-then-fetch", "/add-then-helper"):
        r = s.post(path)
        c(r.status == 500, f"{path}: fetch after a change is an error" + tag, (r.status, r.text))
    c(s.get("/notes/count").text == "2", "the changes before the fetch are undone" + tag, s.get("/notes/count").text)
    c("fetch must come before the first change to a table" in log_text(s), "the log says to fetch first" + tag)

    # a timeout and a bad address are fails that try catches
    r, t = timed(lambda: s.post("/timeout"))
    c(r.text.startswith("caught: fetch http://127.0.0.1:") and "no answer within 0.3 seconds" in r.text and t < 2,
      "a timeout is caught" + tag, (r.text, round(t, 2)))
    for bad in ("ftp://x.test/", "nonsense", "http://127.0.0.1:1/"):
        r = s.get("/bad-address?url=" + bad)
        c(r.status == 200 and r.text.startswith(f"caught: fetch {bad}: "), f"a bad address {bad} is caught" + tag, r.text)

    # any status is a result
    for n in (200, 201, 404, 500):
        r = s.get(f"/status/{n}")
        want = {"status": str(n), "body": "from upstream", "type": "application/json", "x": "yes"}
        c(r.status == 200 and r.json() == want, f"status {n} of the other service is a result" + tag, r.text)

    # what is sent
    e = json.loads(s.post("/echo?how=json").text)
    c(e == {"method": "POST", "path": "/echo", "body": '{"a": 1}', "type": "application/json", "key": ""},
      "a body is sent as JSON" + tag, e)
    e = json.loads(s.post("/echo?how=text").text)
    c(e["method"] == "PUT" and e["body"] == "hi" and e["type"] == "text/plain" and e["key"] == "k1",
      "headers are sent, a Content-Type of the program wins" + tag, e)
    e = json.loads(s.post("/echo?how=delete").text)
    c(e["method"] == "DELETE" and e["path"] == "/echo?q=1" and e["type"] == "", "a method as second argument" + tag, e)

    # a check before hash_password holds although the lock is given up while it hashes
    name = "same" + tag.strip(" ()").replace(" ", "")
    got = s.parallel([lambda: s.post("/register", json={"name": name, "password": "password1"}, timeout=60).status for _ in range(12)])
    c(sorted(got) == [201] + [409] * 11, "of 12 registrations of one name one succeeds" + tag, sorted(got))
    c(s.get(f"/users/count?name={name}").text == "1", "one user is stored" + tag, s.get(f"/users/count?name={name}").text)

    # a route that hashes while others write: all succeed, a check before the hash holds (above), no
    # one starves; a route that touches more than tables hashes under the lock and runs once
    start_users, start_count = s.get("/signup/stats").json()["users"], COUNT[0]
    stop = time.time() + 1e9
    def writer():
        while time.time() < stop:
            s.post("/notes", json={"text": "busy"})
    W = [threading.Thread(target=writer, daemon=True) for _ in range(4)]
    [w.start() for w in W]
    n = 24
    took = []
    def signup(i):
        r, t = timed(lambda: s.post("/signup", json={"name": f"su{i}{tag}"}, timeout=60))
        took.append(t)
        return r.status
    got = s.parallel([lambda i=i: signup(i) for i in range(n)])
    users = s.get("/signup/stats").json()["users"] - start_users
    busy = s.parallel([lambda i=i: s.post("/busy", json={"name": f"b{i}"}, timeout=120).text for i in range(8)])
    pays = s.parallel([lambda: s.post("/pay-then-hash", timeout=120).status for _ in range(6)])
    stop = 0
    [w.join() for w in W]
    c(got == [201] * n and users == n, "every signup succeeds while others write" + tag, (got, users))
    if not race:   # the race detector is too slow under load to time anything
        c(max(took) < 10, "no signup starves while others write", round(max(took), 2))
    c(busy == ["1"] * 8, "a route that changes a global hashes under the lock: no 409, each counted once" + tag, busy)
    c(pays == [200] * 6 and COUNT[0] - start_count == 6, "a fetch before a hash is sent once per request" + tag, (pays, COUNT[0] - start_count))
    r = s.post("/salts", timeout=120)
    c(r.text == "5", "five hashes of one password in a route have five salts" + tag, (r.status, r.text))

    r = s.get("/redirect")
    c(r.text == "307 http://example.invalid/", "fetch does not follow a redirect: the 3xx is the answer" + tag, r.text)

    # a status that HTTP has not is a 500, and the route changes nothing
    before = s.get("/notes/count").text
    for n in (0, 99, 100, 999):
        r = s.post(f"/bad-status?n={n}")
        c(r.status == 500, f"Response(status={n}) is a 500" + tag, r.status)
    c(s.get("/notes/count").text == before, "and its change is undone" + tag, s.get("/notes/count").text)

    # a whole number that is too large says so
    r = s.post("/hours", json={"hours": 2 ** 60})
    c(r.status == 400 and r.json().get("error") == "hours is too large: whole numbers in requests must be between -2^53 and 2^53",
      "a too large number says so" + tag, r.text)

    # 405 names the allowed methods
    r = s.request("DELETE", "/notes")
    c(r.status == 405 and r.headers.get("allow") == "POST", "405 has Allow" + tag, (r.status, r.headers.get("allow")))
    r = s.request("PUT", "/health")
    c(r.status == 405 and r.headers.get("allow") == "GET, HEAD", "405 of a GET route allows HEAD too" + tag, r.headers.get("allow"))


main()
