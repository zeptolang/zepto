"""Route parameters that functions compute from the parameters to their left, over HTTP: the order of the
answers 401, 404, 403, 400 and 413, parallel reads, password hashes and fetch in such functions; also
with the race detector.

    python3 tests/web/test_params.py path/to/zepto
"""
import http.server, re, subprocess, threading, time
from hunt_lib import Checks, args, build, log_text, races, start

PROGRAM = r'''
table User { name: str unique, password: str }
table Poll { owner_id: int, title: str, n: int = 0, m: int = 0 }

struct Login { name: str(3..20), password: str(8..100) }
struct Changes { title: str(1..20) }

let visits = 0

fn auth(req: Request) -> User { return User.find(name=req.bearer()) ?? fail(401, "log in first") }

fn own_poll(me: User, id: int) -> Poll {
    let p = Poll.get(id) ?? fail(404, "no such poll")
    if p.owner_id != me.id { fail(403, "this is not your poll") }
    return p
}

fn counted_poll(me: User, id: int) -> Poll {
    let p = own_poll(me, id)
    p.n += 1
    return p
}

fn visit(id: int) -> int {
    visits += id
    return visits
}

fn new_user(body: Login) -> User {
    if User.find(name=body.name) != none { fail(409, "taken") }
    return User.add(name=body.name, password=hash_password(body.password))
}

fn known_user(body: Login) -> User {
    let u = User.find(name=body.name)
    if u == none or not check_password(body.password, u.password) { fail(401, "wrong") }
    return u
}

fn asked(me: User, port: int) -> str { return fetch(f"http://127.0.0.1:{port}/").body }

route POST "/register" (body: Login, me: User = new_user) -> 201 int { return me.id }

route POST "/login" (body: Login, me: User = known_user) -> str { return me.name }

route POST "/polls" (me: User = auth, title: str = body) -> 201 int { return Poll.add(owner_id=me.id, title=title).id }

route GET "/polls/{id}" (me: User = auth, poll: Poll = own_poll) -> Poll { return poll }

route PATCH "/polls/{id}" (me: User = auth, poll: Poll = own_poll, body: partial Changes) -> Poll {
    body.apply(poll)
    return poll
}

route POST "/polls/{id}/count" (me: User = auth, poll: Poll = counted_poll, fine: bool = true) -> int {
    poll.m += 1
    if not fine { fail(418, "undone") }
    return poll.n
}

route PUT "/polls/{id}/picture" (me: User = auth, poll: Poll = own_poll, picture: Upload) -> str { return picture.filename }

route GET "/visits/{id}" (n: int = visit) -> int { return n }

route GET "/asked/{port}" (me: User = auth, text: str = asked) -> str { return text }

route GET "/health" () -> str { return "ok" }

fn main() {
    serve(port=int(args()[0]), data=args()[1], max_body=1000)
}
'''


class Slow(http.server.BaseHTTPRequestHandler):
    """A service that answers after the test has let it go."""
    asked, go = threading.Event(), threading.Event()

    def do_GET(self):
        self.asked.set()
        self.go.wait(20)
        self.send_response(200)
        self.end_headers()
        self.wfile.write(b"slow")

    def log_message(self, *a):
        pass


def flags(zepto):
    """Which routes may run side by side, and which may run twice: from the generated code."""
    from pathlib import Path
    import tempfile
    with tempfile.TemporaryDirectory() as d:
        p = Path(d) / "p.zepto"
        p.write_text(PROGRAM)
        out = subprocess.run([zepto, "emit", str(p)], capture_output=True, text=True, check=True).stdout
    return {f"{m} {path}": (reads == "true", repeat == "true")
            for m, path, reads, repeat in re.findall(r'\{method: "([A-Z]+)", path: splitPath\("([^"]*)"\), run: bind_\d+, reads: (true|false), repeat: (true|false)\}', out)}


def check(c, s, tag):
    bearer = lambda name: {"Authorization": "Bearer " + name}
    ann, bob = bearer("ann"), bearer("bob")
    for name in ("ann", "bob"):
        c(s.post("/register", json={"name": name, "password": "password1"}, timeout=60).status == 201, "register" + tag)
    c(s.post("/polls", json={"title": "Tea"}, headers=ann).text == "1", "a poll" + tag)

    # the order of the answers, with everything wrong at once
    good, bad, broken, big = b'{"title": "x"}', b'{"title": ""}', b'{"title', b'{"title": "' + b"x" * 5000 + b'"}'
    for body in (good, bad, broken, b"\xff", big):
        for path, head, want in [("/polls/x", {}, 401), ("/polls/9", {}, 401), ("/polls/1", bearer("eve"), 401),
                                 ("/polls/x", bob, 404), ("/polls/9", bob, 404), ("/polls/9?a=%zz", bob, 404),
                                 ("/polls/1", bob, 403), ("/polls/1?a=%zz", bob, 403)]:
            r = s.request("PATCH", path, data=body, headers=head)
            c(r.status == want, f"PATCH {path} {body[:12]}: {want}" + tag, (r.status, r.text))
    for body, want in [(bad, 400), (broken, 400), (b"\xff", 400), (big, 413), (b'{"title": 5}', 400)]:
        r = s.request("PATCH", "/polls/1", data=body, headers=ann)
        c(r.status == want, f"PATCH by the owner {body[:12]}: {want}" + tag, (r.status, r.text))
        r = s.request("PUT", "/polls/1/picture", data=body, headers=bob)
        c(r.status == 403, "an upload is read after the functions to its left" + tag, (r.status, r.text))
    r = s.request("PUT", "/polls/1/picture", data=b"x", headers=ann)
    c(r.status == 400 and "multipart/form-data" in r.text, "then the upload is checked" + tag, r.text)
    c(s.request("PATCH", "/polls/1?a=%zz", data=good, headers=ann).status == 400, "a broken query string: 400 at the end" + tag)
    c(s.get("/polls/1", headers=ann).json()["title"] == "Tea", "nothing was changed" + tag)
    r = s.request("PATCH", "/polls/1", data=good, headers=ann)
    c(r.status == 200 and s.get("/polls/1", headers=ann).json()["title"] == "x", "the row itself is changed" + tag, r.text)

    # a change by the function and one by the route are stored or undone together, also side by side
    calls = [lambda i=i: s.post("/polls/1/count" + ("?fine=false" if i % 3 == 0 else ""), headers=ann).status if i % 2
             else s.get("/polls/1", headers=ann) for i in range(120)]
    got = s.parallel(calls)
    n = sum(1 for x in got if x == 200)
    reads = [x.json() for x in got if not isinstance(x, int)]
    c(all(x["n"] == x["m"] for x in reads) and len(reads) == 60, "a read sees all of a route or nothing" + tag, reads[:3])
    p = s.get("/polls/1", headers=ann).json()
    c(n == 40 and p["n"] == n and p["m"] == n, "each change counts once, failed ones not at all" + tag, (n, p))

    # (under the race detector a busy machine needs more than 10 seconds for the hashes)
    # a password hash in such a function gives up the lock, and the route runs again if others wrote meanwhile
    regs = [lambda i=i: s.post("/register", json={"name": f"user{i % 4}", "password": "password1"}, timeout=60).status for i in range(16)]
    got = s.parallel(regs + [lambda: s.post("/polls/1/count", headers=ann, timeout=60).status] * 8)
    c(got.count(201) == 4 and got.count(409) == 12 and got.count(200) == 8, "a name is taken once" + tag, got)
    got = s.parallel([lambda i=i: s.post("/login", json={"name": f"user{i % 4}", "password": "password" + str(i % 2)}, timeout=60) for i in range(8)])
    c([r.status for r in got] == [401, 200] * 4 and got[1].text == "user1", "log in" + tag, [r.status for r in got])

    # fetch in such a function lets other requests run
    Slow.asked.clear(), Slow.go.clear()
    h = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Slow)
    threading.Thread(target=h.serve_forever, daemon=True).start()
    c(s.get(f"/asked/{h.server_port}").status == 401 and not Slow.asked.is_set(), "no fetch without a login" + tag)
    out = []
    t = threading.Thread(target=lambda: out.append(s.get(f"/asked/{h.server_port}", headers=ann)))
    t.start()
    c(Slow.asked.wait(20), "fetch asks" + tag)
    c(s.post("/polls/1/count", headers=ann).status == 200, "others write while a function to the left waits in fetch" + tag)
    Slow.go.set()
    t.join()
    c(out and out[0].text == "slow", "then the route answers" + tag, out and out[0].text)
    h.shutdown()
    got = sorted(int(x.text) for x in s.parallel([lambda: s.get("/visits/1")] * 30))
    c(got == list(range(1, 31)), "a function that changes a global runs alone" + tag, got)


def main():
    zepto, _ = args()
    c = Checks("test_params")
    f = flags(zepto)
    for route, want in {"GET /polls/{id}": (True, True), "PATCH /polls/{id}": (False, True), "POST /polls/{id}/count": (False, True),
                        "GET /visits/{id}": (False, False), "GET /asked/{port}": (False, False), "POST /login": (False, True),
                        "POST /register": (False, True)}.items():
        c(f.get(route) == want, f"{route}: (only reads, may run twice) is {want}", f.get(route))
    for race in (False, True):
        tag = " (race detector)" if race else ""
        s = start(build(zepto, PROGRAM, race=race))
        try:
            check(c, s, tag)
        finally:
            if race:
                c(races(s) == 0, "the race detector finds nothing", log_text(s)[-2000:])
            s.close()
    c.done()


main()
