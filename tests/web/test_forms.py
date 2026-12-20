"""HTML forms, cookies and uploads over HTTP, as a browser sends them; also with the race detector.

    python3 tests/web/test_forms.py path/to/zepto
"""
import os, threading, uuid
from urllib.parse import urlencode
from hunt_lib import Checks, args, build, log_text, races, start

PROGRAM = r'''
table User { name: str unique, password: str }
table Session { hash: str unique, user_id: int }
table Photo { owner_id: int, title: str, type: str, size: int }

struct Login { name: str(3..20), password: str(8..100) }
struct Item { title: str(1..20), hours: int = 0, rate: float? = none, done: bool = false, tags: [str] = [], due: str(date)? = none }

fn me(req: Request) -> User {
    let s = Session.find(hash=sha256(req.cookie("session") ?? ""))
    if s == none { fail(401, "log in first") }
    return User.get(s.user_id)!
}

route POST "/register" (body: Login) -> 201 str {
    User.add(name=body.name, password=hash_password(body.password))
    return "ok"
}

route POST "/login" (body: Login) -> Response {
    let u = User.find(name=body.name)
    if u == none or not check_password(body.password, u.password) { fail(401, "wrong name or password") }
    let token = random_token()
    Session.add(hash=sha256(token), user_id=u.id)
    let r = redirect("/")
    r.set_cookie("session", token, max_age=3600)
    r.set_cookie("seen", "1")
    return r
}

route GET "/me" (me: User = me) -> str { return me.name }

route POST "/items" (body: Item) -> Item { return body }

route POST "/title" (title: str = body) -> str { return title }

route POST "/photos" (me: User = me, photo: Upload, title: str(1..80) = body) -> 201 {str: str} {
    let p = Photo.add(owner_id=me.id, title=title, type=photo.type, size=len(photo.data))
    write_file(f"{args()[1]}/photo{p.id}", photo.data)
    return {"id": str(p.id), "name": photo.filename, "type": photo.type}
}

route GET "/photos/{id}" (id: int) -> Response {
    let p = Photo.get(id) ?? fail(404, "no such photo")
    return Response(read_file(f"{args()[1]}/photo{p.id}"), type=p.type)
}

route POST "/maybe" (photo: Upload?, note: str) -> str {
    return if photo == none { "none " + note } else { photo.filename + " " + note }
}

route POST "/bad-cookie" (v: str) -> Response {
    let r = Response("x")
    r.set_cookie("a", v)
    return r
}

route GET "/health" () -> str { return "ok" }

fn main() {
    serve(port=int(args()[0]), data=args()[1], max_body=100000)
}
'''

FORM = {"Content-Type": "application/x-www-form-urlencoded"}


def multipart(fields, files):
    b = uuid.uuid4().hex
    out = b""
    for k, v in fields:
        out += f'--{b}\r\nContent-Disposition: form-data; name="{k}"\r\n\r\n{v}\r\n'.encode()
    for k, name, kind, data in files:
        out += f'--{b}\r\nContent-Disposition: form-data; name="{k}"; filename="{name}"\r\n'.encode()
        if kind:
            out += f"Content-Type: {kind}\r\n".encode()
        out += b"\r\n" + data + b"\r\n"
    return out + f"--{b}--\r\n".encode(), {"Content-Type": f"multipart/form-data; boundary={b}"}


def check(c, s, tag):
    form = lambda path, pairs, h=None: s.post(path, data=urlencode(pairs), headers={**FORM, **(h or {})})
    # forms into structs
    r = form("/items", [("title", "Tea ü"), ("hours", "3"), ("rate", ""), ("done", "on"), ("tags", "a"), ("tags", "b"), ("due", "2026-05-01")])
    c(r.status == 200 and r.json() == {"title": "Tea ü", "hours": 3, "rate": None, "done": True, "tags": ["a", "b"], "due": "2026-05-01"},
      "a form fills a struct" + tag, r.text)
    r = form("/items", [("title", "x"), ("tags", "one"), ("rate", "1.5"), ("unknown", "z")])
    c(r.json() == {"title": "x", "hours": 0, "rate": 1.5, "done": False, "tags": ["one"], "due": None}, "defaults, one value in a list" + tag, r.text)
    for pairs, err in [([("title", "x"), ("hours", "many")], "hours should be an int, but it is 'many'"),
                       ([("hours", "1")], "title is missing"),
                       ([("title", "")], "title must have 1 to 20 characters"),
                       ([("title", "x"), ("due", "tomorrow")], "due must be a date like 2026-05-01"),
                       ([("title", "x"), ("rate", "inf")], "rate should be a number, but it is 'inf'"),
                       ([("title", "x"), ("done", "maybe")], "done should be a bool, but it is 'maybe'")]:
        r = form("/items", pairs)
        c(r.status == 400 and r.json().get("error") == err, f"a bad form: {err}" + tag, r.text)
    r = s.post("/items", data=b"title=%FF", headers=FORM)
    c(r.status == 400, "a form that is not UTF-8 is refused" + tag, r.text)
    r = form("/title", [("title", "one field")])
    c(r.text == "one field", "a field of a form with = body" + tag, r.text)
    body, h = multipart([("title", "from multipart"), ("hours", "2")], [])
    r = s.post("/items", data=body, headers=h)
    c(r.status == 200 and r.json()["title"] == "from multipart" and r.json()["hours"] == 2, "a multipart form fills a struct" + tag, r.text)
    r = s.post("/items", json={"title": "json", "hours": 1})
    c(r.status == 200 and r.json()["hours"] == 1, "JSON still works" + tag, r.text)

    # cookies
    c(form("/register", [("name", "ann"), ("password", "password1")]).status == 201, "register with a form" + tag)
    def login(host):
        raw = s.raw(b"POST /login HTTP/1.1\r\nHost: " + host + b"\r\nContent-Type: application/x-www-form-urlencoded\r\n"
                    b"Content-Length: 27\r\nConnection: close\r\n\r\nname=ann&password=password1")
        return raw, [l.decode() for l in raw.split(b"\r\n") if l.lower().startswith(b"set-cookie:")]
    raw, lines = login(f"127.0.0.1:{s.port}".encode())
    sc = lines[0] if lines else ""
    c(raw.startswith(b"HTTP/1.1 302") and len(lines) == 2 and sc.startswith("Set-Cookie: session=") and "HttpOnly" in sc
      and "SameSite=Lax" in sc and "Max-Age=3600" in sc and lines[1].startswith("Set-Cookie: seen=1"), "login sets two cookies" + tag, lines)
    c(all(l.endswith("; Secure") for l in lines), "Secure also on plain http to 127.0.0.1" + tag, lines)
    token = sc.split("session=")[1].split(";")[0] if sc else ""
    _, other = login(b"shop.example")
    c(len(other) == 2 and all(l.endswith("; Secure") for l in other), "Secure for another host" + tag, other)
    r = s.get("/me", headers={"Cookie": f'theme=dark; bad cookie=1; session="{token}"'})
    c(r.status == 200 and r.text == "ann", "the session cookie is read back, also in quotes and next to a bad one" + tag, (r.status, r.text))
    c(s.get("/me").status == 401 and s.get("/me", headers={"Cookie": "session=nothing"}).status == 401, "no or a wrong cookie: 401" + tag)
    r = s.post("/bad-cookie?v=a%3Bb")
    c(r.status == 500 and "set-cookie" not in r.headers, "a value with ; is refused" + tag, r.status)
    c("set_cookie: the value of a may not hold" in log_text(s), "and the log says why" + tag)

    # uploads
    auth = {"Cookie": f"session={token}"}
    data = os.urandom(3000)
    body, h = multipart([("title", "cat")], [("photo", "../../etc/cat.png", "image/png", data)])
    r = s.post("/photos", data=body, headers={**h, **auth})
    c(r.status == 201 and r.json() == {"id": "1", "name": "cat.png", "type": "image/png"}, "a file is stored, its name without folders" + tag, r.text)
    got = s.get("/photos/1")
    c(got.body == data and got.headers.get("content-type") == "image/png", "the same bytes come back" + tag, len(got.body))
    body, h = multipart([("title", "x")], [("photo", "a.bin", "", b"\x00\xff")])
    r = s.post("/photos", data=body, headers={**h, **auth})
    c(r.status == 201 and r.json()["type"] == "application/octet-stream", "a file without a type" + tag, r.text)
    for (fields, files), err in [(([("title", "x"), ("photo", "text")], []), "photo must be a file"),
                                 (([("title", "x")], []), "photo is missing"),
                                 (([], [("photo", "a.png", "image/png", b"x")]), "title is missing")]:
        body, h = multipart(fields, files)
        r = s.post("/photos", data=body, headers={**h, **auth})
        c(r.status == 400 and r.json().get("error") == err, f"upload: {err}" + tag, r.text)
    r = s.post("/photos", json={"title": "x"}, headers=auth)
    c(r.status == 400 and r.json().get("error") == "photo must be sent as multipart/form-data", "upload as JSON" + tag, r.text)
    body, h = multipart([("title", "big")], [("photo", "big.png", "image/png", os.urandom(200000))])
    r = s.post("/photos", data=body, headers={**h, **auth})
    c(r.status == 413, "a file over max_body: 413" + tag, r.status)
    c(s.post("/maybe?note=n").text == "none n", "Upload? without a file" + tag)
    body, h = multipart([], [("photo", "", "application/octet-stream", b"")])
    r = s.post("/maybe?note=n", data=body, headers=h)
    c(r.text == "none n", "Upload? with a file field left empty, as a browser sends it" + tag, r.text)
    body, h = multipart([], [("photo", "a.txt", "text/plain", b"hi")])
    c(s.post("/maybe?note=n", data=body, headers=h).text == "a.txt n", "Upload? with a file" + tag)
    r = s.post("/maybe", data=body, headers=h)
    c(r.status == 400 and "a field of the form is read with `note: T = body`" in r.text, "a missing query parameter next to a file says how to read the form" + tag, r.text)

    # many at once
    def many(i):
        return form("/items", [("title", f"t{i}"), ("hours", str(i))]).json()["hours"]
    got = s.parallel([lambda i=i: many(i) for i in range(30)])
    c(got == list(range(30)), "30 forms at once" + tag, got)


def main():
    zepto, _ = args()
    c = Checks("test_forms")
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
