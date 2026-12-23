"""Texts that grow give their buffers from one owner to the next (native/rt/strings.c, cat_put). A buffer in the memory of a request
must be forgotten when the request ends: another text may lie there then. Pages of the program grow from request to request beside
others that end with their request, and some requests wait in the middle of a text."""
import http.client, json, random, sys, threading, urllib.parse
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from hunt_lib import Checks, build
from webtest import Server

SRC = """
table Row { n: int }
let page = ""
let pages: {str: str} = {}
route GET "/health" () -> str { return "ok" }
fn more(s: str, name: str, n: int) -> str {
    for i in range(n) {
        s += name
        s += ","
    }
    return s
}
route GET "/build" (name: str, n: int) -> str {
    let s = "x" * 256
    for i in range(n) { s = more(s, name, 5) }
    return s
}
route GET "/plus" (name: str, n: int) -> str {
    let s = "y" * 256
    for i in range(n) { s = s + name }
    return s
}
route POST "/page" (name: str) -> int {
    Row.add(n=1)
    page = more(page, name, 3)
    pages[name] = more(pages.get(name, ""), name, 20)
    return len(page)
}
route GET "/page" () -> str { return page }
route GET "/pages" () -> {str: str} { return pages }
route GET "/wait" (name: str) -> Events {
    let s = "z" * 256
    for i in range(4) {
        s = more(s, name, 9)
        sleep(0.004)
    }
    send(s)
}
# The memory of every request fills from its beginning: after way=0 has left a buffer there, one of the pads puts a text b of the same
# length on the same place, and what lies behind it must stay as it is when b + x is made.
route GET "/same" (way: int, pad: int) -> str {
    let first = "p" * (if way == 0 { 90 } else { pad })
    let a = "a" * 300
    if way == 0 { return str(len(a + "0123456789") + len(first)) }
    let b = "b" * 310
    let c = "c" * 300
    let d = b + "DDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDDD"
    return f"{first}|{c}|{d}"
}
fn main() { serve(port=int(args()[0]), data=args()[1]) }
"""
c = Checks("14_growing_texts")
s = Server([build(sys.argv[1], SRC)]).start()
wrong, sent = [], [[] for _ in range(8)]


def client(k):
    r = random.Random(k)
    h = http.client.HTTPConnection("127.0.0.1", s.port, timeout=10)
    for i in range(240):
        name, n = f"{k}{chr(97 + r.randrange(26))}" * r.randrange(1, 9), r.choice([1, 2, 7, 30, 90])
        what = r.choice(["build", "build", "plus", "page", "wait"] if i % 20 == 0 else ["build", "build", "plus", "page"])
        h.request("POST" if what == "page" else "GET", f"/{what}?" + urllib.parse.urlencode({"name": name, "n": n} if what in ("build", "plus") else {"name": name}))
        a = h.getresponse().read().decode()
        want = {"build": "x" * 256 + (name + ",") * 5 * n, "plus": "y" * 256 + name * n, "wait": "data: " + "z" * 256 + (name + ",") * 36 + "\n\n"}
        if what == "page": sent[k].append(name)
        elif a != want[what]: wrong.append((what, name, n, len(a), a[-60:]))


for pad in range(10, 99):
    s.get("/same?way=0&pad=10")
    a = s.get(f"/same?way=1&pad={pad}").text
    if a != "p" * pad + "|" + "c" * 300 + "|" + "b" * 310 + "D" * 40: wrong.append(("same", pad, len(a), a[pad:pad + 40]))
c(not wrong, "a buffer of a request that ended is not used again", wrong[:3])
ts = [threading.Thread(target=client, args=(k,)) for k in range(8)]
[t.start() for t in ts]
[t.join() for t in ts]
c(not wrong, "every text is that of its request", wrong[:3])
names = [x for one in sent for x in one]
page = s.get("/page").text
parts = page.split(",")[:-1]
c(sorted(parts) == sorted(names * 3) and all(parts[i] == parts[i + 1] == parts[i + 2] for i in range(0, len(parts), 3)), "the page of the program has every name three times", len(parts))
pages = s.get("/pages").json()
c(pages == {n: (n + ",") * 20 * names.count(n) for n in names}, "so have the pages by name", len(pages))
if c.failed: print(s.output()[-600:])
s.close()
c.done()
