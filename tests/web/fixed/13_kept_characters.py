"""The runtime keeps the texts of characters of three and four bytes. They were made in the memory of the request that needed one first,
and other requests got them after it had ended: a list of the program lost its characters, and a route its variable while it waited."""
import http.client, json, random, sys, threading, urllib.parse
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from hunt_lib import Checks, build
from webtest import Server

SRC = """
table Row { n: int }
let kept: [str] = []
route GET "/health" () -> str { return "ok" }
route POST "/write" () -> str {
    Row.add(n=1)
    return "written"
}
route GET "/look" (name: str) -> [str] { return list(name) }
route GET "/loop" (name: str) -> int {
    let n = 0
    for c in name { n += len(c + "!") }
    return n
}
route POST "/keep" (name: str) -> str {
    Row.add(n=2)
    for c in list(name) { kept.append(c) }
    return name
}
route GET "/kept" (x: int) -> [str] {
    kept.append("-")
    return kept
}
route GET "/wait" (name: str) -> Events {
    let first = list(name)[0]
    sleep(0.05)
    send(first)
}
fn main() { serve(port=int(args()[0]), data=args()[1]) }
"""
CHARS = "日本語漢字仮名交文章€😀𝄞"
c = Checks("13_kept_characters")
s = Server([build(sys.argv[1], SRC)]).start()
wrong = []


def client(k, ways):
    r = random.Random(k)
    h = http.client.HTTPConnection("127.0.0.1", s.port, timeout=10)
    for i in range(150):
        name = "".join(r.choice(CHARS) for _ in range(4))
        m, path = ways[(k + i) % len(ways)]
        h.request(m, path + urllib.parse.urlencode({"name": name}))
        a = h.getresponse().read().decode()
        if path == "/wait?" and a != f"data: {name[0]}\n\n" or path == "/look?" and json.loads(a) != list(name): wrong.append((path, name, a))


write, look, keep = ("POST", "/write?"), ("GET", "/look?"), ("POST", "/keep?")
for ways in [write, look, keep], [write, look, ("GET", "/loop?"), ("GET", "/wait?")]:
    ts = [threading.Thread(target=client, args=(k, ways)) for k in range(12)]
    [t.start() for t in ts]
    [t.join() for t in ts]
c(not wrong, "every answer has the characters of its request", wrong[:3])
xs = s.get("/kept?x=1").json()
c(len(xs) == 2401 and all(len(x) == 1 and x in CHARS for x in xs[:-1]), "a list of the program keeps its characters", (len(xs), [x for x in xs[:-1] if x not in CHARS or not x][:5]))
if c.failed: print(s.output()[-600:])
s.close()
c.done()
