"""A service whose memory is full (ZEPTO_MEMORY) still answers those that only read, and refuses the others, again and again.

A route that finds no free page collects, and one that reads may go on once with the few pages that are free after that, and once
more each time that it has waited (gc.c, went_on; streams() below). One that stores may not, or many clients with small things
would leave nothing for the others: see brim().
And the limit is one: whatever clients store, the program has no more than the limit, the eighth of the server and a few pages
that errors needed (gc.c, left), every request gets an answer, and when the data is dropped everything works as before.

    python3 tests/web/test_full.py path/to/zepto [--binary]     --binary: the path is the service itself
"""
import http.client, os, random, re, signal, socket, threading, time
from hunt_lib import Checks, args, build, log_text, start

PROGRAM = r'''
table Row { text: str, n: int }
let kept: [str] = []
let small: [[str]] = []

route GET "/health" -> str { return "ok" }
route GET "/a/{x}" (x: str) -> str { return f"a-x {x}" }
route GET "/{y}/b" (y: str) -> str { return f"y-b {y}" }
route POST "/keep" (kb: int) -> int {
    let s = "k" * (kb * 1024)
    kept.append(s)
    return len(kept)
}
route POST "/small" (n: int) -> int {
    let l = [f"x{i}" for i in range(n)]
    small.append(l)
    return len(small)
}
route GET "/cache" (n: int) -> int {
    let l = [f"x{i}" for i in range(n)]
    small.append(l)
    return len(small)
}
route POST "/drop" -> int {
    kept.clear()
    small.clear()
    return 0
}
struct In { text: str }
route POST "/body" (body: In) -> int { return len(body.text) }
route GET "/big" (kb: int) -> str { return "b" * (kb * 1024) }
route POST "/heap" (n: int) -> int { return len([f"y{i}" for i in range(n)]) }
route POST "/rows" (text: str) -> Row { return Row.add(text=text, n=len(Row)) }
route GET "/live" (n: int) -> Events {
    for i in range(n) {
        let l = [f"e{j}" for j in range(500)]
        send(f"{i} {len(l)}")
        sleep(0.01)
    }
}
route GET "/list" -> [Row] { return sorted(Row, key=r => -r.n)[:20] }
route GET "/page" -> Html { return html"<ul>{[html"<li>{r.text} {r.n}</li>" for r in Row if r.n < 20]}</ul>" }

fn main() { serve(port=int(args()[0]), data=args()[1]) }
'''


def service(path):
    os.environ.update(ZEPTO_MEMORY="64M", ZEPTO_GC_STATS="1")
    try:
        return start(path)
    finally:
        del os.environ["ZEPTO_MEMORY"], os.environ["ZEPTO_GC_STATS"]


def full(c, path, steps):
    s = service(path)
    try:
        k = http.client.HTTPConnection("127.0.0.1", s.port, timeout=20)

        def ask(method, path):
            k.request(method, path)
            a = k.getresponse()
            a.read()
            return a.status
        for i in range(30): c(ask("POST", "/rows?text=row") == 200, "a row while there is room")
        for kb in steps:
            while ask("POST", f"/keep?kb={kb}") == 200: pass
        got = {p: [] for p in ("/rows?text=more", "/list", "/page", "/a/1")}
        for i in range(150):
            for p, all_ in got.items(): all_.append(ask("POST" if p[:2] == "/r" else "GET", p))
        c(got.pop("/rows?text=more").count(500) == 150, "the memory is not full", steps)
        # exactly at the limit one may fail: then the server opens the page that it did not find
        for p, all_ in got.items(): c(all_.count(200) >= 147, f"{p} with full memory, filled in steps of {steps} KB", f"{all_.count(200)} of 150")
    finally:
        s.close()


def limit(c, path):
    """A client stores all it can, of any size, for as long as it can."""
    s = service(path)
    try:
        lost = [0]
        k = [http.client.HTTPConnection("127.0.0.1", s.port, timeout=20)]

        def ask(method, path, fresh=False, body=None):
            if fresh: k[0].close()
            try:
                k[0].request(method, path, body, {"Content-Type": "application/json"} if body else {})
                a = k[0].getresponse()
                a.read()
                return a.status
            except (OSError, http.client.HTTPException):
                k[0].close()
                lost[0] += 1
                return 0
        pick = random.Random(5)
        for i in range(30): ask("POST", "/rows?text=row")
        for round_ in range(2):
            for kb in 12000, 1000, 100, 20:
                while ask("POST", f"/keep?kb={kb}") == 200: pass
            for i in range(9000): ask("POST", pick.choice(["/keep?kb=9", "/keep?kb=4", "/keep?kb=1", "/small?n=20", "/small?n=1", "/small?n=300"]))
            c(lost[0] == 0, "no connection is lost while a client stores all it can", lost[0])
            got = [ask("POST", "/body", body='{"text": "%s"}' % ("t" * pick.choice([1024, 30720]))) for i in range(600)]
            got += [ask("GET", "/big?kb=100", fresh=True) for i in range(100)]
            c(lost[0] == 0, "every request gets an answer while the memory is full", lost[0])
            got = [ask("GET", "/list", fresh=True) for i in range(100)]
            c(got.count(200) >= 95, "new clients can read with full memory", {x: got.count(x) for x in set(got)})
            got = [ask("POST", "/drop") for i in range(20)]
            c(200 in got, "the data can be dropped", got)
            got = [ask("POST", "/heap?n=20000") for i in range(20)] + [ask("GET", "/list") for i in range(100)]
            c(got.count(200) == 120, "all goes on when the data is dropped", {x: got.count(x) for x in set(got)})
        s.proc.send_signal(signal.SIGTERM)
        s.proc.wait(20)
        most = [int(n) for n in re.findall(r"(\d+) bytes of the system at most", log_text(s))]
        c(most and most[-1] < (72 + 6) << 20, "the limit of 64M, its eighth and one arena are the most", most)
    finally:
        s.close()


def brim(c, path):
    """Many clients store tiny things until each is refused: some room must be left for those that read."""
    s = service(path)
    try:
        def client(first, paths, times, got):
            k = http.client.HTTPConnection("127.0.0.1", s.port, timeout=30)
            for i in range(times):
                path = paths[(first + i) % len(paths)]
                body = '{"text": "%s"}' % ("t" * 30720) if path == "/body" else None
                try:
                    k.request("POST" if path[:2] in ("/s", "/b") and path[:4] != "/big" else "GET", path, body, {"Content-Type": "application/json"} if body else {})
                    a = k.getresponse()
                    a.read()
                    got.append((path, a.status))
                except (OSError, http.client.HTTPException):
                    k.close()
                    got.append((path, "lost"))

        def clients(paths, times):
            got = []
            ts = [threading.Thread(target=client, args=(i, paths, times, got)) for i in range(16)]
            [t.start() for t in ts]
            [t.join() for t in ts]
            return got
        for path in "/small?n=300", "/small?n=1":
            bad = 0
            while bad < 40:
                bad += sum(a != 200 for p, a in clients([path], 25))
        got = clients(["/big?kb=10", "/big?kb=100", "/list"], 60)
        good = sum(a == 200 for p, a in got)
        c(good >= len(got) * 0.98, "those that read find room when others have stored all they can", f"{good} of {len(got)}")
        got = clients(["/body"], 60)
        lost = sum(a == "lost" for p, a in got)
        c(lost == 0, "a body of 30 KB is answered when others have stored all they can", f"{lost} of {len(got)} lost")
    finally:
        s.close()


def streams(c, path):
    """Each event needs some pages: a stream that has begun goes on with full memory."""
    s = service(path)
    try:
        k = http.client.HTTPConnection("127.0.0.1", s.port, timeout=30)
        for kb in 12000, 1000, 100, 20, 9, 4:
            while True:
                k.request("POST", f"/keep?kb={kb}")
                a = k.getresponse()
                a.read()
                if a.status != 200: break
        got = []

        def stream():
            try:
                k = http.client.HTTPConnection("127.0.0.1", s.port, timeout=30)
                k.request("GET", "/live?n=100")
                got.append(k.getresponse().read().count(b"data:"))
            except (OSError, http.client.HTTPException) as e:
                got.append(repr(e)[:60])
        ts = [threading.Thread(target=stream) for i in range(8)]
        [t.start() for t in ts]
        [t.join() for t in ts]
        c(got == [100] * 8, "8 streams of 100 events with full memory", got)
    finally:
        s.close()


def unread(c, path):
    """Clients that ask for much and read nothing: an answer that is ready may go beyond the limit, but not all of them together."""
    s = service(path)
    try:
        ks = [socket.create_connection(("127.0.0.1", s.port), timeout=20) for i in range(150)]
        for k in ks: k.sendall(b"GET /big?kb=60 HTTP/1.1\r\nHost: a\r\n\r\n" * 40)
        time.sleep(3)
        for k in ks: k.close()
        k = http.client.HTTPConnection("127.0.0.1", s.port, timeout=20)
        k.request("GET", "/health")
        c(k.getresponse().status == 200, "the service goes on after clients that read nothing")
        k.close()
        s.proc.send_signal(signal.SIGTERM)
        s.proc.wait(20)
        most = [int(n) for n in re.findall(r"(\d+) bytes of the system at most", log_text(s))]
        c(most and most[-1] < (72 + 9) << 20, "answers that nobody reads: the limit of 64M, its eighth and two arenas are the most", most)
    finally:
        s.close()


def refused(c, path):
    """Routes for GET that store have filled the memory to the last page of the readers. The server has none for many bodies then, or
    even for a new connection, but every client is told so."""
    s = service(path)
    try:
        def ask(req):
            got = b""
            with socket.create_connection(("127.0.0.1", s.port), timeout=20) as k:
                try:
                    k.sendall(req)
                    while more := k.recv(65536): got += more
                except OSError:
                    pass
            return got[9:12].decode()
        def fill(what, times):
            while times > 0: times -= ask(f"{what} HTTP/1.1\r\nHost: a\r\nConnection: close\r\n\r\n".encode()) != "200"
        fill("POST /small?n=300", 3)
        fill("GET /cache?n=300", 3)
        body, got = b'{"text": "%s"}' % (b"t" * 30000), []
        for i in range(6): # where the memory is full to the last page depends on what came before
            fill("GET /cache?n=1", 30)
            got += [ask(b"POST /body HTTP/1.1\r\nHost: a\r\nContent-Type: application/json\r\nContent-Length: %d\r\n\r\n%s" % (len(body), body)) for i in range(500)]
        n = {a: got.count(a) for a in set(got)}
        c(set(n) <= {"200", "503"}, "a body with full memory: 200, or 503 as long as no route has begun, never nothing", n)
        c(ask(b"POST /drop HTTP/1.1\r\nHost: a\r\nConnection: close\r\n\r\n") in ("200", "503", "500"), "the service goes on")
    finally:
        s.close()


def behind(c, path):
    """A large answer behind one that the client has not taken yet: the room for both is made while the route can still fail. It
    was made after that, and without it the connection was closed: no answer, and no line in the log."""
    s = service(path)
    try:
        k = http.client.HTTPConnection("127.0.0.1", s.port, timeout=20)
        refused_ = 0
        while refused_ < 3:
            k.request("POST", "/small?n=300")
            a = k.getresponse()
            a.read()
            refused_ += a.status != 200
        k.close()
        all_ = []
        for i in range(6):
            got = b""
            with socket.socket() as k:
                k.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, 4096)
                k.settimeout(20)
                k.connect(("127.0.0.1", s.port))
                k.sendall(b"GET /big?kb=70 HTTP/1.1\r\nHost: a\r\n\r\nGET /big?kb=3000 HTTP/1.1\r\nHost: a\r\nConnection: close\r\n\r\n")
                try:
                    while more := k.recv(65536): got += more
                except OSError:
                    pass
            all_.append((re.findall(rb"HTTP/1.1 (\d+)", got), got.count(b"b" * 1024)))
        ok = [([b"200", b"200"], 3070), ([b"200", b"500"], 70)]
        c(all(a in ok for a in all_), "a large answer behind another one, with full memory: whole, or a 500, never nothing", all_)
    finally:
        s.close()


def main():
    path, opts = args()
    c = Checks("test_full")
    binary = path if opts.get("binary") else build(path, PROGRAM)
    for steps in (12000, 3000, 300), (12000, 3000, 300, 20), (3000, 100), (7000, 900): full(c, binary, steps)
    limit(c, binary)
    brim(c, binary)
    streams(c, binary)
    unread(c, binary)
    refused(c, binary)
    behind(c, binary)
    c.done()


main()
