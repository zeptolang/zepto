"""The loop of a service, its fast ways through a request, and that they answer as the slow ones do:
idle clients cost the others nothing; time limits hold while others are busy; the Date header is right; answers of all sizes,
with and without headers of the program; which route takes a path; what is refused in a head, at every place of eight bytes;
requests in a row behind an answer that waits (for the disk, a fetch, an Events route, a client that has not read a megabyte);
a client with many requests in a row does not keep the others waiting until all of them are done.

    python3 tests/web/test_loop.py path/to/zepto [--binary]     --binary: the path is the service itself
"""
import email.utils, os, resource, socket, struct, sys, threading, time
from pathlib import Path
from hunt_lib import Checks, args, build, start
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "security"))
from costs import cpu

PROGRAM = r'''
table Note { text: str }

route GET "/health" -> str { return "ok" }
route GET "/plain/{n}" (n: int) -> str { return "x" * n }
route GET "/more/{n}" (n: int, type: str = "text/plain; charset=utf-8") -> Response { return Response("x" * n, type=type, headers={"X-More": "1"}) }
route GET "/type" (type: str, status: int = 200) -> Response { return Response("a", status, type=type) }
route GET "/wait/{port}" (port: int) -> str { return fetch(f"http://127.0.0.1:{port}/", timeout=5.0).body }

route GET "/a/{x}" (x: str) -> str { return f"a-x {x}" }
route GET "/a/b" -> str { return "a-b" }
route GET "/{y}/b" (y: str) -> str { return f"y-b {y}" }
route GET "/{y}/{z}" (y: str, z: str) -> str { return f"y-z {y} {z}" }
route POST "/{y}/b" (y: str) -> str { return f"post y-b {y}" }
route DELETE "/a/{x}" (x: str) -> str { return f"delete {x}" }
route GET "/n/{y}/c/{z}" (y: str, z: str) -> str { return f"n-c {y} {z}" }
route GET "/n/m/{x}/d" (x: str) -> str { return f"n-m {x}" }
route GET "/{y}/q" (y: str) -> str { return f"y-q {y}" }
route GET "/p/{x}" (x: str) -> str { return f"p-x {x}" }

let served: [int] = []
route GET "/served" -> str { return f"{len(served)}" }
fn busy(n: int) -> str {
    let t = 0
    for i in range(n) { t = (t + i * i) % 1000003 }
    served.append(t)
    return f"served {len(served)}."
}
struct In { text: str }
route GET "/busy/{n}" (n: int) -> str { return busy(n) }
route POST "/busy/{n}" (n: int, store: bool = false) -> str {
    if store { Note.add(text="b") }
    return busy(n)
}
route POST "/busybody/{n}" (n: int, body: In) -> str { return busy(n) }

route POST "/note" -> str {
    Note.add(text="n")
    return "noted"
}
route POST "/note/{port}" (port: int) -> str {
    let got = fetch(f"http://127.0.0.1:{port}/", timeout=5.0).body
    Note.add(text=got)
    return got
}
route GET "/events" (n: int, store: bool = false) -> Events {
    for i in range(n) {
        sleep(0.02)
        if store { Note.add(text="e") }
        send(f"e{i}")
    }
}

fn main() { serve(port=int(args()[0]), data=args()[1]) }
'''


def dial(s):
    """A connection that ends with a reset: a Mac would keep the port of each for 30 seconds."""
    for i in range(200):
        k = socket.socket()
        k.setsockopt(socket.SOL_SOCKET, socket.SO_LINGER, struct.pack("ii", 1, 0))
        k.settimeout(20)
        try:
            k.connect(("127.0.0.1", s.port))
            return k
        except OSError:
            k.close()
            time.sleep(0.05)
    raise OSError("no connection")


def ask(k, data):
    """Sends data, reads one answer: status line and headers, and the body without the marks of its chunks."""
    k.sendall(data)
    got = b""
    while b"\r\n\r\n" not in got:
        more = k.recv(1 << 20)
        if not more:
            return got.decode("latin-1"), b""
        got += more
    head, _, body = got.partition(b"\r\n\r\n")
    low = head.lower()
    if b"transfer-encoding: chunked" in low:
        out = b""
        while True:
            while b"\r\n" not in body: body += k.recv(1 << 20)
            size, _, body = body.partition(b"\r\n")
            n = int(size, 16)
            while len(body) < n + 2: body += k.recv(1 << 20)
            assert body[n:n + 2] == b"\r\n", body[n:n + 9]
            if n == 0: return head.decode("latin-1"), out
            assert n <= 2048
            out, body = out + body[:n], body[n + 2:]
    n = int(low.partition(b"content-length: ")[2].split(b"\r\n")[0] or 0)
    while len(body) < n:
        body += k.recv(1 << 20)
    return head.decode("latin-1"), body


def late(wait=0.3, times=1):
    """The port of a server that answers after a while, and only so many requests."""
    l = socket.create_server(("127.0.0.1", 0))

    def serve():
        for _ in range(times):
            k = l.accept()[0]
            k.recv(4096)
            time.sleep(wait)
            k.sendall(b"HTTP/1.1 200 OK\r\nContent-Length: 6\r\nConnection: close\r\n\r\nwaited")
            k.close()
        l.close()
    threading.Thread(target=serve, daemon=True).start()
    return l.getsockname()[1]


def get(path, *headers, method="GET"):
    return "\r\n".join([f"{method} {path} HTTP/1.1", "Host: x", *headers, "", ""]).encode("latin-1")


def idle(c, s):
    n, idlers = 6000, 3000
    k = dial(s)

    def cost():
        before = cpu(s.proc.pid)
        for _ in range(n): ask(k, get("/health"))
        return cpu(s.proc.pid) - before
    cost()
    alone = min(cost(), cost())
    ks = [dial(s) for _ in range(idlers)]
    for x in ks: ask(x, get("/health"))
    beside = min(cost(), cost())
    c(beside < 2 * alone + 0.05, f"{n} requests beside {idlers} idle clients", f"{beside:.2f} s of CPU, {alone:.2f} s without them")
    c(all(ask(x, get("/health"))[1] == b"ok" for x in ks[::100]), "idle clients are still served")
    for x in ks: x.close()


def limits(c, s):
    """Half a head is closed after 10 s, also while another client is busy; who is idle stays; a closed connection lingers for half a second."""
    stop, dates = [], []

    def busy():
        k = dial(s)
        while not stop:
            head = ask(k, get("/health"))[0]
            dates.append(abs(email.utils.parsedate_to_datetime(head.split("Date: ")[1].split("\r\n")[0]).timestamp() - time.time()))
            time.sleep(0.002)
    t = threading.Thread(target=busy, daemon=True)
    t.start()
    quiet, half, drip, waits = dial(s), dial(s), dial(s), dial(s)
    ask(quiet, get("/health"))
    began = time.time()
    half.sendall(b"GET /health HTTP/1.1\r\nHost: x")
    drip.sendall(b"GET /health HTTP/1.1\r\nHost: x\r\nA: ")
    ends = {}
    for k in half, drip, waits: k.setblocking(False)
    while len(ends) < 3 and time.time() < began + 14:
        for name, k in ("half", half), ("drip", drip), ("silent", waits):
            if name in ends: continue
            try:
                if name == "drip": k.send(b"b")
                if k.recv(100) == b"": ends[name] = time.time() - began
            except BlockingIOError: pass
            except OSError: ends[name] = time.time() - began
        time.sleep(0.1)
    for name in "half", "drip", "silent":
        c(9.5 < ends.get(name, 99) < 12.6, f"a connection with {name} head ends after 10 s", ends.get(name))
    c(ask(quiet, get("/health"))[1] == b"ok", "an idle connection is open after 10 s")
    stop.append(1)
    t.join()
    c(max(dates) < 2.5, "the Date header is that of now", max(dates))
    # 431 closes the writing side and leaves the rest unread for half a second
    k = dial(s)
    try: k.sendall(b"GET / HTTP/1.1\r\nHost: x\r\n" + b"A: b\r\n" * 600 + b"\r\n")
    except OSError: pass
    got, t0 = b"", time.time()
    try:
        while (more := k.recv(4096)): got += more
    except OSError: pass
    c(got.startswith(b"HTTP/1.1 431") and time.time() - t0 < 3, "431, then the end", got[:60])


def answers(c, s):
    k = dial(s)
    for n in (0, 1, 15, 16, 255, 256, 2047, 2048, 2049, 2063, 2064, 2303, 2304, 4095, 4096, 4097, 6144, 65535, 65536, 65537, 70000, 300000):
        (h1, b1), (h2, b2) = ask(k, get(f"/plain/{n}")), ask(k, get(f"/more/{n}"))
        while h1.split("Date: ")[1][:29] != h2.split("Date: ")[1][:29]:  # a second has gone by between the two
            (h1, b1), (h2, b2) = ask(k, get(f"/plain/{n}")), ask(k, get(f"/more/{n}"))
        c(b1 == b2 == b"x" * n, f"a body of {n}", (len(b1), len(b2)))
        c(h1 == h2.replace("X-More: 1\r\n", ""), f"the headers of a body of {n}", (h1, h2))
        want = "Content-Length: " + str(n) if n <= 2048 else "Transfer-Encoding: chunked"
        c(h1.splitlines()[0] == "HTTP/1.1 200 OK" and h1.splitlines()[-1] == want, f"the last header of a body of {n}", h1)
    for kind, want in ("text/x", "text/x"), ("%20text/x", "text/x"), ("text/x%09", "text/x"), ("text/x%0D%0AEvil:%201", "text/x  Evil: 1"), ("a%0Ab", "a b"), ("%C3%A4", "Ã¤"):
        h = ask(k, get(f"/type?type={kind}"))[0]
        c(h.splitlines()[1] == "Content-Type: " + want and "\nEvil" not in h, f"the type {kind}", h)
    for status, text in (201, "Created"), (204, "No Content"), (404, "Not Found"), (299, "status code 299"), (599, "status code 599"):
        h = ask(k, get(f"/type?type=a&status={status}"))[0]
        c(h.startswith(f"HTTP/1.1 {status} {text}\r\n"), f"status {status}", h)
    # answers in a row, one behind a route that waits
    k.sendall(get("/plain/3") + get(f"/wait/{late()}") + get("/plain/5000") + get("/more/2") + get("/plain/1"))
    got = b""
    try:
        while got.count(b"HTTP/1.1 ") < 5 or not got.endswith(b"\r\n\r\nx"): got += k.recv(1 << 20)
    except OSError: pass
    parts = got.split(b"HTTP/1.1 200 OK")[1:]
    c([len(p) > 5000 for p in parts] == [0, 0, 1, 0, 0] and parts[1].endswith(b"waited") and parts[3].endswith(b"\r\n\r\nxx"), "five answers in their order", parts)


def paths(c, s):
    k = dial(s)
    for method, path, want in [
            ("GET", "/a/b", "a-b"), ("GET", "/a/c", "a-x c"), ("GET", "/c/b", "y-b c"), ("GET", "/p/q", "p-x q"), ("GET", "/c/q", "y-q c"), ("GET", "/c/d", "y-z c d"), ("GET", "/%61/b", "a-b"), ("GET", "/%61/%62", "a-b"),
            ("GET", "/a/%2Fb", "404"), ("GET", "/a/x%2Fb", "a-x x/b"), ("GET", "/a/..", "404"), ("GET", "/a/x%5Cy", "404"), ("GET", "/a/%FF", "404"), ("GET", "/a/%00", "404"), ("GET", "/a/", "404"), ("GET", "//b", "404"),
            ("GET", "/a/%C3%A4", "a-x ä"), ("GET", "/a/%", "400"), ("GET", "/a/%4", "400"), ("GET", "/a/b?x=1", "a-b"), ("GET", "/n/m/c/d", "n-m c"), ("GET", "/n/k/c/d", "n-c k d"), ("GET", "/n/m/c/e", "n-c m e"), ("GET", "/a", "404"),
            ("GET", "/a/b/c", "404"), ("GET", "/", "404"), ("POST", "/a/b", "post y-b a"), ("DELETE", "/a/b", "delete b"), ("DELETE", "/c/b", "405 GET, HEAD, POST"), ("PUT", "/a/b", "405 GET, HEAD, POST, DELETE"),
            ("PUT", "/n/m/c/d", "405 GET, HEAD"), ("get", "/a/b", "405 GET, HEAD, POST, DELETE"), ("HEAD", "/a/b", "200 a-b"), ("HEAD", "/health/x/y", "404 none")]:
        if method == "HEAD":  # its answer has the length of the body, but no body
            k.sendall(get(path, method=method))
            head = b""
            while b"\r\n\r\n" not in head: head += k.recv(4096)
            c(head.startswith(b"HTTP/1.1 " + want[:3].encode()) and head.endswith(b"\r\n\r\n"), f"{method} {path}", head)
            continue
        head, body = ask(k, get(path, method=method))
        status, allow = head.split(" ")[1], head.partition("Allow: ")[2].split("\r\n")[0]
        got = body.decode() if status == "200" else " ".join(filter(None, [status, allow]))
        c(got == want, f"{method} {path}", got)
        if status == "400":
            k = dial(s)


def heads(c, s):
    k = dial(s)
    for at in range(18):  # a name and a value are looked at eight bytes at a time
        fill, rest = "a" * at, "b" * (17 - at)
        for bad, status in ("\x01", "400"), ("\x7f", "400"), ("\x1f", "400"), ("\x00", "400"), ("\t", "200"), ("\x80", "200"), ("\xff", "200"), (" ", "200"), ("~", "200"):
            got = ask(k, get("/health", f"X: {fill}{bad}{rest}"))[0].split(" ")[1]
            c(got == status, f"{bad!r} at {at} of a value", got)
            if got != "200": k = dial(s)
        for bad, status in ("(", "400"), ("\x80", "400"), ("@", "400"), ("\t", "400"), (" ", "400"), ("/", "400"), ("_", "200"), ("~", "200"), ("|", "200"), ("^", "200"), ("'", "200"), ("7", "200"):
            got = ask(k, get("/health", f"{'A' * (at + 1)}{bad}{rest}: v"))[0].split(" ")[1]
            c(got == status, f"{bad!r} at {at + 1} of a name", got)
            if got != "200": k = dial(s)
        # the head may end at any place, and it may come in two pieces
        data = get("/health", "X: " + fill)
        for cut in range(1, len(data), 7):
            k.sendall(data[:cut])
            time.sleep(0.0005)
            got = ask(k, data[cut:])
            c(got[1] == b"ok", f"a head of {len(data)} in two pieces, cut at {cut}", got)
    for lines, status in ([": v"], "400"), (["no colon"], "400"), (["A: b", " c"], "200"), (["host: y"], "400"), (["HOST: y"], "400"), (["content-LENGTH: 0"], "200"), (["Content-Length: 0", "content-length: 1"], "400"), \
            (["EXPECT: 100-continue"], "200"), (["expect: x"], "417"), (["transfer-encoding: gzip"], "501"), (["conNECTION: keep-alive"], "200"):
        k = dial(s)
        c(ask(k, get("/health", *lines))[0].split(" ")[1] == status, f"{lines}", status)
    k = dial(s)
    head, _ = ask(k, get("/health", "conNECTION: a, CLOSE"))
    c("Connection: close" in head and k.recv(10) == b"", "Connection: close in any spelling", head)
    k = dial(s)
    c(ask(k, b"GET /health HTTP/1.1\nHost: x\nA: b\n\n")[1] == b"ok", "lines that end without CR")


def waits(c, s):
    """Requests in a row on one connection while nobody else speaks to the service: nothing but the loop itself brings the rest."""
    port = late(0.1, 100)
    end, big, note = get("/plain/7"), get("/plain/1500000"), get("/note", method="POST")
    fetches, fetch_note = get(f"/wait/{port}"), get(f"/note/{port}", method="POST")
    events, stored = get("/events?n=3"), get("/events?n=3&store=true")
    rows = {"a note": [note], "three notes": [note] * 3, "a note, then another": [note, end], "a megabyte": [big, end], "two megabytes": [big, big, end], "a megabyte and a note": [big, note],
            "a fetch": [fetches, end], "a fetch that writes and a note": [fetch_note, note, end], "events": [events, end], "events that write": [stored, end],
            "a note and events": [note, events, end], "a note, a megabyte, a note": [note, big, note, end], "a fetch, a megabyte, a fetch": [fetches, big, fetches, end],
            "events, a megabyte, events": [events, big, events, end]}
    for slow in 0, 0.15, 0.01, 0.02, 0.03, 0.05, 0.08, 0.1, 0.2, 0.3:  # when the client begins to read decides which way a large answer goes
        for name, row in rows.items():
            if slow not in (0, 0.15) and big not in row: continue
            k = dial(s)
            k.settimeout(5)
            k.sendall(b"".join(row))
            time.sleep(slow)
            last = b"\r\n\r\n" + (b"x" * 7 if row[-1] == end else b"noted")
            got = b""
            try:
                while not (got.count(b"HTTP/1.1 200 OK") == len(row) and got.endswith(last)):
                    more = k.recv(1 << 18)
                    if not more: break
                    got += more
            except OSError: pass
            k.close()
            c(got.count(b"HTTP/1.1 200 OK") == len(row) and got.endswith(last), f"in a row: {name}{f', read after {slow} s' if slow else ''}", f"{got.count(b'HTTP/1.1 200 OK')} of {len(row)} answers")


def turns(c, s):
    """Three clients send 150 requests each at once, 5 ms of work for each request. How many are done when another client, who came
    later, has its answer? All 450 if one turn of the loop serves whatever has come."""
    def get(k, path): k.sendall(b"GET %s HTTP/1.1\r\nHost: a\r\n\r\n" % path.encode())
    def served():
        get(other, "/served")
        return int(other.recv(4096).split(b"\r\n\r\n")[1])
    other, n, took = dial(s), 1000, 0
    while took < 0.005:
        n *= 2
        get(other, f"/busy/{n}")
        began = time.time()
        other.recv(4096)
        took = time.time() - began
    plain = b"GET /busy/%d HTTP/1.1\r\nHost: a\r\n\r\n" % n
    stores = b"POST /busy/%d?store=true HTTP/1.1\r\nHost: a\r\nContent-Length: 0\r\n\r\n" % n
    body = b'{"text": "%s"}' % (b"b" * 9000)
    bodies = b"POST /busybody/%d HTTP/1.1\r\nHost: a\r\nContent-Type: application/json\r\nContent-Length: %d\r\n\r\n%s" % (n, len(body), body)
    for name, req in ("requests", plain), ("requests that store", stores), ("requests with 9 KB", bodies):
        before, many = served(), [dial(s) for i in range(3)]
        senders = [threading.Thread(target=k.sendall, args=(req * 150,)) for k in many]  # more than the socket takes at once
        for t in senders: t.start()
        seen = []
        for i in range(5):
            time.sleep(0.05)
            seen.append(served() - before)
        c(seen[0] < 225 and seen[-1] < 450, f"{name} in a row and another client: served before its answers, of 450", seen)
        order = []
        for k in many:
            got = b""
            while got.count(b"served ") < 150 and (more := k.recv(1 << 16)): got += more
            order.append([int(x.split(b".")[0]) for x in got.split(b"served ")[1:]])
        for t in senders: t.join()
        for k in many: k.close()
        c([len(x) for x in order] == [150] * 3 and all(x == sorted(x) for x in order), f"{name} in a row: every answer, in their order", [len(x) for x in order])
        c(sorted(sum(order, [])) == list(range(before + 1, before + 451)), f"{name} in a row: each is served once")

    # beside ten clients that ask one after another, 5 ms of work each: how many of theirs are served meanwhile?
    stop, steady = [], [dial(s) for i in range(10)]
    def busy(k):
        while not stop:
            k.sendall(plain)
            k.recv(4096)
    clients = [threading.Thread(target=busy, args=(k,)) for k in steady]
    for t in clients: t.start()
    time.sleep(0.1)
    text = b'{"text": "%s"}' % (b"u" * 900000)
    before, k = served(), dial(s)
    k.sendall(b"POST /busybody/1 HTTP/1.1\r\nHost: a\r\nContent-Type: application/json\r\nTransfer-Encoding: chunked\r\n\r\n"
              + b"".join(b"%x\r\n%s\r\n" % (len(x), x) for x in (text[i:i + 8192] for i in range(0, len(text), 8192))) + b"0\r\n\r\n")
    ok, n = b" 200 OK" in k.recv(4096), served() - before
    k.close()
    c(ok and n < 400, "an upload in 110 chunks does not wait for a turn with each of them: served meanwhile", n)
    before, many, got = served(), [dial(s) for i in range(5)], []
    def wait(k):
        have = b""
        while have.count(b"served ") < 20 and (more := k.recv(1 << 16)): have += more
        got.append(have.count(b"served "))
    ts = [threading.Thread(target=wait, args=(k,)) for k in many]
    for k in many: k.sendall(plain * 20)
    for t in ts: t.start()
    for t in ts: t.join()
    n = served() - before - 100
    c(got == [20] * 5 and n < 500, "100 requests in a row beside clients that ask one after another: served of theirs meanwhile", (got, n))
    stop.append(1)
    for t in clients: t.join()
    for k in many + steady + [other]: k.close()


def main():
    path, opts = args()
    soft, hard = resource.getrlimit(resource.RLIMIT_NOFILE)
    if soft < 8000:
        resource.setrlimit(resource.RLIMIT_NOFILE, (min(8000, hard) if hard != resource.RLIM_INFINITY else 8000, hard))
    c = Checks("test_loop")
    s = start(path if opts.get("binary") else build(path, PROGRAM))
    try:
        t = threading.Thread(target=limits, args=(c, s))
        t.start()
        for part in answers, paths, heads: part(c, s)
        t.join()
        turns(c, s)
        waits(c, s)  # after limits: a connection that lingers wakes the loop too
        idle(c, s)
    finally:
        s.close()
    c.done()


main()
