"""What one client may do to a service with its connections: `python3 tests/security/connections.py zepto [--binary] [--only=NAME,...] [--slow]`.

Every case is one misbehaving client on this machine. The service must refuse it, or carry it at little cost: LIMIT
seconds of CPU time and MEMORY megabytes, and it must still answer another client. --slow adds what takes minutes.
"""
import http.client, os, resource, signal, socket, struct, subprocess, sys, threading, time
from costs import ask, build, cpu, dial, guard, memory, request
from webtest import Server

LIMIT, MEMORY = 0.5, 80
SLOW = 150  # seconds for the answer of slow_download; --slow=N
HEAD = b"POST /raw HTTP/1.1\r\nHost: x\r\n"
CHUNKED = HEAD + b"Transfer-Encoding: chunked\r\n\r\n"


class Client(socket.socket):
    """a socket with room for attributes (see answers)"""


def connect(s, small=False):
    """small: the client's side takes few bytes that nobody reads (4096, or as many as it says)"""
    def make():
        k = Client()
        k.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)  # before connecting: a Mac refuses it when the service has closed already
        if small:
            k.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, 4096 if small is True else small)
        return k
    return dial(s.port, 30, make)


def push(k, data, seconds=20):
    """Sends until everything is gone, the service closes, or it takes no more; returns the bytes sent."""
    k.settimeout(1.0)
    sent, until = 0, time.time() + seconds
    view = memoryview(data)
    while sent < len(data) and time.time() < until:
        try:
            sent += k.send(view[sent:sent + 65536])
        except socket.timeout:
            break
        except OSError:
            break
    return sent


def answer(k, seconds=3):
    k.settimeout(seconds)
    out = b""
    try:
        while b := k.recv(65536):
            out += b
            if b"\r\n\r\n" in out:
                break
    except OSError:
        pass
    return out[9:12].decode("latin1") or "none"


def drip(k, piece, times):
    """One small packet per millisecond: the service gets each of them alone."""
    for i in range(times):
        try:
            k.send(piece)
        except OSError:
            return
        time.sleep(0.001)


def tiny_after_long_line(s):
    """a first line of 900 KB, then its header lines byte by byte"""
    k = connect(s)
    push(k, b"GET /search?q=" + b"a" * 900_000 + b" HTTP/1.1\r\nHost: x\r\nX: ")
    drip(k, b"b", 2000)
    return k, None


def tiny_chunked_after_long_head(s):
    """a head of 900 KB, then a chunked body byte by byte"""
    k = connect(s)
    push(k, HEAD + b"X: " + b"a" * 900_000 + b"\r\nTransfer-Encoding: chunked\r\n\r\nffff\r\n")
    drip(k, b"b", 2000)
    return k, None


def one_byte_chunks(s):
    """a body of 1 MB in chunks of one byte"""
    k = connect(s)
    push(k, CHUNKED + b"1\r\na\r\n" * 990_000 + b"0\r\n\r\n")
    return k, "200"


def chunk_extensions(s):
    """100 MB of chunk extensions around a few bytes: refused after 16 KB, as 0.2.6 does"""
    k = connect(s)
    push(k, CHUNKED + (b"1;" + b"e" * 4000 + b"\r\na\r\n") * 25_000)
    return k, "400"


def trailers(s):
    """100 MB of header lines after the last chunk"""
    k = connect(s)
    push(k, CHUNKED + b"1\r\na\r\n0\r\n" + b"T: aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\r\n" * 1_000_000)
    return k, "400"


def bare_lf_in_chunks(s):
    """a line of a chunked body that ends with LF alone: other servers in front may see another request there"""
    k = connect(s)
    push(k, CHUNKED + b"1\na\r\n0\r\n\r\n")
    return k, "400"


def many_header_lines(s):
    """100,000 header lines, 431 in 0.2.6"""
    k = connect(s)
    push(k, HEAD + b"".join(b"A%x: b\r\n" % i for i in range(80_000)) + b"\r\n")
    return k, "431"


def pipelined_without_reading(s):
    """1,000 requests for 200 KB each, and the client reads none of the answers"""
    k = connect(s)
    k.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, 4096)
    k.settimeout(0.2)
    for _ in range(1000):
        try:
            k.send(b"GET /big HTTP/1.1\r\nHost: x\r\n\r\n")
        except socket.timeout:
            break
        except OSError:
            break
        time.sleep(0.002)
    return k, None


def get(path, *headers):
    """a request after which the connection stays open"""
    return b"\r\n".join([b"GET %s HTTP/1.1" % path.encode(), b"Host: x", *headers, b"", b""])


def answers(k, count, seconds):
    """Reads until so many answers have come whole, nothing comes for so many seconds, or the end; returns how many came."""
    k.settimeout(seconds)
    f = k.makefile("rb")
    f.close = lambda: None  # one reader for all answers: what it has read ahead belongs to the next
    k.makefile = lambda *_: f
    for n in range(count):
        try:
            r = http.client.HTTPResponse(k)
            r.begin()
            r.read()
        except (OSError, http.client.HTTPException):
            return n
    return count


def peer(delay=0):
    """A server on this machine for fetch that answers every request after so many seconds; returns its port."""
    l = socket.create_server(("127.0.0.1", 0), backlog=100)

    def one(c):
        with c:
            try:
                while c.recv(65536):
                    time.sleep(delay)
                    c.sendall(b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nhi")
            except OSError:
                pass

    def run():
        while True:
            threading.Thread(target=one, args=(l.accept()[0],), daemon=True).start()
    threading.Thread(target=run, daemon=True).start()
    return l.getsockname()[1]


def unread_after_write(s):
    """a change of the data, then 2,500 requests for 200 KB in one go: the answers wait for the data file, and nobody reads them"""
    k = connect(s, True)
    push(k, b"POST /note HTTP/1.1\r\nHost: x\r\nContent-Length: 1\r\n\r\nx" + get("/big") * 2500, 3)
    time.sleep(1)
    return k, None


def unread_after_fetch(s):
    """400 requests in one go to a route that waits in fetch and answers 1 MB, and nobody reads the answers"""
    k = connect(s, True)
    push(k, get(f"/late?port={peer()}") * 400, 3)
    time.sleep(3)
    return k, None


def request_behind_big_answer(s):
    """a request in the same packet as one for a big answer is answered too"""
    bad = []
    for n in (900_000, 1_100_000, 2_000_000, 5_000_000):
        with connect(s) as k:
            k.sendall(get(f"/size?n={n}") + get("/health") + get(f"/size?n={n}") + get("/health"))
            if (got := answers(k, 4, 4)) != 4:
                bad.append(f"{got} of 4 answers with {n} bytes")
    return None, "; ".join(bad) or None


SIZES = range(500_000, 5_500_000, 500_000)  # some of it stays in the service, whatever the system takes


def half_closed_unread(s):
    """clients that end their side and do not read: waiting for them costs nothing"""
    ks = [connect(s, True) for _ in SIZES]
    for k, n in zip(ks, SIZES):
        k.sendall(get(f"/size?n={n}"))
    time.sleep(0.5)
    [k.shutdown(socket.SHUT_WR) for k in ks]
    time.sleep(2)
    used = cpu(s.proc.pid)
    got = [answers(k, 1, 4) for k in ks]
    [k.close() for k in ks]
    return None, None if got == [1] * len(ks) else f"answers {got}", used


def bytes_after_the_last_request(s):
    """the same with bytes that come after a request with Connection: close"""
    ks = [connect(s, True) for _ in SIZES]
    for k, n in zip(ks, SIZES):
        k.sendall(get(f"/size?n={n}", b"Connection: close"))
    time.sleep(0.5)
    for k in ks:
        push(k, b"garbage" * 100, 1)
    time.sleep(2)
    used = cpu(s.proc.pid)
    [k.close() for k in ks]
    return None, None, used


def body_behind_unread_answer(s):
    """an answer is not read yet, and a body over the limit begins: no spinning, and the answer comes whole before the body ends"""
    ks = [connect(s, True) for _ in SIZES]
    for k, n in zip(ks, SIZES):
        k.sendall(get(f"/size?n={n}"))
    time.sleep(0.3)
    for k in ks:
        push(k, HEAD + b"Content-Length: 50000000\r\n\r\n" + b"a" * 1_500_000, 1)
    time.sleep(1)
    used = cpu(s.proc.pid)
    got = [answers(k, 1, 2) for k in ks]
    [k.close() for k in ks]
    return None, None if got == [1] * len(ks) else f"answers {got}", used


def post(path, body, chunked):
    head = b"POST %s HTTP/1.1\r\nHost: x\r\n" % path.encode()
    if chunked:
        return head + b"Transfer-Encoding: chunked\r\n\r\n%x\r\n" % len(body) + body + b"\r\n0\r\n\r\n"
    return head + b"Content-Length: %d\r\n\r\n" % len(body) + body


def request_behind_long_body(s):
    """a body over the limit, a big answer that is read late, and the next request behind it: both are answered"""
    bad = []
    for chunked in (False, True):
        with connect(s, True) as k:
            push(k, post("/size?n=5000000", b"b" * 3_000_000, chunked) + get("/health"), 5)
            time.sleep(1)
            if (got := answers(k, 2, 4)) != 2:
                bad.append(f"{got} of 2 answers, chunked {chunked}")
    return None, "; ".join(bad) or None


def together(f, items):
    """f of all items at the same time; what they return, without the empty ones"""
    out = []
    ts = [threading.Thread(target=lambda x=x: out.append(f(x))) for x in items]
    [t.start() for t in ts], [t.join() for t in ts]
    return "; ".join(x for x in out if x) or None


def long_body_ends_early(s):
    """a body over the limit ends early while the route waits in fetch: its answer comes whole, and the connection is closed"""
    port = peer(0.5)

    def one(x):
        chunked, n, more = x
        head = b"GET /late?port=%d&n=%d HTTP/1.1\r\nHost: x\r\n" % (port, n)
        head += b"Transfer-Encoding: chunked\r\n\r\n400000\r\n" if chunked else b"Content-Length: 4000000\r\n\r\n"
        with connect(s, True) as k:
            k.sendall(head + b"b" * 1_000_001)
            time.sleep(0.2)  # the route has begun
            k.sendall(b"b" * more)
            k.shutdown(socket.SHUT_WR)
            time.sleep(1.2)
            k.settimeout(4)
            r = http.client.HTTPResponse(k)
            try:
                r.begin()
                body = r.read()
                end = r.getheader("Connection"), k.recv(9)
            except (OSError, http.client.HTTPException) as e:
                return f"{n} bytes, chunked {chunked}, {more} more: {e!r:.60}"
            return None if body == b"x" * n and end == ("close", b"") else f"{n} bytes, chunked {chunked}, {more} more: {len(body)} came, {end}"

    return None, together(one, [(c, n, more) for c in (False, True) for n in (10, 1000, 3_500_000) for more in (1, 0, 100_000)])


def next_body_behind_held_answer(s):
    """behind a body over the limit and its big answer comes a body with a pause of 12 s, for which there are 60: it is answered"""
    def one(n):
        with connect(s, True) as k:
            push(k, post(f"/size?n={n}", b"b" * 1_500_000, False) + HEAD + b"Transfer-Encoding: chunked\r\n\r\n", 5)
            time.sleep(1)
            k.sendall(b"1\r\na\r\n")
            time.sleep(0.4)
            got = answers(k, 1, 5)
            time.sleep(12)
            try:
                k.sendall(b"1\r\nb\r\n0\r\n\r\n")
            except OSError:
                pass
            got += answers(k, 1, 4)
        return None if got == 2 else f"{got} of 2 answers, the first with {n} bytes"

    return None, together(one, range(1_200_000, 4_200_000, 250_000))


def body_behind_events(s):
    """a big body that comes while an event stream runs is not cut: it and the next request are answered"""
    def one(x):
        size, chunked = x
        with connect(s) as k:
            push(k, get("/events"), 5)
            time.sleep(0.2)
            push(k, post("/raw", b"b" * size, chunked) + get("/health"), 5)
            got = answers(k, 3, 4)
        return None if got == 3 else f"{got} of 3 answers, {size} bytes, chunked {chunked}"

    return None, together(one, [(n, c) for n in (1000, 60_000, 100_000, 900_000) for c in (False, True)])


def gone_before_accept(s):
    """clients that send a request and reset the connection before the server takes it: nothing happens (macOS: SIGPIPE)"""
    for _ in range(5):
        s.proc.send_signal(signal.SIGSTOP)
        time.sleep(0.02)
        for _ in range(10):
            k = connect(s)
            k.sendall(get("/health"))
            k.setsockopt(socket.SOL_SOCKET, socket.SO_LINGER, struct.pack("ii", 1, 0))
            k.close()
        time.sleep(0.02)
        s.proc.send_signal(signal.SIGCONT)
        time.sleep(0.1)
        if s.proc.poll() is not None:
            return None, f"the service ended with status {s.proc.returncode}"
    with connect(s) as k:
        k.sendall(get("/health"))
        return None, None if answers(k, 1, 5) == 1 else "no answer"


def half_closed_pipeline(s):
    """the client ends its side behind many requests and reads at once: every answer comes"""
    bad = []
    for n, size in ((8, 600_000), (30, 100_000), (400, 5000)):
        for _ in range(3):
            with connect(s) as k:
                k.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, 4 << 20)
                k.sendall(get(f"/size?n={size}") * n)
                k.shutdown(socket.SHUT_WR)
                if (got := answers(k, n, 5)) != n:
                    bad.append(f"{got} of {n} answers with {size} bytes")
    return None, "; ".join(bad) or None


def long_body_while_fetch_waits(s):
    """the end of a body over the limit comes while the route waits in fetch: it and the next request are answered"""
    bad, port = [], peer(1)
    for chunked in (False, True):
        for size, late in ((1_030_000, 100), (1_030_000, 20_000), (1_100_000, 60_000)):
            data = post(f"/late?port={port}", b"b" * size, chunked)
            with connect(s) as k:
                k.sendall(data[:-late])
                time.sleep(0.4)
                k.sendall(data[-late:] + get("/health"))
                if (got := answers(k, 2, 4)) != 2:
                    bad.append(f"{got} of 2 answers, {size} bytes, the last {late} late, chunked {chunked}")
    return None, "; ".join(bad) or None


def more_than_files(s):
    """more connections than the service may have files (limited to 64 here): it waits without burning time"""
    ks = []
    for _ in range(150):
        try:
            ks.append(connect(s))
        except OSError:
            break
    time.sleep(2)
    used = cpu(s.proc.pid)
    [k.close() for k in ks]
    time.sleep(0.3)
    return None, None, used


def soft_limit_of_files(s):
    """300 connections although the soft limit is 64: a service takes the hard limit, as programs of 0.2.6 do"""
    ks = [connect(s) for _ in range(300)]
    bad = 0
    for k in reversed(ks):  # all stay open: a client that leaves would make room for another
        push(k, request("GET", "/health"))
        bad += answer(k, 2) != "200"
        if bad > 3:
            break
    [k.close() for k in ks]
    return None, None if bad == 0 else "some clients got no answer"


def whole(k, seconds=2):
    """what comes until the service closes"""
    k.settimeout(seconds)
    out = b""
    try:
        while b := k.recv(65536):
            out += b
    except OSError:
        pass
    return out


REFUSED = b'{"error": "too many large requests at the moment"}'


def raw(n):
    return HEAD + b"Connection: close\r\nContent-Length: %d\r\n\r\n" % n


def statuses(s, sizes, apart=False):
    """what POST /raw answers to bodies of these sizes, one after the other; apart: the body comes after the head"""
    got = {}
    for n in sizes:
        k = connect(s)
        push(k, raw(n) + b"x" * n * (not apart))
        if apart:
            time.sleep(0.05)
            push(k, b"x" * n)
        got[n] = answer(k, 10)
        k.close()
    return got


def not_200(got):
    return {n: a for n, a in got.items() if a != "200"}


def crowd(s, unfinished, clients=60, least=4, most=16):
    """Clients that stop in the middle of a request; the service has 64 MB, so 8 for all of these together."""
    ks = [connect(s) for _ in range(clients)]
    s.parallel([lambda k=k: push(k, unfinished, 5) for k in ks])
    time.sleep(0.3)
    said = s.parallel([lambda k=k: whole(k) for k in ks])
    wrong = []
    kept = said.count(b"")
    if not least <= kept <= most or any(a[9:12] != b"503" or not a.endswith(REFUSED) for a in said if a):
        wrong.append(f"{kept} are kept; answers: {set(a[-60:] for a in said)}")
    if bad := not_200(statuses(s, [1000, 10000])):
        wrong.append(f"small requests: {bad}")
    for k in ks:
        k.close()
    time.sleep(0.3)
    if bad := not_200(statuses(s, [900000])):
        wrong.append(f"a large request afterwards: {bad}")
    return None, "; ".join(wrong)


def many_unfinished_bodies(s):
    return crowd(s, HEAD + b"Content-Length: 900000\r\n\r\n" + b"x" * 700000)


def many_unfinished_chunks(s):
    return crowd(s, CHUNKED + b"4000\r\n%s\r\n" % (b"x" * 0x4000) * 45)


def many_unfinished_heads(s):
    return crowd(s, HEAD + b"".join(b"A%d: %s\r\n" % (i, b"x" * 7000) for i in range(100)))


def many_unfinished_starts(s):
    """600 clients, each with the first 60 KB of a chunked body in one piece: what a single read takes in counts too"""
    return crowd(s, CHUNKED + b"ffff\r\n" + b"x" * 60000, 600, 30, 100)


def many_unfinished_small(s):
    """900 clients with 16 KB of a head: small requests have a limit together as well"""
    return crowd(s, HEAD + b"X: " + b"a" * 16000, 900, 200, 520)


def many_unfinished_promises(s):
    """200 clients that send a head and nothing of the 250,000 bytes it speaks of take no room from others"""
    ks = [connect(s) for _ in range(200)]
    for k in ks:
        push(k, HEAD + b"Content-Length: 250000\r\n\r\n")
    time.sleep(0.3)
    sizes = [1000, 13000, 20000, 100000, 900000]
    bad = not_200(statuses(s, sizes)), not_200(statuses(s, sizes, True))
    for k in ks:
        k.close()
    return None, f"refused, in one piece and apart: {bad}" if any(bad) else ""


def filled(s):
    """clients that hold all the room for large requests"""
    ks = [connect(s) for _ in range(24)]
    for k in ks:
        push(k, HEAD + b"Content-Length: 900000\r\n\r\n" + b"x" * 400000)
    time.sleep(0.3)
    return ks


def many_unfinished_and_others(s):
    """While large requests have no room: all sizes up to 16 KB pass; a 503 can be read by a client that goes on sending,
    and comes after the answers to earlier requests of its connection."""
    early, wrong = connect(s), []
    push(early, HEAD + b"Connection: close\r\nContent-Length: 1300000\r\n\r\n" + b"x" * 1100000)  # over max_body: the rest is only read away
    for _ in range(2):  # it is so once the service has read more than max_body
        ask(s.port, request("GET", "/health"), 10)
        time.sleep(0.1)
    ks = filled(s)
    push(early, b"x" * 200000)
    if (a := answer(early)) != "413":
        wrong.append(f"a body that is read away: {a}")
    early.close()
    sizes = [100, 4000, 8000, 12000, 12500, 14000, 16000]
    if bad := not_200(statuses(s, sizes)) or not_200(statuses(s, sizes, True)):
        wrong.append(f"small ones: {bad}")
    for name, part, want in [("the first 100 of 900,000 bytes", HEAD + b"Content-Length: 900000\r\n\r\n" + b"x" * 100, "503"),
                             ("20,000 bytes in small chunks", CHUNKED + (b"fa0\r\n" + b"x" * 4000 + b"\r\n") * 5, "503")]:
        k = connect(s)
        push(k, part)
        if (a := answer(k)) != want:
            wrong.append(f"{name}: {a}, not {want}")
        k.close()
    lost = 0
    for _ in range(10):
        k = connect(s)
        push(k, HEAD + b"Content-Length: 900000\r\n\r\n" + b"x" * 100000)
        went_on = 0
        for _ in range(3):
            time.sleep(0.03)
            went_on += push(k, b"x" * 1000)
        lost += went_on < 3000 or not whole(k, 1).endswith(REFUSED)
        k.close()
    if lost:
        wrong.append(f"{lost} of 10 clients that go on sending are cut off or cannot read the 503")
    k = connect(s)
    push(k, request("POST", "/note", (), b"abc").replace(b"Connection: close\r\n", b"") + HEAD + b"Content-Length: 900000\r\n\r\n" + b"x" * 200000)
    got = whole(k, 1)
    if not (got.startswith(b"HTTP/1.1 200") and got.count(b"HTTP/1.1 ") == 2 and got.endswith(REFUSED)):
        wrong.append(f"behind another request: {got}")
    for k in ks + [k]:
        k.close()
    return None, "; ".join(wrong)


def many_unfinished_behind(s):
    """400 clients whose route waits send 64 KB of what comes next: read only up to the limit, and all answered in the end"""
    asked, all_in = [], threading.Event()
    with socket.socket() as slow:  # the address that the routes ask; it answers when all have sent
        slow.bind(("127.0.0.1", 0))
        slow.listen(1000)
        slow.settimeout(1)

        def take():
            while not all_in.is_set() or asked:
                try:
                    asked.append(slow.accept()[0])
                except socket.timeout:
                    pass
                while all_in.is_set() and asked:
                    with asked.pop() as a:
                        a.sendall(b"HTTP/1.1 200 OK\r\nContent-Length: 0\r\nConnection: close\r\n\r\n")
        taker = threading.Thread(target=take, daemon=True)
        taker.start()
        ks = [connect(s) for _ in range(400)]
        for k in ks:
            push(k, b"GET /late?n=10&port=%d HTTP/1.1\r\nHost: x\r\n\r\n" % slow.getsockname()[1])
        time.sleep(0.5)
        more = b"GET /health HTTP/1.1\r\nHost: x\r\nX: " + b"a" * 15900 + b"\r\n\r\n"
        before = memory(s.proc.pid)
        s.parallel([lambda k=k: push(k, more * 4, 3) for k in ks])
        time.sleep(0.5)
        grown = memory(s.proc.pid) - before
        waiting = len(asked)
        gone = connect(s)  # has sent nothing more, so the service still reads from it, and sees that it goes
        push(gone, b"GET /events HTTP/1.1\r\nHost: x\r\n\r\n")
        time.sleep(0.1)
        gone.shutdown(socket.SHUT_WR)
        events = whole(gone).count(b"data: e")
        gone.close()
        all_in.set()
        got = s.parallel([lambda k=k: whole(k, 4).count(b"HTTP/1.1 200") for k in ks])
        taker.join(5)
    for k in ks:
        k.close()
    wrong = [f"{waiting} routes wait, {grown:.0f} MB more"] * (grown > 16) + [f"answers for each client: {set(got)}"] * (set(got) != {5})
    wrong += [f"{events} events for a client that has gone"] * (events == 3)
    return None, "; ".join(wrong)


def many_unfinished_idle(s):
    """2,200 clients that have their answer and have sent only the first bytes of what comes next take no room from others"""
    ks = []
    for _ in range(2200):  # each sends at once: a busy Mac may have no port for the next one for a while, and after 10 s without a word the service closes
        ks.append(connect(s))
        push(ks[-1], b"GET /health HTTP/1.1\r\nHost: x\r\nX: %s\r\n\r\nGET " % (b"a" * 3000))
    if bad := [a for a in (answer(k) for k in ks) if a != "200"]:
        return None, f"{len(bad)} without an answer"
    bad = not_200(statuses(s, [20000, 900000]))
    for k in ks:
        k.close()
    return None, f"refused: {bad}" if bad else ""


def many_unfinished_rests(s):
    """72 clients send five small requests and the first bytes of the next one, 80 KB in one piece: those bytes keep no large buffer"""
    one, wrong = b"GET /health HTTP/1.1\r\nHost: x\r\nX: " + b"a" * 15900 + b"\r\n\r\n", []
    for rest in b"G", b"GET /health":
        ks = [connect(s) for _ in range(72)]
        for k in ks:
            push(k, one * 5 + rest)
        got = s.parallel([lambda k=k: whole(k, 1).count(b"HTTP/1.1 200") for k in ks])
        sizes = [1000, 13000, 20000, 100000, 900000]
        bad = not_200(statuses(s, sizes)), not_200(statuses(s, sizes, True))
        for k in ks:
            k.close()
        wrong += [f"answers for each client: {set(got)}"] * (set(got) != {5}) + [f"refused: {bad}"] * any(bad)
    return None, "; ".join(wrong)


class answering:
    """A server that answers each request after so many seconds, with None never. It has 16 ports, `port` names them in turn: a Mac lets
    only 128 connections wait at one port, and a route whose `fetch` is refused ends with a 500."""

    def __init__(self, delay):
        self.delay, self.kept, self.next = delay, [], 0
        self.ports = [socket.create_server(("127.0.0.1", 0), backlog=128) for _ in range(16)]

    @property
    def port(self):
        self.next += 1
        return self.ports[self.next % 16].getsockname()[1]

    def one(self, k):
        time.sleep(self.delay)
        k.sendall(b"HTTP/1.1 200 OK\r\nContent-Length: 0\r\nConnection: close\r\n\r\n")
        k.close()

    def take(self, l):
        try:
            while True:
                k = l.accept()[0]
                if self.delay is None:
                    self.kept.append(k)
                else:
                    threading.Thread(target=self.one, args=(k,), daemon=True).start()
        except OSError:
            pass

    def __enter__(self):
        for l in self.ports:
            threading.Thread(target=self.take, args=(l,), daemon=True).start()
        return self

    def __exit__(self, *_):
        for k in self.ports + self.kept:
            k.close()


def many_unfinished_after_a_wait(s):
    """what came behind a route that waited is an unfinished request when that ends, also if its client sends nothing more"""
    ks = []
    for _ in range(4):
        new = [connect(s) for _ in range(80)]
        for k in new:
            push(k, b"GET /events HTTP/1.1\r\nHost: x\r\n\r\n" + HEAD + b"Content-Length: 900000\r\n\r\n" + b"x" * 60000)
        ks += new
        time.sleep(0.9)
    said = s.parallel([lambda k=k: whole(k, 1) for k in ks])
    for k in ks:
        k.close()
    refused = sum(a.endswith(REFUSED) for a in said)
    streams = sum(a.count(b"data: e") == 3 for a in said)
    wrong = [f"{streams} of {len(ks)} streams are whole"] * (streams != len(ks)) + [f"only {refused} of {len(ks)} are refused"] * (refused < 200)
    return None, "; ".join(wrong)


def many_unfinished_after_a_change(s):
    """the same with a route that waits and then writes a row: its answer waits for the disk"""
    with answering(0.3) as slow:
        ks = []
        for _ in range(4):
            new = [connect(s) for _ in range(60)]
            for k in new:
                push(k, b"POST /late_note?port=%d HTTP/1.1\r\nHost: x\r\nContent-Length: 0\r\n\r\n" % slow.port + HEAD
                     + b"Content-Length: 900000\r\n\r\n" + b"x" * 60000)
            ks += new
            time.sleep(0.9)
        said = s.parallel([lambda k=k: whole(k, 1) for k in ks])
    for k in ks:
        k.close()
    refused, saved = sum(a.endswith(REFUSED) for a in said), sum(b"\r\n\r\nsaved" in a for a in said)
    return None, "; ".join([f"{saved} of {len(ks)} are saved"] * (saved != len(ks)) + [f"only {refused} of {len(ks)} are refused"] * (refused < 80))


def many_unfinished_all_together(s):
    """whole requests whose routes wait, 64 KB behind each, and small ones that do not end: all at once they do not end the service"""
    with answering(None) as slow:
        ks, small = [connect(s) for _ in range(300)], []
        for k in ks:
            push(k, b"POST /late?port=%d HTTP/1.1\r\nHost: x\r\nContent-Length: 200000\r\n\r\n" % slow.port + b"x" * 200000, 3)
        for k in ks:
            push(k, HEAD + b"Content-Length: 900000\r\n\r\n" + b"x" * 65000, 0.2)
        for _ in range(600):
            small.append(connect(s))
            push(small[-1], b"GET /health HTTP/1.1\r\nX: " + b"a" * 8300, 1)
        refused = sum(a.endswith(REFUSED) for a in s.parallel([lambda k=k: whole(k, 0.5) for k in small]))
        bad = not_200(statuses(s, [1000, 15000]))
        for k in ks + small:
            k.close()
    return None, "; ".join([f"in one piece: {bad}"] * bool(bad) + [f"only {refused} of 600 small ones are refused"] * (refused < 60))


def many_unfinished_and_a_full_memory(s):
    """When a route gets a 500 because the memory is full, small requests that do not end may still take a 64th of it, but not more."""
    ask(s.port, request("GET", "/grow?n=200000"), 20)
    with answering(None) as slow:
        ks, got = [], []

        def wait(n):
            ks.append(connect(s))
            push(ks[-1], b"POST /late?port=%d HTTP/1.1\r\nHost: x\r\nContent-Length: %d\r\n\r\n" % (slow.port, n) + b"x" * n, 3)
        for _ in range(160):
            wait(200000)
        for i in range(900):
            wait(15000)
            if i % 15 == 14 and "500" in [answer(k, 0.01) for k in ks[-15:]]:
                break
        for _ in range(200):
            ks.append(connect(s))
            push(ks[-1], b"GET /health HTTP/1.1\r\nX: " + b"a" * 8300, 1)
            got.append(answer(ks[-1], 0.02))
        for k in ks:
            k.close()
    first, last = got[:20].count("503"), got[-50:].count("503")
    return None, "; ".join([f"{first} of the first 20 are refused"] * (first > 0) + [f"after {i + 1} small ones only {last} of the last 50 are refused"] * (last < 25))


def unread(s, sizes=(900000,)):
    """clients that ask for large answers and read nothing, until the memory is full of them"""
    ks = []
    for n in sizes:
        for _ in range(400):  # Linux takes more of the answers itself than a Mac
            ks.append(connect(s, small=True))
            push(ks[-1], b"GET /size?n=%d HTTP/1.1\r\nHost: x\r\n\r\n" % n, 1)
            ks[-1].settimeout(0.2)
            try:
                if ks[-1].recv(12) != b"HTTP/1.1 200":
                    break
            except OSError:
                break
    return ks


def many_unfinished_beside_unread(s):
    """the memory is full of answers that nobody reads: small requests whose body comes after the head are served all the same"""
    ks = unread(s)
    bad = not_200(statuses(s, [1000, 15000] * 5, True))
    for k in ks:
        k.close()
    return None, f"apart, beside {len(ks)} that do not read: {bad}" if bad else ""


def many_unfinished_after_a_full_memory(s):
    """Unread answers and idle clients fill the memory to the last; then routes end that had half a request behind them: the service goes on."""
    said = []
    for _ in range(3):  # each time it depends on where the last gap is
        with answering(None) as slow:
            ks, fill = [connect(s) for _ in range(60)], b"GET /health HTTP/1.1\r\nHost: x\r\nX: "
            for i, k in enumerate(ks):
                push(k, b"POST /late?port=%d HTTP/1.1\r\nHost: x\r\nContent-Length: 1\r\n\r\na" % slow.port + (fill + b"a" * 15000 + b"\r\n\r\n") * 3
                     + HEAD + b"Content-Length: 15000\r\n\r\n" + b"y" * (4000 + i * 150 % 9000), 1)
            ks += unread(s, (900000, 250000))
            for _ in range(1500):
                ks.append(connect(s))
                if push(ks[-1], fill + b"a" * 3500 + b"\r\n\r\n", 1) == 0:
                    break
        time.sleep(1)  # the routes have ended with their `fetch`
        for k in ks:
            k.close()
        said.append(ask(s.port, request("GET", "/health"), 10)[1][-2:])
    return None, f"{said}" * (said != [b"ok"] * 3), 0


def many_unfinished_and_full_tables(s):
    """tables that take no more rows leave room for uploads"""
    row, n, refused = request("POST", "/note", [], b"x" * 15000), 0, 0
    while refused < 3:  # in a row: one answer can be missing on a busy machine
        n, refused = (n + 1, 0) if ask(s.port, row, 10)[1][9:12] == b"200" else (n, refused + 1)
    sizes = [1000, 20000, 100000, 900000]
    bad = not_200(statuses(s, sizes)), not_200(statuses(s, sizes, True))
    return None, "; ".join([f"{n} rows only"] * (n < 2000) + [f"refused, in one piece and apart: {bad}"] * any(bad)), 0  # filling them takes its time


def many_unfinished_and_a_large_heap(s):
    """With much alive in the heap a collection takes long: a refused request does not cost one."""
    ask(s.port, request("GET", "/grow?n=200000"), 20)
    with answering(None) as slow:
        ks = []

        def waits(n):
            ks.append(connect(s))
            push(ks[-1], b"POST /late?port=%d HTTP/1.1\r\nHost: x\r\nContent-Length: %d\r\n\r\n" % (slow.port, n) + b"x" * n, 3)

        def head():
            k = connect(s)
            push(k, HEAD + b"Content-Length: 900000\r\n\r\n")
            said = answer(k, 0.2)
            k.close()
            return said
        for _ in range(60):
            waits(900000)
        for _ in range(30):  # the large ones leave some room: small ones take it, until a head is refused, and then a little more
            for _ in range(30):
                waits(15000)
            if head() == "503":
                time.sleep(0.4)  # the next collection may have to wait for so long, and it may find room
                if head() == "503":
                    break
        for _ in range(60):
            waits(15000)
        time.sleep(0.3)
        before = cpu(s.proc.pid)
        got = [head() for _ in range(300)]
        used = (cpu(s.proc.pid) - before) / len(got) * 1000
        for k in ks:
            k.close()
    return None, "; ".join([f"only {got.count('503')} of 300 are refused"] * (got.count("503") < 200) + [f"{used:.1f} ms of processor time for each"] * (used > 1))


def many_unfinished_and_read_away(s):
    """a chunked body over max_body is being read away: it gets its 413 even if there is no room for anything at all"""
    k = connect(s)
    push(k, CHUNKED + b"%x\r\n" % 2300000 + b"x" * 2300000 + b"\r\n5;" + b"a" * 2000)  # and a part of the next size line
    ks = [connect(s) for _ in range(900)]
    for x in ks:
        push(x, HEAD + b"X: " + b"a" * 16000, 1)
    for n in 3900, 900, 200, 50, 50:  # the last gaps
        for _ in range(20):
            ks.append(connect(s))
            push(ks[-1], b"GET /" + b"a" * n, 1)
    time.sleep(0.2)
    for piece in b"a" * 100, b"b\r\nxxxxx\r\n", b"0\r\n\r\n":
        push(k, piece, 1)
        time.sleep(0.05)
    got = answer(k)
    for x in ks + [k]:
        x.close()
    return None, f"{got}, not 413" if got != "413" else ""


def many_unfinished_behind_an_error(s):
    """a connection that closes behind its last answer gets no 503 after that, even if there is no room for anything at all"""
    k = connect(s, small=True)
    push(k, b"GET /size?n=900000 HTTP/1.1\r\nHost: x\r\n\r\n")  # not read yet, so that the connection stays
    ks = [connect(s) for _ in range(900)]
    for x in ks:
        push(x, HEAD + b"X: " + b"a" * 16000, 1)
    time.sleep(0.2)
    push(k, b"GET /health HTTP/1.1\r\nHost: x\r\nExpect: nothing\r\n\r\n" + b"x" * 3000)
    for _ in range(3):
        time.sleep(0.05)
        push(k, b"abcdefgh", 1)
    got = [a[:3] for a in whole(k, 2).split(b"HTTP/1.1 ")[1:]]
    for x in ks + [k]:
        x.close()
    return None, f"answers: {got}" if got not in ([b"200", b"417"], [b"200"]) else ""  # a reset may take the 417 away


def many_unfinished_whole_ones(s):
    """100 requests of 900 KB whose routes wait hold more than the memory: the last ones get 500 or 503, the service goes on"""
    with socket.socket() as slow:
        slow.bind(("127.0.0.1", 0))
        slow.listen(1000)
        ks = [connect(s) for _ in range(100)]
        for k in ks:
            push(k, b"POST /late?port=%d HTTP/1.1\r\nHost: x\r\nContent-Length: 900000\r\n\r\n" % slow.getsockname()[1] + b"x" * 900000, 3)
        said = [a[9:12] for a in s.parallel([lambda k=k: whole(k, 1) for k in ks])]
        small = not_200(statuses(s, [1000, 10000]))
        room = {ask(s.port, request("GET", "/size?n=3000000"), 10)[1][9:12] for _ in range(8)}  # an eighth of the memory is left to the routes
        ask(s.port, request("GET", "/huge"), 10)  # 30 MB, for which there is no room: a 500
        for k in ks:
            k.close()
    wrong = not set(said) <= {b"", b"500", b"503"} or not 30 <= said.count(b"") <= 63
    return None, "; ".join([f"answers: {[(a, said.count(a)) for a in set(said)]}"] * wrong + [f"small ones: {small}"] * bool(small) + [f"answers of 3 MB: {room}"] * (room != {b"200"}))


def many_unfinished_over_the_eighth(s):
    """max_body is 40 MB: one request of 20 MB passes, one that does not fit gets a 503, and eight at once do not end the service, nor do
    a thousand that begin"""
    wrong = []
    if (got := statuses(s, [19_900_000, 39_900_000])) != {19_900_000: "200", 39_900_000: "503"}:
        wrong.append(f"alone: {got}")
    ks = [connect(s) for _ in range(1000)]
    for k in ks:
        push(k, CHUNKED + b"ffff\r\n" + b"x" * 60000, 1)
    for k in ks:
        k.close()
    time.sleep(0.3)
    ks = [connect(s) for _ in range(8)]
    s.parallel([lambda k=k: push(k, raw(19_900_000) + b"x" * 19_900_000) for k in ks])
    got = [answer(k, 10) for k in ks]
    if s.proc.poll() is not None or not set(got) <= {"200", "500", "503", "none"}:
        wrong.append(f"eight: {got}")
    for k in ks:
        k.close()
    return None, "; ".join(wrong)


def bytes_behind_the_last_request(s):
    """a request with Connection: close and more bytes behind it: the client gets the whole answer and the end of the connection, not a
    reset, which could take the answer from it. The service waits half a second then; with nothing behind it closes at once."""
    bad = []
    for body in (10, 12_000, 60_000):
        for more in (0, 1, 2, 100, 5000, 20_000):
            k, got = connect(s), b""
            k.settimeout(5)
            try:
                k.sendall(HEAD + b"Connection: close\r\nContent-Length: %d\r\n\r\n" % body + b"b" * body + b"z" * more)
                while b := k.recv(65536):
                    got += b
            except OSError as e:
                bad.append(f"{body} and {more} bytes: {e!r}")
            head, _, text = got.partition(b"\r\n\r\n")
            if not head.startswith(b"HTTP/1.1 200") or b"Content-Length: %d\r\n" % len(text) not in head + b"\r\n":
                bad.append(f"{body} and {more} bytes: {len(got)} bytes of an answer")
            if not more:
                try:
                    k.send(b"x")
                    time.sleep(0.1)
                    k.send(b"x")
                    bad.append(f"{body} bytes: still open after the end")
                except OSError:
                    pass
            elif more == 5000:
                t = time.time()
                try:
                    while time.time() - t < 3:
                        k.send(b"x")
                        time.sleep(0.02)
                    bad.append(f"{body} and {more} bytes: still open after 3 s")
                except OSError:
                    pass
            k.close()
    return None, "; ".join(bad[:4]) or None


def readable_and_writable(s):
    """a client that reads a long answer only after it has sent its last request, with bytes behind it, while the service is busy: a Mac
    then reports the connection as readable and as writable at once. It still waits for the client before it is closed."""
    bad = []
    for n in (300_000, 700_000, 1_000_000):
        k = connect(s, 65536)
        k.settimeout(5)
        k.sendall(get(f"/size?n={n}"))
        time.sleep(0.05)
        busy = connect(s)
        busy.sendall(get("/grow?n=150000", b"Connection: close"))
        time.sleep(0.01)
        k.sendall(get("/health", b"Connection: close") + b"z" * 5000)
        tail = b""
        try:
            while b := k.recv(1 << 20):
                tail = (tail + b)[-60:]
            for _ in range(8):
                k.send(b"z")
                time.sleep(0.02)
        except OSError as e:
            bad.append(f"{n} bytes: {e!r}")
        if not tail.endswith(b"\r\n\r\nok"):
            bad.append(f"{n} bytes: the last answer is not whole")
        k.close()
        busy.close()
    return None, "; ".join(bad) or None


def bytes_behind_and_few_files(s):
    """400 clients with bytes behind their last request, 8 at a time, and a service with 64 files: who has an answer makes room for others"""
    todo, got = list(range(400)), []

    def run():
        while todo:
            todo.pop()
            k = connect(s)
            try:
                k.sendall(get("/health", b"Connection: close") + b"z" * 9000)
                out = b""
                while b := k.recv(4096):
                    out += b
            except OSError:
                pass
            got.append(out.endswith(b"\r\n\r\nok"))
            k.close()
    t, ts = time.time(), [threading.Thread(target=run) for _ in range(8)]
    [x.start() for x in ts]
    [x.join() for x in ts]
    spent, lost = time.time() - t, got.count(False)
    bad = [f"{spent:.1f} s"] * (spent > 2) + [f"{lost} without an answer"] * (lost > (20 if sys.platform == "darwin" else 0))  # a Mac drops a client when no file is free
    return None, "; ".join(bad) or None


def bytes_behind_and_little_memory(s):
    """1,000 clients at once take an answer of 60 KB, with bytes behind their request: those that wait to be closed leave the memory
    (64 MB) to others"""
    ks, req = [connect(s) for _ in range(1000)], get("/size?n=60000", b"Connection: close")
    for k in ks:
        k.sendall(req + b"z" * 9000)
    time.sleep(0.05)
    used, bad, short, end = memory(s.proc.pid), [], 0, b"x\r\n0\r\n\r\n"
    if not ask(s.port, req, 5)[1].endswith(end):
        bad.append("another client gets no answer")
    for k in ks:
        tail = b""
        try:
            while b := k.recv(1 << 17):
                tail = (tail + b)[-20:]
        except OSError:
            pass
        short += not tail.endswith(end)
        k.close()
    return None, "; ".join(bad + [f"{used:.0f} MB"] * (used > 45) + [f"{short} answers are not whole"] * (short > 0)) or None


def bytes_behind_and_a_slow_client(s):
    """an answer of 3 MB that a client takes slowly comes whole, however much it has sent behind its request"""
    bad = []

    def one(more):
        k, n = connect(s, 16384), 0
        k.settimeout(10)
        push(k, get("/size?n=3000000", b"Connection: close") + b"z" * more, 1)
        try:
            while b := k.recv(65536):
                n += len(b)
                time.sleep(0.02)
        except OSError as e:
            bad.append(f"{more} bytes: {e!r}")
        if n < 3_000_000:
            bad.append(f"{more} bytes: {n} of 3000000")
        k.close()
    s.parallel([lambda more=more: one(more) for more in (2, 9000, 100_000, 1_000_000)])
    return None, "; ".join(bad) or None


def slow_download(s):
    """a client that needs 150 s for one answer gets all of it, and an answer to its next request, sent after the first
    answer or 50 s before its end. (0.2.6 cuts an answer after 60 s.)"""
    bad = []

    def one(early):
        k = connect(s, True)
        k.sendall(get("/huge"))
        t, sent, size, tail = time.time(), False, 0, b""
        k.settimeout(20)
        try:
            while size < 30_000_001 and (b := k.recv(1 << 17)):
                size, tail = size + len(b), (tail + b)[-300:]
                spent = time.time() - t
                if early and spent > SLOW * 2 / 3 and not sent:
                    sent = True
                    k.sendall(get("/health"))
                if spent < SLOW:
                    time.sleep(SLOW / (30_000_000 / (1 << 17)))
            if not sent:
                time.sleep(3)
                k.sendall(get("/health"))
            while not tail.endswith(b"\r\n\r\nok") and (b := k.recv(4096)):
                tail = (tail + b)[-300:]
        except OSError as e:
            bad.append(repr(e))
        print(f"     {size} bytes in {time.time() - t:.0f} s, next request sent {'early' if early else 'after'}: {'answered' if tail.endswith(b'ok') else 'no answer'}")
        if size < 30_000_001 or not tail.endswith(b"ok"):
            bad.append("the answer was cut" if size < 30_000_001 else "no answer to the next request")
        k.close()
    ts = [threading.Thread(target=one, args=(early,)) for early in (False, True)]
    [t.start() for t in ts]
    [t.join() for t in ts]
    return None, "; ".join(bad) or None


CASES = [tiny_after_long_line, tiny_chunked_after_long_head, one_byte_chunks, chunk_extensions, trailers, bare_lf_in_chunks, many_header_lines,
         pipelined_without_reading, unread_after_write, unread_after_fetch, request_behind_big_answer, half_closed_unread,
         bytes_after_the_last_request, bytes_behind_the_last_request, readable_and_writable,
         bytes_behind_and_few_files, bytes_behind_and_little_memory, bytes_behind_and_a_slow_client, body_behind_unread_answer,
         request_behind_long_body, half_closed_pipeline,
         long_body_while_fetch_waits, gone_before_accept, long_body_ends_early,
         next_body_behind_held_answer, body_behind_events, many_unfinished_bodies, many_unfinished_chunks, many_unfinished_heads,
         many_unfinished_starts, many_unfinished_small, many_unfinished_promises, many_unfinished_and_others, many_unfinished_behind,
         many_unfinished_idle, many_unfinished_rests, many_unfinished_after_a_wait, many_unfinished_after_a_change, many_unfinished_behind_an_error,
         many_unfinished_all_together, many_unfinished_and_a_full_memory, many_unfinished_beside_unread,
         many_unfinished_after_a_full_memory, many_unfinished_and_full_tables, many_unfinished_and_a_large_heap, many_unfinished_and_read_away,
         many_unfinished_whole_ones, many_unfinished_over_the_eighth,
         more_than_files, soft_limit_of_files]


def files(soft, hard):
    return lambda: resource.setrlimit(resource.RLIMIT_NOFILE, (soft, hard))


def ports_free():
    """A Mac has 16,384 ports for clients and keeps a used one for 30 s. With none left, a route that should wait in `fetch` ends at once."""
    for _ in range(32):
        if sys.platform != "darwin" or subprocess.run(["netstat", "-anp", "tcp"], capture_output=True, text=True).stdout.count("TIME_WAIT") < 9000:
            return
        time.sleep(1)


def main():
    opts = dict(a.lstrip("-").partition("=")[::2] for a in sys.argv[2:])
    binary = os.path.abspath(sys.argv[1] if opts.get("binary") is not None else build(os.path.abspath(sys.argv[1])))
    soft, hard = resource.getrlimit(resource.RLIMIT_NOFILE)  # some cases need thousands of clients
    if soft < 10000:
        resource.setrlimit(resource.RLIMIT_NOFILE, (min(10000, hard) if hard != resource.RLIM_INFINITY else 10000, hard))
    global SLOW
    SLOW, bad = int(opts.get("slow") or SLOW), 0
    for case in CASES + [slow_download] * ("slow" in opts):
        if opts.get("only") and case.__name__ not in opts["only"].split(","):
            continue
        if case.__name__.startswith("many_unfinished"):
            ports_free()
        limits = {more_than_files: "ulimit -n 64; ", bytes_behind_and_few_files: "ulimit -n 64; ", bytes_behind_and_little_memory: "export ZEPTO_MEMORY=64M; ",
                  soft_limit_of_files: "ulimit -S -n 64; "}.get(case, "export ZEPTO_MEMORY=64M; " * case.__name__.startswith("many_unfinished"))
        more = " 40000000" * (case is many_unfinished_over_the_eighth)
        s = guard(Server(["sh", "-c", limits + 'exec "$0" "$@"' + more, binary]).start())
        try:
            peak, stop = [0], threading.Event()

            def watch():
                while not stop.is_set():
                    peak[0] = max(peak[0], memory(s.proc.pid))
                    time.sleep(0.05)
            w = threading.Thread(target=watch, daemon=True)  # or it would keep a run alive whose case has raised an error
            w.start()
            k, want, *used = case(s)
            said = answer(k) if k and want else ""
            used = used[0] if used else cpu(s.proc.pid)
            other = ask(s.port, request("GET", "/health"), 10)[1]
            health = other.endswith(b"ok")
            stop.set()
            w.join()
            wrong = [f"answered {said}, not {want}"] if k and want and said != want else [want] if want and not k else []
            most = MEMORY + 160 * (case is slow_download)  # two answers of 30 MB
            wrong += [f"{used:.2f} s of CPU"] * (used > LIMIT) + [f"{peak[0]:.0f} MB"] * (peak[0] > most) + [f"no answer to others: {other[-80:]}"] * (not health)
            bad += bool(wrong)
            print(f"{'FAIL' if wrong else 'ok  '} {case.__name__:30} {said:4} cpu {used:6.2f} s  mem {peak[0]:7.1f} MB  {'; '.join(wrong)}", flush=True)
            if k:
                k.close()
        finally:
            s.close()
    print(f"connections: {bad} failed" if bad else "CONNECTIONS OK")
    sys.exit(bad > 0)


if __name__ == "__main__":
    main()
