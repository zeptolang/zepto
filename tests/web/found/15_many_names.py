"""One request with many names keeps the whole service busy for seconds: the work grows with the square of their number,
and the service has one thread. No route has to use the names, and nobody has to be logged in.
 - 50,000 different query parameters (350 KB) or fields of a form: every name is compared with all before it;
 - 50,000 headers of one name (300 KB) to a route that takes the Request: their values are joined one by one.
Zepto 0.2.6 refused both at once: 431 above about 500 headers, 400 above 10,000 parameters.
While the service works on such a request, another client must be answered in 0.5 s (as in hunt_http.py).
The last two requests are checks of hunt_http.py, which move back there when this is fixed: they must be refused."""
import socket, threading, time
from found import Checks, compile_or_fixed, raw, service, start, status_of, verdict

prog = compile_or_fixed(service('''
struct Form { a: int = 0 }
route GET "/request" (req: Request) -> str { return "ok" }
route POST "/form" (f: Form = body) -> str { return "ok" }
'''))
N = 50_000
END = b"Host: x\r\nConnection: close\r\n"
names = b"&".join(b"%x=1" % i for i in range(N))
CASES = [
    ("different query parameters", b"GET /health?" + names + b" HTTP/1.1\r\n" + END + b"\r\n"),
    ("different fields of a form", b"POST /form HTTP/1.1\r\n" + END + b"Content-Type: application/x-www-form-urlencoded\r\nContent-Length: %d\r\n\r\n" % len(names) + names),
    ("headers of one name", b"GET /request HTTP/1.1\r\n" + END + b"X: a\r\n" * N + b"\r\n"),
]


def ask(port, data):
    """The status line and the seconds until it came."""
    t = time.time()
    with socket.create_connection(("127.0.0.1", port), 60) as k:
        try: k.sendall(data); got = k.recv(100)
        except OSError as e: got = repr(e).encode()     # refused while it was still being sent
    return got.split(b"\r\n")[0].decode("latin-1"), time.time() - t


c, s = Checks("15"), start(prog)
for what, data in CASES:
    big = []
    t = threading.Thread(target=lambda: big.append(ask(s.port, data))); t.start(); time.sleep(.05)
    status, waited = ask(s.port, b"GET /health HTTP/1.1\r\n" + END + b"\r\n")
    t.join()
    c("200" in status and waited < .5, f"{N} {what} ({len(data) // 1000} KB): another client is answered in 0.5 s", (status, f"{waited:.2f} s", big))
for what, data, allowed in [
    ("100,000 headers", b"GET /health HTTP/1.1\r\n" + END + b"X: a\r\n" * 100000 + b"\r\n", {431, 400, 0}),
    ("query of 200,000 parameters", b"GET /health?" + b"a=1&" * 200000 + b" HTTP/1.1\r\n" + END + b"\r\n", {400, 414, 431}),
]:
    got = status_of(raw(s.port, data))
    c(got in allowed, f"{what}: status in {sorted(allowed)}", got)
s.close()
verdict(c)
