"""Broken and extreme HTTP never gives a 500 or stops the service, and a stuck client does not stop
the others.

    python3 tests/web/hunt_http.py path/to/zepto [--quick]

Every request below is sent as raw bytes to hunt.zepto. The answer must be a 4xx (or 2xx where the
request is fine, or no answer for bytes that are not HTTP), never 5xx except 501/505 for HTTP
features that are not there; afterwards GET /health still answers.
"""
import os, socket, threading, time
from hunt_lib import Checks, args, build, health_time, raw, start, status_of

zepto, opt = args()
quick = "quick" in opt
c = Checks("hunt_http")
s = start(build(zepto, "hunt.zepto"))
H = b"Host: x\r\nConnection: close\r\n"


def req(line, headers=b"", body=b""):
    return line + b"\r\n" + H + headers + b"\r\n" + body


CASES = [   # name, bytes, allowed statuses (0: no answer at all)
    ("plain", req(b"GET /health HTTP/1.1"), {200}),
    ("header of 2 MB", req(b"GET /health HTTP/1.1", b"X: " + b"a" * (2 << 20) + b"\r\n"), {431, 400, 0}),
    # "100,000 headers" (431, 400 or no answer) is a known finding of 0.2.7: it is checked in found/15_many_names.py
    # and moves back here when that is fixed
    ("1,000 equal headers", req(b"GET /health HTTP/1.1", b"Authorization: Bearer x\r\n" * 1000), {200, 431}),
    ("two Content-Length", req(b"POST /products HTTP/1.1", b"Content-Length: 5\r\nContent-Length: 6\r\n", b"abcdef"), {400}),
    ("negative Content-Length", req(b"POST /products HTTP/1.1", b"Content-Length: -1\r\n"), {400}),
    ("huge Content-Length", req(b"POST /products HTTP/1.1", b"Content-Length: 99999999999999999999\r\n"), {400, 413}),
    ("Content-Length with sign", req(b"POST /products HTTP/1.1", b"Content-Length: +2\r\n", b"{}"), {400}),
    ("Content-Length and chunked", req(b"POST /products HTTP/1.1", b"Transfer-Encoding: chunked\r\nContent-Length: 3\r\n", b"zzzz\r\n"), {400}),
    ("chunked, broken size", req(b"POST /products HTTP/1.1", b"Transfer-Encoding: chunked\r\n", b"zz\r\n{}\r\n0\r\n\r\n"), {400}),
    ("chunked, good", req(b"POST /limits HTTP/1.1", b"Transfer-Encoding: chunked\r\n", b"2\r\n{}\r\n0\r\n\r\n"), {400}),
    ("chunked, huge size", req(b"POST /limits HTTP/1.1", b"Transfer-Encoding: chunked\r\n", b"ffffffffffffffffff\r\nx\r\n"), {400, 413}),
    ("gzip, chunked", req(b"POST /products HTTP/1.1", b"Transfer-Encoding: gzip, chunked\r\n", b"0\r\n\r\n"), {501, 400}),
    ("NUL in path", req(b"GET /by-sku/%00 HTTP/1.1"), {404, 400}),
    ("bad percent in path", req(b"GET /by-sku/%zz HTTP/1.1"), {400, 404}),
    ("not UTF-8 in path", req(b"GET /by-sku/%ff%fe HTTP/1.1"), {400, 404}),
    ("raw byte in path", req(b"GET /by-sku/\xff HTTP/1.1"), {400, 404}),
    ("dot dot", req(b"GET /../../etc/passwd HTTP/1.1"), {400, 404}),
    ("encoded dot dot", req(b"GET /by-sku/%2e%2e%2f%2e%2e HTTP/1.1"), {400, 404}),
    ("encoded slash", req(b"GET /products%2f1 HTTP/1.1"), {400, 404}),
    ("double slash", req(b"GET //health HTTP/1.1"), {404, 301, 400}),
    ("path of 900 KB", req(b"GET /by-sku/" + b"a" * 900000 + b" HTTP/1.1"), {404, 414, 431, 400}),
    # "query of 200,000 parameters" (400, 414 or 431): the same, found/15_many_names.py
    ("bad percent in query", req(b"GET /query?s=%zz HTTP/1.1"), {400}),
    ("not UTF-8 in query", req(b"GET /query?s=%ff HTTP/1.1"), {400}),
    ("NUL in query", req(b"GET /query?s=%00 HTTP/1.1"), {200, 400}),
    ("int too large in query", req(b"GET /query?n=99999999999999999999 HTTP/1.1"), {400}),
    ("int with plus in query", req(b"GET /query?n=+5 HTTP/1.1"), {400}),
    ("float nan in query", req(b"GET /query?f=nan HTTP/1.1"), {200, 400}),
    ("float 1e999 in query", req(b"GET /query?f=1e999 HTTP/1.1"), {200, 400}),
    ("bool 1 in query", req(b"GET /query?b=1 HTTP/1.1"), {400}),
    ("repeated parameter", req(b"GET /query?n=1&n=200 HTTP/1.1"), {200, 400}),
    ("id beyond 2^53", req(b"GET /products/9007199254740993 HTTP/1.1"), {404, 400}),
    ("id beyond 2^63", req(b"GET /products/99999999999999999999 HTTP/1.1"), {404, 400}),
    ("negative id", req(b"GET /products/-1 HTTP/1.1"), {404}),
    ("id with plus", req(b"GET /products/+1 HTTP/1.1"), {404}),
    ("id 01", req(b"GET /products/01 HTTP/1.1"), {404}),
    ("asterisk", req(b"OPTIONS * HTTP/1.1"), {200, 204, 400, 404, 405}),
    ("CONNECT", req(b"CONNECT x:80 HTTP/1.1"), {400, 404, 405}),
    ("absolute URL", req(b"GET http://other/health HTTP/1.1"), {200, 400}),
    ("HTTP/1.0 without Host", b"GET /health HTTP/1.0\r\n\r\n", {200}),
    ("HTTP/0.9", b"GET /health\r\n\r\n", {400, 0}),
    ("HTTP/2.0 line", b"GET /health HTTP/2.0\r\n\r\n", {505, 400}),
    ("HTTP/2 preface", b"PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n", {400, 404, 505, 0}),
    ("TLS hello", b"\x16\x03\x01\x00\xa5\x01\x00\x00\xa1\x03\x03" + bytes(range(256)) * 2, {400, 0}),
    ("random bytes", bytes((i * 37 + 11) % 256 for i in range(5000)), {400, 0}),
    ("unknown method", req(b"BREW /health HTTP/1.1"), {405, 400, 501}),
    ("lower-case method", req(b"get /health HTTP/1.1"), {405, 400}),
    ("HEAD", req(b"HEAD /products HTTP/1.1"), {200}),
    ("header without colon", req(b"GET /health HTTP/1.1", b"NoColon\r\n"), {400}),
    ("header name with space", req(b"GET /health HTTP/1.1", b"X Y: z\r\n"), {400}),
    ("folded header", req(b"GET /health HTTP/1.1", b"X: a\r\n  b\r\n"), {200, 400}),
    ("bare LF", b"GET /health HTTP/1.1\nHost: x\nConnection: close\n\n", {200, 400}),
    ("NUL in header", req(b"GET /health HTTP/1.1", b"X: a\x00b\r\n"), {400, 200}),
    ("not UTF-8 bearer", req(b"GET /bearer HTTP/1.1", b"Authorization: Bearer \xff\xfe\r\n"), {200}),
    ("empty bearer", req(b"GET /me HTTP/1.1", b"Authorization: Bearer\r\n"), {401}),
    ("bearer of 500 KB", req(b"GET /me HTTP/1.1", b"Authorization: Bearer " + b"B" * 500000 + b"\r\n"), {401, 431}),
    ("Basic instead of Bearer", req(b"GET /me HTTP/1.1", b"Authorization: Basic YTpi\r\n"), {401}),
    ("Expect 100-continue", req(b"POST /json HTTP/1.1", b"Expect: 100-continue\r\nContent-Length: 2\r\n", b"{}"), {100, 200}),
    ("Expect something else", req(b"POST /json HTTP/1.1", b"Expect: 200-ok\r\nContent-Length: 2\r\n", b"{}"), {417, 200}),
    ("body on GET", req(b"GET /health HTTP/1.1", b"Content-Length: 5\r\n", b"hello"), {200}),
    ("body of exactly 1,000,000 bytes", req(b"POST /text HTTP/1.1", b"Content-Length: 1000000\r\n", b"a" * 1000000), {200}),
    ("body of 1,000,001 bytes", req(b"POST /text HTTP/1.1", b"Content-Length: 1000001\r\n", b"a" * 1000001), {413}),
    ("body of 20 MB", req(b"POST /text HTTP/1.1", b"Content-Length: 20000000\r\n", b"a" * 20000000), {413, 0}),
    ("chunked body over the limit", req(b"POST /text HTTP/1.1", b"Transfer-Encoding: chunked\r\n", (b"100000\r\n" + b"a" * 0x100000 + b"\r\n") + b"0\r\n\r\n"), {413}),
    ("pipelined requests", b"GET /health HTTP/1.1\r\nHost: x\r\n\r\nGET /health HTTP/1.1\r\nHost: x\r\nConnection: close\r\n\r\n", {200}),
]
for name, data, ok in CASES:
    out = raw(s.port, data, timeout=10)
    st = status_of(out)
    c(st in ok, f"{name}: status in {sorted(ok)}", f"{st} {out[:150]!r}")
    if not c(s.proc.poll() is None, f"{name}: the service lives", s.output()):
        break
two = raw(s.port, CASES[-1][1]).count(b"HTTP/1.1 200")
c(two == 2, "pipelined requests get two answers", two)
c(s.get("/health").status == 200, "GET /health after all of it")

# a body that stops in the middle, and clients that leave
for cut in (1, 10, 100):
    k = socket.create_connection(("127.0.0.1", s.port), timeout=5)
    k.sendall(b"POST /products HTTP/1.1\r\nHost: x\r\nContent-Length: 1000\r\n\r\n" + b"{" * cut); k.close()
k = socket.create_connection(("127.0.0.1", s.port), timeout=5)
k.sendall(b"GET /products HTTP/1.1\r\nHost: x\r\n\r\n"); k.close()        # leaves before the answer
c(s.get("/health").status == 200, "clients that leave in the middle change nothing")
c(s.get("/products").json() == [], "a body cut in the middle stores nothing", s.get("/products").text[:200])

# stuck clients must not stop the others
def stuck(n, send):
    socks = []
    for i in range(n):
        k = socket.create_connection(("127.0.0.1", s.port), timeout=10)
        if send: k.sendall(send)
        socks.append(k)
    return socks

for what, n, send in [("silent connections", 300 if quick else 3000, b""),
                      ("slowloris (half a header)", 300 if quick else 3000, b"GET /health HTTP/1.1\r\nHost: x\r\nX-a: "),
                      ("half a body", 200 if quick else 2000, b"POST /products HTTP/1.1\r\nHost: x\r\nContent-Length: 100000\r\n\r\n{\"sku\": "),
                      ("keep-alive after one request", 200 if quick else 2000, b"GET /health HTTP/1.1\r\nHost: x\r\n\r\n")]:
    socks = stuck(n, send)
    t = health_time(s, 5)
    c(t < 0.5, f"{n} {what}: GET /health within 0.5 s", f"{t:.3f} s")
    a = s.post("/counters/x")
    c(a.status == 200, f"{n} {what}: writes go on", a.status)
    for k in socks: k.close()

# a client that does not read a large answer
for i in range(30):
    s.post("/products", json={"sku": f"big{i}", "title": "x" * 200, "stock": 1, "tags": ["a" * 10] * 5})
lazy = [socket.create_connection(("127.0.0.1", s.port)) for _ in range(20)]
for k in lazy:
    k.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, 4096)
    k.sendall(b"GET /products HTTP/1.1\r\nHost: x\r\n\r\n" * 50)
t = health_time(s, 5)
c(t < 0.5, "20 clients that do not read their answers: GET /health within 0.5 s", f"{t:.3f} s")
c(s.post("/counters/x").status == 200, "and writes go on")
for k in lazy: k.close()
c(s.alive(), "the service lives at the end", s.output())
s.close()
c.done()
