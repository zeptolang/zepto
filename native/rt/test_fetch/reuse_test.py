"""Connections that are kept for later requests (the pool of fetch.c), and the second address of a name.   python3 reuse_test.py HARNESS
The last line is REUSE OK or REUSE FAILED."""
import socket, struct, subprocess, sys, threading, time

OK = b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok"

class Server:
    """script: for every connection in turn a list of steps: bytes after each request, a number to wait,
    "close", "reset", or "data:..." sent without being asked after a short while."""
    def __init__(self, *script):
        self.l = socket.socket()
        self.l.bind(("127.0.0.1", 0))
        self.l.listen(100)
        self.script, self.log = list(script), []    # log: (number of the connection, first line of the request)
        threading.Thread(target=self.run, daemon=True).start()

    def run(self):
        k = 0
        while True:
            c, _ = self.l.accept()
            threading.Thread(target=self.serve, args=(c, k), daemon=True).start()
            k += 1

    def serve(self, c, k):
        c.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
        steps = self.script[min(k, len(self.script) - 1)]
        try:
            for s in steps:
                if isinstance(s, float): time.sleep(s)
                elif s == "close": break
                elif s == "reset": c.setsockopt(socket.SOL_SOCKET, socket.SO_LINGER, struct.pack("ii", 1, 0)); break
                elif isinstance(s, bytes) and s[:5] == b"data:": c.sendall(s[5:])
                else:
                    b = b""
                    while b"\r\n\r\n" not in b:
                        x = c.recv(65536)
                        if not x: return
                        b += x
                    self.log.append((k, b.split(b"\r\n")[0].split(b" ")[0].decode()))
                    if s != "none": c.sendall(s)
            else:
                while c.recv(100): pass
        except OSError: pass
        finally: c.close()

def run(harness, server, requests):
    """requests: (method, body, headers, seconds to wait before). Gives the answers as words."""
    p = subprocess.Popen([harness, "cases"], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    out = []
    for method, body, headers, wait in requests:
        time.sleep(wait)
        h = lambda t: t.encode().hex() or "-"
        line = [h("http://127.0.0.1:%d/" % server.l.getsockname()[1]), h(method), h(body), "2"] + [h(x) for kv in headers.items() for x in kv]
        p.stdin.write((" ".join(line) + "\n").encode()), p.stdin.flush()
        f = p.stdout.readline().decode().split()
        out.append(f[1] if f[:1] == ["OK"] else bytes.fromhex(f[1]).decode().split("/: ")[1] if f else "CRASH")
    p.stdin.close()
    p.wait()
    return out

def main():
    harness, bad = sys.argv[1], 0
    get, post = ("GET", "", {}, 0.0), ("POST", "x", {}, 0.0)
    many = [OK] * 50
    chunks = b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n2\r\nok\r\n0\r\nX: 1\r\n\r\n"
    later = lambda r, s: (r[0], r[1], r[2], s)
    tests = [    # name, script, requests, answers, which connection served each request
        ("one connection for all", [many], [get, get, post, get, post], ["200"] * 5, [0] * 5),
        ("a POST right after the first answer takes a new one", [many], [post, post], ["200"] * 2, [0, 1]),
        ("a POST after 50 ms takes a new one", [many], [post, later(post, 0.05)], ["200"] * 2, [0, 1]),
        ("a POST after 300 ms takes the old one", [many], [post, later(post, 0.3)], ["200"] * 2, [0, 0]),
        ("chunks with a trailer", [[chunks] * 9], [get] * 3, ["200"] * 3, [0] * 3),
        ("HEAD, 204, 304", [[b"HTTP/1.1 200 OK\r\nContent-Length: 9\r\n\r\n", b"HTTP/1.1 204 x\r\n\r\n", b"HTTP/1.1 304 x\r\nContent-Length: 5\r\n\r\n", OK]], [("HEAD", "", {}, 0.0), get, get, get], ["200", "204", "304", "200"], [0] * 4),
        ("the server says close", [[OK.replace(b"\r\n\r\n", b"\r\nConnection: close\r\n\r\n")] * 9], [get] * 3, ["200"] * 3, [0, 1, 2]),
        ("HTTP/1.0", [[OK.replace(b"1.1", b"1.0")] * 9], [get] * 2, ["200"] * 2, [0, 1]),
        ("HTTP/1.0 with keep-alive", [[OK.replace(b"1.1", b"1.0").replace(b"\r\n\r\n", b"\r\nConnection: keep-alive\r\n\r\n")] * 9], [get] * 2, ["200"] * 2, [0, 0]),
        ("the program says close", [many], [("GET", "", {"connection": "close"}, 0.0), get, get], ["200"] * 3, [0, 1, 1]),
        ("CONNECT", [many], [("CONNECT", "", {}, 0.0), get], ["200"] * 2, [0, 1]),
        ("more bytes than the answer has", [[OK + b"HTTP/1.1 200 OK\r\nContent-Length: 4\r\n\r\nevil"] * 9], [get] * 3, ["200"] * 3, [0, 1, 2]),
        ("bytes that nobody asked for", [[OK, 0.05, b"data:HTTP/1.1 200 OK\r\nContent-Length: 4\r\n\r\nevil"]], [get, later(get, 0.2)], ["200"] * 2, [0, 1]),
        ("408 on an idle connection", [[OK, 0.05, b"data:HTTP/1.1 408 x\r\n\r\n", "close"]], [get, later(post, 0.2)], ["200"] * 2, [0, 1]),
        ("closed while idle", [[OK, "close"]], [get, later(get, 0.1), later(post, 0.1)], ["200"] * 3, [0, 1, 2]),
        ("closed when the request comes: GET again", [[OK, "none", "close"], many], [get, get], ["200"] * 2, [0, 0, 1]),
        ("reset when the request comes: GET again", [[OK, "none", "reset"], many], [get, get], ["200"] * 2, [0, 0, 1]),
        ("closed when the request comes: POST not again", [[OK, OK, "none", "close"], many], [get, get, post], ["200"] * 2 + ["http: server closed idle connection"], [0, 0, 0]),
        ("a new connection that fails is not tried again", [["none", "close"]], [get], ["EOF"], [0]),
        ("twice is once too often", [[OK, "none", "close"], ["none", "close"]], [get, get], ["200", "EOF"], [0, 0, 1]),
        ("half an answer is not asked for again", [[OK, b"HTTP/1.1 200 OK\r\nContent-Length: 9\r\n\r\nab", "close"], many], [get, get], ["200", "unexpected EOF"], [0, 0]),
        ("silence on a kept connection is a timeout", [[OK, "none", 9.0]], [get, get], ["200", "no answer within 2 seconds"], [0, 0]),
        ("after a second only GET takes it", [many], [get, later(post, 1.2), later(get, 1.2)], ["200"] * 3, [0, 1, 1]),
        ("after a timeout it is not used", [[b"HTTP/1.1 200 OK\r\nContent-Length: 9\r\n\r\nab", 9.0], many], [get, get], ["no answer within 2 seconds", "200"], [0, 1]),
        ("after a broken answer it is not used", [[b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\nzz\r\n", OK], many], [get, get], ["invalid byte in chunk length", "200"], [0, 1]),
    ]
    for name, script, requests, answers, conns in tests:
        s = Server(*script)
        got = run(harness, s, requests)
        time.sleep(0.02)
        if got != answers or [k for k, _ in s.log] != conns:
            bad += 1
            print("WRONG: %s\n   answers %s, not %s\n   connections %s, not %s" % (name, got, answers, s.log, conns))
    # localhost is ::1 and 127.0.0.1. Where ::1 says nothing at all, 127.0.0.1 is asked 0.3 s later
    s = Server(many)
    port = s.l.getsockname()[1]
    dead = socket.socket(socket.AF_INET6)
    dead.setsockopt(socket.IPPROTO_IPV6, socket.IPV6_V6ONLY, 1)
    dead.bind(("::1", port))
    hold = []
    if sys.platform != "darwin":    # macOS is silent for a port that is bound only; Linux for a listener whose queue is full
        dead.listen(0)
        for _ in range(4):
            hold.append(socket.socket(socket.AF_INET6))
            hold[-1].setblocking(False)
            hold[-1].connect_ex(("::1", port))
        time.sleep(0.05)
    for name, want, least, most in (("localhost", "200", 0.28, 0.6), ("[::1]", "no answer within 1 seconds", 0.95, 1.3), ("127.0.0.1", "200", 0.0, 0.25)):
        line = " ".join(x.encode().hex() for x in ("http://%s:%d/" % (name, port), "GET", "")) + "- 1\n"
        t = time.time()
        f = subprocess.run([harness, "cases"], input=line.encode(), capture_output=True).stdout.decode().split()
        t = time.time() - t
        got = f[1] if f[0] == "OK" else bytes.fromhex(f[1]).decode().split("/: ")[1]
        if got != want or not least < t < most: bad += 1; print("WRONG: a silent address, %s: %s after %.2f s" % (name, got, t))
    print("%d tests, %d wrong" % (len(tests) + 3, bad))
    print("REUSE FAILED" if bad else "REUSE OK")
    sys.exit(bool(bad))

main()
