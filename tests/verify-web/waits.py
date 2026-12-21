"""When a connection is closed, and what it still answers, on two builds of tests/verify-web/svc.zepto (as for
webab.py): idle, with a part of a request, after and during routes that wait, behind rows that go to the disk.

    python3 tests/verify-web/waits.py BEFORE AFTER [--short]      135 s, or 25 s without the idle limits

Every case runs at the same time on both; the answers must be the same and the times within 2.5 s. WAITS OK at the end."""
import http.server, os, re, signal, socket, subprocess, sys, tempfile, threading, time, shutil

G = b"GET /p/x/y HTTP/1.1\r\nHost: h\r\n\r\n"
def P(path, body, n=None): return b"POST %s HTTP/1.1\r\nHost: h\r\nContent-Length: %d\r\n\r\n" % (path, len(body) if n is None else n) + body
# name: a list of bytes to send and seconds to wait; the end of the case is when the server closes
CASES = {
    "nothing": [], "one byte": [b"G"], "part": [b"GET / HTTP/1.1\r\nHo"], "part after one": [G + b"GET / HT"], "3 bytes after one": [G + b"GET", 4, b" /p/x/y HTTP/1.1\r\nHost: h\r\nConnection: close\r\n\r\n"],
    "drip": [G, 1, b"GET /", 4, b" HTTP/1.1\r\n", 4, b"Host: h\r\n", 4, b"\r\n"], "spaced": [G, 3, G, 3, G + G, 3, G + b"GET /p/a/b HTTP/1.1\r\nHost: h\r\nConnection: close\r\n\r\n"],
    "events 12": [b"GET /deepev/1?wait=12 HTTP/1.1\r\nHost: h\r\n\r\n", 13, G, 1, b"GET / HTTP/1.1\r\nHost: h\r\nConnection: close\r\n\r\n"],
    "events 12, pipelined": [b"GET /deepev/1?wait=12 HTTP/1.1\r\nHost: h\r\n\r\n" + G + G, 13, b"GET / HTTP/1.1\r\nHost: h\r\nConnection: close\r\n\r\n"],
    "events 12, a part": [b"GET /deepev/1?wait=12 HTTP/1.1\r\nHost: h\r\n\r\n" + G[:20], 13, G[20:]],
    "events 12, a part later": [b"GET /deepev/1?wait=12 HTTP/1.1\r\nHost: h\r\n\r\n", 1, G[:20], 12, G[20:]],
    "events 4, a part": [b"GET /deepev/1?wait=4 HTTP/1.1\r\nHost: h\r\n\r\n" + G[:20], 5, G[20:-1], 1, b"\nGET / HTTP/1.1\r\nHost: h\r\nConnection: close\r\n\r\n"],
    "fetch 12": [P(b"/fetch", b"slow12"), 13, G, 1, b"GET / HTTP/1.1\r\nHost: h\r\nConnection: close\r\n\r\n"],
    "fetch 12, pipelined": [P(b"/fetch", b"slow12") + G + P(b"/fetch", b"slow1") + G + b"GET / HTTP/1.1\r\nHost: h\r\nConnection: close\r\n\r\n"],
    "rows, pipelined": [P(b"/keep", b"row") + G + P(b"/keep", b"row2") + G, 2, P(b"/keep", b"row3"), 2, G + b"GET / HTTP/1.1\r\nHost: h\r\nConnection: close\r\n\r\n"],
}
LONG = {
    "idle": [G], "idle after a row": [P(b"/keep", b"r")], "idle after fetch": [P(b"/fetch", b"slow2")], "2 bytes": [G + b"\r\n"], "2 bytes after a POST": [P(b"/echo", b"x") + b"\r\n"], "idle after events": [b"GET /deepev/1?wait=8 HTTP/1.1\r\nHost: h\r\n\r\n"],
    "body": [P(b"/echo", b"abc", 10)], "body after one": [G + P(b"/echo", b"abc", 10)], "body in time": [P(b"/echo", b"abc", 10), 50, b"1234567"], "chunk": [b"POST /echo HTTP/1.1\r\nHost: h\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nab"],
    "body over the limit": [P(b"/echo", b"a" * 3000005, 4000000)], "still alive at 110": [G, 110, G, 5, b"GET / HTTP/1.1\r\nHost: h\r\nConnection: close\r\n\r\n"],
    "events 125": [b"GET /deepev/1?wait=125 HTTP/1.1\r\nHost: h\r\n\r\n", 128, G],
}

class Up(http.server.BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"
    def do_POST(s):
        b = s.rfile.read(int(s.headers["Content-Length"])); time.sleep(float(b[4:]))
        s.send_response(200); s.send_header("Content-Length", str(len(b))); s.end_headers(); s.wfile.write(b)
    def log_message(s, *a): pass

def run(port, steps, out):
    t = time.time(); got = b""
    s = socket.create_connection(("127.0.0.1", port), 30)
    def read(until):
        nonlocal got
        while time.time() < until:
            s.settimeout(max(0.01, until - time.time()))
            try: b = s.recv(65536)
            except socket.timeout: return True
            except OSError: got += b"(reset)"; return False
            if not b: return False
            got += b
        return True
    ok = True
    for x in steps:
        if not ok: break
        if isinstance(x, bytes):
            try: s.sendall(x)
            except OSError: got += b"(send failed)"; ok = False
        else: ok = read(time.time() + x)
    if ok and read(t + (20 if "--short" in sys.argv else 134)): got += b"(open)"
    out += [time.time() - t, re.sub(rb"\r\nDate: [^\r]*", b"", got)]

def main():
    exes = sys.argv[1:3]; cases = dict(CASES)
    if "--short" not in sys.argv: cases.update(LONG)
    up = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Up); threading.Thread(target=up.serve_forever, daemon=True).start()
    t = tempfile.mkdtemp(); ps, ports = [], []
    for i, e in enumerate(exes):
        q = socket.socket(); q.bind(("127.0.0.1", 0)); ports.append(q.getsockname()[1]); q.close()
        ps.append(subprocess.Popen([os.path.abspath(e), str(ports[i]), t + "/%d" % i, "http://127.0.0.1:%d/" % up.server_port], stderr=subprocess.DEVNULL))
    time.sleep(1.5)
    th, res = [], {}
    for n, steps in cases.items():
        res[n] = [[], []]
        for i in (0, 1): th.append(threading.Thread(target=run, args=(ports[i], steps, res[n][i]))); th[-1].start()
    for x in th: x.join()
    bad = 0
    for n, (a, b) in res.items():
        ok = a[1] == b[1] and abs(a[0] - b[0]) < 2.5; bad += not ok
        print("%-9s %-26s closed at %6.1f s and %6.1f s, %d answers%s" % ("same" if ok else "DIFFERENT", n, a[0], b[0], b[1].count(b"HTTP/1."), "" if ok else "\n  %r\n  %r" % (a[1][-300:], b[1][-300:])))
    for p in ps:
        p.send_signal(signal.SIGTERM)
        if p.wait(20) != 0: bad += 1
    shutil.rmtree(t, ignore_errors=True); print("WAITS OK" if not bad else "WAITS FAILED"); sys.exit(bool(bad))
main()
