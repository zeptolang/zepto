"""Memory of a native service under load (dev container, from the working copy):

    python3 tests/native/webload.py ZEPTO SERVICE.zepto N [--each] [PATH | METHOD:PATH:BODY]...

Builds the service natively and sends N requests, the given ones in turn (default: those of
tests/native/web/load.zepto), over 50 keep-alive connections. With --each, every kind of request on
its own, N of it, to a fresh server. The resident memory of the server (/proc) is read after every
10% of the requests. Fails if it grew by more than 16 MB from 10% to the end (for any kind), or if
an answer did not come. The last line is LOAD OK or LOAD FAILED."""
import os, socket, subprocess, sys, tempfile, time, shutil

ITEMS = b'[' + b', '.join(b'{"name": "n%d", "qty": %d, "tags": ["a", "b"]}' % (i, i) for i in range(200)) + b']'
DEEP = '{"v": 1, "kids": [' * 12000 + '{"v": 0}' + ']}' * 12000
DEFAULT = ["POST:/tree:" + DEEP, "POST:/tree:{\"v\": 1, \"kids\": [{\"v\": 2}]}", "GET:/map?k=10", "GET:/small/7", "GET:/big/2000", "POST:/parse:" + ITEMS.decode(), "GET:/page?v=a%26b&n=200", "GET:/map?k=1000", "POST:/count", "GET:/fail", "GET:/err?n=0", "GET:/big/20"]

def request(spec):
    method, _, rest = spec.partition(":") if ":" in spec else ("GET", "", spec)
    path, _, body = rest.partition(":")
    b = body.encode()
    head = "%s %s HTTP/1.1\r\nHost: a\r\nContent-Length: %d\r\n%s\r\n" % (method, path, len(b), "Content-Type: application/json\r\n" if b else "")
    return head.encode() + b

def run(zepto, svc, n, reqs, t):
    s = socket.socket(); s.bind(("127.0.0.1", 0)); port = s.getsockname()[1]; s.close()
    p = subprocess.Popen([t + "/s", str(port), t + "/data"], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    try:
        time.sleep(0.5)
        rss = lambda: int([l for l in open("/proc/%d/status" % p.pid) if l.startswith("VmRSS")][0].split()[1])
        conns = [socket.create_connection(("127.0.0.1", port)) for _ in range(50)]
        marks, k, rounds = [], 0, n // 50
        for i in range(rounds):
            for c in conns:
                c.sendall(reqs[k % len(reqs)])
                k += 1
            for c in conns:
                got = b""
                while b"\r\n\r\n" not in got:
                    b = c.recv(65536)
                    if not b: raise RuntimeError("the server closed a connection")
                    got += b
                head, body = got.split(b"\r\n\r\n", 1)
                cl = [l for l in head.split(b"\r\n") if l.lower().startswith(b"content-length")]
                if cl:
                    length = int(cl[0].split(b":")[1])
                    while len(body) < length: body += c.recv(65536)
                else:  # chunked
                    while not body.endswith(b"0\r\n\r\n"): body += c.recv(65536)
            if (i + 1) % max(1, rounds // 10) == 0: marks.append(rss())
        return k, marks
    finally:
        p.terminate(); p.wait()

def main():
    a = sys.argv[1:]
    each = "--each" in a
    a = [x for x in a if x != "--each"]
    zepto, svc, n = os.path.abspath(a[0]), a[1], int(a[2])
    specs = a[3:] or DEFAULT
    t = tempfile.mkdtemp(dir=os.path.dirname(zepto))
    ok = True
    try:
        subprocess.run([zepto, "build", "--native", svc, "-o", t + "/s"], check=True)
        for group in ([[s] for s in specs] if each else [specs]):
            k, marks = run(zepto, svc, n, [request(s) for s in group], t)
            grew = marks[-1] - marks[0]
            ok = ok and grew < 16 << 10
            what = group[0][:60] if each else "%d kinds" % len(group)
            print("%s: %d requests, resident memory in KB after every 10%%: %s%s" % (what, k, " ".join(map(str, marks)), "" if grew < 16 << 10 else "  GREW"), flush=True)
        print("LOAD OK" if ok else "LOAD FAILED")
    finally:
        shutil.rmtree(t, ignore_errors=True)

main()
