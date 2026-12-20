"""Memory of a native service under load (dev container, from the working copy):

    python3 tests/native/webload.py ZEPTO SERVICE.zepto N [PATH | METHOD:PATH:BODY]...

Builds the service natively and sends N requests, the given ones in turn (default: those of
tests/native/web/load.zepto), over 50 keep-alive connections. The resident memory of the server
(/proc) is read after every 10% of the requests. Fails if it grew by more than 16 MB from 10% to the
end, or if an answer did not come. The last line is LOAD OK or LOAD FAILED."""
import os, socket, subprocess, sys, tempfile, time, shutil

ITEMS = b'[' + b', '.join(b'{"name": "n%d", "qty": %d, "tags": ["a", "b"]}' % (i, i) for i in range(200)) + b']'
DEFAULT = ["GET:/small/7", "GET:/big/2000", "POST:/parse:" + ITEMS.decode(), "GET:/page?v=a%26b&n=200", "GET:/map?k=1000", "POST:/count", "GET:/fail", "GET:/err?n=0", "GET:/big/20"]

def request(spec):
    method, _, rest = spec.partition(":") if ":" in spec else ("GET", "", spec)
    path, _, body = rest.partition(":")
    b = body.encode()
    head = "%s %s HTTP/1.1\r\nHost: a\r\nContent-Length: %d\r\n%s\r\n" % (method, path, len(b), "Content-Type: application/json\r\n" if b else "")
    return head.encode() + b

def main():
    zepto, svc, n = os.path.abspath(sys.argv[1]), sys.argv[2], int(sys.argv[3])
    reqs = [request(s) for s in (sys.argv[4:] or DEFAULT)]
    t = tempfile.mkdtemp(dir=os.path.dirname(zepto))
    try:
        subprocess.run([zepto, "build", "--native", svc, "-o", t + "/s"], check=True)
        s = socket.socket(); s.bind(("127.0.0.1", 0)); port = s.getsockname()[1]; s.close()
        p = subprocess.Popen([t + "/s", str(port), t + "/data"], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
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
        p.terminate(); p.wait()
        grew = marks[-1] - marks[0]
        print("%d requests (%d kinds): resident memory in KB after every 10%%: %s" % (k, len(reqs), " ".join(map(str, marks))))
        print("LOAD OK" if grew < 16 << 10 else "LOAD FAILED")
    finally:
        shutil.rmtree(t, ignore_errors=True)

main()
