"""Memory of a native service under load (dev container, from the working copy):

    python3 tests/native/webload.py ZEPTO SERVICE.zepto PATH N

Builds the service natively, sends N requests to PATH over 50 keep-alive connections and reads the
resident memory of the server (/proc) after 10% and after all of them. Fails if it grew by more than
16 MB in between or if an answer did not come. The last line is LOAD OK or LOAD FAILED."""
import os, socket, subprocess, sys, tempfile, time, shutil

zepto, svc, path, n = os.path.abspath(sys.argv[1]), sys.argv[2], sys.argv[3], int(sys.argv[4])
t = tempfile.mkdtemp(dir=os.path.dirname(zepto))
try:
    subprocess.run([zepto, "build", "--native", svc, "-o", t + "/s"], check=True)
    s = socket.socket(); s.bind(("127.0.0.1", 0)); port = s.getsockname()[1]; s.close()
    p = subprocess.Popen([t + "/s", str(port), t + "/data"], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    time.sleep(0.5)
    rss = lambda: int([l for l in open("/proc/%d/status" % p.pid) if l.startswith("VmRSS")][0].split()[1])
    conns = [socket.create_connection(("127.0.0.1", port)) for _ in range(50)]
    req = b"GET %s HTTP/1.1\r\nHost: a\r\n\r\n" % path.encode()
    marks, ok = [], True
    for i in range(n // 50):
        for c in conns: c.sendall(req)
        for c in conns:
            got = b""
            while b"\r\n\r\n" not in got: got += c.recv(65536)
            head, body = got.split(b"\r\n\r\n", 1)
            length = int([l for l in head.split(b"\r\n") if l.lower().startswith(b"content-length")][0].split(b":")[1])
            while len(body) < length: body += c.recv(65536)
        if i == n // 500: marks.append(rss())
    marks.append(rss())
    p.terminate(); p.wait()
    grew = marks[-1] - marks[0]
    print("%d requests: resident memory %d KB after 10%%, %d KB at the end" % (n, marks[0], marks[-1]))
    print("LOAD OK" if grew < 16 << 10 else "LOAD FAILED")
finally:
    shutil.rmtree(t, ignore_errors=True)
