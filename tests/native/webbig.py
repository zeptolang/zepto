"""A body far over max_body (dev container, from the working copy):

    python3 tests/native/webbig.py ZEPTO

Builds tests/native/web/bodies.zepto (max_body 4,000) natively and through Go, and sends each 200 MB to
POST /names, with Content-Length and chunked, 64 KB at a time. Both must answer 413; the native server
must hold less than 64 MB meanwhile (net/http keeps none of it). The last line is BIG OK or BIG FAILED."""
import os, socket, subprocess, sys, tempfile, time, signal, shutil

def probe(exe, total, chunked, work):
    s = socket.socket(); s.bind(("127.0.0.1", 0)); port = s.getsockname()[1]; s.close()
    p = subprocess.Popen([exe, str(port), work + "/data"], stderr=subprocess.DEVNULL, stdout=subprocess.DEVNULL)
    time.sleep(0.3)
    rss = lambda: int([l for l in open("/proc/%d/status" % p.pid) if l.startswith("VmRSS")][0].split()[1]) // 1024
    c = socket.create_connection(("127.0.0.1", port), timeout=30)
    te = "Transfer-Encoding: chunked" if chunked else "Content-Length: %d" % total
    c.sendall(b"POST /names HTTP/1.1\r\nHost: x\r\nContent-Type: application/json\r\n%s\r\n\r\n" % te.encode())
    piece = b"a" * 65536
    if chunked: piece = b"10000\r\n" + piece + b"\r\n"
    got, sent, peak = b"", 0, 0
    c.setblocking(False)
    while sent < total:
        try:
            sent += c.send(piece)
        except BlockingIOError:
            time.sleep(0.001)
        except OSError:
            break
        try:
            got += c.recv(65536)
        except (BlockingIOError, OSError):
            pass
        if sent % (8 << 20) < 65536: peak = max(peak, rss())
    c.setblocking(True)
    c.settimeout(5)
    try:
        while not got.startswith(b"HTTP/1.1 ") or b"\r\n\r\n" not in got:
            b = c.recv(65536)
            if not b: break
            got += b
    except OSError:
        pass
    peak = max(peak, rss())
    p.send_signal(signal.SIGTERM); p.wait()
    return got[:12], peak

zepto = os.path.abspath(sys.argv[1])
svc = os.path.join(os.path.dirname(os.path.abspath(__file__)), "web", "bodies.zepto")
t = tempfile.mkdtemp(dir=os.path.dirname(zepto))
ok = True
try:
    subprocess.run([zepto, "build", "--native", svc, "-o", t + "/nat"], check=True)
    subprocess.run([zepto, "build", svc, "-o", t + "/ref"], check=True, stdout=subprocess.DEVNULL)
    for chunked in (False, True):
        for name in ("ref", "nat"):
            status, peak = probe(t + "/" + name, 200 << 20, chunked, t)
            print("%s, %s: %r, peak resident memory %d MB" % (name, "chunked" if chunked else "Content-Length", status, peak))
            ok = ok and status == b"HTTP/1.1 413" and (name == "ref" or peak < 64)
finally:
    shutil.rmtree(t, ignore_errors=True)
print("BIG OK" if ok else "BIG FAILED")
sys.exit(0 if ok else 1)
