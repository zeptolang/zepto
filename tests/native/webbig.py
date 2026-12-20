"""A body far over max_body (dev container, from the working copy):

    python3 tests/native/webbig.py ZEPTO

Builds tests/native/web/bodies.zepto (max_body 4,000) natively and through Go, and sends each 200 MB to
POST /names, with Content-Length and chunked, 64 KB at a time. Both must answer 413; the native server
must hold less than 64 MB meanwhile (net/http keeps none of it), and the answers must be the same, also
for 20 MB and 1 MB (when the answer comes depends on the buffers of the network: not compared). The
last line is BIG OK or BIG FAILED."""
import os, re, socket, subprocess, sys, tempfile, threading, time, signal, shutil

def probe(exe, total, chunked, work):
    """Sends whole pieces (a piece cut by a short send would break the chunks) and reads the answer meanwhile."""
    s = socket.socket(); s.bind(("127.0.0.1", 0)); port = s.getsockname()[1]; s.close()
    p = subprocess.Popen([exe, str(port), work + "/data"], stderr=subprocess.DEVNULL, stdout=subprocess.DEVNULL)
    time.sleep(0.3)
    rss = lambda: int([l for l in open("/proc/%d/status" % p.pid) if l.startswith("VmRSS")][0].split()[1]) // 1024
    c = socket.create_connection(("127.0.0.1", port), timeout=30)
    te = "Transfer-Encoding: chunked" if chunked else "Content-Length: %d" % total
    piece = b"a" * 65536
    if chunked: piece = b"10000\r\n" + piece + b"\r\n"
    state = {"sent": 0, "peak": 0, "first": None}
    def send():
        try:
            c.sendall(b"POST /names HTTP/1.1\r\nHost: x\r\nContent-Type: application/json\r\n%s\r\n\r\n" % te.encode())
            while state["sent"] < total:
                c.sendall(piece)
                state["sent"] += 65536
                if state["sent"] % (8 << 20) == 0: state["peak"] = max(state["peak"], rss())
            if chunked: c.sendall(b"0\r\n\r\n")
        except OSError:
            pass
    th = threading.Thread(target=send); th.start()
    got = b""
    try:
        while True:
            b = c.recv(65536)
            if not b: break
            if state["first"] is None: state["first"] = state["sent"]
            got += b
    except OSError as e:
        got += b"(%s)" % type(e).__name__.encode()
    th.join()
    peak = max(state["peak"], rss())
    p.send_signal(signal.SIGTERM); p.wait()
    c.close()
    return re.sub(rb"\r\nDate: [^\r]*", b"", got), peak, state["first"]

zepto = os.path.abspath(sys.argv[1])
svc = os.path.join(os.path.dirname(os.path.abspath(__file__)), "web", "bodies.zepto")
t = tempfile.mkdtemp(dir=os.path.dirname(zepto))
ok = True
try:
    subprocess.run([zepto, "build", "--native", svc, "-o", t + "/nat"], check=True)
    subprocess.run([zepto, "build", svc, "-o", t + "/ref"], check=True, stdout=subprocess.DEVNULL)
    for total in (200 << 20, 20 << 20, 1 << 20):
        for chunked in (False, True):
            got = {}
            for name in ("ref", "nat"):
                answer, peak, first = probe(t + "/" + name, total, chunked, t)
                got[name] = answer
                print("%s, %d MB, %s: %r, answer after %s bytes sent, peak resident memory %d MB" % (name, total >> 20, "chunked" if chunked else "Content-Length", answer[:120], first, peak))
                ok = ok and answer.startswith(b"HTTP/1.1 413") and (name == "ref" or peak < 64)
            ok = ok and got["ref"] == got["nat"]  # status, headers and how it ends; not when it came
finally:
    shutil.rmtree(t, ignore_errors=True)
print("BIG OK" if ok else "BIG FAILED")
sys.exit(0 if ok else 1)
