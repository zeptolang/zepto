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

def probe_edge(exe, fn, work):
    """Runs one custom big-body edge probe (returns normalized response bytes)."""
    s = socket.socket(); s.bind(("127.0.0.1", 0)); port = s.getsockname()[1]; s.close()
    p = subprocess.Popen([exe, str(port), work + "/data"], stderr=subprocess.DEVNULL, stdout=subprocess.DEVNULL)
    time.sleep(0.3)
    got = b""
    c = socket.create_connection(("127.0.0.1", port), timeout=10)
    th = threading.Thread(target=fn, args=(c,))
    th.start()
    try:
        c.settimeout(15.0)
        while True:
            b = c.recv(65536)
            if not b: break
            got += b
            c.settimeout(0.5)
    except socket.timeout:
        got += b"(open)"
    except OSError as e:
        got += b"(%s)" % type(e).__name__.encode()
    finally:
        th.join()
        c.close()
        p.send_signal(signal.SIGTERM); p.wait()
    return re.sub(rb"\r\nDate: [^\r]*", b"", got)

def send_exact(c, total, chunked):
    buf = b"a" * (1 << 20)
    try:
        if chunked:
            c.sendall(b"POST /names HTTP/1.1\r\nHost: x\r\nTransfer-Encoding: chunked\r\n\r\n")
            chunk1m = b"%x\r\n" % len(buf) + buf + b"\r\n"
            rem = total
            while rem >= len(buf):
                c.sendall(chunk1m); rem -= len(buf)
            if rem > 0:
                c.sendall(b"%x\r\n" % rem + b"a" * rem + b"\r\n")
            c.sendall(b"0\r\n\r\n")
        else:
            c.sendall(b"POST /names HTTP/1.1\r\nHost: x\r\nContent-Length: %d\r\n\r\n" % total)
            rem = total
            while rem > 0:
                n = min(rem, len(buf)); c.sendall(buf[:n]); rem -= n
    except OSError:
        pass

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
    base = 4000 + 1 + (100 << 20)
    edges = [
        ("chunked close + bad after 1.25 MB", lambda c: c.sendall(b"POST /names HTTP/1.1\r\nHost: x\r\nConnection: close\r\nTransfer-Encoding: chunked\r\n\r\n" + (b"10000\r\n" + b"a" * 65536 + b"\r\n") * 20 + b"ZZZZ\r\n")),
        ("truncated CL 500 KB after 25 KB", lambda c: (c.sendall(b"POST /names HTTP/1.1\r\nHost: x\r\nContent-Length: 500000\r\n\r\n" + b"a" * 25000), c.shutdown(socket.SHUT_WR))),
        ("HTTP/1.0 keep-alive mid-drain truncated CL 500 KB", lambda c: (c.sendall(b"POST /names HTTP/1.0\r\nHost: x\r\nConnection: keep-alive\r\nContent-Length: 500000\r\n\r\n" + b"a" * 5000), time.sleep(0.05), c.shutdown(socket.SHUT_WR))),
        ("CL 100 MB + 256 KB - 1 (keep-alive)", lambda c: send_exact(c, base + (256 << 10) - 1, False)),
        ("CL 100 MB + 256 KB (close)", lambda c: send_exact(c, base + (256 << 10), False)),
        ("chunked 100 MB + 256 KB (keep-alive)", lambda c: send_exact(c, base + (256 << 10), True)),
        ("chunked 100 MB + 256 KB + 1 (close)", lambda c: send_exact(c, base + (256 << 10) + 1, True)),
    ]
    for label, fn in edges:
        got = {name: probe_edge(t + "/" + name, fn, t) for name in ("ref", "nat")}
        same = got["ref"] == got["nat"]
        print("edge %s: %s (%r)" % (label, "OK" if same else "DIFF ref=%r nat=%r" % (got["ref"], got["nat"]), got["nat"][:140]))
        ok = ok and same
finally:
    shutil.rmtree(t, ignore_errors=True)
print("BIG OK" if ok else "BIG FAILED")
sys.exit(0 if ok else 1)
