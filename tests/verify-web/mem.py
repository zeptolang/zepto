"""Resident memory of a service (tests/verify-web/svc.zepto) built with one runtime or another:
  idle     N connections that stay open after one GET each, and after one POST of 200 KB each
  promise  N connections that send only the head of a body of 250 KB
  stacks   50 routes at once that use N levels of recursion and then wait: what stays afterwards, at once,
           after 0.5 s and 3 s without requests, and while small requests go on
  soak     20,000 small requests, then 300 uploads of 2.5 MB, on 8 connections

    python3 tests/verify-web/mem.py SERVICE... [--conns 500] [--only idle|promise|stacks|soak]

MEM FAILED at the end if the idle connections hold more than 40 MB and 20 KB each."""
import ctypes, os, re, resource, shutil, signal, socket, subprocess, sys, tempfile, time

def rss(p):
    if sys.platform == "darwin":  # the footprint: resident and compressed, as the Activity Monitor shows it
        b = (ctypes.c_uint64 * 64)(); ctypes.CDLL("/usr/lib/libproc.dylib").proc_pid_rusage(p.pid, 2, ctypes.byref(b)); return b[9] / 2 ** 20
    return int(re.search(r"VmRSS:\s+(\d+)", open("/proc/%d/status" % p.pid).read()).group(1)) / 1024

class Svc:
    def __enter__(s): return s
    def __init__(s, exe):
        q = socket.socket(); q.bind(("127.0.0.1", 0)); s.port = q.getsockname()[1]; q.close()
        s.t = tempfile.mkdtemp(); s.p = subprocess.Popen([os.path.abspath(exe), str(s.port), s.t + "/d", "x"], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        for _ in range(400):
            try: s.conn().close(); return
            except OSError: time.sleep(0.05)
        raise SystemExit("no start")
    def conn(s): return socket.create_connection(("127.0.0.1", s.port), 60)
    def __exit__(s, *a):
        s.p.send_signal(signal.SIGTERM)
        try: s.p.wait(10)
        except subprocess.TimeoutExpired: s.p.kill(); s.p.wait()
        shutil.rmtree(s.t, ignore_errors=True)

def answer(c):
    b = b""
    while b"\r\n\r\n" not in b:
        x = c.recv(65536)
        if not x: raise SystemExit("closed: %r" % b)
        b += x
    head, _, rest = b.partition(b"\r\n\r\n"); n = int(re.search(rb"Content-Length: (\d+)", head).group(1))
    while len(rest) < n: rest += c.recv(65536)
    return head[:12]

def post(path, n): return b"POST %s HTTP/1.1\r\nHost: h\r\nContent-Length: %d\r\n\r\n" % (path, n) + b"b" * n
GET = b"GET / HTTP/1.1\r\nHost: h\r\n\r\n"

def idle(exe, n):
    for what, raw in ("GET", GET), ("POST 200 KB", b"PUT" + post(b"/sha", 200000)[4:]):
        with Svc(exe) as s:
            r0 = rss(s.p); cs = []
            for _ in range(n): c = s.conn(); c.sendall(raw); answer(c); cs.append(c)
            time.sleep(0.5); r1 = rss(s.p)
            c = s.conn()
            for _ in range(3000): c.sendall(GET); answer(c)
            r2, top = rss(s.p), 0
            if r1 > 40 + n * 0.02: bad.append("%d idle connections hold %.0f MB" % (n, r1))
            for i in range(200):
                c.sendall(b"PUT" + post(b"/sha", 1500000)[4:]); answer(c)
                if i % 5 == 0: top = max(top, rss(s.p))
            print("  idle: %4d open connections after one %-12s start %5.1f MB, then %6.1f MB, after 3,000 more GETs %6.1f MB, during 200 uploads of 1.5 MB on one more at most %6.1f MB" % (n, what, r0, r1, r2, top), flush=True)

def promise(exe, n):
    """Connections that send the head of a body of 250,000 bytes, 1 byte of it, and nothing more."""
    for before in (0, 40):  # 40: after requests whose buffers were given back to the heap
        with Svc(exe) as s:
            for _ in range(before): c = s.conn(); c.sendall(b"PUT" + post(b"/sha", 250000)[4:]); answer(c); c.close()
            r0 = rss(s.p); cs = []
            for _ in range(n): c = s.conn(); c.sendall(b"PUT" + post(b"/sha", 250000)[4:-249999]); cs.append(c)
            time.sleep(0.7)
            v = int(re.search(r"VmSize:\s+(\d+)", open("/proc/%d/status" % s.p.pid).read()).group(1)) / 1024 if sys.platform != "darwin" else 0
            print("  promise: %4d heads of 250,000 bytes after %d uploads: %5.1f MB, then %6.1f MB (address space %.0f MB)" % (n, before, r0, rss(s.p), v), flush=True)

def stacks(exe, deep):
    with Svc(exe) as s:
        for kind in ("deepev/%d?wait=0.6" % deep, "deepwait/%d" % deep):
            cs = [s.conn() for _ in range(50)]
            for c in cs: c.sendall(b"GET /%s HTTP/1.1\r\nHost: h\r\nConnection: close\r\n\r\n" % kind.encode())
            time.sleep(0.15); peak = rss(s.p)
            for c in cs:
                while c.recv(65536): pass
            out = [rss(s.p)]
            c = s.conn(); t = time.time(); k = 0
            while time.time() - t < 2: c.sendall(GET); answer(c); k += 1; time.sleep(0.02)
            out += [rss(s.p)]; time.sleep(3); out += [rss(s.p)]
            print("  stacks: 50 at once /%-20s during %6.1f MB, just after %6.1f MB, after %d small requests in 2 s %6.1f MB, after 3 s of nothing %6.1f MB" % (kind, peak, out[0], k, out[1], out[2]), flush=True)

def soak(exe):
    with Svc(exe) as s:
        cs = [s.conn() for _ in range(8)]; top = 0
        for i in range(2500):
            for c in cs: c.sendall(GET)
            for c in cs: answer(c)
        r1 = rss(s.p); up = b"PUT" + post(b"/sha", 2500000)[4:]
        for i in range(300): c = cs[i % 8]; c.sendall(up); answer(c); top = max(top, rss(s.p)) if i % 10 == 0 else top
        print("  soak: after 20,000 GETs %6.1f MB, during 300 uploads of 2.5 MB at most %6.1f MB, after %6.1f MB" % (r1, top, rss(s.p)), flush=True)

bad = []; a = sys.argv[1:]; n = 500; only = ""
if "--only" in a: i = a.index("--only"); only = a[i + 1]; del a[i:i + 2]
if "--conns" in a: i = a.index("--conns"); n = int(a[i + 1]); del a[i:i + 2]
soft, hard = resource.getrlimit(resource.RLIMIT_NOFILE); resource.setrlimit(resource.RLIMIT_NOFILE, (min(hard, 8192), hard))
for exe in a:
    print(os.path.basename(exe)); [f() for k, f in (('idle', lambda: idle(exe, n)), ('promise', lambda: promise(exe, n)), ('stacks', lambda: stacks(exe, 40000)), ('soak', lambda: soak(exe))) if only in k]
print("MEM FAILED: " + "; ".join(bad) if bad else "MEM OK"); sys.exit(bool(bad))
