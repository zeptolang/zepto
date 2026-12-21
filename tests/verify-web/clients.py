"""One client that behaves badly, against builds of tests/verify-web/svc.zepto (Linux and macOS):
  half   it asks, closes its writing side or asks to close and sends more, and does not read: the CPU time that the service burns meanwhile
  many   N idle connections: how long 3,000 requests of another one take
  slow   it reads its answers a little at a time: when it is closed, and whether the connection can be used after an
         answer that took 130 s (200 s, all at once)

    python3 tests/verify-web/clients.py SERVICE... [--only half|many|slow] [--conns 2000]

CLIENTS FAILED if a client that reads nothing costs more than 0.15 s of CPU time in a second, if one that reads 300 bytes a
second is still there after 190 s, or if a connection is of no use after a slow answer."""
import ctypes, os, re, resource, shutil, signal, socket, subprocess, sys, tempfile, threading, time

class Svc:
    def __init__(self, exe):
        self.t = tempfile.mkdtemp(); s = socket.socket(); s.bind(("127.0.0.1", 0)); self.port = s.getsockname()[1]; s.close()
        self.p = subprocess.Popen([os.path.abspath(exe), str(self.port), self.t + "/data", "http://127.0.0.1:9/x"], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        for _ in range(200):
            try: self.conn().close(); return
            except OSError: time.sleep(0.05)
        raise SystemExit("no start: " + exe)
    def conn(self, rcv=0, mss=0):
        c = socket.socket(); c.settimeout(30)
        if rcv: c.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, rcv)
        if mss and sys.platform != "darwin": c.setsockopt(socket.IPPROTO_TCP, socket.TCP_MAXSEG, mss)  # as over a real network: else this machine itself holds MBs
        c.connect(("127.0.0.1", self.port)); return c
    def __enter__(self): return self
    def __exit__(self, *a): self.p.send_signal(signal.SIGTERM); self.p.wait(20); shutil.rmtree(self.t, ignore_errors=True)
    def cpu(self):
        if sys.platform == "darwin":
            b = (ctypes.c_uint64 * 64)(); ctypes.CDLL("/usr/lib/libproc.dylib").proc_pid_rusage(self.p.pid, 2, ctypes.byref(b))
            tb = (ctypes.c_uint32 * 2)(); ctypes.CDLL(None).mach_timebase_info(tb); return (b[2] + b[3]) * tb[0] / tb[1] / 1e9
        f = open("/proc/%d/stat" % self.p.pid).read().rsplit(")", 1)[1].split(); return (int(f[11]) + int(f[12])) / os.sysconf("SC_CLK_TCK")

def echo(n): return b"POST /echo HTTP/1.1\r\nHost: h\r\nContent-Length: %d\r\n\r\n" % n + b"e" * n
G = b"GET /p/x/y HTTP/1.1\r\nHost: h\r\n\r\n"
bad = []

def half(exe):
    with Svc(exe) as s:
      for what in ("closes its side", "asks to close, sends more"):
        out, worst = [], 0
        for size in (200000, 1000000, 2000000, 2900000):
            for times in (1, 2, 3):
                c = s.conn(4096)
                def send():
                    try:
                        c.sendall(echo(size) * (times - 1))
                        if what[0] == "c": c.sendall(echo(size)); c.shutdown(socket.SHUT_WR)
                        else: c.sendall(echo(size).replace(b"Host: h", b"Host: h\r\nConnection: close") + b"more" * 100)
                    except OSError: pass
                t = threading.Thread(target=send, daemon=True); t.start(); t.join(2); time.sleep(0.3)
                a = s.cpu(); time.sleep(1); u = s.cpu() - a; worst = max(worst, u)
                out.append("%.2f" % u); c.close()
        print("  half, %s: seconds of CPU time in one second, 1, 2 and 3 answers of 0.2 MB, of 1, 2 and 2.9 MB: " % what + " ".join(out), flush=True)
        if worst > 0.15: bad.append("%s: a client that reads nothing and %s costs %.2f s of a second" % (os.path.basename(exe), what, worst))

def many(exe, n):
    with Svc(exe) as s:
        c, out, cs = s.conn(), [], []
        for k in (0, n // 10, n):
            while len(cs) < k: cs.append(s.conn())
            t, u = time.time(), s.cpu()
            for _ in range(3000): c.sendall(G); c.recv(4096)
            out.append("%d idle: %.0f us (CPU %.0f)" % (k, (time.time() - t) / 3000 * 1e6, (s.cpu() - u) / 3000 * 1e6))
        print("  many: one request with " + ", ".join(out), flush=True)

def sockets(p):
    """How many sockets the service has: a client that does not read does not see that its connection is closed."""
    if sys.platform != "darwin": return sum(os.readlink("/proc/%d/fd/%s" % (p.pid, f)).startswith("socket:") for f in os.listdir("/proc/%d/fd" % p.pid))
    b = (ctypes.c_uint32 * 512)(); k = ctypes.CDLL("/usr/lib/libproc.dylib").proc_pidinfo(p.pid, 1, ctypes.c_uint64(0), b, 2048)
    return sum(b[i + 1] == 2 for i in range(0, k // 4, 2))

def slow(exe):
    res, name = {}, os.path.basename(exe)
    def snd(c, req):
        try: c.sendall(req)
        except OSError: pass
    def reader(what, size):  # size bytes a second
        with Svc(exe) as s:
            time.sleep(0.5); none = sockets(s.p); c = s.conn(4096, 536); c.settimeout(0.2); got, end, t0 = 0, "still open", time.time()
            threading.Thread(target=snd, args=(c, echo(2900000) * 2), daemon=True).start()
            while time.time() - t0 < 190:
                time.sleep(1)
                if time.time() - t0 > 3 and sockets(s.p) <= none: end = "closed"; break
                try:
                    if size: got += len(c.recv(size))
                except socket.timeout: pass
                except OSError: end = "reset"; break
            res[what] = (time.time() - t0, got, end); c.close()
    def after():  # 2.9 MB in 130 s, then another request
        with Svc(exe) as s:
            c = s.conn(65536); c.settimeout(5); c.sendall(echo(2900000)); want, n, t0 = 2900000, 0, time.time()
            try:
                while n < want:
                    if time.time() - t0 < 130 * n / want: time.sleep(0.05); continue
                    b = c.recv(20000); n += len(b)
                    if not b: res["after"] = (time.time() - t0, n, "cut off"); return
                c.settimeout(3); time.sleep(3)
                while True:
                    try: c.sendall(G); b = c.recv(65536)
                    except socket.timeout: b = b"timeout"
                    if not b or b"HTTP/1.1 200" in b: break
                res["after"] = (time.time() - t0, n, "used again" if b else "closed right after the answer")
            except OSError: res["after"] = (time.time() - t0, n, "reset")
    ts = [threading.Thread(target=reader, args=x) for x in (("nothing", 0), ("300 bytes a second", 300), ("20 KB a second", 20000))] + [threading.Thread(target=after)]
    for t in ts: t.start()
    for t in ts: t.join()
    for k, v in res.items(): print("  slow, %-18s %5.1f s, %8d bytes read: %s" % (k + ":", *v), flush=True)
    for k in ("nothing", "300 bytes a second"):
        if res[k][2] == "still open": bad.append("%s: %s holds a connection" % (name, k))
    if res["after"][2] != "used again": bad.append("%s: after an answer of 130 s: %s" % (name, res["after"][2]))

a = sys.argv[1:]; n = 2000; only = ""
if "--conns" in a: i = a.index("--conns"); n = int(a[i + 1]); del a[i:i + 2]
if "--only" in a: i = a.index("--only"); only = a[i + 1]; del a[i:i + 2]
soft, hard = resource.getrlimit(resource.RLIMIT_NOFILE)
want = n + 200 if hard == resource.RLIM_INFINITY else min(hard, n + 200)
if soft != resource.RLIM_INFINITY and soft < want: resource.setrlimit(resource.RLIMIT_NOFILE, (want, hard))
def all_of(x):
    if only in ("", "half"): half(x)
    if only in ("", "many"): many(x, n)
if only != "slow":
    for x in a: print(os.path.basename(x), flush=True); all_of(x)
if only in ("", "slow"):
    lock = []
    for x in a:  # at the same time: they only wait
        pid = os.fork()
        if pid == 0:
            r, w = os.pipe(); keep = os.dup(1); os.dup2(w, 1); slow(x); sys.stdout.flush(); os.dup2(keep, 1); os.close(w)
            os.write(1, (os.path.basename(x) + "\n").encode() + os.read(r, 65536) + ("".join("  BAD %s\n" % b for b in bad)).encode()); os._exit(bool(bad))
        lock.append(pid)
    for p in lock:
        if os.waitpid(p, 0)[1]: bad.append("slow")
print("CLIENTS FAILED: " + "; ".join(bad) if bad else "CLIENTS OK"); sys.exit(bool(bad))
