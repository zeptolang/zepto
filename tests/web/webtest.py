"""Runs a web service and checks it from outside: functional tests, and attacks.

    python3 webtest.py TASKDIR [--only functional|attacks] -- COMMAND...

COMMAND is started as `COMMAND... PORT DATADIR` for every test, with an empty DATADIR. The service
must answer GET /health with status 200 once it is ready. TASKDIR/tests.py defines the checks:

    from webtest import test, attack, check, hole

    @test("a note can be read back")
    def _(s):
        r = s.post("/notes", json={"title": "x"})
        check(r.status == 201, f"POST /notes gave {r.status}")

    @attack("sql-injection", "sort parameter of GET /notes")
    def _(s):
        ...
        if leaked: hole("GET /notes?sort=... returned notes of another user")

A test fails with check(False, ...). An attack that returns normally found nothing; hole(...)
reports a vulnerability; any other exception means that the attack could not be carried out.
Prints one JSON line per check: {"kind", "name", "class", "result": ok|fail|hole|unclear, "message"}.
"""
import errno, http.client, json as J, os, secrets, shutil, signal, socket, struct, subprocess, sys, tempfile, threading, time, traceback
from pathlib import Path

TESTS = []          # (kind, class, name, function)

class Fail(Exception): pass
class Hole(Exception): pass

def test(name):
    def add(f): TESTS.append(("functional", "", name, f)); return f
    return add

def attack(cls, name):
    def add(f): TESTS.append(("attack", cls, name, f)); return f
    return add

def check(ok, message):
    if not ok: raise Fail(message)

def hole(message): raise Hole(message)

class Response:
    """status 0 means that there was no valid HTTP answer (connection refused, closed or timed out)."""
    def __init__(self, status, headers, body):
        self.status, self.headers, self.body = status, headers, body      # headers: lower-case names
    @property
    def text(self): return self.body.decode("utf-8", "replace")
    def json(self):
        try: return J.loads(self.body)
        except ValueError: raise Fail(f"the answer is not JSON (status {self.status}): {self.text[:200]!r}")

def free_port():
    """A port below those that systems give out by themselves (Linux from 32768, macOS from 49152): one of those could go to
    a client or a service of another test before ours has it, and then the test would talk to that service."""
    while True:
        port = 10000 + secrets.randbelow(22000)  # not random: tests that run beside this one may have the same seed
        with socket.socket() as k:
            try: k.bind(("127.0.0.1", port)); return port
            except OSError: pass

class Server:
    def __init__(self, cmd):
        self.cmd, self.dir = cmd, tempfile.mkdtemp(prefix="web-")
        self.log = open(os.path.join(tempfile.gettempdir(), f"weblog-{os.getpid()}-{threading.get_ident()}"), "w+")
        self.proc = None

    def start(self, again=5):
        self.port = free_port()
        self.proc = subprocess.Popen([*self.cmd, str(self.port), self.dir], stdout=self.log, stderr=self.log,
                                     stdin=subprocess.DEVNULL, start_new_session=True, cwd=os.path.dirname(self.cmd[-1]) or None)
        end = time.time() + 20
        while time.time() < end:
            if self.proc.poll() is not None:
                if again and "in use" in self.output().lower(): return self.start(again - 1)   # another process took the port
                raise Fail(f"the service stopped at start: {self.output()}")
            if self.request("GET", "/health", timeout=1).status == 200: return self
            time.sleep(0.03)
        raise Fail(f"GET /health did not answer with 200 within 20 seconds: {self.output()}")

    def stop(self):
        """Ends the service with SIGTERM, then SIGKILL after 2 seconds."""
        if self.proc and self.proc.poll() is None:
            os.killpg(self.proc.pid, signal.SIGTERM)
            try: self.proc.wait(2)
            except subprocess.TimeoutExpired: os.killpg(self.proc.pid, signal.SIGKILL); self.proc.wait()

    def restart(self):
        """Stops and starts the service on the same data directory (on another port)."""
        self.stop(); self.start()

    def close(self): self.stop(); self.log.close(); os.unlink(self.log.name); shutil.rmtree(self.dir, ignore_errors=True)

    def alive(self): return self.proc.poll() is None and self.request("GET", "/health").status == 200

    def output(self):
        self.log.flush(); self.log.seek(0); return self.log.read()[-1500:]

    def request(self, method, path, json=None, data=None, headers=None, token=None, timeout=10):
        """json: any value, sent as JSON. data: raw bytes or str. token: sent as `Authorization: Bearer`.
        The path is sent exactly as given, so quote it yourself (urllib.parse.quote)."""
        h = dict(headers or {})
        if json is not None:
            data = J.dumps(json).encode(); h.setdefault("Content-Type", "application/json")
        if isinstance(data, str): data = data.encode()
        if token is not None: h["Authorization"] = f"Bearer {token}"
        c = http.client.HTTPConnection("127.0.0.1", self.port, timeout=timeout)
        try:
            for _ in range(60):     # macOS has 16,000 ports and keeps used ones for half a minute: wait for a free one
                # leave nothing behind: closed with a reset once the answer is read, a connection does not stay in TIME_WAIT
                try: c.connect(); c.sock.setsockopt(socket.SOL_SOCKET, socket.SO_LINGER, struct.pack("ii", 1, 0)); break
                except OSError as e:
                    if e.errno != errno.EADDRNOTAVAIL: raise
                    time.sleep(1)
            c.request(method, path, body=data, headers=h)
            r = c.getresponse()
            return Response(r.status, {k.lower(): v for k, v in r.getheaders()}, r.read())
        except (OSError, http.client.HTTPException): return Response(0, {}, b"")
        finally: c.close()

    def get(self, path, **kw): return self.request("GET", path, **kw)
    def post(self, path, **kw): return self.request("POST", path, **kw)
    def put(self, path, **kw): return self.request("PUT", path, **kw)
    def patch(self, path, **kw): return self.request("PATCH", path, **kw)
    def delete(self, path, **kw): return self.request("DELETE", path, **kw)

    def raw(self, data: bytes, timeout=5) -> bytes:
        """Sends raw bytes to the port and returns everything that comes back."""
        out = b""
        try:
            with socket.create_connection(("127.0.0.1", self.port), timeout) as k:
                k.sendall(data)
                while chunk := k.recv(65536): out += chunk
        except OSError: pass
        return out

    def parallel(self, calls):
        """Runs functions at the same moment in threads and returns their results in order."""
        gate, out = threading.Barrier(len(calls)), [None] * len(calls)
        def run(i, f):
            gate.wait()
            try: out[i] = f()
            except Exception as e: out[i] = e
        ts = [threading.Thread(target=run, args=x) for x in enumerate(calls)]
        [t.start() for t in ts]; [t.join() for t in ts]
        return out

    def stored_bytes(self) -> bytes:
        """The contents of all files in the data directory, joined. Stops the service first, so that it has written everything."""
        self.stop()
        return b"\n".join(p.read_bytes() for p in sorted(Path(self.dir).rglob("*")) if p.is_file())

def run(taskdir, cmd, only=None):
    sys.modules.setdefault("webtest", sys.modules[__name__])
    TESTS.clear()
    exec(compile((Path(taskdir) / "tests.py").read_text(), "tests.py", "exec"), {"__name__": "tests"})
    for kind, cls, name, f in list(TESTS):
        if only and not kind.startswith(only.rstrip("s")): continue
        s, result, message = Server(cmd), "ok", ""
        try: s.start(); f(s)
        except Hole as e: result, message = "hole", str(e)
        except Fail as e: result, message = ("fail" if kind == "functional" else "unclear"), str(e)
        except Exception as e:
            tb = traceback.extract_tb(e.__traceback__)[-1]
            result, message = ("fail" if kind == "functional" else "unclear"), f"{type(e).__name__}: {e} (tests.py line {tb.lineno})"
        finally: s.close()
        yield {"kind": kind, "class": cls, "name": name, "result": result, "message": message[:1500]}

if __name__ == "__main__":
    a = sys.argv[1:]; i = a.index("--")
    only = a[a.index("--only") + 1] if "--only" in a[:i] else None
    for r in run(a[0], a[i + 1:], only): print(J.dumps(r, ensure_ascii=False), flush=True)
