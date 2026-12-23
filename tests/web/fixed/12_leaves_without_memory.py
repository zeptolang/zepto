"""A route that ends early (its client leaves an event stream, a password has to be hashed first, too many passwords wait) allocates
nothing once its frame is gone, nor does the server when a hash is done: with full memory that ended the whole service. The runtime of
tests/test_runtime.sh (ZEPTO_TEST_RT) ends it always then, so each way is needed only once."""
import errno, os, socket, subprocess, sys, tempfile, time
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from hunt_lib import Checks, hooks
from webtest import Server

SRC = """
route GET "/health" () -> str { return "ok" }
route GET "/ev" () -> Events { while true { sleep(0.02) } }
route POST "/login" (password: str) -> int { return len(hash_password(password)) }
fn main() { serve(port=int(args()[0]), data=args()[1]) }
"""


def left(s, request):
    for again in range(100):  # with some hundred connections at once a busy Mac has no port for the next one for a moment
        try: k = socket.create_connection(("127.0.0.1", s.port), timeout=20); break
        except OSError as e:
            if e.errno != errno.EADDRNOTAVAIL or again == 99: raise
            time.sleep(0.05)
    k.sendall(request)
    return k


c, env = Checks("12_leaves_without_memory"), hooks()
if not env: sys.exit()
with tempfile.TemporaryDirectory() as d:
    Path(d, "p.zepto").write_text(SRC)
    subprocess.run([os.path.abspath(sys.argv[1]), "build", f"{d}/p.zepto", "-o", f"{d}/p"], check=True, env=env)
    def way(name, act):
        s = Server([f"{d}/p"]).start()
        try: seen = act(s)
        except OSError as e: seen = repr(e)
        time.sleep(0.2)
        c(s.proc.poll() is None and seen is None, name, (seen, s.output()[-200:]))
        s.close()
    def stream(s):
        k = left(s, b"GET /ev HTTP/1.1\r\nHost: a\r\n\r\n")
        k.recv(100)
        k.close()
    def login(s):
        r = s.post("/login?password=a")
        return None if r.status == 200 else r.status
    def many(s):  # 256 may wait
        ks = [left(s, b"POST /login?password=%d HTTP/1.1\r\nHost: a\r\nContent-Length: 0\r\n\r\n" % i) for i in range(300)]
        for _ in range(20):  # a busy Mac resets a connection that the service has not accepted yet
            try: r = ks[-1].recv(12)
            except ConnectionResetError as e: r = repr(e)
            if r == b"HTTP/1.1 503" or s.proc.poll() is not None: break
            ks.append(left(s, b"POST /login?password=x HTTP/1.1\r\nHost: a\r\nContent-Length: 0\r\n\r\n"))
        for k in ks: k.close()
        return None if r == b"HTTP/1.1 503" else r
    way("a client leaves an event stream", stream)
    way("a password is hashed", login)
    way("more passwords than may wait", many)
c.done()
