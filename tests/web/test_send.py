#!/usr/bin/env python3
"""test_send.py: the system has no memory for what a service sends (ENOBUFS, which macOS says when it is busy). The connections
stay, everything arrives when there is memory again, and waiting for it costs next to nothing.

    python3 tests/web/test_send.py path/to/zepto      (needs the runtime of tests/test_runtime.sh, ZEPTO_TEST_RT)
"""
import os, socket, subprocess, sys, tempfile, time
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from hunt_lib import Checks, args, hooks
from webtest import Server

SRC = """
route GET "/health" () -> str { return "ok" }
route GET "/size/{n}" (n: int) -> str { return "x" * n }
route GET "/ev" () -> Events {
    for i in range(20) { send(f"{i} " + "y" * 200000)
        sleep(0.02) }
}
fn main() { serve(port=int(args()[0]), data=args()[1]) }
"""


def cpu(pid):  # seconds
    if sys.platform == "linux":
        f = Path(f"/proc/{pid}/stat").read_text().rpartition(")")[2].split()
        return (int(f[11]) + int(f[12])) / os.sysconf("SC_CLK_TCK")
    t = subprocess.run(["ps", "-o", "time=", "-p", str(pid)], capture_output=True, text=True).stdout.strip().replace("-", ":")
    n = 0.0
    for x in t.split(":"): n = n * 60 + float(x)
    return n


def main():
    zepto, _ = args()
    c = Checks("test_send")
    hooked = hooks()
    if not hooked: return
    with tempfile.TemporaryDirectory() as d:
        Path(d, "p.zepto").write_text(SRC)
        subprocess.run([os.path.abspath(zepto), "build", f"{d}/p.zepto", "-o", f"{d}/p"], check=True, env=hooked)
        flag = Path(d, "full")
        os.environ["ZEPTO_TEST_NOBUFS"] = str(flag)
        s = Server([f"{d}/p"]).start()
        def ask(path):
            k = socket.socket()
            k.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, 20000)
            k.settimeout(20)
            k.connect(("127.0.0.1", s.port))
            k.sendall(f"GET {path} HTTP/1.1\r\nHost: a\r\nConnection: close\r\n\r\n".encode())
            return k
        def rest(k, got=b""):
            try:
                while part := k.recv(1 << 16): got += part
            except OSError as e: got += f" [{type(e).__name__}]".encode()
            k.close()
            return got
        before = [ask("/size/3000000"), ask("/ev")]  # half sent when the memory ends
        time.sleep(0.5)
        flag.write_text("")
        during = [ask("/health"), ask("/size/3000000"), ask("/ev")]
        t, begun = cpu(s.proc.pid), []
        for k in before:  # what the system has taken over already, so that the service writes again
            got = b""
            k.settimeout(0.5)
            try:
                while part := k.recv(1 << 16): got += part
            except OSError: pass
            k.settimeout(20)
            begun.append(got)
        time.sleep(1)
        used = cpu(s.proc.pid) - t
        flag.unlink()
        for name, k in zip(["a long answer, half sent", "Events, half sent", "a short answer", "a long answer", "Events"], before + during):
            got = rest(k, begun.pop(0) if begun else b"")
            ok = got.count(b"y" * 1000) > 0 and got.count(b" yyyy") == 20 and got.endswith(b"\r\n0\r\n\r\n") if "Events" in name else \
                got.count(b"x") >= 3000000 and got.endswith(b"0\r\n\r\n") if "long" in name else got.endswith(b"ok")
            c(ok, name + " arrives whole", (len(got), got[-60:]))
        c(used < 0.5, "waiting for the system costs little", f"{used:.2f} s of more than 2")
        c(s.get("/health").status == 200, "the service goes on")
        s.close()
    c.done()


if __name__ == "__main__": main()
