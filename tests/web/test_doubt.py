#!/usr/bin/env python3
"""test_doubt.py: what a client hears of a change whose fsync has failed (the runtime of tests/test_runtime.sh, ZEPTO_TEST_RT).

- the cut of the refused lines lasts: 500, and the next change is taken again;
- it does not: a power loss may bring the change back, so nobody can say that it did not happen. The request gets no answer
  and its connection is closed, after the answers that came before it and without those that would come after it; the same
  for a route with Events; later changes answer 503, reads go on. A route that waits in fetch has changed nothing itself: 500.
"""
import os, signal, socket, subprocess, sys, tempfile, time
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from hunt_lib import Checks, args, hooks
from webtest import Server

SRC = """
table Item { name: str unique }
route GET "/health" () -> str { return "ok" }
route GET "/items" () -> [str] { return [i.name for i in Item] }
route GET "/long" () -> str { return "x" * 1000000 }
route POST "/add/{name}" (name: str) -> str { Item.add(name=name)
    return "added " + name }
route GET "/news/{port}" (port: int) -> int {  # a change of somebody else is told to another service (here: itself)
    let n = len(Item)
    fetch(f"http://127.0.0.1:{port}/health")
    return n
}
route GET "/ev/{name}" (name: str) -> Events {
    Item.add(name=name)
    send("one")
    Item.add(name=name + "2")
    send("two")
}
route GET "/nap/{name}" (name: str) -> Events {
    Item.add(name=name)
    sleep(0.3)
    send("late")
}
route POST "/after/{name}" (name: str) -> str { let h = hash_password("a password " + name)
    Item.add(name=name)
    return h[:1] }
route POST "/before/{name}" (name: str) -> str { Item.add(name=name)  # undone and run again: the hash is not ready the first time
    let h = hash_password("a password " + name)
    return h[:1] }
route POST "/login" () -> int { let h = hash_password("only read")
    return len(Item) + len(h[:1]) }
fn main() {
    serve(port=int(args()[0]), data=args()[1])
}
"""
def get(path, close=False): return f"GET {path} HTTP/1.1\r\nHost: a\r\n{'Connection: close' + chr(13) + chr(10) if close else ''}\r\n".encode()
def post(path): return f"POST {path} HTTP/1.1\r\nHost: a\r\nContent-Length: 0\r\n\r\n".encode()
def answers(raw): return [int(a[:3]) for a in raw.split(b"HTTP/1.1 ")[1:]]
def one_turn(s, *raw):  # requests of several connections that the service finds all at once; the status of each answer
    ks = [socket.create_connection(("127.0.0.1", s.port), timeout=20) for _ in raw]
    for k in ks: k.sendall(get("/health")); k.recv(1 << 16)
    s.proc.send_signal(signal.SIGSTOP)
    for k, r in zip(ks, raw): k.sendall(r); time.sleep(0.05)
    s.proc.send_signal(signal.SIGCONT)
    got = [answers(k.recv(1 << 16)) for k in ks]
    for k in ks: k.close()
    return got


LONG = 1000000  # more than the system takes for a client that does not read; behind a longer one the server would not start the next request
def slowly(port, raw):  # how much of the first answer came, and the status of those after it
    with socket.socket() as k:
        k.settimeout(20)
        k.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, 20000)
        k.connect(("127.0.0.1", port))
        k.sendall(raw)
        time.sleep(0.8)
        got = b""
        while part := k.recv(1 << 16): got += part
    first, body = got.split(b"\r\n\r\n", 1)
    return min(len(body), LONG), answers(body[LONG:])


def main():
    zepto, _ = args()
    c = Checks("test_doubt")
    hooked = hooks()
    if not hooked: return
    with tempfile.TemporaryDirectory() as d:
        Path(d, "p.zepto").write_text(SRC)
        subprocess.run([os.path.abspath(zepto), "build", f"{d}/p.zepto", "-o", f"{d}/p"], check=True, env=hooked)
        flag = Path(d, "fail")
        os.environ["ZEPTO_TEST_FSYNC"] = str(flag)
        s = Server([f"{d}/p"]).start()
        kept = []
        def add(name):
            kept.append(name)
            return s.post(f"/add/{name}").status
        c(add("first") == 200, "a row")
        for doubt in (False, True):
            def on_a_bad_disk(raw):
                flag.write_text("" if doubt else "1")   # every fsync fails, or only one
                got = answers(s.raw(raw))
                flag.unlink(missing_ok=True)
                c(add(f"works{len(kept)}") == 200, "the disk works again")
                return got
            how = "every fsync fails" if doubt else "one fsync fails"
            got = on_a_bad_disk(get("/health") + post("/add/a") + get("/items") + get("/items", True))
            c(got == ([200] if doubt else [200, 500, 500, 500]), f"{how}: a change between other requests", got)
            for path in ("/ev/b", "/nap/c"):
                got = on_a_bad_disk(get(path, True))
                c(got == ([] if doubt else [500]), f"{how}: Events after a change, {path}", got)
            got = on_a_bad_disk(post("/add/d") + get("/ev/e") + get("/items", True))
            c(got == ([] if doubt else [500, 500, 200]), f"{how}: a change, then Events, on one connection", got)
            for path in ("/ev/h", "/nap/i"):  # a client that is slow to read: the answer before is not cut off
                flag.write_text("" if doubt else "1")
                got = slowly(s.port, get("/long") + get(path, True))
                flag.unlink(missing_ok=True)
                c(got[0] == LONG and (got[1] == [] if doubt else got[1] == [500]), f"{how}: a long answer before Events, {path}", got)
                c(add(f"works{len(kept)}") == 200, "the disk works again")
            turns = []
            for i in range(3):
                s.get(f"/news/{s.port}")  # so that its connection for fetch is open
                flag.write_text("" if doubt else "1")
                turns.append(one_turn(s, get(f"/news/{s.port}"), post(f"/add/j{i}"), get(f"/news/{s.port}")))
                flag.unlink(missing_ok=True)
                c(add(f"works{len(kept)}") == 200, "the disk works again")
            c(all(t == [[500], [] if doubt else [500], [500]] for t in turns),  # the first waited while the data was read again
              f"{how}: a route that has read the change and waits in fetch", turns)
            for path in ("/after/", "/before/"):
                got = on_a_bad_disk(post(path + f"p{doubt}") + get("/health", True))
                c(got == ([] if doubt else [500, 200]), f"{how}: a password is hashed and a row added, {path}", got)
            flag.write_text("" if doubt else "1")
            got = one_turn(s, post("/login"), post("/add/q"), post("/login"))
            flag.unlink(missing_ok=True)
            c(got == [[200], [] if doubt else [500], [200]], f"{how}: logins that wait for their hash while a change is lost", got)
            c(add(f"works{len(kept)}") == 200, "the disk works again")
            flag.write_text("" if doubt else "1")
            got = [s.get("/items").status, s.post("/add/f").status, s.get("/items").status, s.post(f"/add/g{doubt}").status]
            flag.unlink(missing_ok=True)
            if not doubt: kept.append("gFalse")
            c(got == ([200, 0, 200, 503] if doubt else [200, 500, 200, 200]), f"{how}: one request after the other", got)
            c(add(f"last{doubt}") == 200, "the disk works again")
        c(s.get("/items").json() == kept, "only what was confirmed is there", s.get("/items").json())
        s.restart()
        c(s.get("/items").json() == kept, "also after a restart", s.get("/items").json())
        s.close()
    c.done()


main()
