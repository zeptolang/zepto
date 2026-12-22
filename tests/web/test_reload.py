"""After a failed fsync the service reads its tables back from the disk. A route that hashes a password
without the lock meanwhile must not go on with the rows it read before (it answered 500 "this row of Item
was deleted"): reading the tables back counts as a change, so the route runs again.

    python3 tests/web/test_reload.py path/to/zepto      (needs the runtime of tests/test_runtime.sh, ZEPTO_TEST_RT)
"""
import os, subprocess, tempfile, threading, time
from hunt_lib import Checks, args, hooks, log_text
from webtest import Server

SRC = '''table Item { name: str, hash: str = "" }

route POST "/items" (name: str = body) -> 201 {str: int} { return {"id": Item.add(name=name).id} }

route POST "/rehash/{id}" (id: int) -> str {
    let it = Item.get(id) ?? fail(404, "no such item")
    let h = hash_password(it.name)
    it.hash = h
    return "ok"
}

route GET "/health" () -> str { return "ok" }

fn main() {
    serve(port=int(args()[0]), data=args()[1])
}
'''


def main():
    zepto, _ = args()
    c = Checks("test_reload")
    hooked = hooks()
    if not hooked:
        return
    with tempfile.TemporaryDirectory() as d:
        open(f"{d}/p.zepto", "w").write(SRC)
        r = subprocess.run([os.path.abspath(zepto), "build", f"{d}/p.zepto", "-o", f"{d}/p"], capture_output=True, text=True, env=hooked)
        assert r.returncode == 0, r.stderr
        flag = f"{d}/fail"
        os.environ["ZEPTO_TEST_FSYNC"] = flag
        s = Server([f"{d}/p"]).start()
        c(s.post("/items", json={"name": "password1"}).status == 201, "a row")
        got = []
        for i in range(12):
            with open(flag, "w") as f: f.write("1")   # one fsync fails
            w = threading.Thread(target=lambda: s.post("/items", json={"name": "x"}))   # its fsync fails: the tables are read back
            t = threading.Thread(target=lambda: got.append(s.post("/rehash/1", timeout=60).status))
            if i % 2:       # the write first: it has finished before the hash starts, its fsync fails during it
                w.start(); time.sleep(0.002); t.start()
            else:           # the hash first
                t.start(); time.sleep(0.01); w.start()
            w.join(); t.join()
            if os.path.exists(flag): os.remove(flag)
            s.post("/items", json={"name": "y"})
        log = log_text(s)
        c("was deleted" not in log, "no route went on with rows from before the tables were read back", log[-1500:])
        c(s.post("/rehash/1", timeout=60).status == 200, "and the route works afterwards")
        s.close()
    c.done()


main()
