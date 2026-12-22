"""What a program changes in its tables between two calls of serve() belongs to neither folder: the first request of the second
one wrote deletes of the first folder's rows into the second folder, and rows with the same ids were gone at the next start."""
import http.client, json, os, signal, subprocess, sys, tempfile, time
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from hunt_lib import Checks
from webtest import free_port

zepto = os.path.abspath(sys.argv[1])
PROG = '''table Row { name: str }
table Note { row_id: Row.id cascade, text: str }
route POST "/add" (name: str) -> int {
    let r = Row.add(name=name)
    Note.add(row_id=r.id, text=f"about {name}")
    return r.id
}
route GET "/rows" () -> [str] { return [f"{r.id} {r.name} {Note.count(row_id=r.id)}" for r in Row] }
fn main() {  # PORT FOLDER PORT FOLDER ...: one service after the other, and the rows are deleted in between
    let a = args()
    for i in range(0, len(a), 2) {
        serve(port=int(a[i]), data=a[i + 1])
        for r in Row { r.delete() }
    }
}
'''


def ask(p, port, method, path):
    end = time.time() + 20
    while True:
        try:
            c = http.client.HTTPConnection("127.0.0.1", port, timeout=10)
            c.request(method, path)
            r = c.getresponse()
            return json.loads(r.read())
        except (OSError, http.client.HTTPException):
            if p.poll() is not None or time.time() > end:
                raise
            time.sleep(0.02)


def run(tmp, *steps):
    """Serves the folders one after the other in one program and adds the names to each; gives what each holds at its end."""
    ports = [free_port() for _ in steps]
    p = subprocess.Popen([str(Path(tmp, "p"))] + [str(x) for port, (f, _) in zip(ports, steps) for x in (port, Path(tmp, f))], stderr=subprocess.PIPE)
    try:
        got = []
        for port, (_, names) in zip(ports, steps):
            for n in names:
                ask(p, port, "POST", "/add?name=" + n)
            got.append(ask(p, port, "GET", "/rows"))
            p.send_signal(signal.SIGTERM)
        return got, p.wait(20)
    finally:
        if p.poll() is None:
            p.kill()
        p.communicate()


def main():
    c = Checks("13_second_serve")
    with tempfile.TemporaryDirectory(prefix="t13-") as tmp:
        Path(tmp, "p.zepto").write_text(PROG)
        r = subprocess.run([zepto, "build", "p.zepto", "-o", "p"], cwd=tmp, capture_output=True, text=True)
        assert r.returncode == 0, r.stderr
        b = ["1 one 1", "2 two 1", "3 three 1"]
        got = run(tmp, ("b", ["one", "two", "three"]))
        c(got == ([b], 0), "a folder", got)
        got = run(tmp, ("a", ["x", "y"]), ("b", ["four"]))
        c(got == ([["1 x 1", "2 y 1"], b + ["4 four 1"]], 0), "another folder after it", got)
        got = run(tmp, ("b", []), ("a", []))
        c(got == ([b + ["4 four 1"], ["1 x 1", "2 y 1"]], 0), "both at the next start", got)
    c.done()


main()
