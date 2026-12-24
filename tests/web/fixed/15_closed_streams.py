"""Who starts a program may have closed stdin, stdout or stderr (`<&- >&- 2>&-`). The next file or connection that the program opened
got the free number, and what it printed went there: into its own data file, which the next start refused, or to the server that
fetch talks to. All eight ways, in both builds: a service that prints, goes wrong and is started again; a program that writes a
file and one that uses fetch. What is printed must be in the streams that are open, and nowhere else."""
import json, os, shutil, socket, subprocess, sys, tempfile, threading, time, urllib.error, urllib.request
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from hunt_lib import Checks

SRC = """
table Note { text: str }
route POST "/add" (text: str) -> int {
    print("adds " + text)
    eprint("eadds " + text)
    return Note.add(text=text).id
}
route GET "/bad" () -> int {
    let l: [int] = []
    return l[1]
}
route GET "/in" () -> str { return read_all() }
route GET "/all" () -> [str] { return [n.text for n in Note.all()] }
fn main() {
    let a = args()
    print("starts")
    eprint("estarts")
    if a[0] == "serve" {
        serve(port=int(a[1]), data=a[2])
    } else if a[0] == "file" {
        for i in range(20_000) { print("line", i) }  # more than the buffer of print holds
        write_file(a[1], "one\\n")
        eprint("written")
        append_file(a[1], "two\\n")
        print(read_file(a[1]) == "one\\ntwo\\n", read_all() == "")
    } else {
        for i in range(3) {
            print(f"secret {i}", "x" * 70_000)
            eprint(f"esecret {i}")
            print(fetch(a[1]).body)
        }
    }
}
"""
NAMES = ("stdin", "stdout", "stderr")
def eq(what, got, want): c(got == want, what, f"{got!r}, expected {want!r}")
c = Checks("15_closed_streams")


def port():
    with socket.socket() as s: s.bind(("127.0.0.1", 0)); return s.getsockname()[1]


class Run:
    """The program with some of its three streams closed; the open ones are an empty file and two files to look at"""
    def __init__(self, d, prog, closed, *args):
        self.files = [open(f"{d}/{n}", "w+b") for n in NAMES]
        shut = " ".join(f"{i}{'<' if i == 0 else '>'}&-" for i in closed)
        self.p = subprocess.Popen(["sh", "-c", f'exec "$0" "$@" {shut}', prog, *map(str, args)], stdin=self.files[0], stdout=self.files[1], stderr=self.files[2])

    def end(self):
        try: self.p.wait(20)
        except subprocess.TimeoutExpired: self.p.kill(); self.p.wait()
        said = []
        for f in self.files: f.seek(0); said.append(f.read().decode(errors="replace")); f.close()
        return self.p.returncode, said[1], said[2]


def ask(url, data=None):
    for i in range(200):
        try: return urllib.request.urlopen(url, data=data, timeout=10).read().decode()
        except urllib.error.HTTPError as e: return e.code
        except urllib.error.URLError as e:
            if not isinstance(e.reason, ConnectionRefusedError): raise
            time.sleep(0.02)
    return "nobody answers"


def service(d, prog, closed, way):
    data, texts = f"{d}/data", []
    for start in 1, 2, 3:
        at = port(); r = Run(d, prog, closed, "serve", at, data); u = f"http://127.0.0.1:{at}"
        eq(f"{way}: what start {start} finds", ask(u + "/all"), json.dumps(texts, separators=(",", ":")).replace(",", ", "))
        if r.p.poll() is not None: r.end(); return
        eq(f"{way}: a route that fails", ask(u + "/bad"), 500)
        eq(f"{way}: stdin in a route", ask(u + "/in"), "")
        for t in f"a{start}", f"b{start}": ask(f"{u}/add?text={t}", b""); texts.append(t)
        r.p.terminate(); code, out, err = r.end()
        eq(f"{way}: exit status", code, 0)
        eq(f"{way}: stdout", out, "" if 1 in closed else f"starts\nadds a{start}\nadds b{start}\n")
        c(err == "" if 2 in closed else "estarts\n" in err and f"eadds b{start}\n" in err and "index out of range" in err, f"{way}: stderr", err)
        for f in Path(data).iterdir():
            if f.is_file(): c(all(l.startswith("[") for l in f.read_text().splitlines()), f"{way}: foreign lines in {f.name}", [l for l in f.read_text().splitlines() if not l.startswith("[")])


def file(d, prog, closed, way):
    code, out, err = Run(d, prog, closed, "file", f"{d}/x").end()
    eq(f"{way}: a file", (code, Path(d, "x").read_text()), (0, "one\ntwo\n"))
    c(out == "" if 1 in closed else out.startswith("starts\nline 0\n") and out.endswith("line 19999\ntrue true\n"), f"{way}: stdout of file", out[-80:])
    eq(f"{way}: stderr of file", err, "" if 2 in closed else "estarts\nwritten\n")


def fetches(d, prog, closed, way):
    """The server reads everything that comes on its connections, also behind the last request"""
    got, s = [], socket.create_server(("127.0.0.1", 0))
    def talk(k):
        k.settimeout(10); all_ = b""
        try:
            while b := k.recv(65536):
                all_ += b
                if b.endswith(b"\r\n\r\n"): k.sendall(b"HTTP/1.1 200 OK\r\nContent-Length: 6\r\n\r\nanswer")
        except OSError: pass
        got.append(all_)
    def serve():
        while True:
            try: k = s.accept()[0]
            except OSError: return
            t = threading.Thread(target=talk, args=(k,))
            with both: t.start(); ts.append(t)  # the program can have its answers and be gone before `append`
    ts, both = [], threading.Lock(); threading.Thread(target=serve, daemon=True).start()
    code, out, err = Run(d, prog, closed, "fetch", f"http://127.0.0.1:{s.getsockname()[1]}/").end()
    with both: talks = list(ts)
    for t in talks: t.join(20)
    s.close(); sent = b"".join(got)
    eq(f"{way}: fetch", (code, sent.count(b"GET / HTTP/1.1\r\n")), (0, 3))
    c(b"secret" not in sent and b"starts" not in sent, f"{way}: what was printed went to the server", sent[-200:])
    c(out == "" if 1 in closed else out.count("answer\n") == 3, f"{way}: stdout of fetch", out[-80:])
    eq(f"{way}: stderr of fetch", err, "" if 2 in closed else "estarts\nesecret 0\nesecret 1\nesecret 2\n")


zepto = os.path.abspath(sys.argv[1])
ways = [("ordinary", [])]
system = Path(zepto).resolve().parent.parent.joinpath("lib/zepto/TARGET").read_text().strip()
if system == "darwin/amd64": print("left out: --release, it does not know Intel Macs")
elif shutil.which("clang") and (sys.platform == "darwin" or shutil.which("ld.lld")): ways.append(("release", ["--release"]))
else: print("left out: --release, there is no clang here")
with tempfile.TemporaryDirectory() as d:
    Path(d, "p.zepto").write_text(SRC)
    for name, more in ways:
        prog = f"{d}/{name}"
        subprocess.run([zepto, "build", *more, f"{d}/p.zepto", "-o", prog], check=True)
        for n in range(8):
            closed = [i for i in range(3) if n >> i & 1]; way = f"{name}, closed: {' '.join(NAMES[i] for i in closed) or 'nothing'}"
            for part in service, file, fetches:
                with tempfile.TemporaryDirectory() as t: part(t, prog, closed, way)
c.done()
