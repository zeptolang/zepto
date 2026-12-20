"""The line offered for a renamed `unique` column keeps `unique`: written as offered, a second equal value
is still refused with 409. Written without `unique`, the start says that the column is no longer unique.

    python3 tests/web/test_rename_unique.py path/to/zepto
"""
import os, re, subprocess, tempfile
from hunt_lib import Checks, args
from webtest import Server

V1 = '''table U { name: str unique }

route POST "/u" (name: str = body) -> 201 int { return U.add(name=name).id }

route GET "/health" () -> str { return "ok" }

fn main() {
    serve(port=int(args()[0]), data=args()[1])
}
'''


def main():
    zepto, _ = args()
    zepto = os.path.abspath(zepto)
    c = Checks("test_rename_unique")
    with tempfile.TemporaryDirectory() as d:
        def build(name, src):
            open(f"{d}/{name}.zepto", "w").write(src)
            r = subprocess.run([zepto, "build", f"{d}/{name}.zepto", "-o", f"{d}/{name}"], capture_output=True, text=True)
            assert r.returncode == 0, r.stderr
            return f"{d}/{name}"
        renamed = lambda col: V1.replace("name: str unique", col).replace("U.add(name=name)", "U.add(login=name)")
        s = Server([build("v1", V1)]).start()
        c(s.post("/u", json={"name": "ann"}).status == 201, "a row")
        s.stop()
        data = s.dir
        p = subprocess.run([build("bare", renamed("login: str")), "0", data], capture_output=True, text=True, timeout=30)
        m = re.search(r"if it was renamed, write:\s+(.*?)\s{3,}\(", p.stderr)
        c(p.returncode != 0 and m and m.group(1) == "login: str unique was name", "the offered line keeps unique", p.stderr)
        line = m.group(1) if m else "login: str unique was name"
        for name, col in (("offered", line), ("without", "login: str was name")):
            copy = f"{d}/data-{name}"
            subprocess.run(["cp", "-R", data, copy], check=True)
            s2 = Server([build(name, renamed(col))])
            s2.dir = copy
            s2.start()
            second = s2.post("/u", json={"name": "ann"}).status
            out = s2.output()
            s2.stop()
            if name == "offered":
                c(second == 409, "written as offered, a second equal value is refused", second)
            else:
                c(second == 201 and "`U.login` is no longer `unique`" in out, "without unique, the start says so", (second, out[-400:]))
        s.close()
    c.done()


main()
