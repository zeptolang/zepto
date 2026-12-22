"""A method of a part of a row that only reads may wait (sleep), also if a function in it mentions self and surely ends with it.
One that hands the function on, or changes something, cannot wait in the middle."""
import os, subprocess, sys, tempfile
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from hunt_lib import Checks
from webtest import Server

zepto = os.path.abspath(sys.argv[1])
READS = {
    "called": ("let f = (x: int) => x + self.n", "f(1)"),
    "called in another": ("let f = (x: int) => x + self.n\n        let g = (x: int) => f(x) * 2", "g(1)"),
    "fn that calls itself": ("fn f(x: int) -> int { return if x == 0 { self.n } else { f(x - 1) + 1 } }", "f(3)"),
    "by name to a builtin": ("let f = (x: int) => -x * self.n", "sorted([1, 2, 3], key=f)[0]"),
    "by name to map": ("fn f(x: int) -> int { return x * self.n }", "sum(map(f, [1, 2]))"),
    "a key for max": ("let f = (x: int) => x % self.n", "max(1, 2, key=f)"),
    "written to a builtin": ("let xs = [1, 2, 3]\n        xs.sort(key=x => -x * self.n)", "xs[0]"),
    "called in place": ("let k = (() => self.n)()", "k"),
    "not called": ("fn f() -> int { return self.n }", "self.n"),
}
CHANGES = {
    "handed on": ("let f = () => self.n", "run(f)"),
    "given back by max": ("let f = () => self.n\n        let g = () => 0", "max(f, g, key=h => h())()"),
    "kept by a list": ("let l = [() => self.n]", "l[0]()"),
    "a change": ("let f = () => { self.n += 1 }\n        f()", "self.n"),
}
WANT = {"called": 3, "called in another": 6, "fn that calls itself": 5, "by name to a builtin": 3, "by name to map": 6, "a key for max": 1, "written to a builtin": 3,
        "called in place": 2, "not called": 2}
ways = list({**READS, **CHANGES}.items())
PROG = ("fn run(f: fn() -> int) -> int { return f() }\n\nstruct Box {\n    n: int = 2\n    xs: [int] = [1, 2]\n"
        + "".join(f"\n    fn m{i}(self) -> int {{\n        {a}\n        sleep(0.001)\n        return {b}\n    }}\n" for i, (_, (a, b)) in enumerate(ways))
        + "}\n\ntable Row { box: Box = Box() }\n\n"
        + "".join(f'route GET "/{i}" () -> Events {{ send(str(Row.get(1)!.box.m{i}())) }}\n' for i in range(len(ways)))
        + 'route POST "/new" () { Row.add() }\nroute GET "/box" () -> Box { return Row.get(1)!.box }\nroute GET "/health" () -> str { return "ok" }\n'
        + "fn main() { serve(port=int(args()[0]), data=args()[1]) }\n")


def main():
    c = Checks("11_wait_while_reading")
    with tempfile.TemporaryDirectory(prefix="t11-") as tmp:
        Path(tmp, "p.zepto").write_text(PROG)
        r = subprocess.run([zepto, "build", "p.zepto", "-o", "p"], cwd=tmp, capture_output=True, text=True)
        assert r.returncode == 0, r.stderr
        s = Server([str(Path(tmp, "p"))]).start()
        try:
            s.request("POST", "/new")
            for i, (name, _) in enumerate(ways):
                a = s.get(f"/{i}")
                if name in READS: c((a.status, a.text.strip()) == (200, f"data: {WANT[name]}"), f"{name}: may wait", (a.status, a.text))
                else: c(a.status == 500, f"{name}: may not", (a.status, a.text))
            c(s.get("/box").json() == {"n": 2, "xs": [1, 2]}, "nothing has changed", s.get("/box").text)
            c("`sleep` cannot run in the middle of a change to a row" in s.output(), "the log says why", s.output())
        finally:
            s.close()
        # functions that use one another: the time to compile must not double with every one
        n = 60
        Path(tmp, "p.zepto").write_text("struct Box {\n    n: int = 0\n\n    fn go(self) -> int {\n"
            + "".join(f"        let f{i} = (x: int) => x + self.n" + "".join(f" + f{j}(x)" for j in range(max(0, i - 3), i)) + "\n" for i in range(n))
            + f"        return f{n - 1}(1)\n    }}\n}}\n\ntable Row {{ box: Box = Box() }}\n\nfn main() {{ print(Row.add().box.n) }}\n")
        r = subprocess.run([zepto, "check", "p.zepto"], cwd=tmp, capture_output=True, text=True, timeout=60)
        c(r.returncode == 0, "many functions that use one another", r.stderr)
    c.done()


main()
