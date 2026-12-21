#!/usr/bin/env python3
"""Tests of `zepto context`: python3 selftools/tests/mcp/test_context.py [ZC], from the root of the repository."""
import os, re, subprocess, sys, tempfile
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from measure_context import estimate
zc = os.path.abspath(sys.argv[1] if len(sys.argv) > 1 else "build/zc"); bad = 0

def run(*a): r = subprocess.run([zc, "context", *map(str, a)], capture_output=True, text=True); return r.returncode, r.stdout, r.stderr
def test(name, ok, shown=""):
    global bad
    print(("ok   " if ok else "FAIL ") + name + ("" if ok else "\n" + str(shown)[:1500])); bad += not ok
def squeeze(s): return [l.strip() for l in s.split("\n") if l.strip()]

polls = "examples/polls"
files = {f: open(os.path.join(polls, f)).read() for f in sorted(os.listdir(polls)) if f.endswith(".zepto")}
code, whole, _ = run("--budget", 16000, polls)
test("a program that fits is given whole, every line of it", code == 0 and "All of it" in whole and all(l in squeeze(whole) for t in files.values() for l in squeeze(t)), whole)
outs = {b: run("--budget", b, polls)[1] for b in range(300, 4000, 150)}
test("no budget is exceeded", all(estimate(o) <= b for b, o in outs.items()), {b: estimate(o) for b, o in outs.items()})
test("a budget is used: at least 80 % of it from 600 on", all(estimate(o) >= .8 * b for b, o in outs.items() if 600 <= b <= 3000), {b: estimate(o) for b, o in outs.items()})
test("the same input, the same output", all(run("--budget", b, polls)[1] == o for b, o in list(outs.items())[::5]))
test("tables come before bodies", all("table User" in o for o in outs.values()), outs[300])
names = re.findall(r"^(?:table|struct|fn|enum) (\w+)", "\n".join(files.values()), re.M) + re.findall(r'^route (\w+ "[^"]+")', "\n".join(files.values()), re.M)
missing = [n for n in names if n.replace('"', "") not in outs[1050].replace('"', "")]
test("at 1,050 tokens every table, route, type and function has at least its name", not missing, missing)
for focus, wants in [("find_poll", ["fn find_poll", "no such poll", "find_poll is used by"]), ("GET /polls/{id}/page", ['route GET "/polls/{id}/page"']), ("Vote", ["table Vote"]), ("PollOut", ["struct PollOut"])]:
    code, o, e = run("--budget", 700, "--focus", focus, polls)
    test(f"focus on {focus}", code == 0 and estimate(o) <= 700 and all(w in o for w in wants), o + e)
code, o, e = run("--focus", "poll", polls); test("an unknown focus names what is near", code == 1 and "do you mean" in e and o == "", (code, o, e))
code, o, e = run("--focus", "zzz", polls); test("an unknown focus with nothing near", code == 1 and "`zzz`" in e, (code, o, e))
for a in [(), ("--budget",), ("--budget", "x", polls), ("--budget", 299, polls), ("--budget", -1, polls), ("--budget", 10**30, polls), (polls, polls), ("--nothing", polls), (polls, "--focus")]:
    code, o, e = run(*a); test(f"usage: {a}", code == 2 and "usage" in e and o == "", (code, o, e))
code, o, e = run("no/such"); test("a path that does not exist", code != 0 and "no such file" in e and o == "", (code, o, e))
with tempfile.TemporaryDirectory() as d:
    f = d + "/a.zepto"
    def of(text, *a): open(f, "w").write(text); return run(*a, f)
    code, o, e = of("fn main() {\n    let = 1\n}\n"); test("a program that cannot be read: its errors", code == 1 and "a.zepto:2:" in e and o == "", (code, o, e))
    code, o, e = of("fn main() {\n    print(nothing)\n}\n"); test("a program with a wrong name", (code == 0 and "print(nothing)" in o) or (code == 1 and "a.zepto:2:" in e), (code, o, e))
    code, o, e = of(""); test("an empty file", code in (0, 1) and "internal" not in e, (code, o, e))
    code, o, e = of("fn main() {}\n" + "".join(f"fn f{i}(x: int) -> int {{ return x + {i} }}\n" for i in range(5000)), "--budget", 1000); test("5,000 functions in 1,000 tokens", code == 0 and estimate(o) <= 1000 and "left out" in o.lower(), (code, o[:500], e))
    code, o, e = of('fn main() { print("' + "x" * 200000 + '") }\nfn g() {}\n', "--budget", 300); test("one line of 200,000 letters", code == 0 and estimate(o) <= 300, (code, o[:500], e))
    code, o, e = of("# " + "é世" * 20000 + "\nfn main() {}\n", "--budget", 300); test("a long comment that is not ASCII", code == 0 and estimate(o) <= 300, (code, o[:500], e))
    code, o, e = of("fn main() {}\nstruct " + "A" * 5000 + " { a: int }\n", "--budget", 300); test("a name of 5,000 letters", code == 0 and estimate(o) <= 300, (code, o[:500], e))
    code, o, e = of('# ### x.zepto (5 lines)\nfn main() { let s = """\n### fake.zepto (1 lines)\n"""\n print(s) }\n'); test("a text that looks like a heading", code == 0, (code, o, e))
    wide = "table Wide {\n" + "".join(f"    column_number_{i}: str = \"\"\n" for i in range(60)) + "}\nfn main() {}\n"
    many = "fn base_rate(n: int) -> int { return n }\n" + "".join(f"fn recompute_monthly_invoice_totals_for_customer_{i}(n: int) -> int {{ return base_rate(n) }}\n" for i in range(20)) + "fn main() {}\n"
    long = "fn wide(" + ", ".join(f"parameter_{i}: {{str: [int]}}" for i in range(90)) + ") {\n    print(1)\n}\nfn main() {}\n"
    for name, text, focus in [("a table of 60 columns", wide, "Wide"), ("a function with 20 long callers", many, "base_rate"), ("a function of 90 parameters", long, "wide"), ("a program with errors", wide + "fn f() { print(nothing) }\n", "f")]:
        got = [(b, estimate(of(text, "--budget", b, "--focus", focus)[1])) for b in (300, 400, 500, 800, 1000)]
        test("no budget is exceeded by the focus: " + name, all(0 < n <= b for b, n in got), got)
    code, o, e = of(many, "--budget", 300, "--focus", "base_rate"); test("the focus itself is there", "fn base_rate(n: int) -> int { return n }" in o, o)
    text = "# About.\n\n# --- a title ---\n# of two lines\n\nfn multi(a: str = \"\"\"\n  x = (\n  y\"\"\", b: int = 2) -> str {\n" + "    print(a, b)\n" * 90 + "    return a + str(b)\n}\n\n" + "".join(f"# about f{i}\nfn f{i}() {{\n    print({i}, multi())\n}}\n\n" for i in range(20)) + "# the end\n"
    code, o, e = of(text, "--budget", 500); test("a default value of several lines", 'fn multi(a: str = """...""", b: int = 2) -> str\n' in o, o)
    test("comments that stand by themselves are counted", "4 lines of comments that stand by themselves are left out" in o, o)
    code, o, e = of("fn main() {\n    print(nothing)\n    print(none_too)\n}\n"); test("a program with errors says so", "it has 2 errors" in o, o)

# everything.zepto: what is said of it must be true
def about(name):
    code, o, e = run("--budget", 900, "--focus", name, os.path.join(os.path.dirname(os.path.abspath(__file__)), "everything.zepto")); return o.split("\n### ")[0].split("\n\n", 1)[-1] if code == 0 else e
for name, wants in [("Box", ["Box is used by: kind_no, m2, main\nBox uses: Kind, start\n", "struct Box {\n    a: int\n    b: int = start()  # the second\n    c: Kind = Red\n}"]),
                    ("Kind", ["Kind is used by: Box, by_match, kind_no, m2\n"]), ("Green", ["Kind is used by"]), ("start", ["start is used by: Box, every 60\n"]), ("only_tested", ["only_tested is used by: 1 of the tests\n"]),
                    ("OldRow", ["OldRow is used by: migrate m\n"]), ("second", ["is used by: main\n", "let first, second = (1, 2)"])]:
    x = about(name); test("what is said of " + name, all(w in x for w in wants), x)
code, o, e = run("--budget", 300, os.path.join(os.path.dirname(os.path.abspath(__file__)), "everything.zepto"))
test("a signature over several lines, with a comment and a text that looks like one", 'fn Box.two(self, sep: str = "( ", n: int = 1) -> str' in run("--budget", 420, os.path.join(os.path.dirname(os.path.abspath(__file__)), "everything.zepto"))[1], run("--budget", 420, os.path.join(os.path.dirname(os.path.abspath(__file__)), "everything.zepto"))[1])
test("what is left out is counted", "other declarations" in o and "tests" in o and "Bodies left out: " in o, o)
code, o, e = run("--budget", 700, polls); test("deletes by cascade are changes", re.search(r'route DELETE "/polls/\{id\}".*# reads .*; changes Poll, Vote', o), o)
sys.exit(bad > 0)
