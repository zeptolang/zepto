"""What is not in a program that does not need it: the built-in types and functions that only a comment or a text names,
and the tests of the program.

    python3 tests/inside.py path/to/zepto
"""
import re, sys, tempfile
from pathlib import Path
import ir

zepto, here, bad = sys.argv[1], Path(__file__).resolve().parent, []
BUILT_IN = {"Response", "Request", "Upload", "Date", "Json"}


def check(ok, what, *more):
    if not ok: bad.append(what); print("FAIL", what, *more)


def built_in(m):
    """Functions that no source of the program declares, and names of built-in types."""
    return sorted(f for f in m.funcs if f not in ("init_globals", "f_main")) + sorted(BUILT_IN & set(m.texts())) + ["$tls"] * ("$tls" in m.syms)


got = built_in(ir.emit(zepto, here / "words.zepto"))
check(got == [], "words.zepto: a word in a comment or a text added built-in text to the program:", got)
with tempfile.TemporaryDirectory() as d:        # the same words as code: then all of it is there
    p = Path(d, "used.zepto")
    p.write_text('''struct Day { at: Date? = none }
fn main() {
    let j: Json = parse_json("1")
    print(j, Response("x"), Day())
    let r = fetch("https://a.test/")
}
route GET "/" (req: Request) -> str { return req.text() }
''')
    got = built_in(ir.emit(zepto, p))
    check({"Json", "Response", "$tls", "m_Request.text"} <= set(got), "a program that uses them has them:", got)

names = [n for f in (here / "testing/shop").glob("*.zepto") for n in re.findall(r'(?m)^test "([^"\\]*)"', f.read_text())]
for test in (False, True):
    m = ir.emit(zepto, here / "testing/shop", test=test)
    functions, texts = [f for f in m.funcs if re.fullmatch(r"test_\d+", f)], [t for t in m.texts() if t in names]
    if test: check(len(functions) >= len(names) == len(texts) > 0, "`zepto test` compiles all tests:", len(functions), len(texts), len(names))
    else: check(not functions and not texts, "tests are in the built program:", functions, texts)
sys.exit(bool(bad))
