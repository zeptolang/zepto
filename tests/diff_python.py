"""Expressions that mean the same in Zepto and Python must print the same.

    python3 tests/diff_python.py | zepto run /dev/stdin   (see tests/run.sh)
Run with --expected to print what Python gives.
"""
import random
import sys

r = random.Random(7)
ints = [0, 1, -1, 2, -2, 3, 7, -7, 10, -10, 255, 1000, -12345, 1234567, 2**62, -(2**62), 2**31]
floats = [0.0, 1.0, -1.5, 2.5, 0.1, 3.14159, 1e-5, 123456.789, 1e16, 1e15, -0.5, 2.675, 1e22, 99.995]
E = []
for a in ints:
    for b in [1, 2, 3, -2, -3, 7, 10, -10]:
        E += [f"({a}) // ({b})", f"({a}) % ({b})"]
    for s in ["", "d", "5", "05", "+", "+d", ">8", "<8", "^9", "*^9", ",", "012,", "x", "#x", "08b", "_", "+08d", " ", "=+9", "x>6", "X", "o", ".2f", ".1%", "e", "010.3f"]:
        E.append(f'f"[{{{a}:{s}}}]"' if a >= 0 else f'f"[{{({a}):{s}}}]"')
for a in floats:
    E += [f"round({a})"] * (a < 1e18) + [f"({a})", f"({a}) * 3", f"({a}) % 0.7", f"({a}) // 0.7", f"({a}) ** 2"]
    E += [f"round({a}, {n})" for n in range(4)]
    for s in [".0f", ".1f", ".2f", ".3f", "8.2f", "08.2f", "+.1f", "+09.2f", ",.2f", ".3", ".3g", "g", ".10g", "e", ".2e", "%", ".1%", "12", "<12.1f", "^12.1f", "_.1f", "", ".1", ".5", "012,.1f"]:
        E.append(f'f"[{{({a}):{s}}}]"')
for w in ["hello", "", "a", "Hello World", "héllo", "  x y  ", "123", "aXbXc", "it's"]:
    q = repr(w) if "'" not in w else '"' + w + '"'
    for s in ["", "10", ">10", "^10", "*<10", ".3", "10.2", "^9", "s", ">7s"]:
        E.append(f"f'[{{{q if chr(39) not in q else chr(34) + w + chr(34)}:{s}}}]'" if "'" not in q else f'f"[{{{chr(39) + w + chr(39)}:{s}}}]"' if "'" not in w else f"f\"[{{'x':{s}}}]\"")
    E += [f"{q}.{m}()" for m in "upper lower strip lstrip rstrip split capitalize isdigit isalnum isspace".split() if "é" not in w or not m.startswith("is")]
    E += [f"{q}.center({n})" for n in (4, 9, 10)] + [f"{q}.zfill(7)", f"{q}.split('X')", f"{q}.replace('l', 'LL')", f"{q}.partition('X')", f"{q}.ljust(8, '.')", f"{q}.rjust(8, '.')", f"[{q}]", f"{q} * 3"]
    if "é" not in w:
        E += [f"{q}.find('l')", f"{q}.rfind('l')", f"{q}.count('l')", f"{q}[::-1]", f"{q}[1:]", f"{q}[:3]", f"{q}[-2:]", f"{q}[:-1]", f"{q}[::2]", f"{q}[4:1]"]
E += ["'-42'.zfill(6)", "'ab'.center(5)", "'abc'.center(6)", "'abc'.center(8, '*')", "'a,b,,c'.split(',')", "'a b c d'.split(' ', 2)", "'\\t\\n\"'", "['\\n', 'a\\\\b']"]
L = "[3, 1, 4, 1, 5, 9, 2, 6]"
for a in ["", "0", "2", "7", "20", "-1", "-3", "-20"]:
    for b in ["", "0", "2", "7", "20", "-1", "-3", "-20"]:
        for c in ["", ":2", ":-1", ":-2"]:
            E.append(f"{L}[{a}:{b}{c}]")
E += [f"sorted({L})", f"sorted({L}, reverse=True)", f"sum({L})", f"max({L})", f"{L}.index(4)", f"{L} + [1]", "[1, 2] * 3", "[[1], [2, 3]] < [[1], [3]]", "(1, 'b') < (1, 'c')",
      "(1, 2.5, 'x')", "{1: 'a', 2: 'b'}", "{'a': [1.0, 2.0]}", "[(1, 2), (3, 4)]", "list(range(10, 0, -3))", "list(range(5))", "list(range(3, 3))", "divmod(-7, 3)", "pow(3, 200, 1000007)", "pow(2, 10)",
      "2 ** 3 ** 2", "-2 ** 2", "1 + 2 * 3 - 4 // 3", "7 & 3 | 8 ^ 1", "1 << 4 + 1", "~5", "5 > 3 == True" if False else "5 > 3", "1 < 2 < 3", "not 1 > 2", "3 in [1, 2, 3] and 'a' not in 'bcd'",
      "'abc' < 'abd'", "min(3, 1, 2)", "min('b', 'a')", "abs(-3)", "abs(-2.5)", "ord('a')", "chr(8364)", "len('abc')", "int('42')", "int(' -7 ')", "int('ff', 16)", "float('1.5')", "float('1e3')", "int(3.99)", "int(-3.99)",
      "str(1.0)", "str(12) + 'x'", "10 / 4", "10 / 5", "[x * x for x in range(5) if x % 2 == 0]", "[(x, y) for x in range(2) for y in range(2)]", "', '.join([str(x) for x in range(4)])", "list(zip([1, 2], ['a', 'b']))", "list(enumerate(['a', 'b'], 1))",
      "sorted(['bb', 'a', 'ccc'], key=len)", "any([False, True])", "all([True, False])", "hex(255)", "bin(5)", "oct(8)", "isqrt(17)", "gcd(12, 18)", "floor(-1.5)", "ceil(1.2)", "sqrt(2)", "pi", "exp(1)", "'x' 'y'",
      "1e100", "1.5e-7", "123456789.123", "0.1 + 0.2", "1 / 3", "100000000000000000000 * 3", "100000000000000000000 // 7", "-100000000000000000000 // 7", "-100000000000000000000 % 7", "f'{100000000000000000000:,}'"]

if "--expected" in sys.argv:
    from math import ceil, exp, floor, gcd, isqrt, pi, sqrt  # noqa: F401
    for e in E:
        v = eval(e)
        v = str(v).replace("True", "true").replace("False", "false")
        print(v)
else:
    n = 100  # several functions: one huge function is slow to compile
    chunks = [E[i:i + n] for i in range(0, len(E), n)]
    for i, c in enumerate(chunks):
        print(f"fn part{i}() {{")
        for e in c:
            print("    print(" + e.replace("True", "true").replace("False", "false") + ")")
        print("}")
    print("fn main() {", *[f"    part{i}()" for i in range(len(chunks))], "}", sep="\n")
