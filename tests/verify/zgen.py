#!/usr/bin/env python3
"""Random Zepto programs that aim at what the speedups of 21 Dec 2026 touched (written for the check of that day; shares
nothing with tests/fuzz and tests/native/rand.py).

usage: zgen.py SEED [K]      writes one file with K programs (default 25) to stdout

The file's main runs all K programs, each in its own try; with an argument i it runs program i alone, not caught, so that
the text of the error, the `at` lines and the exit status can be compared too."""
import random, sys

INT = ["0", "1", "2", "3", "5", "7", "8", "10", "31", "63", "64", "65", "97", "100", "255", "256", "1000", "65536", "2147483647", "2147483648",
       "4294967296", "3037000500", "4611686018427387904", "9223372036854775807", "-1", "-2", "-3", "-7", "-64", "-1000", "-2147483648",
       "(-9223372036854775807 - 1)", "-9223372036854775807"]
SMALL = ["0", "1", "2", "3", "4", "5", "6", "7", "9", "12", "-1", "-2", "-5"]
STR = ['""', '"a"', '"b"', '"ab"', '"abc"', '"aab"', '"Hello, World"', '"  x y  "', '"42"', '"-7"', '"3.5"', '"a,b,,c"', '"h\u00e9llo"', '"\u65e5\u672c\u8a9e"',
       '"\\u{1F600}x"', '"AbC dEf"', '"\\t\\n x"', '"\\xff\\x80a"', '"\\0b"', '"12345678"', '"123456789"', '"abcdefghijklmnop"', '"abcdefghijklmnoq"',
       '"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab"', '"\u00c4\u00d6"', '"1e5"', '"0x1f"', '" 9 "', '"9223372036854775808"', '","', '" "', '"\\"q\\""', '"\\xc3"', '"a\\xc3\\xa9"']
FLOAT = ["0.0", "-0.0", "0.5", "1.0", "1.5", "2.5", "0.1", "0.2", "0.3", "2.675", "1.005", "1e-3", "1e3", "123.456", "1e15", "1e16", "1e17", "1e21", "1e22", "1e23",
         "9007199254740993.0", "4503599627370497.5", "1.7976931348623157e308", "5e-324", "2.2250738585072014e-308", "1e-5", "1e-4", "0.0001234", "3.14159",
         "-2.5", "-0.5", "-1e10", "inf", "(-inf)", "(inf - inf)", "1e100", "33.33", "0.045", "9.995", "999999.5", "9.223372036854775e18", "9.3e18"]
FF = [".0f", ".1f", ".2f", ".3f", ".6f", ".10f", ".17f", ".20f", "e", ".0e", ".3e", ".16e", "g", ".1g", ".3g", ".12g", ".17g", "10.2f", "<10.1f", ">+9.2f", "^12.3f", "08.2f", "+.1f",
      ",.2f", ".1%", "%", "", "12", "*^15.4g", "=+12.1f"]
FI = ["d", "5d", "05d", "+d", "x", "X", "o", "b", "#x", "#b", ",", "08x", "<6d", ">6", "^7d", "*^9d", "_", "+08d", " d", "c", ".2f", "e", "012,d"]
FS = ["", "10", "<8", ">8", "^9", "*^11", ".2", "6.3", "_<5", "s", "0<4"]
SEPS = ["", '","', '" "', '"a"', '"ab"', '"\u00e9"', '"a", 1']
TYPES = ["int", "float", "str", "bool", "[int]", "[str]", "[float]", "{str: int}", "{int: int}", "int?", "str?", "(int, str)", "P", "E", "big", "{str: [int]}", "{int}", "[(int, str)]", "[P]"]
WEIGHT = [30, 12, 22, 6, 14, 9, 5, 7, 6, 5, 3, 4, 6, 4, 3, 3, 2, 4, 3]


class Gen:
    def __init__(self, r, pre):
        self.r, self.pre, self.n = r, pre, 0
        self.out, self.ind = [], 1
        self.vars = [[]]      # (name, type)
        self.fixed = set()    # not assigned: loop variables, lists that a loop goes over
        self.loops = 0
        self.fns = []         # (name, params, result, cost)
        self.cost = 1.0
        self.ret = None
        self.guard = r.choice([0.0, 0.5, 0.8, 0.95, 0.95])

    def name(self, k="v"):
        self.n += 1
        return f"{self.pre}{k}{self.n}"

    def emit(self, s): self.out.append("    " * self.ind + s)

    def pick(self, t, mut=False):
        c = [v for s in self.vars for v, u in s if u == t and not (mut and v in self.fixed)]
        return self.r.choice(c[-6:] if self.r.random() < .5 else c) if c else None

    def pred(self, p): return self.r.random() < p

    # ---- expressions ----
    def ex(self, t, d=2):
        r = self.r
        if d <= 0 or self.pred(.18):
            v = self.pick(t)
            if v and self.pred(.8): return v
            return self.lit(t)
        if self.pred(.05):
            return f"(if {self.ex('bool', d - 1)} {{ ({self.ex(t, d - 1)}) }} else {{ ({self.ex(t, d - 1)}) }})"
        if self.pred(.12):
            c = [f for f in self.fns if f[2] == t and self.cost * f[3] < 3e4]
            if c:
                f = r.choice(c)
                self.used = True
                return f"{f[0]}({', '.join(self.ex(p, d - 1) for p in f[1])})"
        m = getattr(self, "x_" + {"int": "int", "float": "float", "str": "str", "bool": "bool", "big": "big"}.get(t, "other"))
        return m(t, d - 1)

    def lit(self, t):
        r = self.r
        c = r.choice
        if t == "int": return c(SMALL if self.pred(.7) else INT)
        if t == "float": return c(FLOAT)
        if t == "str": return c(STR)
        if t == "bool": return c(["true", "false"])
        if t == "big": return c(["big(0)", "big(1)", "big(-7)", "123456789012345678901234567890", "big(9223372036854775807)", "(big(2) ** 64)"])
        if t == "[int]": return "[" + ", ".join(self.lit("int") for _ in range(r.randint(1, 6))) + "]"
        if t == "[str]": return "[" + ", ".join(self.lit("str") for _ in range(r.randint(1, 5))) + "]"
        if t == "[float]": return "[" + ", ".join(self.lit("float") for _ in range(r.randint(1, 5))) + "]"
        if t == "{str: int}": return "{" + ", ".join(f"{k}: {self.lit('int')}" for k in r.sample(STR, r.randint(1, 5))) + "}"
        if t == "{int: int}": return "{" + ", ".join(f"{k}: {self.lit('int')}" for k in r.sample(SMALL, r.randint(1, 5))) + "}"
        if t == "int?": return c([f"parse_int({c(STR)})", f"({{1: 2, 3: 4}}).get({self.lit('int')})"])
        if t == "str?": return f"({{1: \"one\", 3: \"\"}}).get({self.lit('int')})"
        if t == "(int, str)": return f"({self.lit('int')}, {self.lit('str')})"
        if t == "P": return f"P({self.lit('int')}, {self.lit('str')}, {self.lit('float')})"
        if t == "E": return c(["Nil", f"One({self.lit('int')})", f"Two({self.lit('str')}, {self.lit('float')})"])
        if t == "{str: [int]}": return f"{{{c(STR[1:4])}: {self.lit('[int]')}, \"k\": {self.lit('[int]')}}}"
        if t == "{int}": return "{" + ", ".join(r.sample(SMALL, r.randint(1, 5))) + "}"
        if t == "[(int, str)]": return "[" + ", ".join(self.lit("(int, str)") for _ in range(r.randint(1, 5))) + "]"
        if t == "[P]": return "[" + ", ".join(self.lit("P") for _ in range(r.randint(1, 4))) + "]"
        raise Exception(t)

    def idx(self, d, n):
        """An index that is often right."""
        return self.r.choice([lambda: self.ex("int", d), lambda: f"abs({self.ex('int', 0)} % 5)", lambda: f"({self.ex('int', 0)} & 3)",
                              lambda: self.r.choice(["0", "1", "2", "-1", "-2"]), lambda: f"(len({n}) - 1)", lambda: f"(len({n}) // 2)", lambda: f"(abs({self.ex('int', 0)} % 1000) % max(1, len({n})))"])()

    def x_int(self, t, d):
        e, r = self.ex, self.r
        def at():
            v = self.pick("[int]")
            return f"{v}[{self.idx(d, v)}]" if v else e("[int]", d) + "[0]"
        def mat():
            m, k = r.choice([("{str: int}", "str"), ("{int: int}", "int")])
            return f"{e(m, 0)}" + r.choice([f"[{e(k, d)}]", f".get({e(k, d)}, {e('int', d)})", f".get({e(k, d)}, 0)"])
        return r.choice([
            lambda: f"({e('int', d)} {r.choice('+-*')} {e('int', d)})", lambda: f"({e('int', d)} {r.choice('+-*')} {e('int', d)})",
            lambda: f"({e('int', d)} {r.choice(['//', '%'])} {e('int', d)})", lambda: f"({e('int', d)} % {r.choice(['7', '10', '1000', '13', '-3', '64'])})",
            lambda: f"({e('int', d)} {r.choice('&|^')} {e('int', d)})", lambda: f"({e('int', d)} {r.choice(['<<', '>>'])} {r.choice(['1', '2', '3', '31', '62', '63', '64', '(' + e('int', 0) + ' % 66)'])})",
            lambda: f"({e('int', 0)} ** {r.choice(['0', '1', '2', '3', '5', '(' + e('int', 0) + ' % 7)'])})", lambda: f"(-{e('int', 0)})", lambda: f"(~{e('int', d)})", lambda: f"abs({e('int', d)})",
            lambda: f"{r.choice(['min', 'max'])}({e('int', d)}, {e('int', d)})", lambda: f"len({e(r.choice(['str', '[int]', '{str: int}', '[str]', '{int}']), d)})",
            lambda: f"{e('str', d)}.{r.choice(['find', 'rfind', 'count'])}({e('str', 0)})", at, at, mat, mat,
            lambda: f"{r.choice(['trunc_div', 'trunc_mod', 'gcd'])}({e('int', d)}, {e('int', d)})", lambda: f"({e('int?', d)} ?? {e('int', d)})", lambda: f"{e('int?', 0)}!",
            lambda: f"int({e('str', 0)})", lambda: f"int({e('float', d)})", lambda: f"{r.choice(['round', 'floor', 'ceil'])}({e('float', d)})", lambda: f"sum({e('[int]', d)})",
            lambda: f"{r.choice(['min', 'max'])}({e('[int]', d)})", lambda: f"{e('P', 0)}.a", lambda: f"{e('(int, str)', 0)}[0]", lambda: f"ord({e('str', 0)})",
            lambda: f"{e('[int]', 0)}.{r.choice(['count', 'index'])}({e('int', 0)})", lambda: f"(match {e('E', d)} {{ One(n) => n, Two(s, _) => len(s), Nil => {e('int', 0)} }})",
            lambda: f"int({e('str', 0)}, {r.choice(['16', '2', '8', '36'])})", lambda: f"sum([q * {r.choice(['2', '3', '-1'])} for q in {e('[int]', d)} if q {r.choice(['>', '<', '!='])} {e('int', 0)}])",
            lambda: f"isqrt({e('int', d)})", lambda: f"divmod({e('int', d)}, {e('int', d)})[{r.choice('01')}]", lambda: f"int({e('big', d)})", lambda: f"wrap64({e('big', d)})",
            lambda: f"pow({e('int', 0)}, abs({e('int', 0)} % 9), 1000003)"])()

    def x_float(self, t, d):
        e, r = self.ex, self.r
        return r.choice([
            lambda: f"({e('float', d)} {r.choice('+-*/')} {e('float', d)})", lambda: f"({e('float', d)} {r.choice('+-*')} {e('float', d)} * {e('float', 0)})", lambda: f"({e('int', d)} / {e('int', d)})",
            lambda: f"float({e('int', d)})", lambda: f"float({e('str', 0)})", lambda: f"(parse_float({e('str', 0)}) ?? {e('float', 0)})", lambda: f"round({e('float', d)}, {r.choice(['0', '1', '2', '3', '10', '-2', '17'])})",
            lambda: f"abs({e('float', d)})", lambda: f"(-{e('float', d)})", lambda: f"sqrt({e('float', d)})", lambda: f"{r.choice(['min', 'max'])}({e('float', d)}, {e('float', d)})",
            lambda: f"sum({e('[float]', d)})", lambda: f"{e('P', 0)}.f", lambda: f"{e('[float]', 0)}[{r.choice(SMALL)}]", lambda: f"({e('float', d)} {r.choice(['//', '%'])} {e('float', d)})",
            lambda: f"({e('float', 0)} ** {r.choice(['2.0', '0.5', '-1.0', '3.0'])})", lambda: f"float({e('big', 0)})"])()

    def x_str(self, t, d):
        e, r = self.ex, self.r
        def at():
            v = self.pick("str")
            return f"{v}[{self.idx(d, v)}]" if v else '"abc"[1]'
        o = lambda: r.choice(["", "0", "1", "2", "3", "-1", "-2", "7", "8", e("int", 0)])
        return r.choice([
            lambda: f"({e('str', d)} + {e('str', d)})", lambda: f"({e('str', d)} + {e('str', 0)} + {e('str', 0)})", at, at, at, lambda: f"{e('str', d)}[{o()}:{o()}]", lambda: f"{e('str', d)}[::{r.choice(['-1', '2', '-2', '3'])}]",
            lambda: f"({e('str', 0)} * ({e('int', 0)} % 5))", lambda: f"str({e(r.choice(TYPES), d)})", lambda: f"{e('str', d)}.{r.choice(['upper', 'lower', 'strip', 'lstrip', 'rstrip'])}()",
            lambda: f"{e('str', d)}.{r.choice(['strip', 'lstrip', 'rstrip', 'removeprefix', 'removesuffix'])}({e('str', 0)})", lambda: f"{e('str', d)}.replace({e('str', 0)}, {e('str', 0)})",
            lambda: f"{e('str', 0)}.join({e('[str]', d)})", lambda: self.fstr(d), lambda: self.fstr(d), lambda: f"{e('str', 0)}.{r.choice(['ljust', 'rjust', 'center', 'zfill'])}({r.choice(['0', '3', '8', '12'])})",
            lambda: f"{e('[str]', 0)}[{r.choice(SMALL)}]", lambda: f"{e('P', 0)}.s", lambda: f"{e('(int, str)', 0)}[1]", lambda: f"({e('str?', d)} ?? {e('str', 0)})", lambda: f"chr({r.choice(['97', '233', '8364', '128512', '(97 + ' + e('int', 0) + ' % 26)', e('int', 0)])})",
            lambda: f"bytes({e('str', d)}.bytes()[{o()}:])", lambda: f"to_json({e(r.choice(['int', 'str', '[int]', '[str]', 'P', '{str: int}', 'bool', '[P]', 'E', '(int, str)', 'int?']), d)})"])()

    def fstr(self, d):
        r = self.r
        ps = []
        for _ in range(r.randint(1, 3)):
            t, fs = r.choice([("int", FI), ("float", FF), ("float", FF), ("str", FS), ("int", [""])])
            v = self.pick(t)
            if not v:
                v = self.name()
                self.pending.append((v, t))
            f = r.choice(fs)
            ps.append(f"{{{v}:{f}}}" if f else f"{{{v}}}")
        return 'f"' + r.choice(["", "x ", "\u00e9=", "{{"]) + r.choice([" ", "|", ""]).join(ps) + '"'

    def x_bool(self, t, d):
        e, r = self.ex, self.r
        cmp = lambda: r.choice(["==", "!=", "<", "<=", ">", ">="])
        def sidx():
            a, b = self.pick("str"), self.pick("str")
            if not a: return "true"
            i = lambda n: self.idx(d, n)
            return r.choice([f"({a}[{i(a)}] {r.choice(['==', '!='])} {b}[{i(b)}])", f"({a}[{i(a)}] {cmp()} {b}[{i(b)}])", f"({a}[{i(a)}] {r.choice(['==', '!='])} {r.choice(STR)})", f"({r.choice(STR)} {r.choice(['==', '!='])} {a}[{i(a)}])",
                             f"({a}[{r.choice(['-1', '-2', '-3'])}] == {b})", f"({b} == {a}[{i(a)}])", f"({b}[{i(b)}] in {r.choice(STR)})"])
        return r.choice([sidx, sidx, sidx,
            lambda: f"({e('int', d)} {cmp()} {e('int', d)})", lambda: f"({e('float', d)} {cmp()} {e('float', d)})", lambda: f"({e('str', d)} {cmp()} {e('str', d)})", lambda: f"({e('[int]', d)} {cmp()} {e('[int]', d)})",
            lambda: f"({e('(int, str)', d)} {cmp()} {e('(int, str)', d)})", lambda: f"({e('bool', d)} {r.choice(['and', 'or'])} {e('bool', d)})", lambda: f"(not {e('bool', d)})", lambda: f"({e('str', 0)} in {e('str', d)})",
            lambda: f"({e('str', 0)} {r.choice(['in', 'not in'])} {e('str', 0)}.lower())", lambda: f"({e('int', 0)} in {e(r.choice(['[int]', '{int}', '{int: int}']), d)})", lambda: f"({e('str', 0)} in {e(r.choice(['[str]', '{str: int}']), d)})",
            lambda: f"{e('str', d)}.{r.choice(['startswith', 'endswith'])}({e('str', 0)})", lambda: f"{e('str', d)}.{r.choice(['isdigit', 'isalpha', 'isspace', 'isupper', 'islower', 'isalnum'])}()",
            lambda: f"({e('int?', d)} {r.choice(['==', '!='])} none)", lambda: f"({e('int', 0)} {r.choice(['<', '<='])} {e('int', 0)} {r.choice(['<', '<='])} {e('int', 0)})", lambda: f"({e('E', d)} == {e('E', d)})",
            lambda: f"({e('big', d)} {cmp()} {e('big', d)})", lambda: f"({e('[(int, str)]', 0)} == {e('[(int, str)]', 0)})", lambda: f"({e('{str: int}', 0)} == {e('{str: int}', 0)})"])()

    def x_big(self, t, d):
        e, r = self.ex, self.r
        return r.choice([lambda: f"({e('big', d)} {r.choice('+-*')} {e('big', d)})", lambda: f"big({e('int', d)})", lambda: f"({e('big', d)} {r.choice(['//', '%'])} {e('big', 0)})", lambda: f"(-{e('big', 0)})", lambda: f"({e('big', 0)} >> 3)"])()

    def x_other(self, t, d):
        e, r = self.ex, self.r
        o = lambda: r.choice(["", "0", "1", "2", "-1", "-2", "9"])
        L = []
        if t in ("[int]", "[str]", "[float]", "[(int, str)]"):
            el = t[1:-1]
            L += [lambda: f"{e(t, d)}[{o()}:{o()}]", lambda: f"{e(t, d)}[::{r.choice(['-1', '2', '-2'])}]", lambda: f"({e(t, 0)} + {e(t, 0)})", lambda: f"sorted({e(t, d)})", lambda: f"sorted({e(t, d)}, reverse=true)",
                  lambda: f"{e(t, 0)}.copy()", lambda: f"[{', '.join(e(el, d) for _ in range(r.randint(1, 4)))}]", lambda: f"reversed({e(t, 0)})", lambda: f"({e(t, 0)} * {r.choice(['0', '1', '2', '3'])})",
                  lambda: f"[{self.wrap(el, 'q')} for q in {e(t, d)}]", lambda: f"[q for q in {e(t, d)} if q {r.choice(['<', '>=', '!='])} {e(el, 0)}]"]
        if t == "[int]": L += [lambda: f"{e('str', d)}.bytes()", lambda: f"list(range({r.choice(['0', '1', '5', '9'])}))", lambda: f"list(range({r.choice(SMALL)}, {r.choice(SMALL)}, {r.choice(['1', '2', '-1', '-3'])}))", lambda: f"{e('{int: int}', 0)}.{r.choice(['keys', 'values'])}()",
                              lambda: f"sorted({e('[int]', d)}, key=q => {r.choice(['-q', 'q % 3', 'q % 7 - 3', '(q % 2, -q)', 'str(q)', 'float(q)', 'q & 1 == 0'])}{r.choice(['', ', reverse=true'])})" if r.random() < .8 else f"list({e('{int}', 0)})"]
        if t == "[str]": L += [lambda: f"{e('str', d)}.split({r.choice(SEPS)})", lambda: f"list({e('str', d)})", lambda: f"{e('str', d)}.splitlines()", lambda: f"{e('{str: int}', 0)}.keys()", lambda: f"[str(q) for q in {e('[int]', d)}]",
                              lambda: f"sorted({e('[str]', d)}, key=q => {r.choice(['len(q)', '(len(q), q)', '(-len(q), q)', 'q.lower()', 'q[::-1]'])}{r.choice(['', ', reverse=true'])})"]
        if t == "[float]": L += [lambda: f"[q / {e('int', 0)} for q in {e('[int]', d)}]", lambda: f"sorted({e('[float]', d)}, key=q => {r.choice(['-q', 'abs(q)', 'q'])})"]
        if t == "[(int, str)]": L += [lambda: f"enumerate({e('[str]', d)})", lambda: f"zip({e('[int]', d)}, {e('[str]', d)})", lambda: f"sorted({e(t, d)}, key=q => {r.choice(['q[0]', 'q[1]', '(q[1], -(q[0] % 1000))', '-(q[0] % 100)', 'q[0] % 2 == 0', '(q[0] % 3, q[1])'])}{r.choice(['', ', reverse=true'])})"]
        if t == "{str: int}": L += [lambda: f"{{q: len(q) for q in {e('[str]', d)}}}", lambda: f"{e(t, 0)}.copy()", lambda: f"{{str(q): q for q in {e('[int]', d)}}}"]
        if t == "{int: int}": L += [lambda: f"{{q: {self.wrap('int', 'q')} for q in {e('[int]', d)}}}", lambda: f"{e(t, 0)}.copy()"]
        if t == "{int}": L += [lambda: f"set({e('[int]', d)})", lambda: f"({e(t, 0)} {r.choice('|&-^')} {e(t, 0)})"]
        if t == "{str: [int]}": L += [lambda: f"{{q: [len(q)] for q in {e('[str]', d)}}}"]
        if t == "int?": L += [lambda: f"parse_int({e('str', d)})", lambda: f"{e('{str: int}', 0)}.get({e('str', d)})", lambda: f"{e('{int: int}', 0)}.get({e('int', d)})", lambda: f"(if {e('bool', d)} {{ none }} else {{ {self.lit('int?')} }})"]
        if t == "str?": L += [lambda: self.lit(t)]
        if t == "(int, str)": L += [lambda: f"({e('int', d)}, {e('str', d)})", lambda: f"{e('[(int, str)]', 0)}[{r.choice(SMALL)}]"]
        if t == "P": L += [lambda: f"P({e('int', d)}, {e('str', d)}, {e('float', d)})", lambda: f"{e(t, 0)}.copy()", lambda: f"{e('[P]', 0)}[{r.choice(SMALL)}]"]
        if t == "E": L += [lambda: f"One({e('int', d)})", lambda: f"Two({e('str', d)}, {e('float', d)})"]
        if t == "[P]": L += [lambda: f"[P(q, str(q)) for q in {e('[int]', d)}]", lambda: f"sorted({e(t, d)}, key=q => {r.choice(['q.a', '-(q.a % 1000)', 'q.s', '(q.s, q.a)', 'q.f', '(q.a % 2, q.s)'])}{r.choice(['', ', reverse=true'])})", lambda: f"{e(t, 0)}.copy()"]
        return r.choice(L)()

    def wrap(self, t, q):
        r = self.r
        if t == "int": return r.choice([f"{q} * 2", f"{q} % 5", f"{q} + 1", f"{q} // 3", f"{q} * {q}"])
        if t == "str": return r.choice([f"{q} + \"!\"", f"{q}.upper()", f"{q}[:2]", f"{q}[0]", f"{q} + {q}"])
        if t == "float": return r.choice([f"{q} * 0.5", f"{q} + 1.0", f"round({q}, 1)"])
        return f"({q}[0], {q}[1] + \"~\")"

    # ---- statements ----
    pending = None

    def full(self, t, d=2):
        """An expression; the variables that its f-strings asked for are declared first."""
        self.pending = []
        s = self.ex(t, d)
        while self.pending:
            v, u = self.pending.pop()
            self.emit(f"let {v}: {u} = {self.lit(u)}")
            self.vars[-1].append((v, u))
        return s

    def declare(self, t=None, d=2):
        t = t or self.r.choices(TYPES, WEIGHT)[0]
        s = self.full(t, d)
        v = self.name()
        if self.pred(self.guard):  # most programs must not stop at their first error
            x = self.name("e")
            self.emit(f"let {v}: {t} = {self.lit(t)}")
            self.emit(f"try {{ {v} = {s} }} catch {x} {{ print({x}) }}")
        else: self.emit(f"let {v}: {t} = {s}")
        self.vars[-1].append((v, t))
        return v

    def cap(self, t, s):
        """Values must not double in every round of a loop."""
        if self.loops and t == "str" or t.startswith("[") and self.loops: return f"({s})[:40]"
        if self.loops and t == "big": return f"(({s}) % 1000000000000000000000000000057)"
        return s

    def block(self, n, first=()):
        self.vars.append(list(first))
        self.ind += 1
        for _ in range(n): self.stmt()
        self.ind -= 1
        self.vars.pop()

    def show(self, vs):
        for i in range(0, len(vs), 5): self.emit(f"print({', '.join(vs[i:i + 5])}, sep=\"|\")")

    def stmt(self):
        if self.ind > 2 or not self.pred(self.guard): return self.stmt1()
        at, seen = len(self.out), len(self.vars[-1])
        self.stmt1()
        if len(self.vars[-1]) == seen and at < len(self.out) and not self.out[at].lstrip().startswith("try"):
            self.out[at:] = ["    " * self.ind + "try {"] + ["    " + x for x in self.out[at:]] + ["    " * self.ind + "} catch e { print(\"stmt\", e) }"]

    def stmt1(self):
        r = self.r
        k = r.choices(["let", "set", "op", "print", "if", "for", "while", "try", "list", "map", "struct", "sidx", "fail", "loopidx", "sort", "narrow", "exit", "mapup", "lam", "many"],
                      [16, 12, 10, 7, 9, 9, 3, 9, 9, 9, 5, 5, 1.5, 7, 3, 4, 2, 6, 3, 1.2])[0]
        deep = self.ind > 5
        if deep and k in ("if", "for", "while", "try", "loopidx", "narrow", "many"): k = "let"
        if k == "let": self.declare()
        elif k == "set":
            t = r.choices(TYPES, WEIGHT)[0]
            s = self.full(t)
            v = self.pick(t, True)
            if v: self.emit(f"{v} = {self.cap(t, s)}")
            else: self.declare(t)
        elif k == "op":
            t = r.choice(["int", "int", "int", "float", "str", "big"])
            s = self.full(t, 1)
            v = self.pick(t, True)
            if not v: self.declare(t); return
            if t == "str":
                self.emit(f"{v} += {s}")
                if self.loops: self.emit(f"{v} = {v}[-60:]")
            elif t == "big": self.emit(f"{v} {r.choice(['+=', '-='])} {s}")
            elif t == "float": self.emit(f"{v} {r.choice(['+=', '-=', '*=', '/='])} {s}")
            else: self.emit(f"{v} {r.choice(['+=', '-=', '*=', '//=', '%=', '&=', '|=', '^='])} {s}")
        elif k == "print": self.emit_print()
        elif k == "if":
            self.emit(f"if {self.full('bool')} {{")
            self.block(r.randint(1, 3))
            if self.pred(.3):
                p, self.pending = self.pending, []
                s = self.ex("bool", 1)
                if not self.pending: self.emit(f"}} elif {s} {{"); self.block(r.randint(1, 2))
                self.pending = p
            if self.pred(.5): self.emit("} else {"); self.block(r.randint(1, 3))
            self.emit("}")
        elif k == "for":
            if self.loops >= 2 or self.cost > 2e3: self.declare(); return
            w = r.randint(0, 6)
            i = self.name("i")
            n = r.choice([2, 3, 8, 15, 30])
            old, fx = self.cost, set(self.fixed)
            self.cost *= n
            if w <= 2:
                rg = r.choice([f"range({n})", f"range({r.choice(SMALL)}, {n})", f"range({n}, {r.choice(SMALL)}, -{r.choice('123')})", f"range(0, {n}, {r.choice('123')})"])
                head, first = f"for {i} in {rg} {{", [(i, "int")]
            elif w == 3:
                v = self.pick("[int]") or self.declare("[int]")
                self.fixed.add(v)
                head, first = f"for {i} in {v} {{", [(i, "int")]
            elif w == 4:
                j = self.name("j")
                v = self.pick("[str]") or self.declare("[str]")
                self.fixed.add(v)
                head, first = f"for {i}, {j} in enumerate({v}) {{", [(i, "int"), (j, "str")]
            elif w == 5:
                v = self.pick("str") or self.declare("str")
                head, first = f"for {i} in {v}[:30] {{", [(i, "str")]
            else:
                j = self.name("j")
                v = self.pick("{str: int}") or self.declare("{str: int}")
                head, first = f"for {i}, {j} in {v}.items()[:30] {{", [(i, "str"), (j, "int")]
            self.fixed.add(i)
            self.emit(head)
            self.loops += 1
            self.block(r.randint(1, 4), first)
            self.loops -= 1
            self.emit("}")
            self.cost, self.fixed = old, fx
        elif k == "while":
            if self.loops >= 2: self.declare(); return
            i = self.name("w")
            n = r.randint(2, 12)
            self.emit(f"let {i} = 0")
            c = self.full("bool", 1)
            self.fixed.add(i)
            self.emit(f"while {i} < {n} and {c} {{")
            self.vars[-1].append((i, "int"))
            self.emit(f"    {i} += 1")
            old = self.cost
            self.cost *= n
            self.loops += 1
            self.block(r.randint(1, 3))
            self.loops -= 1
            self.cost = old
            self.emit("}")
        elif k == "try":
            self.emit("try {")
            self.block(r.randint(1, 5))
            if self.pred(.15): self.emit(f"    fail(f\"own {{{self.pick('int') or '1'}}}\")")
            e = self.name("e")
            self.emit(f"}} catch {e} {{")
            self.emit(f"    print(\"caught\", {e})")
            self.block(r.randint(0, 3), [(e, "str")])
            if self.pred(.1): self.emit(f"    fail(\"again \" + {e})")
            self.emit("}")
        elif k == "list":
            t = r.choice(["[int]", "[int]", "[str]", "[float]", "[(int, str)]"])
            el = t[1:-1]
            s, i = self.full(el, 1), None
            v = self.pick(t, True)
            if not v: self.declare(t); return
            i = r.choice(["0", "1", "-1", "2", f"(len({v}) - 1)", f"(len({v}) // 2)", self.pick("int") or "3"])
            self.emit(r.choice([f"{v}.append({s})", f"{v}[{i}] = {s}", f"{v}[{i}] = {s}", f"{v}.insert({i}, {s})", f"{v}.pop()", f"{v}.pop(0)", f"{v}.pop({i})", f"{v}.remove({s})", f"{v}.reverse()", f"{v}.extend({v}[:3])", f"{v}.clear()"]))
        elif k in ("map", "mapup"):
            t = r.choice(["{str: int}", "{int: int}"])
            key = "str" if "str" in t else "int"
            ks, x = self.full(key, 1), self.full("int", 1)
            v = self.pick(t, True)
            if not v: self.declare(t); return
            if k == "mapup":
                self.emit(r.choice([f"{v}[{ks}] = {v}.get({ks}, {x}) + 1", f"{v}[{ks}] = {v}.get({ks}, 0) + {x}", f"{v}[{ks}] += {x}", f"{v}[{ks}] = {v}[{ks}] * {x}", f"{v}[{ks}] = {x} - {v}.get({ks}, 1)", f"{v}[{ks}] = max({v}.get({ks}, 0), {x})", f"{v}[{ks}] //= {x}"]))
            else:
                self.emit(r.choice([f"{v}[{ks}] = {x}", f"print({v}.pop({ks}))", f"print({v}.setdefault({ks}, {x}))", f"{v}.update({v}.copy())", f"{v}.clear()", f"print({v}.pop({ks}, {x}))", f"{v}[{ks}] = {x}"]))
        elif k == "struct":
            f, t = r.choice([("a", "int"), ("s", "str"), ("f", "float")])
            s = self.full(t, 1)
            v = self.pick("P") or self.declare("P")
            self.emit(r.choice([f"{v}.{f} = {self.cap(t, s)}", f"{v}.{f} = {self.cap(t, s)}", f"{v}.t.append({self.full('int', 1)})", f"{v}.t[0] += 1", f"{v}.a += 1"]))
        elif k == "sidx":
            s = self.full("bool", 1)
            a, i = self.pick("str"), self.name("i")
            if not a or self.loops >= 2: self.declare("str"); return
            b = self.pick("str")
            c = self.name("n")
            x = r.choice([f"{a}[{i}] == {b}[{i}]", f"{a}[{i}] == {r.choice(STR)}", f"{b} == {a}[{i}]", f"{a}[{i}] < {b}[-1]", f"{a}[{i}] == {a}[len({a}) - 1 - {i}]", f"{a}[{i}] != {b}[{i} + 1]"])
            self.emit(f"let {c} = 0")
            self.emit(f"for {i} in range(min(200, len({a}))) {{")
            self.emit(f"    if {x} {{ {c} += 1 }}" + (f" elif {s} {{ {c} += 100 }}" if self.pred(.3) else ""))
            self.emit("}")
            self.vars[-1].append((c, "int"))
        elif k == "loopidx":
            if self.loops >= 2: self.declare("[int]"); return
            v = self.pick("[int]", True) or self.declare("[int]")
            w = self.pick("[int]") or v
            i, acc = self.name("i"), self.pick("int", True) or self.declare("int")
            hi = r.choice([f"len({v})", f"len({v})", f"len({v}) - 1", f"len({w})", f"len({v}) + 1", "4"])
            self.emit(f"for {i} in range({r.choice(['', '', '0, ', '1, ', '-1, '])}{hi}) {{")
            for _ in range(r.randint(1, 3)):
                self.emit("    " + r.choice([f"{acc} += {v}[{i}] % 1000", f"{v}[{i}] = {w}[{i}] % 100 + {i}", f"{v}[{i}] = {v}[{i} - 1]", f"{acc} ^= {v}[{i}] * 3", f"if {v}[{i}] % 5 == 3 {{ {v}.pop() }}", f"if {i} == 2 {{ {v}.append({i}) }}", f"{v}[{i} + 1] = {v}[{i}] % 9",
                                              f"if {v}[{i}] < 0 {{ continue }}", f"if {i} > 3 {{ break }}", f"{acc} = {acc} * 31 % 1000003 + {w}[len({w}) - 1 - {i}] % 7", f"{v}[{i}], {v}[0] = {v}[0], {v}[{i}]", f"{acc} += {w}[{i} * 2] % 10"]))
            self.emit("}")
        elif k == "sort":
            t = r.choice(["[int]", "[str]", "[float]", "[(int, str)]", "[P]"])
            v = self.pick(t, True) or self.declare(t)
            key = {"[int]": ["q % 4", "-(q % 100)", "(q % 3, q)", "str(q)"], "[str]": ["len(q)", "q", "(len(q), q)", "q[:1]"], "[float]": ["-q", "abs(q)"], "[(int, str)]": ["q[1]", "q[0]", "(q[1], q[0])"], "[P]": ["q.a", "q.s", "(q.s, -(q.a % 50))", "q.f"]}[t]
            a = [] if t != "[P]" and self.pred(.3) else [f"key=q => {r.choice(key)}"]
            if self.pred(.4): a.append("reverse=true")
            self.emit(f"{v}.sort({', '.join(a)})")
        elif k == "narrow":
            v = self.pick("int?") or self.declare("int?")
            self.emit(f"if {v} != none {{")
            self.emit(f"    print({v} % 1000 + 1)")
            self.block(r.randint(1, 2))
            self.emit("} else { print(\"none\") }")
        elif k == "exit":
            if self.loops and self.pred(.6): self.emit(f"if {self.full('bool', 1)} {{ {r.choice(['break', 'continue'])} }}")
            elif self.ret: self.emit(f"if {self.full('bool', 1)} {{ return {self.ex_plain(self.ret)} }}")
            else: self.declare()
        elif k == "fail": self.emit(f"if {self.full('bool', 1)} {{ fail(\"f\" + str({self.pick('int') or 5})) }}")
        elif k == "lam":
            f, a = self.name("g"), self.name("a")
            fx, lp = self.fixed, self.loops
            v = self.pick("int", True)
            self.vars.append([(a, "int")])
            self.fixed = set(fx) | {a}
            self.pending = []
            s = self.ex_plain("int", 2)
            self.vars.pop()
            self.fixed = fx
            if v and self.pred(.6): self.emit(f"let {f} = ({a}: int) => {{ {v} = ({v} + {a}) % 1009; return {s} }}")
            else: self.emit(f"let {f} = ({a}: int) => {s}")
            c = self.name("n")
            self.emit(f"let {c} = {f}({self.ex_plain('int', 1)}) % 10007")
            self.emit(f"print({c}, {f}({r.choice(SMALL)}))")
            self.vars[-1].append((c, "int"))
        elif k == "many": self.many()

    def ex_plain(self, t, d=1):
        for _ in range(20):
            p, self.pending = self.pending, []
            s = self.ex(t, d)
            ok, self.pending = not self.pending, p
            if ok: return s
        return self.lit(t)

    def many(self):
        """Many ints and floats alive at once, over calls and over a try."""
        r = self.r
        n, m = r.randint(12, 40), r.randint(6, 24)
        a = [self.name("m") for _ in range(n)]
        f = [self.name("h") for _ in range(m)]
        s = self.pick("int") or "7"
        for i, v in enumerate(a): self.emit(f"let {v} = {s} % {i + 3} + {i}" if i < 3 else f"let {v} = {r.choice(a[:i])} {r.choice('+-*^')} {r.choice(a[:i])} % {i + 2}")
        for i, v in enumerate(f): self.emit(f"let {v} = {r.choice(a)} / {i + 2}" if i < 3 else f"let {v} = {r.choice(f[:i])} {r.choice('+-*')} {r.choice(f[:i])}")
        i = self.name("i")
        self.emit(f"for {i} in range({r.randint(1, 5)}) {{")
        self.emit("    try {")
        for _ in range(r.randint(2, 7)):
            x = r.choice(a)
            self.emit(f"        {x} = ({r.choice(a)} {r.choice(['+', '-', '*', '//', '%'])} {r.choice(a)}) % {r.randint(2, 99)}")
            if self.pred(.4): self.emit(f"        {r.choice(f)} = {r.choice(f)} {r.choice('+-*/')} {r.choice(f)}")
            if self.pred(.2): self.emit(f"        {r.choice(a)} += len(str({r.choice(a + f)}))")
        self.emit(f"    }} catch e {{ {r.choice(a)} = {r.choice(a)} + 1; print(e) }}".replace("; print(e) }", "\n" + "    " * (self.ind + 2) + "print(e)\n" + "    " * (self.ind + 1) + "}").replace("catch e { ", "catch e {\n" + "    " * (self.ind + 2)))
        self.emit("}")
        self.show(a + f)

    def emit_print(self):
        t = self.r.choices(TYPES, WEIGHT)[0]
        s = self.full(t)
        self.emit(f"print({s})")

    def fn(self):
        r = self.r
        name = self.name("f")
        ps = [(self.name("p"), r.choices(TYPES, WEIGHT)[0]) for _ in range(r.choice([1, 2, 2, 3, 3, 4, 5, 10, 14]))]
        ret = r.choices(TYPES, WEIGHT)[0]
        self.vars, self.ret, self.cost, self.fixed, self.loops, self.ind = [list(ps)], ret, 1.0, set(), 0, 1
        self.used = False
        self.out.append(f"fn {name}({', '.join(f'{v}: {t}' for v, t in ps)}) -> {ret} {{")
        for _ in range(r.randint(1, 6)): self.stmt()
        s = self.full(ret)
        self.emit(f"return {s}")
        self.out += ["}", ""]
        self.fns.append((name, [t for _, t in ps], ret, 100.0 if not self.used else 3000.0))

    def program(self):
        for _ in range(self.r.randint(0, 4)): self.fn()
        name = f"{self.pre}main"
        self.vars, self.ret, self.cost, self.fixed, self.loops, self.ind = [[]], None, 1.0, set(), 0, 1
        self.out.append(f"fn {name}() {{")
        for t in ("int", "str", "[int]"): self.declare(t, 1)
        for _ in range(self.r.randint(5, 22)): self.stmt()
        self.show([v for v, _ in self.vars[0]])
        self.out += ["}", ""]
        return name


def bundle(seed, k=25):
    out, names = ["enum E { Nil, One(n: int), Two(s: str, f: float) }", "struct P { a: int, s: str = \"d\", f: float = 1.5, t: [int] = [1, 2] }", ""], []
    for i in range(k):
        g = Gen(random.Random(f"{seed}/{i}"), f"p{i}")
        names.append(g.program())
        out += g.out
    out += ["fn run(i: int) {", "    match i {"] + [f"        {i} => {n}()" for i, n in enumerate(names)] + ["        _ => print(\"no such program\")", "    }", "}", "",
            "fn main() {", "    if len(args()) > 0 {", "        run(int(args()[0]))", "        return", "    }", f"    for i in range({k}) {{", "        print(\"== program\", i)", "        try { run(i) } catch e { print(\"uncaught\", e) }", "    }", "}"]
    return "\n".join(out) + "\n"


if __name__ == "__main__":
    sys.stdout.write(bundle(sys.argv[1], int(sys.argv[2]) if len(sys.argv) > 2 else 25))
