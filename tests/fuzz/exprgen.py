"""Random typed expressions, written both in Zepto and in Python.

gen(r, T) returns a Node: `z` is the Zepto text, `p` the Python text. Python's text wraps the places
where Zepto differs on purpose, so that evaluating `p` gives what Zepto must print:
  C(x)   an `int` result: outside 64 bits Zepto stops with an overflow error (ZErr)
  I(x)   a computed index or slice bound: a negative value is a Zepto error (ZErr)
  A(s)   an operation that counts bytes: compared only for ASCII text (Skip otherwise)
  R(n)   a size (repeat count, width, range length): kept small (Skip otherwise)
  S(x)   str(x) and printing: true/false/none instead of True/False/None
Evaluate with expected(p): the printed text, "ERR" for a runtime error, or None to leave it out.
"""
import math
import re

INT_MIN, INT_MAX = -2**63, 2**63 - 1

# Intentional differences from Python, and known findings that are left out so that a long run finds
# new things. Each entry names the reason; see README.md. Turn them on with KNOWN_ON.
KNOWN = {
    "float-pow-overflow": "compiler-03",  # 10.0 ** 400 is inf in Zepto, OverflowError in Python
    "neg-zero-literal": "compiler-02",    # -0.0 written literally prints 0.0
    "float-literal-overflow": "compiler-01",  # constant float overflow is a Go build error
    "big-float-format": "compiler-04",  # f"{b:e}" and the other float formats are refused for big
    "math-errors": "compiler-03",       # exp(1000.0), log(0.0), log(-1.0): inf/nan instead of an error
    "neg-modulus": "compiler-05",       # pow(a, b, m) with m < 0 fails; Python gives a result <= 0
    "repr-nonprintable": "compiler-06",  # repr of "\x85", "\u2028", "\u3000" ... does not escape them
    "number-syntax": "compiler-07",     # int("1_000"), int("٣"), float("1_0.5") fail in Zepto
    "float-sum": "compiler-08",         # sum() of floats is not Python 3.12's compensated sum
    "inf-format-case": "compiler-09",   # f"{inf:E}" gives inf, Python INF; f"{inf:%}" gives inf, Python inf%
    "float-pow-ulp": "compiler-10",     # x ** y for floats can differ from Python in the last digit
    "g-alt-form": "compiler-09",        # f"{0.3:#g}": Python keeps the zeros (0.300000), Zepto does not
    "format-zero-pad": "compiler-09",   # "=" alignment and the 0 flag with an alignment, a fill or grouping
    "round-negative": "compiler-23",    # round(2.304e+29, -1) is inexact
    "chain-eager": "compiler-24",       # a < b < c < d evaluates b and c before it knows a < b
    "float-floordiv": "compiler-11",    # -1.0 // -10 gives -0.0 (Python 0.0); 0.5 // -inf gives nan (Python -1.0)
    "unicode-case": "compiler-12",      # "ß".upper(), "ﬁ".upper(), "ŉ".upper() keep the letter; Python: SS, FI, ʼN
    "unicode-space": "compiler-13",     # split()/strip() miss \x1c-\x1f; splitlines() splits only at \n
}
KNOWN_ON = set()


class ZErr(Exception):
    """An error that Zepto raises on purpose where Python does not."""


class Skip(Exception):
    """The expression is outside what is compared (see the module docstring)."""


def C(v):
    if type(v) is not int:
        raise TypeError(f"C() on {type(v).__name__}")
    if not INT_MIN <= v <= INT_MAX:
        raise ZErr("integer overflow")
    return v


def I(v):
    if v < 0:
        raise ZErr("computed negative index")
    return v


def A(s):
    if not s.isascii():
        raise Skip()
    return s


def R(n, lim=60):
    if n > lim:
        raise Skip()
    return n


def S(v, top=True):
    if v is True:
        return "true"
    if v is False:
        return "false"
    if v is None:
        return "none"
    if isinstance(v, str):
        if not top and "repr-nonprintable" not in KNOWN_ON and any(ord(c) > 127 and not c.isprintable() for c in v):
            raise Skip()
        return v if top else repr(v)
    if isinstance(v, float):
        if v == 0 and math.copysign(1, v) < 0 and "neg-zero-literal" not in KNOWN_ON:
            raise Skip()  # Go constants have no -0.0, so -0.0 and 0.0 * -1.0 print 0.0 (compiler-02)
        return repr(v)
    if isinstance(v, int):
        return str(v)
    if isinstance(v, list):
        return "[" + ", ".join(S(x, False) for x in v) + "]"
    if isinstance(v, tuple):
        return "(" + ", ".join(S(x, False) for x in v) + ("," if len(v) == 1 else "") + ")"
    if isinstance(v, dict):
        return "{" + ", ".join(S(k, False) + ": " + S(x, False) for k, x in v.items()) + "}"
    if isinstance(v, (set, frozenset)):
        raise Skip()  # Python's set order is not Zepto's insertion order
    raise TypeError(f"S() on {type(v).__name__}")


def PI(s):
    try:
        v = int(s)
    except ValueError:
        return None
    if not INT_MIN <= v <= INT_MAX:
        raise Skip()  # none or an overflow error: both are fine
    return v


def MATH(f, *a):
    try:
        return f(*a)
    except (ValueError, OverflowError):
        if "math-errors" in KNOWN_ON:
            raise
        raise Skip()


def POW(a, b, m):
    if m < 0 and "neg-modulus" not in KNOWN_ON:
        raise Skip()
    return pow(a, b, m)


def WS(s):  # split(), strip() without arguments
    if "unicode-space" not in KNOWN_ON and any("\x1c" <= c <= "\x1f" for c in s):
        raise Skip()
    return s


def WSL(s):  # splitlines()
    if "unicode-space" not in KNOWN_ON and any(c in "\r\x0b\x0c\x1c\x1d\x1e\x85\u2028\u2029" for c in s):
        raise Skip()
    return s


def SC(s):  # upper(), lower(), capitalize()
    if "unicode-case" not in KNOWN_ON and any(len(c.upper()) != 1 or len(c.lower()) != 1 or c.title() != c.upper()
                                              for c in s if not c.isascii()):
        raise Skip()
    return s


def FD(a, b):  # float //
    v = a // b
    if "float-floordiv" not in KNOWN_ON and (v == 0 or math.isinf(a) or math.isinf(b)):
        raise Skip()
    return v


def FMT(v, spec):
    if "format-zero-pad" not in KNOWN_ON and ("=" in spec or re.match(r"^(.?[<>^])?[-+ ]?#?0", spec) and (
            re.match(r"^.?[<>^=]", spec) or "," in spec or "_" in spec)):
        raise Skip()
    if "#" in spec and "g-alt-form" not in KNOWN_ON and (spec[-1] in "gG" or isinstance(v, float) and spec[-1] not in "eEfF%"):
        raise Skip()
    if isinstance(v, float) and (math.isinf(v) or math.isnan(v)) and spec[-1:] in "EFG%" and spec \
            and "inf-format-case" not in KNOWN_ON:
        raise Skip()
    return format(v, spec)


def PF(s):
    try:
        return float(s)
    except ValueError:
        return None


def NC(o, d):  # o ?? d
    return d() if o is None else o


def BANG(o):
    if o is None:
        raise ZErr("none")
    return o


def SUM(xs):
    if xs and type(xs[0]) is float and "float-sum" not in KNOWN_ON:
        t = 0.0
        for x in xs:
            t += x
        if t != sum(xs) and not (math.isnan(t) and math.isnan(sum(xs))):
            raise Skip()
    if xs and type(xs[0]) is int:
        t = 0
        for x in xs:
            t += x
            if not INT_MIN <= t <= INT_MAX:
                raise ZErr("overflow") if not INT_MIN <= sum(xs) <= INT_MAX else Skip()
        return t
    return sum(xs)


def SUMF(xs):
    return SUM(xs) if xs else 0.0


def PW(a, b):  # int ** computed int
    if b < 0:
        raise Skip()  # Zepto: "negative exponent for an integer power"; Python gives a float
    if abs(a) > 1 and b > 200:
        raise ZErr("overflow")
    return C(a ** b)


def BPW(a, b):  # big ** int
    if b < 0 or b > 300:
        raise Skip()
    return a ** b


def FPW(a, b):
    if "float-pow-overflow" not in KNOWN_ON:
        try:
            v = a ** b
        except OverflowError:
            raise Skip()
        except ZeroDivisionError:
            raise
    v = a ** b
    if isinstance(v, complex):
        raise Skip()
    return v


def SH(a, n):  # a << n
    if n > 64 and a != 0:
        raise ZErr("overflow")
    return C(a << n)


def RG(r):
    try:
        n = len(r)
    except OverflowError:
        raise Skip()
    if n > 60:
        raise Skip()
    return list(r)


def TD(a, b):  # trunc_div
    q = abs(a) // abs(b)
    return C(q if (a < 0) == (b < 0) else -q)


def RND(x, n=None):
    if n is not None and n < 0 and "round-negative" not in KNOWN_ON:
        raise Skip()
    return round(x) if n is None else round(x, n)


def CHAIN(fs, ops, lazy):
    """a < b < c: Python's value, left out when only evaluating every operand fails."""
    try:
        v = lazy()
    except ERRORS:
        raise
    try:
        for f in fs:
            f()
    except ERRORS:
        raise Skip()
    return v


def FM(a, b):  # float %
    v = a % b
    if v == 0 and "float-floordiv" not in KNOWN_ON:
        raise Skip()  # the sign of a zero remainder (compiler-11)
    return v


ENV = {k: v for k, v in globals().items() if k in "CHAIN FM WS WSL SC FD C I A R S PI PF NC BANG SUM SUMF PW BPW FPW SH RND RG TD Skip MATH POW FMT".split()}
ENV.update(sqrt=math.sqrt, floor=math.floor, ceil=math.ceil, isqrt=math.isqrt, gcd=math.gcd, inf=math.inf,
           pi=math.pi, exp=lambda x: MATH(math.exp, x), log=lambda x: MATH(math.log, x), sin=lambda x: MATH(math.sin, x), cos=lambda x: MATH(math.cos, x),
           atan2=math.atan2)

ERRORS = (ZErr, ZeroDivisionError, IndexError, KeyError, ValueError, OverflowError)


def expected(p):
    """What Zepto must print for the Python text p: text, "ERR", or None (left out)."""
    try:
        v = eval(p, dict(ENV))
        out = S(v)
    except Skip:
        return None
    except ERRORS:
        return "ERR"
    except RecursionError:
        return None
    if len(out) > 3000 or "\x01" in out or "\r" in out:
        return None
    return out


# --- types ---
INT, BIG, FLT, BOOL, STR = "int", "big", "float", "bool", "str"
def L(t): return ("list", t)
def D(k, v): return ("dict", k, v)
def ST(t): return ("set", t)
def T2(a, b): return ("tuple", a, b)
def O(t): return ("opt", t)


def zt(t):
    """Zepto spelling of a type."""
    if isinstance(t, str):
        return t
    k = t[0]
    if k == "list":
        return f"[{zt(t[1])}]"
    if k == "dict":
        return f"{{{zt(t[1])}: {zt(t[2])}}}"
    if k == "set":
        return f"{{{zt(t[1])}}}"
    if k == "tuple":
        return f"({zt(t[1])}, {zt(t[2])})"
    return zt(t[1]) + "?"


class Node:
    __slots__ = ("z", "p", "prec", "lit")

    def __init__(self, z, p, prec=13, lit=False):
        self.z, self.p, self.prec, self.lit = z, p, prec, lit


ATOM = 13
PREC = {"or": 1, "and": 2, "in": 4, "not in": 4, "<": 4, "<=": 4, ">": 4, ">=": 4, "==": 4, "!=": 4, "|": 5, "^": 6,
        "&": 7, "<<": 8, ">>": 8, "+": 9, "-": 9, "*": 10, "/": 10, "//": 10, "%": 10, "**": 12}


def par(n, need, r):
    if n.prec < need or (n.prec < ATOM and r.random() < 0.08):
        return f"({n.z})", f"({n.p})"
    return n.z, n.p


# --- literals ---
INTS = [0, 1, -1, 2, -2, 3, -3, 5, 7, -7, 10, -10, 12, 100, 255, -128, 1000, 12345, -99999, 2**31, 2**32 + 1,
        3037000499, 2**62, -(2**62), 2**63 - 1, -(2**63 - 1), 4611686018427387904, 10**18]
BIGS = [2**63 + 5, 2**64 + 7, -(2**70), 10**20, 3**50, -(10**30) - 1, 2**100]
FLTS = [0.0, 0.5, -0.5, 1.5, 2.5, -2.5, 3.14159, 0.1, 0.2, 0.3, 1e-7, 1e16, 1e22, 123456.789, 2.675, 99.995,
        1e308, 5e-324, 1.0, -1.0, 1e100, 7.0, -3.75, 1234.5, 0.125, 1e15, 2.5e-5, 6.02e23, 9007199254740993.0]
ASCII = ["", "a", "abc", "Hello World", "  pad  ", "a,b,,c", "x-y-z", "123", "-42", "3.5", "1e3", "abcABC", "aaa",
         "ab ab ab", "tab\there", "line1\nline2", "\r\n", "it's", 'say "hi"', "back\\slash", "0x1F", "  42  ",
         "1_000", "nan", "inf", "-0", "+7", "MiXeD", "z", "Ab1", " ", "a\x0bb\x0cc", "a\rb", "007", "1F", "ff",
         "Title Case", "x", "b", "ba", "a b", "\t\n x \n", "...", "0", "-1.5e-3", "infinity", "12abc", "a\x1cb"]
UNI = ["héllo", "naïve", "ß", "İ", "ǅ", "€uro", "日本語", "😀", "ﬁ", "Σίσυφος", "a\u2028b", "x\x85y", "\u3000x\u3000",
       "Ωmega", "ÀÉÎ", "ǆ", "ŉ"]


def zstr(s, r):
    q = '"' if r.random() < 0.8 else "'"
    out = []
    for ch in s:
        o = ord(ch)
        if ch == "\\":
            out.append("\\\\")
        elif ch == q:
            out.append("\\" + q)
        elif ch == "\n":
            out.append("\\n")
        elif ch == "\t":
            out.append("\\t")
        elif ch == "\0":
            out.append("\\0")
        elif o < 32 or o == 127:
            out.append(f"\\x{o:02x}")
        elif o > 127 and r.random() < 0.3:
            out.append(f"\\u{{{o:x}}}")
        else:
            out.append(ch)
    return q + "".join(out) + q


def zfloat(v):
    s = repr(v)
    return s


def lit(r, t):
    if t == INT:
        v = r.choice(INTS) if r.random() < 0.6 else r.randint(-20, 20)
        return Node(str(v), str(v), 11 if v < 0 else ATOM, True)
    if t == BIG:
        v = r.choice(BIGS)
        return Node(str(v), str(v), 11 if v < 0 else ATOM, True)
    if t == FLT:
        v = r.choice(FLTS) if r.random() < 0.7 else r.randint(-40, 40) / 8
        s = zfloat(v)
        return Node(s, s, 11 if v < 0 else ATOM, True)
    if t == BOOL:
        b = r.random() < 0.5
        return Node("true" if b else "false", "True" if b else "False", ATOM, True)
    if t == STR:
        s = r.choice(ASCII) if r.random() < 0.85 else r.choice(UNI)
        return Node(zstr(s, r), repr(s), ATOM, True)
    raise ValueError(t)


# --- the generator ---
class Gen:
    def __init__(self, r, depth=4):
        self.r, self.depth, self.nvar = r, depth, 0

    def pick(self, opts):
        """opts: list of (weight, function)."""
        tot = sum(w for w, _ in opts)
        x = self.r.random() * tot
        for w, f in opts:
            x -= w
            if x < 0:
                return f
        return opts[-1][1]

    def choice_known(self, known, bad, opts):
        if known not in KNOWN_ON:
            opts = [o for o in opts if not bad(o)]
        return self.r.choice(opts)

    def var(self, t, env):
        names = [n for n, vt in env.items() if vt == t]
        return self.r.choice(names) if names else None

    def gen(self, t, d=None, env=None):
        env = env or {}
        d = self.depth if d is None else d
        v = self.var(t, env)
        if v and self.r.random() < 0.45:
            return Node(v, v)
        if d <= 0 or (self.r.random() < 0.15 and not isinstance(t, tuple)):
            return self.leaf(t, env)
        if isinstance(t, str):
            f = getattr(self, "g_" + t)
        else:
            f = getattr(self, "g_" + t[0])
        return f(t, d - 1, env)

    def leaf(self, t, env):
        v = self.var(t, env)
        if v:
            return Node(v, v)
        if isinstance(t, str):
            return lit(self.r, t)
        k = t[0]
        if k == "list":
            items = [self.leaf(t[1], env) for _ in range(self.r.randint(1, 4))]
            return Node("[" + ", ".join(i.z for i in items) + "]", "[" + ", ".join(i.p for i in items) + "]")
        if k == "tuple":
            a, b = self.leaf(t[1], env), self.leaf(t[2], env)
            return Node(f"({a.z}, {b.z})", f"({a.p}, {b.p})")
        if k == "dict":
            items = [(self.leaf(t[1], env), self.leaf(t[2], env)) for _ in range(self.r.randint(1, 4))]
            return Node("{" + ", ".join(f"{a.z}: {b.z}" for a, b in items) + "}",
                        "{" + ", ".join(f"{a.p}: {b.p}" for a, b in items) + "}")
        if k == "set":
            items = [self.leaf(t[1], env) for _ in range(self.r.randint(1, 4))]
            return Node("{" + ", ".join(i.z for i in items) + "}", "{" + ", ".join(i.p for i in items) + "}")
        if k == "opt":
            return self.g_opt(t, 1, env)
        raise ValueError(t)

    # helpers
    def bin(self, op, prec, a, b, wrap=None, right=False):
        r = self.r
        prec = PREC.get(op, prec)
        if prec == 4:  # a comparison inside a comparison would make a chain
            az, ap = par(a, 5, r)
            bz, bp = par(b, 5, r)
        elif op == "**":
            az, ap = par(a, ATOM, r)
            bz, bp = par(b, 11, r)
        else:
            az, ap = par(a, prec + (1 if right else 0), r)
            bz, bp = par(b, prec + (0 if right else 1), r)
        z, p = f"{az} {op} {bz}", f"{ap} {op} {bp}"
        if wrap:
            p = f"{wrap}({p})"
        return Node(z, p, prec)

    def atom(self, n):
        return par(n, ATOM, self.r)

    def num(self, k):
        return Node(str(k), str(k), 11 if k < 0 else ATOM, True)

    def bitop(self, d, env):
        op = self.r.choice("&|^")
        return self.bin(op, {"&": 7, "|": 5, "^": 6}[op], self.gen(INT, d, env), self.gen(INT, d, env), "C")

    def call(self, name, *args, pname=None, wrap=None):
        z = f"{name}({', '.join(a.z for a in args)})"
        p = f"{pname if pname is not None else name}({', '.join(a.p for a in args)})"
        if wrap:
            p = f"{wrap}({p})"
        return Node(z, p)

    def meth(self, obj, name, *args, wrap=None, pobj=None, pname=None):
        oz, op = self.atom(obj)
        if pobj:
            op = pobj.format(op)
        z = f"{oz}.{name}({', '.join(a.z for a in args)})"
        p = f"{op}.{pname or name}({', '.join(a.p for a in args)})"
        if wrap:
            p = f"{wrap}({p})"
        return Node(z, p)

    def index(self, obj, wrapobj=None):
        r = self.r
        oz, op = self.atom(obj)
        if wrapobj:
            op = f"{wrapobj}({op})"
        if r.random() < 0.5:
            i = Node(str(k := r.randint(-4, 5)), str(k), 11 if k < 0 else ATOM, True)
            return Node(f"{oz}[{i.z}]", f"{op}[{i.p}]")
        i = self.gen(INT, 1)
        return Node(f"{oz}[{i.z}]", f"{op}[{i.p if i.lit else f'I({i.p})'}]")

    def slice(self, obj, wrapobj=None):
        r = self.r
        oz, op = self.atom(obj)
        if wrapobj:
            op = f"{wrapobj}({op})"
        zs, ps = [], []
        for pos in range(3):
            c = r.random()
            if c < 0.35 or (pos == 2 and c < 0.7):
                zs.append(""), ps.append("")
            elif c < 0.75 or pos == 2:
                k = r.choice([-3, -2, -1, 1, 2, 3, 0, 5, 10]) if pos == 2 else r.randint(-6, 8)
                if pos == 2 and k == 0:
                    k = -1
                zs.append(str(k)), ps.append(str(k))
            else:
                i = self.gen(INT, 1)
                zs.append(i.z), ps.append(i.p if i.lit else f"I({i.p})")
        if zs[2] == "" and r.random() < 0.7:
            zs, ps = zs[:2], ps[:2]
        return Node(f"{oz}[{':'.join(zs)}]", f"{op}[{':'.join(ps)}]")

    def lam(self, argt, rt, d, env, n=1):
        names = []
        env2 = dict(env)
        for _ in range(n):
            self.nvar += 1
            names.append(f"v{self.nvar}")
        if n == 1:
            env2[names[0]] = argt
        else:
            env2[names[0]], env2[names[1]] = argt
        body = self.gen(rt, min(d, 2), env2)
        if body.z.startswith("{"):  # would be a block
            body = Node(f"({body.z})", f"({body.p})")
        if n == 1:
            return Node(f"{names[0]} => {body.z}", f"lambda {names[0]}: {body.p}", 0)
        return Node(f"({names[0]}, {names[1]}) => {body.z}", f"lambda {names[0]}, {names[1]}: {body.p}", 0)

    def ifexpr(self, t, d, env):
        c, a, b = self.gen(BOOL, d, env), self.gen(t, d, env), self.gen(t, d, env)
        # a block that starts with `{` would be a block, not a map or set: SPEC-conform, so add parentheses
        az = f"({a.z})" if a.z.startswith("{") else a.z
        bz = f"({b.z})" if b.z.startswith("{") else b.z
        return Node(f"(if {c.z} {{ {az} }} else {{ {bz} }})", f"(({a.p}) if ({c.p}) else ({b.p}))")

    def elem_t(self):
        return self.r.choice([INT, INT, INT, STR, STR, FLT, BOOL, T2(INT, STR), L(INT)])

    # --- int ---
    def g_int(self, t, d, env):
        r, g = self.r, self.gen
        ops = [
            (6, lambda: self.bin(r.choice("+-*"), 9 if True else 0, g(INT, d, env), g(INT, d, env), "C")),
            (4, lambda: self.bin(r.choice(["//", "%"]), 10, g(INT, d, env), g(INT, d, env), "C")),
            (1, lambda: self.bin("*", 10, g(INT, d, env), g(INT, d, env), "C")),
            (1, lambda: self.powc(d, env)),
            (2, lambda: self.unary(r.choice(["-", "~"]), g(INT, d, env), "C")),
            (2, lambda: self.bitop(d, env)),
            (1, lambda: self.shift(d, env)),
            (2, lambda: self.call("abs", g(INT, d, env), wrap="C")),
            (2, lambda: self.call(r.choice(["min", "max"]), *[g(INT, d, env) for _ in range(r.randint(2, 3))])),
            (2, lambda: self.call(r.choice(["min", "max"]), g(L(INT), d, env))),
            (1, lambda: self.minmax_key(INT, d, env)),
            (3, lambda: self.call("len", g(L(self.elem_t()), d, env))),
            (2, lambda: self.strlen(d, env)),
            (1, lambda: self.call("len", g(D(STR, INT), d, env))),
            (1, lambda: self.call("len", g(ST(INT), d, env))),
            (2, lambda: self.call("sum", g(L(INT), d, env), pname="SUM")),
            (2, lambda: self.call("int", g(FLT, d, env), wrap="C")),
            (2, lambda: self.call("int", self.numstr(), wrap="C")),
            (1, lambda: self.call("int", self.numstr(), Node(str(b := r.choice([2, 8, 16, 36])), str(b)), wrap="C")),
            (2, lambda: self.call("round", g(FLT, d, env), pname="RND", wrap="C")),
            (1, lambda: self.call(r.choice(["floor", "ceil"]), g(FLT, d, env), wrap="C")),
            (2, lambda: self.index(g(L(INT), d, env))),
            (1, lambda: self.tget(T2(INT, STR), 0, d, env)),
            (1, lambda: self.tget(T2(INT, INT), r.randint(0, 1), d, env)),
            (2, lambda: self.meth(g(L(INT), d, env), r.choice(["index", "count"]), g(INT, d, env))),
            (2, lambda: self.meth(g(STR, d, env), r.choice(["find", "rfind"]), g(STR, 0), pobj="A({})")),
            (1, lambda: self.meth(g(STR, d, env), "count", g(STR, 0), pobj="A({})")),
            (1, lambda: self.call("ord", self.onechar())),
            (1, lambda: self.call("pow", g(INT, d, env), self.num(r.randint(0, 40)), g(INT, d, env), pname="POW")),
            (1, lambda: self.call("gcd", g(INT, d, env), g(INT, d, env), wrap="C")),
            (1, lambda: self.call("isqrt", g(INT, d, env))),
            (1, lambda: self.call("int", g(BIG, d, env), wrap="C")),
            (2, lambda: self.ifexpr(INT, d, env)),
            (2, lambda: self.dget(D(STR, INT), d, env)),
            (1, lambda: self.nc(INT, d, env)),
            (1, lambda: self.bang(INT, d, env)),
            (1, lambda: self.call("trunc_div", g(INT, d, env), g(INT, d, env), pname="TD")),
        ]
        return self.pick(ops)()

    def powc(self, d, env):
        r = self.r
        a = self.gen(INT, d, env)
        if r.random() < 0.6:
            k = r.randint(0, 9)
            az, ap = par(a, ATOM, r)
            return Node(f"{az} ** {k}", f"C({ap} ** {k})", 12)
        b = self.gen(INT, d, env)
        if b.lit and b.z.startswith("-"):  # `x ** -2` is a float
            b = self.num(-int(b.z))
        az, ap = par(a, ATOM, r)
        bz, bp = par(b, 11, r)
        return Node(f"{az} ** {bz}", f"PW({ap}, {bp})", 12)

    def unary(self, op, a, wrap=None):
        if op == "-" and a.lit and not a.z.startswith("-") and a.prec == ATOM:
            return Node(f"-{a.z}", f"{wrap}(-{a.p})" if wrap else f"-{a.p}", 11, True)  # Zepto: a literal
        az, ap = par(a, 11, self.r)
        if az.startswith("-") or az.startswith("~"):
            az, ap = f"({az})", f"({ap})"
        p = f"{op}{ap}"
        return Node(f"{op}{az}", f"{wrap}({p})" if wrap else p, 11)

    def shift(self, d, env):
        r = self.r
        a = self.gen(INT, d, env)
        op = r.choice(["<<", ">>"])
        b = Node(str(r.randint(0, 70)), None, lit=True) if r.random() < 0.7 else self.gen(INT, 1, env)
        b.p = b.p or b.z
        az, ap = par(a, 9, r)
        bz, bp = par(b, 9, r)
        if op == "<<":
            return Node(f"{az} << {bz}", f"SH({ap}, {bp})", 8)
        return Node(f"{az} >> {bz}", f"({ap} >> {bp})", 8)

    def strlen(self, d, env):
        s = self.gen(STR, d, env)
        return Node(f"len({s.z})", f"len(A({s.p}))")

    def numstr(self):
        s = self.choice_known("number-syntax", lambda s: "_" in s or not s.isascii(), ["42", " -7 ", "+3", "1_000", "0x1F", "1F", "ff", "12abc", "", "  ", "3.5", "-0", "007",
                           "9223372036854775807", "9223372036854775808", "-9223372036854775808", "1e3", "0b101",
                           "٣", "z", "10", "-ff", "0o17", "1__0", "_1"])
        return Node(zstr(s, self.r), repr(s), lit=True)

    def onechar(self):
        s = self.r.choice(["a", "Z", " ", "\n", "é", "€", "😀", "0", "~"])
        return Node(zstr(s, self.r), repr(s))

    def minmax_key(self, t, d, env):
        r = self.r
        xs = self.gen(L(t), d, env)
        k = self.lam(t, r.choice([INT, STR, T2(INT, STR)]) if t != STR else r.choice([INT, STR]), d, env)
        name = r.choice(["min", "max"])
        return Node(f"{name}({xs.z}, key={k.z})", f"{name}({xs.p}, key={k.p})")

    def tget(self, tt, i, d, env):
        tup = self.gen(tt, d, env)
        oz, op = self.atom(tup)
        if self.r.random() < 0.5:
            return Node(f"{oz}.{i}", f"{op}[{i}]")
        return Node(f"{oz}[{i}]", f"{op}[{i}]")

    def dget(self, dt, d, env):
        r = self.r
        m = self.gen(dt, d, env)
        k = self.gen(dt[1], 0, env)
        oz, op = self.atom(m)
        c = r.random()
        if c < 0.4:
            return Node(f"{oz}[{k.z}]", f"{op}[{k.p}]")
        dv = self.gen(dt[2], 1, env)
        return Node(f"{oz}.get({k.z}, {dv.z})", f"{op}.get({k.p}, {dv.p})")

    def nc(self, t, d, env):
        o = self.gen(O(t), d, env)
        dv = self.gen(t, d, env)
        return Node(f"({o.z} ?? {dv.z})", f"NC({o.p}, lambda: {dv.p})")

    def bang(self, t, d, env):
        o = self.gen(O(t), d, env)
        oz, _ = self.atom(o)
        return Node(f"{oz}!", f"BANG({o.p})")

    # --- big ---
    def g_big(self, t, d, env):
        r, g = self.r, self.gen
        ib = lambda: g(BIG, d, env) if r.random() < 0.6 else g(INT, d, env)
        ops = [
            (5, lambda: self.bin(r.choice("+-*"), 9, g(BIG, d, env), ib())),
            (2, lambda: self.bin(r.choice("+-"), 9, g(INT, d, env), g(BIG, d, env))),
            (3, lambda: self.bin(r.choice(["//", "%"]), 10, g(BIG, d, env), ib())),
            (2, lambda: self.call("big", g(INT, d, env), pname="")),
            (1, lambda: self.call("big", self.numstr(), pname="int")),
            (2, lambda: self.bpow(d, env)),
            (1, lambda: self.unary("-", g(BIG, d, env))),
            (1, lambda: self.call("abs", g(BIG, d, env))),
            (1, lambda: self.ifexpr(BIG, d, env)),
            (1, lambda: self.call(r.choice(["min", "max"]), g(BIG, d, env), g(BIG, d, env))),
        ]
        return self.pick(ops)()

    def bpow(self, d, env):
        a = self.gen(BIG, d, env)
        az, ap = par(a, ATOM, self.r)
        k = self.r.randint(0, 5)
        return Node(f"{az} ** {k}", f"BPW({ap}, {k})", 12)

    # --- float ---
    def g_float(self, t, d, env):
        r, g = self.r, self.gen
        fi = lambda: g(FLT, d, env) if r.random() < 0.75 else g(INT, d, env)
        ops = [
            (6, lambda: self.bin(r.choice("+-*"), 9 if True else 0, g(FLT, d, env), fi())),
            (2, lambda: self.bin(r.choice("+-*"), 9, g(INT, d, env), g(FLT, d, env))),
            (3, lambda: self.bin("/", 10, fi(), fi())),
            (1, lambda: self.bin("/", 10, g(INT, d, env), g(INT, d, env))),
            (2, lambda: self.fmod(g(FLT, d, env), fi())),
            (2, lambda: self.fdiv(g(FLT, d, env), fi())),
            (1, lambda: self.fpow(d, env)),
            (1, lambda: self.unary("-", g(FLT, d, env))),
            (2, lambda: self.call("float", g(INT, d, env))),
            (2, lambda: self.call("float", self.fltstr())),
            (1, lambda: self.call("abs", g(FLT, d, env))),
            (2, lambda: self.call("round", g(FLT, d, env), self.num(r.randint(-2, 5)), pname="RND")),
            (1, lambda: self.call("sqrt", g(FLT, d, env))),
            (1, lambda: self.call("round", self.call(r.choice(["exp", "log", "sin", "cos"]), g(FLT, 1, env)),
                                  Node("6", "6"), pname="RND")),
            (1, lambda: self.call("sum", g(L(FLT), d, env), pname="SUMF")),
            (1, lambda: self.call(r.choice(["min", "max"]), g(L(FLT), d, env))),
            (2, lambda: self.index(g(L(FLT), d, env))),
            (2, lambda: self.ifexpr(FLT, d, env)),
            (1, lambda: self.nc(FLT, d, env)),
            (1, lambda: Node("pi", "pi")),
        ]
        return self.pick(ops)()

    def fmod(self, a, b):
        az, ap = par(a, 10, self.r)
        bz, bp = par(b, 11, self.r)
        return Node(f"{az} % {bz}", f"FM({ap}, {bp})", 10)

    def fdiv(self, a, b):
        az, ap = par(a, 10, self.r)
        bz, bp = par(b, 11, self.r)
        return Node(f"{az} // {bz}", f"FD({ap}, {bp})", 10)

    def fpow(self, d, env):
        a, b = self.gen(FLT, d, env), self.gen(FLT, 1, env)
        if "float-pow-ulp" not in KNOWN_ON:
            k = self.r.choice([0.0, 1.0, 2.0, 0.5, -1.0])
            b = Node(repr(k), repr(k), 11 if k < 0 else ATOM, True)
        az, ap = par(a, ATOM, self.r)
        bz, bp = par(b, 11, self.r)
        return Node(f"{az} ** {bz}", f"FPW({ap}, {bp})", 12)

    def fltstr(self):
        s = self.choice_known("number-syntax", lambda s: "_" in s or not s.isascii(), ["1.5", " 2e3 ", "-0.0", "inf", "-inf", "nan", "1_0.5", "x", "", ".5", "5.", "1e400",
                           "Infinity", "  -3  ", "0x10", "1e-400", "+1.25", "١.٥"])
        return Node(zstr(s, self.r), repr(s), lit=True)

    # --- bool ---
    def g_bool(self, t, d, env):
        r, g = self.r, self.gen
        ops = [
            (5, lambda: self.cmp(r.choice([INT, INT, FLT, STR, BIG]), d, env)),
            (2, lambda: self.chain(r.choice([INT, STR, FLT]), d, env)),
            (2, lambda: self.eq(r.choice([L(INT), T2(INT, STR), D(STR, INT), STR, BOOL, O(INT)]), d, env)),
            (1, lambda: self.lcmp(d, env)),
            (3, lambda: self.andor(d, env)),
            (2, lambda: self.notx(d, env)),
            (3, lambda: self.isin(d, env)),
            (2, lambda: self.meth(g(STR, d, env), r.choice(["startswith", "endswith"]), g(STR, 0))),
            (2, lambda: self.meth(g(STR, d, env), r.choice(["isdigit", "isalpha", "isalnum", "isspace", "isupper",
                                                            "islower"]), pobj="A({})")),
            (1, lambda: self.call(r.choice(["any", "all"]), g(L(BOOL), d, env))),
            (1, lambda: self.ifexpr(BOOL, d, env)),
            (1, lambda: self.index(g(L(BOOL), d, env))),
        ]
        return self.pick(ops)()

    def cmp(self, t, d, env):
        op = self.r.choice(["<", "<=", ">", ">=", "==", "!="])
        return self.bin(op, 4, self.gen(t, d, env), self.gen(t, d, env))

    def eq(self, t, d, env):
        return self.bin(self.r.choice(["==", "!="]), 4, self.gen(t, d, env), self.gen(t, d, env))

    def lcmp(self, d, env):
        t = self.r.choice([L(INT), L(STR), T2(INT, STR)])
        return self.bin(self.r.choice(["<", "<=", ">", ">="]), 4, self.gen(t, d, env), self.gen(t, d, env))

    def chain(self, t, d, env):
        r = self.r
        n = r.randint(3, 4)
        items = [self.gen(t, d - 1, env) for _ in range(n)]
        zs, ps, ops = [], [], []
        for i, it in enumerate(items):
            z, p = par(it, 5, r)
            if i:
                op = r.choice(["<", "<=", ">", ">=", "==", "!="])
                zs.append(op), ps.append(op), ops.append(op)
            zs.append(z), ps.append(p)
        if "chain-eager" not in KNOWN_ON:  # Zepto evaluates every operand (compiler-24)
            fs = ", ".join(f"lambda: {p}" for p in ps[::2])
            return Node(" ".join(zs), f"CHAIN([{fs}], {ops!r}, lambda: {' '.join(ps)})", 4)
        return Node(" ".join(zs), " ".join(ps), 4)

    def andor(self, d, env):
        op = self.r.choice(["and", "or"])
        prec = 2 if op == "and" else 1
        return self.bin(op, prec, self.gen(BOOL, d, env), self.gen(BOOL, d, env))

    def notx(self, d, env):
        a = self.gen(BOOL, d, env)
        az, ap = par(a, 3, self.r)
        return Node(f"not {az}", f"not {ap}", 3)

    def isin(self, d, env):
        r = self.r
        c = r.random()
        op = r.choice(["in", "not in"])
        if c < 0.3:
            a, b = self.gen(INT, d, env), self.gen(L(INT), d, env)
        elif c < 0.55:
            a, b = self.gen(STR, d, env), self.gen(STR, d, env)
        elif c < 0.75:
            a, b = self.gen(STR, d, env), self.gen(D(STR, INT), d, env)
        else:
            a, b = self.gen(INT, d, env), self.gen(ST(INT), d, env)
        return self.bin(op, 4, a, b)

    # --- str ---
    def g_str(self, t, d, env):
        r, g = self.r, self.gen
        s = lambda: g(STR, d, env)
        small = lambda: Node(str(k := r.randint(-2, 12)), str(k), 11 if k < 0 else ATOM, True)
        ops = [
            (5, lambda: self.bin("+", 9, s(), s())),
            (2, lambda: self.srep(d, env)),
            (2, lambda: self.meth(s(), r.choice(["upper", "lower", "capitalize"]), pobj="SC({})")),
            (2, lambda: self.meth(s(), r.choice(["strip", "lstrip", "rstrip"]), pobj="WS({})")),
            (2, lambda: self.meth(s(), r.choice(["strip", "lstrip", "rstrip"]), g(STR, 0))),
            (3, lambda: self.meth(s(), "replace", g(STR, 0), g(STR, 0))),
            (1, lambda: self.meth(s(), "replace", g(STR, 0), g(STR, 0), small())),
            (2, lambda: self.meth(s(), r.choice(["removeprefix", "removesuffix"]), g(STR, 0))),
            (2, lambda: self.meth(s(), r.choice(["ljust", "rjust", "center"]), small())),
            (2, lambda: self.meth(s(), r.choice(["ljust", "rjust", "center"]), small(), self.onechar())),
            (1, lambda: self.meth(s(), "zfill", small())),
            (3, lambda: self.meth(g(STR, 0), "join", g(L(STR), d, env))),
            (2, lambda: self.call("str", g(r.choice([INT, FLT, BIG, BOOL, L(STR), T2(INT, STR), D(STR, INT),
                                                       L(FLT), O(INT), L(BOOL), T2(STR, FLT)]), d, env), pname="S")),
            (4, lambda: self.fstr(d, env)),
            (2, lambda: self.index(s(), "A")),
            (3, lambda: self.slice(s(), "A")),
            (2, lambda: self.index(g(L(STR), d, env))),
            (1, lambda: self.call(r.choice(["min", "max"]), g(L(STR), d, env))),
            (1, lambda: self.call("chr", self.num(r.choice([65, 97, 32, 233, 8364, 128512, 10, 126, 0x10FFFF])))),
            (1, lambda: self.call(r.choice(["hex", "bin", "oct"]), g(INT, d, env))),
            (1, lambda: self.tget(T2(INT, STR), 1, d, env)),
            (2, lambda: self.ifexpr(STR, d, env)),
            (2, lambda: self.dget(D(INT, STR), d, env)),
            (1, lambda: self.nc(STR, d, env)),
        ]
        return self.pick(ops)()

    def srep(self, d, env):
        a = self.gen(STR, d, env)
        k = self.r.randint(-1, 4)
        az, ap = par(a, 10, self.r)
        if self.r.random() < 0.5:
            n = self.gen(INT, 1, env)
            nz, np_ = par(n, 11, self.r)
            return Node(f"{az} * {nz}", f"{ap} * R({np_})", 10)
        return Node(f"{az} * {k}", f"{ap} * {k}", 10)

    def spec(self, t):
        r = self.r
        for _ in range(20):
            fill = r.choice(["", "", "", "*", "0", "-", "x", " "])
            align = r.choice(["", "", "<", ">", "^", "="])
            if fill and not align:
                fill = ""
            sign = r.choice(["", "", "", "+", "-", " "]) if t != STR else ""
            alt = "#" if r.random() < 0.1 else ""
            zero = "0" if r.random() < 0.15 else ""
            width = str(r.randint(1, 14)) if r.random() < 0.5 else ""
            group = r.choice(["", "", "", ",", "_"]) if t != STR else ""
            prec = ("." + str(r.randint(0, 8))) if r.random() < (0.5 if t == FLT else 0.15) else ""
            if t == INT or t == BIG and "big-float-format" in KNOWN_ON:
                ty = r.choice(["", "d", "d", "x", "X", "o", "b", "e", "f", "g", "%", "E"])
            elif t == BIG:
                ty = r.choice(["", "d", "d", "x", "X", "o", "b"])
            elif t == FLT:
                ty = r.choice(["", "f", "f", "e", "g", "%", "E", "G", "F"])
            else:
                ty = r.choice(["", "", "s"])
            sp = fill + align + sign + alt + zero + width + group + prec + ty
            sample = {INT: 1, BIG: 1, FLT: 1.5, STR: "a"}[t]
            try:
                format(sample, sp)
                if t in (INT, BIG):
                    format(-10**20, sp)
                return sp
            except ValueError:
                continue
        return ""

    def fstr(self, d, env):
        r = self.r
        zs, ps = [], []
        for _ in range(r.randint(1, 3)):
            txt = r.choice(["", "", "x", " ", "[", "] ", "a=", "{{", "}}", "-", "é"])
            zs.append(txt), ps.append(txt)
            t = r.choice([INT, INT, FLT, FLT, STR, BIG, BOOL, L(INT), O(INT)])
            e = self.gen(t, max(d - 1, 0), env)
            ez = e.z if e.prec == ATOM and r.random() < 0.5 and ":" not in e.z and "{" not in e.z else f"({e.z})"
            if t in (INT, FLT, STR, BIG) and r.random() < 0.8:
                sp = self.spec(t)
                zs.append(f"{{{ez}:{sp}}}" if sp else f"{{{ez}}}")
                ps.append(f"{{FMT({e.p}, {sp!r})}}" if sp else f"{{S({e.p})}}")
            else:
                zs.append(f"{{{ez}}}")
                ps.append(f"{{S({e.p})}}")
        return Node('f"' + "".join(zs) + '"', 'f"' + "".join(ps) + '"')

    # --- containers ---
    def g_list(self, t, d, env):
        r, g = self.r, self.gen
        et = t[1]
        xs = lambda: g(t, d, env)
        ops = [
            (3, lambda: self.leaf(t, {})),
            (3, lambda: self.listlit(et, d, env)),
            (3, lambda: self.bin("+", 9, xs(), xs())),
            (2, lambda: self.lrep(t, d, env)),
            (4, lambda: self.slice(xs())),
            (3, lambda: self.sorted(et, d, env)),
            (2, lambda: self._rev(t, d, env)),
            (3, lambda: self.comp(et, d, env)),
        ]
        if et == STR:
            ops += [(3, lambda: self.split(d, env)), (1, lambda: self.meth(g(STR, d, env), "splitlines", pobj="WSL({})")),
                    (1, lambda: self.call("list", g(STR, d, env))), (1, lambda: self.call("sorted", g(D(STR, INT), d, env)))]
        if et == INT:
            ops += [(3, lambda: self.range(d, env)), (1, lambda: self.meth(g(STR, d, env), "bytes", pname="encode", wrap="list")),
                    (1, lambda: Node(*(lambda m: (f"{m.z}.values()", f"list({m.p}.values())"))(self.atomn(g(D(STR, INT), d, env))))),
                    (1, lambda: self.call("sorted", g(ST(INT), d, env)))]
        if et == T2(INT, STR):
            ops += [(2, lambda: self.call("list", self.call("enumerate", g(L(STR), d, env))))]
        if et == T2(STR, INT):
            ops += [(2, lambda: Node(*(lambda m: (f"{m.z}.items()", f"list({m.p}.items())"))(self.atomn(g(D(STR, INT), d, env))))),
                    (1, lambda: self.call("list", self.call("zip", g(L(STR), d, env), g(L(INT), d, env))))]
        return self.pick(ops)()

    def atomn(self, n):
        z, p = self.atom(n)
        return Node(z, p)

    def _rev(self, t, d, env):
        xs = self.gen(t, d, env)
        return Node(f"list(reversed({xs.z}))", f"list(reversed({xs.p}))")

    def listlit(self, et, d, env):
        items = [self.gen(et, max(d - 1, 0), env) for _ in range(self.r.randint(1, 4))]
        return Node("[" + ", ".join(i.z for i in items) + "]", "[" + ", ".join(i.p for i in items) + "]")

    def lrep(self, t, d, env):
        if isinstance(t[1], tuple) and t[1][0] in ("list", "dict", "set"):
            return self.listlit(t[1], d, env)  # SPEC: [[0] * w for _ in range(h)], not [[0] * w] * h
        a = self.gen(t, d, env)
        az, ap = par(a, 10, self.r)
        k = self.r.randint(-1, 3)
        return Node(f"{az} * {k}", f"{ap} * {k}", 10)

    def sorted(self, et, d, env):
        r = self.r
        xs = self.gen(L(et), d, env)
        kw = ""
        if r.random() < 0.5 and et != BOOL:
            kt = r.choice([INT, STR, T2(INT, STR)])
            k = self.lam(et, kt, d, env)
            kw = (f"key={k.z}", f"key={k.p}")
        rv = ""
        if r.random() < 0.3:
            rv = (", reverse=true", ", reverse=True")
        z = f"sorted({xs.z}{', ' + kw[0] if kw else ''}{rv[0] if rv else ''})"
        p = f"sorted({xs.p}{', ' + kw[1] if kw else ''}{rv[1] if rv else ''})"
        return Node(z, p)

    def comp(self, et, d, env):
        r = self.r
        st = r.choice([INT, STR, FLT, T2(INT, STR)])
        src = self.gen(L(st), d, env)
        self.nvar += 1
        v = f"v{self.nvar}"
        env2 = dict(env)
        env2[v] = st
        body = self.gen(et, min(d, 2), env2)
        cz, cp = "", ""
        if r.random() < 0.5:
            c = self.gen(BOOL, 1, env2)
            cz, cp = f" if {c.z}", f" if {c.p}"
        return Node(f"[{body.z} for {v} in {src.z}{cz}]", f"[{body.p} for {v} in {src.p}{cp}]")

    def split(self, d, env):
        r = self.r
        s = self.gen(STR, d, env)
        sz, sp = self.atom(s)
        c = r.random()
        if c < 0.4:
            return Node(f"{sz}.split()", f"WS({sp}).split()")
        sep = self.gen(STR, 0)
        if c < 0.8:
            return Node(f"{sz}.split({sep.z})", f"{sp}.split({sep.p})")
        k = r.randint(-1, 3)
        return Node(f"{sz}.split({sep.z}, {k})", f"{sp}.split({sep.p}, {k})")

    def range(self, d, env):
        r = self.r
        args = [self.gen(INT, 1, env) if r.random() < 0.3 else Node(str(k := r.randint(-5, 12)), str(k), lit=True)
                for _ in range(r.randint(1, 3))]
        if len(args) == 3 and args[2].z == "0" and r.random() < 0.7:
            args[2] = Node("2", "2")
        z = f"list(range({', '.join(a.z for a in args)}))"
        p = f"range({', '.join(a.p for a in args)})"
        return Node(z, f"RG({p})")

    def g_tuple(self, t, d, env):
        r = self.r
        if r.random() < 0.15 and t == T2(INT, INT):
            return self.call("divmod", self.gen(INT, d, env), self.gen(INT, d, env))
        if r.random() < 0.2:
            return self.index(self.gen(L(t), d, env))
        a, b = self.gen(t[1], d, env), self.gen(t[2], d, env)
        return Node(f"({a.z}, {b.z})", f"({a.p}, {b.p})")

    def g_dict(self, t, d, env):
        r = self.r
        c = r.random()
        if c < 0.5:
            items = [(self.gen(t[1], max(d - 1, 0), env), self.gen(t[2], max(d - 1, 0), env))
                     for _ in range(r.randint(1, 4))]
            return Node("{" + ", ".join(f"{a.z}: {b.z}" for a, b in items) + "}",
                        "{" + ", ".join(f"{a.p}: {b.p}" for a, b in items) + "}")
        if c < 0.8:
            src = self.gen(L(T2(t[1], t[2])), d, env) if (t[1], t[2]) in ((STR, INT), (INT, STR)) else None
            if src is not None:
                self.nvar += 1
                a, b = f"k{self.nvar}", f"w{self.nvar}"
                return Node(f"{{{a}: {b} for {a}, {b} in {src.z}}}", f"{{{a}: {b} for {a}, {b} in {src.p}}}")
        self.nvar += 1
        v = f"v{self.nvar}"
        env2 = dict(env)
        env2[v] = t[1]
        src = self.gen(L(t[1]), d, env)
        val = self.gen(t[2], min(d, 2), env2)
        return Node(f"{{{v}: {val.z} for {v} in {src.z}}}", f"{{{v}: {val.p} for {v} in {src.p}}}")

    def g_set(self, t, d, env):
        r = self.r
        c = r.random()
        if c < 0.3:
            return self.leaf(t, env)
        if c < 0.5:
            return self.call("set", self.gen(L(t[1]), d, env))
        if c < 0.8:
            op = r.choice(["|", "&", "-", "^"])
            return self.bin(op, {"|": 5, "&": 7, "-": 9, "^": 6}[op], self.gen(t, d, env), self.gen(t, d, env))
        self.nvar += 1
        v = f"v{self.nvar}"
        env2 = dict(env)
        env2[v] = t[1]
        src = self.gen(L(t[1]), d, env)
        val = self.gen(t[1], min(d, 1), env2)
        return Node(f"{{{val.z} for {v} in {src.z}}}", f"{{{val.p} for {v} in {src.p}}}")

    def g_opt(self, t, d, env):
        r = self.r
        et = t[1]
        if et == INT:
            c = r.random()
            if c < 0.4:
                return self.call("parse_int", self.numstr(), pname="PI")
            m = self.gen(D(STR, INT), d, env)
            k = self.gen(STR, 0, env)
            oz, op = self.atom(m)
            return Node(f"{oz}.get({k.z})", f"{op}.get({k.p})")
        if et == FLT:
            return self.call("parse_float", self.fltstr(), pname="PF")
        if et == STR:
            m = self.gen(D(INT, STR), d, env)
            k = self.gen(INT, 0, env)
            oz, op = self.atom(m)
            return Node(f"{oz}.get({k.z})", f"{op}.get({k.p})")
        raise ValueError(t)


TOP = [INT, INT, INT, BIG, FLT, FLT, FLT, BOOL, BOOL, STR, STR, STR, STR, L(INT), L(INT), L(STR), L(FLT),
       T2(INT, STR), D(STR, INT), D(INT, STR), ST(INT), ST(STR), O(INT), L(T2(INT, STR)), L(L(INT)), T2(INT, INT),
       L(T2(STR, INT)), O(STR), L(BOOL)]


def one(r, depth=None):
    """One random expression: (zepto text, python text, type)."""
    g = Gen(r, depth or r.choice([1, 2, 2, 3, 3, 4]))
    t = r.choice(TOP)
    n = g.gen(t)
    z, p = n.z, n.p
    if isinstance(t, tuple) and t[0] == "set":
        z, p = f"sorted({z})", f"sorted({p})"
    return z, p, t


