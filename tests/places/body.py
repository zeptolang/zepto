"""Random small bodies of code as a tree, their text in Zepto, and what they do, worked out by an interpreter in Python.

The interpreter below is the judge: it is written from SPEC.md ("where a name also exists in Python, it behaves as in Python")
and does not look at the compiler. A variable is an id; two ids may have the same name (one hides the other).
Expression: (kind, type, parts...). Statement: (kind, parts...). A block is a list of statements, everything else is a tuple."""
import math, random

INT, STR, BOOL, FLOAT, LI, LS, MAP, SET, OPT, TUP, PAIR, KIND, BIG, LL = TYPES = (
    "int", "str", "bool", "float", "[int]", "[str]", "{str: int}", "{int}", "int?", "(int, str)", "Pair", "Kind", "big", "[[int]]")
# `noted` is the global list of texts that helpers and bodies write to, `total` a number beside it
OVER = "integer overflow (use big for larger values)"
ZERO = "division by zero"
CHANGED = "the map or set changed size during the loop (loop over a copy: list(m))"

PRELUDE = '''struct Pair { a: int, s: str = "p", xs: [int] = [] }
enum Kind { One(n: int), Two(s: str, k: int), Nil }
let noted: [str] = []
let total = 0
fn take() -> str {
    let seen = f"{noted} {total}"
    noted.clear()
    total = 0
    return seen
}
fn yes() -> bool { return total > -1000000 }
fn tick(x: int) -> int {
    total += 1
    noted.append(f"t{x}")
    return x
}
fn risky(x: int) -> int {
    total += 1
    if x % 3 == 0 { fail(f"risky {x}") }
    total += 1
    return x * 2
}
fn deep(x: int) -> int {
    if x < 0 or x > 6 { fail(f"deep {x}") }
    if x == 0 { fail("bottom") }
    if x == 1 { return 1 }
    total += 1
    return deep(x - 2) + 1
}
fn safe(x: int) -> int {
    let r = 0
    try {
        r = 1
        r = risky(x)
        r += 100
    } catch _ {
        r += 10
    }
    return r
}
fn twice(f: fn(int) -> int, x: int) -> int {
    let r = f(x)
    return f(r) - r
}
fn attempt(f: fn(int) -> int, x: int) -> int {
    let r = x
    try {
        r += 1
        r = f(x) + r
    } catch e {
        r -= len(e)
    }
    return r
}
fn word(x: int) -> str {
    if x < 0 { fail("no word") }
    return "wxyz"[x % 4] * (x % 3)
}
fn grow(xs: [int], x: int) -> int {
    xs.append(x)
    if len(xs) > 5 { fail(f"full {len(xs)}") }
    return len(xs)
}
'''

class Fail(Exception): pass
class Break(Exception): pass
class Continue(Exception): pass
class Return(Exception): pass
class Discard(Exception): pass  # too long, too large: no use as a test

class Obj:
    def __init__(self, a, s, xs): self.a, self.s, self.xs = a, s, xs
class Set:
    def __init__(self, items=()): self.d = dict.fromkeys(items)
class Val:
    def __init__(self, name, *args): self.name, self.args = name, args

def show(v, top=True):
    if v is None: return "none"
    if v is True or v is False: return "true" if v else "false"
    if isinstance(v, str): return v if top else repr(v)
    if isinstance(v, list): return "[" + ", ".join(show(x, False) for x in v) + "]"
    if isinstance(v, tuple): return "(" + ", ".join(show(x, False) for x in v) + ")"
    if isinstance(v, dict): return "{" + ", ".join(show(k, False) + ": " + show(x, False) for k, x in v.items()) + "}"
    if isinstance(v, Set): return "{" + ", ".join(show(x, False) for x in v.d) + "}" if v.d else "set()"
    if isinstance(v, Obj): return f"Pair(a={v.a}, s={v.s!r}, xs={show(v.xs, False)})"
    if isinstance(v, Val): return v.name + ("(" + ", ".join(show(x, False) for x in v.args) + ")" if v.args else "")
    return repr(v)

HUGE = 2 ** 400  # a big beyond this is of no use as a test

def whole(n):
    if not -2 ** 63 <= n < 2 ** 63: raise Fail(OVER)
    return n

def number(s):
    try:
        if not s.isascii() or "_" in s or s != s.strip(): raise ValueError
        n = int(s)
    except ValueError: raise Fail(f"invalid number for int: {s!r}")
    if not -2 ** 63 <= n < 2 ** 63: raise Fail(f"{s} does not fit in an int (use big)")
    return n

def below(x):
    """is this index written as a negative number?"""
    return x[0] == "lit" and x[1] == INT and x[2] < 0 or x[0] == "neg" and x[2][0] == "lit" and x[2][2] > 0

# ---------------------------------------------------------------- the reckoning

class Env:
    def __init__(self, up=None): self.up, self.vars = up, {}
    def find(self, i):
        e = self
        while i not in e.vars:
            e = e.up
            if e is None: raise KeyError(i)
        return e.vars

class Run:
    def __init__(self, limit=4000): self.log, self.total, self.steps, self.limit = [], 0, 0, limit

    def tick(self, n=1):
        self.steps += n
        if self.steps > self.limit: raise Discard("steps")

    # helpers of the prelude
    def f_tick(self, x): self.total += 1; self.log.append(f"t{x}"); return x
    def f_risky(self, x):
        self.total += 1
        if x % 3 == 0: raise Fail(f"risky {x}")
        self.total += 1
        return whole(x * 2)
    def f_deep(self, x):
        if x < 0 or x > 6: raise Fail(f"deep {x}")
        if x == 0: raise Fail("bottom")
        if x == 1: return 1
        self.total += 1
        return self.f_deep(x - 2) + 1
    def f_safe(self, x):
        r = 1
        try: r = self.f_risky(x); r = whole(r + 100)
        except Fail: r = whole(r + 10)
        return r
    def f_twice(self, f, x): r = f(x); return whole(f(r) - r)
    def f_attempt(self, f, x):
        r = x
        try: r = whole(r + 1); r = whole(f(x) + r)
        except Fail as e: r = whole(r - len(e.args[0].encode()))
        return r
    def f_big(self, x): return x
    def f_word(self, x):
        if x < 0: raise Fail("no word")
        return "wxyz"[x % 4] * (x % 3)
    def f_grow(self, xs, x):
        xs.append(x)
        if len(xs) > 5: raise Fail(f"full {len(xs)}")
        return len(xs)
    # built-in
    def f_len(self, v): return len(v.d) if isinstance(v, Set) else len(v)
    def f_sum(self, v):
        n = 0
        for x in v: n = whole(n + x)
        return n
    def f_abs(self, x): return whole(abs(x))
    def f_min(self, a, b): return b if b < a else a
    def f_max(self, a, b): return b if b > a else a
    def f_str(self, v): return show(v)
    def f_int(self, s):
        if isinstance(s, str): return number(s)
        if not -2 ** 63 <= s < 2 ** 63: raise Fail("the value does not fit in an int")
        return s
    def f_parse_int(self, s):
        try: return number(s)
        except Fail: return None
    def f_float(self, x): return float(x)
    def f_sorted(self, v): return sorted(v)
    def f_set(self, v): return Set(v)

    def meth(self, v, name, a):
        self.tick()
        if isinstance(v, Set):
            if name == "add": v.d.setdefault(a[0]); return None
            if name == "discard": v.d.pop(a[0], None); return None
        if name == "copy": return v.copy() if not isinstance(v, Set) else Set(v.d)
        if isinstance(v, list):
            if name == "append": v.append(a[0]); return None
            if name == "extend": v.extend(a[0]); self.tick(len(v) // 8); return None
            if name == "pop":
                if not v: raise Fail("pop from an empty list")
                return v.pop()
            if name == "remove":
                if a[0] not in v: raise Fail("the value is not in the list")
                v.remove(a[0]); return None
            if name == "index":
                if a[0] not in v: raise Fail("the value is not in the list")
                return v.index(a[0])
            if name in ("sort", "reverse", "clear"): getattr(v, name)(); return None
        if isinstance(v, dict):
            if name == "get": return v.get(*a)
            if name == "setdefault": return v.setdefault(*a)
            if name == "keys": return list(v)
            if name == "values": return list(v.values())
        if isinstance(v, str):
            if name == "upper": return v.upper()
            if name == "find": return v.find(a[0])
            if name == "replace" and a[0]: return self.small(v.replace(*a))
            if name == "split": return v.split(a[0])
            if name == "join": return self.small(v.join(a[0]))
        raise AssertionError(name)

    def small(self, v):
        if len(v) > 300: raise Discard("size")
        return v

    def bin(self, op, a, b, big=False):
        self.tick()
        if big:
            if op in "+-*": n = a + b if op == "+" else a - b if op == "-" else a * b
            elif b == 0: raise Fail(ZERO)
            else: n = a // b if op == "//" else a % b
            if abs(n) > HUGE: raise Discard("size")
            return n
        if op == "+": return self.small(a + b) if isinstance(a, (str, list)) else self.num(a + b)
        if op == "-": return self.num(a - b)
        if op == "*":
            if isinstance(a, (str, list)):
                if b > 50: raise Discard("size")
                return self.small(a * b)
            return self.num(a * b)
        if op == "|": return Set([*a.d, *b.d])
        if b == 0: raise Fail(ZERO)
        if op == "//": return whole(a // b)
        if op == "%": return a % b
        if op == "/":
            r = a / b
            return r
        raise AssertionError(op)

    def num(self, n):
        if isinstance(n, float):
            if n != n or abs(n) > 1e300: raise Discard("float")
            return n
        return whole(n)

    def index(self, v, i, literal=False):
        if literal and not isinstance(v, dict):  # xs[-1] counts from the end only when it is written so
            if not -len(v) <= i: raise Fail(f"index out of range [{i + len(v)}]" + (f" with length {len(v)}" if isinstance(v, str) else ""))
            return v[i]
        if isinstance(v, dict):
            if i not in v: raise Fail(f"key {i!r} is not in the map")
            return v[i]
        if not 0 <= i < len(v):
            raise Fail(f"index out of range [{i}]" + (f" with length {len(v)}" if i >= 0 or isinstance(v, str) else ""))
        return v[i]

    def ev(self, x, env):
        k = x[0]; self.tick()
        if k == "lit": return x[2]
        if k == "var": return env.find(x[2])[x[2]]
        if k == "some": return self.ev(x[2], env)
        if k == "bin": a = self.ev(x[3], env); return self.bin(x[2], a, self.ev(x[4], env), x[1] == BIG)
        if k == "neg": v = -self.ev(x[2], env); return v if x[1] == BIG else self.num(v)
        if k == "not": return not self.ev(x[2], env)
        if k == "and": return self.ev(x[2], env) and self.ev(x[3], env)
        if k == "or": return self.ev(x[2], env) or self.ev(x[3], env)
        if k == "cmp":
            a = self.ev(x[3], env)
            for op, y in zip(x[2], x[4:]):
                b = self.ev(y, env)
                if not {"<": lambda: a < b, "<=": lambda: a <= b, ">": lambda: a > b, ">=": lambda: a >= b, "==": lambda: self.same(a, b), "!=": lambda: not self.same(a, b)}[op](): return False
                a = b
            return True
        if k == "in": a = self.ev(x[3], env); b = self.ev(x[4], env); return (a in (b.d if isinstance(b, Set) else b)) != x[2]
        if k == "list": return [self.ev(y, env) for y in x[2:]]
        if k == "tup": return tuple(self.ev(y, env) for y in x[2:])
        if k == "set": return Set([self.ev(y, env) for y in x[2:]])
        if k == "map":
            out = {}
            for a, b in x[2:]: a = self.ev(a, env); out[a] = self.ev(b, env)
            return out
        if k == "pair": return Obj(*[self.ev(y, env) for y in x[2:]])
        if k == "kind": return Val(x[2], *[self.ev(y, env) for y in x[3:]])
        if k == "call": return getattr(self, "f_" + x[2])(*[self.ev(y, env) for y in x[3:]])
        if k == "callv":
            f = env.find(x[2])[x[2]]
            return f(*[self.ev(y, env) for y in x[3:]])
        if k == "meth": v = self.ev(x[2], env); return self.meth(v, x[3], [self.ev(y, env) for y in x[4:]])
        if k == "ix": v = self.ev(x[2], env); return self.index(v, self.ev(x[3], env), below(x[3]))
        if k == "slice": v = self.ev(x[2], env); return v[x[3]:x[4]]
        if k == "fld": return getattr(self.ev(x[2], env), x[3])
        if k == "tix": return self.ev(x[2], env)[x[3]]
        if k == "else": v = self.ev(x[2], env); return self.ev(x[3], env) if v is None else v
        if k == "bang":
            v = self.ev(x[2], env)
            if v is None: raise Fail("the value is none")
            return v
        if k == "fstr": return self.small("".join(y if isinstance(y, str) else show(self.ev(y, env)) if y[0] != "fmt" else format(self.ev(y[2], env), y[3]) for y in x[2:]))
        if k == "ifx": return self.value(x[3] if self.ev(x[2], env) else x[4], env)
        if k == "matchx":
            v = self.ev(x[2], env)
            for pat, guard, body in x[3:]:
                e = self.fits(pat, guard, v, env)
                if e: return self.value(body, e)
            raise Discard("no arm")
        if k == "comp":  # kind, id, source, condition, element(s)
            out = []
            for v in self.items(self.ev(x[4], env)):
                e = Env(env); e.vars[x[3]] = v
                if x[5] is None or self.ev(x[5], e): out.append(tuple(self.ev(y, e) for y in x[6:]))
            return dict(out) if x[2] == "map" else [y for y, in out] if x[2] == "list" else Set([y for y, in out])
        if k == "sortk":
            keys = []
            source = list(self.ev(x[2], env))
            f = self.closure([x[3]], x[4], env)
            for v in source: keys.append(f(v))
            return [source[i] for i in sorted(range(len(source)), key=lambda i: keys[i])]
        if k == "pass": return getattr(self, "f_" + x[2])(self.closure([x[3]], x[4], env), self.ev(x[5], env))
        if k == "range": return range(self.ev(x[2], env), self.ev(x[3], env))
        raise AssertionError(k)

    def same(self, a, b):
        if isinstance(a, Val): return a.name == b.name and a.args == b.args
        return a == b

    def items(self, v):
        """what `for` goes over, with the changes made on the way"""
        if isinstance(v, (Set, dict)):
            d = v.d if isinstance(v, Set) else v
            n = len(d)
            for x in list(d):
                if len(d) != n: raise Fail(CHANGED)
                self.tick(); yield x
            if len(d) != n: raise Fail(CHANGED)
            return
        i = 0
        while i < len(v): self.tick(); yield v[i]; i += 1

    def both(self, m):
        for k in self.items(m): yield k, m[k]

    def pairs(self, v):
        for i, x in enumerate(self.items(v)): yield i, x

    def value(self, body, env):
        e = Env(env); self.block(body[0], e)
        return self.ev(body[1], e)

    def fits(self, pat, guard, v, env):
        e = Env(env); k = pat[0]
        if k == "p_lit": ok = v in pat[1:]
        elif k == "p_any": ok = True
        elif k == "p_bind": ok = True; e.vars[pat[1]] = v
        elif k == "p_none": ok = v is None
        elif k == "p_var":
            ok = v.name == pat[1]
            if ok:
                for i, a in zip(pat[2:], v.args):
                    if i: e.vars[i] = a
        elif k == "p_tup":
            ok = pat[1] is None or v[0] == pat[1]
            if ok:
                if pat[2]: e.vars[pat[2]] = v[0]
                e.vars[pat[3]] = v[1]
        return e if ok and (guard is None or self.ev(guard, e)) else None

    def closure(self, params, body, env):
        def call(*args):
            self.tick(3); e = Env(env)
            for p, a in zip(params, args): e.vars[p] = a
            self.depth = getattr(self, "depth", 0) + 1
            if self.depth > 40: raise Discard("depth")
            try:
                inner = Env(e); self.block(body[0], inner)
                return self.ev(body[1], inner)
            except Return as r: return r.args[0]
            finally: self.depth -= 1
        return call

    def block(self, body, env):
        for s in body: self.do(s, env)

    def inner(self, body, env): self.block(body, Env(env))

    def store(self, t, env):
        """evaluates the place of an assignment, once; gives how to read and write it"""
        if t[0] == "var": vs = env.find(t[2]); return (lambda: vs[t[2]]), (lambda v: vs.__setitem__(t[2], v))
        if t[0] == "ix":
            c = self.ev(t[2], env); i = self.ev(t[3], env); literal = below(t[3])
            def write(v):
                if not isinstance(c, dict): self.index(c, i, literal)
                c[i] = v
            return (lambda: self.index(c, i, literal)), write
        if t[0] == "fld": o = self.ev(t[2], env); return (lambda: getattr(o, t[3])), (lambda v: setattr(o, t[3], v))

    def do(self, s, env):
        k = s[0]; self.tick()
        if k == "let": env.vars[s[1]] = self.ev(s[3], env)
        elif k == "fn": env.vars[s[1]] = self.closure([p for p, _ in s[2]], s[4], env)
        elif k == "set": v = self.ev(s[2], env); self.store(s[1], env)[1](v)
        elif k == "aug":
            read, write = self.store(s[1], env); old = read(); v = self.ev(s[3], env)
            if isinstance(old, list): old.extend(v); self.small(old)  # in place, as in Python
            else: write(self.bin(s[2], old, v, s[1][1] == BIG))
        elif k == "swap":
            vs = [self.ev(y, env) for y in s[2]]
            for t, v in zip(s[1], vs): self.store(t, env)[1](v)
        elif k == "do": self.ev(s[1], env)
        elif k == "if":
            for c, body in s[1]:
                if self.ev(c, env): self.inner(body, env); return
            if s[2] is not None: self.inner(s[2], env)
        elif k == "while":
            while self.ev(s[1], env):
                try: self.inner(s[2], env)
                except Break: break
                except Continue: pass
        elif k == "for":
            for v in self.items(self.ev(s[2], env)):
                e = Env(env); e.vars[s[1]] = v
                try: self.block(s[3], Env(e))
                except Break: break
                except Continue: pass
        elif k == "for2":  # ids, source, way, block
            v = self.ev(s[2], env)
            pairs = self.pairs(v) if s[3] == "enumerate" else self.both(v) if s[3] == "items" else iter(list(zip(v, self.ev(s[5], env))))
            for a, b in pairs:
                self.tick(); e = Env(env); e.vars[s[1][0]] = a; e.vars[s[1][1]] = b
                try: self.block(s[4], Env(e))
                except Break: break
                except Continue: pass
        elif k == "let2": env.vars[s[1][0]], env.vars[s[1][1]] = self.ev(s[2], env)
        elif k == "try":
            try: self.inner(s[1], env)
            except Fail as f:
                e = Env(env)
                if s[2]: e.vars[s[2]] = f.args[0]
                self.inner(s[3], e)
        elif k == "break": raise Break
        elif k == "continue": raise Continue
        elif k == "ret": raise Return(self.ev(s[1], env))
        elif k == "fail": raise Fail(self.ev(s[1], env))
        elif k == "match":
            v = self.ev(s[1], env)
            for pat, guard, body in s[2]:
                e = self.fits(pat, guard, v, env)
                if e: self.inner(body, e); return
            raise Discard("no arm")
        elif k == "obs": self.log.append(" ".join(show(env.find(i)[i]) for i in s[1])); self.small(self.log)
        else: raise AssertionError(k)

def reckon(b):
    """(line, failed, has nothing against it as a test): what every place has to print"""
    r = Run(); e = Env(); failed = False
    try:
        try: r.block(b["decls"], e); r.block(b["stmts"], e); v = show(r.ev(b["x"], e))
        except Return as t: v = show(t.args[0])
        except Fail as f: v = "failed " + f.args[0]; failed = True
    except (OverflowError, RecursionError): raise Discard("python")
    return f"{v} {show(r.log)} {r.total}", failed

# ---------------------------------------------------------------- the text in Zepto

class Text:
    def __init__(self, names, where=None): self.n, self.where = names, where or {}

    def v(self, i): return self.where.get(i) or self.n[i]

    def x(self, x):
        k = x[0]; X = self.x
        if k == "lit":
            v = x[2]
            if v is None: return "none"
            if isinstance(v, bool): return "true" if v else "false"
            if isinstance(v, str): return '"' + v + '"'
            if x[1] == BIG and -2 ** 63 <= v < 2 ** 63: return f"big({v})"
            return f"({v!r})" if v < 0 else repr(v)
        if k == "var": return self.v(x[2])
        if k == "some": return X(x[2])
        if k == "bin": return f"({X(x[3])} {x[2]} {X(x[4])})"
        if k == "neg": return f"(-{X(x[2])})"
        if k == "not": return f"(not {X(x[2])})"
        if k in ("and", "or"): return f"({X(x[2])} {k} {X(x[3])})"
        if k == "cmp": return "(" + X(x[3]) + "".join(f" {op} {X(y)}" for op, y in zip(x[2], x[4:])) + ")"
        if k == "in": return f"({X(x[3])} {'not in' if x[2] else 'in'} {X(x[4])})"
        if k == "list": return "[" + ", ".join(map(X, x[2:])) + "]"
        if k == "tup": return "(" + ", ".join(map(X, x[2:])) + ")"
        if k == "set": return "{" + ", ".join(map(X, x[2:])) + "}" if x[2:] else "set()"
        if k == "map": return "{" + ", ".join(f"{X(a)}: {X(b)}" for a, b in x[2:]) + "}"
        if k == "pair": return f"Pair({X(x[2])}, s={X(x[3])}, xs={X(x[4])})"
        if k == "kind": return x[2] + ("(" + ", ".join(map(X, x[3:])) + ")" if x[3:] else "")
        if k == "call": return f"{x[2]}(" + ", ".join(map(X, x[3:])) + ")"
        if k == "callv": return f"{self.v(x[2])}(" + ", ".join(map(X, x[3:])) + ")"
        if k == "meth": return f"{X(x[2])}.{x[3]}(" + ", ".join(map(X, x[4:])) + ")"
        if k == "ix": return f"{X(x[2])}[{X(x[3])}]"
        if k == "slice": return f"{X(x[2])}[{'' if x[3] is None else x[3]}:{'' if x[4] is None else x[4]}]"
        if k == "fld": return f"{X(x[2])}.{x[3]}"
        if k == "tix": return f"{X(x[2])}[{x[3]}]"
        if k == "else": return f"({X(x[2])} ?? {X(x[3])})"
        if k == "bang": return f"{X(x[2])}!"
        if k == "fstr": return 'f"' + "".join(y if isinstance(y, str) else "{" + (self.safe(X(y)) if y[0] != "fmt" else X(y[2]) + ":" + y[3]) + "}" for y in x[2:]) + '"'
        if k == "ifx": return f"(if {X(x[2])} {self.value(x[3])} else {self.value(x[4])})"
        if k == "matchx": return f"(match {X(x[2])} {{\n" + "\n".join(f"{self.pat(p, g)} => {self.value(b)}" for p, g, b in x[3:]) + "\n})"
        if k == "comp":
            what = ": ".join(self.safe(X(y)) for y in x[6:]); cond = "" if x[5] is None else f" if {X(x[5])}"
            a, z = "[]" if x[2] == "list" else "{}"
            return f"{a}{what} for {self.v(x[3])} in {X(x[4])}{cond}{z}"
        if k == "sortk": return f"sorted({X(x[2])}, key={self.v(x[3])} => {self.fbody(x[4])})"
        if k == "pass": return f"{x[2]}({self.v(x[3])} => {self.fbody(x[4])}, {X(x[5])})"
        if k == "range": return f"range({X(x[2])}, {X(x[3])})"
        raise AssertionError(k)

    def safe(self, t): return f"({t})" if t[0] == "{" else t

    def last(self, x): return self.safe(self.x(x))

    def value(self, b): return "{\n" + self.block(b[0]) + self.last(b[1]) + "\n}"
    def fbody(self, b): return "{\n" + self.block(b[0]) + "return " + self.x(b[1]) + "\n}"
    def block(self, b): return "".join(self.s(s) + "\n" for s in b)
    def braces(self, b): return "{\n" + self.block(b) + "}"

    def pat(self, p, guard):
        k = p[0]
        t = {"p_lit": lambda: " | ".join(self.x(("lit", None, y)).strip("()") for y in p[1:]), "p_any": lambda: "_", "p_none": lambda: "none", "p_bind": lambda: self.v(p[1]),
             "p_var": lambda: p[1] + ("(" + ", ".join(self.v(i) if i else "_" for i in p[2:]) + ")" if p[2:] else ""),
             "p_tup": lambda: f"({p[1] if p[1] is not None else self.v(p[2]) if p[2] else '_'}, {self.v(p[3])})"}[k]()
        return t + (f" if {self.x(guard)}" if guard is not None else "")

    def let(self, s): return f"let {self.v(s[1])}: {s[2]} = {self.x(s[3])}"

    def s(self, s):
        k = s[0]; X = self.x
        if k == "let": return self.let(s) if s[4] else f"let {self.v(s[1])} = {X(s[3])}"
        if k == "fn":
            ps = ", ".join(f"{self.v(p)}: {t}" for p, t in s[2])
            return f"fn {self.v(s[1])}({ps}) -> {s[3]} {self.fbody(s[4])}" if s[5] else f"let {self.v(s[1])} = ({ps}) => {self.fbody(s[4])}"
        if k == "set": return f"{X(s[1])} = {X(s[2])}"
        if k == "aug": return f"{X(s[1])} {s[2]}= {X(s[3])}"
        if k == "swap": return ", ".join(map(X, s[1])) + " = " + ", ".join(map(X, s[2]))
        if k == "do": return X(s[1])
        if k == "if": return " elif ".join(f"{X(c)} {self.braces(b)}" for c, b in s[1]).join(["if ", ""]) + (f" else {self.braces(s[2])}" if s[2] is not None else "")
        if k == "while": return f"while {X(s[1])} {self.braces(s[2])}"
        if k == "for": return f"for {self.v(s[1])} in {X(s[2])} {self.braces(s[3])}"
        if k == "for2":
            src = f"enumerate({X(s[2])})" if s[3] == "enumerate" else f"{X(s[2])}.items()" if s[3] == "items" else f"zip({X(s[2])}, {X(s[5])})"
            return f"for {self.v(s[1][0])}, {self.v(s[1][1])} in {src} {self.braces(s[4])}"
        if k == "let2": return f"let {self.v(s[1][0])}, {self.v(s[1][1])} = {X(s[2])}"
        if k == "try": return f"try {self.braces(s[1])} catch {self.v(s[2]) if s[2] else '_'} {self.braces(s[3])}"
        if k in ("break", "continue"): return k
        if k == "ret": return "return " + X(s[1])
        if k == "fail": return f"fail({X(s[1])})"
        if k == "match": return f"match {X(s[1])} {{\n" + "\n".join(f"{self.pat(p, g)} => {self.braces(b)}" for p, g, b in s[2]) + "\n}"
        if k == "obs": return 'noted.append(f"' + " ".join("{" + self.v(i) + "}" for i in s[1]) + '")'
        raise AssertionError(k)

def indent(text):
    """for people: the depth of the braces; the texts in these programs hold only pairs of them"""
    out, depth = [], 0
    for line in text.split("\n"):
        line = line.strip()
        if not line: continue
        lead = len(line) - len(line.lstrip("})"))
        out.append("    " * max(0, depth - line[:lead].count("}")) + line); depth += line.count("{") - line.count("}")
    return "\n".join(out) + "\n"

# ---------------------------------------------------------------- random bodies

SMALL = {INT: 0, STR: "", BOOL: False, FLOAT: 0.0}

def plain(T):
    """the least value of a type"""
    if T in SMALL: return ("lit", T, SMALL[T])
    return {BIG: ("lit", BIG, 0), LL: ("list", LL), LI: ("list", LI), LS: ("list", LS), MAP: ("map", MAP), SET: ("set", SET), OPT: ("lit", OPT, None), TUP: ("tup", TUP, ("lit", INT, 0), ("lit", STR, "")),
            PAIR: ("pair", PAIR, ("lit", INT, 0), ("lit", STR, ""), ("list", LI)), KIND: ("kind", KIND, "Nil")}[T]

class Make:
    def __init__(self, rand, size): self.r, self.size, self.names, self.scopes, self.loop, self.ret, self.count, self.floor, self.right = rand, size, {}, [{}], 0, None, 0, 0, 0

    # names
    def new(self, T, hide=True):
        here = self.scopes[-1]; seen = self.visible()
        free = [n for n in "abcdefghjknpqrstuvz" if n not in here]
        n = self.r.choice([n for n in free if n in seen] or free) if hide and self.r.random() < 0.15 else self.r.choice([n for n in free if n not in seen] or free)
        self.count += 1; i = f"{n}{self.count}"; self.names[i] = n
        return i

    def declare(self, i, T, kind="var"): self.scopes[-1][self.names[i]] = (i, T, kind)

    def visible(self):
        out = {}
        for s in self.scopes: out.update(s)
        return out

    def vars(self, T, kinds=("var",)): return [i for i, t, k in self.visible().values() if t == T and k in kinds]
    def some(self, T):
        c = self.vars(T, ("var", "read")); return ("var", T, self.r.choice(c)) if c else None

    # values
    def maybe(self, d):
        """an int? that the compiler does not know to be an int"""
        v = self.vars(OPT, ("var", "read"))
        if v and self.r.random() < 0.7: return ("var", OPT, self.r.choice(v))
        return ("meth", OPT, self.atom(MAP), "get", self.e(STR, d)) if self.r.random() < 0.6 else ("call", OPT, "parse_int", self.e(STR, d))
    def lit(self, T):
        r = self.r
        if T == INT: return ("lit", INT, r.choice([0, 1, 2, 3, 4, 5, 6, 7, 9, 12, -1, -2, -5, 100] + [4611686018427387904] * (r.random() < 0.1)))
        if T == STR: return ("lit", STR, r.choice(["", "a", "b", "ab", "xyz", "7", "12", "a b", "-3"]))
        if T == BOOL: return ("lit", BOOL, r.random() < 0.5)
        if T == FLOAT: return ("lit", FLOAT, r.choice([0.0, 0.5, 1.25, 2.0, -3.5, 10.0]))
        if T == BIG: return ("lit", BIG, r.choice([0, 1, 3, 7, -2, 10 ** 6, 2 ** 63, -2 ** 63, 2 ** 64 + 5, 10 ** 25, -(10 ** 30)]))
        if T == LL: return ("list", LL, *[self.lit(LI) for _ in range(r.randint(0, 3))])
        if T == LI: return ("list", LI, *[self.lit(INT) for _ in range(r.randint(0, 4))])
        if T == LS: return ("list", LS, *[self.lit(STR) for _ in range(r.randint(0, 3))])
        if T == MAP: return ("map", MAP, *[(("lit", STR, k), self.lit(INT)) for k in r.sample(["a", "b", "ab", "7", "q"], r.randint(0, 3))])
        if T == SET: return ("set", SET, *[("lit", INT, k) for k in r.sample([0, 1, 2, 3, 5, 7, 12], r.randint(0, 3))])
        if T == OPT: return ("lit", OPT, None) if r.random() < 0.4 else ("some", OPT, self.lit(INT))
        if T == TUP: return ("tup", TUP, self.lit(INT), self.lit(STR))
        if T == PAIR: return ("pair", PAIR, self.lit(INT), self.lit(STR), self.lit(LI))
        k = r.randint(0, 2)
        return ("kind", KIND, "Nil") if k == 0 else ("kind", KIND, "One", self.lit(INT)) if k == 1 else ("kind", KIND, "Two", self.lit(STR), self.lit(INT))

    def atom(self, T): return (self.r.random() < 0.8 and self.some(T)) or self.lit(T)

    def e(self, T, d):
        r = self.r
        if d <= 0 or r.random() < 0.3: return self.atom(T)
        if self.size > 0 and r.random() < 0.14: return self.fork(T, d)
        again = [(i, t) for i, t, k in self.visible().values() if k == "self" and t[1] == T]
        if again and r.random() < 0.3: i, t = again[-1]; return ("callv", T, i, ("bin", INT, "-", ("var", INT, t[2]), ("lit", INT, 1)), *[self.e(u, d - 1) for u in t[0][1:]])
        if T == INT and self.size > 2 and r.random() < 0.05: return self.passed(d)
        E = lambda t: self.e(t, d - 1); own = [f for f, t, k in self.visible().values() if k == "fn" and t[1] == T]
        if own and r.random() < 0.35:
            f = r.choice(own); T2 = next(t for i, t, k in self.visible().values() if i == f)
            return ("callv", T, f, *[E(t) for t in T2[0]])
        def one(*ways):
            for _ in range(8):
                w = r.choice(ways)()
                if w: return w
            return self.atom(T)
        V = self.some
        if T == INT:
            def has(t, f): v = V(t); return v and f(v)
            return one(lambda: ("bin", INT, r.choice("++--*"), E(INT), E(INT)), lambda: ("bin", INT, r.choice(["//", "%"]), E(INT), E(INT)), lambda: ("neg", INT, E(INT)),
                lambda: ("call", INT, "tick", E(INT)), lambda: ("call", INT, "risky", E(INT)), lambda: ("call", INT, "risky", E(INT)), lambda: ("call", INT, "deep", E(INT)), lambda: ("call", INT, "safe", E(INT)),
                lambda: has(LI, lambda v: ("call", INT, "grow", v, E(INT))), lambda: ("call", INT, "len", E(r.choice([LI, LS, STR, MAP, SET]))), lambda: ("call", INT, "sum", E(LI)),
                lambda: has(LI, lambda v: ("ix", INT, v, E(INT))), lambda: has(LI, lambda v: ("meth", INT, v, "pop")), lambda: has(MAP, lambda v: ("ix", INT, v, E(STR))),
                lambda: has(MAP, lambda v: ("meth", INT, v, "get", E(STR), E(INT))), lambda: has(MAP, lambda v: ("meth", INT, v, "setdefault", E(STR), E(INT))),
                lambda: ("else", INT, self.maybe(d - 1), E(INT)), lambda: has(OPT, lambda v: ("bang", INT, v)), lambda: has(PAIR, lambda v: ("fld", INT, v, "a")), lambda: has(TUP, lambda v: ("tix", INT, v, 0)),
                lambda: ("call", INT, r.choice(["min", "max"]), E(INT), E(INT)), lambda: ("call", INT, "int", E(STR)), lambda: ("call", INT, "int", E(BIG)), lambda: ("call", INT, "len", self.atom(LL)), lambda: ("meth", INT, E(STR), "find", self.atom(STR)))
        if T == STR:
            return one(lambda: ("bin", STR, "+", E(STR), E(STR)), lambda: ("bin", STR, "+", E(STR), E(STR)), lambda: ("fstr", STR, "<", E(r.choice(TYPES)), ",", self.atom(INT), ">"), lambda: ("call", STR, "str", E(r.choice([INT, BOOL, LI, OPT, BIG]))), lambda: ("fstr", STR, ("fmt", INT, E(INT), r.choice([">6", "<5", "04d", "+d", "x"])), "|", ("fmt", FLOAT, E(FLOAT), r.choice([".2f", "8.1f"]))),
                lambda: ("slice", STR, self.atom(STR), r.choice([None, 0, 1, 2]), r.choice([None, 1, 2, 3])), lambda: ("call", STR, "word", E(INT)), lambda: ("meth", STR, self.atom(STR), "upper"), lambda: ("ix", STR, self.atom(STR), E(INT)),
                lambda: ("meth", STR, ("lit", STR, "-"), "join", E(LS)), lambda: ("bin", STR, "*", E(STR), ("lit", INT, r.randint(0, 3))), lambda: (V(PAIR) and ("fld", STR, V(PAIR), "s")), lambda: (V(TUP) and ("tix", STR, V(TUP), 1)),
                lambda: (V(LS) and ("ix", STR, V(LS), E(INT))))
        if T == BOOL:
            def pair():
                t = r.choice([INT, INT, INT, STR, LI, FLOAT, BIG]); return ("cmp", BOOL, (r.choice(["<", "<=", ">", ">=", "==", "!="]),), E(t), E(t))
            return one(pair, pair, pair, lambda: ("cmp", BOOL, (r.choice(["<", "<="]), r.choice(["<", "<="])), E(INT), E(INT), E(INT)), lambda: (r.choice(["and", "or"]), BOOL, E(BOOL), self.behind(d - 1)), lambda: (r.choice(["and", "or"]), BOOL, E(BOOL), self.behind(d - 1)),
                lambda: ("not", BOOL, E(BOOL)), lambda: ("in", BOOL, r.random() < 0.3, E(INT), E(LI)), lambda: ("in", BOOL, r.random() < 0.3, E(STR), self.atom(MAP)), lambda: ("in", BOOL, False, E(INT), self.atom(SET)),
                lambda: ("cmp", BOOL, (r.choice(["==", "!="]),), self.maybe(d - 1), ("lit", OPT, None)))
        if T == FLOAT: return one(lambda: ("bin", FLOAT, r.choice("+-*"), E(FLOAT), E(FLOAT)), lambda: ("bin", FLOAT, "/", E(INT), E(INT)), lambda: ("call", FLOAT, "float", E(INT)))
        if T == BIG: return one(lambda: ("bin", BIG, r.choice("+-*"), E(BIG), E(BIG)), lambda: ("bin", BIG, r.choice(["//", "%"]), E(BIG), E(BIG)), lambda: ("neg", BIG, E(BIG)), lambda: ("call", BIG, "big", E(INT)))
        if T == LL: return one(lambda: ("list", LL, *[E(LI) for _ in range(r.randint(1, 3))]), lambda: ("bin", LL, "+", E(LL), E(LL)), lambda: ("meth", LL, self.atom(LL), "copy"))
        if T == LI:
            return one(lambda: (V(LL) and ("ix", LI, V(LL), E(INT))), lambda: ("list", LI, *[E(INT) for _ in range(r.randint(1, 3))]), lambda: ("bin", LI, "+", E(LI), E(LI)), lambda: ("slice", LI, self.atom(LI), r.choice([None, 0, 1]), r.choice([None, 1, 2])), lambda: ("call", LI, "sorted", E(LI)),
                lambda: ("meth", LI, self.atom(LI), "copy"), lambda: self.comp(LI, d), lambda: self.comp(LI, d), lambda: ("bin", LI, "*", E(LI), ("lit", INT, r.randint(0, 3))), lambda: (V(PAIR) and ("fld", LI, V(PAIR), "xs")), lambda: ("meth", LI, self.atom(MAP), "values"), lambda: self.sortk(d))
        if T == LS: return one(lambda: ("list", LS, *[E(STR) for _ in range(r.randint(1, 3))]), lambda: self.comp(LS, d), lambda: ("meth", LS, E(STR), "split", ("lit", STR, r.choice(["a", " ", "b"]))), lambda: ("meth", LS, self.atom(MAP), "keys"))
        if T == MAP: return one(lambda: ("map", MAP, *[(E(STR), E(INT)) for _ in range(r.randint(1, 2))]), lambda: self.comp(MAP, d), lambda: ("meth", MAP, self.atom(MAP), "copy"))
        if T == SET: return one(lambda: ("call", SET, "set", E(LI)), lambda: ("bin", SET, "|", self.atom(SET), self.atom(SET)), lambda: self.comp(SET, d), lambda: ("set", SET, E(INT)))
        if T == OPT: return one(lambda: ("some", OPT, E(INT)), lambda: ("meth", OPT, self.atom(MAP), "get", E(STR)), lambda: ("call", OPT, "parse_int", E(STR)))
        if T == TUP: return ("tup", TUP, E(INT), E(STR))
        if T == PAIR: return ("pair", PAIR, E(INT), E(STR), E(LI))
        return r.choice([lambda: ("kind", KIND, "One", E(INT)), lambda: ("kind", KIND, "Two", E(STR), E(INT))])()

    def inside(self, f, loop=None, ret="same"):
        """f in a scope of its own; loop and ret: what break and return may do there"""
        old = self.loop, self.ret, self.floor; self.scopes.append({})
        if loop == 0 and ret not in (None, "same"): self.floor = len(self.scopes) - 2  # the body of a function, below it its parameters
        if loop is not None: self.loop = loop
        if ret != "same": self.ret = ret
        try: return f()
        finally: self.scopes.pop(); self.loop, self.ret, self.floor = old

    def behind(self, d):
        """the right side of `and` and `or`"""
        old = self.right; self.right = len(self.scopes)
        try: return self.e(BOOL, d)
        finally: self.right = old

    def valued(self, T, d, n=None): return (self.stmts(self.r.randint(0, 3) if n is None else n, d - 1), self.e(T, d - 1))

    def fork(self, T, d):
        """if or match as a value, with statements in the blocks"""
        self.size -= 4
        if self.r.random() < 0.6: return ("ifx", T, self.e(BOOL, d - 1), self.inside(lambda: self.valued(T, d)), self.inside(lambda: self.valued(T, d)))
        return ("matchx", T, *self.arms(d, lambda: self.valued(T, d)))

    def arms(self, d, body):
        r = self.r; T = r.choice([INT, INT, STR, KIND, TUP, OPT]); subject = self.maybe(d - 1) if T == OPT else self.e(T, d - 1); out = []
        def arm(pat, *binds, sure=False):
            def f():
                for i, t in binds: self.declare(i, t, "read")
                return (pat, self.e(BOOL, 1) if not sure and r.random() < 0.25 else None, self.inside(body))
            out.append(self.inside(f))
        if T in (INT, STR):
            seen = set()
            for _ in range(r.randint(1, 3)):
                vs = [v for v in dict.fromkeys(self.lit(T)[2] for _ in range(r.randint(1, 2))) if v not in seen]; seen |= set(vs)
                if vs: arm(("p_lit", *vs))
            if r.random() < 0.5: i = self.new(T); arm(("p_bind", i), (i, T))
        elif T == KIND:
            i, j, k = self.new(INT), self.new(STR), self.new(INT)
            if r.random() < 0.8: arm(("p_var", "One", i), (i, INT))
            if r.random() < 0.8 and self.names[j] != self.names[k]: arm(("p_var", "Two", j, k), (j, STR), (k, INT))
            if r.random() < 0.6: arm(("p_var", "Nil"))
        elif T == TUP:
            i, j = self.new(INT), self.new(STR); arm(("p_tup", r.choice([0, 1, 3]), None, j), (j, STR))
            if self.names[i] != self.names[j]: arm(("p_tup", None, i, j), (i, INT), (j, STR))
        else: arm(("p_none",), sure=True); i = self.new(INT); arm(("p_bind", i), (i, INT))
        sure = [p for p, g, _ in out if g is None]
        if any(p[0] == "p_bind" or p[0] == "p_tup" and p[1] is None for p in sure) or {p[1] for p in sure if p[0] == "p_var"} == {"One", "Two", "Nil"}: return (subject, *out)
        out.append((("p_any",), None, self.inside(body)))
        return (subject, *out)

    def comp(self, T, d):
        r = self.r; i = self.new(INT); src = self.e(LI, d - 1) if r.random() < 0.6 else ("range", LI, ("lit", INT, 0), ("lit", INT, r.randint(0, 5)))
        def f():
            self.declare(i, INT); c = self.e(BOOL, d - 1) if r.random() < 0.5 else None
            what = (self.e(STR, d - 1), self.e(INT, d - 1)) if T == MAP else (self.e(STR if T == LS else INT, d - 1),)
            return ("comp", T, {MAP: "map", SET: "set"}.get(T, "list"), i, src, c, *what)
        return self.inside(f, loop=0, ret=None if r.random() < 0.7 else "same")

    def sortk(self, d):
        i = self.new(INT)
        def f(): self.declare(i, INT); return self.inside(lambda: self.valued(INT, d, self.r.randint(0, 1)))
        src = self.e(LI, d - 1)
        return ("sortk", LI, src, i, self.inside(f, loop=0, ret=INT))

    def passed(self, d):
        """a function value given to a helper that calls it"""
        self.size -= 2; i = self.new(INT)
        def f(): self.declare(i, INT); return self.inside(lambda: self.valued(INT, d, self.r.randint(1, 2)))
        return ("pass", INT, self.r.choice(["twice", "attempt", "attempt"]), i, self.inside(f, loop=0, ret=INT), self.e(INT, d - 1))

    # statements
    def stmts(self, n, d):
        out = []
        for _ in range(n):
            if self.size <= 0: break
            self.size -= 1; out.append(self.stmt(d))
        if out and self.r.random() < 0.12: out += self.leave(d)
        return out

    def leave(self, d):
        ways = [("fail", self.e(STR, 1))]
        if self.loop: ways += [("break",), ("continue",), ("break",), ("continue",)]
        if self.ret: ways += [("ret", self.e(self.ret, 1))] * 2
        return [self.r.choice(ways)]

    def block(self, d, n=None): return self.inside(lambda: self.stmts(self.r.randint(1, 3) if n is None else n, d - 1))

    def change(self, d):
        """an assignment to something that is there"""
        r = self.r
        # an int? that a function value, or a block to the right of `and` and `or`, sets to none, after it was seen with a value outside, is
        # an error when it runs: "the value is none" (known, never silent)
        ours = {i for s in self.scopes[max(0, self.floor, self.right):] for i, _, _ in s.values()}
        all_ = [(i, t) for i, t, k in self.visible().values() if k == "var" and (t != OPT or i in ours)]
        if not all_: return ("do", ("call", INT, "tick", self.e(INT, d)))
        i, T = r.choice(all_); v = ("var", T, i); E = lambda t: self.e(t, d); way = r.random()
        if way < 0.35: return ("set", v, E(T))
        if T == INT: return ("aug", v, r.choice(["+", "+", "-", "*", "//", "%"]), E(INT))
        if T == STR: return ("aug", v, "+", E(STR))
        if T == FLOAT: return ("aug", v, r.choice("+-*"), E(FLOAT))
        if T == LI:
            return r.choice([lambda: ("do", ("meth", None, v, "append", E(INT))), lambda: ("do", ("meth", None, v, "append", E(INT))), lambda: ("set", ("ix", INT, v, E(INT)), E(INT)), lambda: ("aug", ("ix", INT, v, E(INT)), "+", E(INT)), lambda: ("aug", v, "+", self.atom(LI)),
                lambda: ("do", ("meth", None, v, "extend", E(LI))), lambda: ("do", ("meth", None, v, r.choice(["sort", "reverse", "clear"]))), lambda: ("do", ("meth", None, v, "remove", E(INT))), lambda: ("do", ("meth", INT, v, "pop"))])()
        if T == BIG: return ("aug", v, r.choice(["+", "-", "*", "//", "%"]), E(BIG))
        if T == LL: return r.choice([lambda: ("do", ("meth", None, v, "append", E(LI))), lambda: ("do", ("meth", None, ("ix", LI, v, E(INT)), "append", E(INT))), lambda: ("aug", ("ix", LI, v, self.atom(INT)), "+", self.lit(LI)), lambda: ("set", ("ix", LI, v, E(INT)), E(LI)), lambda: ("aug", ("ix", INT, ("ix", LI, v, E(INT)), E(INT)), "+", E(INT))])()
        if T == LS: return ("do", ("meth", None, v, "append", E(STR)))
        if T == MAP: return ("set", ("ix", INT, v, E(STR)), E(INT)) if way < 0.7 else ("aug", ("ix", INT, v, E(STR)), "+", E(INT))
        if T == SET: return ("do", ("meth", None, v, r.choice(["add", "add", "discard"]), E(INT)))
        if T == PAIR: return r.choice([lambda: ("set", ("fld", INT, v, "a"), E(INT)), lambda: ("aug", ("fld", INT, v, "a"), "+", E(INT)), lambda: ("aug", ("fld", STR, v, "s"), "+", E(STR)), lambda: ("do", ("meth", None, ("fld", LI, v, "xs"), "append", E(INT)))])()
        return ("set", v, E(T))

    def stmt(self, d):
        r = self.r; way = r.random()
        if d <= 0 or way < 0.38: return self.change(max(1, d))
        if way < 0.46:
            T = r.choice(TYPES); x = self.e(T, d); i = self.new(T); self.declare(i, T); return ("let", i, T, x, T not in (INT, STR, BOOL) or r.random() < 0.4)
        if way < 0.60: return self.attempt(d)
        if way < 0.70:
            arms = [(self.e(BOOL, d), self.block(d)) for _ in range(r.choice([1, 1, 1, 2]))]; return ("if", tuple(arms), self.block(d) if r.random() < 0.5 else None)
        if way < 0.78: return self.each(d)
        if way < 0.83:
            fuel = ("var", INT, self.fuel)
            if self.names[self.fuel] not in self.visible() or self.visible()[self.names[self.fuel]][0] != self.fuel: return self.change(d)
            c = ("and", BOOL, ("cmp", BOOL, (">",), fuel, ("lit", INT, 0)), self.behind(d))
            return ("while", c, [("aug", fuel, "-", ("lit", INT, 1))] + self.inside(lambda: self.stmts(r.randint(1, 3), d - 1), loop=1))
        if way < 0.88: return self.function(d)
        if way < 0.93: return ("match", *(lambda a: (a[0], a[1:]))(self.arms(d, lambda: self.stmts(r.randint(1, 2), d - 1))))
        if way < 0.96:
            T = r.choice([INT, STR]); c = self.vars(T)
            if len(c) > 1: a, b = r.sample(c, 2); return ("swap", (("var", T, a), ("var", T, b)), (("var", T, b), self.e(T, 1)))
        if way < 0.98: return ("do", ("call", INT, r.choice(["tick", "risky"]), self.e(INT, d)))
        return ("if", ((self.e(BOOL, d), self.inside(lambda: self.leave(d))),), None)

    def attempt(self, d):
        r = self.r; body = self.block(d, r.randint(2, 4)); i = self.new(STR) if r.random() < 0.7 else None
        def f():
            if i: self.declare(i, STR, "read")
            return self.block(d, r.choice([0, 1, 1, 2]))
        return ("try", body, i, self.inside(f))

    def both(self, d):
        """a loop with two names, or a tuple taken apart"""
        r = self.r; way = r.choice(["enumerate", "items", "zip", "let", "let"]); more = ()
        if way == "let": x = self.e(TUP, d - 1); i, j = self.new(INT), self.new(STR); T = STR
        elif way == "items": x = self.atom(MAP); i, j = self.new(STR), self.new(INT); T = INT
        elif way == "zip": x, more = self.e(LI, d - 1), (self.e(LS, d - 1),); i, j = self.new(INT), self.new(STR); T = STR
        else: T = r.choice([INT, STR]); x = self.e(LI if T == INT else STR, d - 1); i, j = self.new(INT), self.new(T)
        if self.names[i] == self.names[j]: return self.change(d)
        if way == "let": self.declare(i, INT); self.declare(j, STR); return ("let2", (i, j), x)
        def f(): self.declare(i, STR if way == "items" else INT); self.declare(j, T); return self.block(d)
        return ("for2", (i, j), x, way, self.inside(f, loop=1), *more)

    def each(self, d):
        r = self.r;
        if r.random() < 0.35: return self.both(d)
        T, src = r.choice([lambda: (INT, ("range", LI, ("lit", INT, 0), ("lit", INT, r.randint(1, 4)))), lambda: (INT, self.e(LI, 1)), lambda: (INT, self.atom(LI)), lambda: (STR, self.atom(STR)), lambda: (STR, self.atom(MAP)), lambda: (INT, self.atom(SET))])()
        i = self.new(T)
        def f(): self.declare(i, T); return self.block(d)
        return ("for", i, src, self.inside(f, loop=1))

    def function(self, d):
        r = self.r; self.size -= 2; T = r.choice([INT, INT, STR, BOOL, LI, OPT]); i = self.new(T, hide=False); ps = []; again = r.random() < 0.3
        def f():
            for t in ([INT] if again else []) + r.choices([INT, INT, STR, LI], k=r.randint(0, 2)): p = self.new(t); self.declare(p, t, "read" if again and not ps else "var"); ps.append((p, t))
            if again: self.scopes[-2][self.names[i]] = (i, (tuple(t for _, t in ps), T, ps[0][0]), "self")
            b = self.inside(lambda: self.valued(T, d, r.randint(1, 3)))
            return ([("if", ((("cmp", BOOL, ("<=",), ("var", INT, ps[0][0]), ("lit", INT, 0)), [("ret", self.e(T, 0))]),), None)] + b[0], b[1]) if again else b
        body = self.inside(f, loop=0, ret=T); self.declare(i, (tuple(t for _, t in ps), T), "fn")
        return ("fn", i, tuple(ps), T, body, again or r.random() < 0.5)

    def body(self):
        r = self.r; few = r.random() < 0.3; decls = []
        T = r.choice([STR, STR, STR, INT, INT, LI, LS, MAP, OPT, TUP, PAIR, KIND, BOOL, FLOAT, SET, BIG, LL]); self.ret = T if r.random() < 0.3 else None
        may_ret = self.ret is not None
        for t in [INT, STR if few else LI] + [r.choice([INT, STR, BOOL, FLOAT] if few else TYPES) for _ in range(r.randint(1, 4))] + [INT]:
            i = self.new(t, hide=False); decls.append(("let", i, t, self.lit(t), True))
            if len(decls) and t == INT: self.fuel = i
            self.declare(i, t)
        fuel = decls[-1]; decls[-1] = (*fuel[:3], ("lit", INT, r.choice([3, 5, 8])), True); self.scopes[0][self.names[fuel[1]]] = (fuel[1], INT, "read")
        stmts = self.stmts(r.randint(2, 6), r.choice([2, 3, 3]))
        own = [s[1] for s in decls]; x = self.inside(lambda: self.e(T, 2))
        return {"names": self.names, "decls": decls, "stmts": stmts + [("obs", tuple(own))], "x": x, "T": T, "ret": may_ret, "few": few}
