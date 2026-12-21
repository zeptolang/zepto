#!/usr/bin/env python3
"""Sorts, lists, maps, sets, strings, integers and floats: random operations, judged by a model in Python and compared
between the builds. usage: ops_check.py SEED CASES (see drive.py for VARIANTS)"""
import collections, heapq, math, random, sys
from decimal import Decimal
from drive import outputs, compare
r = random.Random(int(sys.argv[1])); N = int(sys.argv[2])
BIG = [0, 1, -1, 2, -2, 7, 8, 9, 10, -10, 63, 64, 65, 255, 256, 999, 1000, 2 ** 31, 2 ** 32, 2 ** 53, 2 ** 53 + 1, 3037000499, 3037000500, -3037000500, 2 ** 62, 2 ** 63 - 1, -2 ** 63, -2 ** 63 + 1, 10 ** 18, 10 ** 18 - 1]
ALPHA = [b"a", b"b", b"A", b"Z", b"e", b" ", b"\t", b"\n", b"\r", b",", b"0", b"7", b"-", b"\xc3\xa9", b"\xe6\x97\xa5", b"\xf0\x9f\x98\x80", b"\x00", b"'", b'"', b"\\", b"\x7f", b"\xc3\x84"]
class Skip(Exception): pass


def I():
    k = r.random()
    return r.choice(BIG) if k < .4 else r.randint(-50, 50) if k < .6 else r.randint(-2 ** 63, 2 ** 63 - 1) if k < .8 else r.randint(-2 ** r.randint(1, 63), 2 ** r.randint(1, 62))


def F():
    k = r.random()
    if k < .2: return r.choice([0.0, -0.0, 1.0, -1.0, .5, 1.5, 2.5, 3.5, .1, 1e15, 1e16, 1e17, 1e-4, 1e-5, 9.995, 1.005, 2.675, 1e22, 1e23, 5e-324, 1.7976931348623157e308, 2.0 ** 63, -2.0 ** 63, 2.0 ** 53, 999999.5, 0.05, 9.5, 99.5, float("inf"), -float("inf")])
    if k < .5: return round(r.uniform(-1000, 1000), r.randint(0, 6))
    if k < .7: return r.randint(-10 ** 6, 10 ** 6) / 2 ** r.randint(0, 20)
    return math.ldexp(r.random() - .5, r.randint(-60, 80) if r.random() < .8 else r.randint(-1070, 1020))


def S(n=None):
    n = r.choice([0, 1, 2, 3, 5, 8, 15, 16, 17, 31, 33, 70, 200]) if n is None else n
    al = r.sample(ALPHA, r.randint(1, 6)) if r.random() < .7 else ALPHA
    return b"".join(r.choice(al) for _ in range(n))


def show(v):
    if isinstance(v, bool): return "true" if v else "false"
    if v is None: return "none"
    if isinstance(v, list): return "[" + ", ".join(map(show, v)) + "]"
    if isinstance(v, tuple): return "(" + ", ".join(map(show, v)) + ")"
    if isinstance(v, dict): return "{" + ", ".join(show(k) + ": " + show(x) for k, x in v.items()) + "}"
    return repr(v)


def chk(v):
    if not -2 ** 63 <= v < 2 ** 63: raise OverflowError
    return v


xs, m, s_, t = [], {}, {}, {}
def nneg(*a):
    if any(x < 0 for x in a): raise IndexError


def list_op(op, a, b):
    global xs
    if op == "append": xs.append(a)
    elif op == "insert":
        xs.insert(a, b)
    elif op == "pop": return show(xs.pop())
    elif op == "pop0": return show(xs.pop(0))
    elif op == "popi": nneg(a); return show(xs.pop(a))
    elif op == "remove": xs.remove(a)
    elif op == "index": return show(xs.index(a))
    elif op == "count": return show(xs.count(a))
    elif op == "in": return show(a in xs)
    elif op == "get": nneg(a); return show(xs[a])
    elif op == "set": nneg(a); xs[a] = b
    elif op == "slice": nneg(a, b); return show(xs[a:b])
    elif op == "from": nneg(a); return show(xs[a:])
    elif op == "to": nneg(b); return show(xs[:b])
    elif op == "rev": return show(xs[::-1])
    elif op == "step": nneg(a, b); return show(xs[a:b:3])
    elif op == "reverse": xs.reverse()
    elif op == "extend": xs.extend(xs[:3])
    elif op == "sort": xs.sort()
    elif op == "mul": return show(xs[:4] * 3)
    elif op == "sum": return show(chk(sum(xs)))
    elif op == "clear": xs.clear()
    elif op == "last": return show(xs[-1])
    return str(len(xs))


def map_op(op, a, b):
    k = "k" + str(a); q = (a % 5, k)
    A = ((m, a), (s_, k), (t, q))
    if op == "set":
        for d, x in A: d[x] = b
    elif op == "add":
        for d, x in A: d[x] = chk(d.get(x, 0) + b)
    elif op == "get": return "".join(show(d[x]) for d, x in A)
    elif op == "geto": return "".join(show(d.get(x)) for d, x in A)
    elif op == "pop": return "".join(show(d.pop(x)) for d, x in A)
    elif op == "popd": return "".join(show(d.pop(x, -1)) for d, x in A)
    elif op == "in": return "".join(show(x in d) for d, x in A)
    elif op == "setd": return "".join(show(d.setdefault(x, b)) for d, x in A)
    elif op == "all": return show(m) + show(s_) + show(t)
    elif op == "keys": return show(list(m)) + show(list(s_.values())) + show(list(t.items()))
    elif op == "copy": c = dict(m); c[a] = b; return show(len(c)) + show(c == m)
    elif op == "upd": m.update({x: b for x in range(a, a + 5)}); return show(len(m))
    elif op == "clear": m.clear(); s_.clear(); t.clear()
    return f"{len(m)} {len(s_)} {len(t)}"


def sorts(kind, v):
    p = [(x, str(x % 100), x % 1000 / 8, i) for i, x in enumerate(v)]
    K = {"int": lambda p: p[0], "neg": lambda p: -p[0], "str": lambda p: p[1], "float": lambda p: p[2], "tup": lambda p: (p[0] % 7, p[1]), "bool": lambda p: p[0] % 2 == 0, "low": lambda p: p[0] & 255}
    if kind in K: p = sorted(p, key=K[kind])
    elif kind == "tuprev": p = sorted(p, key=lambda p: (p[0] % 7, p[2], p[1]), reverse=True)
    elif kind.endswith("rev") and kind[:-3] in K: p = sorted(p, key=K[kind[:-3]], reverse=True)
    elif kind == "plain": return show(sorted(v))
    elif kind == "plainrev": return show(sorted(v, reverse=True))
    elif kind == "strs": return show(sorted(map(str, v)))
    elif kind == "floats": return show(sorted(x / 4 for x in v))
    elif kind == "pairs": return show(sorted((x % 5, x) for x in v))
    elif kind == "lists": return show(sorted([[x % 3, x % 4, x] for x in v], reverse=True))
    elif kind == "bigs": return show(sorted(x * 10 ** 10 for x in v))
    elif kind == "minmax": return f"{min(p, key=lambda p: p[0] % 10)[3]} {max(p, key=lambda p: p[0] % 10)[3]} {min(v)} {max(v)}"
    elif kind == "heap":
        h, o = [], []
        for i, x in enumerate(v):
            heapq.heappush(h, (x, i))
            if i % 3 == 2: o.append(heapq.heappop(h)[1])
        while h: o.append(heapq.heappop(h)[1])
        return show(o)
    return show([q[3] for q in p])


WS = b" \t\n\r\x0b\x0c"
def hx(x): return x.hex()
def hxs(v): return ",".join(x.hex() for x in v)
def u(s): return s.decode("utf-8")
def text(op, s, x, y, i, j):
    if op == "split":
        if not x: raise ValueError
        return hxs(s.split(x))
    if op == "ws": return hxs(s.split())
    if op == "lines": return hxs(s.splitlines())
    if op == "replace":
        return hx(u(s).replace(u(x), u(y)).encode())
    if op == "find": return show(s.find(x))
    if op == "findi":
        nneg(i); return show(s.find(x, i))
    if op == "rfind": return show(s.rfind(x))
    if op == "count": return show(u(s).count(u(x)))
    if op == "in": return show(x in s)
    if op == "starts": return show(s.startswith(x)) + show(s.endswith(x))
    if op == "remove": return hx(s[len(x):] if s.startswith(x) else s) + "," + hx(s[:len(s) - len(x)] if s.endswith(x) else s)
    if op == "strip": return ",".join(hx(f(WS)) for f in (s.strip, s.lstrip, s.rstrip))
    if op == "stripx": return ",".join(hx(f(u(x)).encode()) for f in (u(s).strip, u(s).lstrip, u(s).rstrip))
    if op == "slice": nneg(i, j); return hx(s[i:j])
    if op == "at": nneg(i); return hx(s[i:i + 1]) if i < len(s) else s[i]
    if op == "last": return hx(s[-1:]) if s else s[-1]
    if op == "cmp": return show(s < x) + show(s == x) + show(s >= x)
    if op == "cat": return hx(s + x + y) + hx(s * 3)
    if op == "just": return ",".join(hx(f(max(i, 0)).encode()) for f in (u(s).ljust, u(s).rjust, u(s).center, u(s).zfill))
    if op == "low": return hx(u(s).lower().encode()) + "," + hx(u(s).upper().encode())
    if op == "is": return "".join(show(f()) for f in (s.isdigit, s.isalpha, s.isalnum, s.isspace, s.isupper, s.islower))
    if op == "chars": return show([ord(c) for c in u(s)])
    if op == "join":
        if not y: raise ValueError
        return hx(x.join(s.split(y)))
    if op == "repr": return show([u(s)])
    if op == "rev": return hx(u(s)[::-1].encode())  # by characters
    if op == "eqat": return show([k for k in range(min(len(s), len(x))) if s[k] == x[k]])
    if op == "vowel": return show([k for k in range(len(s)) if s[k] == 97 or s[k] < 10 or s[k] in b"eio"])
    raise Skip


def tdiv(a, b): q = abs(a) // abs(b); return q if (a < 0) == (b < 0) else -q
def arith(op, a, b):
    if op in "+-*" and len(op) == 1: return show(chk({"+": a + b, "-": a - b, "*": a * b}[op]))
    if op == "//": return show(chk(a // b))
    if op == "%": return show(a % b)
    if op == "/": return show(a / b) if max(abs(a), abs(b)) <= 2 ** 53 else show(float(a) / float(b))
    if op == "**":
        nneg(b)
        if abs(a) > 1 and b > 64: raise OverflowError
        return show(chk(a ** b if abs(a) > 1 else a ** (b % 2 + 2 if b else 0)))
    if op == "<<":
        nneg(b)
        if b > 64 and a: raise OverflowError
        return show(chk(a << b if a else 0))
    if op == ">>": nneg(b); return show(a >> b)
    if op in "&|^": return show({"&": a & b, "|": a | b, "^": a ^ b}[op])
    if op == "~": return show(~a) + show(chk(-b))
    if op == "abs": return show(chk(abs(a)))
    if op == "divmod": chk(a // b); return show(divmod(a, b))
    if op == "trunc": q = chk(tdiv(a, b)); return show(q) + show(a - q * b)
    if op == "gcd": return show(chk(math.gcd(a, b)))
    if op == "powm": chk(abs(b)); return show(pow(a, abs(b) % 1000, 1000007))
    if op == "isqrt": nneg(a); return show(math.isqrt(a))
    if op == "float": return show(float(a))
    if op == "c10": return "".join(show(a // d) + show(a % d) for d in (10, 7, 8, 1000000007))
    if op == "cn": return show(a // -3) + show(a % -3) + show(a % -8) + show(a // -8)
    if op == "c1": return show(chk(a // -1))
    if op == "cm": return show(chk(a * 7)) + show(chk(a * -5)) + show(chk(a * 1024))
    if op == "cmp": return show(a < b) + show(a <= b) + show(a == b) + show(float(a) < float(b))
    if op == "big": return show(a * b * a) + show(a // b) + show(a % b) + show(chk(a + b))
    if op == "fmt": return f"{a:d}|{a:>25}|{a:<8}|{a:^9}|{a:012d}|{a:+d}|{a:,}|{a:x}|{a:X}|{a:b}|{a:o}|{a:_}|{a: d}|{a:*^22}|{a:.1f}|{a:.2e}"


def floats(op, a, b, n):
    if op == "str": return show(a)
    if op == "fmt": return f"{a:.0f}|{a:.1f}|{a:.2f}|{a:.3f}|{a:.6f}|{a:.12f}|{a:e}|{a:.3e}|{a:g}|{a:.10g}|{a:10.2f}|{a:<12.4f}|{a:+.2f}|{a:,.2f}|{a:%}|{a:.1%}|{a:010.3f}|{a:f}"
    if op == "round": return show(round(a, n)) + show(chk(round(a)))
    if op == "floor": return show(chk(math.floor(a))) + show(chk(math.ceil(a))) + show(chk(int(a)))
    if op == "+": return show(a + b)
    if op == "*": return show(a * b)
    if op == "/": return show(a / b)
    if op == "%": return show(a % b)
    if op == "//": return show(a // b)
    if op == "cmp": return show(a < b) + show(a <= b) + show(a == b) + show(a != b) + show(min(a, b)) + show(max(a, b))
    if op == "sqrt": return show(math.sqrt(a))
    if op == "parse": return show(True)


SORTS = "int intrev neg str strrev float floatrev tup tuprev bool low plain plainrev strs floats pairs lists bigs minmax heap".split()
LIST = "append append append append insert insert pop pop0 popi remove index count in get set slice from to rev step reverse extend extend sort mul sum last".split()
MAP = "set set set add add get geto pop popd in setd all keys copy upd".split()
STR = "split ws lines replace find findi rfind count in starts remove strip stripx slice at last cmp cat just low is chars join repr rev eqat vowel int float".split()
INT = "+ - * // % / ** << >> & | ^ ~ abs divmod trunc gcd powm isqrt float c10 cn c1 cm cmp big fmt".split()
FLT = "str fmt round floor + * / % // cmp sqrt parse".split()
cases, want = [], []
span = 30
for c in range(N):
    k = r.random()
    if r.random() < .002: span = r.choice([5, 30, 300, 5000])
    a, b = (r.randint(-2, span) for _ in "ab")
    if k < .08:
        op = r.choice(SORTS); n = r.choice([0, 1, 2, 3, 10, 20, 63, 64, 65, 129, 300, 1000, 3000]) if r.random() < .3 else r.randint(0, 40)
        w = r.choice([3, 50, 2 ** 16, 2 ** 40, 2 ** 62]); v = [r.randint(-w, w) for _ in range(n)]
        z = r.random()
        if z < .1: v.sort()
        elif z < .2: v.sort(reverse=True)
        elif z < .3: v = v[: n // 2] + sorted(v[n // 2:])
        L, f = f"sort\t{op}\t{','.join(map(str, v))}", (sorts, op, v)
    elif k < .3: op = r.choice(LIST) if r.random() > .0005 else "clear"; L, f = f"list\t{op}\t{a}\t{b}", (list_op, op, a, b)
    elif k < .31: L, f = "lists", (lambda: show(xs),)
    elif k < .5: op = r.choice(MAP) if r.random() > .0005 else "clear"; L, f = f"map\t{op}\t{a}\t{b}", (map_op, op, a, b)
    elif k < .53:
        A, B = ([r.randint(0, span) for _ in range(r.randint(0, 40))] for _ in "ab"); op = r.choice("|&-^")
        def st(op, A, B): A, B = set(A), set(B); R = {"|": A | B, "&": A & B, "-": A - B, "^": A ^ B}[op]; return str(len(R)) + show(sorted(R)) + show(A == B)
        L, f = f"set\t{op}\t{','.join(map(str, A))}\t{','.join(map(str, B))}", (st, op, A, B)
    elif k < .75:
        op = r.choice(STR); s = S()
        if op in ("int", "float"): s = r.choice([str(I()).encode(), repr(F()).encode(), str(I()).encode() + r.choice([b"0", b" ", b"_1", b"x"]), b" " + str(I()).encode(), b"+" + str(abs(I())).encode()])
        x = r.choice([S(1), S(2), b"", s[r.randint(0, len(s)):][:r.randint(1, 4)], S(1)])
        y = S(r.randint(0, 2)); i, j = (r.randint(-1, len(s) + 2) for _ in "ij")
        if op == "eqat": x = bytes(c if r.random() < .5 else 98 for c in s) + x
        L, f = f"str\t{op}\t{s.hex()}\t{x.hex()}\t{y.hex()}\t{i}\t{j}", (text, op, s, x, y, i, j)
    elif k < .88: op = r.choice(INT); a, b = I(), I() if op not in ("**", "<<", ">>") or r.random() < .2 else r.randint(-1, 66); L, f = f"int\t{op}\t{a}\t{b}", (arith, op, a, b)
    else: op = r.choice(FLT); a, b, n = F(), F(), r.randint(0, 12); L, f = f"float\t{op}\t{a!r}\t{b!r}\t{n}", (floats, op, a, b, n)
    cases.append(L)
    try: want.append(f[0](*f[1:]))
    except Skip: want.append(None)
    except UnicodeDecodeError: want.append(None)
    except (IndexError, KeyError, ValueError, OverflowError, ZeroDivisionError): want.append("ERR")
outs = outputs("ops_drv", ("\n".join(cases) + "\n").encode())
recs, bad = compare("ops", outs, b"\n", cases + [""])
judged = pybad = 0
classes = collections.Counter()
for c, w, o in zip(cases, want, recs):
    if w is None: continue
    judged += 1
    o = o.decode("utf-8", "replace")
    if o == w or w == "ERR" and o.startswith("ERR"): continue
    pybad += 1; key = " ".join(c.split("\t")[:2]); classes[key] += 1
    if classes[key] <= 1 and pybad < 40: print(f"PYTHON {c[:300]!r}\n    zepto  {o[:300]!r}\n    python {w[:300]!r}")
print(f"{len(cases)} operations, {len(outs)} builds: {bad} differ between builds; Python judged {judged}, {pybad} differ {dict(classes)}; {sum(x.startswith(b'ERR') for x in recs)} errors")
print("OPS OK" if not bad and not pybad else "OPS DIFFERENCES")
