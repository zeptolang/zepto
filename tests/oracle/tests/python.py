# Compares what SPEC.md takes from Python with Python itself (no Zepto involved).
import random, subprocess, sys, tempfile, os, math
O = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../_build/oracle")
R = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
def rint(): return R.choice([R.randint(-20, 20), R.randint(-10**6, 10**6), R.randint(-2**63 + 1, 2**63 - 1), R.randint(-10**40, 10**40), R.randint(-10**90, 10**90)])
def rfl():
    return R.choice([R.uniform(-10, 10), R.uniform(-1e6, 1e6), float(R.randint(-100, 100)), R.uniform(-1, 1) * 10 ** R.randint(-30, 18), round(R.uniform(-100, 100), 2), R.randint(-50, 50) / 8, 0.0])
def bg(i): return f'big("{i}")'
def fl(f): return f'float("{f!r}")'
def rs(): return "".join(R.choice("ab ,-Aé\n\tж0'\"\\") for _ in range(R.randint(0, 9)))
def q(s): return '"' + "".join("\\n" if c == "\n" else "\\t" if c == "\t" else "\\" + c if c in '"\\' else c for c in s) + '"'
Z, P = [], []
def show(v):
    if v is True: return "true"
    if v is False: return "false"
    return str(v)
def add(z, f):
    try: v = f()
    except (ZeroDivisionError, ValueError, OverflowError): v = "ERR"
    if isinstance(v, complex): return
    Z.append(z); P.append(show(v))
import operator as op
B = {"+": op.add, "-": op.sub, "*": op.mul, "//": op.floordiv, "%": op.mod, "/": op.truediv, "&": op.and_, "|": op.or_, "^": op.xor}
for _ in range(700):
    a, b = rint(), rint(); o = R.choice(list(B)); add(f"{bg(a)} {o} {bg(b)}", lambda: B[o](a, b))
    k = R.randint(0, 130); add(f"({bg(a)} << {k}, {bg(a)} >> {k})", lambda: (a << k, a >> k))
    e = R.randint(0, 9); add(f"{bg(a)} ** {e}", lambda: a ** e)
    add(f"isqrt({bg(abs(a))})", lambda: math.isqrt(abs(a))); add(f"gcd({bg(a)}, {bg(b)})", lambda: math.gcd(a, b))
    add(f"pow({bg(a)}, {e}, {bg(b)})", lambda: pow(a, e, b)); add(f"float({bg(a)})", lambda: float(a))
    n = R.randint(-5, 5); add(f"round({bg(a)}, {n})", lambda: round(a, n))
    c, d = R.randint(-2**63 + 1, 2**63 - 1), R.randint(-2**40, 2**40); add(f"({c}, {d}, {c} // {d}, {c} % {d}, {c} / {d})", lambda: (c, d, c // d, c % d, c / d))
    x, y = rfl(), rfl(); o = R.choice(["+", "-", "*", "/", "//", "%"]); add(f"{fl(x)} {o} {fl(y)}", lambda: B[o](x, y))
    add(f"{fl(x)} ** {n}.0", lambda: x ** float(n)); add(f"(round({fl(x)}), round({fl(x)}, {n}), int({fl(x)}), floor({fl(x)}), ceil({fl(x)}))", lambda: (round(x), round(x, n), int(x), math.floor(x), math.ceil(x)))
    add(f"big({fl(x * 1e25)})", lambda: int(x * 1e25))
    fill = R.choice(["", "", "<", ">", "^", "=", "*<", "_^", "0>", "é="]); sg = R.choice(["", "", "+", " ", "-"]); z = R.choice(["", "", "0"]); alt = R.choice(["", "", "#"])
    w = R.choice(["", "", "7", "12", "20"]); g = R.choice(["", "", "", ",", "_"])
    s1 = fill + sg + alt + z + w + g + R.choice(["", "d", "x", "X", "b", "o"]); s2 = fill + sg + alt + z + w + g + R.choice(["", "", ".0", ".1", ".3", ".10", ".17"]) + R.choice(["", "f", "e", "g", "%", "G", "E", "F"])
    try: v = format(a, s1); Z.append("f\"{" + bg(a).replace('"', "'") + ":" + s1 + "}\""); P.append(v)
    except ValueError: pass
    try: v = format(x, s2); Z.append("f\"{" + fl(x).replace('"', "'") + ":" + s2 + "}\""); P.append(v)
    except ValueError: pass
    s, t = rs(), rs(); u = R.choice([s[1:2], s[2:4], "a", "ab", " ", ","]) or "b"
    s3 = R.choice(["", "<", ">", "^", "*^"]) + w + R.choice(["", ".3"]); Z.append("f\"[{" + "[" + q(s) + "][0]" + ":" + s3 + "}]\""); P.append("[" + format(s, s3) + "]")
    add(f"[{q(s)}, {q(t)}]", lambda: [s, t]); add(f"{q(s)}.split({q(u)})", lambda: s.split(u)); add(f"{q(s)}.split()", lambda: s.split())
    add(f"{q(s)}.split({q(u)}, {e})", lambda: s.split(u, e)); add(f"{q(s)}.strip()", lambda: s.strip()); add(f"{q(s)}.lstrip({q(u)}) + {q(s)}.rstrip({q(u)})", lambda: s.lstrip(u) + s.rstrip(u))
    add(f"{q(s)}.replace({q(u)}, {q(t)})", lambda: s.replace(u, t)); add(f"{q(s)}.replace(\"\", \"-\")", lambda: s.replace("", "-")); add(f"{q(s)}.count({q(u)})", lambda: s.count(u))
    add(f"{q(s)}.upper() + {q(s)}.lower()", lambda: s.upper() + s.lower()); add(f"{q(s)}.splitlines()", lambda: s.splitlines()); add(f"{q(s)}.center({e}, \"*\") + {q(s)}.zfill({e})", lambda: s.center(e, "*") + s.zfill(e))
    l = [R.randint(0, 9) for _ in range(R.randint(0, 8))]; i, j, st = (R.randint(-9, 9) for _ in range(3)); add(f"(list({l} + [0])[{i}:{j}:{st}], sorted({l} + [0], reverse=true, key=x => x % 3))", lambda: ((l + [0])[i:j:st], sorted(l + [0], reverse=True, key=lambda x: x % 3)))
src = "fn t(f: fn() -> str) { try { print(f()) } catch e { print(\"ERR\") } }\nfn main() {\n" + "\n".join(f"    t(() => str({z}))" for z in Z) + "\n}\n"
p = tempfile.mktemp(suffix=".zepto"); open(p, "w").write(src)
r = subprocess.run([O, "run", p], capture_output=True, text=True)
got = r.stdout; want = "\n".join(P) + "\n"
if r.returncode: print(r.returncode, r.stderr[:500])
bad = 0
g = got.split("\n"); w = want.split("\n")
gi = 0; pos = 0
for z, v in zip(Z, P):
    if got.startswith(v + "\n", pos): pos += len(v) + 1
    else:
        e = got.find("\n", pos); bad += 1
        if bad < 12: print("DIFFERS", z, "| python", v, "| oracle", got[pos:e][:200])
        pos = e + 1
print(len(Z), "compared,", bad, "differ"); os.remove(p)
