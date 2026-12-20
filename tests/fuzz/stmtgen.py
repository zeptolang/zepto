"""Short programs with statements (list, map and set methods, sorting in place, loops, augmented
assignment), written both in Zepto and in Python. program(r, name) returns (zepto_fn, python_def):
both print the same lines when Zepto behaves like Python. The Python side uses the helpers of
exprgen (C, I, S, ...), so the same intentional differences are left out or expected."""
from exprgen import Gen, INT, FLT, STR, BOOL, L, D, ST

# statements that do not change xs (a loop may go over it; changing it there is not compared)
LOOPSAFE = ["mset", "mpop", "msetdefault", "sadd", "sdiscard", "naug", "faug", "taug", "yappend", "print", "if"]
VARS = [("xs", L(INT)), ("ys", L(STR)), ("m", D(STR, INT)), ("s", ST(INT)), ("n", INT), ("f", FLT), ("t", STR)]


def program(r, name):
    g = Gen(r, 2)
    env = {}
    z, p = [f"fn {name}() {{"], [f"def {name}():"]

    def e(t, d=None):
        return g.gen(t, r.choice([0, 1, 1, 2]) if d is None else d, env)

    def add(ind, zs, ps):
        z.append("    " * ind + zs)
        p.append("    " * ind + ps)

    for v, t in VARS:
        x = e(t, 1)
        if t == ST(INT):  # a set literal is fine; keep its order out of the output
            add(1, f"let {v} = {x.z}", f"{v} = set({x.p})")
        else:
            add(1, f"let {v} = {x.z}", f"{v} = {x.p}")
        env[v] = t

    def stmt(ind, depth, inloop=False):
        k = r.choice(LOOPSAFE if inloop else ["append", "insert", "pop", "popi", "remove", "sort", "sortkey", "reverse", "extend", "pluseq",
                      "setitem", "mset", "mpop", "msetdefault", "mupdate", "maug", "sadd", "sdiscard", "sremove",
                      "naug", "faug", "taug", "yappend", "ysort", "if", "for", "formap", "print", "clear",
                      "psum", "psorted", "psum", "psorted"])
        if depth <= 0 and k in ("if", "for", "formap"):
            k = "append"
        if k == "append":
            x = e(INT)
            add(ind, f"xs.append({x.z})", f"xs.append({x.p})")
        elif k == "yappend":
            x = e(STR)
            add(ind, f"ys.append({x.z})", f"ys.append({x.p})")
        elif k == "insert":
            i, x = e(INT, 0), e(INT)
            add(ind, f"xs.insert({i.z}, {x.z})", f"xs.insert({i.p}, {x.p})")
        elif k == "pop":
            add(ind, "print(xs.pop())", "print(S(xs.pop()))")
        elif k == "popi":
            i = e(INT, 0)
            ip = i.p if i.lit else f"I({i.p})"
            add(ind, f"print(xs.pop({i.z}))", f"print(S(xs.pop({ip})))")
        elif k == "remove":
            x = e(INT, 0)
            add(ind, f"xs.remove({x.z})", f"xs.remove({x.p})")
        elif k == "sort":
            rv = r.random() < 0.3
            add(ind, "xs.sort(reverse=true)" if rv else "xs.sort()", "xs.sort(reverse=True)" if rv else "xs.sort()")
        elif k in ("sortkey", "ysort"):
            v, et = ("xs", INT) if k == "sortkey" else ("ys", STR)
            # CPython empties the list while it sorts it: a key that reads the list is not compared
            lam = g.lam(et, r.choice([INT, STR]), 1, {k: t for k, t in env.items() if k != v})
            rv = r.random() < 0.3
            add(ind, f"{v}.sort(key={lam.z}{', reverse=true' if rv else ''})",
                f"{v}.sort(key={lam.p}{', reverse=True' if rv else ''})")
        elif k == "reverse":
            add(ind, "xs.reverse()", "xs.reverse()")
        elif k == "clear":
            add(ind, "ys.clear()", "ys.clear()")
        elif k == "extend":
            x = e(L(INT))
            add(ind, f"xs.extend({x.z})", f"xs.extend({x.p})")
        elif k == "pluseq":
            x = e(L(INT))
            add(ind, f"xs += {x.z}", f"xs += {x.p}")
        elif k == "setitem":
            i, x = e(INT, 0), e(INT)
            ip = i.p if i.lit else f"I({i.p})"
            add(ind, f"xs[{i.z}] = {x.z}", f"xs[{ip}] = {x.p}")
        elif k == "mset":
            a, b = e(STR, 0), e(INT)
            add(ind, f"m[{a.z}] = {b.z}", f"m[{a.p}] = {b.p}")
        elif k == "mpop":
            a, b = e(STR, 0), e(INT, 0)
            add(ind, f"print(m.pop({a.z}, {b.z}))", f"print(S(m.pop({a.p}, {b.p})))")
        elif k == "msetdefault":
            a, b = e(STR, 0), e(INT, 0)
            add(ind, f"print(m.setdefault({a.z}, {b.z}))", f"print(S(m.setdefault({a.p}, {b.p})))")
        elif k == "mupdate":
            x = e(D(STR, INT))
            add(ind, f"m.update({x.z})", f"m.update({x.p})")
        elif k == "maug":
            a, b = e(STR, 0), e(INT)
            add(ind, f"m[{a.z}] += {b.z}", f"m[{a.p}] = C(m[{a.p}] + {b.p})")
        elif k == "sadd":
            x = e(INT)
            add(ind, f"s.add({x.z})", f"s.add({x.p})")
        elif k == "sdiscard":
            x = e(INT, 0)
            add(ind, f"s.discard({x.z})", f"s.discard({x.p})")
        elif k == "sremove":
            x = e(INT, 0)
            add(ind, f"s.remove({x.z})", f"s.remove({x.p})")
        elif k == "naug":
            op = r.choice(["+", "-", "*", "//", "%"])
            x = e(INT)
            add(ind, f"n {op}= {x.z}", f"n = C(n {op} ({x.p}))")
        elif k == "faug":
            op = r.choice(["+", "-", "*"])
            x = e(FLT)
            add(ind, f"f {op}= {x.z}", f"f {op}= {x.p}")
        elif k == "taug":
            x = e(STR)
            add(ind, f"t += {x.z}", f"t += {x.p}")
        elif k == "psum":  # parts of the list, then the whole: sorting a part must not change the list
            a, b = r.randint(0, 3), r.randint(0, 5)
            add(ind, f"print(sum(xs[{a}:{b}]), sum(xs))", f"print(S(SUM(xs[{a}:{b}])), S(SUM(xs)))")
        elif k == "psorted":
            a = r.randint(0, 3)
            add(ind, f"print(sorted(xs[{a}:]), sorted(xs), min(xs[{a}:] + [0]), xs)",
                f"print(S(sorted(xs[{a}:])), S(sorted(xs)), S(min(xs[{a}:] + [0])), S(xs))")
        elif k == "print":
            v, t = r.choice(VARS)
            add(ind, f"print({'sorted(s)' if v == 's' else v})", f"print(S({'sorted(s)' if v == 's' else v}))")
        elif k == "if":
            c = e(BOOL)
            add(ind, f"if {c.z} {{", f"if {c.p}:")
            for _ in range(r.randint(1, 3)):
                stmt(ind + 1, depth - 1, inloop)
            if r.random() < 0.5:
                add(ind, "} else {", "else:")
                for _ in range(r.randint(1, 2)):
                    stmt(ind + 1, depth - 1, inloop)
            add(ind, "}", "pass")
        elif k == "for":
            v = f"i{depth}{ind}"
            x = e(L(INT), 1)
            add(ind, f"for {v} in {x.z} {{", f"for {v} in {x.p}:")
            env[v] = INT
            add(ind + 1, f"n += {v}", f"n = C(n + {v})")
            for _ in range(r.randint(0, 2)):
                stmt(ind + 1, depth - 1, True)  # the loop may go over xs: leave xs alone
            del env[v]
            add(ind, "}", "pass")
        elif k == "formap":
            a, b = f"k{depth}{ind}", f"w{depth}{ind}"
            add(ind, f"for {a}, {b} in m.items() {{", f"for {a}, {b} in list(m.items()):")
            add(ind + 1, f"t += {a}", f"t += {a}")
            add(ind + 1, f"n += {b}", f"n = C(n + {b})")
            add(ind, "}", "pass")

    for _ in range(r.randint(3, 9)):
        stmt(1, 2)
    add(1, "print(xs, ys, m, sorted(s), n, f, t)", "print(S(xs), S(ys), S(m), S(sorted(s)), S(n), S(f), S(t))")
    z.append("}")
    return "\n".join(z), "\n".join(p)
