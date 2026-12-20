"""Random whole programs that should be correct by SPEC.md: structs, enums with methods, functions,
closures, loops, match, try/catch, optionals, collections. program(r) returns the source text.
They are compiled (never may the compiler crash or write Go that does not build) and some are run
(a run may stop with a Zepto runtime error, but never with a Go panic or a hang)."""
from exprgen import Gen, INT, BIG, FLT, BOOL, STR, L, D, ST, T2, O, zt

PRIMS = [INT, INT, FLT, STR, STR, BOOL, BIG]
VARTYPES = [INT, INT, INT, FLT, STR, STR, BOOL, L(INT), L(STR), D(STR, INT), ST(INT), T2(INT, STR), L(FLT), BIG,
            D(INT, STR), L(T2(INT, STR))]


class Prog:
    def __init__(self, r):
        self.r = r
        self.g = Gen(r, 2)
        self.n = 0
        self.structs = {}  # name -> [(field, type, has_default)]
        self.enums = {}    # name -> [(variant, [(field, type)])]
        self.funcs = {}    # name -> ([param types], result type or None)
        self.out = []

    def name(self, p):
        self.n += 1
        return f"{p}{self.n}"

    def e(self, t, env, d=None):
        return self.g.gen(t, self.r.choice([0, 1, 1, 2, 2]) if d is None else d, env).z

    def emit(self, ind, text):
        self.out.append("    " * ind + text)

    # --- declarations ---
    def struct(self):
        r = self.r
        name = self.name("S")
        fields = []
        for _ in range(r.randint(1, 4)):
            t = r.choice(PRIMS + [L(INT), L(STR), O(INT), O(STR)])
            fields.append((self.name("f"), t, r.random() < 0.3 or t[0] == "opt" if isinstance(t, tuple) else r.random() < 0.3))
        parts = []
        for f, t, dflt in fields:
            if isinstance(t, tuple) and t[0] == "opt":
                parts.append(f"{f}: {zt(t)}")
            elif dflt:
                parts.append(f"{f}: {zt(t)} = {'[]' if isinstance(t, tuple) else self.e(t, {}, 0)}")
            else:
                parts.append(f"{f}: {zt(t)}")
        self.structs[name] = fields
        if r.random() < 0.5:
            self.emit(0, f"struct {name} {{ {', '.join(parts)} }}")
        else:
            self.emit(0, f"struct {name} {{")
            for p in parts:
                self.emit(1, p)
            env = {f"self.{f}": t for f, t, _ in fields if not (isinstance(t, tuple) and t[0] == "opt")}
            env["k"] = INT
            rt = r.choice([INT, STR, BOOL])
            self.emit(0, "")
            self.emit(1, f"fn m(self, k: int) -> {zt(rt)} {{")
            self.block(2, dict(env), {}, rt, False, 1)
            self.emit(2, f"return {self.e(rt, env)}")
            self.emit(1, "}")
            self.emit(0, "}")
        return name

    def enum(self):
        r = self.r
        name = self.name("E")
        vs = []
        for _ in range(r.randint(1, 4)):
            vs.append((self.name("V"), [(self.name("p"), r.choice(PRIMS)) for _ in range(r.randint(0, 2))]))
        self.enums[name] = vs
        self.emit(0, f"enum {name} {{")
        for v, fs in vs:
            self.emit(1, v + (f"({', '.join(f'{a}: {zt(t)}' for a, t in fs)})" if fs else ""))
        self.emit(0, "")
        self.emit(1, "fn describe(self) -> str {")
        self.emit(2, "return match self {")
        for v, fs in vs:
            if fs:
                env = {a: t for a, t in fs}
                x = self.e(STR, env)
                self.emit(3, f"{v}({', '.join(a for a, _ in fs)}) => {'(' + x + ')' if x.startswith('{') else x}")
            else:
                self.emit(3, f"{v} => {self.e(STR, {}, 0)}")
        self.emit(2, "}")
        self.emit(1, "}")
        self.emit(0, "}")

    def func(self):
        r = self.r
        name = self.name("fun")
        params = [(self.name("a"), r.choice(VARTYPES[:10])) for _ in range(r.randint(0, 3))]
        rt = r.choice([None, INT, STR, FLT, L(INT), BOOL, O(INT)])
        ps = []
        for i, (a, t) in enumerate(params):
            dflt = f" = {self.e(t, {}, 0)}" if i == len(params) - 1 and r.random() < 0.3 and t in PRIMS else ""
            ps.append(f"{a}: {zt(t)}{dflt}")
        self.emit(0, f"fn {name}({', '.join(ps)}){' -> ' + zt(rt) if rt else ''} {{")
        env = dict(params)
        self.block(1, env, {}, rt, False, 2)
        if rt is not None:
            if rt == O(INT):
                self.emit(1, "return none" if r.random() < 0.3 else f"return {self.e(INT, env)}")
            else:
                self.emit(1, f"return {self.e(rt, env)}")
        self.emit(0, "}")
        self.funcs[name] = ([t for _, t in params], rt)  # after the body: no recursion

    # --- statements ---
    def block(self, ind, env, objs, rt, loop, depth):
        objs = dict(objs)  # what a block declares is not seen after it
        for _ in range(self.r.randint(1, 4)):
            self.stmt(ind, env, objs, rt, loop, depth)

    def stmt(self, ind, env, objs, rt, loop, depth):
        r = self.r
        kinds = ["let", "let", "let", "assign", "aug", "print", "print", "if", "for", "while", "listop", "mapop",
                 "try", "match", "obj", "call", "closure", "destr", "optif"]
        if loop:
            kinds += ["brk"]
        if depth <= 0:
            kinds = [k for k in kinds if k not in ("if", "for", "while", "try", "match", "optif")]
        k = r.choice(kinds)
        e = lambda t, d=None: self.e(t, env, d)
        if k == "let":
            t = r.choice(VARTYPES)
            v = self.name("x")
            if isinstance(t, tuple) and t[0] in ("list", "dict", "set") and r.random() < 0.3:
                self.emit(ind, f"let {v}: {zt(t)} = {'[]' if t[0] == 'list' else '{}' if t[0] == 'dict' else 'set()'}")
            elif r.random() < 0.2:
                self.emit(ind, f"let {v}: {zt(t)} = {e(t)}")
            else:
                self.emit(ind, f"let {v} = {e(t)}")
            env[v] = t
        elif k == "assign":
            vs = [v for v in env if not v.startswith("o")]  # assigning an optional ends its narrowing
            if vs:
                v = r.choice(vs)
                self.emit(ind, f"{v} = {e(env[v])}")
        elif k == "aug":
            vs = [v for v, t in env.items() if t in (INT, FLT, STR, L(INT), BIG) and not v.startswith("o")]
            if vs:
                v = r.choice(vs)
                t = env[v]
                op = r.choice(["+=", "-=", "*="]) if t in (INT, FLT, BIG) else "+="
                self.emit(ind, f"{v} {op} {e(t if t != BIG else INT)}")
        elif k == "print":
            args = [e(r.choice(VARTYPES)) for _ in range(r.randint(0, 3))]
            extra = r.choice(["", "", f', sep="{r.choice(["", "-", ", "])}"', ', end="!\\n"'])
            self.emit(ind, f"print({', '.join(args)}{extra if args else ''})")
        elif k == "if":
            self.emit(ind, f"if {e(BOOL)} {{")
            self.block(ind + 1, dict(env), objs, rt, loop, depth - 1)
            for _ in range(r.randint(0, 2)):
                if r.random() < 0.5:
                    self.emit(ind, f"}} elif {e(BOOL)} {{")
                    self.block(ind + 1, dict(env), objs, rt, loop, depth - 1)
            if r.random() < 0.5:
                self.emit(ind, "} else {")
                self.block(ind + 1, dict(env), objs, rt, loop, depth - 1)
            self.emit(ind, "}")
        elif k == "for":
            env2 = dict(env)
            c = r.random()
            v = self.name("i")
            if c < 0.3:
                self.emit(ind, f"for {v} in range({e(INT, 0)}, {r.randint(-3, 12)}) {{")
                env2[v] = INT
            elif c < 0.5:
                t = r.choice([INT, STR, T2(INT, STR)])
                self.emit(ind, f"for {v} in {e(L(t))} {{")
                env2[v] = t
            elif c < 0.6:
                self.emit(ind, f"for {v} in {e(STR)} {{")
                env2[v] = STR
            elif c < 0.75:
                w = self.name("w")
                self.emit(ind, f"for {v}, {w} in enumerate({e(L(STR))}) {{")
                env2[v], env2[w] = INT, STR
            elif c < 0.9:
                w = self.name("w")
                m = self.g.gen(D(STR, INT), 1, env)
                self.emit(ind, f"for {v}, {w} in {m.z if m.prec == 13 else '(' + m.z + ')'}.items() {{")
                env2[v], env2[w] = STR, INT
            else:
                w = self.name("w")
                self.emit(ind, f"for {v}, {w} in zip({e(L(INT))}, {e(STR)}) {{")
                env2[v], env2[w] = INT, STR
            self.block(ind + 1, env2, objs, rt, True, depth - 1)
            self.emit(ind, "}")
        elif k == "while":
            v = self.name("n")
            self.emit(ind, f"let {v} = 0")
            env[v] = INT
            self.emit(ind, f"while {v} < {r.randint(0, 6)}{' and ' + e(BOOL, 1) if r.random() < 0.3 else ''} {{")
            self.emit(ind + 1, f"{v} += 1")
            env2 = dict(env)
            del env2[v]
            self.block(ind + 1, env2, objs, rt, True, depth - 1)
            self.emit(ind, "}")
        elif k == "brk":
            self.emit(ind, f"if {e(BOOL, 1)} {{ {r.choice(['break', 'continue'])} }}")
        elif k == "listop":
            vs = [v for v, t in env.items() if isinstance(t, tuple) and t[0] == "list"]
            if vs:
                v = r.choice(vs)
                et = env[v][1]
                op = r.choice(["append", "append", "extend", "insert", "pop", "remove", "sort", "reverse", "clear", "popi"])
                text = {"append": lambda: f"{v}.append({e(et)})", "extend": lambda: f"{v}.extend({e(L(et))})",
                        "insert": lambda: f"{v}.insert({e(INT, 0)}, {e(et)})", "pop": lambda: f"{v}.pop()",
                        "popi": lambda: f"{v}.pop(0)", "remove": lambda: f"{v}.remove({e(et)})",
                        "sort": lambda: f"{v}.sort()",
                        "reverse": lambda: f"{v}.reverse()", "clear": lambda: f"{v}.clear()"}[op]()
                if op in ("pop", "popi", "remove"):
                    self.emit(ind, "try {")
                    self.emit(ind + 1, text)
                    self.emit(ind, "} catch err {")
                    self.emit(ind + 1, 'print("caught", err)')
                    self.emit(ind, "}")
                else:
                    self.emit(ind, text)
            else:
                d = [v for v, t in env.items() if isinstance(t, tuple) and t[0] == "set"]
                if d:
                    v = r.choice(d)
                    self.emit(ind, f"{v}.{r.choice(['add', 'discard'])}({e(env[v][1])})")
        elif k == "mapop":
            vs = [v for v, t in env.items() if isinstance(t, tuple) and t[0] == "dict"]
            if vs:
                v = r.choice(vs)
                kt, vt = env[v][1], env[v][2]
                op = r.choice(["set", "set", "pop", "setdefault", "update", "get"])
                if op == "set":
                    self.emit(ind, f"{v}[{e(kt)}] = {e(vt)}")
                elif op == "pop":
                    self.emit(ind, f"{v}.pop({e(kt)}, {e(vt)})")
                elif op == "setdefault":
                    self.emit(ind, f"{v}.setdefault({e(kt)}, {e(vt)})")
                elif op == "update":
                    self.emit(ind, f"{v}.update({e(env[v])})")
                else:
                    x = self.name("g")
                    self.emit(ind, f"let {x} = {v}.get({e(kt)})")
                    self.emit(ind, f"if {x} != none {{ print({x}) }}")
        elif k == "try":
            self.emit(ind, "try {")
            self.block(ind + 1, dict(env), objs, rt, loop, depth - 1)
            if r.random() < 0.5:
                self.emit(ind + 1, f"if {e(BOOL, 1)} {{ fail({e(STR, 1)}) }}")
            c = self.name("err")
            self.emit(ind, f"}} catch {c} {{")
            env2 = dict(env)
            env2[c] = STR
            self.block(ind + 1, env2, objs, rt, loop, depth - 1)
            self.emit(ind, "}")
        elif k == "match":
            self.match(ind, env, objs, rt, loop, depth)
        elif k == "obj":
            self.objstmt(ind, env, objs)
        elif k == "call":
            if self.funcs:
                f = r.choice(sorted(self.funcs))
                pts, frt = self.funcs[f]
                call = f"{f}({', '.join(e(t) for t in pts)})"
                if frt is None or r.random() < 0.3:
                    self.emit(ind, call)
                else:
                    x = self.name("x")
                    self.emit(ind, f"let {x} = {call}")
                    env[x] = frt
        elif k == "closure":
            f = self.name("cl")
            a = self.name("a")
            t = r.choice([INT, STR])
            rt2 = r.choice([INT, STR, BOOL])
            env2 = dict(env)
            env2[a] = t
            if r.random() < 0.5:
                body = self.e(rt2, env2)
                body = f"({body})" if body.startswith("{") else body  # `{` would start a block
                self.emit(ind, f"let {f} = ({a}: {zt(t)}) => {body}")
            else:
                self.emit(ind, f"fn {f}({a}: {zt(t)}) -> {zt(rt2)} {{")
                self.block(ind + 1, env2, objs, rt2, False, 0)
                self.emit(ind + 1, f"return {self.e(rt2, env2)}")
                self.emit(ind, "}")
            x = self.name("x")
            self.emit(ind, f"let {x} = {f}({e(t)})")
            env[x] = rt2
        elif k == "destr":
            a, b = self.name("x"), self.name("x")
            if r.random() < 0.5:
                self.emit(ind, f"let {a}, {b} = {e(T2(INT, STR))}")
                env[a], env[b] = INT, STR
            else:
                vs = [v for v, t in env.items() if t == INT and "." not in v and not v.startswith("o")]
                if len(vs) >= 2:
                    p, q = r.sample(vs, 2)
                    self.emit(ind, f"{p}, {q} = {q}, {p}")
        elif k == "optif":
            o = self.name("o")
            self.emit(ind, f"let {o} = {e(O(INT))}")
            env[o] = O(INT)
            if r.random() < 0.5:
                self.emit(ind, f"if {o} != none {{")
                env2 = dict(env)
                env2[o] = INT
                self.block(ind + 1, env2, objs, rt, loop, depth - 1)
                self.emit(ind, "}")
            else:
                self.emit(ind, f"if {o} == none {{")
                self.emit(ind + 1, f"{o} = {e(INT, 0)}")
                self.emit(ind, "}")
                env[o] = INT  # SPEC: after the check it is a plain int
                self.emit(ind, f"print({o} + 1)")

    def match(self, ind, env, objs, rt, loop, depth):
        r = self.r
        c = r.random()
        enums = [v for v, t in objs.items() if t in self.enums]
        if c < 0.4 and enums:
            v = r.choice(enums)
            vs = self.enums[objs[v]]
            self.emit(ind, f"match {v} {{")
            arms = vs if r.random() < 0.7 else vs[:max(1, len(vs) - 1)]
            for vn, fs in arms:
                env2 = dict(env)
                pat = vn
                if fs:
                    names = []
                    for a, t in fs:
                        if r.random() < 0.2:
                            names.append("_")
                        else:
                            nn = self.name("m")
                            names.append(nn)
                            env2[nn] = t
                    pat = f"{vn}({', '.join(names)})"
                self.emit(ind + 1, f"{pat} => {{")
                self.emit(ind + 2, 'print("arm")')  # `{ a, b = b, a` would be a set literal (compiler-17)
                self.block(ind + 2, env2, objs, rt, loop, depth - 1)
                self.emit(ind + 1, "}")
            if len(arms) < len(vs) or r.random() < 0.2:
                self.emit(ind + 1, "_ => print(\"other\")")
            self.emit(ind, "}")
            return
        t = r.choice([INT, STR, T2(INT, STR), O(INT)])
        x = self.name("x")
        self.emit(ind, f"let {x} = {self.e(t, env)}")
        self.emit(ind, f"match {x} {{")
        for _ in range(r.randint(1, 3)):
            env2 = dict(env)
            if t == INT:
                pat = " | ".join(str(r.randint(-2, 5)) for _ in range(r.randint(1, 2)))
            elif t == STR:
                pat = " | ".join(self.e(STR, {}, 0) for _ in range(r.randint(1, 2)))
            elif t == O(INT):
                pat = r.choice(["none", str(r.randint(0, 3))])
            else:
                n = self.name("m")
                pat = f"({r.randint(0, 3)}, {n})"
                env2[n] = STR
            if t == INT and r.random() < 0.3:
                n = self.name("m")
                env2[n] = INT
                pat = f"{n} if {self.e(BOOL, env2, 1)}"
            self.emit(ind + 1, f"{pat} => {{")
            self.emit(ind + 2, 'print("arm")')
            self.block(ind + 2, env2, objs, rt, loop, depth - 1)
            self.emit(ind + 1, "}")
        n = self.name("m")
        env2 = dict(env)
        env2[n] = t if t != O(INT) else O(INT)
        self.emit(ind + 1, f"{n if r.random() < 0.5 else '_'} => print(0)")
        self.emit(ind, "}")

    def objstmt(self, ind, env, objs):
        r = self.r
        e = lambda t: self.e(t, env)
        if self.structs and r.random() < 0.6:
            s = r.choice(sorted(self.structs))
            fields = self.structs[s]
            v = self.name("s")
            args, named = [], False
            for f, t, dflt in fields:
                if isinstance(t, tuple) and t[0] == "opt":
                    if r.random() < 0.5:
                        args.append(f"{f}={e(t[1])}")
                    named = True
                elif not dflt or r.random() < 0.3:
                    named = named or dflt or r.random() < 0.4
                    args.append(f"{f}={e(t)}" if named else e(t))
                else:
                    named = True
            self.emit(ind, f"let {v} = {s}({', '.join(args)})")
            objs[v] = s
            for f, t, _ in fields:
                if not (isinstance(t, tuple) and t[0] == "opt"):
                    env[f"{v}.{f}"] = t
            f, t, _ = r.choice(fields)
            if isinstance(t, tuple) and t[0] == "opt":
                self.emit(ind, f"if {v}.{f} != none {{ print({v}.{f}) }}")
            else:
                self.emit(ind, f"{v}.{f} = {e(t)}")
            if r.random() < 0.5:
                self.emit(ind, f"print({v} == {v}, {v}.{fields[0][0]})")
        elif self.enums:
            en = r.choice(sorted(self.enums))
            vn, fs = r.choice(self.enums[en])
            v = self.name("ev")
            val = f"{vn}({', '.join(e(t) for _, t in fs)})" if fs else r.choice([vn, f"{en}.{vn}"])
            self.emit(ind, f"let {v} = {val}")
            objs[v] = en
            self.emit(ind, f"print({v}.describe())")


def program(r):
    p = Prog(r)
    for _ in range(r.randint(0, 2)):
        p.struct()
    for _ in range(r.randint(0, 2)):
        p.enum()
    for _ in range(r.randint(0, 3)):
        p.func()
    if r.random() < 0.3:
        v = p.name("glob")
        p.emit(0, f"let {v} = {p.e(INT, {}, 0)}")
    p.emit(0, "fn main() {")
    env, objs = {}, {}
    for _ in range(r.randint(2, 8)):
        p.stmt(1, env, objs, None, False, 3)
    p.emit(0, "}")
    return "\n".join(p.out) + "\n"
