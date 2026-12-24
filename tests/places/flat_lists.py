"""Random programs about lists whose elements lie side by side (compiler/ir/flat.zepto). Not cells but whole functions: loops, branches, recursion, short lists in
frames that nobody needs any more while an element of them is still read, lists that get another list, lists of lists, heaps, queues, and errors in between.
Most programs keep to what the rule allows (an element is not used after its type may have moved), so that many types are changed; RISK of the statements do not.
Judges: the same compiler with ZEPTO_FLAT=0, and OLD (a package without the step).
usage: flat_lists.py PACKAGE OLD N SEED [--rt STRESS] [--release] [--jobs 2] [--show] [--keep DIR] [--parts 14]"""
import argparse, collections, hashlib, itertools, os, random, re, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
VAL = {"int": ["{n} * 7 % 13", "{n} + 3", "{n} % 5 - 2", "{n} * {n} % 1000"], "str": ['f"a{{{n}}}"', '"k" * ({n} % 60)', '"xyz"', 'f"{{{n}}} is a longer text, too long for a place in a frame {{{n}}}"', 'str({n} % 4)'],
       "float": ["float({n}) / 4.0", "-0.5", "float({n} % 3)"], "bool": ["{n} % 2 == 0", "{n} > 4"], "int?": ["(if {n} % 3 == 0 {{ none }} else {{ {n} }})", "none"], "str?": ['(if {n} % 2 == 0 {{ none }} else {{ f"o{{{n}}}" }})'],
       "(int, str)": ['({n}, f"p{{{n}}}")'], "[int]": ["[{n}, 2]", "[]", "[{n}] * ({n} % 12)"], "big": ["big({n}) * big(123456789012345678)"], "In": ["In({n})", "In(3)"], "{int: int}": ["{{{n}: 1}}"]}
SUM = {"int": "{}", "str": "len({})", "float": "int({} * 4.0)", "bool": "(if {} {{ 1 }} else {{ 0 }})", "int?": "({} ?? 7)", "str?": 'len({} ?? "none")', "(int, str)": "({0}.0 + len({0}.1))", "[int]": "(len({0}) + sum({0}))", "big": "int({} % big(1000))", "In": "{}.v", "{int: int}": "len({})"}
class Unit:
    def __init__(u, r, k, used, risk):
        u.r, u.k, u.risk, u.n, u.fns, u.out = r, k, risk, 0, [], []; u.what = r.choice(["struct"] * 5 + ["tuple"] * 4 + ["list"] * 2)
        while True:
            u.fs = ["int"] + [r.choice(["int", "int", "str", "str", "float", "bool", "int?", "str?", "(int, str)", "[int]", "big", "In", "{int: int}"]) for _ in range(r.choice([1, 1, 2, 3]))]
            if u.what == "struct" and "[int]" in u.fs and r.random() < .8: continue  # a list in a struct lies in it, and the rule says no
            if u.what == "struct" and "{int: int}" in u.fs and r.random() < .8: continue
            if u.what != "tuple" or tuple(u.fs) not in used: break
        used.add(tuple(u.fs)); u.late = r.random() < .2; u.head = ""; u.inner = None
        if u.what == "struct":
            u.t = f"S{k}"; u.names = [f"f{j}" for j in range(len(u.fs))]; u.head = f"struct S{k} {{ " + "\n    ".join(f"{a}: {b}" for a, b in zip(u.names, u.fs)) + " }\n"
        elif u.what == "tuple": u.t = "(" + ", ".join(u.fs) + ")"; u.names = [str(j) for j in range(len(u.fs))]
        else: u.head = f"struct E{k} {{ v: int\n    w: str }}\n" if r.random() < .5 else ""; u.inner = f"E{k}" if u.head else r.choice(["int", "str", "float", "(int, int)", "bool"]); u.t = f"[{u.inner}]"; u.names = []
        u.order = u.what == "tuple" and not set(u.fs) & {"int?", "str?", "[int]", "In", "{int: int}"}
    def name(u, a): u.n += 1; return f"{a}{u.n}"
    def one(u, n):
        t = u.inner; return f'E{u.k}({n}, f"w{{{n}}}")' if t == f"E{u.k}" else "(" + n + ", 1)" if t == "(int, int)" else u.r.choice(VAL[t]).format(n=f"({n})")
    def new(u, n):
        if u.what == "list": return "[" + ", ".join(u.one(n) for _ in range(u.r.choice([0, 1, 1, 2, 3]))) + "]" if u.r.random() < .8 else f"[{u.one('q')} for q in range({n} % 7)]"
        v = ", ".join(u.r.choice(VAL[f]).format(n=f"({n})") for f in u.fs); return f"S{u.k}({v})" if u.what == "struct" else f"({v})"
    def sum(u, x):
        if u.what == "list": return f"len({x})"
        j = u.r.sample(range(len(u.fs)), u.r.choice([1, 1, len(u.fs)])); return " + ".join(SUM[u.fs[i]].format(f"{x}.{u.names[i]}") for i in j)
    def all(u, x): return f"len({x})" if u.what == "list" else " + ".join(SUM[f].format(f"{x}.{a}") for f, a in zip(u.fs, u.names))
    def key(u, x): return f"len({x})" if u.what == "list" else f"{x}.{u.names[0]}"
    # --- a function: lists in scope, elements that are held ---
    def num(u, s): return u.r.choice(s["ints"] + [str(u.r.randrange(9))])
    def lists(u, s): return u.r.choice(s["lists"])
    def kill(u, s): s["held"] = [] if u.r.random() >= u.risk else s["held"]
    def get(u, s):  # an expression that is an element, and what must hold for it
        r = u.r; l = u.lists(s); w = r.random(); n = u.num(s); f = [f for f in u.fns if f[1] == "elem" and not f[2]]
        if w < .35: return f"{l}[abs({n}) % len({l})]", l
        if w < .45: return f"{l}[-1]", l
        if w < .55 and u.order: return f"{r.choice(['min', 'max'])}({l})", l
        if w < .6: return f"{r.choice(['min', 'max'])}({l}, key=p => {u.key('p')})", l
        if w < .75 and f: return f"{r.choice(f)[0]}({l}, abs({n}))", l
        if w < .85 and s["held"]: return r.choice(s["held"]), l
        l2 = u.lists(s); return f"if {n} > 3 {{ {l}[0] }} else {{ {l2}[-1] }}", (l, l2)
    def guard(u, l): return " and ".join(f"len({x}) > 0" for x in ([l] if isinstance(l, str) else l))
    def block(u, s, depth, count, moves):
        s = {k: list(v) for k, v in s.items()}; out = []
        for _ in range(count): out += u.stmt(s, depth, moves)
        return out
    def loop(u, s, depth, moves, head, ints=(), held=()):
        m = moves and u.r.random() < .5; inner = {k: list(v) for k, v in s.items()}
        if m and u.r.random() >= u.risk: s["held"] = []; inner["held"] = []; held = ()
        inner["ints"] += ints; inner["held"] += held; b = u.block(inner, depth + 1, u.r.randrange(1, 4), m)
        if u.r.random() < .15: b.append(f"if t % 7 == {u.r.randrange(7)} {{ {u.r.choice(['break', 'continue'])} }}")
        return [head + " {"] + ["    " + x for x in b] + ["}"]
    def stmt(u, s, depth, moves):
        r = u.r; w = r.random(); n = u.num(s)
        if s["held"] and w < .22:
            x = r.choice(s["held"]); c = r.random()
            if c < .5: return [f"t += {u.sum(x)}"]
            if c < .7 and u.what == "struct": return [f"{x}.f0 += {n}"]
            if c < .7 and u.what == "list" and moves: return [f"{x}.append({u.one(n)})"]
            if c < .8: return [f"print({x})"]
            if c < .9: l = u.lists(s); return [f"t += {l}.count({x}) + (if {x} in {l} {{ 1 }} else {{ 0 }})"]
            f = [f for f in u.fns if f[1] == "use"]; return [f"t += {r.choice(f)[0]}({x}, {n})"] if f else [f"t += {u.all(x)}"]
        if w < .4:
            e, l = u.get(s); x = u.name("x"); c = r.random()
            if s["held"] and c < .2: x = r.choice(s["held"]); return [f"if {u.guard(l)} {{ {x} = {e} }}"] if x[0] == "x" and x in s["vars"] else []
            if c < .75: s["held"].append(x); s["vars"].append(x); return [f"if not ({u.guard(l)}) {{ return {s['ret'][0]} }}", f"let {x} = {e}"]
            return [f"if {u.guard(l)} {{", f"    let {x} = {e}"] + ["    " + z for z in u.block({**s, "held": s["held"] + [x], "vars": s["vars"] + [x]}, depth + 1, 2, False)] + ["}"]
        if w < .52:  # a list that is born here, often short, often forgotten soon
            l = u.name("l"); c = r.random(); s["lists"].append(l)
            if c < .45: e = "[" + ", ".join(u.new(f"{n} + {j}") for j in range(r.choice([1, 2, 3, 4, 5]))) + "]"
            elif c < .6: e = f"[{u.new('q')} for q in range({r.choice(['3', '5', '9', f'abs({n}) % 11'])})]"
            elif c < .7 and moves: u.kill(s); return [f"let {l}: [{u.t}] = []", f"for q in range({r.choice([2, 5, 9, 40])}) {{ {l}.append({u.new(f'q + {n}')}) }}"]
            elif c < .8 and [f for f in u.fns if f[1] == "list" and (moves or not f[2])]:
                f = r.choice([f for f in u.fns if f[1] == "list" and (moves or not f[2])]); e = f"{f[0]}({u.lists(s) if len(s['lists']) > 1 else '[' + u.new(n) + ']'}, {n})"
                if e.split("(")[1].startswith(l): e = f"{f[0]}([{u.new(n)}], {n})"
                if f[2]: u.kill(s)
            elif c < .9 and u.what == "tuple" and len(s["lists"]) > 1: e = r.choice(["{0}[1:]", "sorted({0}, key=p => -p.0)", "{0}.copy()", "[p for p in {0} if p.0 > 2]", "{0} + {0}[:2]", "list(reversed({0}))"]).format(s["lists"][0])
            else: e = f"[{u.new(n)}]"
            return [f"let {l} = {e}"]
        if w < .72 and moves:
            l = u.lists(s); c = r.random(); u.kill(s); out = []
            if c < .06 and u.what != "list":  # a variable in it gets another value before it is put into the list
                x = u.name("y"); v = ", ".join(["t"] + [r.choice(VAL[f]).format(n="(t)") for f in u.fs[1:]]); out = [f"let {x} = " + (f"S{u.k}({v})" if u.what == "struct" else f"({v})"), f"t += {r.choice(['1', '5', n])}", f"{l}.{r.choice(['append', 'append', 'insert'])}({x})".replace("insert(", "insert(0, ")]
            elif c < .3: out = [f"{l}.append({u.new(n)})"]
            elif c < .4: out = [f"if len({l}) < 200 {{ for q in range({r.choice([3, 9, 70])}) {{ {l}.append({u.new(f'q + {n}')}) }} }}"]
            elif c < .48: out = [f"if len({l}) > 1 {{ {l}[{r.choice(['0', '1', '-1'])}] = {u.new(n)} }}"]
            elif c < .56: x = u.name("x"); out = [f"if len({l}) > 1 {{", f"    let {x} = {l}.pop({r.choice(['', '0', '0'])})", f"    t += {u.all(x)}", "}"]
            elif c < .62: out = [f"while len({l}) > {r.choice([1, 2, 6])} {{ {l}.pop({r.choice(['', '0'])}) }}"]
            elif c < .72: out = [f"{l}.sort(key=p => {r.choice(['', '-'])}{u.key('p')})"] if r.random() < .6 or u.what == "list" else [f"{l}.sort(key=p => ({u.key('p')} % 5, {u.sum('p')}))"]
            elif c < .76: out = [f"{l}.reverse()"]
            elif c < .8 and u.order: out = [f"{l}.sort()"]
            elif c < .84 and u.what == "tuple": out = [f"if len({l}) > 1 {{ {l}[0], {l}[-1] = {l}[-1], {l}[0] }}"]
            elif c < .88 and l in s["own"]: out = [f"{l} = " + r.choice(["[]", f"[{u.new(n)}, {u.new('t')}]"])]
            elif c < .92 and u.order: x = u.name("x"); out = [f"heapify({l})", f"for q in range({r.choice([1, 4, 9])}) {{ heappush({l}, {u.new(f'q + {n}')}) }}", f"let {x} = heappop({l})", f"t += {u.all(x)}"]
            elif c < .935 and u.what == "tuple": out = [f"{l} += [{u.new(n)}, {u.new('t')}]"]
            elif c < .95: out = ["try {", f"    {l}.append({u.new(n)})", f"    {l}[{r.choice(['0', '99'])}] = {u.new(n)}", "    t += 1", "} catch e { t += len(str(e)) }"]
            else:
                f = [f for f in u.fns if f[1] in ("use2", "elem") and f[2]]
                if f: f = r.choice(f); out = [f"t += {f[0]}({l}, {n})"] if f[1] == "use2" else [f"if len({l}) > 0 {{ {f[0]}({l}, abs({n})) }}"]
            return out
        if w < .86 and depth < 3:
            l = u.lists(s); c = r.random()
            if c < .3: x = u.name("x"); return u.loop(s, depth, False, f"for {x} in {l}", held=[x])
            if c < .5: i = u.name("i"); return u.loop(s, depth, moves, f"for {i} in range({r.choice([2, 3, 6])})", ints=[i])
            if c < .65: i, x = u.name("i"), u.name("x"); b = u.loop(s, depth, False, f"for {i} in range(len({l}))", ints=[i], held=[x]); b.insert(1, f"    let {x} = {l}[{i}]"); return b
            if c < .75 and u.what == "tuple": v = [u.name("v") for _ in u.fs]; return [f"for ({', '.join(v)}) in {l} {{ t += {' + '.join(SUM[f].format(a) for f, a in zip(u.fs, v))} }}"]
            m = moves and r.random() < .5; a, b = u.block(s, depth + 1, 2, m), u.block(s, depth + 1, 2, m)
            if m: u.kill(s)
            return [f"if {n} % 2 == 0 {{"] + ["    " + x for x in a] + ["} else {"] + ["    " + x for x in b] + ["}"]
        l = u.lists(s); c = r.random()
        if c < .2: return [f"print({l}[:3], len({l}))"] if u.what == "tuple" and r.random() < .3 else [f"if len({l}) < 6 {{ print({l}) }}"]
        if c < .35: return [f't += len([f"{{q}}" for q in range({r.choice([5, 60])})])']
        if c < .5: return [f"t += sum([{u.sum('p')} for p in {l}])"]
        if c < .6: return [f"t += (if {l} == {u.lists(s)} {{ 1 }} else {{ 0 }})"]
        if c < .7: i = u.name("i"); s["ints"].append(i); return [f"let {i} = (t + {n}) % 10"]
        if c < .8: return [f"t += len(to_json({l}))"] if "big" not in u.fs else []
        if c < .9: return [f"if len({l}) > 40 {{ return {s['ret'][0]} }}"]
        f = [f for f in u.fns if f[1] == "use2" and not f[2]]; return [f"t += {r.choice(f)[0]}({l}, {n})"] if f else []
    def func(u, kind, moves):
        r = u.r; f = u.name(f"g{u.k}_"); rec = r.random() < .25 and kind == "use2"; own = r.random() < .3
        s = {"lists": ["xs"], "ints": ["n"], "held": [], "vars": [], "own": [], "ret": ["t" if kind in ("use", "use2") else "xs[0]" if kind == "elem" else f"[{u.new('n')}]"]}
        if kind == "use": s["held"] = ["y"]; s["lists"] = ["ls"]
        if kind == "elem": s["ret"] = [r.choice(["xs[n % len(xs)]", "xs[-1]", "xs[0]"])]
        head = [f"fn {f}({'y: ' + u.t if kind == 'use' else 'xs: [' + u.t + ']'}, n: int) -> {'int' if kind in ('use', 'use2') else u.t if kind == 'elem' else '[' + u.t + ']'} {{", "    let t = n", "    steps += 1", f"    if steps > 400 {{ return {s['ret'][0] if kind != 'elem' else 'xs[0]'} }}"]
        if kind == "use": head.append(f"    let ls = [{u.new('n')}]"); s["own"].append("ls")
        if own and kind != "elem": head.append(f"    let own: [{u.t}] = []"); s["lists"].append("own"); s["own"].append("own")
        if rec: head += [f"    if n > 6 {{ return {r.choice([u.sum('xs[0]') if False else 'len(xs)', 'n'])} }}"]
        body = u.block(s, 0, r.randrange(2, 7) if kind != "elem" else r.randrange(0, 3), moves)
        if rec: body.insert(r.randrange(len(body) + 1), f"t += {f}({r.choice(['xs', '[' + u.new('n') + ']'])}, n + {r.choice([1, 2, 3])})")
        if kind in ("use", "use2") and r.random() < .6:  # the last thing: an element of a list that nobody needs any more
            l = f"[{u.new('n')}, {u.new('t')}, {u.new('n + 1')}]"; e = r.choice(["z[1]", "z[t % 3 * 0]", f"min(z, key=p => {u.key('p')})", f"max(z, key=p => {u.key('p')})", "z[-1]"] + ["min(z)", "max(z)"] * 2 * u.order); c = r.random()
            body += [f"let z = {l}", f"let e = {e}"] + ([f'let gone = [f"g{{q}}" for q in range(30)]', "t += len(gone)"] if c < .4 and u.late else [f"let y2 = [{u.new('t + 5')}, {u.new('t + 6')}]", "t += len(y2)"] if c < .8 else []) + [f"t += {u.all('e')}", "print(e)"]
        last = {"use": "return t", "use2": "return t", "elem": "return " + r.choice(["xs[n % len(xs)]", f"min(xs, key=p => {u.key('p')})", "xs[-1]"]), "list": "return " + r.choice([s["ret"][0], "own" if "own" in s["lists"] else s["ret"][0], f"[{u.new('q')} for q in range(n % 5 + 1)]"])}[kind]
        u.fns.append((f, kind, moves or rec and moves)); return "\n".join(head + ["    " + x for x in body] + ["    " + last, "}"])
    def text(u):
        r = u.r; out = [u.head] if u.head else []; g = r.random() < .3
        if g: out.append(f"let g{u.k}: [{u.t}] = []")
        kinds = [r.choice(["use", "use2", "use2", "elem", "list"]) for _ in range(r.randrange(3, 7))] + ["use2", "use2"]
        for k in kinds: out.append(u.func(k, k != "elem" and r.random() < (.6 if k != "use" else .3)))
        top = [f for f in u.fns if f[1] == "use2"]; m = [f"fn run{u.k}() {{", "    steps = 0", f"    let xs = [{u.new('1')}, {u.new('2')}, {u.new('3')}]"]
        if g: m.append(f"    g{u.k} = xs")
        for f in top:
            for a in r.sample(range(7), 2): m.append(f'    steps = 0\n    try {{ print("{f[0]}", {f[0]}({r.choice(["xs", f"g{u.k}" if g else "xs", f"[{u.new(str(a))}, {u.new(str(a + 1))}]"])}, {a})) }} catch e {{ print("error", str(e)[:80]) }}')
        if r.random() < .35:  # a queue and a long list
            k = r.choice([300, 3000, 20000]); m += [f"    let big_ : [{u.t}] = []".replace(" :", ":"), "    let h = 0", f"    for q in range({k}) {{", f"        big_.append({u.new('q')})", f"        if q % {r.choice([2, 3, 5])} == 0 {{", f"            let x = big_.pop({r.choice(['0', '0', ''])})", f"            h = (h * 31 + {u.all('x')}) % 1000003", "        }", "    }",
                     f"    for p in big_ {{ h = (h * 31 + {u.all('p')}) % 1000003 }}", "    print(h, len(big_))"] + ([f"    big_.sort(key=p => ({u.key('p')} % 97, {u.key('p')}))", "    print(big_[0], big_[-1])"] if r.random() < .5 else [])
        out.append("\n".join(m + ["    if len(xs) < 9 { print(xs) }", "}"])); return "\n".join(out)
def program(seed, parts, risk):
    r = random.Random(seed); used = set(); us = [Unit(r, k, used, 0 if r.random() < .7 else risk) for k in range(parts)]
    return [("struct In { v: int }\nlet steps = 0\n", None)] + [(u.text(), f"    run{u.k}()") for u in us]
def whole(ps): return "\n".join(p[0] for p in ps) + "\nfn main() {\n" + "\n".join(f'    print("== {j}")\n{p[1]}' for j, p in enumerate(ps) if p[1]) + "\n}\n"
def digest(f):
    h = hashlib.sha1()
    with open(f, "rb") as x:
        while (b := x.read(1 << 20)): h.update(b)
    return h.hexdigest()
def work(a, seed, d):
    ps = program(seed, a.parts, a.risk); f = f"{d}/r{seed}.zepto"; zepto = a.package + "/bin/zepto"; lost = 0
    good = [ps[0]]
    open(f, "w").write(whole(ps)); q = subprocess.run([zepto, "check", f], capture_output=True, text=True)
    if q.returncode:  # parts that the language does not take go, one by one
        for p in ps[1:]:
            open(f, "w").write(whole([ps[0], p])); q = subprocess.run([zepto, "check", f], capture_output=True, text=True)
            if q.returncode: lost += 1; a.first = getattr(a, "first", None) or (seed, (q.stdout + q.stderr)[:400])
            else: good.append(p)
        ps = good; open(f, "w").write(whole(ps))
    if len(ps) < 2: return "", 0, 0, 0, lost, {}
    say = subprocess.run([zepto, "build", f, "-o", f + ".say"], capture_output=True, text=True, env={**os.environ, "ZEPTO_FLAT": "say"}); say = say.stdout + say.stderr; flat = len(re.findall(r"^flat ", say, re.M)); why = collections.Counter(re.split(r": (?=[a-z])(?!int)", x, maxsplit=1)[-1].split(" (")[0] for x in say.split("\n") if x.startswith("not flat"))
    modes = [("0", {"ZEPTO_FLAT": "0"}, [], a.package), ("1", {}, [], a.package), ("all", {"ZEPTO_FLAT": "all"}, [], a.package), ("check", {"ZEPTO_FLAT": "check"}, [], a.package), ("check, places too", {"ZEPTO_FLAT": "check", "ZEPTO_ESCAPE": "check"}, [], a.package), ("all, places checked", {"ZEPTO_FLAT": "all", "ZEPTO_ESCAPE": "check"}, [], a.package), ("old", {}, [], a.old)]
    if a.release: modes += [("release", {}, ["--release"], a.package), ("release all", {"ZEPTO_FLAT": "all"}, ["--release"], a.package)]
    if a.rt: modes += [("stress", {"ZEPTO_RT": a.rt, "STRESS": "3"}, [], a.package), ("stress all", {"ZEPTO_RT": a.rt, "STRESS": "3", "ZEPTO_FLAT": "all"}, [], a.package)]
    msg = ""; wrong = 0; first = None
    for name, env, fl, pk in modes:
        e = {**os.environ, **env}; b = subprocess.run([pk + "/bin/zepto", "build", *fl, f, "-o", f + ".x"], capture_output=True, text=True, env=e)
        if b.returncode: msg += f"{seed} {name}: not built: {(b.stdout + b.stderr)[:300]}\n"; wrong += 1; continue
        if first and name.startswith("stress") and os.path.getsize(f + ".first") > 20_000_000: msg += f"{seed} {name}: prints {os.path.getsize(f + '.first') // 10**6} MB, left out\n"; continue
        try: q = subprocess.run([f + ".x"], stdout=open(f + (".now" if first else ".first"), "wb"), stderr=subprocess.DEVNULL, timeout=200 if first else 12, env=e); res = (q.returncode, digest(f + (".now" if first else ".first")))
        except subprocess.TimeoutExpired: res = ("too long", "")
        if first is not None and res[0] == "too long" and name.startswith("stress"):  # slow with the collector at every step in any case? then nothing is said about it
            z = {**e, "ZEPTO_FLAT": "0"}; subprocess.run([pk + "/bin/zepto", "build", f, "-o", f + ".x"], capture_output=True, env=z)
            try: subprocess.run([f + ".x"], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=200, env=z)
            except subprocess.TimeoutExpired: msg += f"{seed} {name}: too long, with ZEPTO_FLAT=0 too: not judged\n"; continue
        if first is None:
            first = res
            if res[0] == "too long": return f"{seed}: too long, left out\n", 0, 0, 0, lost, {}
        elif res != first:
            wrong += 1; sec = ""; x = y = b""; n = 0
            if res[0] != "too long":  # line by line: some programs print more than 100 MB
                for n, (x, y) in enumerate(itertools.zip_longest(open(f + ".first", "rb"), open(f + ".now", "rb"), fillvalue=b"")):
                    if x[:3] == b"== ": sec = x.decode().strip()
                    if x != y: break
            msg += f"{seed} {name}: exit {res[0]} (0: {first[0]}), part {sec}, line {n}\n   0: {x!r:.200}\n   {name}: {y!r:.200}\n"
    for x in (".first", ".now", ".x"):
        if os.path.exists(f + x): os.remove(f + x)
    if msg and a.keep: os.makedirs(a.keep, exist_ok=True); open(f"{a.keep}/r{seed}.zepto", "w").write(whole(ps))
    return msg, wrong, len(ps) - 1, flat, lost, why
if __name__ == "__main__":
    o = argparse.ArgumentParser(); [o.add_argument(x) for x in ("package", "old")]; o.add_argument("n", type=int); o.add_argument("seed", type=int); o.add_argument("--rt"); o.add_argument("--release", action="store_true"); o.add_argument("--jobs", type=int, default=2); o.add_argument("--show", action="store_true"); o.add_argument("--keep"); o.add_argument("--parts", type=int, default=14); o.add_argument("--risk", type=float, default=.25); a = o.parse_args()
    a.package, a.old = os.path.abspath(a.package), os.path.abspath(a.old)
    if a.show: print(whole(program(a.seed, a.parts, a.risk))); sys.exit()
    tot = collections.Counter(); why = collections.Counter()
    with tempfile.TemporaryDirectory() as d, ThreadPoolExecutor(a.jobs) as ex:
        for msg, wrong, parts, flat, lost, w in ex.map(lambda s: work(a, s, d), range(a.seed, a.seed + a.n)):
            if msg: print(msg, end="", flush=True)
            tot.update(wrong=wrong, parts=parts, flat=flat, lost=lost); why.update(w)
    if getattr(a, "first", None): print("refused by the language, for example:", a.first)
    print(", ".join(f"{n} {k}" for k, n in why.most_common(8))); print(f"{a.n} programs, {tot['parts']} parts, {tot['flat']} types flat, {tot['lost']} parts refused by the language, {tot['wrong']} wrong"); sys.exit(1 if tot["wrong"] or not tot["flat"] else 0)
