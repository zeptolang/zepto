"""Functions that call themselves (and one another), with lists, maps, sets, texts and big numbers of their own that live across the call:
there is little room in their frames, and who gets it must not show. Every function gives a sum of all that it holds after the call. usage: deep_frames.py PACKAGE OLD [N] [SEED] [RT] [flat]
flat: also lists of pairs, triples and structs, whose elements lie side by side in memory, together with small maps and pieces of texts; and ZEPTO_FLAT=0 and all"""
import os, random, subprocess, sys, tempfile
pk, old, n, seed0 = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]); FLAT = sys.argv[-1] == "flat"; rt = sys.argv[5] if len(sys.argv) > 5 + FLAT else ""
KIND = {"[int]": (["[k, k + 1]", "[i * k for i in range(k % 9)]", "[]"], ["{v}.append(k)", "{v} += [k, {j}]", "if len({v}) > 2 { {v}.pop() }", "{v}.reverse()"], "sum({v}) + len({v})"),
    "[str]": (['[f"a{k}", "b"]', "[]"], ['{v}.append(f"{k}-{j}")', '{v} += [str(k)]'], 'len("".join({v}))'),
    "{int: int}": (["{k: 1, 2: k}", "{}"], ["{v}[k % 5] = {j}", "{v}[{j}] = {v}.get({j}, 0) + 1", "{v}.pop(k % 5)"], "sum(list({v}.values())) + len({v})"),
    "{str: int}": (['{"a": k}', "{}"], ['{v}[f"x{k % 6}"] = {j}', '{v}["a"] = {v}.get("a", 1) + k'], "sum([a * 3 + len(q) for q, a in {v}.items()])"),
    "{int}": (["{k, 3}", "set()"], ["{v}.add(k * 2)", "{v}.discard(3)", "{v} |= {k, {j}}"], "sum(list({v}))"),
    "str": (['f"t{k}"', '"abcdef"[k % 4:]', 'str(k * k)'], ['{v} = {v} + str(k)', '{v} = f"{{v}[-9:]}|{k}"', '{v} = {v}[1:]'], "len({v}) + (if len({v}) > 0 { ord({v}[-1]) } else { 0 })"),
    "big": (["big(k) * big(10) ** 20", "big(3)"], ["{v} += big(k)", "{v} = {v} * big(7) % (big(10) ** 30)"], "int({v} % big(1000003))")}
if FLAT: KIND = {**{t: k for t, k in KIND.items() if t in ("{int: int}", "{str: int}", "str", "[int]")},
    "[(int, str)]": (['[(k, "a"), (1, f"q{k}")]', "[]", '[(i, f"piece of {k}"[i:]) for i in range(k % 7)]'], ['{v}.append((k, f"{j}-{k} and more"[{j}:]))', "if len({v}) > 1 { {v}.pop() }", "{v}.reverse()", "{v}.sort()", "if len({v}) > 2 { {v}[1] = (k, str({j})) }"], "sum([q.0 + len(q.1) for q in {v}])"),
    "[(int, int, int)]": (["[(k, 1, 2)]", "[]", "[(i, k, i * k) for i in range(k % 9)]"], ["{v}.append((k, {j}, n))", "if len({v}) > 1 { n += {v}.pop().2 % 7 }", "{v}.sort(key=q => -q.0)"], "sum([q.0 + q.1 * 2 + q.2 for q in {v}]) % 9973"),
    "[F]": (['[F(k, "x")]', "[]", '[F(i, f"{i} of {k}"[1:]) for i in range(k % 6)]'], ['{v}.append(F({j}, f"{k}-{k}"[1:]))', "for q in {v} { q.a += {j} }", '{v} = [F(k, str(k)), F({j}, "y")]', "if len({v}) > 1 { {v}.pop() }"], "sum([q.a * 3 + len(q.s) for q in {v}])"),
    "[W]": (["[W(k, 1, 2, 3)]", "[]"], ["{v}.append(W({j}, k, n % 9, 1))", "if len({v}) > 0 { {v}[-1].d += k }"], "sum([q.a + q.b * 2 + q.c * 3 + q.d for q in {v}])")}
def sub(t, v, r): return t.replace("{v}", v).replace("{j}", str(r.randrange(9)))
def fn(r, i, m):
    vs = [(f"v{j}", r.choice(list(KIND))) for j in range(r.randrange(2, 8))]; b = [f"if d <= 0 {{ return k }}", "let n = 0"]; late = []
    def use(): v, t = r.choice(vs); return sub(r.choice(KIND[t][1]), v, r)
    for v, t in vs: b.append(f"let {v}: {t} = " + r.choice(KIND[t][0]))
    def rec(): return f"f{r.choice([i, i, r.randrange(m)])}(d - 1, (k * {r.randrange(2, 9)} + {r.randrange(9)}) % 1000)"
    for _ in range(r.randrange(2, 7)):
        x = r.random()
        if x < .4: b.append(use())
        elif x < .6: b += [f"for j in range({r.randrange(2, 5)}) {{", "    " + use(), f"    n += j", "}"]
        elif x < .75: b += [f"if k % {r.randrange(2, 4)} == 0 {{", "    " + use(), "} else {", "    " + use(), "}"]
        else: v, t = r.choice(vs); b += [f"n += {sub(KIND[t][2], v, r)}"]
        if r.random() < .25: b.append(f"n = (n + {rec()}) % 1000003")
        if FLAT and r.random() < .5:  # lists and maps that end early, one after the other: they can take turns in one place
            for _ in range(r.randrange(2, 5)):
                t = r.choice([t for t in KIND if t != "str"]); q = f"e{len(b)}"; j = r.randrange(9)
                b += [f"let {q}: {t} = " + r.choice(KIND[t][0])] + [r.choice(KIND[t][1]).replace("{v}", q).replace("{j}", str(j)) for _ in range(2)] + [f"n += {KIND[t][2].replace('{v}', q)}"]
    b.append(f"n = (n + {rec()}) % 1000003")
    b += [use() for _ in range(r.randrange(3))] + [f"n = (n * 31 + {sub(KIND[t][2], v, r)}) % 1000003" for v, t in r.sample(vs, len(vs))]
    if r.random() < .3: b.append(f"if n % {r.randrange(5, 9)} == 0 {{ fail(f\"at {{d}} {{n}}\") }}")
    return f"fn f{i}(d: int, k: int) -> int {{\n    steps += 1\n    if steps > 4000 {{ return 1 }}\n" + "".join("    " + x + "\n" for x in b) + "    return n\n}\n"
def text(seed):
    r = random.Random(seed); m = 8
    return ("struct F { a: int, s: str }\nstruct W { a: int, b: int, c: int, d: int }\n" if FLAT else "") + "let steps = 0\n" + "".join(fn(r, i, m) for i in range(m)) + "fn main() {\n    for d in [1, 2, 5, 9, 300] { for k in range(3) {\n" + "".join(f"        steps = 0\n        try {{ print({i}, d, k, f{i}(d, k)) }} catch e {{ print({i}, d, k, e) }}\n" for i in range(m)) + "    } }\n}\n"
if __name__ == "__main__":
    bad = refused = lines = side = 0
    with tempfile.TemporaryDirectory() as d:
        for seed in range(seed0, seed0 + n):
            open(d + "/p.zepto", "w").write(text(seed)); got = {}
            for name, p, flags, env in [("old", old, [], {}), ("new", pk, [], {}), ("check", pk, [], {"ZEPTO_ESCAPE": "check"}), ("release", pk, ["--release"], {})] + ([("flat 0", pk, [], {"ZEPTO_FLAT": "0"}), ("flat all", pk, [], {"ZEPTO_FLAT": "all"}), ("flat all, check", pk, [], {"ZEPTO_FLAT": "all", "ZEPTO_ESCAPE": "check"}), ("release, flat all", pk, ["--release"], {"ZEPTO_FLAT": "all"})] if FLAT else []) + ([("stress", pk, [], {"ZEPTO_RT": rt, "STRESS": "7"})] if rt else []) + ([("stress, flat all", pk, [], {"ZEPTO_RT": rt, "STRESS": "7", "ZEPTO_FLAT": "all"})] if rt and FLAT else []):
                e = {**os.environ, **env}; b = subprocess.run([p + "/bin/zepto", "build", *flags, d + "/p.zepto", "-o", d + "/x"], capture_output=True, text=True, env=e)
                if b.returncode: refused += 1; print(f"seed {seed} {name}: {(b.stdout + b.stderr)[:500]}"); break
                q = subprocess.run([d + "/x"], capture_output=True, env=e, timeout=100); got[name] = (q.returncode, q.stdout, q.stderr[:200])
            if FLAT: x = subprocess.run([pk + "/bin/zepto", "build", d + "/p.zepto", "-o", d + "/x"], capture_output=True, text=True, env={**os.environ, "ZEPTO_FLAT": "say"}); side += (x.stdout + x.stderr).count("\nflat ") + (x.stdout + x.stderr).startswith("flat ")
            for k, v in got.items():
                if v != got["old"]: bad += 1; x = next((z for z in zip(got["old"][1].split(b"\n"), v[1].split(b"\n")) if z[0] != z[1]), (got["old"][2], v[2])); print(f"seed {seed} {k}: right {x[0][-120:]!r} but {x[1][-120:]!r}", flush=True)
            lines += got.get("old", (0, b""))[1].count(b"\n")
    print(f"seeds {seed0}..{seed0 + n - 1}: {n - refused} programs, {refused} refused, {bad} wrong, {lines} lines" + (f", {side} types side by side" if FLAT else "")); sys.exit(bad > 0 or refused > 0)
