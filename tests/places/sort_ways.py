#!/usr/bin/env python3
"""Sorts of lists that go one way, but for a few elements: at the beginning, in the middle, at the end; ties; every kind of key; lists of structs, tuples, numbers, bools. The judge is
Python's own sort: every element has a number, so that an order that is not stable shows. Also: x in s.lower() against the same with the small text made first.
usage: sort_ways.py PACKAGE [N] [SEED] [--release] [--target=linux/amd64 --run=COMMAND]: COMMAND runs the program, in a container; TMPDIR has to be a folder that it sees"""
import os, random, subprocess, sys, tempfile
rel = [y for x in sys.argv[1:] if x.startswith("--") and not x.startswith("--run=") for y in x.split("=")]; av = [x for x in sys.argv[1:] if not x.startswith("--")]
via = [x[6:] for x in sys.argv[1:] if x.startswith("--run=")]; package = os.path.abspath(av[0]); N = int(av[1]) if len(av) > 1 else 400; seed = int(av[2]) if len(av) > 2 else 1; R = random.Random(seed)
KINDS = {  # the type of the key, how it is written, what Python compares
    "int": ("int", lambda x: str(x), lambda x: x), "float": ("float", lambda x: f"{x / 4}" if x != 999 else 'float("nan")', lambda x: -1e99 if x == 999 else x / 4), "str": ("str", lambda x: f'"k{x + 500:04d}"', lambda x: f"k{x + 500:04d}"),
    "str8": ("str", lambda x: f'"the same beginning {x + 500:04d}"', lambda x: x), "short": ("str", lambda x: '"' + "ab" * (x % 5) + '"', lambda x: "ab" * (x % 5)), "bool": ("bool", lambda x: "true" if x % 2 else "false", lambda x: x % 2),
    "ii": ("(int, int)", lambda x: f"({x // 3}, {x % 3})", lambda x: (x // 3, x % 3)), "is": ("(int, str)", lambda x: f'({x // 3}, "s{x % 3}")', lambda x: (x // 3, x % 3)), "si": ("(str, int)", lambda x: f'("s{x // 3 + 500:04d}", {x % 3})', lambda x: (x // 3, x % 3)),
    "fi": ("(float, int)", lambda x: f"({x // 3 / 2}, {x % 3})" if x != 999 else '(float("nan"), 0)', lambda x: (x // 3 / 2, x % 3) if x != 999 else (-1e99, 0)), "z": ("(float, bool)", lambda x: f'({"-0.0" if x % 2 else "0.0"}, {"true" if x > 4 else "false"})', lambda x: x > 4),
    "big": ("big", lambda x: f"big({x}) * big(1000000007) * big(1000000007)", lambda x: x), "li": ("[int]", lambda x: str([x // 3] * (x % 3 + 1)), lambda x: [x // 3] * (x % 3 + 1)), "ls": ("[str]", lambda x: f'["a", "{x + 500:04d}"]', lambda x: x), "four": ("(int, str, bool, int)", lambda x: f'(1, "b", {"true" if x > 9 else "false"}, {x})', lambda x: (x > 9, x))}
def order():  # numbers, most of the time in one way
    n = R.choice([2, 5, 15, 16, 17, 18, 23, 24, 25, 26, 40, 62, 63, 64, 65, 66, 71, 72, 73, 80, 100, 129, 200, 300]); ties = R.choice([1, 1, 2, 5, 40, 1000]); base = [i // ties for i in range(n)]
    if R.random() < .5: base = [q - n // 2 for q in base]
    if R.random() < .5: base.reverse()
    w = R.randrange(10)
    if w == 1: base[-R.randint(1, min(n, 12)):] = [R.randint(-5, n) for _ in range(R.randint(1, 12))]
    elif w == 2: i, j = R.randrange(n), R.randrange(n); base[i], base[j] = base[j], base[i]
    elif w == 3: k = R.randrange(n); base = base[k:] + base[:k]
    elif w == 4: base = base[:n // 2] + base[:n // 2][::-1]
    elif w == 5: R.shuffle(base)
    elif w == 6: k = R.randint(0, min(9, n)); base[n - k:] = [base[0]] * k
    elif w == 9: k = R.randint(1, min(7, n)); base = [q * 2 for q in range(n)][::R.choice([1, -1])]; base[n - k:] = [base[n - k]] * k  # equal ones only among the last
    elif w == 7: base[R.randrange(n)] = R.choice([999, -400, 400])
    elif w == 8: k = R.randint(1, min(10, n)); base[:k] = sorted(R.randint(-9, 9) for _ in range(k))
    return base
def text(r, n): return "".join(r.choice(r.choice(["aAbB", "aAbBzZ@[`{", "kKİiıſsSẞßÅÉé ", "\u212a\u212bΣσς"][:r.choice([1, 2, 2, 4])])) for _ in range(n))
L = ["fn nth(at: [int]) -> int {", "    at.append(1)", "    return len(at) - 2", "}", "struct S { id: int, k: int }", "struct B { id: int, k: int, s: str, u: int, v: int }"]; M = []; want = []
def q(s): return '"' + s.replace("\\", "\\\\").replace('"', '\\"').replace("{", "\\{") + '"'
for c in range(N):
    kd = R.choice(list(KINDS)); ty, wr, cmp_ = KINDS[kd]; xs = order(); n = len(xs); rev = R.random() < .5; how = R.randrange(7); rv = ", reverse=true" if rev else ""
    if kd not in ("float", "fi"): xs = [7 if x == 999 else x for x in xs]
    fn = [f"fn t{c}() {{", f"    let ks: [{ty}] = [{', '.join(wr(x) for x in xs)}]"]; idx = sorted(range(n), key=lambda i: cmp_(xs[i]), reverse=rev)
    if how == 0: fn += ["    let v = [i for i in range(len(ks))]", f"    v.sort(key=i => ks[i]{rv})", "    print(v)"]; w = str(idx)
    elif how == 1: fn += ["    let v = [S(i, 1) for i in range(len(ks))]", f"    v.sort(key=x => ks[x.id]{rv})", "    print([x.id for x in v])"]; w = str(idx)
    elif how == 2: fn += ['    let v = [B(i, 1, "a", 2, 3) for i in range(len(ks))]', f"    v.sort(key=x => ks[x.id]{rv})", "    print([x.id for x in v], sum([x.u + x.v for x in v]))"]; w = f"{idx} {5 * n}"
    elif how == 3: fn += ["    let v = [(i, i + 1) for i in range(len(ks))]", f"    let u = sorted(v, key=x => ks[x.0]{rv})", "    print([x.0 for x in u], [x.1 for x in v] == [i + 1 for i in range(len(ks))])"]; w = f"{idx} true"
    elif how == 4: fn += ["    let v = [i % 3 == 0 for i in range(len(ks))]", "    let at = [0]", f"    let u = sorted(v, key=x => ks[nth(at)]{rv})", "    print([if x { 1 } else { 0 } for x in u])"]; w = str([int(i % 3 == 0) for i in idx])
    elif how == 5: fn += [f"    let v = ks[:]", f"    v.sort({rv[2:]})", f'    print("|".join([f"{{x}}" for x in v]))', f'    print("|".join([f"{{ks[i]}}" for i in {idx}]))']; w = None
    else: fn += [f"    let v = sorted(ks{rv})", f'    print("|".join([f"{{x}}" for x in v]))', f'    print("|".join([f"{{ks[i]}}" for i in {idx}]))']; w = None
    L += fn + ["}"]; M.append(f"    t{c}()"); want.append((kd, how, w, xs, rev))
for c in range(N // 2):
    s = text(R, R.choice([0, 1, 3, 15, 16, 17, 18, 31, 32, 33, 34, 40, 64, 70, 130])); low = s.lower(); w = R.randrange(4)
    if w and low: i = R.randrange(len(low)); x = low[i:i + R.choice([1, 2, 3, 15, 16, 17, 18, 19, 33, 60])]
    else: x = text(R, R.choice([0, 1, 2, 3, 17]))
    if w == 3: x = x[:-1] + R.choice("aAé")
    if w == 2 and x: x = low[-len(x):]
    if c % 3 == 0:  # one letter beyond ASCII in a long text, and nearly all of that text is looked for, in small letters or with one letter as it was
        n = R.choice([18, 19, 20, 24, 32, 33, 34, 35, 48, 50, 70, 130]); i = R.randrange(n); s = "".join(R.choice("aAbB") for _ in range(n)); s = s[:i] + R.choice("\u212aÉéİẞ\u212bs") + s[i + 1:]; low = s.lower(); m = R.choice([0, 0, 1, 2, 3, 9]); x = low[R.randint(0, m):len(low) - R.randint(0, m)]
        if R.random() < .4: x = "".join(b if a.lower() != a and ord(a) > 127 else b for a, b in zip(s, x)) if R.random() < .5 else s[:16].lower() + s[16:-1] + s[-1:].lower()
    M += [f"    let s{c} = {q(s)}", f"    let l{c} = s{c}.lower()", f"    let x{c} = {q(x)}", f"    print(x{c} in s{c}.lower(), x{c} in l{c})"]; want.append(("lower", 9, None, s, x))
bad = 0
with tempfile.TemporaryDirectory() as d:
    f = d + "/s.zepto"; parts = [M[i:i + 300] for i in range(0, len(M), 300)]
    open(f, "w").write("\n".join(L) + "\n" + "\n".join(f"fn part{i}() {{\n" + "\n".join(p) + "\n}" for i, p in enumerate(parts)) + "\nfn main() {\n" + "\n".join(f"    part{i}()" for i in range(len(parts))) + "\n}\n")
    b = subprocess.run([package + "/bin/zepto", "build", *rel, f, "-o", d + "/s"], capture_output=True, text=True)
    if b.returncode: print((b.stdout + b.stderr)[:1500]); sys.exit(2)
    r = subprocess.run([*via, d + "/s"], capture_output=True, text=True); o = r.stdout.split("\n"); i = 0
    for kd, how, w, xs, rev in want:
        if how == 9: a, b_ = (o[i].split() + ["?", "?"])[:2]; ok = a == b_ and a in ("true", "false"); i += 1
        elif w is None: ok = o[i] == o[i + 1] and o[i] != ""; i += 2
        else: ok = o[i] == w; i += 1
        if not ok:
            bad += 1
            if bad < 5: print("wrong", kd, how, rev, xs, "\n   want", w, "\n   got ", o[i - 1][:300])
    if r.returncode: bad += 1; print("exit", r.returncode, r.stderr[:300])
print(f"{N} sorts, {N // 2} searches in small letters, {bad} wrong"); sys.exit(1 if bad else 0)
