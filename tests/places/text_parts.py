"""print, f-strings and + of many parts, in loops, with results around 64 KB: the runtime empties the array of the parts (rt_out_parts, strConcatN, strCatN),
so every round must fill all of it again, constants too. usage: text_parts.py PACKAGE OLD [N] [SEED] [RT]"""
import os, random, subprocess, sys, tempfile
pk, old, n, seed0 = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]); rt = sys.argv[5] if len(sys.argv) > 5 else ""
def fn(r, i):
    size = r.choice([10, 1000, 6540, 6553, 6554, 6560, 9000, 30000]); vs = ["p", "a", "c", "s", "t"]
    def part(): return r.choice([r.choice(vs), r.choice(vs), f'"lit{r.randrange(9)}"', f'"{"z" * r.randrange(1, 30)}"', "str(j)", f"{r.choice(vs)}[{r.randrange(4)}:{r.randrange(5, 50)}]", f"{r.choice(vs)}[-{r.randrange(1, 40)}:]", "p[j % 3:]"])
    def fpart(): x = part(); return x[1:-1] if x[0] == '"' else "{" + x.replace('"', "'") + "}" if '"' not in x else x
    def val():
        k = r.randrange(2, 9)
        return " + ".join(part() for _ in range(k)) if r.random() < .5 else 'f"' + "".join(r.choice([fpart(), fpart(), "{j}", "-"]) for _ in range(k)) + '"'
    b = []
    for _ in range(r.randrange(2, 5)):
        x = r.random()
        if x < .35: b.append(f"s = {val()}")
        elif x < .55: b.append(f"let u{len(b)} = {val()}"); vs.append(f"u{len(b) - 1}")
        elif x < .7: b.append(f"print({', '.join(r.choice([part(), 'j', 'j * 7']) for _ in range(r.randrange(2, 7)))})")
        elif x < .8: b.append(f"if j % 2 == {r.randrange(2)} {{ t = {val()} }}")
        elif x < .9: b.append(f"s = s + {part()} + {part()}")
        else: b.append(f"kept.append({val()})")
    b += ["if len(s) > 200000 { s = s[-7:] }", "if len(t) > 200000 { t = t[:9] }", "n += len(s) * 3 + len(t)", "print(n, look(s), look(t))"]
    return f"fn f{i}(p: str, k: int) -> int {{\n    let n = 0\n    let a = \"ab\" * k\n    const_()\n    let c = \"0123456789\" * {size}\n    let s = \"s\"\n    let t = p\n    for j in range(5) {{\n" + "".join("        " + x + "\n" for x in b) + "    }\n    return n\n}\n"
def text(seed):
    r = random.Random(seed)
    return 'let kept: [str] = []\nfn const_() {}\nfn look(s: str) -> int {\n    let h = len(s)\n    for i in range(0, len(s), 1 + len(s) // 97) { h = (h * 31 + ord(s[i])) % 1000003 }\n    return h\n}\n' + "".join(fn(r, i) for i in range(8)) + "fn main() {\n    let p = \"PQRS\" * 5000\n" + "".join(f"    print({i}, f{i}(p, {r.choice([1, 40, 33000])}))\n" for i in range(8)) + "    for x in kept { print(look(x)) }\n}\n"
bad = refused = big = 0
with tempfile.TemporaryDirectory() as d:
    for seed in range(seed0, seed0 + n):
        open(d + "/p.zepto", "w").write(text(seed)); got = {}
        for name, p, flags, env in [("old", old, [], {}), ("new", pk, [], {}), ("check", pk, [], {"ZEPTO_ESCAPE": "check"}), ("release", pk, ["--release"], {})] + ([("stress", pk, [], {"ZEPTO_RT": rt, "STRESS": "5"})] if rt else []):
            e = {**os.environ, **env}; b = subprocess.run([p + "/bin/zepto", "build", *flags, d + "/p.zepto", "-o", d + "/x"], capture_output=True, text=True, env=e)
            if b.returncode: refused += 1; print(f"seed {seed} {name}: {(b.stdout + b.stderr)[:400]}"); break
            q = subprocess.run([d + "/x"], capture_output=True, env=e, timeout=100); got[name] = (q.returncode, q.stdout, q.stderr[:200])
        big += len(got.get("old", (0, b""))[1]) > 1 << 17
        for k, v in got.items():
            if v != got["old"]: bad += 1; x = next((z for z in zip(got["old"][1].split(b"\n"), v[1].split(b"\n")) if z[0] != z[1]), (got["old"][2], v[2])); print(f"seed {seed} {k}: right {x[0][-120:]!r} but {x[1][-120:]!r}", flush=True)
print(f"seeds {seed0}..{seed0 + n - 1}: {n - refused} programs, {refused} refused, {bad} wrong, {big} print more than 128 KB"); sys.exit(bad > 0 or refused > 0)
