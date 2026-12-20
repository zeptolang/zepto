"""Random programs that sort a list and use its beginning: the shortcut must not change the output.

    python3 tests/top_sort.py build/zepto [seed]
The same program is run twice: as it is, and with a harmless extra use of the whole list, which turns the shortcut off.
"""
import random, subprocess, sys, tempfile
from pathlib import Path
zepto, r = sys.argv[1], random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
KEYS = ["x => x.a", "x => -x.a", "x => (x.b, -x.a)", "x => x.s", "x => (x.s, x.b)", "x => x.b", "x => 0"]
def fn(i):
    sort = lambda: f"found.sort(key={r.choice(KEYS)}" + r.choice(["", ", reverse=true", ", reverse=up"]) + ")"
    build = r.choice(["let found = [x for x in data if x.b != 3]", "let found: [R] = []\n    for x in data {\n        if x.a % 2 == 0 { continue }\n        found.append(x)\n    }",
                      "let found = [x for x in data]\n    if up { found = [x for x in found if x.b > 1] }", "let found: [R] = []\n    found.extend(data)\n    found.extend(data[:5])"])
    how = r.choice([sort(), f"if up {{\n        {sort()}\n    }} else {{\n        {sort()}\n    }}", f"if k == 1 {{\n        {sort()}\n    }} elif k == 2 {{\n        {sort()}\n    }}",
                    f"{sort()}\n    {sort()}", f"if up {{ {sort()} }}\n    if k > 1 {{ {sort()} }}", f"for i in range(k) {{\n        {sort()}\n    }}", "found.sort(key=x => x.b)\n    found.reverse()"])
    use = r.choice(["let page = found[offset:offset + limit]\n    return f\"{len(found)} {[show(x) for x in page]}\"", "return str([show(x) for x in found[:limit]])",
                    "return str([show(x) for x in found[:3]]) + str(len(found))", "let a = found[:limit]\n    let b = found[1:limit]\n    return str([show(x) for x in a]) + str([show(x) for x in b])",
                    "found.append(data[0])\n    return str([show(x) for x in found[:limit]])", "return str([show(x) for x in found[:limit]]) + show(found[-1])", "return str([show(x) for x in sorted(found, key=x => (x.b, x.s))[:limit]])"])
    return f"fn f{i}(data: [R], k: int, up: bool, offset: int, limit: int) -> str {{\n    {build}\n    {how}\n    OFF{use}\n}}\n"
N = 60; body = "".join(fn(i) for i in range(N))
head = "struct R { a: int, b: int, s: str }\nfn show(x: R) -> str { return f\"{x.a}{x.s}\" }\nfn touch(xs: [R]) {}\n"
main = "fn main() {\n    let x = 7\n    let data: [R] = []\n    for i in range(200) {\n        x = x * 1103515 % 2147483647\n        data.append(R(x % 50, x // 7 % 5, chr(97 + x // 11 % 6)))\n    }\n" \
    "    for up in [true, false] { for k in [0, 1, 2] { for lim in [0, 1, 4, 20, 500] {\n" + "".join(f"        print({i}, f{i}(data, k, up, 2, lim))\n" for i in range(N)) + "    } } }\n}\n"
out, d = [], Path(tempfile.mkdtemp())
for off in ("", "touch(found)\n    "):
    p = d / "t.zepto"; p.write_text(head + body.replace("OFF", off) + main)
    code = subprocess.run([zepto, "emit", p], capture_output=True, text=True).stdout
    e = subprocess.run([zepto, "run", p], capture_output=True, text=True); assert e.returncode == 0, e.stderr[:800]
    out.append(e.stdout); n = sum(l.count("ByTop(") for l in code.split("\n")); print(f"{n} shortcuts", end="; ")
a, b = (o.split("\n") for o in out); bad = [(x, y) for x, y in zip(a, b) if x != y]
print(f"{len(a)} lines, {len(bad)} different")
for x, y in bad[:5]: print(x[:200], "\n", y[:200])
sys.exit(bool(bad))
