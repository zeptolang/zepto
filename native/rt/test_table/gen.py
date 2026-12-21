"""Random scripts for ref.zepto and harness.c:  gen.py SEED LINES > script.txt"""
import random, sys
r = random.Random(int(sys.argv[1])); names = ["ann", "bob", "cid", "dan", "eve", "fay", "é", "x"]; ks = ["x", "y", "z", "long"]
top = {"a": 1, "b": 1, "c": 1}
def id(t): return r.randint(0, top[t] + 1) if r.random() < .1 else max(1, top[t] - int(r.expovariate(.12)))
def opt(f): return "-" if r.random() < .4 else str(f())
def op():
    k = r.choice(["a"] * 5 + ["b"] * 8 + ["c"] + ["dela", "dela", "delb", "delb", "delc", "delc", "delc", "name", "name", "n", "n", "tag", "tags", "share", "share", "opt", "opt", "move", "move", "up", "up", "up", "up", "key", "key", "put", "half", "half",
                  "byname", "byn", "byopt", "bya", "byak", "byf"])
    if k == "a": top["a"] += 1; return f"a {r.choice(names)}{r.randint(0, 9)} {r.randint(0, 10)}"
    if k == "b": top["b"] += 1; return f"b {id('a')} {opt(lambda: id('b'))} {r.choice(ks[:3 if r.random() < .95 else 4])} {r.choice(['0.0', '-0.0', '1.5', 'nan', '2'])}"
    if k == "c": top["c"] += 1; return f"c {id('b')}"
    if k in ("dela", "delb", "delc"): return f"{k} {id(k[3])}"
    if k == "name": return f"name {id('a')} {r.choice(names)}{r.randint(0, 9)}"
    if k in ("n", "tag"): return f"{k} {id('a')} {r.randint(-1, 10)}"
    if k in ("tags", "share"): return f"{k} {id('a')} " + " ".join(str(r.randint(0, 5)) for _ in range(r.randint(0, 3)))
    if k == "opt": return f"opt {id('a')} {opt(lambda: r.randint(0, 3))}"
    if k == "move": return f"move {id('b')} {id('a')}"
    if k == "up": return f"up {id('b')} {opt(lambda: id('b'))}"
    if k == "key": return f"key {id('b')} {r.choice(ks)}"
    if k == "put": return f"put {id('c')} {r.choice(ks)} {r.randint(0, 9)}"
    if k == "half": return f"half {id('c')} {r.choice(ks)} {r.randint(1, 3)}"
    if k == "byname": return f"byname {r.choice(names)}{r.randint(0, 9)}"
    if k == "byn": return f"byn {r.randint(0, 9)}"
    if k == "byopt": return f"byopt {opt(lambda: r.randint(0, 3))}"
    if k == "bya": return f"bya {id('a')}"
    if k == "byak": return f"byak {id('a')} {r.choice(ks)}"
    return f"byf {r.choice(['0.0', '-0.0', '1.5', 'nan', '2'])}"
# what must not depend on luck: a deep cascade and a circle, one that is held far down, rows put back after a refusal
print("""a one 1;a two 2;a three 3;b 1 - x 2;b 2 1 x 2;b 3 2 x 2;b 3 3 y 2;up 1 4;all
dela 1;all!
dela 1;bya 2;bya 3;all
b 2 - x 2;b 2 5 y 2;b 3 6 z 2;c 7;try dela 2;try delb 5;all
put 1 zz 4;all
all
try half 1 ab 2;all
all
all
delc 1;dela 2;all
try name 3 one;name 3 uno;byname three;byname uno;a three 1;try name 4 uno;try n 4 77;try key 9 x;byname three;all
b 3 - x 2;b 3 - y 2;try key 9 x;try move 9 8;try up 9 99;byak 3 x;byak 3 y;all
tags 3 1 2;share 3 5;try n 3 10;tag 3 6;opt 3 4;byopt 4;byopt -;all
dela 3;dela 4;all""")
top.update(a=4, b=9, c=1)
for i in range(int(sys.argv[2])):
    ops = [("try " if r.random() < .8 else "") + op() for _ in range(r.randint(1, 6))]
    if r.random() < .4: ops.append("all")
    print(";".join(ops) + ("!" if r.random() < .15 else ""))
print("all")
