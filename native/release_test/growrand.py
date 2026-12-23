#!/usr/bin/env python3
"""Random programs about texts that grow in loops, which lie in the frame of their function (compiler/ir/growing.zepto).
usage: growrand.py DIR FILES [SEED]     writes DIR/growSEED-N.zepto; each prints "same N", or the first step that is wrong
Every function is there twice. In the second one the variables are fields of a struct and every + is a call of join, so
that no text grows in place. The program calls both and compares the texts that they keep and what they find on the way."""
import os, random, sys
out, files = sys.argv[1], int(sys.argv[2]); seed = sys.argv[3] if len(sys.argv) > 3 else '1'
os.makedirs(out, exist_ok=True)
HEAD = '''struct Q { a: str, b: str, c: str, t: str }
fn cat(x: str, y: str) -> str { return "".join([x, y]) }
fn more(x: str) -> str { return x + "+" }
fn whole(x: str) -> str { return x }
fn risky(x: str, n: int) -> str {
    if n % 5 == 4 { fail(f"no {n}") }
    return x
}
fn hash_of(x: str) -> str {
    let h = len(x)
    let bs = x.bytes()
    for i in range(0, len(x), 1 + len(x) // 50) { h = (h * 31 + bs[i]) % 1000003 }
    return f"{h}"
}
'''
class Gen:
    def __init__(self, r): self.r = r; self.deep = self.loops = 0
    def var(self): return '@' + self.r.choice(self.vars)
    def whole(self): return self.var() + ('[:40]' if self.loops else '')  # t += t in a loop in a loop would double it thirty times
    def lit(self): return '"' + ''.join(self.r.choice(['a', 'b', ' ', '0', 'xyz', 'é', '日', '😀', ';']) for _ in range(self.r.choice([0, 1, 1, 1, 2, 3, 6, 9]))) + '"'
    def part(self):
        r = self.r
        return r.choice([self.lit, self.lit, self.lit, lambda: 'c1', lambda: 'c1', lambda: 'str(n)', lambda: 'str(n * n * 7919)', lambda: 'str(-n)', lambda: 's[n % len(s)]', lambda: 'w', lambda: 's',
            lambda: f'f"{{n}}:{{w}}"', lambda: f'f"<{{n * 1001}}{{c1}}>"', lambda: f'f"{{n:>4}}|{{float(n) / 3.0:.2f}}"', lambda: 'chr(97 + n % 26)', lambda: 'chr(1000 + n * 37)', lambda: 'g', self.whole,
            lambda: self.var() + '[:3]', lambda: f'more({self.var()}[:5])', lambda: f'risky(w, n)', lambda: f'str(len({self.var()}))'])()
    def cond(self):
        r = self.r; v = self.var()
        return r.choice([f'{v} == ""', f'{v} != ""', f'len({v}) > {r.randint(0, 40)}', f'{v}.endswith("a")', f'{v} == {self.lit()}', f'"b" in {v}', f'n % {r.randint(2, 5)} == 0', f'{v} < {self.var()}', f'c1 == " "', f'{v}.startswith("a")'])
    def stmt(self, d):
        """one statement, as (the text of the first function, that of the second)"""
        r = self.r; k = r.random(); p = '    ' * d; v = self.var()
        if k < 0.34: x = self.part(); return f'{p}{v} += {x}\n', f'{p}{v} = cat({v}, {x})\n'
        if k < 0.46: x, y = self.part(), self.part(); return f'{p}{v} = {v} + {x} + {y}\n', f'{p}{v} = cat(cat({v}, {x}), {y})\n'
        if k < 0.50: x = self.part(); return f'{p}{v} = {x} + {v}\n', f'{p}{v} = cat({x}, {v})\n'
        if k < 0.56: return (f'{p}{v} = ""\n',) * 2
        if k < 0.61: return (f'{p}{v} = {self.part()}\n',) * 2
        if k < 0.64: return (f'{p}{v} = more({v})\n',) * 2
        if k < 0.67: a, b = r.sample(self.vars, 2); return (f'{p}@{a}, @{b} = @{b}, @{a}\n',) * 2
        if k < 0.76: return (f'{p}out.append({v})\n',) * 2
        if k < 0.78: return (f'{p}out.append(hash_of({v}))\n',) * 2
        if d < 5 and k < 0.88:
            c = self.cond(); a = self.block(d + 1, 2); b = self.block(d + 1, 2) if r.random() < 0.4 else None
            return tuple(f'{p}if {c} {{\n{a[i]}{p}}}' + (f' else {{\n{b[i]}{p}}}' if b else '') + '\n' for i in (0, 1))
        if d < 5 and k < 0.92:
            a = self.block(d + 1, 3); return tuple(f'{p}try {{\n{a[i]}{p}}} catch e {{ {v} = {y} }}\n' for i, y in ((0, f'{v} + e'), (1, f'cat({v}, e)')))
        if d < 4 and k < 0.94:  # a loop that only reads the variable (or its length), and may leave early
            self.deep += 1; j = f'j{self.deep}'; end = r.choice(['', '', 'break', 'continue', f'out.append({v}[{j}:{j} + 9])'])
            h = r.choice([f'for {j} in range(3)', f'for {j} in range(len({v}) % 7)', f'for {j} in {v}[:9].split("b")'])
            what = r.choice([f'{v}.endswith("a")', f'{v} < "b"', f'len({v}) > 20', f'{v} == ""', f'{v} == {self.var()}']); word = r.choice([f'str(len({v}))', f'hash_of({v})', f'{v}[:3]'])
            if 'split' in h: end = '' if v in end else end
            return (f'{p}{h} {{\n{p}    if {what} {{ {end or "n += 1"} }}\n{p}    out.append({word})\n{p}}}\n',) * 2
        if d < 4 and k < 0.98:
            # a loop in a loop takes a short text: a sum of sums over all pieces of a long one copies gigabytes in the second function
            self.deep += 1; self.loops += 1; j = f'j{self.deep}'; a = self.block(d + 1, 3); self.loops -= 1
            h = r.choice([f'for {j} in range(n % {r.randint(2, 9)}) {{', f'for {j} in {"w[:9]" if self.loops else "w"}.split("b") {{'])
            return tuple(f'{p}{h}\n{a[i]}{p}}}\n' for i in (0, 1))
        return (f'{p}if n % 11 == {r.randint(0, 10)} {{ {r.choice(["break", "continue"])} }}\n',) * 2
    def block(self, d, n):
        xs = [self.stmt(d) for _ in range(self.r.randint(1, n))]
        return tuple(''.join(x[i] for x in xs) for i in (0, 1))
    def function(self, j):
        r = self.r; self.vars = ['a', 'b', 'c', 't']; body = self.block(2, 9); most = r.choice([40, 300, 3000, 100000]); again = r.random() < 0.3
        text = ''
        for i, name in ((0, 'f'), (1, 'g')):
            lets = [self.first[v] for v in 'abc'] if i else [r.choice(['""', '""', '"start"', 'whole("w")', 's']) for _ in 'abc']
            if not i: self.first = dict(zip('abc', lets))
            text += f'fn {name}{j}(s: str, g: str, out: [str]) {{\n' + (f'    let q = Q({", ".join(lets)}, "")\n' if i else ''.join(f'    let {v} = {x}\n' for v, x in zip('abc', lets)))
            text += '    let n = 0\n    for c1 in s {\n        n += 1\n        let w = s[n // 2:n]\n' + ('        q.t = ""\n' if i else '        let t = ""\n') + body[i]
            text += ''.join(f'        if len(@{v}) > {most} {{ @{v} = "" }}\n' for v in 'abc') + '    }\n' + (f'    if len(s) > 9 {{ {name}{j}(s[:len(s) // 3], g, out) }}\n' if again else '') + '    out.append(@a)\n    out.append(@b + "|" + @c)\n}\n'
            text = text.replace('@', 'q.' if i else '')
        return text
for f in range(files):
    g = Gen(random.Random(f'{seed}/{f}')); N = 14; r = g.r
    text = HEAD + ''.join(g.function(j) for j in range(N)) + 'fn main() {\n    let count = 0\n    let bad = 0\n'
    ts = [''.join(r.choice(['a', 'b', ' ', 'c', 'é', '日', '0']) for _ in range(n)) for n in (1, 2, 5, 17, 40, 130, 400)]
    text += '    for s in [' + ', '.join(f'"{t}"' for t in ts) + '] {\n        for g in ["", "0123456789", "0123456789abcdef" * 20' + (', "long " * 4000' if f % 4 == 0 else '') + '] {\n'
    for j in range(N):
        text += f'            if len(s) * len(g) < 300000 {{\n                let a: [str] = []\n                let b: [str] = []\n                try {{ f{j}(s, g, a) }} catch e {{ a.append(f"error {{e}}") }}\n                try {{ g{j}(s, g, b) }} catch e {{ b.append(f"error {{e}}") }}\n'
        text += f'                count += len(a)\n                if a != b and bad < 3 {{\n                    bad += 1\n                    let k = 0\n                    while k < len(a) and k < len(b) and a[k] == b[k] {{ k += 1 }}\n                    print("WRONG f{j}", s, len(g), "step", k, a[k:k + 1], b[k:k + 1])\n                }}\n            }}\n'
    text += '        }\n    }\n    if bad == 0 { print("same", count) }\n}\n'
    open(f'{out}/grow{seed}-{f}.zepto', 'w').write(text)
