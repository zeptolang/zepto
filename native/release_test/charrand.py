#!/usr/bin/env python3
"""Random programs about single characters, which the compiler keeps as numbers where it can (compiler/ir/chars.zepto).
usage: charrand.py DIR FILES [SEED]     writes DIR/charSEED-N.zepto; each prints "same N", or the first answer that is wrong
Every function is there twice. In the second one each character goes through a function that takes and gives a text, so
that it is a whole text there. The program calls both with many texts and compares what they did, step by step."""
import os, random, sys
out, files = sys.argv[1], int(sys.argv[2]); seed = sys.argv[3] if len(sys.argv) > 3 else '1'
os.makedirs(out, exist_ok=True)
HEAD = '''fn whole(s: str) -> str { return s }
fn pieces(s: str) -> [str] {
    let out: [str] = []
    for c in s { out.append(whole(c)) }
    return out
}
fn show(s: str) -> str { return f"{s.bytes()}" }
'''
ASCII = ['a', 'b', 'z', 'A', 'Z', '0', '5', '9', ' ', '_', '+', '-', '(', ')', '\\n', '\\t', '~', '@', '[', '`', '{{', '/', ':', '\\x7f', '\\x00']
WIDE = ['é', 'ß', 'Ж', '日', '€', '😀', '\\u{80}', '\\u{7ff}', '\\u{800}', '\\u{ffff}', '\\u{10000}', '\\u{10ffff}', '\\u{a0}']
class Gen:
    def __init__(self, r): self.r = r
    def lit(self, wide=0.25, empty=0.15):
        r = self.r.random()
        c = '' if r < empty else self.r.choice(WIDE) if r < empty + wide else self.r.choice(ASCII)
        return f'"{c}"'
    def at(self): return self.r.choice(['i', 'i', 'i', '-1', '0', 'len(s) - 1 - i', 'i - 1', 'n % 5', '(i + 1) % len(s)', '-1 - i'])
    def char(self, lit=True):
        """a character: the text of the first function and that of the second"""
        k = self.r.random()
        if k < 0.55: v = self.r.choice(self.vars); return v, v
        if k < 0.8: e = f's[{self.at()}]'; return e, f'whole({e})'
        if k < 0.88 or not lit: e = f'chr({self.r.choice(["n % 300", "97 + n % 26", "n % 70000 % 55000", "48 + i % 10"])})'; return e, f'whole({e})'
        e = self.lit(); return e, e
    def text(self):
        e = self.r.choice(['s', 'w', '""', '"a"', '"abcxyz"', '"+-*/"', '"aéЖ日😀"', '"0123456789"', 's[1:3]', 's[i:i + 1]', '" \\t\\n"', '"é"', 'whole(w)', '"ab"'])
        return e, e
    def few(self):
        k = [self.lit(0.04, 0.04) for _ in range(self.r.randint(1, 5))]
        if self.r.random() < 0.4: a = self.r.randint(48, 118); k = [f'"{chr(q)}"' for q in range(a, a + self.r.randint(1, 4)) if chr(q) not in '\\"{}']
        k = list(dict.fromkeys(k)) or ['"a"']
        e = ', '.join(k); e = f'[{e}]' if self.r.random() < 0.5 else f'{{{e}}}'
        return e, e
    def both(self, form, *parts): return tuple(form.format(*[p[j] for p in parts]) for j in (0, 1))
    def cond(self, deep=1):
        r = self.r; k = r.random(); op = lambda: r.choice(['==', '==', '!=', '<', '<=', '>', '>='])
        if deep and k < 0.15: return self.both('({0} ' + r.choice(['and', 'or']) + ' {1})', self.cond(0), self.cond(0))
        if deep and k < 0.2: return self.both('not ({0})', self.cond(0))
        if k < 0.45: return self.both('{0} ' + op() + ' {1}', self.char(), self.char())
        if k < 0.55: return self.both('{0} ' + op() + ' {1} ' + op() + ' {2}', self.char(), self.char(), self.char())
        if k < 0.62: return self.both('{0} <= {1} <= {2}', self.lit2(), self.char(False), self.lit2())
        if k < 0.7: return self.both('{0} ' + op() + ' {1}', *r.sample([self.char(), self.text()], 2))
        if k < 0.78: return self.both('{0} ' + r.choice(['in', 'not in']) + ' {1}', self.char(), self.text())
        if k < 0.89: return self.both('{0} ' + r.choice(['in', 'not in']) + ' {1}', self.char(), self.few())
        return self.both('{0}.' + r.choice(['isdigit', 'isalpha', 'isalnum', 'isspace', 'isupper', 'islower']) + '()', self.char(False))
    def lit2(self): e = self.lit(0.1); return e, e
    def num(self):
        k = self.r.random()
        if k < 0.5: return self.both('ord({0})', self.char(False))
        if k < 0.75: return self.both('int({0})', self.char(False))
        return self.both('len({0})', self.char(False))
    def used(self):
        f = self.r.choice(['{0}', '{0} + {1}', 'f"<{{{0}}}>"', '{0} * 2', '{0}.upper()', '{0}.lower()', '[{0}, {1}][n % 2]', '(if n % 2 == 0 {{ {0} }} else {{ {1} }})', '"-".join([{0}, {1}])', '{0}.strip()'])
        a, b = self.char(False), self.char()
        if f.startswith('f"'): a = (self.r.choice(self.vars),) * 2
        return self.both(f, a, b)
    def value(self):
        r = self.r.random()
        if r < 0.3: e = self.lit(); return e, f'whole({e})'
        a, b = self.char(False); return a, b if b.startswith('whole') else f'whole({b})'
    def stmt(self, deep):
        r = self.r; k = r.random(); one = lambda form, *p: [[x] for x in self.both(form, *p)]
        def block(head, *p):
            a, b = self.body(deep - 1); h = self.both(head, *p)
            return [[h[j]] + ['    ' + x for x in (a, b)[j]] + ['}'] for j in (0, 1)]
        if deep and k < 0.2:
            x = block('if {0} {{', self.cond())
            if r.random() < 0.5:
                a, b = self.body(deep - 1)
                x = [x[j][:-1] + ['} else {'] + ['    ' + q for q in (a, b)[j]] + ['}'] for j in (0, 1)]
            return x
        if deep and k < 0.27:
            q = f'q{self.names}'; self.names += 1; t = r.choice(['s', 'w', 's[1:]', '"aé0 "'])
            self.vars.append(q); a, b = self.body(deep - 1); self.vars.pop()
            return [[f'for {q} in {t} {{'] + ['    ' + x for x in a] + ['}'], [f'for {q} in pieces({t}) {{'] + ['    ' + x for x in b] + ['}']]
        if deep and k < 0.37:
            arms = [[], []]; seen = set()
            for _ in range(r.randint(1, 4)):
                ps = [p for p in dict.fromkeys(self.lit() for _ in range(r.randint(1, 3))) if p not in seen]; seen.update(ps)
                if not ps: continue
                x = self.stmt(0)
                for j in (0, 1): arms[j] += ['    ' + ' | '.join(ps) + ' => {'] + ['        ' + q for q in x[j]] + ['    }']
            h = self.char(False); x = self.stmt(0)
            return [[f'match {h[j]} {{'] + arms[j] + ['    _ => {'] + ['        ' + q for q in x[j]] + ['    }', '}'] for j in (0, 1)]
        if k < 0.6: v = r.choice(self.all); return one(v + ' = {0}', self.value())
        if k < 0.7: return one('n = (n * 7 + {0}) % 100003', self.num())
        if k < 0.78: return one('log.append({0})', self.used())
        if k < 0.82: return one('w = ({0} + w)[:4]', self.char())
        if k < 0.88: return one('seen[{0}] = n', self.char())
        if k < 0.9:  # the variable gets another value while the comparison runs
            v = r.choice(self.all); x, y = self.value(), self.char(); op = r.choice(['==', '!=', '<', '>=', '==', '=='])
            many = f' {r.choice(["==", "!="])} {v}' if r.random() < 0.3 else ''
            return [[f'if {v} {op} if n % 3 != 0 {{', f'    {v} = {x[j]}', f'    {v}', f'}} else {{ {y[j]} }}{many} {{ n += 5 }}'] for j in (0, 1)]
        if k < 0.93:
            t = r.choice(['s', 'w', 's[2:]'])
            self.vars.append('y'); c = self.cond(); u = self.used(); self.vars.pop()
            return [[f'log.append("".join([{u[0]} for y in {t} if {c[0]}]))'], [f'log.append("".join([{u[1]} for y in pieces({t}) if {c[1]}]))']]
        return one('log.append(f"{{{0}}}")', self.flag())
    def flag(self): c = self.cond(); return tuple(f'if {x} {{ 1 }} else {{ 0 }}' for x in c)
    def body(self, deep):
        a, b = [], []
        for _ in range(self.r.randint(1, 4)):
            x, y = self.stmt(deep); a += x; b += y
        return a, b
    def function(self, j):
        r = self.r; self.names = 0; self.all = ['c', 'd', 'p']; self.vars = self.all + ['x']
        first = [self.lit() for _ in range(3)]; a, b = self.body(3); tail = []
        if r.random() < 0.15: tail = ['    c, d = d, c']
        if r.random() < 0.15: tail += ['    let f = () => p + "!"', '    log.append(f())']
        text = ''
        for name, body, w in ((f'f{j}', a, '{}'), (f'g{j}', b, 'whole({})')):
            loop = 'for x in s {' if name[0] == 'f' else 'for x in pieces(s) {'
            text += f'fn {name}(s: str, log: [str]) {{\n    let n = 1\n    let i = 0\n    let w = "a"\n    let seen: {{str: int}} = {{}}\n'
            text += ''.join(f'    let {v} = {w.format(l)}\n' for v, l in zip('cdp', first))
            text += f'    {loop}\n        if len(log) > 3000 {{ return }}\n' + ''.join(f'        {x}\n' for x in body) + '        i += 1\n    }\n' + ''.join(x + '\n' for x in tail)
            text += '    log.append(f"{n} {show(c)} {show(d)} {show(p)} {show(w)}")\n    for k, v in seen.items() { log.append(f"{show(k)}={v}") }\n}\n'
        return text
    def literals(self):
        """texts beside literals: every literal with itself and with texts that differ from it in one byte or in length"""
        r = self.r; byte = lambda: r.choice(b'ab0x{}"\\\n\x00\x7f') if r.random() < 0.5 else r.randrange(128); lits = []
        for _ in range(12):
            x = ''.join(chr(byte()) if r.random() < 0.85 else r.choice('éЖ日😀\x80') for _ in range(r.randint(0, 11))).encode()
            if x not in lits: lits.append(x)
        quote = lambda x: '"' + ''.join(c if c.isalnum() or c in ' _-+' or c > '\xa0' else f'\\u{{{ord(c):x}}}' for c in x.decode()) + '"'
        q = [quote(x) for x in lits]; cs = [r.choice(['s == {}', 's != {}', '{} == s', '{} != s', 'not (s == {})']) for _ in q]
        text = ''
        for name, w in (('lf', '{}'), ('lg', 'whole({})')):
            v = [w.format(x) for x in q]
            text += f'fn {name}(s: str) -> str {{\n    let k = ""\n' + ''.join(f'    if {c.format(x)} {{ k += "{i}," }}\n' for i, (c, x) in enumerate(zip(cs, v)))
            text += f'    if {cs[0].format(v[0])} or {cs[1].format(v[1])} and {cs[2].format(v[2])} {{ k += "o" }}\n    k += f"{{[{", ".join(c.format(x) for c, x in zip(cs, v))}]}}"\n'
            if name == 'lf': text += '    match s {\n' + ''.join(f'        {a} => {{ k += "{i}" }}\n' for i, a in enumerate([' | '.join(q[:3])] + q[3:])) + '        _ => { k += "other" }\n    }\n'
            else: text += f'    if s in [{", ".join(v[:3])}] {{ k += "0" }}' + ''.join(f' elif s == {x} {{ k += "{i}" }}' for i, x in enumerate(v[3:], 1)) + ' else { k += "other" }\n'
            text += '    return k\n}\n'
        near = list(lits)
        for x in lits:
            near += [x + b'a', x[:-1], x[1:]]
            for k in range(len(x)): near.append(x[:k] + bytes([x[k] ^ 1 << r.randrange(8)]) + x[k + 1:])
        return text, near
    def sums(self):
        """f-strings and sums with whole numbers beside a join of the text of every part, and startswith beside a slice"""
        r = self.r; text = 'fn sums(a: int, b: int, s: str, x: float, t: bool) -> int {\n    let bad = 0\n    let g = whole("0123456789") * (a % 40)\n    let old = ""\n'
        ps = [('a', 'str(a)'), ('b', 'str(b)'), ('a // 1000', 'str(a // 1000)'), ('b % 100', 'str(b % 100)'), ('-(b % 7)', 'str(-(b % 7))'), ('s', 's'), ('x', 'str(x)'), ('t', 'str(t)'), ('s[:3]', 's[:3]'), ('g', 'g')]
        for _ in range(25):
            f, plus, all = '', [], []
            for _ in range(r.randint(1, 9)):
                if r.random() < 0.4:
                    w = ''.join(r.choice('ab <>,é日0') for _ in range(r.randint(1, 12)))
                    f += w; plus.append(f'"{w}"'); all.append(f'"{w}"')
                else:
                    e, v = r.choice(ps); f += f'{{{e}}}'; plus.append(v); all.append(f'whole({v})')
            j = f'"".join([{", ".join(all)}])'
            text += f'    if f"{f}" != {j} {{ bad += 1 }}\n    if {" + ".join(plus)} != {j} {{ bad += 1 }}\n    old = g\n    g += f"{f}"\n    if g != whole(old) + {j.replace("(g)", "(old)")} {{ bad += 1 }}\n    if len(g) > 2000 {{ g = "" }}\n'
        for _ in range(12):
            w = ''.join(r.choice('ab') for _ in range(r.randint(0, 9))); text += f'    if s.startswith("{w}") != (s[:{len(w)}] == whole("{w}")) {{ bad += 1 }}\n'
        return text + '    return bad\n}\n'
for f in range(files):
    g = Gen(random.Random(f'{seed}/{f}')); N = 12
    more, near = g.literals(); text = HEAD + ''.join(g.function(j) for j in range(N)) + more + g.sums() + 'fn main() {\n    let count = 0\n    let bad = 0\n'
    r = g.r; one = [bytes([b]) for b in b'ab zZ09_+-()\n\t~@[`/:\x7f\x00'] * 3 + [x.encode() for x in 'éßЖ日€😀\x80\u07ff\u0800\uffff\U00010000\U0010ffff\u00a0'] + [b'\xff', b'\x80', b'\xc2', b'\xe3\x81', b'\xf0\x9f\x98', b'\xed\xa0\x80', b'\xc0\x80', b'\xf4\x90\x80\x80']
    ts = [b'a', b'\xc3\xa9', b'\xff'] + [b''.join(r.choice(one) for _ in range(r.choice([1, 2, 3, 5, 9, 20]))) for _ in range(20)]
    text += '    let texts = [' + ', '.join(f'bytes({list(t)})' for t in ts) + ']\n    for t in texts {\n'
    for j in range(N):
        text += f'        {{\n            let a: [str] = []\n            let b: [str] = []\n            try {{ f{j}(t, a) }} catch e {{ a.append(f"error {{e}}") }}\n            try {{ g{j}(t, b) }} catch e {{ b.append(f"error {{e}}") }}\n'.replace('        {\n', '        if true {\n', 1)
        text += f'            count += len(a)\n            if a != b and bad < 3 {{\n                bad += 1\n                let k = 0\n                while k < len(a) and k < len(b) and a[k] == b[k] {{ k += 1 }}\n                print("WRONG f{j}", t.bytes(), "step", k, [show(q) for q in a[k:k + 1]], [show(q) for q in b[k:k + 1]])\n            }}\n        }}\n'
    text += '    }\n    for t in [' + ', '.join(f'bytes({list(t)})' for t in near) + '] {\n        count += 1\n        if lf(t) != lg(t) {\n            bad += 1\n            print("WRONG literal", t.bytes(), lf(t), lg(t))\n        }\n    }\n    for i in range(400) {\n        let v = i * 7919 % 1000003 * (10 ** (i % 13))\n        let w = sums(if i % 3 == 0 { -v } else { v }, i * i - 5000, ["", "abba", "é日ab", "aabbaabba", "b", "baaaaaaaaaaaaaaaab", "ab"][i % 7], float(i) / 8.0, i % 2 == 0)\n        count += 1\n        if w > 0 {\n            bad += 1\n            print("WRONG sums", i, w)\n        }\n    }\n    if bad == 0 { print("same", count) }\n}\n'
    open(f'{out}/char{seed}-{f}.zepto', 'w').write(text)
