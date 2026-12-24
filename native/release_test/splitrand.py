#!/usr/bin/env python3
"""Random programs for the splits whose list lies in the frame (compiler/ir/escape.zepto, str_split_at of native/rt/strings.c): pieces that are read,
kept in lists, maps, sets, fields, globals and closures, returned, joined, split again; lists that grow, get other elements or go on to others.
usage: splitrand.py ZC [N=40] [SEED=1]    splitrand.py ZC I print SEED prints one.   ZEPTO_RT: the runtime; STRESS_RT=RT.elf (stress.py): also with it.
ZEPTO_ESCAPE=0 says what is right. The last line says in how many programs a split got a place; none is a fault, too.
JOBS=2, KEEP=DIR. Exit status 1 if a program differs."""
import os, random, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
class G:
    def __init__(g, seed): g.r = random.Random(seed); g.n = 0; g.lists = []; g.texts = []; g.depth = 0; g.inside = ''
    def new(g, c): g.n += 1; return f'{c}{g.n}'
    def text(g): return g.r.choice(g.texts)
    def split(g, s=None):
        r = g.r; s = s or g.text(); k = r.randrange(10); q = r.choice(['" "', '" "', '" "', '","', '", "', '"="', 'sep'])
        if k < 3: return f'{s}.split()'
        if k < 8: return f'{s}.split({q})'
        return f'{s}.split({q}, {r.randrange(0, 11)})'
    def value(g, x): # an expression of type str from the text x, most of them x itself
        return g.r.choice([x] * 9 + [f'{x}[1:]', f'{x}.strip()', f'{x} + "!"', f'id({x})', f'pick(n, {x}, {g.text()})', f'(if n % 2 == 0 {{ {x} }} else {{ {g.text()} }})', f'(at.get({x}) ?? {x})'])
    def use(g, x): # statements that do something with the text x
        r = g.r; v = g.value(x); k = r.randrange(25)
        if k < 4: return [f'note({v})']
        if k < 6: return [f'sum += len({v}) + (if {x} == {g.text()} {{ 7 }} else {{ 1 }})']
        if k == 6: return [f'if {x} > {g.text()} {{ sum += 3 }}']
        if k == 7: return [f'keep({v})']
        if k == 8: return [f'if len(kept) < 400 {{ kept.append({v}) }}']
        if k == 9: return [f'at[{v}] = {g.value(g.text())}']
        if k == 10: return [f'count[{v}] = count.get({x}, 0) + 1']
        if k == 11: return [f'seen.add({v})', f'if {x} in seen {{ sum += 1 }}']
        if k == 12: return [f'last = {v}']
        if k == 13: return [f'box.name = {v}']
        if k == 14: return [f'boxes.append(Box({v}, n))', 'if len(boxes) > 50 { boxes.clear() }']
        if k == 15: return [f'let f{g.n} = () => len({v}) + n', f'sum += f{g.n}()'] if g.new('f') else []
        if k == 16: return [f'if n % 37 == 5 {{ hooks.append(() => {v}) }}']
        if k == 17: y = g.new('t'); g.texts.append(y); return [f'let {y} = {v}']
        if k == 18: y = [t for t in g.texts if t[0] == 'w']; return [f'{r.choice(y)} = {v}'] if y else [f'note({v})']
        if k == 19: return [f'pairs.append(({v}, n))', 'if len(pairs) > 50 { pairs = [] }']
        if k == 20: return [f'if n % 23 == 3 {{ {g.back(v)} }}']
        if k == 21: return [f'sum += parse_int({x}) ?? 5']
        if k == 22: return [f'if {x}.startswith("a") or "b" in {x} {{ sum += ord(({x} + ".")[0]) }}']
        if k == 23: return [f'grown += {v}', 'if len(grown) > 200 { grown = "" }']
        return [f'print({x}, end=" ")' if r.random() < .3 else f'note(f"<{{{x}}}>")']
    def back(g, v): return f'return {v}' if g.inside == 'str' else f'return ({v}, n)' if g.inside == 'pair' else f'note({v})'
    def list_(g, p): # statements about the list p
        r = g.r; i = r.randrange(9); k = r.randrange(27); x = f'{p}[{i}]'
        if k < 9: return [f'if len({p}) > {i} {{'] + ['    ' + y for _ in range(r.choice([1, 1, 1, 2, 3])) for y in g.use(x) if not y.startswith('let t') or g.texts.pop()] + ['}']
        if k < 12: return [f'if len({p}) > 0 {{'] + ['    ' + y for y in g.use(f'{p}[-1]') if not y.startswith('let t') or g.texts.pop()] + ['}']
        if k < 15:
            y = g.new('e'); had = len(g.texts); b = []
            for _ in range(r.choice([1, 1, 2])):
                g.texts.append(y); b += [z for z in g.use(y) if not z.startswith('let t')]; del g.texts[had:]
            return [f'for {y} in {p} {{'] + ['    ' + z for z in b or ['sum += 1']] + ['}']
        if k == 15: return [f'{p}.append({g.value(g.text())})']
        if k == 16: return [f'if len({p}) > {i} {{ {x} = {g.value(g.text())} }}']
        if k == 17: return [f'note(",".join({p}))']
        if k == 18: q = g.new('p'); g.lists.append(q); return [f'let {q} = {r.choice([p, p + "[1:]", p + ".copy()", "sorted(" + p + ")", "[y for y in " + p + "]"])}']
        if k == 19: return [f'if n % 11 == 1 {{ lists.append({p}) }}']
        if k == 20: return [f'if len({p}) > 1 {{ note({p}.pop()) }}']
        if k == 21: return [f'sum += total({p})']
        if k == 22: return [f'if {g.text()} in {p} {{ sum += 11 }}']
        if k == 23: return [f'if {p} == {g.split()} {{ sum += 13 }}']
        if k == 24: return [f'{p}.sort()'] if r.random() < .5 else [f'{p}.reverse()']
        if k == 25: a, b = g.new('t'), g.new('t'); g.texts += [a, b]; return [f'let {a} = if len({p}) > {i} {{ {x} }} else {{ "none" }}', f'let {b} = if len({p}) > 0 {{ {p}[0] }} else {{ {a} }}']
        return [f'note(str({p}))']
    def steps(g, many):
        r = g.r; o = []; lists, texts = len(g.lists), len(g.texts); g.depth += 1
        for _ in range(many):
            k = r.randrange(20)
            if k < 5 or not g.lists: p = g.new('p'); o += [f'let {p} = {g.split()}']; g.lists.append(p)
            elif k < 14: o += g.list_(r.choice(g.lists))
            elif k == 14: a, b = g.new('t'), g.new('t'); o += [f'let {a}, {b} = two({g.text()}).split("=")']; g.texts += [a, b]
            elif k == 15: o += [f'{r.choice(g.lists)} = {g.split()}']
            elif k == 16 and g.depth < 3: o += [f'if n % {r.randrange(2, 5)} == 0 {{'] + ['    ' + y for y in g.steps(r.randrange(1, 4))] + ['}']
            elif k == 17 and g.depth < 3: o += [f'for i{g.n} in range({r.randrange(2, 5)}) {{'] + ['    ' + y for y in g.steps(r.randrange(1, 5))] + ['}']
            elif k == 18: y = g.new('w'); o += [f'let {y} = {g.value(g.text())}']; g.texts.append(y)
            else: o += g.use(g.text())
        g.depth -= 1; o = [y for y in o if y]
        del g.lists[lists:]; del g.texts[texts:]
        return o
    def program(g):
        r = g.r
        o = ['struct Box { name: str, n: int }', 'let kept: [str] = []', 'let at: {str: str} = {}', 'let count: {str: int} = {}', 'let seen: {str} = set()', 'let last = ""', 'let box = Box("", 0)', 'let boxes: [Box] = []',
             'let hooks: [fn() -> str] = []', 'let pairs: [(str, int)] = []', 'let lists: [[str]] = []', 'let sum = 0', 'let h = 7', 'let noise: [str] = []',
             'fn note(s: str) {', '    for c in s { h = (h * 31 + ord(c)) % 1000000007 }', '    noise = [s + "~", str(h), "x" * (h % 60)]', '}',
             'fn keep(s: str) { if len(kept) < 400 { kept.append(s) } }', 'fn id(s: str) -> str { return s }', 'fn pick(i: int, a: str, b: str) -> str { return if i % 3 == 0 { a } else { b } }',
             'fn two(s: str) -> str { return if s.count("=") == 1 { s } else { "key=" + s.replace("=", "") } }', 'fn total(p: [str]) -> int { return len(p) + (if len(p) > 0 { len(p[0]) } else { 0 }) }']
        names = []
        for k in range(r.randrange(3, 7)):
            g.inside = r.choice(['str', 'pair', '', '']); g.lists = []; g.texts = ['line', 'line', 'w0']; ret = {'str': ' -> str', 'pair': ' -> (str, int)', '': ''}[g.inside]
            o += [f'fn f{k}(line: str, n: int, sep: str){ret} {{', '    let w0 = line', '    let grown = ""'] + ['    ' + y for y in g.steps(r.randrange(3, 11))]
            o += ['    note(grown + w0)'] + ({'str': ['    return w0'], 'pair': ['    return (w0, n)'], '': []}[g.inside]) + ['}']; names.append((f'f{k}', g.inside))
        words = ['a', 'b', 'add', 'set', '71', '-5', 'x=1', 'GET', '/api/users/12345', 'a word of more than forty-eight bytes, without a blank in it'.replace(' ', '_'), 'é', '日本', 'k=v', '', 'route', '10.20.30.40', 'a,b', 'long,er,one']
        lines = [' '.join(r.choice(words) for _ in range(r.choice([0, 1, 2, 3, 3, 4, 7, 8, 9, 10, 12, 40]))) for _ in range(12)] + [',', ' ', '=', 'a=b', ' a  b ', 'a, b, c, d, e, f, g, h', 'a, b, c, d, e, f, g, h, i']
        o += ['fn main() {', '    let base = [' + ', '.join('"' + l + '"' for l in lines) + ']', f'    for n in range({r.choice([60, 200])}) {{',
              '        let line = base[n % len(base)]', '        if n % 4 == 1 { line = line + " " + str(n) }', '        if n % 4 == 2 { line = line[:20] + "," }']
        for f, t in names:
            c = f'{f}(line, n, {r.choice(["base[12 + n % 3]", chr(34) + " " + chr(34)])})'
            o += [f'        note({c})'] if t == 'str' else [f'        let r{f} = {c}', f'        note(r{f}.0)'] if t == 'pair' else [f'        {c}']
        o += ['    }', '    print(h, sum, len(kept), last, box.name, len(noise))', '    print(kept[:100])', '    print(at)', '    print(count)', '    print(sorted(list(seen))[:100])', '    print([b.name for b in boxes], pairs, lists[:60])', '    for f in hooks[:40] { print(f()) }', '}']
        return '\n'.join(o) + '\n'

def main():
    zc = os.path.abspath(sys.argv[1]); n = int(sys.argv[2]) if len(sys.argv) > 2 else 40; seed = sys.argv[3] if len(sys.argv) > 3 else '1'
    here = os.path.dirname(os.path.abspath(__file__)); plain = os.environ.get('ZEPTO_RT') or f'{here}/../rt/rt_arm64.elf'; hard = os.environ.get('STRESS_RT')
    if seed == 'print': print(G(f'{sys.argv[4]}-{n}').program()); return
    tally = {}; keep = os.environ.get('KEEP') and os.path.abspath(os.environ['KEEP']); places = 0
    with tempfile.TemporaryDirectory() as t:
        d = keep or t; os.makedirs(d, exist_ok=True)
        def run(cmd, env, limit):
            try: q = subprocess.run(cmd, capture_output=True, env={**os.environ, **env}, timeout=limit, cwd=d); return q.returncode, q.stdout, q.stderr
            except subprocess.TimeoutExpired: return 'slow', b'', b''
        def one(i):
            p = f'{d}/{seed}-{i}.zepto'; open(p, 'w').write(G(f'{seed}-{i}').program()); x = p[:-6]; first = None; what = 'same'
            run([zc, 'emit-ir', p, '-o', x + '.ir'], {'ZEPTO_RT': os.path.abspath(plain), 'ZEPTO_ESCAPE': '1'}, 60); ir = open(x + '.ir', 'rb').read() if os.path.exists(x + '.ir') else b''; has = any(b' str_split' + s + b'_at ' in ir for s in (b'', b'_', b'__'))
            for mode, rt, stress in [('0', plain, 0), ('1', plain, 0), ('check', plain, 0)] + ([('1', hard, [1, 3, 13][i % 3]), ('check', hard, 1)] if hard else []):
                b = run([zc, 'build', p, '-o', x], {'ZEPTO_RT': os.path.abspath(rt), 'ZEPTO_ESCAPE': mode}, 120)
                if b[0]: what = 'refused: ' + b[2].decode()[:200].replace('\n', ' ') if first is None else 'DIFFERS: not built with the step'; break
                got = run([x], {'STRESS': str(stress)}, 10 if first is None else 120)
                for _ in range(3): # the emulator of x86-64 ends some starts in a thousand so, before any output: a fault of a program comes back
                    if got == (-11, b'', b'') and os.environ.get('ZEPTO_TARGET', '').endswith('amd64'): got = run([x], {'STRESS': str(stress)}, 120)
                if first is None: first = got
                if got[0] == 'slow': what = 'slow'; continue
                if got != first: what = f'DIFFERS with ZEPTO_ESCAPE={mode}' + (f' and STRESS={stress}' if stress else ''); break
            if what[0] != 'D' and not keep: os.remove(p)
            for f in (x, x + '.ir'):
                if os.path.exists(f): os.remove(f)
            return f'{seed}-{i}', what, has, first and first[0]
        with ThreadPoolExecutor(int(os.environ.get('JOBS', '2'))) as ex:
            for name, what, has, code in ex.map(one, range(n)):
                places += has
                if what[0] in 'Dr': print(name, what, '' if keep else '(KEEP=DIR keeps the program)', flush=True); what = what.split(':')[0].split(' ')[0]
                if code: what += f', exit {code}'
                tally[what] = tally.get(what, 0) + 1
    print(', '.join(f'{k} {w}' for w, k in tally.items()) + f'; a split has a place in {places}' + ('' if hard else ' (STRESS_RT is not set: only without stress)')); sys.exit(any('DIFFERS' in w for w in tally) or not places)
if __name__ == '__main__': main()
