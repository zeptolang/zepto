#!/usr/bin/env python3
"""x op= y on lists and sets in every place that can hold one: random statements, in Zepto and in Python; what Python prints is
right, with plain objects for the parts of a row and a copy where one is read. y may change x, give it another list, or have a second
name of it. The elements are numbers or texts that are worked out.
One program has many cases, each a function with 30 statements.
usage: inplace.py ZEPTO [--seed 1] [--cases 40] [--release] [--keep FILE]
Without --release the program is also built with ZEPTO_ESCAPE=check, which spoils what lay in a frame that is left."""
import argparse, contextlib, io, os, random, re, subprocess, sys, tempfile

LISTS = ['l1', 'l2', 'c1', 'g', 'st.xs', 'v[0]', 'v[1]', 'v[i]', 'm["a"]', 'm["b"]', 'm[k]', 'sts[0].xs', 'sts[i].xs', 'same(st).xs', 'nn[0][1]', 'nn[i][0]']
SETS = ['s1', 's2', 'cs', 'gs', 'st.ss', 'vs[0]', 'vs[i]', 'ms["a"]', 'ms[k]', 'sts[0].ss', 'same(st).ss']
ROW_LISTS = ['r.xs', 'r.by["a"]', 'r.by[k]', 'r.ps[0].xs', 'r.ps[i].xs', 'r.last!.xs']
ROW_SETS = ['r.ss', 'r.ps[0].ss', 'r.ps[i].ss', 'r.last!.ss']
LIST_FNS, SET_FNS = [f'fl{n}()' for n in range(9)], [f'fs{n}()' for n in range(6)]

# @5 is an element, @[..@] a list and @{..@} a set of them. What stands behind ## is the line for Python, if it is another one.
HEAD = '''
let g = [@1]
let gs = {@1}
struct S { xs: [@T], ss: {@T} }
table R { xs: [@T] = [], ss: {@T} = set(), by: {str: [@T]} = {}, ps: [S] = [], last: S? = none }
fn same(s: S) -> S { return s }
fn t(n: int) -> str { return f"{n}{n + 1}" }
fn shown(xs: [@T]) -> str {
    if len(xs) > 40 { xs.clear() }
    return str(xs)
}
fn order(s: {@T}) -> str { return str(sorted(s)) }
fn in_frames(n: int, xs: [@T], s: {@T}) -> str {
    let a = [@E(n), @E(n + 1)]
    let b = {@E(n), @E(n + 2)}
    a += xs
    a *= n % 3
    b ^= s
    b |= {@E(n + 3)}
    let c = b
    c &= {@E(i) for i in range(n + 3)}
    b -= {@E(n)}
    a += sorted(c)
    return str(a) + order(b)
}
'''
PY_HEAD = '''
import copy
class S:
    def __init__(s, xs, ss): s.xs, s.ss = xs, ss
class R:
    def __init__(s): s.xs, s.ss, s.by, s.ps, s.last = [@1, @2], {@1, @2}, {"a": [@1], "b": [@2, @3]}, [S([@1], {@1}), S([@2], {@2, @3})], S([@3], {@3})
def same(s): return s
def t(n): return f"{n}{n + 1}"
def shown(xs):
    if len(xs) > 40: xs.clear()
    return "[" + ", ".join(repr(x) for x in xs) + "]"
def order(s): return shown(sorted(s))
def in_frames(n, xs, s):
    a = [@E(n), @E(n + 1)]; b = {@E(n), @E(n + 2)}
    a += xs; a *= n % 3; b ^= s; b |= {@E(n + 3)}; c = b
    c &= {@E(i) for i in range(n + 3)}; b -= {@E(n)}; a += sorted(c)
    return "[" + ", ".join(repr(x) for x in a) + "]" + "[" + ", ".join(repr(x) for x in sorted(b)) + "]"
'''
BEGIN = '''    g = [@1]
    gs = {@1}
    let l1 = [@1]
    let l2 = [@2]
    let c1 = [@3]
    let s1 = {@1, @2}
    let s2 = {@2, @3}
    let cs = {@3, @4}
    let st = S([@4], {@4, @5})
    let v = [[@5], [@6]]
    let vs = [{@1}, {@2, @3}]
    let m = {"a": [@7], "b": [@8]}
    let ms = {"a": {@1, @3}, "b": {@5}}
    let sts = [S([@1], {@1}), S([@2], {@2})]
    let nn = [[[@1], [@2]], [[@3], [@4]]]
    let i = 0
    let k = "a"
'''
ROW = '''R.add(xs=[@1, @2], ss={@1, @2}, by={"a": [@1], "b": [@2, @3]}, ps=[S([@1], {@1}), S([@2], {@2, @3})], last=S([@3], {@3}))'''
FNS = {  # each changes something and gives a list or a set back
    'fl0': ('c1 = [@9]', '[@1]'), 'fl1': ('c1.append(@5)', 'c1'), 'fl2': ('g = c1', 'g'), 'fl3': ('st.xs = c1', '[@3]'), 'fl4': ('v[0] = [@0, @0]', 'v[1]'),
    'fl5': ('v.insert(0, [@9]); v.pop(2)', '[@1]'), 'fl6': ('m["a"] = c1', 'm["b"]'), 'fl7': ('sts[0] = S([@1], {@2}); m.pop("a"); m["a"] = [@4]', 'sts[1].xs'),
    'fl8': ('nn[0] = [[@1], [@2]]; g += [@1]', 'nn[1][0]'),
    'fs0': ('cs = {@1, @5}', '{@1, @2}'), 'fs1': ('cs.add(@4)', 'cs'), 'fs2': ('gs = cs', 'gs'), 'fs3': ('st.ss = {@1, @3}', '{@3}'), 'fs4': ('vs[0] = cs', 'vs[1]'),
    'fs5': ('ms["a"] = cs; gs ^= {@1, @2}', 'ms["b"]'), 'kf0': ('c1 = [@1, @1]; v[0] = c1', '2'), 'kf1': ('g = [@2]; st.xs = g', '1')}
ROW_FNS = {  # the same through the row
    'rl0': ('r.xs = [@9]', '[@1]'), 'rl1': ('r.xs.append(@5)', '[@6]'), 'rl2': ('r.by["a"] = [@4]', '[@2]'), 'rl3': ('r.ps[0].xs.append(@7)', '[@8]'),
    'rl4': ('r.last!.xs = [@5]', '[@1, @2]'), 'rs0': ('r.ss = {@1, @7}', '{@1}'), 'rs1': ('r.ss.add(@4)', '{@2, @4}'), 'rs2': ('r.ps[1].ss.add(@1)', '{@1, @3}'),
    'rs3': ('r.last!.ss = {@3, @9}', '{@3}'), 'kr0': ('r.xs = [@7, @8]', '2'), 'kr1': ('r.ps[i].xs.append(@6)', '1')}
SHOW_LISTS = 'l1 l2 c1 g st.xs v[0] v[1] m["a"] m["b"] sts[0].xs sts[1].xs nn[0][0] nn[0][1] nn[1][0]'.split()
SHOW_SETS = 's1 s2 cs gs st.ss vs[0] vs[1] ms["a"] ms["b"] sts[0].ss sts[1].ss'.split()

def element(text, texts):
    text = text.replace('@T', 'str' if texts else 'int').replace('@E', 't' if texts else '')
    return re.sub(r'@(\d)', r't(\1)' if texts else r'\1', text)

def case(rnd, n, rows):
    lists, sets = (ROW_LISTS, ROW_SETS) if rows else (LISTS, SETS)
    fns = ROW_FNS if rows else FNS
    list_fns, set_fns = [f + '()' for f in fns if f[1] == 'l'], [f + '()' for f in fns if f[1] == 's' ]
    def read(x, kind): return f'<{kind} {x}>' if rows else x  # what is read out of a row is a copy
    def items(lo): return ', '.join(f'@{rnd.randrange(8)}' for _ in range(rnd.randint(lo, 3)))
    def a_list(deep=True):
        r = rnd.random()
        if r < .3: return read(rnd.choice(lists), 'list')
        if r < .5: return f'[{items(1)}]'
        return a_list(False) + ' + ' + a_list(False) if deep and r < .6 else rnd.choice(list_fns)
    def a_set(deep=True):
        r = rnd.random()
        if r < .3: return read(rnd.choice(sets), 'set')
        if r < .5: return f'{{{items(1)}}}'
        return a_set(False) + rnd.choice([' | ', ' & ', ' - ', ' ^ ']) + a_set(False) if deep and r < .6 else rnd.choice(set_fns)
    z, p = [], []
    def add(line):
        z.append('    ' + re.sub(r'<(\w+) ([^>]*)>', r'\2', line)); p.append('    ' + re.sub(r'<(\w+) ([^>]*)>', r'\1(\2)', line))
    for _ in range(30):
        r = rnd.random()
        if r < .3: add(f'{rnd.choice(lists)} += {a_list()}')
        elif r < .45: add(f'{rnd.choice(lists)} *= {rnd.choice(["0", "1", "2", "3", "-1", "k" + ("r" if rows else "f") + "0()", "k" + ("r" if rows else "f") + "1()", "i"])}')
        elif r < .75: add(f'{rnd.choice(sets)} {rnd.choice("|-&^")}= {a_set()}')
        elif r < .85: add(f'{rnd.choice(lists)} = {read(rnd.choice(lists), "list")}')
        elif r < .9: add(f'{rnd.choice(sets)} = {read(rnd.choice(sets), "set")}')
        elif r < .93 and not rows: add(f'print(in_frames({rnd.randrange(6)}, {rnd.choice(lists)}, {rnd.choice(sets)}))')
        elif r < .97: add(f'i = {rnd.randrange(2)}')
        else: add(f'k = "{rnd.choice("ab")}"')
        add('show()')
    show = lists if rows else SHOW_LISTS
    call = 'print("' + str(n) + '", ' + ', '.join([f'shown({x})' for x in ([x for x in show if '[k]' not in x and '[i]' not in x])] + [f'order({x})' for x in (([x for x in sets if '[i]' not in x]) if rows else SHOW_SETS)]) + ')'
    if rows:  # a function gets a copy of a part of a row, so what grows too long is cut here
        cut = [f'if len({x}) > 40 {{ {x}.clear() }}' for x in ['r.xs', 'r.by["a"]', 'r.by["b"]', 'r.ps[0].xs', 'r.ps[1].xs', 'r.last!.xs']]
    else: cut = []
    zt = f'fn case{n}() {{\n' + (f'    let r = {ROW}\n    let i = 0\n    let k = "a"\n' if rows else BEGIN)
    pt = f'def case{n}():\n    global g, gs\n' + ('    r = R(); i = 0; k = "a"\n' if rows else BEGIN.replace('let ', ''))
    for f, (does, gives) in fns.items():
        ret = '[@T]' if f[1] == 'l' else '{@T}' if f[1] == 's' else 'int'
        zt += f'    fn {f}() -> {ret} {{\n' + ''.join(f'        {d}\n' for d in does.split('; ')) + f'        return {gives}\n    }}\n'
        pt += f'    def {f}():\n        ' + ('' if rows else 'nonlocal c1, cs\n        global g, gs\n        ') + f'{does}; return {gives}\n'
    zt += '    fn show() {\n' + ''.join(f'        {c}\n' for c in cut) + f'        {call}\n    }}\n' + '\n'.join(z) + '\n}\n'
    pt += '    def show():\n' + ''.join('        ' + c.replace('{', ':', 1).rstrip('}') + '\n' for c in cut) + f'        {call}\n' + '\n'.join(p) + '\n'
    return zt, pt.replace('!.', '.')

def main():
    a = argparse.ArgumentParser(); a.add_argument('zepto'); a.add_argument('--seed', type=int, default=1); a.add_argument('--cases', type=int, default=40)
    a.add_argument('--release', action='store_true'); a.add_argument('--keep'); a = a.parse_args(); bad = 0
    for texts in (False, True):
        rnd = random.Random(f'{a.seed} {texts}'); z, p = HEAD, PY_HEAD
        for n in range(a.cases): zc, pc = case(rnd, n, n % 3 == 2); z += zc; p += pc
        z += 'fn main() {\n' + ''.join(f'    case{n}()\n' for n in range(a.cases)) + '}\n'
        z, p = element(z, texts), element(p, texts); out = io.StringIO(); names = {}
        with contextlib.redirect_stdout(out):
            exec(compile(p, 'python', 'exec'), names)
            for n in range(a.cases): names[f'case{n}']()
        want = out.getvalue()
        with tempfile.TemporaryDirectory() as d:
            f = a.keep or f'{d}/p.zepto'
            with open(f, 'w') as h: h.write(z)
            for env in [{}] if a.release else [{}, {'ZEPTO_ESCAPE': 'check'}]:
                b = subprocess.run([a.zepto, 'build', f, '-o', f'{d}/p'] + ['--release'] * a.release, env={**os.environ, **env}, capture_output=True, text=True)
                r = subprocess.run([f'{d}/p'], capture_output=True, text=True) if b.returncode == 0 else b
                if r.returncode == 0 and r.stdout == want: continue
                bad += 1; g, w = r.stdout.split('\n'), want.split('\n')
                at = next((k for k in range(min(len(g), len(w))) if g[k] != w[k]), min(len(g), len(w)))
                print(f'FAIL {"texts" if texts else "numbers"} {env}: line {at + 1}\n  zepto:  {(g + [""])[at][:600] if b.returncode == 0 else ""}{r.stderr[:600]}\n  python: {(w + [""])[at][:600]}')
    print(f'{2 * a.cases} cases, {bad} programs wrong'); sys.exit(bad > 0)

if __name__ == '__main__': main()
