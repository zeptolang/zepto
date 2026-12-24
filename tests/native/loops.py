#!/usr/bin/env python3
"""Random loops over lists by an index, with the fast copies of compiler/ir/loops.zepto and without them.

usage: loops.py path/to/zepto [SEED [SECONDS]]      programs from SEED (1) on, for SECONDS (50); JOBS (2) at a time
       loops.py path/to/zepto planted               compilers with one mistake each in loops.zepto: every one has to be found,
                                                    by one of tests/fast_loop*.zepto or a random program
       loops.py program SEED                        prints one of the programs
What a program prints must be the same with ZEPTO_LOOPS=0, with ZEPTO_LOOPS=calls (the copies of a release build), and with
ZEPTO_LOOPS=check, where they also look whether what was proven is so. RELEASE=1: release builds with nothing set, too. ZEPTO_TARGET=darwin/amd64 on a Mac: the same for x86-64, by Rosetta.
Ends with LOOPS OK or LOOPS FAILED."""
import os, random, shutil, subprocess, sys, tempfile, time
from concurrent.futures import ThreadPoolExecutor

root = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
FUNCTIONS = 60


def some(seed): return (program if seed % 2 else counters)(seed, FUNCTIONS)


class G:
    def __init__(s, seed): s.r = random.Random(seed)
    def c(s, *x): return s.r.choice(x)
    def small(s): return s.r.choice([0,1,1,2,2,3,4,5])
    def atom(s):
        return s.c('n','m','k','p.n','p.w','gn','len(a)','len(b)','len(p.xs)', 'len(s)', 'len(g)', str(s.small()))
    def idx(s, vs):
        r = s.r; v = r.choice(vs)
        t = r.randrange(16) if r.random() < .5 else r.choice([0,0,0,4,5,5,6,8])
        if t < 4: return v
        if t == 4: return f'{v} + {s.small()}'
        if t == 5: return f'{v} - {s.small()}'
        if t == 6: return f'{s.atom()} - 1 - {v}'
        if t == 7: return f'{v} * {s.atom()} + {r.choice(vs)}'
        if t == 8: return f'{v} * {s.small()}'
        if t == 9: return f'{v} + {s.atom()}'
        if t == 10: return f'{v} - {s.atom()}'
        if t == 11: return f'{s.atom()} + {s.small()}'
        if t == 12: return f'{v} * {s.atom()} + {s.small()}'
        if t == 13: return f'{r.choice(vs)} + {v}'
        if t == 14: return f'{v} - {r.choice(vs)}'
        return f'{s.atom()} - {v}'
    def lst(s):
        t = s.r.randrange(12)
        if t < 3: return 'a'
        if t < 5: return 'b'
        if t < 7: return 'p.xs'
        if t == 7: return 'gl'
        if t == 8: return f'g[{s.r.choice(s.outer + ["k","0","m"])}]'
        if t == 9 and s.row: return 'row'
        if t == 10: return 'p.q.xs'
        return 'a'
    def val(s, vs):
        r = s.r; t = r.randrange(12)
        if t < 5: return f'{s.lst()}[{s.idx(vs)}]'
        if t == 5: return f'g[{s.idx(vs)}][{s.idx(vs)}]'
        if t == 6: return f'ord(s[{s.idx(vs)}])'
        if t == 7: return f'(if bs[{s.idx(vs)}] {{ 1 }} else {{ 0 }})'
        if t == 8: return f'int(fl[{s.idx(vs)}])'
        if t == 9: return f'({s.idx(vs)})'
        if t == 10: return f'{s.lst()}[{s.idx(vs)}] * {r.choice(vs)}'
        if r.random() < .4: return f'(if sl[{s.idx(vs)}] {s.c("==","!=","<",">=")} sl[{s.idx(vs)}] {{ 1 }} else {{ 0 }})'
        return f'{s.lst()}[{s.idx(vs)}] - {s.lst()}[{s.idx(vs)}]'
    def cond(s, vs):
        r = s.r; t = r.randrange(10); v = r.choice(vs)
        op = s.c('<','<=','>','>=','==','!=')
        if t < 3: return f'{v} {op} {s.atom()}'
        if t == 3: return f'{s.idx(vs)} {op} {s.idx(vs)}'
        if t == 4: return f'{v} > 0 and {s.lst()}[{v} - 1] {op} {s.small()}'
        if t == 5: return f'{s.lst()}[{s.idx(vs)}] {op} {s.val(vs)}'
        if t == 6: return f'{v} {op} {s.atom()} {s.c("and","or")} {r.choice(vs)} {s.c("<",">=")} {s.atom()}'
        if t == 7: return f'{v} >= {s.small()} and {v} < {s.atom()} and {s.lst()}[{v}] != 2'
        if t == 8: return f'{v} != 0'
        if t == 9 and len(vs) > 1: return f'{r.choice(vs)}{s.c("",""," + 1"," - 1")} {op} {r.choice(vs)}'
        return f'not ({v} < {s.atom()})'
    def stmts(s, vs, depth, ind, inloop):
        out = []; r = s.r; vs = list(vs)
        for _ in range(r.randint(1, 3)):
            t = r.randrange(15); p = '    ' * ind
            if t < 4: out.append(f'{p}t {s.c("+=","-=","+=")} {s.val(vs)}')
            elif t < 7: out.append(f'{p}{s.lst()}[{s.idx(vs)}] {s.c("=","+=","=")} {s.val(vs)}')
            elif t == 7: out.append(f'{p}bs[{s.idx(vs)}] = {s.cond(vs)}')
            elif t == 8: out.append(f'{p}fl[{s.idx(vs)}] = float({r.choice(vs)}) * 0.5')
            elif t < 11 and depth < 2:
                out.append(f'{p}if {s.cond(vs)} {{'); out += s.stmts(vs, depth + 1, ind + 1, inloop)
                if r.random() < .4: out.append(f'{p}}} else {{'); out += s.stmts(vs, depth + 1, ind + 1, inloop)
                out.append(p + '}')
            elif t == 11:
                s.nv += 1; x = f'x{s.nv}'
                out.append(f'{p}let {x} = {s.idx(vs)}'); vs.append(x)
                out.append(f'{p}t += {s.lst()}[{x}]')
            elif t == 12 and inloop:
                out.append(f'{p}if {s.cond(vs)} {{ {s.c("break","continue") if inloop == 1 else "break"} }}')
            elif t == 13 and s.r.random() < .4:
                out.append(f'{p}p.n = {s.idx(vs)}' if r.random() < .5 else f'{p}gn = {s.idx(vs)}')
            elif t == 14 and s.r.random() < .3:
                x = s.c('g[%s] = a' % s.idx(vs), 'p.xs = b', 'gl = a', 'p.q = P2(b)')
                out.append(p + x)
            else: out.append(f'{p}t += {s.val(vs)}')
        return out
    def call(s, vs, ind):  # a call in some rounds, that may change what the tests before the loop have looked at
        r = s.r; p = '    ' * ind; v = r.choice(vs)
        c = s.c(f'{v} % {s.c(2, 3, 5, 9)} == {s.small()}', f'{s.lst()}[{v}] % {s.c(3, 7)} == {s.small()}', f'{s.lst()}[{v}] == {s.small()}', s.cond(vs))
        w = s.idx(vs) if r.random() < .3 else v
        x = s.c(f'a.append({v})', f'b.append({v})', f'p.xs.append({v})', f'gl.append({v})', f'a.extend([{v}, 1])', f'g.append([{v}, 3, 1, 4, 1])', f't += far({w})', f't += more(a, b, p, {w})', f'more(b, a, p, {v})',
            f'fields(p, {v})', f'lists(g, {v})', f'news(p, {v})', f't += deep(a, b, g, p, {w})', f'print(f"{{t}} {{{v}}}")', f'by_name({s.c("more", "fewer")}, a, b, p, {v})',
            f't += a.count({w})', f'if {w} in b {{ t += 1 }}', f't += len(sorted(b)) + len(a[1:])', f't += len(f"{{{v}}} b".split()) + len("-".join(sl))', f't += int(big({v}) * big(3) % big(7))')
        if r.random() < .15: x = s.c(f't += touch(a, b, g, p, {w})', 'if len(a) > 2 { a.pop() }', f'p.xs = p.xs[1:] + [{v}]', f'less(a, {v})')
        if r.random() < .3: x += s.c('\n', ' ; ').replace(' ; ', '\n') + f'{p}    t += {s.val(vs)}'  # what it reads after the call
        if s.back and r.random() < .3: x = f'i -= touch(a, b, g, p, {v}) + {s.small()}'
        if r.random() < .3:  # a length before the call and one after it
            l = s.c('a', 'a', 'b', 'p.xs', 'gl'); s.z = getattr(s, 'z', 0) + 1; z = f'z{s.z}'
            i = s.c(z, f'{z} - 1', f'len({l}) - {z}', f'len({l}) - 1', f'{z} - len({l})', f'len({l}) - 1 - {v}', f'{z} - 1 - {v}')
            f = [f'{p}if {c} {{'] + ['    ' + y for y in (p + x).split('\n')] + [p + '}'] if r.random() < .5 else [p + x]
            return [f'{p}let {z} = len({l})'] + f + [f'{p}t += {l}[{i}]']
        if r.random() < .3: return [p + x]  # in every round
        return [f'{p}if {c} {{ {x} }}'] if '\n' not in x and r.random() < .7 else [f'{p}if {c} {{', f'{p}    {x}'] + s.stmts(vs, 2, ind + 1, 2) + [p + '}']
    def pair(s, ind, outer):  # two counters that meet, or one that runs to 0: a few statements, all about them
        r = s.r; p = '    ' * ind; s.outer = outer or ['0']; s.row = False
        a0 = s.c('0','0','1','k','-1'); b0 = s.c('n','n - 1','len(a) - 1','len(a)','3','5','m','-2','k'); st = s.c('1','1','1','2')
        out = [f'{p}let i = {a0}', f'{p}let j = {b0}']; vs = [s.c('i','j','j'), s.c('i','j')]
        up = s.c(f'i += 1', 'i += 1', 'i += 2'); dn = s.c('j -= 1', 'j -= 1', f'j -= {st}', 'j += 1')
        c = s.c('i < j', 'i <= j', 'j != 0', 'j != 0', 'j > 0', 'i < n', 'i < len(a)', 'j >= i', 'j > i')
        body = []
        for _ in range(r.randint(1, 3)):
            x = f'{s.lst()}[{s.c("i","j","j","i","j - 1","i + 1","j + 1","i + j","j - i")}]'
            y = s.c(f't += {x}', f't += {x}', f'{x} = {s.c("t","i","j","7")}')
            if r.random() < .5: y = f'if {s.c("j != 0","j != 0","i < j","j > i","j >= 0","i <= j","j > 0","j < len(a)", "i + 1 < j", "i != j")} {{ {y} }}'
            body.append(f'{p}    {y}')
        w = r.random() < .6
        fuel = [f'{p}    fuel -= 1', f'{p}    if fuel == 0 {{ break }}']
        if w: return out + [f'{p}while {c} {{'] + fuel + body + [f'{p}    {up}', f'{p}    {dn}', p + '}']
        return out[1:] + [f'{p}for i in range({s.c("n","m","len(a)","1, n")}) {{'] + fuel + body + [f'{p}    {dn}', p + '}']
    def loop(s, ind, outer):
        if s.r.random() < .2: return s.pair(ind, outer)
        r = s.r; p = '    ' * ind; out = []; vs = ['i'] + outer; s.outer = outer or ['0']
        s.row = False; t = r.randrange(13)
        if r.random() < .3: out.append(f'{p}let row = g[{r.choice(s.outer)}]'); s.row = True
        lo = s.c('0','0','1','k','m','n','2','-1'); hi = s.c('n','n','m','len(a)','len(b)','len(s)','p.n','p.w','gn','n - 1','len(a) - 1','n + 1','len(p.xs)','k * m', 'len(g[0])')
        sec = r.random() < .35; tail = []
        if sec:
            out.append(f'{p}let j = {s.c("0","1","k","n","m","n - 1","len(a) - 1","-1","-2","4","6")}'); vs.append('j')
            tail = [f'{p}    j {s.c("+=","+=","-=")} {s.c("1","1","1","2","3","k","p.w")}']
        fuel = [f'{p}    fuel -= 1', f'{p}    if fuel == 0 {{ break }}']
        step = s.c('1','1','1','2','3','k + 1', 'st')
        if t < 5: head = f'for i in range({s.c(hi, lo + ", " + hi, "0, " + hi)}) {{'; w = 0
        elif t == 5: head = f'for i in range({hi}, {s.c("0","-1","k","1")}, {s.c("-1","-1","-2")}) {{'; w = 0
        elif t == 6: head = f'for i in range({lo}, {hi}, {step}) {{'; w = 0
        elif t < 10:
            out.append(f'{p}let i = {lo}'); w = 1
            c = f'i {s.c("<","<","<=","!=")} {hi}'
            if r.random() < .3: c += f' and {s.cond(vs)}'
            head = f'while {c} {{'; tail = [f'{p}    i += {step}'] + tail
        elif t == 10:
            out.append(f'{p}let i = {hi}'); w = 1
            head = f'while i {s.c(">=",">",">","!=")} {s.c("0","0","0","k","1")}{" and " + s.cond(vs) if r.random() < .3 else ""} {{'; tail = [f'{p}    i -= {s.c("1","1","2","st")}'] + tail
        elif t == 11: head = f'for i, x in enumerate({s.c("a","b","p.xs")}{s.c("", ", 1", ", k")}) {{'; w = 0; vs.append('x')
        else: head = f'for i in {s.c("a","b","p.xs")} {{'; w = 0
        if r.random() < .3: tail.reverse()
        if r.random() < .15: vs.append('t')
        if r.random() < .5: vs = [r.choice(vs[:1] + vs[-1:])]
        body = s.stmts(vs, 0, ind + 1, 2 if (w or sec) else 1)
        # a break in a while loop is fine, a continue would pass the step
        s.back = w and head.startswith('while i <')  # there a call may move the counter back
        if r.random() < .4: body.insert(0 if r.random() < .7 else len(body), '\n'.join(s.call(vs[:1] if r.random() < .5 else vs, ind + 1)))
        front = r.random() < .3 or any('continue' in x for x in body)  # fuel that changes before the call keeps the copy away
        out.append(p + head)
        out += (fuel if front else []) + body + (fuel if not front else []) + tail
        out.append(p + '}')
        return out
    def fn(s, k):
        r = s.r; s.nv = 0
        out = [f'fn f{k}(a: [int], b: [int], g: [[int]], s: str, bs: [bool], fl: [float], p: P, n: int, m: int, k: int, st: int) -> int {{', '    let t = 0', f'    let fuel = {s.c(40, 60, 200)}']
        if r.random() < .5:
            out.append(f'    for h in range({s.c("3","m","len(g)","n")}) {{')
            out += s.loop(2, ['h'])
            if r.random() < .3: out.append('        t += h')
            out.append('        fuel -= 1')
            out += ['        if fuel <= 0 { break }', '    }']
        else: out += s.loop(1, [])
        out += ['    return t', '}', '']
        return out


def program(seed, n):
    """n functions, each a loop, or one in another; main calls each with 16 sets of arguments and prints the result or the error, and all lists."""
    g = G(seed); r = g.r
    o = ['struct P2 {', '    xs: [int]', '}', '', 'struct P {', '    xs: [int]', '    n: int', '    w: int', '    q: P2', '}', '', 'let gl = [3, 1, 4, 1, 5, 9, 2, 6]', 'let gn = 4', 'let sl = ["a", "bc", "a", "", "long text here", "long text herf", "a", "x"]', '']
    o += ['fn far(v: int) -> int {', '    if v == 7 { return int("seven") }', '    return v ^ 5', '}', '']
    o += ['fn touch(a: [int], b: [int], g: [[int]], p: P, v: int) -> int {', '    let w = v % 8', '    if w == 0 { a.append(v) }', '    if w == 1 and len(b) > 1 { b.pop() }', '    if w == 2 { gn = v % 9 }', '    if w == 3 { p.n = v % 11 }',
          '    if w == 4 { p.xs = [v, 1, 2, 3, 4, 5] }', '    if w == 5 and len(g) > 0 { g[0] = [v, v, 2, 1] }', '    if w == 6 { p.q = P2([1, v, 3, 0, 1, 2]) }', '    if w == 7 and len(a) > 3 {', '        a.pop()', '        a.pop()', '    }', '    return w', '}', '']
    o += ['fn more(a: [int], b: [int], p: P, v: int) -> int {', '    if v % 3 == 0 { a.append(v) }', '    if v % 5 == 1 { b.extend([v, 2]) }', '    if v % 4 == 2 { p.xs.append(v % 7) }', '    return v % 6', '}', '']
    o += ['fn fewer(a: [int], b: [int], p: P, v: int) -> int {', '    if len(a) > 1 { a.pop() }', '    if len(b) > 2 and v % 2 == 0 { b.pop() }', '    return v % 6', '}', '']
    o += ['fn by_name(f: fn([int], [int], P, int) -> int, a: [int], b: [int], p: P, v: int) { f(a, b, p, v) }', '']
    o += ['fn fields(p: P, v: int) {', '    if v % 3 == 1 { p.n = v % 11 }', '    if v % 4 == 1 { p.w = v % 3 }', '    if v % 5 == 2 { gn = v % 9 }', '}', '']
    o += ['fn lists(g: [[int]], v: int) {', '    if len(g) > 0 and v % 3 == 1 { g[v % len(g)] = [v, 2] }', '}', '']
    o += ['fn news(p: P, v: int) {', '    if v % 3 == 1 { p.xs = [v, 1, 2] }', '    if v % 4 == 3 { p.q = P2([1, v]) }', '    if v % 5 == 4 { gl = [v, 1] }', '}', '']
    o += ['fn less(a: [int], v: int) { if v % 2 == 1 { a.clear() } }', '']
    o += ['fn deeper(a: [int], b: [int], g: [[int]], p: P, v: int) -> int {', '    if v % 6 == 1 { fields(p, v) }', '    if v % 6 == 2 { news(p, v) }', '    if v % 6 == 3 { lists(g, v) }', '    return more(a, b, p, v)', '}', '']
    o += ['fn deep(a: [int], b: [int], g: [[int]], p: P, v: int) -> int { return if v % 7 == 5 { v } else { deeper(a, b, g, p, v) } }', '']
    for k in range(n): o += g.fn(k)
    o += ['fn show(k: int, t: str, a: [int], b: [int], g: [[int]], bs: [bool], fl: [float], p: P) {', '    print(k, t, a, b, g, bs, fl, p, gl, gn)', '}', '', 'fn run(k: int, c: int) {', '    let v = args_of(c)']
    o += ['    gl = [3, 1, 4, 1, 5, 9, 2, 6]', '    gn = v.gn', '    let r = ""', '    try {', '        r = str(call(k, v))', '    } catch e {', '        r = "error: " + e', '    }',
          '    show(k, r, v.a, v.b, v.g, v.bs, v.fl, v.p)', '}', '']
    o += ['struct V {', '    a: [int]', '    b: [int]', '    g: [[int]]', '    s: str', '    bs: [bool]', '    fl: [float]', '    p: P', '    n: int', '    m: int', '    k: int', '    st: int', '    gn: int', '}', '']
    o += ['fn call(k: int, v: V) -> int {']
    for k in range(n): o.append(f'    if k == {k} {{ return f{k}(v.a, v.b, v.g, v.s, v.bs, v.fl, v.p, v.n, v.m, v.k, v.st) }}')
    o += ['    return 0', '}', '']
    big = [-1, -3, 2**30 - 1, 2**30, 2**30 + 1, 2**31, 2**31 - 1, 2**32, 2**62, 2**63 - 1, -2**62, -2**63 + 1, 2**33 + 1]
    def li(k, lo=0, hi=9): return '[' + ', '.join(str(r.randint(lo, hi)) for _ in range(k)) + ']'
    o += ['fn args_of(c: int) -> V {']
    cases = 16
    for c in range(cases):
        L = r.choice([6, 8, 10, 12, 30, 40]) if c else 60
        la, lb = L, r.choice([L, L, L + 1, max(1, L - 1), 3]); rows = r.choice([1, 3, 5, L]) if c else 12
        w = r.choice([L, 4, L + 1]) if c else 60
        num = lambda: r.choice([0, 1, 2, 3, 4, 5, L - 1, L, L, L + 1, L // 2]) if r.random() < .93 or c < 8 else r.choice(big)
        e = lambda k: li(k) if r.random() < .8 else li(k, 0, L) if r.random() < .8 else li(max(0, k - 1), 0, 5)[:-1] + (', ' if k > 1 else '') + str(r.choice(big)) + ']'
        g_ = '[' + ', '.join(e(w if r.random() < .9 else max(1, w - 1)) for _ in range(rows)) + ']'
        sm = lambda: r.choice([1, 1, 2, 3])
        n_ = r.choice([L, L, L - 1, L // 2]) if r.random() < .7 else num()
        o.append(f'    if c == {c} {{ return V({e(la)}, {e(lb)}, {g_}, "{"".join(r.choice("abcxyz") for _ in range(L))}", [{", ".join(r.choice(["true","false"]) for _ in range(L))}], [{", ".join(str(r.randint(0,99)/4) for _ in range(L))}], P({e(L)}, {num()}, {sm()}, P2({e(L)})), {n_}, {r.choice([1,2,3]) if r.random() < .6 else num()}, {r.choice([0,1,2]) if r.random() < .7 else num()}, {sm() if r.random() < .8 else min(abs(num()), 2**62) + 1 if r.random() < .8 else r.choice([2**30, 2**31, 2**62, 2**63 - 1])}, {num()}) }}')
    o += ['    return args_of(0)', '}', '', 'fn main() {', f'    for k in range({n}) {{', f'        for c in range({cases}) {{', '            run(k, c)', '        }', '    }', '}']
    return '\n'.join(o) + '\n'


def counters(seed, n):
    """n functions with two to four counters of any start and step, and conditions with sums and products of them. Each is called with
    2,058 sets of small arguments; main prints a number that all results and lists have a part in."""
    R = random.Random(seed * 104729)
    ch = lambda *x: R.choice(x)
    p = lambda x: R.random() < x

    def fn(k):
        o = [f'fn f{k}(a: [int], n: int, x: int, y: int) -> int {{', '    let t = 0']
        nc = ch(2, 2, 3, 3, 4); cs = ['c', 'd', 'e', 'h'][:nc]; R.shuffle(cs); tail = []
        st = lambda: ch('0', '0', '0', '1', '1', '2', 'x', 'y', 'n', 'len(a) - 1', '-1', '-2', '-5', '-9', '-20', '7', '15', 'x + 1')
        by = lambda: ch('+= 1', '+= 1', '+= 1', '+= 5', '+= 2', '+= 3', '+= 2', '+= 3', '-= 1', '-= 1', '-= 1', '-= 2', '+= x', '-= x', '+= y', '-= y')
        form = R.randrange(6); vs = list(cs); fuel = ch(12, 25, 40)
        for c in cs: o.append(f'    let {c} = {st()}'); tail.append(f'        {c} {by()}')
        R.shuffle(tail)
        if form < 3:
            lo, hi = ch('0', '0', '1', 'x', '-3', '-9', '-20'), ch('n', 'n', 'len(a)', '0', '10', 'x', 'y')
            if form == 2: lo, hi = f'{hi}', f'{lo}, {ch("-1", "-1", "-2")}'
            o.append(f'    for i in range({lo}, {hi}{ch("", "", ", 2", ", x", ", y") if form < 2 else ""}) {{'); vs.append('i')
        else:
            v = ch(*cs); o.append(f'    while {v} {ch("<", "<=", "!=", ">", ">=", "!=")} {ch("n", "len(a)", "0", "0", "x", "10")} {{')
        o += [f'        if t > 100000000 {{ break }}'] if p(.3) else []
        o += ['        fuel -= 1', '        if fuel <= 0 { break }']; o.insert(2, f'    let fuel = {fuel}')
        def term():
            v = ch(*vs); t = R.randrange(9)
            if t < 3: return v
            if t < 6: return f'{v} * {ch(*vs)}'
            if t == 6: return f'{v} * {ch("x", "y", "n", "2", "3")}'
            if t == 7: return ch('n', 'x', 'y', 'len(a)', '1', '2', '10')
            return f'{ch("x", "y", "2")} * {ch(*vs)}'
        def sm(m):
            s = term()
            for _ in range(R.randrange(m)): s += f' {ch("+", "-")} {term()}'
            return s
        def access(v):
            ix = v if p(.5) else ch(v, v, v, f'{v} + 1', f'{v} - 1', f'{v} + {ch(*vs)}', f'{v} - {ch(*vs)}', f'len(a) - 1 - {v}', f'{v} * 2', sm(2))
            return ch(f't = t * 3 + a[{ix}]', f'a[{ix}] += 1', f't += a[{ix}] * {ch(*vs)}', f'a[{ix}] = {ch(*vs)}')
        for _ in range(ch(1, 1, 2)):
            v = ch(*vs); lim = ch('n', 'len(a)', 'len(a)', 'x', 'y', '10', '0')
            b = ch(f'{v} + {sm(2)} {ch("<", "<=")} {lim}', f'{v} - {sm(2)} {ch("<", "<=")} {lim}', f'{sm(3)} {ch("<", "<=", ">", ">=")} {sm(1)}', f'{v} {ch("<", "<=")} {lim} - {sm(2)}', f'{v} < {lim}', f'{v} {ch(">", ">=")} {sm(2)}')
            if p(.6):
                q = lambda: ch(f'{ch(*vs)} * {ch(*vs)}', f'{ch(*vs)} * {ch(*vs)}', f'{ch(*vs)} * {ch(*vs)}', f'{ch("x", "y", "2", "n")} * {ch(*vs)}', ch(*vs), ch('x', 'y', '3'))
                b = f'{v} {ch("+", "-")} {q()}' + (f' {ch("+", "-")} {q()}' if p(.4) else '') + f' {ch("<", "<=", "<", "<=", ">", ">=")} {lim}'
            c = [b]
            if p(.5): c.append(ch(f'{v} >= 0', f'{v} >= 0', f'{v} > {ch(*vs)}', f'{sm(2)} >= 0', f'{v} != 0', f'{v} < len(a)'))
            if p(.3): R.shuffle(c)
            j = ch(' and ', ' and ', ' and ', ' or ')
            w = j.join(c)
            if p(.15): w = f'not ({w})'
            o.append(f'        if {w} {{ {access(v)} }}' + (f' else {{ {access(v)} }}' if p(.15) else ''))
        if p(.3): o.append('        t = t ^ (' + sm(3) + ')')
        return o + tail + ['    }', '    return t' + ''.join(f' ^ {c}' for c in cs), '}', '']

    o = []
    for k in range(n): o += fn(k)
    o += ['fn call(k: int, a: [int], n: int, x: int, y: int) -> int {'] + [f'    if k == {k} {{ return f{k}(a, n, x, y) }}' for k in range(n)] + ['    return 0', '}', '']
    o += ['fn main() {', f'    for k in range({n}) {{', '''        let h = 7
        let errors = 0
        for n in [0, 1, 3, 9, 20, 60, -4] {
            for x in [0, 1, 2, 3, 7, 25, -3] {
                for y in [0, 1, 2, 5, 11, -1] {
                    for l in [0, 1, 4, 10, 21, 45, 130] {
                        let a = [i * 2 + 1 for i in range(l)]
                        let r = ""
                        try { r = str(call(k, a, n, x, y)) } catch e {
                            r = e
                            errors += 1
                        }
                        for c in [ord(q) for q in r] { h = (h * 31 + c) % 1000000007 }
                        for c in a { h = (h * 37 + c % 1009) % 1000000007 }
                    }
                }
            }
        }
        print(k, h, errors)
        print("")
    }
}''']
    return '\n'.join(o) + '\n'


def run(cmd, seconds=60, **env):
    try: r = subprocess.run(cmd, capture_output=True, stdin=subprocess.DEVNULL, env={**os.environ, **env}, timeout=seconds)
    except subprocess.TimeoutExpired: return -1, b"", b"not at its end after %d s" % seconds
    return r.returncode, r.stdout, r.stderr


def result(zepto, src, mode):
    """What src prints when zepto has built it with ZEPTO_LOOPS=mode."""
    exe = f"{src[:-6]}-{os.path.basename(zepto)}-{mode or 'on'}"
    lib = os.path.join(os.path.dirname(os.path.dirname(os.path.realpath(zepto))), "lib", "zepto")
    to = os.environ.get("ZEPTO_TARGET")  # the command `zepto` builds for this machine only, its compiler for others too
    release = ["--release"] if mode == "release" else []
    r = run([f"{lib}/zc", "build", src, "-o", exe, "--rt", f"{lib}/rt_{to.split('/')[1]}.elf"] if to else [zepto, "build", *release, src, "-o", exe], 300, ZEPTO_LOOPS="" if release else mode)
    if r[0]: return "not built", r[2][:300]
    r = run([exe])
    os.remove(exe)
    return r


def differs(a, b):
    """Empty if a and b are the same, else the first line that is not."""
    if a == b: return ""
    if b[0] != 0: return f"{b[0]}: {b[-1][:200].decode(errors='replace')}"
    return next((f"{x[:100].decode()} | {y[:100].decode()}" for x, y in zip(a[1].split(b"\n"), b[1].split(b"\n")) if x != y), "the length")


def fuzz(tmp, tests, first, seconds, fixed=(), most=0):
    """tests: (compiler, mode); fixed: programs that come before the random ones; most: ends when so many are found. Returns which were found, and with what; the first of tests[0]'s own differences ends the run."""
    end, found, seen = time.time() + seconds, {}, [0, 0, 0]
    right = tests[0][0]

    def one(seed):
        if time.time() > end or len(found) == (most or len(tests)): return
        src = os.path.join(tmp, f"p{seed}.zepto" if isinstance(seed, int) else os.path.basename(seed))
        open(src, "w").write(some(seed) if isinstance(seed, int) else open(seed).read())
        want = result(right, src, "0")
        if want[0] != 0:
            found["the program itself"] = f"seed {seed}: {want[0]} {want[-1][:300]}"
            return
        for t in tests:
            if t in found: continue
            d = differs(want, result(*((t[0], src, t[1]))))
            if d: found[t] = f"seed {seed}: {d}"
        seen[0] += 1; seen[1] += want[1].count(b"\n"); seen[2] += want[1].count(b"error:")
        os.remove(src)

    with ThreadPoolExecutor(int(os.environ.get("JOBS", "2"))) as ex:
        for _ in ex.map(one, [*fixed, *range(first, first + int(seconds * 20))]): pass
    print(f"{seen[0]} programs, {seen[1]} lines of output, {seen[2]} of them with an error")
    return found


# (text of loops.zepto, the mistake in its place). Not here, because no program shows it: the test in `instruction` whether a sum
# without a check fits in 64 bits; compiler/ir makes no such sums of numbers that a program can choose.
PLANTED = [
    ("if ends and len(b.t) == 0 and", "if len(b.t) == 0 and"),
    (" and self.not_negative(v.start) }", " }"),
    ("if upper and room != none { room = lp_add(room!, lp_const(1), -1) }", ""),
    ("self.test(2, r, self.put_sum(p.limit))", "self.test(3, r, self.put_sum(p.limit))"),
    ("self.stored_globals.add(i.imm)", "self.stored_globals.add(-1)"),
    ("{ self.stores_pointers = true }", "{}"),
    ("self.stored.add(i.imm)", "self.stored.add(-1)"),
    ("let sign = self.sign(step!)\n", "let sign = if self.sign(step!) == 2 { 1 } else { self.sign(step!) }\n            step = LpSum(step!.t, set())\n"),
    ("if self.size(s, facts) < 9e18 and len((self.rests_on(s.deps) | self.size_rests(s, facts)) - self.need) == 0", "if self.size(s, facts) < 9e18"),
    ("if v.up != upper { out.append(v.start) }", "out.append(v.start)"),
    ("let n = if w.up { lp_add(d, w.start, -1) }", "let n = if w.up { lp_add(lp_add(d, w.start, -1)!, lp_const(1), -1) }"),
    ("if sign != (if v.up { -1 } else { 1 }) { return none }", ""),
    ("here = here & e.facts", "here = here | e.facts"),
    ("return if len(self.counters_in(s)) > 0 { 2 } else { lp_sign(s) }", "return lp_sign(s)"),
    ("for x in self.ivs[k].start.deps | self.ivs[k].step.deps {", "for x in self.ivs[k].step.deps {"),
    ("len((self.rests_on(s.deps) | self.size_rests(s, facts)) - self.need) == 0", "len(self.rests_on(s.deps) - self.need) == 0"),
    ("big_[v.atom + 1] = max(m, least)", "big_[v.atom + 1] = least"),
    ("p.deps = p.deps | x.deps\n                    sure = true", "sure = true"),
    # loops with calls
    ("if self.grows and i.op == \"call\" and (i.sym in lp_grows or i.sym in self.effects) { self.new_era() }", ""),
    ("i.sym in lp_grows or i.sym in self.effects) { self.new_era() }", "i.sym in lp_grows) { self.new_era() }"),
    ("if any([self.era_out.get(e.src, 1) != self.era for e in edges]) { self.new_era() }", ""),
    ("for e in sorted(eras)[::-1] {", "for e in sorted(eras) {"),
    ("                if c < 0 { return none }\n            }\n            if c > 0 {", "            }\n            if c > 0 {"),
    ("if self.grows { self.atom(\"later\", n, self.era) } else { self.atom(\"len\", n, 0) }", "self.atom(\"len\", n, 0)"),
    ("                    if self.atoms[d].kind == \"later\" { continue }".replace("        ", "", 1), ""),
    ("                    if idx != none and any([self.atoms[a].kind == \"later\" for a in idx.deps]) { return LpNone }\n", ""),
    ("self.places[n].reg >= 0 and not self.calls {", "self.places[n].reg >= 0 {"),
    ("self.grows = self.grows or e.grows", ""),
    ("self.stores_pointers = self.stores_pointers or e.pointers", ""),
    ("self.stored = self.stored | e.fields", ""),
    ("self.stored_globals = self.stored_globals | e.globals", ""),
    ("if e == none or e.bad or e.only { return false }", "if e == none or e.only { return false }"),
    ("let lp_grows = {\"list_push\", \"list_extend\"}", "let lp_grows = {\"list_push\", \"list_extend\", \"list_pop\"}"),
    ("let lp_grows = {\"list_push\", \"list_extend\"}", "let lp_grows = {\"list_push\", \"list_extend\", \"list_clear\"}"),
    ("                        e.grows = true\n                    } elif", "                    } elif"),
    ("                } elif i.op == \"callr\" {\n                    e.bad = true\n", ""),
    ("if i.size == 8 and i.a not in flat { e.pointers = true }", ""),
    ("e.fields.add(i.imm)", "e.globals.add(i.imm)"),
    ("i.op == \"load\" and i.hdr and not self.calls and len(s.deps) == 1", "i.op == \"load\" and i.hdr and len(s.deps) == 1"),
    ("e.globals.add(i.imm)\n                } elif i.op == \"store\"", "e.grows = true\n                } elif i.op == \"store\""),
    ("            x.bad = e.bad\n", ""),
    ("x.grows = x.grows or e.grows", ""),
    ("x.pointers = x.pointers or e.pointers", ""),
    ("x.fields = x.fields | e.fields", ""),
    ("x.globals = x.globals | e.globals", ""),
    ("!= was { todo.append(c) }", "!= was { }"),
]


def planted(zepto, tmp):
    """The compiler with each mistake, in a copy of the package that has only what `zepto build` needs."""
    right = open(os.path.join(root, "compiler/ir", "loops.zepto")).read()
    package = os.path.dirname(os.path.dirname(os.path.realpath(zepto)))
    src = os.path.join(tmp, "src")
    subprocess.run(["sh", os.path.join(root, "compiler/ir", "build.sh")], cwd=root, check=True)
    shutil.copytree(os.path.join(root, "build", "zc-src"), src)
    for a, _ in PLANTED:
        if right.count(a) != 1: sys.exit(f"loops.zepto has this {right.count(a)} times, PLANTED is out of date: {a}")

    def build(k):
        own = shutil.copytree(src, os.path.join(tmp, f"src{k}"))
        open(os.path.join(own, "compiler/ir", "loops.zepto"), "w").write(right.replace(*PLANTED[k]))
        copy = os.path.join(tmp, f"pk{k}")
        shutil.copytree(package, copy, symlinks=True)
        zc = os.path.join(copy, "lib", "zepto", "zc")
        os.remove(zc)
        r = run([zepto, "build", own, "-o", zc])
        if r[0]: return f"planted {k} is not built: {r[2][:300]}"
        z = os.path.join(copy, "bin", f"zepto{k}")
        shutil.copy2(os.path.join(copy, "bin", "zepto"), z)
        return (z, "check")

    with ThreadPoolExecutor(int(os.environ.get("JOBS", "2"))) as ex: built = list(ex.map(build, range(len(PLANTED))))
    bad = [x for x in built if isinstance(x, str)]
    if bad: sys.exit("\n".join(bad))
    tests = [(zepto, "check")] + built
    fixed = [os.path.join(root, "tests", f) for f in ("fast_loops.zepto", "fast_loop_sizes.zepto", "fast_loop_calls.zepto", "fast_loop_grow.zepto")]
    found = fuzz(tmp, tests, 1, float(os.environ.get("SECONDS_PLANTED", "300")), fixed, len(PLANTED))
    missed = [k for k in range(len(PLANTED)) if tests[k + 1] not in found]
    for k in missed: print(f"not found: {PLANTED[k]}")
    wrong = {k: v for k, v in found.items() if k not in tests[1:]}
    if wrong: print(wrong)
    print(f"{len(PLANTED) - len(missed)} of {len(PLANTED)} mistakes found")
    return not missed and not wrong


def main():
    a = sys.argv[1:]
    if len(a) == 2 and a[0] == "program": return print(some(int(a[1])), end="")
    if not a or not os.path.isfile(a[0]): sys.exit(__doc__)
    zepto = os.path.abspath(a[0])
    with tempfile.TemporaryDirectory(prefix="loops-") as tmp:
        if a[1:] == ["planted"]: ok = planted(zepto, tmp)
        else:
            found = fuzz(tmp, [(zepto, "calls"), (zepto, "check")] + [(zepto, "release")] * (os.environ.get("RELEASE") == "1"), int(a[1]) if len(a) > 1 else 1, float(a[2]) if len(a) > 2 else 50)
            for k, v in found.items(): print(f"ZEPTO_LOOPS={k[1] or 'not set'}: {v}" if isinstance(k, tuple) else f"{k}: {v}")
            ok = not found
    print("LOOPS OK" if ok else "LOOPS FAILED")
    sys.exit(0 if ok else 1)


main()
