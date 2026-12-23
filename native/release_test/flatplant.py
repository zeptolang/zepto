#!/usr/bin/env python3
"""Do the tests notice a list whose elements lie side by side although the program can tell? Plants mistakes in a copy of the compiler, one at
a time (selfgen/flat.zepto and what it asks owned.zepto), and expects that tests/native/flat.zepto, flat_reader.zepto or flat_memory.zepto prints something else
with each, or that flatcases.py's table is broken. PROGRAMS=N: says whether N random programs of flatrand.py would have noticed, too.
usage: flatplant.py ZC [NAME...]      ZC builds the compilers (its runtime: ZEPTO_RT). Exit status 1 if a mistake is not found."""
import os, re, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
here = os.path.dirname(os.path.abspath(__file__)); root = os.path.dirname(os.path.dirname(here)); sys.path.insert(0, here)
import flatcases
PROGRAMS = os.environ.get('PROGRAMS', '')
F, O = 'flat', 'owned'
PLANTS = {
    'append moves nothing': [(F, 'if i.sym == "list_push" { "put" } else { "call" }, n, true)', 'if i.sym == "list_push" { "put" } else { "call" }, n, i.sym != "list_push")')],
    'only append moves something': [(F, 'if i.sym == "list_push" { "put" } else { "call" }, n, true)', 'if i.sym == "list_push" { "put" } else { "call" }, n, i.sym == "list_push")')],
    'a store moves nothing': [(F, 'FlatSite(tid, "store", n, not z.fills[data])', 'FlatSite(tid, "store", n, false)')],
    'every store fills a new list': [(F, '    return made\n}\n\n# flat_from is', '    return true\n}\n\n# flat_from is'), (F, '{ made = true } elif i.op != "add" { return false }', '{ made = true }')],
    'a function that is called moves nothing': [(F, 'if q != none { q.moves } else { 0 }', '0')],
    'only the function itself, not what it calls': [(F, 'let new = f.moves | bits |', 'let new = f.moves |')],
    'a function value moves nothing': [(F, 'at[n] = any_', 'at[n] = 0')],
    'a function that calls a function value moves nothing': [(F, 'callers.extend(list(o.wild))', '')],
    'an element is never read later': [(F, 'if later == none or own_after(later, n) != 0 {', 'if false {')],
    'an element comes from the same round of the loop': [(F, '} elif r not in written {', '} elif false {')],
    'nothing moves within a block': [(F, 'and flat_after(takes, span.0, span.1) >= span.1 and', 'and')],
    'what is read last does not count': [(F, 'and flat_after(takes, span.0, span.1) >= span.1 and', 'and flat_after(takes, span.0, span.1) + 1 >= span.1 and')],
    'a parameter is no element': [(F, '        flat_give(z, to, z.o.m.funcs[to].params[j], FLAT_ELEM, tid, 0)\n', '')],
    'a parameter is not live before its first use': [(O, 'if k < 0 { return l.live[0] }', 'if k < 0 { return 0 }')],
    'a result is no element': [(F, 'if to != -1 { flat_give(z, x.0, to, FLAT_ELEM, tid, x.1) }', '')],
    'what was taken out always goes to registers': [(F, 'if flat_apart(z, k, c, t, tid) {', 'if true {')],
    'what was taken out may be written to in registers': [(F, 'if i.op != "load" or i.b != -1', 'if i.op == "load" and i.b != -1')],
    'what was taken out may be something else before': [(F, 'if z.fns[k].pops.get(n) != tid { return false }', '')],
    'two variables share what was taken out': [(F, 'c.words[(r, code)] = new', 'for q in range(len(c.s.up)) { if own_root(c.s, q) == own_root(c.s, r) { c.words[(q, code)] = new } }')],
    'what was taken out stays in the frame': [(F, 'if self.t.kind == 0 { self.fill(a, [self.number(0)] * self.t.words) }', '')],
    'an element is never needed longer than its list': [(F, '        flat_kept(z, k)\n', '')],
    'only a list that was made in the function': [(F, 'if x in given { out.append((x, false)) }', '')],
    'only a list that was given to the function': [(F, 'if made { out.append((x, true)) }', '')],
    'a function never comes back to itself': [(F, 'return (if i.op == "callr" { -1 } else { o.known[i.sym] }) in from_', 'return false')],
    'the list is always needed as long as the element': [(F, 'if x != c and l != none and (n in l.reads or i.op != "ret" and own_after(l, n) != 0) { continue }', 'if x != c { continue }')],
    'a field, a list or a function value keeps nothing': [(F, '        if flat_role(z, x.0, own_fn(o, x.0).ins[x.1].a, FLAT_DATA) != x.2 { flat_refuse(z, x.2, x.3, x.0, x.1) }', '        if false { return }')],
    'a global variable keeps nothing': [(F, 'if i.op == "storeg" { "a global variable keeps an element" }', 'if i.op == "storeg" { "" }')],
    'a function value may get an element': [(F, 'return "a function value gets an element"', 'return ""')],
    'a function value may give one back': [(F, 'if z.o.m.funcs[k].name in z.o.valued { return "a function value gives an element back" }', '')],
    'the runtime keeps nothing': [(F, 'return f"{i.sym} keeps an element"', 'return ""')],
    'every pair or struct may be copied': [(F, 'let t = z.fl.types[x.2]\n        if z.live >> x.2 & 1 == 0 or t.pair { continue }', 'let t = z.fl.types[x.2]\n        if z.live >> x.2 & 1 == 0 or not t.list { continue }')],
    'every list may be copied': [(F, 'let t = z.fl.types[x.2]\n        if z.live >> x.2 & 1 == 0 or t.pair { continue }', 'let t = z.fl.types[x.2]\n        if z.live >> x.2 & 1 == 0 or t.pair or t.list { continue }')],
    'new, but perhaps used again': [(F, 'if not o.facts[x.0].holds or o.facts[x.0].again {', 'if not o.facts[x.0].holds and false {')],
    'a copy of the list copies structs': [(F, 'if i.sym in z.pairs_only and not z.fl.types[tid].pair {', 'if false {')],
    'what the runtime makes lies side by side': [(F, 'if n >= 0 { flat_no(g.flats, n, "the runtime makes values of this type", "") }', '')],
    'items() and zip() make such lists': [(F, '''return if (z.rules.get(i.sym) ?? "-")[0] == "-" { f"{i.sym} makes such a list" } else { "" }''', 'return ""')],
    'the runtime knows every such list': [(F, 'if sign == "." { return f"{i.sym} gets such a list" }', 'if sign == "." { return "" }')],
    'a block that is read later is not made': [(F, '''            fills[i.imm // 8] = q
        } else {
            return none
        }''', '''            fills[i.imm // 8] = q
        }''')],
    'a word may change before it is stored': [(F, 'if r == v or flat_after(flat_writes(s, r), q, n) < n { return none }', 'if r == v { return none }')],
    'the words are read after there is room': [(F, '    let words = if e.t.list { [] } else { e.words(v) }\n    let to = e.reg()\n', '    let to = e.reg()\n'),
        (F, '        e.fill(to, words)\n    } elif empty', '        e.fill(to, e.words(v))\n    } elif empty')],
}


def one(j):
    name, edits, dir, zc = j; d = f'{dir}/{abs(hash(name))}'; shutil.copytree(f'{dir}/src', d)
    for f, a, b in edits:
        p = f'{d}/selfgen/{f}.zepto'; s = open(p).read()
        if s.count(a) != 1: return name, f'does not fit: {a!r} is there {s.count(a)} times'
        open(p, 'w').write(s.replace(a, b))
    # The compiler itself is built without the step, so that only the programs suffer.
    q = subprocess.run([zc, 'build', d, '-o', d + '/zc'], capture_output=True, text=True, env={**os.environ, 'ZEPTO_FLAT': '0'})
    if q.returncode: return name, 'not built: ' + (q.stdout + q.stderr)[-300:]
    found = []
    for program in flatcases.PROGRAMS:
        path = f'{root}/tests/native/{program}.zepto'; first = None
        for mode in ('0', 'all 0', 'all 40', 'all 80', 'all 120', 'all 160', 'check 0', 'check 40', 'check 80', 'check 120', 'check 160'):
            q = subprocess.run([d + '/zc', 'build', path, '-o', d + '/p'], capture_output=True, text=True, env={**os.environ, 'ZEPTO_FLAT': mode})
            if q.returncode: got = 'not built'
            else:
                try: q = subprocess.run([d + '/p'], capture_output=True, timeout=60, env=flatcases.memory(program, mode)); got = q.returncode, q.stdout
                except subprocess.TimeoutExpired: got = 'slow'
            if first is None: first = got
            elif got != first: found.append(f'{program} with {mode.split()[0]}'); break
        q = subprocess.run([sys.executable, here + '/flatcases.py', '--say', d + '/zc', program], capture_output=True, text=True)
        if q.returncode: found.append(f'{program}, the table: {len(q.stdout.splitlines())}')
    what = 'found by ' + '; '.join(found) if found else 'NOT FOUND'
    if PROGRAMS:
        q = subprocess.run([sys.executable, f'{here}/flatrand.py', d + '/zc', PROGRAMS, 'plant'], capture_output=True, text=True, env={**os.environ, 'JOBS': '1', 'STOP': '1'})
        what += '; random: ' + ('found' if 'DIFFERS' in q.stdout else 'not found, ' + q.stdout.strip()[-60:])
    shutil.rmtree(d)
    return name, what


if __name__ == '__main__':
    if len(sys.argv) < 2: sys.exit(__doc__)
    names = sys.argv[2:] or list(PLANTS)
    with tempfile.TemporaryDirectory() as dir, ThreadPoolExecutor(int(os.environ.get('JOBS', '3'))) as ex:
        subprocess.run(['sh', 'selfgen/build.sh', 'build/flatplant-src'], cwd=root, check=True, env={**os.environ, 'ZEPTO': ''}); shutil.move(root + '/build/flatplant-src', dir + '/src'); bad = 0
        for name, what in ex.map(one, [(n, PLANTS[n], dir, os.path.abspath(sys.argv[1])) for n in names]): print(f'{name}: {what}', flush=True); bad += not what.startswith('found')
    print('all found' if not bad else f'{bad} NOT FOUND'); sys.exit(bad > 0)
