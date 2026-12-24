#!/usr/bin/env python3
"""Do the tests notice a value that escapes in a way compiler/ir/escape.zepto did not see? Plants mistakes in a copy of the
compiler, one at a time, and expects that tests/native/escape.zepto, escape_lists.zepto or escape_split.zepto prints something else with each, and says whether
RANDOM (default 0) random programs of escrand.py would have noticed too.
usage: escplant.py ZC [NAME...]      ZC builds the compilers (its runtime: ZEPTO_RT). Exit status 1 if a mistake is not found.
STRESS_RT=RT.elf (made by stress.py): the programs also run with it, and a collection at every 7th allocation."""
import os, re, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
here = os.path.dirname(os.path.abspath(__file__)); root = os.path.dirname(os.path.dirname(here))
RANDOM = os.environ.get('RANDOM', '')
PLANTS = {
    'a list keeps nothing': [('list_push -.k', 'list_push -..')],
    'list_insert keeps nothing': [('list_insert -..k', 'list_insert -...')],
    'a list or a map that is kept has a place': [('or l.what == ESC_INSIDE or s.kinds[o] >= ESC_LIST {', 'or l.what == ESC_INSIDE {')],
    'a function that is called keeps no list': [('} elif fns[g].kept[j] {', '} elif false {')],
    'a list that is kept before an error may have a place': [('} elif fns[g].kept[j] {', '} elif fns[g].keeps[j] > 0.0 {')],
    'closures and boxes keep nothing': [('elif sign == "k" or sign == "]" {', 'elif false {')],
    'a list is given back at once': [('if not was[x] and (count[p] > 0', 'if (count[p] > 0')],
    'a list is given back on one way only': [('if x and filled[b][p] and not first[y][p] and', 'if x and filled[b][p] and')],
    'a place holds something before the first list': [('if ends.blank[p] {', 'if false {')],
    'a list on one way is a list on every way': [('if sure[y][p] and not x and', 'if false and not x and')],
    'a text is emptied while an array has it': [('if esc_has(s, r, o) and not (p in holds[r])', 'if s.pts[r * s.words] & 1 == 0 and esc_has(s, r, o) and not (p in holds[r])')],
    'a number in the place of a piece is forgotten': [('if s.place[o] != 1 or not (s.slot[o] in slots) { continue }', 'if s.place[o] != 1 or not (s.slot[o] in slots) or s.ins[s.at[o]].sym == "showInt" { continue }')],
    'a map keeps no value': [('map_set -..k', 'map_set -...')],
    'pieces of a text are copies': [('str_split S. | str_split_ S.. |', 'str_split -. | str_split_ -.. |')],
    'a list that moves into a struct is not kept': [('list_put -.k', 'list_put -..')],
    'an empty map is marked as an empty list': [('imm=if list { 8 } else { 24 }', 'imm=8')],
    'str_upper never gives its argument': [('str_upper ->', 'str_upper -.')],
    'a field or an element keeps nothing': [('if not only { leak(', 'if false { leak(')],
    'a global keeps nothing': [('leak(k, -1, i.a, if esc_array(s, i.a) { ESC_INSIDE } else { ESC_KEPT }, q)', 'continue')],
    'an earlier value is never needed': [('if len(old) > 0 {', 'if false {')],
    'places are shared without looking': [('all([apart(o, p) for p in users[j]])', 'true')],
    'an argument may lie where the result goes': [('or s.callee[k] >= 0 and any([esc_has(s, r, o) for r in i.args])', 'or false')],
    'functions that catch errors have places': [('or s.dead[k] or s.f.noregs or', 'or s.dead[k] or'), ('and not (s.f.name in taken) and not s.f.noregs\n', 'and not (s.f.name in taken)\n')],
    'a returned value stays in the frame': [('let mine = 0\n', 'let mine = 0\n                    if true { continue }\n')],
    'two values for the place of the caller': [('direct.remove(o)', 'break')],
    'a parameter is never the result': [('esc_takes(fns[g], j) and fns[g].back[j]', 'false')],
    'an element of a split is nothing': [('v |= (a & splits[x] & ~ESC_HEADS) << 1', 'v |= 0')],
    'a join never gives an element': [('str_join -.*', 'str_join -..')],
    'a function that gets a split keeps no piece': [('            for r in i.args { drop(r, false) }\n            if c == ESC_CALLR {', '            if c == ESC_CALLR {')],
    'a split without a place keeps nothing': [('        s.lost.append(s.at[o])\n', '')],
    'a piece needs no place': [('{ alive[o] = alive[o - 1] }', '{ alive[o] = [] }'), ('            if s.kinds[o] == ESC_SPLIT { s.slot[o + 1] = at }\n', '')],
    'the place of a split is shared while a piece is read': [('clash[o][x] |= clash[o][x] >> 2 & m', 'clash[o][x] |= 0')],
    'a split is given back while a piece is read': [('        let p = slots.index(s.slot[o])\n', '        if s.pieces[o] { continue }\n        let p = slots.index(s.slot[o])\n')],
    'a callee does not know of the frame': [('let v = fns[g].may[j] | esc_framed(s, r)', 'let v = 0')],
}
def one(j):
    name, edits, dir, zc = j; d = f'{dir}/{abs(hash(name))}'; shutil.copytree(f'{dir}/src', d); f = d + '/compiler/ir/escape.zepto'; s = open(f).read()
    for a, b in edits:
        if s.count(a) != 1: return name, f'does not fit: {a!r} is there {s.count(a)} times'
        s = s.replace(a, b)
    open(f, 'w').write(s)
    # The compiler itself is built without the step, so that only the programs suffer.
    q = subprocess.run([zc, 'build', d, '-o', d + '/zc'], capture_output=True, text=True, env={**os.environ, 'ZEPTO_ESCAPE': '0'})
    if q.returncode: return name, 'not built: ' + (q.stdout + q.stderr)[-300:]
    what = 'NOT FOUND'
    rts = [({}, '')] + ([({'ZEPTO_RT': os.environ['STRESS_RT'], 'STRESS': '7'}, ' under stress')] if os.environ.get('STRESS_RT') else [])
    for more, how, program in [(m, h, p) for m, h in rts for p in ('escape', 'escape_lists', 'escape_split')]:
        got = []
        for mode in ('0', '1', 'check'):
            env = {**os.environ, 'ZEPTO_ESCAPE': mode, **more}; q = subprocess.run([d + '/zc', 'build', f'{root}/tests/native/{program}.zepto', '-o', d + '/esc'], capture_output=True, env=env)
            try:
                if q.returncode == 0: q = subprocess.run([d + '/esc'], capture_output=True, timeout=60, env=env); got.append((q.returncode, q.stdout, q.stderr))
                else: got.append('not built')
            except subprocess.TimeoutExpired: got.append('slow')
        if got[0] != got[1] or got[0] != got[2]: what = 'found' + (' (checked only)' if got[0] == got[1] else '') + {'escape': '', 'escape_lists': ' by the lists', 'escape_split': ' by the splits'}[program] + how; break
    if RANDOM:
        q = subprocess.run([sys.executable, f'{here}/escrand.py', d + '/zc', RANDOM, 'plant'], capture_output=True, text=True, env={**os.environ, 'JOBS': '1', 'STOP': '1'})
        what += ', random: ' + ('found' if 'DIFFERS' in q.stdout else 'not found, ' + q.stdout.strip()[-60:])
    shutil.rmtree(d)
    return name, what
if __name__ == '__main__':
    if len(sys.argv) < 2: sys.exit(__doc__)
    names = sys.argv[2:] or list(PLANTS)
    with tempfile.TemporaryDirectory() as dir, ThreadPoolExecutor(int(os.environ.get('JOBS', '3'))) as ex:
        subprocess.run(['sh', 'compiler/ir/build.sh', 'build/escplant-src'], cwd=root, check=True, env={**os.environ, 'ZEPTO': ''}); shutil.move(root + '/build/escplant-src', dir + '/src'); bad = 0
        for name, what in ex.map(one, [(n, PLANTS[n], dir, os.path.abspath(sys.argv[1])) for n in names]): print(f'{name}: {what}', flush=True); bad += not what.startswith('found')
    print('all found' if not bad else f'{bad} NOT FOUND'); sys.exit(bad > 0)
