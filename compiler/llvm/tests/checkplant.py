#!/usr/bin/env python3
"""Does the check mode of a release (compiler/llvm/llcheck.zepto) notice wrong code? Plants mistakes in a copy of the compiler, one
at a time, builds checkplant.zepto with each in the check mode and expects what stands beside the plant: "proof", the
build says that a place is not proved, or "run", the program stops with status 99. Without a plant neither may happen.
usage: RT=DIR checkplant.py ZC [NAME...]        (Mac; RT as for native/release_test/ll.sh)      exit 1 if anything differs"""
import os, shutil, subprocess, sys, tempfile

here = os.path.dirname(os.path.abspath(__file__))
root = os.path.dirname(os.path.dirname(os.path.dirname(here)))
NAMED = root + '/tests/native/no_overlap.zepto'
PLANTS = {
    'nothing': ('', []),
    'a call leaves the headers as they are': ('proof', [('compiler/native/opt.zepto', 'if is_call(ins.op) {\n            avail.clear()', 'if ins.op == "callr" {\n            avail.clear()')]),
    'list_push changes only the list it gets': ('proof', [('compiler/native/opt.zepto', '        if is_call(ins.op) {\n            avail.clear()',
        '        if ins.op == "call" and ins.sym == "list_push" {\n            for k in [k for k, v in avail.items() if k.0 == canon(ins.args[0])] { avail.pop(k) }\n        } elif is_call(ins.op) {\n            avail.clear()')]),
    'a catch reads the list where it was before the try': ('proof', [
        ('compiler/ir/gen.zepto', '    fn hdr(self, base: int, off: int) -> int {\n',
         '    fn hdr(self, base: int, off: int) -> int {\n        let key = (self.f.name, base, off)\n'
         '        if len(plant_catch) > 0 and key in plant_hdr { return plant_hdr[key] }\n'
         '        if len(plant_catch) == 0 { plant_hdr[key] = len(self.f.cls) }\n'),
        ('compiler/ir/gen.zepto', '        self.block(handler, no_reg)\n', '        plant_catch.append(1)\n        self.block(handler, no_reg)\n        plant_catch.pop()\n'),
        ('compiler/llvm/llcheck.zepto', 'struct LLFacts {\n', 'let plant_hdr: {(str, int, int): int} = {}\nlet plant_catch: [int] = []\n\nstruct LLFacts {\n')]),
    'a loop that appends reads the list only once': ('proof', [('compiler/ir/loops.zepto', 'let lp_quiet = {"strEq", "strCmp"}', 'let lp_quiet = {"strEq", "strCmp", "list_push"}'), ('compiler/ir/loops.zepto', 'let lp_grows = {"list_push", "list_extend"}', 'let lp_grows = {"list_extend"}')]),
    'a list in the frame goes although a function has given it back': ('proof', [('compiler/ir/escape.zepto', 'if esc_takes(fns[g], j) and fns[g].back[j] {', 'if false {')]),
    'a list in the frame goes although it is the value of get': ('proof', [('compiler/ir/escape.zepto', '| map_getOr -..> |', '| map_getOr -... |')]),
    'a place begins inside of a text': ('proof', [('compiler/ir/escape.zepto', 'at += max([ESC_WORDS[s.kinds[o]] for o in os])', 'at += max([ESC_WORDS[s.kinds[o]] - (if s.kinds[o] == ESC_TEXT { 2 } else { 0 }) for o in os])')]),
    'a loop over a text goes one too far': ('run', [('compiler/ir/data.zepto', 'g.brc(2, i, n, 0, bd, after)\n        g.enter(bd)\n        char_next(', 'g.brc(3, i, n, 0, bd, after)\n        g.enter(bd)\n        char_next(')]),
    # The named parts of the memory (Ins.part), with the program no_overlap.zepto.
    'the values of an enum are named as fields are': ('run', [('compiler/ir/embed.zepto', '    return g.load(x, 8 * (i + 1) - variant_bits(g, v), prune(v.fields[i].t!))',
        '    let r = g.load(x, 8 * (i + 1) - variant_bits(g, v), prune(v.fields[i].t!))\n    last_ins(g).part = 1\n    return r'),
        ('compiler/ir/ncalls.zepto', '                    g.store(pr, 8 * (i + 1), r)', '                    g.set_field(pr, i + 1, r)')], NAMED),
    'a field is written under the name of the next one': ('run', [('compiler/ir/gen.zepto', 'c=v, size=8, part=i + 1)', 'c=v, size=8, part=i + 2)')], NAMED),
    'a field is written as an element': ('run', [('compiler/ir/gen.zepto', 'c=v, size=8, part=i + 1)', 'c=v, size=8, part=-1)')], NAMED),
    'elements are read as field 0': ('run', [('compiler/ir/gen.zepto', 'idx, size=elem_size(et), part=part_of(et))', 'idx, size=elem_size(et), part=1)')], NAMED),
    'all elements are read as numbers': ('run', [('compiler/ir/gen.zepto', 'idx, size=elem_size(et), part=part_of(et))', 'idx, size=elem_size(et), part=-1)')], NAMED),
    'nothing, with the named parts': ('', [], NAMED),
    'the parts of a text begin at place 1': ('proof', [('compiler/ir/data.zepto', 'g.mov(n, g.list_len(part))\n        g.mov(i, g.konst(0))', 'g.mov(n, g.list_len(part))\n        g.mov(i, g.konst(1))')]),
}

def one(name, dir, zc):
    want, edits, *program = PLANTS[name]
    d = f'{dir}/{list(PLANTS).index(name)}'
    shutil.copytree(f'{dir}/src', d)
    for file, a, b in edits:
        s = open(f'{d}/{file}').read()
        if s.count(a) != 1: return False, f'does not fit: {a!r} is there {s.count(a)} times'
        open(f'{d}/{file}', 'w').write(s.replace(a, b))
    # The compiler with the plant is built by the one without it, so that only the program suffers.
    q = subprocess.run([zc, 'build', d, '-o', d + '/zc'], capture_output=True, text=True)
    if q.returncode: return False, 'not built: ' + (q.stdout + q.stderr)[-300:]
    q = subprocess.run(['sh', f'{root}/native/release_test/ll.sh', d + '/zc', *(program or [f'{here}/checkplant.zepto']), d + '/out'],
                       capture_output=True, text=True, env={**os.environ, 'CHECK': '1'})
    proof = [l for l in (q.stdout + q.stderr).splitlines() if 'llcheck:' in l]
    if q.returncode: return False, 'the program was not built: ' + (q.stdout + q.stderr)[-300:]
    p = subprocess.run([d + '/out'], capture_output=True, text=True, timeout=60)
    got = (['proof'] if proof else []) + (['run'] if p.returncode == 99 else [])
    line = (proof + p.stderr.splitlines() + [''])[0][:150]
    shutil.rmtree(d)
    if not want: return not got and p.returncode == 0, ' and '.join(got) or 'nothing to say, right'
    return want in got, f"found by the {' and the '.join(got)}: {line}" if got else 'NOT FOUND'

if __name__ == '__main__':
    if len(sys.argv) < 2: sys.exit(__doc__)
    bad = 0
    with tempfile.TemporaryDirectory() as dir:
        subprocess.run(['sh', 'compiler/ir/build.sh', 'build/checkplant-src'], cwd=root, check=True, env={**os.environ, 'ZEPTO': ''})
        shutil.move(root + '/build/checkplant-src', dir + '/src')
        for name in sys.argv[2:] or list(PLANTS):
            ok, what = one(name, dir, os.path.abspath(sys.argv[1]))
            print(f"{'ok ' if ok else 'BAD'} {name}: {what}", flush=True)
            bad += not ok
    print('CHECK MODE OK' if not bad else f'{bad} BAD')
    sys.exit(bad > 0)
