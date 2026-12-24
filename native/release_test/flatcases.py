#!/usr/bin/env python3
"""Does compiler/ir/flat.zepto refuse every list whose elements must not lie side by side? tests/native/flat.zepto (lines `# refuse T: why` and
`# flat T`) and flat_reader.zepto (the table in flat_reader.md) have a type of their own for each case. The programs must print the same with
ZEPTO_FLAT=0, =all and =check, and with ZEPTO_ESCAPE=check, in both builds. flat_memory.zepto is like flat.zepto, and must do with little
memory; flat_waits.zepto has routes, flat_frames.zepto short lists in frames; flat_long.zepto must not take more memory with the elements side by side.
flat_maps.zepto has maps and sets that lie inside their structs.
flat_full.zepto and flat_queue.zepto run out of memory: what is in the lists then, and that as much fits as with elements that lie alone.
usage: flatcases.py ZEPTO [--release]        ZEPTO: bin/zepto of a package. Exit status 1 if something is wrong.
       flatcases.py --say ZC PROGRAM              only what the compiler ZC decides (flatplant.py)"""
import os, re, subprocess, sys, tempfile
here = os.path.dirname(os.path.abspath(__file__)); root = os.path.dirname(os.path.dirname(here))
PROGRAMS = {'flat': '1g', 'flat_reader': '1g', 'flat_memory': '32m', 'flat_frames': '1g', 'flat_waits': '1g', 'flat_full': '32m', 'flat_maps': '1g'}
STEP = 40  # the compiler looks at 60 types of a program, so it is told to leave out the first 0, 40, 80, ...
# Only a condition is named for these ("right if it is copied at once"), and the rule meets it.
COPY = 'COPY'


def memory(name, mode):  # with `all 40` nothing is left to change, as with 0
    return {**os.environ, 'ZEPTO_MEMORY': PROGRAMS[name] if mode in ('1', 'all 0', 'check 0') or name == 'flat_full' else '1g'}


def modes(name, some):  # check moves all elements again and again, and needs memory for that: flat_full has none left
    return [m for m in some if name != 'flat_full' or m[:5] != 'check']


def expected(name):
    if name != 'flat_reader':
        out = {}
        for what, t in re.findall(r'^# (refuse|flat) (.+?)(?:: .*)?$', open(f'{root}/tests/native/{name}.zepto').read(), re.M): out[t] = what
        return out
    out = {}
    for l in open(f'{root}/tests/native/flat_reader.md'):
        m = re.match(r'\| `\w+` \| (.*?) \| .* \| (.*?) \|$', l)
        if not m: continue
        named = re.findall(r'\*\*REFUSE\*\* `([^`]+)`', m[2])  # of several types only this one
        for t in re.findall(r'`([^`]+)`', m[1]) or [m[1]]:
            if '**REFUSE**' in m[2] and (not named or t in named): out[t] = 'refuse'
    return out


def decided(zepto, path, tmp):
    out, n = {}, 0
    while True:
        q = subprocess.run([zepto, 'build', path, '-o', tmp + '/say'], capture_output=True, text=True, env={**os.environ, 'ZEPTO_FLAT': f'say {n}'})
        if q.returncode: sys.exit('not built: ' + q.stdout + q.stderr)
        new = {}
        for l in q.stderr.split('\n'):
            if l.startswith('flat '): new[l[5:]] = ''
            elif l.startswith('not flat '): t, why = l[9:].split(': ', 1); new[t] = why
        out.update(new); n += STEP
        if not new: return out


def table(name, zepto, tmp):
    bad, want, got = 0, expected(name), decided(zepto, f'{root}/tests/native/{name}.zepto', tmp)
    for t, what in want.items():
        if what == 'refuse' and got.get(t) == '': print(f'{name}: {t} must not lie side by side'); bad += 1
        if what == 'flat' and got.get(t, 'never looked at') != '': print(f'{name}: {t} should lie side by side: {got.get(t)}'); bad += 1
    return bad, want, got


def switches(mode):  # '+': also what the frames hold is spoiled when nobody should need it any more (escape.zepto)
    return {**os.environ, 'ZEPTO_FLAT': mode.strip('+'), **({'ZEPTO_ESCAPE': 'check'} if mode[-1] == '+' else {})}


def long_lists(zepto, release, tmp):
    bad = 0
    for mode in '01':
        q = subprocess.run([zepto, 'build', *release, f'{root}/tests/native/flat_long.zepto', '-o', tmp + '/long' + mode], capture_output=True, text=True, env=switches(mode))
        if q.returncode: print('flat_long: not built: ' + (q.stdout + q.stderr)[-300:]); return 1
    for n in (1000, 30000, 100000, 140000, 300000, 1000000):
        got = []
        for mode in '01':
            q = subprocess.Popen([tmp + '/long' + mode, str(n)], stdout=subprocess.PIPE); out = q.stdout.read(); _, status, use = os.wait4(q.pid, 0); q.returncode = status
            got.append((out, status, use.ru_maxrss))
        if got[0][:2] != got[1][:2] or got[0][1]: print(f'flat_long {n}: another output'); bad += 1
        if got[1][2] > 1.1 * got[0][2]: print(f'flat_long {n}: {got[1][2] / got[0][2]:.2f} times the memory'); bad += 1
    return bad


def queues(zepto, release, tmp):
    bad = table('flat_queue', zepto, tmp)[0]; modes = '0', '1', 'all 0'
    for k, mode in enumerate(modes):
        q = subprocess.run([zepto, 'build', *release, f'{root}/tests/native/flat_queue.zepto', '-o', f'{tmp}/queue{k}'], capture_output=True, text=True, env=switches(mode))
        if q.returncode: print('flat_queue: not built: ' + (q.stdout + q.stderr)[-300:]); return bad + 1
    for args in ('two 0', 'two 1', 'two 4', 'two 32', 'two 512', 'three 0', 'three 4', 'four 0', 'four 2', 'four 3', 'four 256'):
        first = None
        for k, mode in enumerate(modes):
            q = subprocess.run([f'{tmp}/queue{k}', *args.split()], capture_output=True, text=True, timeout=120, env={**os.environ, 'ZEPTO_MEMORY': '32m'})
            if first is None: first = q.stdout
            if q.stdout != first or q.returncode or 'false' in q.stdout: print(f'flat_queue {args}, ZEPTO_FLAT={mode}: {q.stdout.split()} {q.stderr[-200:]}'); bad += 1
    return bad


def main():
    if sys.argv[1] == '--say':
        with tempfile.TemporaryDirectory() as tmp: sys.exit(table(sys.argv[3], os.path.abspath(sys.argv[2]), tmp)[0] > 0)
    zepto = os.path.abspath(sys.argv[1]); release = ['--release'] if '--release' in sys.argv else []; bad = 0
    with tempfile.TemporaryDirectory() as tmp:
        for name in PROGRAMS:
            path = f'{root}/tests/native/{name}.zepto'; wrong, want, got = table(name, zepto, tmp); bad += wrong
            print(f'{name}: {sum(w == "refuse" for w in want.values())} to refuse, {sum(w == "flat" for w in want.values())} to change; decided about {len(got)}: {sum(w == "" for w in got.values())} side by side')
            first = None
            for mode in modes(name, ['0', '1', '1 0+'] + [f'{m} {n}{e}' for m, e in (('all', ''), ('check', ''), ('all', '+')) for n in range(0, len(got) + STEP, STEP)]):
                q = subprocess.run([zepto, 'build', *release, path, '-o', tmp + '/p'], capture_output=True, text=True, env=switches(mode))
                if q.returncode: print(f'{name}, {mode}: not built: {(q.stdout + q.stderr)[-300:]}'); bad += 1; continue
                q = subprocess.run([tmp + '/p'], capture_output=True, timeout=120, env=memory(name, mode))
                if first is None: first = q.stdout, q.returncode
                elif (q.stdout, q.returncode) != first: print(f'{name}, ZEPTO_FLAT={mode}: another output {q.stderr[-200:]}'); bad += 1
    with tempfile.TemporaryDirectory() as tmp: bad += long_lists(zepto, release, tmp) + queues(zepto, release, tmp)
    print('all right' if not bad else f'{bad} WRONG'); sys.exit(bad > 0)


if __name__ == '__main__':
    if len(sys.argv) < 2: sys.exit(__doc__)
    main()
