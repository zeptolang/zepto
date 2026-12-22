#!/usr/bin/env python3
"""Small mistakes put into the repaired store: does a test notice each?  mutants.py RUNTIME BUILDDIR [SECONDS=12] [NAME or FILE.patch ...]
run.sh calls it on the Mac, where every mistake gets its folder in BUILDDIR/mutants; it calls itself in the container, where A (the store
under a schedule) and B (histories of the server) run with it; and what they leave there is checked on the Mac."""
import os, platform, resource, shutil, subprocess, sys
here = os.path.dirname(os.path.abspath(__file__)); rt, build = map(os.path.abspath, sys.argv[1:3]); secs = int((sys.argv[3:] or ['12'])[0])

# --- what depends on the prototype: (what it does, flags of the compiler, old text, new text), in mc_store.h or table.c ---
SHOW = '    __atomic_store_n(&M->cur, s, SEQ);\n    __atomic_store_n(&M->shown, s->epoch, SEQ);\n'
TELL = '    __atomic_store_n(&M->durable, s->seq, SEQ);\n'
SYNC = '    if (n && sync(b, n) < 0) return -1;\n'; OLD = '    old = M->cur;\n'; WORKERS = '; i < M->nworkers; i++) {\n        u64 r ='
M = {
 'bug1': ('readers look at what the writer is changing', '-DMC_BUG=1', '', ''),
 'bug2': ('answers do not wait for the journal', '-DMC_BUG=2', '', ''),
 'sealed': ('readers take the newest sealed snapshot, before its fsync', '', SYNC + OLD + SHOW, OLD + SHOW + SYNC),
 'order': ('the number is shown before the snapshot (rule curFirst)', '', SHOW + TELL, TELL + SHOW),
 'newest': ('the newest number is shown, not the sealed one', '', TELL, TELL.replace('s->seq', 'M->seq')),
 'ids': ('a node of the id tree of an older epoch is changed in place', '', 'if (n && n->epoch == M->epoch) return n;', 'if (n) return n;'),
 'index': ('a node of an index of an older epoch is changed in place', '', 'if (b->epoch == M->epoch) return b;', 'return b;'),
 'row': ('the version of a row that a snapshot shows is changed in place', '', 'if (VER(v)[V_EPOCH] != M->epoch) {', 'if (false) {'),
 'epoch': ('sealing does not begin a new epoch', '', '    M->epoch++;\n', ''),
 'nowait': ('a route that changed nothing does not wait for the changes of others', '',
            '    i64 seq = M->seq;\n', '    i64 seq = changed ? M->seq : 0;\n'),
 'early': ('memory is given back one epoch too early', '', 'if (r->epoch > min) return;', 'if (r->epoch > min + 1) return;'),
 'worker0': ('memory is given back without asking worker 0', '', 'for (i64 i = 0' + WORKERS, 'for (i64 i = 1' + WORKERS),
 'look': ('a reader does not look a second time whether its snapshot is still shown', '',
          '} while (__atomic_load_n(&M->shown, SEQ) != e);', '} while (0);'),
 'lock': ('the lock is taken at the first change, not at the first look', '',
          'mc_root(Table *t) {\n    mc_need();\n', 'mc_root(Table *t) {\n'),
 'buffer': ('new lines go into the buffer that is being written', '', '    M->jwhich ^= 1;\n', ''),
 'unindex': ('undoing a change leaves the new value in the index', '',
             '            unlink_row(u->t, u->r);\n            if (mc_on) mc_restore', '            if (mc_on) mc_restore'),
 'last': ('undoing an addition does not give the id back', '', '*mc_last_of(u->t) = u->last, mc_unmade', 'mc_unmade'),
 'moved': ('a changed value stays under the old one in the index', '', 'mc_index(t, w, c, from, false), ', ''),
}
FLAGS = '''-O2 -std=gnu11 -w -fPIC -fno-strict-aliasing -ffp-contract=off -fno-math-errno -fwrapv -ffreestanding -fvisibility=hidden
 -fno-stack-protector -fno-omit-frame-pointer -fno-asynchronous-unwind-tables -ffixed-x18 -mno-outline-atomics'''.split() # as native/release_test/rt.sh, and no calls into libgcc
LINES = '.section .zepto_lines,"aw"\n.p2align 3\n.globl zepto_lines\nzepto_lines: .quad 0\n' # a table of lines without a line

def run(cmd, **k): return subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, **k)
def must(name, cmd, **k):
    r = run(cmd, **k)
    if r.returncode: sys.exit(f'mutants.py: {name}: {cmd[0]} failed: {r.stdout[-600:]}')
def folder(name): return f'{build}/mutants/{os.path.basename(name).removesuffix(".patch")}'

def copy(name): # on the Mac: the two files, with the mistake in one of them
    d = folder(name); os.makedirs(d, exist_ok=True); texts = {f: open(f'{rt}/{f}').read() for f in ('mc_store.h', 'table.c')}
    _, flags, old, new = M.get(name, ('', '', '', ''))
    if old and [s.count(old) for s in texts.values()] not in ([1, 0], [0, 1]): sys.exit(f'mutants.py: the text of {name} is not there once')
    for f, s in texts.items(): open(f'{d}/{f}', 'w').write(s.replace(old, new) if old else s)
    if name not in M: must(name, ['patch', '-s', d + '/mc_store.h', name])
    open(d + '/flags', 'w').write(flags)

def store(name): # in the container: A, both as `run.sh fixed` runs it
    d = folder(name); exe = f'{build}/store-fixed-linux/m-{os.path.basename(d)}'; flags = open(d + '/flags').read().split()
    must(name, ['sh', here + '/build.sh', rt, os.path.dirname(exe), *flags], env={**os.environ, 'STORE_RT': d, 'NAME': os.path.basename(exe)})
    os.makedirs(d + '/data', exist_ok=True)
    with open(d + '/trace', 'w') as f:
        for known, s in (('9', secs), ('13', secs // 3 + 1)):
            subprocess.run([exe, d + '/data', str(s)], stdout=f, stderr=subprocess.DEVNULL, env={**os.environ, 'SCHED_KNOWN': known})
    os.remove(exe)

def server(name): # in the container: B. table.c is compiled again, the rest is that of the service
    d = folder(name); objs = build + '/service-fixed-linux.rt-linux-arm64'; open(d + '/lines.s', 'w').write(LINES)
    must(name, ['cc', *FLAGS, *open(d + '/flags').read().split(), '-I' + d, '-I' + rt, '-c', d + '/table.c', '-o', d + '/table.o'])
    must(name, ['cc', '-c', d + '/lines.s', '-o', d + '/lines.o'])
    others = [f'{objs}/{f}' for f in sorted(os.listdir(objs)) if f.endswith('.o') and f not in ('table.o', 'start.o')]
    must(name, ['ld', '-static', '-z', 'noexecstack', '--gc-sections', '-o', d + '/service', objs + '/start.o', build + '/service-fixed-linux.o',
                d + '/table.o', *others, d + '/lines.o'])
    r = run(['python3', here + '/history.py', d + '/service', d + '/history', '--rounds', str(secs), '--secs', '.7', '--seed', '3', '--known', '1'])
    if r.returncode: open(d + '/history', 'w').write('')

def first(text): # what the checker says first, without the number of the case
    bad = [l for l in text.splitlines() if l.startswith('BAD')]
    return bad[0].split(': ', 1)[-1][:150] if bad else None

names = sys.argv[4:]
if platform.system() == 'Linux':
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0)) # a store that dies would leave gigabytes
    for name in names: store(name), server(name)
    sys.exit()
bad = 0; names = [n if n in M else os.path.abspath(n) for n in names or M]
for k, name in enumerate(names):
    d = folder(name)
    if k % 6 == 0: # one place in the queue of the container for six of them
        some = names[k:k + 6]; [copy(n) for n in some]
        must(name, [f'{here}/../../../../bin/heavy', 'nice', '-n', '10', 'python3', here + '/mutants.py', rt, build, str(secs), *some], cwd=here)
    with open(d + '/trace') as f: a = first(run([build + '/replay'], stdin=f).stdout)
    b = first(run([build + '/history', d + '/history']).stdout) if os.path.getsize(d + '/history') else 'it does not run'
    bad += not (a or b); shutil.rmtree(d) # made by copy
    print(f"{'ok ' if a or b else 'BAD'} {os.path.basename(d)}: {M[name][0] if name in M else name.split('/')[-1]}\n"
          f"      A {a or 'noticed nothing'}\n      B {b or 'noticed nothing'}", flush=True)
print(f"{'BAD' if bad else 'ok '} mutants: {len(names)}, {bad} not noticed"); sys.exit(bad > 0)
