#!/usr/bin/env python3
"""rt_alloc in a release program (compiler/llvm/inline.zepto): only a program without routes may take for granted that no request has memory of
its own. Looks into the LLVM text of programs with and without routes. A route that took it for granted would still answer right,
but leave its memory to the collector, so no other test would notice.
usage: arena.py ZC LIB        LIB has rt_inline.ll and rt_arm64.elf (native/rt)      exit 1 if one is wrong"""
import os, subprocess, sys, tempfile

here = os.path.dirname(os.path.abspath(__file__))
TREE = "struct T {\n    n: int\n    next: T?\n}\n\nfn made(n: int) -> T? { return if n == 0 { none } else { T(n, made(n - 1)) } }\n\n"
WEB = TREE + 'route GET "/" () -> int {\n    let t = made(3)\n    return if t == none { 0 } else { t.n }\n}\n\n'
PRINT = "fn main() {\n    let t = made(len(args()) + 3)\n    if t != none { print(t.n) }\n}\n"
CASES = [
    ('no routes', TREE + PRINT, False),
    ('routes that are served', WEB + 'fn main() { serve(port=8080, data="data") }\n', True),
    ('routes that nobody serves', WEB + PRINT, None),
    ('limits.zepto', open(here + '/limits.zepto').read(), True),
]
if len(sys.argv) != 3: sys.exit(__doc__)
zc, lib = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2])
# Beside rt_alloc, which reads it, nothing that LLVM may inline can touch it: a store into the constant would be undefined.
users = [l for l in open(lib + '/rt_inline.ll').read().splitlines() if '@rt_arena_on' in l and not l.startswith((';;', '@rt_arena_on = '))]
bad = sum(' = load ' not in l for l in users)
print('ok  rt_inline.ll only reads it' if not bad else f'BAD rt_inline.ll does more than read it: {users}')
with tempfile.TemporaryDirectory() as d:
    for name, text, asks in CASES:
        open(d + '/a.zepto', 'w').write(text)
        q = subprocess.run([zc, 'build', '--release', '--inline', lib + '/rt_inline.ll', d + '/a.zepto', '-o', d + '/a.ll', '--target', 'darwin/arm64', '--rt', lib + '/rt_arm64.elf'],
                           capture_output=True, text=True)
        if q.returncode: sys.exit(f'{name}: not built\n{q.stdout}{q.stderr}')
        line = [l for l in open(d + '/a.ll').read().splitlines() if l.startswith('@rt_arena_on = ')]
        if len(line) != 1: sys.exit(f'{name}: {len(line)} lines for @rt_arena_on: does rt_alloc still stand in rt_inline.ll?')
        got = 'external' in line[0]
        ok = asks is None or got == asks
        print(f"{'ok ' if ok else 'BAD'} {name}: {'asks' if got else 'does not ask'}")
        bad += not ok
print('ARENA OK' if not bad else f'{bad} BAD')
sys.exit(bad > 0)
