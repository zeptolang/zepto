#!/bin/sh
# The runtime for the release build on a Mac: rtmac.sh OUTDIR [clang flags] compiles native/rt/*.c with Apple clang into
# OUTDIR/*.o. The sources stay as they are: the assembly in core.c and gc.c, written for ELF, is translated in a copy.
#   rtmac.sh DIR               objects            rtmac.sh DIR -flto          bitcode for link-time optimization
#   rtmac.sh DIR -emit-llvm    (with -S) text, for sigs.sh
set -e
here=$(cd "$(dirname "$0")" && pwd)
# The stamp of a runtime: of its sources, of this script and of the flags. ll.sh refuses a folder with another one.
stamp() { cat "$here/rtmac.sh" "$here/lines.c" "$here/check.c" "$here"/../rt/*.[ch] | { shasum; echo "$* STRESS=$STRESS CHECK=$CHECK"; } | shasum | cut -c1-16; }
if [ "$1" = --stamp ]; then shift; stamp "$@"; exit; fi
out=$1; shift
mkdir -p "$out/src"; cp "$here"/../rt/*.[ch] "$out/src"
# Mach-O: a C name has a _ in front, a page address is written sym@PAGE, sym@PAGEOFF, there is no .type, and .hidden is
# called .private_extern. adr reaches only its own object file, so addresses of code are made with adrp and add.
sed -i '' -E \
    -e '/^ *"/ s/\.hidden ([a-z_]+)/.private_extern _\1/g' -e '/^ *"|__asm__/ s/\\n\.type [a-z_]+,%function//g' \
    -e '/^ *"|__asm__/ s/\.globl ([a-z_]+)/.globl _\1/g' -e 's/\.hidden ([a-z_]+)/.private_extern _\1/g' \
    -e 's/^( *")([a-z_]+):\\n/\1_\2:\\n/' \
    -e 's/adrp x9, rt_try_top/adrp x9, _rt_try_top@PAGE/; s/:lo12:rt_try_top/_rt_try_top@PAGEOFF/' \
    -e 's/bl rt_gc_from/bl _rt_gc_from/' \
    -e 's/"adr %0, ([a-z_]+)"/"adrp %0, _\1@PAGE\\n add %0, %0, _\1@PAGEOFF"/' "$out/src/core.c" "$out/src/gc.c"
# The assembly uses these from outside of C: without the mark, link-time optimization would drop or rename them.
sed -i '' -E -e 's/^TryFrame \*rt_try_top;/__attribute__((used)) &/' "$out/src/core.c"
sed -i '' -E -e 's/^void rt_gc_from\(/__attribute__((used)) &/' "$out/src/gc.c"
# STRESS=N (a test): a collection at every Nth call of rt_alloc, on top of the usual ones. (Before CHECK, which renames it.)
if [ -n "$STRESS" ]; then
    sed -i '' -E -e 's/^void \*rt_alloc\(u64 size, int kind\) \{/&\
    static u64 calls; if (++calls % STRESS == 0) rt_gc();/' "$out/src/gc.c"
    set -- "$@" "-DSTRESS=$STRESS"
fi
# CHECK=1: the collector can tell whether an address lies in a living block (check.c), for ZEPTO_LL_CHECK=1.
if [ -n "$CHECK" ]; then
    python3 - "$out/src/gc.c" "$here/check.c" <<'PY'
import sys
p, extra = sys.argv[1:]; s = open(p).read()
def change(a, b, n=1):
    global s
    assert s.count(a) == n, (a, s.count(a)); s = s.replace(a, b)
change('void *rt_alloc(u64 size, int kind) {', 'static void want_set(void *, u64);\nstatic void want_clear(Arena *, u64, i64);\nstatic void *alloc_(u64 size, int kind);\n'
       'void *rt_alloc(u64 size, int kind) {\n    void *p = alloc_(size, kind);\n    if (size <= MAX_SMALL && !rt_arena_on) want_set(p, size);\n    return p;\n}\nstatic void *alloc_(u64 size, int kind) {')
change('if (alive == 0) {', 'if (alive == 0) {\n                want_clear(a, pg, -1);')
change('                *obj = ~(u64)freelist[c][kind];', '                want_clear(a, pg, i);\n                *obj = ~(u64)freelist[c][kind];')
open(p, 'w').write(s + open(extra).read())
PY
fi
# The lines of runtime errors: the functions of lines.c instead of those of core.c, and calls that fail are never merged,
# so that each keeps its place when LLVM inlines the function around it.
python3 - "$out/src" "$here/lines.c" <<'PY'
import re, sys
src, new = sys.argv[1:]; s = open(src + '/core.c').read()
parts = open(new).read().split('//---\n')
for head, text in (('static Str *trace(bool names, u64 *stop) {', parts[0]), ('static i64 overflow_trace(', parts[1])):
    assert s.count(head) == 1, head
    a = s.index(head); b = s.index('\n}\n', a) + 3
    s = s[:a] + text + s[b:]
s = re.sub(r'(?s)// The entry of the table of lines for the return address lr.*?\n}\n', '', s)
open(src + '/core.c', 'w').write(s)
h = open(src + '/rt.h').read()
h, n = re.subn(r'(?m)^_Noreturn void (fail|failc|failf)\(', r'__attribute__((nomerge)) _Noreturn void \1(', h)
assert n == 3
open(src + '/rt.h', 'w').write(h)
PY
F="-O2 -std=gnu11 -w -fno-strict-aliasing -ffp-contract=off -fno-math-errno -fwrapv -ffreestanding -fvisibility=hidden"
n=0
for f in "$out"/src/*.c; do
    clang $F "$@" -c "$f" -o "$out/$(basename "$f" .c).o" &
    n=$((n + 1)); [ $((n % 4)) != 0 ] || wait
done
wait
for f in "$out"/src/*.c; do [ -f "$out/$(basename "$f" .c).o" ] || exit 1; done
stamp "$@" > "$out/stamp"
