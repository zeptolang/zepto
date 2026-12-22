#!/bin/sh
# The runtime for the release build: TARGET=T rt.sh OUTDIR [clang flags] compiles native/rt/*.c with clang into OUTDIR/*.o
# for T: darwin/arm64 (the default), darwin/amd64, linux/arm64 or linux/amd64. The sources stay as they are: the lines
# of native/x86/shared.patch, which belong in core.c, gc.c and web.c, are put into a copy, as the x86-64 runtime does.
# For Linux there is also start.o (native/x86/start.c: _start and __data_start).
#   rt.sh DIR               objects            rt.sh DIR -flto          bitcode for link-time optimization
#   rt.sh DIR -emit-llvm    (with -S) text, for sigs.sh
set -e
here=$(cd "$(dirname "$0")" && pwd); x86=$here/../x86
target=${TARGET:-darwin/arm64}
case $target in
darwin/arm64) triple=arm64-apple-macos11 ;; darwin/amd64) triple=x86_64-apple-macos11 ;;
linux/arm64) triple=aarch64-linux-gnu ;; linux/amd64) triple=x86_64-linux-gnu ;;
*) echo "rt.sh: no target $target" >&2; exit 1 ;;
esac
# The stamp of a runtime: of its sources, of this script and of the flags. ll.sh refuses a folder with another one.
stamp() { cat "$here/rt.sh" "$here/lines.c" "$here/check.c" "$here/tlsmap.c" "$here"/../rt/*.[ch] "$x86/shared.patch" "$x86/start.c" | { shasum; echo "$target $* STRESS=$STRESS CHECK=$CHECK"; } | shasum | cut -c1-16; }
if [ "$1" = --stamp ]; then shift; stamp "$@"; exit; fi
out=$1; shift
given="$*" # the flags as ll.sh asks for them: the stamp is of these, not of -DSTRESS below
mkdir -p "$out/native/rt"; cp "$here"/../rt/*.[ch] "$here/tlsmap.c" "$out/native/rt"
grep -q CPU_GC_ASM "$out/native/rt/gc.c" || (cd "$out" && patch -s -p1 < "$x86/shared.patch")
src=$out/native/rt
# The assembly uses rt_try_top from outside of C: without the mark, link-time optimization would drop or rename it.
sed -i '' -E -e 's/^TryFrame \*rt_try_top;/__attribute__((used)) &/' "$src/core.c"
grep -q '^__attribute__((used)) void rt_gc_from(' "$src/gc.c"
# STRESS=N (a test): a collection at every Nth call of rt_alloc, on top of the usual ones. (Before CHECK, which renames it.)
if [ -n "$STRESS" ]; then
    sed -i '' -E -e 's/^void \*rt_alloc\(u64 size, int kind\) \{/&\
    static u64 calls; if (++calls % STRESS == 0) rt_gc();/' "$src/gc.c"
    set -- "$@" "-DSTRESS=$STRESS"
fi
# CHECK=1: the collector can tell whether an address lies in a living block (check.c), for ZEPTO_LL_CHECK=1.
if [ -n "$CHECK" ]; then
    python3 - "$src/gc.c" "$here/check.c" "$src/store.c" <<'PY'
import sys
p, extra, store = sys.argv[1:]; s = open(p).read(); extra, tables = open(extra).read().split('//---\n')
def change(a, b, n=1):
    global s
    assert s.count(a) == n, (a, s.count(a)); s = s.replace(a, b)
change('void *rt_alloc(u64 size, int kind) {', 'static void want_set(void *, u64);\nstatic void want_clear(Arena *, u64, i64);\nstatic void *alloc_(u64 size, int kind);\n'
       'void *rt_alloc(u64 size, int kind) {\n    void *p = alloc_(size, kind);\n    if (size <= MAX_SMALL && !rt_in_arena(p)) want_set(p, size);\n    return p;\n}\nstatic void *alloc_(u64 size, int kind) {')
change('if (alive == 0) {', 'if (alive == 0) {\n                want_clear(a, pg, -1);')
change('                run[0] = ~0ull, run[1] = ~end;', '                for (u64 q = i; q < to; q++) want_clear(a, pg, (i64)q);\n                run[0] = ~0ull, run[1] = ~end;')
open(p, 'w').write(s + extra)
with open(store, 'a') as f: f.write(tables)
PY
fi
# The lines of runtime errors: the functions of lines.c instead of those of core.c, and calls that fail are never merged,
# so that each keeps its place when LLVM inlines the function around it.
python3 - "$src" "$here/lines.c" <<'PY'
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
F="-target $triple -O2 -std=gnu11 -w -fno-strict-aliasing -ffp-contract=off -fno-math-errno -fwrapv -ffreestanding -fvisibility=hidden
   -fno-stack-protector -fno-omit-frame-pointer -fno-asynchronous-unwind-tables"
[ "${target%/*}" = darwin ] || cp "$x86/start.c" "$src/start.c"
n=0
for f in "$src"/*.c; do
    clang $F "$@" -c "$f" -o "$out/$(basename "$f" .c).o" &
    n=$((n + 1)); [ $((n % 4)) != 0 ] || wait
done
wait
for f in "$src"/*.c; do [ -f "$out/$(basename "$f" .c).o" ] || exit 1; done
stamp $given > "$out/stamp"
