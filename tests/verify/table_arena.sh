#!/bin/sh
# native/rt/test_table/run.sh with arenas as web.c uses them (rt_arena_begin and rt_arena_end around every request). The
# harness itself still marks requests the old way, without rt_arena_begin, and so wipes memory of the heap.
#   bin/heavy sh tests/verify/table_arena.sh zepto-026 [seeds=8] [lines=500]         the last line is TABLE ARENA OK
z=$(cd "$(dirname "$1")" && pwd)/$(basename "$1") seeds=${2:-8} lines=${3:-500}
cd "$(dirname "$0")/../../native/rt/test_table" || exit 1
t=$(mktemp -d) && trap 'rm -rf "$t"' EXIT
python3 - "$t/harness.c" <<'P'
import re, sys
s = open("harness.c").read()
a = "    if (arena_mode) rt_arena_on = true, from = rt_alloc(8, SCAN), rt_arena_on = false;\n"
b = s[s.index("    if (arena_mode) { // the memory of the request is gone"):s.index("}\n\nint main(")]
assert a in s
s = s.replace(a, "    i64 held = arena_mode ? rt_arena_begin() : -1;\n").replace("    static u8 *from;\n", "")
s = s.replace(b, "    if (arena_mode) { if (held >= 0) wiped++; rt_arena_end(held); }\n")
open(sys.argv[1], "w").write(s)
P
F="-std=c11 -O2 -ffreestanding -fno-builtin-printf -fPIC -fvisibility=hidden -ffixed-x18 -ffp-contract=off -fno-stack-protector -fno-omit-frame-pointer -fno-math-errno -I. -I.."
for f in ../*.c "$t/harness.c"; do gcc $F -c "$f" -o "$t/$(basename "$f" .c).o" & done; wait
gcc -o "$t/harness" "$t"/*.o || exit 1
mkdir "$t/ref" && cp ref.zepto "$t/ref/main.zepto"; bad=0
for s in $(seq 101 $((100 + seeds))); do
    python3 gen.py "$s" "$lines" > "$t/ref/script.txt"
    (cd "$t/ref" && "$z" test . 2>&1 | grep '^    > ') > "$t/want"
    for m in "" arena; do
        "$t/harness" "$t/ref/script.txt" $m > "$t/got" || { echo "seed $s $m: the harness stopped"; bad=1; }
        cmp -s "$t/want" "$t/got" && echo "seed $s ${m:-heap}: $(wc -l < "$t/got") routes agree" || { echo "seed $s ${m:-heap} DIFFERS"; diff "$t/want" "$t/got" | head -4 | cut -c1-300; bad=1; }
    done
done
[ $bad = 0 ] && echo "TABLE ARENA OK" || { echo "TABLE ARENA FAILED"; exit 1; }
