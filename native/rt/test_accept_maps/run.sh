#!/bin/sh
# Builds and runs independent C acceptance tests for native/rt/map.c on Mac (clang) or Linux (gcc):
#   1. Real gc.c with forced frequent GC
#   2. Weak hash (all-collision) mode
#   3. PLAIN_ALLOC + ASan + UBSan
set -e
ulimit -c 0 2>/dev/null || true
cd "$(dirname "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT

FLAGS="-std=gnu11 -D_FORTIFY_SOURCE=0 -O2 -DZEPTO_RT_VISIBLE -ffp-contract=off -fno-math-errno -fno-stack-protector -fno-omit-frame-pointer -Wall -Wextra"
SAN="-DPLAIN_ALLOC -fsanitize=address,undefined -fno-sanitize-recover=all -g"

# Prepare map.c with map_weak() hook and gc.c with forced-GC hook (never modifying ../map.c or ../gc.c)
cp ../map.c "$t/map.c"
echo 'void map_weak(void) { seed[0] = 0, seed[1] = ~(u64)0; }' >> "$t/map.c"

if [ "$(uname)" = Darwin ]; then
    sed '/^__asm__(/,/);$/d' ../gc.c > "$t/gc.c"
else
    cp ../gc.c "$t/gc.c"
fi
cat >> "$t/gc.c" << 'EOF'
void rt_gc_set_freq(i64 every) { test_gc_freq = every; test_gc_tick = 0; }
u64 rt_live(void) { rt_gc(); return live_bytes; }
u64 rt_gc_count(void) { return st_collections; }
EOF
# Wrap rt_alloc in the temporary copy of gc.c to trigger frequent GC when test_gc_freq > 0
python3 - "$t/gc.c" << 'PY'
import sys
p = sys.argv[1]
s = open(p).read()
old = 'void *rt_alloc(u64 size, int kind) {'
new = '''static i64 test_gc_freq, test_gc_tick;
void *rt_alloc(u64 size, int kind) {
    if (test_gc_freq > 0 && ++test_gc_tick >= test_gc_freq) { test_gc_tick = 0; rt_gc(); }'''
assert s.count(old) == 1
open(p, 'w').write(s.replace(old, new, 1))
PY

RT="../desc.c ../str.c ../list.c ../strings.c ../fmt.c ../float.c ../big.c ../math.c"

bad=0
echo "== build & run: real gc.c (with forced GC) =="
cc $FLAGS -I.. -I. -o "$t/test_gc" test_c.c "$t/map.c" "$t/gc.c" $RT -lm
"$t/test_gc" || bad=1

echo "== build & run: weak hash (all collisions) =="
"$t/test_gc" weak || bad=1

echo "== check per-process random seed =="
s1=$("$t/test_gc" seed)
s2=$("$t/test_gc" seed)
echo "seed hashes: $s1 vs $s2"
if [ "$s1" = "$s2" ]; then
    echo "FAIL [seed]: identical hash across two processes"
    bad=1
fi

echo "== build & run: ASan + UBSan (PLAIN_ALLOC) =="
# Compile map.c and test_c.c with full ASan+UBSan; suppress only pre-existing nonnull-attribute in desc.c:18 (memcpy(q, NULL, 0))
cc $FLAGS $SAN -fno-sanitize=nonnull-attribute -I.. -I. -c ../desc.c -o "$t/desc_san.o"
RT_NO_DESC="../str.c ../list.c ../strings.c ../fmt.c ../float.c ../big.c ../math.c"
cc $FLAGS $SAN -I.. -I. -o "$t/test_san" test_c.c "$t/map.c" "$t/desc_san.o" $RT_NO_DESC -lm
ASAN_OPTIONS=detect_leaks=0 "$t/test_san" || bad=1
ASAN_OPTIONS=detect_leaks=0 "$t/test_san" weak || bad=1

if [ "$bad" = 0 ]; then
    echo "ACCEPT_C SUITE OK"
else
    echo "ACCEPT_C SUITE FOUND FAILURES"
fi
exit $bad
