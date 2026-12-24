#!/bin/sh
# Tests native/rt/escape.c against the functions with their results in the heap (test.c), on a Mac or on Linux, with the
# collector and with the sanitizers. Ends with ESCAPE OK or ESCAPE FAILED.      run.sh [operations=1000000] [seeds=3]
cd "$(dirname "$0")" || exit 1
t=$(mktemp -d) && trap 'rm -rf "$t"' EXIT
FLAGS="-std=gnu11 -D_FORTIFY_SOURCE=0 -O2 -DZEPTO_RT_VISIBLE -ffp-contract=off -fno-math-errno -fno-stack-protector -fno-omit-frame-pointer -Wall -Wextra"
SAN="-DPLAIN_ALLOC -fsanitize=address,undefined -fno-sanitize-recover=all -g"
if [ "$(uname)" = Darwin ]; then sed -e '/^__asm__(.*);/d' -e '/^__asm__(/,/);/d' ../gc.c > "$t/gc.c"; else cp ../gc.c "$t/gc.c"; fi
rest="../escape.c ../map.c ../desc.c ../str.c ../list.c ../flat.c ../strings.c ../fmt.c ../float.c ../big.c ../math.c"
cc $FLAGS -I.. -o "$t/test" test.c "$t/gc.c" ../store.c $rest -lm && cc $FLAGS $SAN -I.. -o "$t/san" test.c $rest -lm ||
    { echo "ESCAPE FAILED"; exit 1; }
ops=${1:-1000000} bad=0
for seed in $(seq "${2:-3}"); do
    "$t/test" "$ops" "$seed" > "$t/out" 2>&1; tail -1 "$t/out"; grep -q "^ESCAPE OK" "$t/out" || bad=1
    ASAN_OPTIONS=detect_leaks=0:detect_stack_use_after_return=0 "$t/san" $((ops / 10)) "$seed" > "$t/out" 2>&1
    echo "sanitizers: $(tail -1 "$t/out")"; grep -q "^ESCAPE OK" "$t/out" || { bad=1; head -20 "$t/out"; }
done
[ $bad = 0 ] && echo "ESCAPE OK" || { echo "ESCAPE FAILED"; exit 1; }
