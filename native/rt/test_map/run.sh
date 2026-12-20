#!/bin/sh
# Tests native/rt/map.c against a model (test.c), on a Mac or on Linux. Ends with MAPS OK or MAPS FAILED.
#   run.sh [operations=300000] [seeds=3]          "run.sh break" breaks map.c in many places: each must be noticed
cd "$(dirname "$0")" || exit 1
t=$(mktemp -d) && trap 'rm -rf "$t"' EXIT
SAN="-DPLAIN_ALLOC -fsanitize=address,undefined -fno-sanitize-recover=all -g"
if [ "$1" = break ]; then exec python3 breaks.py "$t"; fi
ops=${1:-300000} bad=0
sh build.sh "$t/test" test.c && sh build.sh "$t/san" test.c ../map.c $SAN || { echo "MAPS FAILED"; exit 1; }
for seed in $(seq "${2:-3}"); do
    "$t/test" "$ops" "$seed" > "$t/out" 2>&1; tail -1 "$t/out"; grep -q "^MAP OK" "$t/out" || bad=1
    "$t/test" $((ops / 10)) "$seed" weak > "$t/out" 2>&1; echo "one hash for all: $(tail -1 "$t/out")"; grep -q "^MAP OK" "$t/out" || bad=1
    ASAN_OPTIONS=detect_leaks=0 "$t/san" $((ops / 10)) "$seed" > "$t/out" 2>&1; echo "sanitizers: $(tail -1 "$t/out")"; grep -q "^MAP OK" "$t/out" || bad=1
done
[ "$("$t/test" 0)" != "$("$t/test" 0)" ] || { echo "the hash is the same in two processes"; bad=1; }
[ $bad = 0 ] && echo "MAPS OK" || echo "MAPS FAILED"
exit $bad
