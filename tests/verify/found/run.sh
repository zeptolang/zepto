#!/bin/sh
# memcap run.sh ZC   builds every program here and compares its output with the .out; the last line says how many are still wrong.
# A compiler that does not start (one for the other system, say) is no result: exit 2.
zc=$1; here=$(cd "$(dirname "$0")" && pwd); export ZEPTO_RT="${ZEPTO_RT:-$here/../../../native/rt/rt_arm64.elf}"
t=$(mktemp -d) && trap 'rm -rf "$t"' EXIT; n=0
echo 'fn main() { print("up") }' > "$t/up.zepto"
"$zc" build "$t/up.zepto" -o "$t/up" && [ "$("$t/up")" = up ] || { echo "NO RESULT: $zc does not build and run a program here"; exit 2; }
for f in "$here"/*.zepto; do
    b=$(basename "$f" .zepto)
    if "$zc" build "$f" -o "$t/$b.bin" > "$t/o" 2>&1; then "$t/$b.bin" > "$t/o" 2>&1; fi
    if cmp -s "$t/o" "$here/$b.out"; then echo "right  $b"; else echo "WRONG  $b"; n=$((n + 1)); fi
done
echo "$n wrong"; [ $n = 0 ]
