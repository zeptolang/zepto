#!/bin/bash
# The tests of the parts of the runtime against Go (native/rt/test_math, test_num, test_str) with the runtime compiled
# for x86-64, on the Mac through Rosetta, and password.c (sha.sh); the answers of Go are in cases.gz of each test.
#   bash native/x86/parts.sh      ends with PARTS OK
here=$(cd "$(dirname "$0")" && pwd); root=$(cd "$here/../.." && pwd); rt=$root/native/rt
t=$root/build/x86-parts; rm -rf "$t"; mkdir -p "$t"
bad=0; check() { tail -1 "$1" | grep -q "$2" || bad=1; }
W="-D_FORTIFY_SOURCE=0 -std=c11 -O2 -fno-builtin -ffp-contract=off -fno-math-errno -Wall -Wextra -Werror"
R="$W -ffreestanding -fPIC -fno-stack-protector -DZEPTO_RT_VISIBLE"
for a in x86_64 arm64; do
    F="-target $a-apple-macos11"; mkdir "$t/$a"
    for f in math big float strings fmt x86; do clang $F $R -c "$rt/$f.c" -o "$t/$a/$f.o" || exit 1; done
    clang $F $W -DZEPTO_RT_VISIBLE "$rt/test_num/harness.c" "$t/$a"/{big,float,x86}.o -o "$t/$a/num" || exit 1
    clang $F $W -DZEPTO_RT_VISIBLE -I"$rt" "$rt/test_str/harness.c" "$t/$a"/{strings,fmt,big,float,math,x86}.o -o "$t/$a/str" || exit 1
done
F="-target x86_64-apple-macos11"
clang $F $R -mno-sse4.1 -c "$rt/math.c" -o "$t/math-calls.o" || exit 1 # roundings as calls, as on Linux
clang $F $W -DZEPTO_RT_VISIBLE -c "$rt/test_math/harness.c" -o "$t/hm.o" && clang $F "$t/hm.o" "$t"/x86_64/{math,x86}.o -o "$t/math" &&
    clang $F "$t/hm.o" "$t/math-calls.o" "$t/x86_64/x86.o" -o "$t/math-calls" || exit 1
echo "== fma and the roundings of x86.c (in software, then with the instruction) against the instructions of ARM64: three equal lines"
clang -O2 -ffp-contract=off -fno-builtin "$here/fma_test.c" -o "$t/fa" && clang $F $R -mno-sse4.1 -c "$rt/x86.c" -o "$t/xc.o" &&
    clang $F -O2 -ffp-contract=off -fno-builtin "$here/fma_test.c" "$t/xc.o" -o "$t/fx" || exit 1
{ "$t/fa" 30000000 1; "$t/fx" 30000000 1; ROSETTA_ADVERTISE_AVX=1 "$t/fx" 30000000 1; } | tee "$t/0"
[ "$(wc -l < "$t/0")" -eq 3 ] && [ "$(sort -u "$t/0" | wc -l)" -eq 1 ] || bad=1
echo "== math.c on x86-64 against Go on arm64 (fma in software)"
gzip -dc "$rt/test_math/cases.gz" > "$t/cases"
"$t/math" < "$t/cases" > "$t/1"; cat "$t/1"; check "$t/1" "MATH OK"
echo "== the same, the roundings as calls of x86.c and fma as an instruction"
ROSETTA_ADVERTISE_AVX=1 "$t/math-calls" < "$t/cases" > "$t/2"; tail -1 "$t/2"; check "$t/2" "MATH OK"
for p in num str; do
    echo "== $p: what the test says on x86-64 and on arm64 (it must be the same)"
    gzip -dc "$rt/test_$p/cases.gz" > "$t/cases"
    "$t/x86_64/$p" < "$t/cases" > "$t/3"; "$t/arm64/$p" < "$t/cases" > "$t/4"; tail -1 "$t/3"; tail -1 "$t/4"
    [ -s "$t/3" ] && cmp "$t/3" "$t/4" || bad=1
done
rm -f "$t/cases"
echo "== password.c: its SHA-256 instructions and the plain code"
bash "$here/sha.sh" > "$t/5" 2>&1; cat "$t/5"; check "$t/5" "SHA OK"
[ $bad = 0 ] && echo "PARTS OK" || echo "PARTS FAILED"
exit $bad
