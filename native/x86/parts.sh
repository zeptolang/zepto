#!/bin/bash
# The tests of the parts of the runtime against Go (native/rt/test_math, test_num, test_str) with the runtime compiled
# for x86-64, on the Mac through Rosetta, and password.c (sha.sh). The generators of cases are written in Go and built in the container:
#   bash native/x86/parts.sh [cases of math per function, default 2000000] [seed, default 1]      ends with PARTS OK
here=$(cd "$(dirname "$0")" && pwd); root=$(cd "$here/../.." && pwd); rt=$root/native/rt
n=${1:-2000000} seed=${2:-1}
t=$root/build/x86-parts; rm -rf "$t"; mkdir -p "$t"
bad=0; check() { tail -1 "$1" | grep -q "$2" || bad=1; }
dx=${DX:-$root/../bin/dx}; [ -x "$dx" ] || dx=$root/../../bin/dx
cd "$root" && "$dx" sh -c 'for p in math num str; do for a in arm64 amd64; do (cd native/rt/test_$p && GOOS=darwin GOARCH=$a CGO_ENABLED=0 go build -o ../../../build/x86-parts/gen-$p-$a gen.go) || exit 1; done; done' || exit 1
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
{ "$t/fa" 30000000 "$seed"; "$t/fx" 30000000 "$seed"; ROSETTA_ADVERTISE_AVX=1 "$t/fx" 30000000 "$seed"; } | tee "$t/0"
[ "$(wc -l < "$t/0")" -eq 3 ] && [ "$(sort -u "$t/0" | wc -l)" -eq 1 ] || bad=1
echo "== math.c on x86-64 against Go on arm64 (fma in software)"
"$t/gen-math-arm64" -n "$n" -seed "$seed" | "$t/math" > "$t/1"; cat "$t/1"; check "$t/1" "MATH OK"
echo "== the same, the roundings as calls of x86.c and fma as an instruction"
"$t/gen-math-arm64" -n "$n" -seed $((seed + 1)) | ROSETTA_ADVERTISE_AVX=1 "$t/math-calls" > "$t/2"; tail -1 "$t/2"; check "$t/2" "MATH OK"
echo "== for comparison, not a test: math.c against Go on amd64"
"$t/gen-math-amd64" -n 200000 -seed "$seed" | "$t/math" | head -21
for p in num str; do
    case $p in num) a="-scale 1" ;; str) a="-n 300000" ;; esac
    echo "== $p: what the test says on x86-64 and on arm64 (it must be the same; a mismatch on both is a rule that changed after the test)"
    "$t/gen-$p-arm64" -seed "$seed" $a > "$t/cases" || bad=1
    "$t/x86_64/$p" < "$t/cases" > "$t/3"; "$t/arm64/$p" < "$t/cases" > "$t/4"; tail -1 "$t/3"; tail -1 "$t/4"
    [ -s "$t/3" ] && cmp "$t/3" "$t/4" || bad=1
    "$t/gen-$p-amd64" -seed "$seed" $a | cmp - "$t/cases" && echo "   Go on amd64 gives the same cases and answers"
    rm -f "$t/cases"
done
echo "== password.c: its SHA-256 instructions and the plain code"
bash "$here/sha.sh" > "$t/5" 2>&1; cat "$t/5"; check "$t/5" "SHA OK"
[ $bad = 0 ] && echo "PARTS OK" || echo "PARTS FAILED"
exit $bad
