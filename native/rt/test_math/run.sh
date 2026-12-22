#!/bin/sh
# Checks native/rt/math.c against Go's math package, bit for bit, on Linux ARM64 with GCC:  sh native/rt/test_math/run.sh
#  1. math.c compiles with the flags of the runtime blob, with no undefined symbols and no
#     absolute (data) relocations;
#  2. harness.c links that very math.o and compares bit patterns with cases.gz: what Go 1.27 gave for 3,600 to 5,200
#     chosen inputs per function (corners, neighbours of powers of two, multiples of pi), and 155 random ones that show
#     a wrong constant which the others do not. Of 273 constants with one wrong bit this finds 216; the others
#     change no answer in 100,000 random inputs per function. The generator (test_math/gen.go) is in the history
#     (../../../README.md, "Code"); before that math.c was compared with 2 million inputs per function.
# Ends with MATH OK or MATH FAILED.
here=$(cd "$(dirname "$0")" && pwd)
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT INT TERM
fail() { echo "$1"; echo "MATH FAILED"; exit 1; }

FLAGS="-std=c11 -O2 -ffreestanding -fPIC -fvisibility=hidden -ffixed-x18 -ffp-contract=off -fno-stack-protector -fno-math-errno"
gcc $FLAGS -Wall -Wextra -Werror -c "$here/../math.c" -o "$t/math.o" || fail "math.c does not compile"
undef=$(nm -u "$t/math.o")
[ -z "$undef" ] || fail "math.o has undefined symbols: $undef"
abs=$(readelf -rW "$t/math.o" | grep -E 'R_AARCH64_(ABS|GLOB_DAT|JUMP_SLOT|RELATIVE)')
[ -z "$abs" ] || fail "math.o has absolute relocations: $abs"
echo "math.o: no undefined symbols, no absolute relocations"

gcc -std=c11 -O2 -ffp-contract=off -Wall -Wextra -Werror -c "$here/harness.c" -o "$t/harness.o" || fail "harness.c does not compile"
gcc -o "$t/harness" "$t/harness.o" "$t/math.o" || fail "harness does not link"

# The pipe's status is that of the harness; a damaged file shows up as a short or empty stream.
gzip -dc "$here/cases.gz" | "$t/harness"
