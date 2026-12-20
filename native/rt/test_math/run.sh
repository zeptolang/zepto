#!/bin/sh
# Checks native/rt/math.c against Go's math package, bit for bit. Run in the dev container from the
# working copy:  bin/heavy sh native/rt/test_math/run.sh [inputs per function, default 2000000] [seed, default 1]
#  1. math.c compiles with the flags of the runtime blob, with no undefined symbols and no
#     absolute (data) relocations;
#  2. gen.go computes Go's results for >= N inputs per function and streams them into harness.c,
#     which links that very math.o and compares bit patterns.
# Ends with MATH OK or MATH FAILED.
here=$(cd "$(dirname "$0")" && pwd)
n=${1:-2000000}
seed=${2:-1}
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
(cd "$here" && CGO_ENABLED=0 go build -o "$t/gen" gen.go) || fail "gen.go does not build"

# The pipe's status is that of the harness; gen's failure shows up as a short or empty stream.
{ "$t/gen" -n "$n" -seed "$seed" || echo "gen failed" >&2; } | "$t/harness"
