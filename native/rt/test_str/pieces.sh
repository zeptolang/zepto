#!/bin/sh
# Builds pieces.c, sorts.c and out.c (the buffer of print in core.c) with the address and undefined behaviour sanitizers and runs them, on Linux and on a Mac.
#   native/rt/test_str/pieces.sh [CASES] [SEED]        the last line is PIECES AND SORTS OK or FAILED
cd "$(dirname "$0")" || exit 1
t=$(mktemp -d) || exit 1
trap 'rm -r -- "${t:?}"' EXIT
n=${1:-1000} seed=${2:-1}
b() { ${CC:-cc} -std=gnu11 -g -O1 -DZEPTO_RT_VISIBLE -D_FORTIFY_SOURCE=0 -fsanitize=address,undefined -fno-sanitize-recover=all -I.. "$@"; }
S="../str.c ../strings.c"
b pieces.c $S -o "$t/pieces" & p1=$!
b -DSB_COPY=3000 pieces.c $S -o "$t/slices" & p2=$!   # the pieces of texts over 3000 bytes stay slices
b sorts.c ../desc.c ../list.c $S -o "$t/sorts" & p3=$!
[ "$(uname)" = Darwin ] && gc=-dead_strip || gc=--gc-sections # of core.c only what print needs
b -ffunction-sections -Wl,$gc -Wno-pointer-to-int-cast out.c -lm -o "$t/out" & p4=$!
wait $p1 && wait $p2 && wait $p3 && wait $p4 && "$t/out" $((n * 20)) "$seed" && "$t/pieces" "$n" "$seed" && "$t/slices" "$n" "$seed" && "$t/sorts" "$n" "$seed" &&
    echo "PIECES AND SORTS OK" || { echo "PIECES AND SORTS FAILED"; exit 1; }
