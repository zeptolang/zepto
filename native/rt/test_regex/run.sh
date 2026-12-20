#!/bin/sh
# Tests native/rt/regex.c and test_regex/program.go against Go's regexp.
#   native/rt/test_regex/run.sh        on the Mac: clang and the sanitizers here, Go in the container through DX
#                                      (default ../../../../bin/dx); in the container: DX= native/rt/test_regex/run.sh
# RX_N (default 240000) is the number of random pairs, RX_SEED (default 1) picks them, RX_DIRS are more folders with
# programs whose patterns are tried. The last line is REGEX OK or REGEX FAILED.
cd "$(dirname "$0")" || exit 1
dx=${DX-$(cd ../../../../bin && pwd)/dx}
box() { if [ -n "$dx" ]; then "$dx" "$@"; else "$@"; fi; }
n=${RX_N:-240000} seed=${RX_SEED:-1} status=0
b=../../../build/test_regex
mkdir -p "$b/gen" && b=$(cd "$b" && pwd) || exit 1
failed() {
    echo "FAILED: $*"
    status=1
}
CC=${CC:-cc}
F="-std=gnu11 -DZEPTO_RT_VISIBLE -Wall -Wextra -Werror -I.."
$CC $F -O2 harness.c -o "$b/plain" && $CC $F -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all harness.c -o "$b/san" || { echo "REGEX FAILED"; exit 1; }

if [ -z "$SKIP_GO" ]; then # SKIP_GO=1: the cases of the last run again (breaks.sh)
    for f in gen.go program.go; do grep -v '^//go:build' $f >"$b/gen/$f"; done
    python3 patterns.py ../../../tests ../../../examples ${RX_DIRS:+"$RX_DIRS"} >"$b/patterns"
    echo "$(wc -l <"$b/patterns" | tr -d ' ') patterns of programs"
    (cd "$b/gen" && box go build -o ../rxgen gen.go program.go) && box "$b/rxgen" random "$n" "$seed" >"$b/random" &&
        box "$b/rxgen" files "$b/patterns" "$seed" >"$b/files" && box "$b/rxgen" hostile >"$b/hostile" && box "$b/rxgen" bench >"$b/bench" || failed "no cases"
fi
for c in random files; do
    for v in plain san; do
        printf '%s, %s: ' "$c" "$v"
        "$b/$v" <"$b/$c" || failed "$c $v"
    done
done
"$b/plain" <"$b/hostile" || failed "hostile"
"$b/san" quiet <"$b/hostile" || failed "hostile, sanitizers"
if [ -z "$SKIP_GO" ]; then
    echo "one match with regex.c:"
    "$b/plain" <"$b/bench"
    echo "one match with Go:"
    box "$b/rxgen" gobench
fi
[ $status -eq 0 ] && echo "REGEX OK" || echo "REGEX FAILED"
exit $status
