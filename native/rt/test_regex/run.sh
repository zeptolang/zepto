#!/bin/sh
# Tests native/rt/regex.c against the answers of Go's regexp, on a Mac or on Linux:   native/rt/test_regex/run.sh
# random.gz (6,000 patterns and texts made at random, seed 1), files.gz (the patterns of Zepto programs), hostile.gz (patterns
# that are slow elsewhere) and bench.gz hold patterns already compiled, as the compiler puts them into a program, and what
# Go 1.27 found. The generator (in this folder of version 0.2.7) had compared 240,000 at random. How the compiler compiles them (compiler/ir/regex.zepto) is tested by the programs of tests/.
# The last line is REGEX OK or REGEX FAILED.
cd "$(dirname "$0")" || exit 1
status=0 b=../../../build/test_regex
mkdir -p "$b" && b=$(cd "$b" && pwd) || exit 1
failed() {
    echo "FAILED: $*"
    status=1
}
CC=${CC:-cc}
F="-std=gnu11 -DZEPTO_RT_VISIBLE -Wall -Wextra -Werror -I.."
$CC $F -O2 harness.c -o "$b/plain" && $CC $F -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all harness.c -o "$b/san" || { echo "REGEX FAILED"; exit 1; }
for c in random files hostile bench; do gzip -dc $c.gz >"$b/$c" || failed "$c.gz is damaged"; done
for c in random files; do
    for v in plain san; do
        printf '%s, %s: ' "$c" "$v"
        "$b/$v" <"$b/$c" || failed "$c $v"
    done
done
"$b/plain" <"$b/hostile" || failed "hostile"
"$b/san" quiet <"$b/hostile" || failed "hostile, sanitizers"
echo "one match with regex.c:"
"$b/plain" <"$b/bench"
[ $status -eq 0 ] && echo "REGEX OK" || echo "REGEX FAILED"
exit $status
