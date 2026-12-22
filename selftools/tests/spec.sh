#!/bin/bash
# Tests of `zepto spec`: without a path it prints SPEC.md; for examples/polls it prints tests/spec/polls.txt, twice
# the same; and for a program that shows everything it knows, tests/spec/all.txt.
#   selftools/tests/spec.sh [-u]   (needs build/zc, or $ZEPTO_ZC; -u writes the expected files anew)
cd "$(dirname "$0")/../.." || exit 1
zc=${ZEPTO_ZC:-$PWD/build/zc}
t=$(mktemp -d) || exit 1
trap 'rm -rf "$t"' EXIT
bad=0
"$zc" spec >"$t/sheet" && cmp -s "$t/sheet" SPEC.md && echo "ok   the language sheet" || { echo "FAIL the language sheet"; bad=1; }
for p in polls:examples/polls all:selftools/tests/spec/all.zepto; do
    n=${p%%:*} want=selftools/tests/spec/${p%%:*}.txt
    "$zc" spec "${p#*:}" >"$t/$n" 2>&1
    [ "$1" = -u ] && cp "$t/$n" "$want"
    if diff "$want" "$t/$n" >"$t/diff"; then echo "ok   $n"; else echo "FAIL $n"; cat "$t/diff"; bad=1; fi
done
exit $bad
