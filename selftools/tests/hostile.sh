#!/bin/bash
# Tests of `zepto test --hostile`: a program with known mistakes (tests/hostile/bad.zepto) must fail under exactly
# the conditions that its `# expect:` lines name, and examples/polls under none.
#   selftools/tests/hostile.sh   (needs build/zc, or $ZEPTO_ZC)
cd "$(dirname "$0")/../.." || exit 1
zc=${ZEPTO_ZC:-$PWD/build/zc}
t=$(mktemp -d) || exit 1
trap 'rm -rf "$t"' EXIT
bad=0
say() { echo "$1"; [ "${1%% *}" = ok ] || bad=1; }

"$zc" hostile selftools/tests/hostile/bad.zepto -o "$t/bad" || exit 1
"$t/bad" --ms 60000 >"$t/bad.txt" 2>&1
[ $? = 1 ] && say "ok   exit 1 with failures" || say "FAIL exit code of bad.zepto"
grep '^# expect: ' selftools/tests/hostile/bad.zepto | sed 's/^# expect: //' >"$t/want"
while IFS= read -r w; do
    a=${w%% \* *} b=${w##* \* }
    line=$(grep -F -- "$a" "$t/bad.txt" | grep -v '^    ' | tail -1)
    case "$line" in *"$b"*) ;; *) say "FAIL expected: $w; got: $line" ;; esac
done <"$t/want"
grep -q 'harness.zepto' "$t/bad.txt" && say "FAIL the harness shows in the output"
[ $bad = 0 ] && say "ok   bad: $(wc -l <"$t/want" | tr -d ' ') lines as expected"

"$t/bad" no-such-name >"$t/none.txt" 2>&1 && say "FAIL a name that no test has" || say "ok   a name that no test has"
ZEPTO_ZC=$zc selftools/zt test --hostile selftools/tests/hostile/bad.zepto import >"$t/one.txt" 2>&1
grep -q '^1 test passes' "$t/one.txt" && say "ok   one test by its name" || say "FAIL one test by its name"

"$zc" hostile examples/polls -o "$t/polls" && "$t/polls" --ms 60000 >"$t/polls.txt" 2>&1 &&
    ! grep -q '^FAIL\|^500' "$t/polls.txt" && say "ok   polls" || { say "FAIL polls"; cat "$t/polls.txt"; }
exit $bad
