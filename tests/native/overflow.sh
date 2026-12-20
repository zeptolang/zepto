#!/bin/sh
# Stack overflow in native programs, on Linux (bin/dx) or macOS (the host), from the working copy:
#   tests/native/overflow.sh path/to/zepto          (a compiler for the system it runs on)
# Checks the message, the bounded lines "at file:line in fn" and status 2 of an endless recursion,
# that try does not catch it, the signal handler for runtime code that reaches the guard
# (ZEPTO_STACK_MB=8), and the unwinding to rt_route_frame that web.c's routes get (ZEPTO_ROUTE_TEST=1:
# main runs three times as a route; each overflow comes back as "stack overflow" and the next round
# runs on the same stack). Ends with OVERFLOW OK or OVERFLOW FAILED.
[ -x "$1" ] || { echo "usage: tests/native/overflow.sh path/to/zepto"; exit 2; }
zepto=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
here=$(cd "$(dirname "$0")" && pwd)/overflow
t=$(mktemp -d) && trap 'rm -r "$t"' EXIT
bad=0
fail() { echo "FAIL $*"; bad=1; }
msg="fatal error: stack overflow (the calls are nested deeper than the stack of 1 GB allows)"
for p in endless in_try deep_print; do "$zepto" build --native "$here/$p.zepto" -o "$t/$p" || fail "build $p"; done

"$t/endless" > "$t/out" 2> "$t/err"; s=$?
[ $s = 2 ] || fail "endless: exit status $s"
[ "$(cat "$t/out")" = start ] || fail "endless: stdout $(head -c 200 "$t/out")"
[ "$(sed -n 1p "$t/err")" = "to stderr first" ] && [ "$(sed -n 2p "$t/err")" = "$msg" ] || fail "endless: $(head -2 "$t/err")"
[ "$(grep -c '^    at endless.zepto:4 in inf$' "$t/err")" = 11 ] || fail "endless: lines of inf: $(grep -c 'in inf' "$t/err")"
grep -q '^    \.\.\. [0-9]* more calls$' "$t/err" || fail "endless: no count of the calls between"
[ "$(tail -1 "$t/err")" = "    at endless.zepto:10 in main" ] || fail "endless: last line $(tail -1 "$t/err")"
[ "$(wc -l < "$t/err")" -eq 15 ] || fail "endless: $(wc -l < "$t/err") lines of stderr"

ZEPTO_STACK_MB=64 "$t/in_try" > "$t/out" 2> "$t/err"; s=$?
[ $s = 2 ] && [ "$(cat "$t/out")" = before ] && [ "$(head -1 "$t/err")" = "$msg" ] || fail "in_try: status $s, $(cat "$t/out") $(head -1 "$t/err")"

"$t/deep_print" > "$t/out" 2> "$t/err"; s=$?
[ $s = 0 ] && [ "$(cat "$t/out")" = "built
4088893" ] || fail "deep_print with 1 GB: status $s"
ZEPTO_STACK_MB=8 "$t/deep_print" > "$t/out" 2> "$t/err"; s=$?
[ $s = 2 ] && [ "$(cat "$t/out")" = built ] && [ "$(head -1 "$t/err")" = "$msg" ] || fail "deep_print with 8 MB: status $s, $(head -2 "$t/err")"
grep -q '^    at deep_print.zepto:9 in show$' "$t/err" && [ "$(tail -1 "$t/err")" = "    at deep_print.zepto:18 in main" ] || fail "deep_print: lines $(cat "$t/err")"

ZEPTO_ROUTE_TEST=1 ZEPTO_STACK_MB=64 "$t/in_try" > "$t/out" 2> "$t/err"; s=$?
[ $s = 0 ] || fail "route test: exit status $s"
[ "$(grep -c '^before$' "$t/out")" = 3 ] && ! grep -q 'caught\|after' "$t/out" || fail "route test: stdout $(cat "$t/out")"
for n in 1 2 3; do
    grep -q "^route: 500 after stack overflow (overflows $n, try none)$" "$t/err" || fail "route test: round $n: $(cat "$t/err" | head -20)"
done
[ "$(grep -c '^    at in_try.zepto:6$' "$t/err")" = 33 ] && [ "$(grep -c '^    at in_try.zepto:12$' "$t/err")" = 3 ] || fail "route test: lines $(head -16 "$t/err")"
ZEPTO_ROUTE_TEST=1 "$t/deep_print" > "$t/out" 2> "$t/err"; s=$?
[ $s = 0 ] && [ "$(grep -c '^route: returned$' "$t/err")" = 3 ] || fail "route test of a program that returns: status $s"

[ $bad = 0 ] && echo "OVERFLOW OK" || echo "OVERFLOW FAILED"
exit $bad
