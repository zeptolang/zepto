#!/bin/sh
# Runs 20 programs built by the compiler ZC (for example K2, built by K1) and by `zepto build --native`
# (ZEPTO, if given; else only ZC), on this machine, and compares stdout, stderr and the exit status.
#   selfgen/tests/run20.sh ZC [ZEPTO]      (KEEP=DIR keeps stdout, stderr and status of each, to compare two machines)
zc=$1; zepto=$2
cd "$(dirname "$0")/../.." || exit 2
progs="tests/native/builtin_structs.zepto tests/native/consts.zepto tests/native/edge.zepto tests/native/fnvalue8.zepto
tests/native/json_fail.zepto tests/native/lists.zepto tests/native/more.zepto tests/native/numbers.zepto tests/native/objects.zepto
tests/native/rules.zepto tests/native/set_remove.zepto tests/native/stackargs.zepto tests/native/multi tests/basic.zepto
tests/big.zepto tests/cases.zepto tests/files_json.zepto tests/strings_fast.zepto tests/pythonic.zepto tests/dates.zepto"
t=$(mktemp -d)
same=0; n=0; bad=0
for p in $progs; do
    n=$((n + 1))
    rm -f "$t/a" "$t/b"  # macOS kills a signed executable that was rewritten in place (its pages are cached by file)
    "$zc" build "$p" -o "$t/a" || { echo "BUILD FAILED $p"; bad=1; continue; }
    in=/dev/null; [ -f "${p%.zepto}.in" ] && in="$PWD/${p%.zepto}.in"
    (cd "$t" && ./a < "$in" > out.a 2> err.a; echo $? > code.a)
    if [ -n "$KEEP" ]; then mkdir -p "$KEEP"; k=$(echo "$p" | tr / _); cat "$t/out.a" "$t/err.a" "$t/code.a" > "$KEEP/$k"; fi
    if [ -n "$zepto" ]; then
        "$zepto" build --native "$p" -o "$t/b" || { echo "REF FAILED $p"; bad=1; continue; }
        (cd "$t" && ./b < "$in" > out.b 2> err.b; echo $? > code.b)
        if cmp -s "$t/out.a" "$t/out.b" && cmp -s "$t/err.a" "$t/err.b" && cmp -s "$t/code.a" "$t/code.b"; then same=$((same + 1)); else echo "DIFFERENT $p"; bad=1; fi
    else
        echo "$p: exit $(cat "$t/code.a"), $(wc -c < "$t/out.a") bytes of output"
    fi
done
rm -r "$t"
[ -n "$zepto" ] && echo "run20: совпало $same из $n"
exit $bad
