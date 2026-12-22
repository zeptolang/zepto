#!/bin/bash
# zepto test --mutate on small programs with known gaps in their tests (mutate/, the first lines say what must go
# unnoticed: "# expect: ..."): exactly these are found, everything that is printed is as in PROGRAM.out (each change
# with what became of it), the tests that are printed compile in the program, and the same seed gives the same answer.
#   bash selftools/tests/mutate.sh [PROGRAM...]     from the root of the repository, with build/zc
#   bash selftools/tests/mutate.sh --write          writes the .out files again: look at the difference
cd "$(dirname "$0")/../.." || exit 1
out=$(mktemp -d) || exit 1
trap 'rm -rf "$out"' EXIT
zc=${ZEPTO_ZC:-build/zc}
write=
if [ "$1" = --write ]; then write=yes; shift; fi
export ZEPTO_RT="${ZEPTO_RT:-native/rt/rt_arm64.elf}"
bad() { echo "FAIL $1: $2"; touch "$out/failed"; }
one() {
    f=$1
    n=$(basename "$f" .zepto)
    "$zc" mutate "$f" -o "$out/$n" || { bad "$n" "does not build"; return; }
    mkdir "$out/in_$n"  # they run in an empty folder: files of the program are in memory, but real ones are seen too
    # 60 seconds at most: a broken tool may not end
    run() { (cd "$out/in_$n" && perl -e 'alarm 60; exec @ARGV' "$out/$n" "$@"); }
    run --all --trace >"$out/$n.txt" 2>&1
    code=$?
    if grep -q '^# expect: ' "$f"; then want=1; else want=0; fi
    [ $code = $want ] || bad "$n" "exit code $code instead of $want"
    grep '^# expect: ' "$f" | sed 's/^# expect: //' | sort >"$out/$n.want"
    {
        sed -n 's/^2 [^ ]* \([0-9] [a-z]*\) \([^|]*\) | \(.*\) |  *[0-9]*$/\1 \2: \3/p' "$out/$n.txt"
        sed -n 's/^[^ ]*:[0-9]*  \(.*\): no test runs it, or not this far: .*/not run: \1/p' "$out/$n.txt"
        sed -n 's/^LEFT OUT  .*zepto:[0-9]* \(.*\): assert .*/left out: \1/p' "$out/$n.txt"
    } | sort >"$out/$n.is"
    sed -E 's/, [0-9]+ ms\)$/)/; s/^base [0-9]+ ms, //' "$out/$n.txt" >"$out/$n.out"
    if [ -n "$write" ]; then cp "$out/$n.out" "${f%.zepto}.out"; fi
    diff "${f%.zepto}.out" "$out/$n.out" >"$out/$n.diff" || { bad "$n" "not the output of $n.out"; head -20 "$out/$n.diff" | sed 's/^/    /'; }
    diff "$out/$n.want" "$out/$n.is" >"$out/$n.diff" || { bad "$n" "not what is expected"; sed 's/^/    /' "$out/$n.diff"; }
    { cat "$f"; sed -n '/^    test "/,/^    }$/p' "$out/$n.txt" | sed 's/^    //'; } >"$out/$n.more.zepto"
    "$zc" check "$out/$n.more.zepto" >"$out/$n.check" 2>&1 || { bad "$n" "a printed test does not compile"; head -20 "$out/$n.check"; }
    run --json >"$out/$n.json" 2>&1
    python3 - "$out/$n.json" "$out/$n.txt" <<'P' || bad "$n" "--json says something else"
import json, re, sys
r = json.load(open(sys.argv[1]))
t = re.search(r'^(\d+) changes?: (\d+) noticed, (\d+) not noticed .*, (\d+) where', open(sys.argv[2]).read(), re.M)
sys.exit([r["changes"], r["noticed"], r["unnoticed"], r["not_run"]] != [int(x) for x in t.groups()])
P
    for i in 1 2; do run --seed 5 --max 6 --json >"$out/$n.same.$i"; done
    cmp -s "$out/$n.same.1" "$out/$n.same.2" || bad "$n" "not the same twice"
    python3 - "$out/$n.same.1" "$out/$n.json" <<'P' || bad "$n" "--max 6 judges fewer than 6"
import json, sys
a, b = [json.load(open(p))["changes"] for p in sys.argv[1:]]
sys.exit(a < min(6, b))
P
    run --max x 2>/dev/null; [ $? = 2 ] || bad "$n" "exit code of --max x"
    [ -z "$(ls -A "$out/in_$n")" ] || bad "$n" "a real file was written"
    echo "done $n"
}
if [ $# = 0 ]; then set -- selftools/tests/mutate/*.zepto; fi
for f in "$@"; do
    one "$f" &
done
wait
printf 'fn main() {\n    print(1)\n}\n' >"$out/none.zepto"
"$zc" mutate "$out/none.zepto" -o "$out/none" 2>"$out/none.txt"
[ $? = 1 ] && grep -q 'has no `test' "$out/none.txt" || bad none "a program without tests"
"$zc" mutate 2>/dev/null; [ $? = 2 ] || bad usage "exit code"
[ ! -e "$out/failed" ] && echo "mutate: ok"
