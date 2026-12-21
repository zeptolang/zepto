#!/bin/bash
# Explores small programs with known mistakes (bad/, the first lines say what must be found: "# expect: ...")
# and without (good/, examples/): each must give exactly these findings, and the same ones for the same seed.
#   bash selftools/tests/explore.sh [NAME...]     from the root of the repository, with build/zc
cd "$(dirname "$0")/../.." || exit 1
out=$(mktemp -d) || exit 1
trap 'rm -rf "$out"' EXIT
one() {
    f=$1
    n=$(basename "$f" .zepto)
    grep '^# expect: ' "$f"/main.zepto "$f" 2>/dev/null | sed 's/^.*# expect: //' | sort >"$out/$n.want"
    ./selftools/zt explore "$f" --requests 100000 --seed 7 >"$out/$n.txt" 2>&1
    echo "exit $?" >>"$out/$n.txt"
    grep '^ERROR\|^CHECK\|^NOTE\|error:' "$out/$n.txt" | sort >"$out/$n.is"
    if ! diff "$out/$n.want" "$out/$n.is" >"$out/$n.diff"; then
        echo "FAIL $n"; sed 's/^/    /' "$out/$n.diff"; touch "$out/failed"
    elif grep -q 'of .* tests above fail; \|do not compile' "$out/$n.txt"; then
        echo "FAIL $n: a printed test does not fail"; tail -5 "$out/$n.txt"; touch "$out/failed"
    else
        echo "ok   $n"
    fi
}
if [ $# = 0 ]; then set -- selftools/tests/bad/*.zepto selftools/tests/good/*.zepto examples/polls; fi
for f in "$@"; do
    one "$f" &
    while [ "$(jobs -r | wc -l)" -ge 4 ]; do sleep 0.1; done
done
wait
# the same seed, the same run: every line but the one with the time
f=selftools/tests/bad/login.zepto
for i in 1 2; do ./selftools/zt explore "$f" --requests 30000 --seed 3 | sed 's/ in [0-9]* ms.*searching)//' >"$out/same.$i"; done
if cmp -s "$out/same.1" "$out/same.2"; then echo "ok   same seed, same run"; else echo "FAIL same seed, same run"; touch "$out/failed"; fi
[ ! -e "$out/failed" ]
