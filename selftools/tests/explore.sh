#!/bin/bash
# Explores small programs with known mistakes (bad/, the first lines say what must be found: "# expect: ...")
# and without (good/, examples/): each must give exactly these findings, and the same ones for the same seed.
#   bash selftools/tests/explore.sh [NAME...]     from the root of the repository, with build/zc or $ZEPTO_ZC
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

# a real key of this machine is in no output
DESK_KEY=real-key-of-this-machine TOKEN_HOURS=3 ./selftools/zt explore selftools/tests/bad/desk_key.zepto --requests 30000 >"$out/key.txt" 2>&1
if grep -q real-key "$out/key.txt" || ! grep -q '(1 of 1)' "$out/key.txt"; then
    echo "FAIL a key from the environment"; touch "$out/failed"
else
    echo "ok   a key from the environment"
fi
# a program that deletes and writes files: neither the search nor the tests that it prints touch them
mkdir "$out/disk"
echo keep >"$out/disk/a.txt"
cat >"$out/files.zepto" <<T
let started = clean()

fn clean() -> int {
    append_file("$out/disk/log.txt", "start")
    return 1
}

route POST "/clean" (keep: int = body) -> int {
    for f in list_dir("$out/disk") {
        remove_file("$out/disk/" + f)
    }
    write_file("$out/disk/log.txt", "cleaned")
    return 100 // keep
}

fn main() {
    serve(port=8080, data="data")
}
T
./selftools/zt explore "$out/files.zepto" --requests 5000 >"$out/files.txt" 2>&1
if [ "$(ls "$out/disk")" = a.txt ] && grep -q 'they were not run, because the program writes files' "$out/files.txt"; then
    echo "ok   files stay as they are"
else
    echo "FAIL files stay as they are"; cat "$out/files.txt"; touch "$out/failed"
fi
# a test that was printed before and stands in the program already
mkdir "$out/again"
cat >"$out/again/main.zepto" <<T
route GET "/share" (n: int) -> int {
    return 100 // n
}

test "explore: GET /share answers 500" {
    assert call("GET", "/share?n=0").status != 500
}

fn main() {
    serve(port=8080, data="data")
}
T
./selftools/zt explore "$out/again" --requests 5000 >"$out/again.txt" 2>&1
if grep -q '(1 of 1)' "$out/again.txt"; then
    echo "ok   a test that is there already"
else
    echo "FAIL a test that is there already"; cat "$out/again.txt"; touch "$out/failed"
fi
[ ! -e "$out/failed" ]
