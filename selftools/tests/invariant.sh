#!/bin/bash
# Tests of `invariant "name" { ... }`: it runs after every `call` of a test, a program without tests is explored
# with it (tests/bad/invariant.zepto, in explore.sh), and a build is the same with and without it.
#   selftools/tests/invariant.sh   (needs build/zc)
cd "$(dirname "$0")/../.." || exit 1
t=$(mktemp -d) || exit 1
trap 'rm -rf "$t"' EXIT
bad=0
check() { if [ "$2" = "$3" ]; then echo "ok   $1"; else echo "FAIL $1: $2, not $3"; bad=1; fi; }

mkdir "$t/a" "$t/b"
sed '/^#/d' selftools/tests/bad/invariant.zepto >"$t/a/main.zepto"
cat >"$t/a/tests.zepto" <<'T'
test "a small move" {
    call("POST", "/accounts", body={"name": "a"})
    call("POST", "/accounts", body={"name": "b"})
    assert call("POST", "/move", body=Move("a", "b", 5)).status == 204
}

test "a large move" {
    call("POST", "/accounts", body={"name": "a"})
    call("POST", "/accounts", body={"name": "b"})
    call("POST", "/move", body=Move("a", "b", 1005))
}

test "rows of the test itself" {
    Account.add(name="c", cents=-1)
    assert Account.count() == 1
}
T
build/zc test "$t/a" -o "$t/test" && "$t/test" >"$t/out" 2>&1
check "one test fails" "$(grep -c '^FAIL' "$t/out")" 1
check "it is the large move" "$(grep '^FAIL' "$t/out" | sed 's/.*  //')" "a large move"
check "it says why" "$(grep -c 'assert a.cents >= 0' "$t/out")" 1
check "it says after what" "$(grep -c 'last call: POST /move' "$t/out")" 1

awk '/^invariant /{skip=1} !skip{print} /^}/{skip=0}' "$t/a/main.zepto" >"$t/b/main.zepto"
build/zc build "$t/a/main.zepto" -o "$t/x" && build/zc build "$t/b/main.zepto" -o "$t/y"
size() { wc -c <"$1" | tr -d ' '; }
check "a build has nothing of it" "$(size "$t/x")" "$(size "$t/y")"

printf 'invariant "x" {\n    assert 1 == 1\n}\n\ninvariant "x" {\n    assert 1 == 1\n}\n\nfn main() {\n    print(1)\n}\n' >"$t/twice.zepto"
check "two of one name" "$(build/zc check "$t/twice.zepto" 2>&1 | grep -c 'are called "x"')" 1
printf 'fn main() {\n    let invariant = 3\n    print(invariant)\n}\n\nfn invariant(x: int) -> int {\n    return x\n}\n' >"$t/free.zepto"
check "the word stays free" "$(build/zc check "$t/free.zepto" 2>&1 | wc -c | tr -d ' ')" 0
build/zc fmt "$t/twice.zepto" >"$t/fmt" && check "the formatter keeps it" "$(cmp "$t/fmt" "$t/twice.zepto" && echo same)" same
exit $bad
