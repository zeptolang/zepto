#!/bin/sh
# The programs of the compiler on macOS, on a Mac with Apple Silicon, from the working copy:
#   tests/native/macos.sh path/to/zepto
# They are checked with otool and codesign and run; numbers.zepto must print what its Linux build prints
# (numbers.out). Ends with MACOS OK or MACOS FAILED.
[ -x "$1" ] || { echo "usage: tests/native/macos.sh path/to/zepto"; exit 2; }
zepto=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
here=$(cd "$(dirname "$0")" && pwd)
t=$(mktemp -d) && trap 'rm -rf "$t"' EXIT
bad=0
fail() { echo "FAIL $*"; bad=1; }
# result PROG: its stdout, then the last line of its stderr and its exit status
result() { "$1" > "$t/out" 2> "$t/err"; s=$?; cat "$t/out"; echo "stderr: $(tail -1 "$t/err")"; echo "exit status: $s"; }

"$zepto" build "$here/numbers.zepto" -o "$t/numbers" || fail "build numbers.zepto"
otool -l "$t/numbers" > "$t/cmds" || fail "otool -l"
for c in LC_MAIN LC_DYLD_CHAINED_FIXUPS LC_CODE_SIGNATURE; do grep -q "$c" "$t/cmds" || fail "no $c"; done
codesign -v "$t/numbers" || fail "codesign -v"
result "$t/numbers" > "$t/got"
cmp -s "$t/got" "$here/numbers.out" || { fail "numbers.zepto"; diff "$t/got" "$here/numbers.out" | head -10; }
"$zepto" build "$here/numbers.zepto" -o "$t/again" && cmp -s "$t/numbers" "$t/again" || fail "two builds differ"

# 100,000 calls deep: programs run on a stack of 1 GB
cat > "$t/deep.zepto" <<'EOF'
fn depth(n: int) -> int {
    if n == 0 { return 0 }
    return depth(n - 1) + 1
}

fn main() {
    print(depth(100000))
}
EOF
"$zepto" build "$t/deep.zepto" -o "$t/deep" && [ "$("$t/deep")" = 100000 ] || fail "deep recursion"

# stack overflow: the message, the lines, the signal handler and the unwinding of routes
sh "$here/overflow.sh" "$zepto" > "$t/ovf" || { fail "overflow.sh"; cat "$t/ovf"; }

# --target writes for another system, and refuses one that is not supported
"$zepto" build --target linux/arm64 "$here/numbers.zepto" -o "$t/linux" &&
    [ "$(head -c 4 "$t/linux" | od -An -c | tr -d ' ')" = '177ELF' ] || fail "--target linux/arm64"
"$zepto" build --target windows/arm64 "$here/numbers.zepto" -o "$t/x" 2> "$t/err"; s=$?
[ $s = 2 ] && [ ! -e "$t/x" ] && grep -q '^zepto: `--target` needs a system: ' "$t/err" || fail "--target windows/arm64: status $s, $(head -1 "$t/err")"

[ $bad = 0 ] && echo "MACOS OK" || echo "MACOS FAILED"
exit $bad
