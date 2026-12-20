#!/bin/sh
# Every finding of the fuzzer as a test that fails while the bug is there.
#   usage: tests/fuzz/found/run.sh path/to/zepto      prints "N of M reproduce"; exit 1 if any does
# The second line of each NN-name.zepto says what is expected:
#   # expect: output ...       `zepto run` prints NN-name.out (what Python prints, or what SPEC says)
#   # expect: stderr RE        the error message matches the regular expression RE
#   # expect: stderr-not RE    the error message does not match RE
#   # expect: fmt-same-check   (NN-fmt-*) `zepto check` has the same exit status before and after `zepto fmt`
# A crash, a hang or an internal compiler error (exit status 2 or more) always counts as reproduced.
# Files named NN-fmt-*.zepto are given to `zepto fmt` (on a copy) instead of `zepto run`.
[ -x "$1" ] || { echo "usage: tests/fuzz/found/run.sh path/to/zepto"; exit 2; }
zepto=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
cd "$(dirname "$0")" || exit 2
command -v timeout > /dev/null || timeout() { shift; "$@"; } # macOS has none
tmp=$(mktemp -d) && trap 'rm -rf "$tmp"' EXIT
n=0 bad=0
for f in [0-9]*.zepto; do
    n=$((n + 1))
    expect=$(sed -n 's/^# expect: //p' "$f" | head -1)
    case "$f" in
    *-fmt-*) cp "$f" "$tmp/fmt.zepto"; timeout 300 "$zepto" fmt "$tmp/fmt.zepto" > "$tmp/out" 2> "$tmp/err" < /dev/null ;;
    *) timeout 300 "$zepto" run "$f" > "$tmp/out" 2> "$tmp/err" < /dev/null ;;
    esac
    code=$?
    why=""
    case "$expect" in
    output*) cmp -s "$tmp/out" "${f%.zepto}.out" || why="prints $(head -c 200 "$tmp/out" | tr '\n' '|')" ;;
    "stderr-not "*) grep -Eq -- "${expect#stderr-not }" "$tmp/err" && why="message: $(head -1 "$tmp/err")" ;;
    "stderr "*) grep -Eq -- "${expect#stderr }" "$tmp/err" || why="message: $(head -1 "$tmp/err")" ;;
    fmt-same-check*)
        "$zepto" check "$f" > /dev/null 2>&1; c1=$?
        "$zepto" check "$tmp/fmt.zepto" > /dev/null 2>&1; c2=$?
        [ $c1 = $c2 ] || why="zepto check gives exit status $c1 before zepto fmt, $c2 after" ;;
    *) why="no '# expect:' line" ;;
    esac
    if [ $code -ge 2 ] && [ $code != 124 ] || grep -q "internal compiler error\|^panic:\|goroutine " "$tmp/err"; then
        why="exit status $code: $(grep -m1 -E 'internal|panic|error' "$tmp/err" | head -c 200)"
    fi
    [ $code = 124 ] && why="hangs"
    if [ -n "$why" ]; then
        bad=$((bad + 1))
        echo "REPRODUCES $f: $why"
    else
        echo "fixed      $f"
    fi
done
echo "$bad of $n reproduce"
[ $bad = 0 ]
