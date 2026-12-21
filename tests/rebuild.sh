#!/bin/sh
# A program is built again while the old one runs: the old one goes on, and the new one starts. (macOS kills a program whose
# file was written over, Linux refuses to write it: zepto build must put a new file in its place.)
#   usage: tests/rebuild.sh path/to/zepto      the last line is REBUILD OK or REBUILD FAILED
zepto=$1 bad=0 t=$(mktemp -d) || exit 1
old=
trap '[ -z "$old" ] || kill $old 2> /dev/null; rm -rf "$t"' EXIT
say() { printf 'fn main() {\n    print("%s")\n    for line in read_lines() { print(line, "%s") }\n}\n' "$1" "$1" > "$t/p.zepto"; "$zepto" build "$t/p.zepto" -o "$t/p" || bad=1; }
mkfifo "$t/a"
say one
"$t/p" < "$t/a" > "$t/one" 2>&1 & old=$!
exec 3> "$t/a"
sleep 0.3
for v in two three four; do
    say $v
    "$t/p" < /dev/null > "$t/$v" 2>&1 || { echo "FAIL the program $v ended with status $?"; bad=1; }
    [ "$(cat "$t/$v")" = $v ] || { echo "FAIL the program $v said: $(cat "$t/$v")"; bad=1; }
done
echo still >&3; exec 3>&-
wait $old || { echo "FAIL the first program ended with status $?"; bad=1; }
old= # it is gone, and its number may belong to another program now
[ "$(cat "$t/one")" = "one
still one" ] || { echo "FAIL the first program said: $(cat "$t/one")"; bad=1; }
[ $bad = 0 ] && echo "REBUILD OK" || echo "REBUILD FAILED"
exit $bad
