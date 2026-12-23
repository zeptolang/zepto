#!/bin/sh
# Compares what `zepto check` of the frozen reference and of this compiler answer to bad command lines and to paths
# that cannot be read: missing files, empty folders, files and folders without permission to read, a file used as a folder, and
# missing, unknown or extra arguments. The usage itself is left out: each version has lines of its own
# (and `zepto check` alone, where only this version says what is missing).
# Prints "env: N of M match"; exit code 1 if any differ.
#   usage: compiler/front/tests/env.sh REFERENCE ZEPTO     (diff.sh runs it as the stage `env`)
ref=$1 zepto=$2
t=$(mktemp -d) && trap 'chmod -R u+rwx "$t"; rm -rf "$t"' EXIT
mkdir "$t/empty" "$t/noread" "$t/subnoread" "$t/subnoread/sub"
echo 'fn main() {}' > "$t/subnoread/main.zepto"
echo 'fn main() {}' > "$t/noperm.zepto"
chmod 000 "$t/noperm.zepto" "$t/noread" "$t/subnoread/sub"
mkdir "$t/brokenlink" && echo 'fn main() {}' > "$t/brokenlink/main.zepto" && ln -s nope.zepto "$t/brokenlink/x.zepto"
mkdir "$t/dirlink" "$t/other" && echo 'fn main() { helper() }' > "$t/dirlink/main.zepto" && echo 'fn helper() {}' > "$t/other/lib.zepto" && ln -s ../other "$t/dirlink/linked"
n=0 same=0
for args in "check $t/nope.zepto" "check $t/empty" "check $t/noperm.zepto" "check $t/noread" "check $t/subnoread" \
    "check $t/noperm.zepto/x" "check a b" "check -x a" "check --json" "check -o a" "check --json $t/nope.zepto" \
    "check $t/empty/" "check $t/./empty" "check $t/brokenlink" "check $t/dirlink"; do
    n=$((n + 1))
    "$ref" $args > "$t/want" 2>&1; echo "exit $?" >> "$t/want"
    "$zepto" $args > "$t/got" 2>&1; echo "exit $?" >> "$t/got"
    for f in want got; do sed '/^usage:$/,/^PATH is /d' "$t/$f" > "$t/$f.said"; done
    if cmp -s "$t/want.said" "$t/got.said"; then same=$((same + 1)); else echo "--- env differs: $args (< reference, > this compiler)"; diff "$t/want.said" "$t/got.said" | head -8; fi
done
echo "env: $same of $n match"
[ $same = $n ]
