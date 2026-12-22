#!/bin/sh
# Compares what `zepto check` and `self check` answer to bad command lines and to paths that cannot be read:
# missing files, empty folders, files and folders without permission to read, a file used as a folder, and
# missing, unknown or extra arguments. Prints "env: N of M match"; exit code 1 if any differ.
#   usage: self/tests/env.sh ZEPTO SELF     (diff.sh runs it as the stage `env`)
zepto=$1 self=$2
t=$(mktemp -d) && trap 'chmod -R u+rwx "$t"; rm -rf "$t"' EXIT
mkdir "$t/empty" "$t/noread" "$t/subnoread" "$t/subnoread/sub"
echo 'fn main() {}' > "$t/subnoread/main.zepto"
echo 'fn main() {}' > "$t/noperm.zepto"
chmod 000 "$t/noperm.zepto" "$t/noread" "$t/subnoread/sub"
mkdir "$t/brokenlink" && echo 'fn main() {}' > "$t/brokenlink/main.zepto" && ln -s nope.zepto "$t/brokenlink/x.zepto"
mkdir "$t/dirlink" "$t/other" && echo 'fn main() { helper() }' > "$t/dirlink/main.zepto" && echo 'fn helper() {}' > "$t/other/lib.zepto" && ln -s ../other "$t/dirlink/linked"
n=0 same=0
for args in "check $t/nope.zepto" "check $t/empty" "check $t/noperm.zepto" "check $t/noread" "check $t/subnoread" \
    "check $t/noperm.zepto/x" "check" "check a b" "check -x a" "check --json" "check -o a" "check --json $t/nope.zepto" \
    "check $t/empty/" "check $t/./empty" "check $t/brokenlink" "check $t/dirlink"; do
    n=$((n + 1))
    "$zepto" $args > "$t/want" 2>&1; echo "exit $?" >> "$t/want"
    "$self" $args > "$t/got" 2>&1; echo "exit $?" >> "$t/got"
    # the usage of the Go compiler does not have the fix in the JSON
    sed -e 's/, and where the repair is certain fix: text goes in place$//' -e '/^ *of what stands from line:col up to end_line:end_col$/d' "$t/got" > "$t/got.go" && mv "$t/got.go" "$t/got"
    if cmp -s "$t/want" "$t/got"; then same=$((same + 1)); else echo "--- env differs: $args (< go, > self)"; diff "$t/want" "$t/got" | head -8; fi
done
echo "env: $same of $n match"
[ $same = $n ]
