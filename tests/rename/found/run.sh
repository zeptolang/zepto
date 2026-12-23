#!/bin/sh
# run.sh PACKAGE [--release]   every program here and in ../compat (0.2.7 runs those) must print its .out; PACKAGE is an unpacked Zepto (bin/zepto, lib/zepto)
here=$(cd "$(dirname "$0")" && pwd)/; z="$1/bin/zepto"; rel=${2:-}; t=$(mktemp -d); trap 'rm -r -- "${t:?}"' EXIT; bad=0
echo 'fn main() { print("up") }' > "$t/up.zepto"; "$z" build $rel "$t/up.zepto" -o "$t/up" >"$t/log" 2>&1 && [ "$("$t/up")" = up ] || { cat "$t/log"; echo "NO RESULT: this Zepto does not build a trivial program"; exit 2; }
for f in "$here"*.zepto "$here"../compat/*.zepto; do
    n=$(basename "$f" .zepto); verb=build; grep -q '^test ' "$f" && verb=test
    if "$z" $verb $rel "$f" -o "$t/$n" >"$t/log" 2>&1; then "$t/$n" >"$t/out" 2>&1; code=$?; else code=build; cp "$t/log" "$t/out"; fi
    if cmp -s "$t/out" "${f%.zepto}.out"; then echo "ok    $n"; else bad=1; echo "WRONG $n ($code)"; head -c 300 "$t/out" | head -4 | sed 's/^/      /'; fi
done
exit $bad
