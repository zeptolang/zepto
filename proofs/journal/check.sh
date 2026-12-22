#!/bin/sh
# check.sh [FOLDER]: the proofs of this folder, and all small runs of its model. Ends with 0 only if every theorem is checked, rests on nothing
# but Lean's three axioms, and the small runs find what they must find and nothing else. LONG=long: also the runs that take a minute.
cd "${1:-$(dirname "$0")}" || exit 2
PROOFS=${PROOFS:-"Model Walk Theorems Today Small SmallMain"} MAIN=${MAIN:-"Walk Model Small SmallMain"} THEOREMS=${THEOREMS:-14}
mkdir -p build; log=build/check.log; : > "$log"
for f in $PROOFS; do
    if grep -n -w -E 'sorry|axiom|native_decide|implemented_by|extern|unsafe|unsafeCast|skipKernelTC' "$f.lean"; then echo "$f.lean: a word that has no place in a proof"; exit 1; fi
    sh ../journal/lean.sh "$f.lean" >> "$log" 2>&1 || { tail -20 "$log"; exit 1; }
done
if grep -q -E 'error|sorry' "$log"; then grep -n -E -A3 'error|sorry' "$log"; exit 1; fi
n=$(grep -c 'depends on axioms' "$log")
bad=$(grep 'depends on axioms' "$log" | sed -e 's/.*axioms: \[//' -e 's/\]//' | tr ',' '\n' | tr -d ' ' | grep -v -x -E 'propext|Classical.choice|Quot.sound')
[ -z "$bad" ] || { echo "other axioms: $bad"; exit 1; }
[ "$n" = "$THEOREMS" ] || { echo "$n main theorems were reported, not $THEOREMS"; exit 1; }
grep 'depends on axioms' "$log" | sed "s/' depends.*//; s/^'/  proven: /"
set --; for f in $MAIN; do [ -f "$f.lean" ] && set -- "$@" "$f.lean" || set -- "$@" "../journal/$f.lean"; done
sh ../journal/lean.sh -o build/small "$@" >> "$log" 2>&1 || { tail -5 "$log"; exit 1; }
cap=$(d=$PWD; while [ "$d" != / ] && [ ! -x "$d/bin/memcap" ]; do d=$(dirname "$d"); done; [ -x "$d/bin/memcap" ] && echo "$d/bin/memcap")
if [ -n "$cap" ]; then "$cap" build/small "${MAX:-3000000}" $LONG > build/small.txt; else build/small "${MAX:-3000000}" $LONG > build/small.txt; fi
r=$?; grep -v '^      ' build/small.txt; exit $r
