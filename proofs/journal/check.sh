#!/bin/sh
# check.sh [FOLDER]: the proofs of this folder, and all small runs of its model. Ends with 0 only if every theorem is checked, rests on nothing
# but Lean's three axioms, and the small runs find what they must find and nothing else. LONG=long: also the runs that take a minute.
cd "${1:-$(dirname "$0")}" || exit 2
PROOFS=${PROOFS:-"Model Walk Theorems Today Small SmallMain"} MAIN=${MAIN:-"Walk Model Small SmallMain"} THEOREMS=${THEOREMS:-14}
mkdir -p build; log=build/check.log
files() { # FILE...: checked one after another, each with its own log
    for f; do
        if grep -n -w -E 'sorry|axiom|native_decide|implemented_by|extern|unsafe|unsafeCast|skipKernelTC' "$f.lean"; then echo "$f.lean: a word that has no place in a proof"; return 1; fi
        sh ../journal/lean.sh "$f.lean" > "build/$f.log" 2>&1 || { tail -20 "build/$f.log"; return 1; }
    done
}
group= jobs= all= # in PROOFS, + stands between files that can be checked side by side, and a comma waits for all before it
for f in $PROOFS ,; do case $f in
    + | ,) [ -z "$group" ] || { files $group & jobs="$jobs $!"; group=; }
        [ "$f" = + ] || { for j in $jobs; do wait "$j" || bad=1; done; jobs=; [ -z "$bad" ] || exit 1; } ;;
    *) group="$group $f" all="$all build/$f.log" ;;
esac; done
cat $all > "$log"
if grep -q -E 'error|sorry' "$log"; then grep -n -E -A3 'error|sorry' "$log"; exit 1; fi
n=$(grep -c 'depends on axioms' "$log")
bad=$(grep 'depends on axioms' "$log" | sed -e 's/.*axioms: \[//' -e 's/\]//' | tr ',' '\n' | tr -d ' ' | grep -v -x -E 'propext|Classical.choice|Quot.sound')
[ -z "$bad" ] || { echo "other axioms: $bad"; exit 1; }
[ "$n" = "$THEOREMS" ] || { echo "$n main theorems were reported, not $THEOREMS"; exit 1; }
grep 'depends on axioms' "$log" | sed "s/' depends.*//; s/^'/  proven: /"
code=${CODE:-../..} # the places in our code that README.md names, `file:name`, and the tests: are they still there?
grep -o -E '`[a-z_]+\.(c|h|zepto):[^`]+`' README.md | tr -d '`' | sort -u > build/places
while IFS=: read -r f name; do
    for d in native/rt selfgen; do [ ! -f "$code/$d/$f" ] || grep -q -F -w -e "$name" "$code/$d/$f" || { echo "README.md names $name in $f, which is not there"; exit 1; }; done
done < build/places
for f in $(grep -o -E '`(native|tests)/[a-z_/]+\.(py|sh)`' README.md | tr -d '`' | sort -u); do
    [ ! -d "$code/$(dirname "$f")" ] || [ -f "$code/$f" ] || { echo "README.md names $f, which is not there"; exit 1; }
done
set --; for f in $MAIN; do [ -f "$f.lean" ] && set -- "$@" "$f.lean" || set -- "$@" "../journal/$f.lean"; done
sh ../journal/lean.sh -o build/small "$@" >> "$log" 2>&1 || { tail -5 "$log"; exit 1; }
cap=$(d=$PWD; while [ "$d" != / ] && [ ! -x "$d/bin/memcap" ]; do d=$(dirname "$d"); done; [ -x "$d/bin/memcap" ] && echo "$d/bin/memcap")
if [ -n "$cap" ]; then "$cap" build/small "${MAX:-3000000}" $LONG > build/small.txt; else build/small "${MAX:-3000000}" $LONG > build/small.txt; fi
r=$?; grep -v '^      ' build/small.txt; exit $r
