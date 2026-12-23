#!/bin/sh
# check.sh [FOLDER]: the proofs of this folder, and all small runs of its model. Ends with 0 only if every theorem is checked, rests on nothing
# but Lean's three axioms, what they say is what claims.txt says, and the small runs find what they must find and nothing else, in as many states as
# claims.txt says. LONG=long: also the runs that take a minute; then there may be more small runs than claims.txt knows, nothing else.
cd "${1:-$(dirname "$0")}" || exit 2
PROOFS=${PROOFS:-"Model Walk , Theorems Today + Small , SmallMain + Replay ReplayMain"} MAIN=${MAIN:-"Walk Model Small SmallMain"}
SHOW=${SHOW:-"Fixes fixed Act step Repaired FrontToBack Reach Run RunInOrder Lost Back"} NAME=${NAME:-Journal} ELSEWHERE=${ELSEWHERE:-tests/native/fetch_stored.py} OPEN=${OPEN:-Journal} # definitions that the theorems speak of; with = its equations
for f in *.lean; do case " $PROOFS " in *" ${f%.lean} "*) ;; *) echo "$f: nobody checks it"; exit 1 ;; esac; done
mkdir -p build; log=build/check.log
files() { # FILE...: checked one after another, each with its own log
    for f; do
        mkdir -p "$(dirname "build/$f")"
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
bad=$(grep 'depends on axioms' "$log" | sed -e 's/.*axioms: \[//' -e 's/\]//' | tr ',' '\n' | tr -d ' ' | grep -v -x -E 'propext|Classical.choice|Quot.sound')
[ -z "$bad" ] || { echo "other axioms: $bad"; exit 1; }
names=$(sed -n -E "s/^'(.*)' (depends on|does not depend on any) axioms.*/\\1/p" "$log")
{ # what the theorems say, as Lean understands it
    grep -l '^#print axioms' *.lean | sed 's/\.lean$//; s/^/import /'; echo 'set_option pp.deepTerms true'; echo 'set_option pp.maxSteps 1000000'; echo "open $OPEN"
    for f in $SHOW; do case $f in *=) echo "#print equations $NAME.${f%=}" ;; *) echo "#print $NAME.$f" ;; esac; done; for f in $names; do echo "#check $f"; done
} > build/Claims.lean
sh ../journal/lean.sh build/Claims.lean > build/claims.txt || { tail -5 build/claims.txt; exit 1; }
for f in $names; do echo "  proven: $f"; done
code=${CODE:-../..} # the places in our code that README.md names, `file:name`, and the tests: are they still there?
grep -o -E '`[a-z_]+\.(c|h|zepto):[^`]+`' README.md | tr -d '`' | sort -u > build/places
elsewhere() { case " $ELSEWHERE " in *" $1 "*) ;; *) echo "README.md names $1, which is not there"; false ;; esac; } # what only other branches have
while IFS=: read -r f name; do
    there=; for d in native/rt compiler/ir; do if [ -f "$code/$d/$f" ]; then
        there=yes; grep -q -F -w -e "$name" "$code/$d/$f" || { echo "README.md names $name in $f, which is not there"; exit 1; }
    fi; done; [ "$there" ] || elsewhere "$f" || exit 1
done < build/places
for f in $(grep -o -E '`(native|tests)/[a-z_/]+\.(py|sh)`' README.md | tr -d '`' | sort -u); do
    [ -f "$code/$f" ] || elsewhere "$f" || exit 1
done
set --; for f in $MAIN; do [ -f "$f.lean" ] && set -- "$@" "$f.lean" || set -- "$@" "../journal/$f.lean"; done
sh ../journal/lean.sh -o build/small "$@" >> "$log" 2>&1 || { tail -5 "$log"; exit 1; }
cap=$(d=$PWD; while [ "$d" != / ] && [ ! -x "$d/bin/memcap" ]; do d=$(dirname "$d"); done; [ -x "$d/bin/memcap" ] && echo "$d/bin/memcap")
if [ -n "$cap" ]; then "$cap" build/small "${MAX:-3000000}" $LONG > build/small.txt; else build/small "${MAX:-3000000}" $LONG > build/small.txt; fi
r=$?; grep -v '^      ' build/small.txt; [ $r = 0 ] || exit $r
grep -E '^(ok|BAD) ' build/small.txt >> build/claims.txt # and which small runs there are, with the number of their states
diff claims.txt build/claims.txt > build/diff.txt || { [ "$LONG" ] && ! grep '^[<>]' build/diff.txt | grep -q -v '^> ok '; } || { cat build/diff.txt; echo "the claims have changed. If that is meant: cp build/claims.txt claims.txt, and read README.md again"; exit 1; }
