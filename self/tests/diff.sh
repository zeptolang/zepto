#!/bin/sh
# Compares what this compiler says about programs with what the frozen reference says (ZEPTO_REF: Zepto 0.2.6, whose front
# end was written in Go), on every program we have: the tests, the examples, self/, self/tests/_cases and the collected
# model programs. In the dev container:
#   ZEPTO_REF=path/to/zepto-026 bin/heavy self/tests/diff.sh path/to/zepto [STAGE...]      (default: all stages)
#   fmt      the files as `zepto fmt` rewrites them, and what it and `check` say about those it cannot read
#   mangled  the same on four spoiled copies of each file: without indentation, without spaces around `,` `=` `+` and
#            before `{`, with trailing spaces and blank lines, and with 'single quotes' and deeper indentation
#   check    the messages of `zepto check` and the exit code, also on the folders that are programs
#   json     the same for `zepto check --json`
#   env      self/tests/env.sh: bad command lines, paths that cannot be read
#   mutants  `check` on copies of the programs that compile, each spoiled at one place by self/tests/mutate.py
#            (MUTANTS=2 doubles their number; default 1, about 4,600)
# What the checker finds in programs without errors (conversions, the meaning of names) shows when they run:
# tests/native/diff.sh runs the same cases. Programs with `import go`, which only the reference has, are counted apart.
# Prints "STAGE: N of M match" and the first differences; every difference goes to build/diff-STAGE.txt. Exit code 1 if
# any differ; 3 if all are the same but the collected programs were not found, so the corpus was not complete.
# SAMPLE=N compares only about N of the files (spread over the whole list), for a quick look.
# Set BENCH to the folder of collected programs (zepto-bench/results); by default it is looked for next to the repository.
[ -x "$1" ] || { echo "usage: self/tests/diff.sh path/to/zepto [fmt|mangled|check|json|env|mutants ...]" >&2; exit 2; }
[ -f "$ZEPTO_REF" ] || { echo "no reference: ZEPTO_REF must name the program of Zepto 0.2.6 (it is '$ZEPTO_REF')" >&2; exit 2; }
zepto=$(cd "$(dirname "$1")" && pwd)/$(basename "$1"); shift
ref=$(cd "$(dirname "$ZEPTO_REF")" && pwd)/$(basename "$ZEPTO_REF")
cd "$(dirname "$0")/../.." || exit 2
stages=${*:-fmt mangled check json env mutants}
mkdir -p build
if [ -z "$BENCH" ]; then
    for b in ../zepto-bench/results ../../zepto-bench/results; do [ -d "$b" ] && BENCH=$b && break; done
fi
tmp=$(mktemp -d) && trap 'rm -rf "$tmp"' EXIT
{
    ls tests/*.zepto tests/fmt/messy.txt
    find examples tests/errors tests/files tests/testing tests/web tests/perf self -name '*.zepto' | sort
    [ -n "$BENCH" ] && find "$BENCH" -name '*.pith' | sort
} > "$tmp/all"
if [ -n "$SAMPLE" ]; then # every k-th file, so that about SAMPLE of them are compared
    awk -v n="$SAMPLE" -v t="$(wc -l < "$tmp/all")" 'BEGIN { k = int(t / n); if (k < 1) k = 1 } NR % k == 0' "$tmp/all" > "$tmp/files"
else
    cp "$tmp/all" "$tmp/files"
fi
partial=; [ -n "$BENCH" ] || partial=" (WITHOUT the collected programs: set BENCH)"
# programs of several files: every folder of tests/files, tests/testing, examples, and self
for d in tests/files/*/ tests/files/errors/*/ tests/testing/*/ examples/*/ self/tests/_cases/*/ self/; do echo "${d%/}"; done | grep -v '^tests/files/errors$' > "$tmp/folders"

# differs STAGE NAME: shows the first differences of $tmp/want and $tmp/got, and keeps all
differs() {
    { echo "--- $1 differs: $2 (< reference, > this compiler)"; diff "$tmp/want" "$tmp/got" | head -8; } > "$tmp/how"
    [ $((n - same - skipped)) -gt 3 ] || cat "$tmp/how"
    cat "$tmp/how" >> "build/diff-$1.txt"
}

# places FILE: what `zepto fmt` said, but of the messages about a file that cannot be read only the first place, which is
# all that the reference names. Its text is compared with `check`: at the end of a file `fmt` of 0.2.6 gives a wrong one
# (for a file that ends with `let x = (1 +`).
places() {
    awk -F: '/^files\/[0-9]+\.zepto:/ { if (!seen[$1]++) print $1 ":" $2 ":" $3; next } /^[^ ]/' "$1" > "$1.places"
    mv "$1.places" "$1"
}

# checks FILE NAME [--json]: `zepto check` of both; $tmp/got is what this compiler says
checks() {
    "$zepto" check $3 "$1" > "$tmp/got" 2>&1; echo "exit $?" >> "$tmp/got"
    if grep -qx 'self: not supported yet: Go packages' "$tmp/got"; then skipped=$((skipped + 1)); return; fi
    "$ref" check $3 "$1" > "$tmp/want" 2>&1; echo "exit $?" >> "$tmp/want"
    if cmp -s "$tmp/want" "$tmp/got"; then same=$((same + 1)); else differs $stage "$2"; fi
}

# formats STAGE: both format a folder of their own with the same files, N.zepto from line N of $tmp/names
formats() {
    for z in want got; do rm -rf "$tmp/$z.d"; mkdir "$tmp/$z.d"; cp -R "$tmp/in" "$tmp/$z.d/files"; done
    (cd "$tmp/want.d" && "$ref" fmt files) > "$tmp/want.said" 2>&1; echo "exit $?" >> "$tmp/want.said"
    (cd "$tmp/got.d" && "$zepto" fmt files) > "$tmp/got.said" 2>&1; echo "exit $?" >> "$tmp/got.said"
    places "$tmp/want.said"; places "$tmp/got.said"
    while IFS= read -r name; do
        n=$((n + 1))
        if cmp -s "$tmp/want.d/files/$n.zepto" "$tmp/got.d/files/$n.zepto"; then same=$((same + 1)); continue; fi
        cp "$tmp/want.d/files/$n.zepto" "$tmp/want"; cp "$tmp/got.d/files/$n.zepto" "$tmp/got"
        differs "$1" "$name"
    done < "$tmp/names"
    cmp -s "$tmp/want.said" "$tmp/got.said" || { cp "$tmp/want.said" "$tmp/want"; cp "$tmp/got.said" "$tmp/got"; n=$((n + 1)); differs "$1" "what \`zepto fmt\` says"; }
    sed -n 's/^files\/\([0-9]*\)\.zepto:.*/\1/p' "$tmp/got.said" > "$tmp/refused"
    while IFS= read -r i; do
        n=$((n + 1)); checks "$tmp/in/$i.zepto" "\`zepto check\` of $(sed -n "${i}p" "$tmp/names")"
    done < "$tmp/refused"
}

bad=0
for stage in $stages; do
    n=0 same=0 skipped=0
    rm -f "build/diff-$stage.txt"
    rm -rf "$tmp/in"; mkdir "$tmp/in"; : > "$tmp/names"
    case $stage in
    env)
        self/tests/env.sh "$ref" "$zepto" || bad=1
        continue ;;
    fmt)
        i=0
        while IFS= read -r f; do
            i=$((i + 1)); echo "$f" >> "$tmp/names"; cp "$f" "$tmp/in/$i.zepto"
        done < "$tmp/files"
        formats fmt ;;
    mangled)
        i=0
        while IFS= read -r f; do
            for k in a b c d; do
                i=$((i + 1)); echo "$f (spoiled copy $k)" >> "$tmp/names"
                case $k in
                a) sed 's/^[ 	]*//' "$f" ;;
                b) sed 's/, /,/g; s/ = /=/g; s/ + /+/g; s/ {$/{/; s/) {/){/g' "$f" ;;
                c) sed 's/$/   /; s/^\(.*\)$/\1\n/' "$f" ;;
                d) sed 's/"\([^"\\'"'"'{}]*\)"/'"'"'\1'"'"'/g; s/^\(    \)\(.*\)$/\1\1\2/' "$f" ;;
                esac > "$tmp/in/$i.zepto"
            done
        done < "$tmp/files"
        formats mangled ;;
    check | json | mutants)
        cat "$tmp/files" "$tmp/folders" > "$tmp/list"
        if [ $stage = mutants ]; then
            rm -rf "$tmp/mut"
            python3 self/tests/mutate.py "$zepto" "$tmp/mut" "@$tmp/files" > /dev/null || { echo "mutate.py failed"; exit 2; }
            ls "$tmp"/mut/*.zepto > "$tmp/list"
        fi
        j=; [ $stage != json ] || j=--json
        while IFS= read -r f; do
            n=$((n + 1)); checks "$f" "$f" $j
        done < "$tmp/list" ;;
    *) echo "diff.sh: no stage $stage" >&2; exit 2 ;;
    esac
    apart=; [ $skipped = 0 ] || apart="; $skipped of $n declare \`import go\` and are counted apart"
    echo "$stage: $same of $((n - skipped)) match$apart$partial"
    [ $n -gt 0 ] && [ $same = $((n - skipped)) ] || bad=1
done
if [ $bad = 0 ] && [ -z "$BENCH" ]; then
    echo "INCOMPLETE: all the same, but zepto-bench/results was not found (set BENCH), so the collected programs were not compared"
    exit 3
fi
exit $bad
