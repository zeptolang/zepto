#!/bin/sh
# Compares what this compiler says about programs with what the frozen reference says (ZEPTO_REF: Zepto 0.2.6, whose front
# end was written in Go), on every program we have: the tests, the examples, compiler/front/, compiler/front/tests/_cases and the collected
# model programs. In the dev container:
#   ZEPTO_REF=path/to/zepto-026 bin/heavy compiler/front/tests/diff.sh path/to/zepto [STAGE...]      (default: all stages)
#   fmt      the files as `zepto fmt` rewrites them, and what it and `check` say about those it cannot read
#   mangled  the same on four spoiled copies of each file: without indentation, without spaces around `,` `=` `+` and
#            before `{`, with trailing spaces and blank lines, and with 'single quotes' and deeper indentation
#   check    the messages of `zepto check` and the exit code, also on the folders that are programs
#   json     the same for `zepto check --json`
#   env      compiler/front/tests/env.sh: bad command lines, paths that cannot be read
#   mutants  `check` on copies of the programs that compile, each spoiled at one place by compiler/front/tests/mutate.py
#            (MUTANTS=2 doubles their number; default 1, about 4,600)
# What the checker finds in programs without errors (conversions, the meaning of names) shows when they run:
# tests/native/diff.sh runs the same cases. Programs with `import go`, which only the reference has, are counted apart.
# Prints "STAGE: N of M match" and the first differences; every difference goes to build/diff-STAGE.txt. Exit code 1 if
# any differ; 3 if all are the same but the collected programs were not found, so the corpus was not complete.
# SAMPLE=N compares only about N of the files (spread over the whole list), for a quick look.
# Set BENCH to the folder of collected programs (zepto-bench/results); by default it is looked for next to the repository.
[ -x "$1" ] || { echo "usage: compiler/front/tests/diff.sh path/to/zepto [fmt|mangled|check|json|env|mutants ...]" >&2; exit 2; }
[ -f "$ZEPTO_REF" ] || { echo "no reference: ZEPTO_REF must name the program of Zepto 0.2.6 (it is '$ZEPTO_REF')" >&2; exit 2; }
zepto=$(cd "$(dirname "$1")" && pwd)/$(basename "$1"); shift
zc=$(dirname "$(dirname "$zepto")")/lib/zepto/zc
ref=$(cd "$(dirname "$ZEPTO_REF")" && pwd)/$(basename "$ZEPTO_REF")
cd "$(dirname "$0")/../../.." || exit 2
stages=${*:-fmt mangled check json env mutants}
mkdir -p build
if [ -z "$BENCH" ]; then
    for b in ../zepto-bench/results ../../zepto-bench/results; do [ -d "$b" ] && BENCH=$b && break; done
fi
tmp=$(mktemp -d) && trap 'rm -rf "$tmp"' EXIT
{
    ls tests/*.zepto tests/fmt/messy.txt
    find examples tests/errors tests/files tests/testing tests/web tests/perf compiler/front -name '*.zepto' | sort
    [ -n "$BENCH" ] && find "$BENCH" \( -name '*.pith' -o -name main.zepto \) | sort
} > "$tmp/all"
if [ -n "$SAMPLE" ]; then # every k-th file, so that about SAMPLE of them are compared
    awk -v n="$SAMPLE" -v t="$(wc -l < "$tmp/all")" 'BEGIN { k = int(t / n); if (k < 1) k = 1 } NR % k == 0' "$tmp/all" > "$tmp/files"
else
    cp "$tmp/all" "$tmp/files"
fi
partial=; [ -n "$BENCH" ] || partial=" (WITHOUT the collected programs: set BENCH)"
# programs of several files: every folder of tests/files, tests/testing, examples, and compiler/front
for d in tests/files/*/ tests/files/errors/*/ tests/testing/*/ examples/*/ compiler/front/tests/_cases/*/ compiler/front/; do echo "${d%/}"; done | grep -v '^tests/files/errors$' > "$tmp/folders"

# differs STAGE NAME: shows the first differences of $tmp/want and $tmp/got, and keeps all
differs() {
    { echo "--- $1 differs: $2 (< reference, > this compiler)"; diff "$tmp/want" "$tmp/got" | head -8; } > "$tmp/how"
    [ $((n - same - skipped - new)) -gt 3 ] || cat "$tmp/how"
    cat "$tmp/how" >> "build/diff-$1.txt"
}

# places FILE: what `zepto fmt` said, but of the messages about a file that cannot be read only the first place, which is
# all that the reference names, and nothing about a program with `import go`. Its text is compared with `check`: at the end of a file `fmt` of 0.2.6 gives a wrong one
# (for a file that ends with `let x = (1 +`).
places() {
    awk -F: '/^files\/[0-9]+\.zepto:/ { if (!seen[$1]++) print $1 ":" $2 ":" $3; next } /^[^ ]/ && !/^\.\.\. and /' "$1" > "$1.places"
    grep -vF -f "$tmp/with-go" "$1.places" > "$1"
}

# what this compiler says on purpose otherwise than the reference: the fix of an error in the JSON, one help, and that there are no packages
as_ref() {
    sed -E -e 's/,"fix":\{"line":[0-9]+,"col":[0-9]+,"end_line":[0-9]+,"end_col":[0-9]+,"text":"([^"\\]|\\.)*"\}\}/}/g' \
        -e 's/(must be bool, not bool\?","help":")write `x \?\? false` for its value, or `x != none` for whether it has one"/\1write `x != none`"/g' \
        -e 's/there are no imports: the common functions are built in, and all files of a folder are one program"/the common functions are built in; Go packages are imported with `import go \\"net\/http\\"`"/g' \
        -e 's/^(    help: )there are no imports: .*$/\1the common functions are built in; Go packages are imported with `import go "net\/http"`/' \
        -e 's/there is no type `([A-Za-z_0-9]+)\.[^`]*`","help":"there are no packages: [^"]*"/there is no package `\1`","help":"import it first: `import go \\"...\\"`"/g' \
        -e 's/there is no type `([A-Za-z_0-9]+)\.[^`]*`$/there is no package `\1`/' \
        -e 's/^(    help: )there are no packages: .*$/\1import it first: `import go "..."`/' \
        -e '/must be bool, not bool\?$/,/^    help: /s/^(    help: )write `x \?\? false` for its value, or `x != none` for whether it has one$/\1write `x != none`/' "$1" > "$1.ref" && mv "$1.ref" "$1"
}

# known PROGRAM: 0.2.7 says something else about it on purpose: `check_password(p, none)`, `fetch(url, public=true)` and warnings
# (polls, shop, early, password_none, testing/fetch), values of type void (void_*), changes of a copy of a part of a row that
# 0.2.6 did not see (apply_part, changed_parts, rows_temp), a method named `join` that calls itself (join_method), and
# `base64_encode` and `base64_decode`, which 0.2.6 does not have (base64*)
known() {
    case $1 in
    examples/polls | examples/polls/accounts.zepto | examples/shop.zepto | tests/errors/early.zepto | tests/password_none.zepto | tests/testing/fetch | tests/testing/fetch/main.zepto | \
        tests/errors/void_later.zepto | tests/errors/void_type.zepto | tests/errors/apply_part.zepto | tests/errors/changed_parts.zepto | tests/errors/rows_temp.zepto | tests/join_method.zepto | \
        tests/base64.zepto | tests/errors/base64.zepto | tests/errors/base64_args.zepto | tests/errors/base64_own.zepto) ;;
    *) return 1 ;;
    esac
}

# declares_go PATH: does a file of the program declare `import go "..."`, which only the reference has? The tokens tell, so that
# the same words in a string do not count.
declares_go() {
    grep -rlE '^[[:space:]]*import go' "$1" > "$tmp/maybe" 2> /dev/null
    while IFS= read -r m; do
        "$zc" tokens "$m" 2> /dev/null | awk '/^( |comment|error)/ { next }
            $1 == "str" && word1 == "\"go\"" && word2 == "\"import\"" && (kind3 == "" || kind3 == "nl") { found = 1; exit }
            { kind3 = kind2; kind2 = kind1; kind1 = $1; word2 = word1; word1 = $6 } END { exit !found }' && return
    done < "$tmp/maybe"
    return 1
}

# checks FILE NAME [--json]: `zepto check` of both; $tmp/got is what this compiler says
checks() {
    if declares_go "$1"; then skipped=$((skipped + 1)); return; fi
    "$zepto" check $3 "$1" > "$tmp/got" 2>&1; echo "exit $?" >> "$tmp/got"
    "$ref" check $3 "$1" > "$tmp/want" 2>&1; echo "exit $?" >> "$tmp/want"
    as_ref "$tmp/got"
    # the reference knows no warnings (compiler/front/early.zepto), and this compiler shows them only where there are no errors
    if [ "$(tail -1 "$tmp/got")" = "exit 0" ]; then { [ -z "$3" ] || echo "[]"; echo "exit 0"; } > "$tmp/got"; fi
    if cmp -s "$tmp/want" "$tmp/got"; then same=$((same + 1)); elif known "$2"; then new=$((new + 1)); else differs $stage "$2"; fi
}

# formats STAGE: both format a folder of their own with the same files, N.zepto from line N of $tmp/names
formats() {
    for z in want got; do rm -rf "$tmp/$z.d"; mkdir "$tmp/$z.d"; cp -R "$tmp/in" "$tmp/$z.d/files"; done
    (cd "$tmp/want.d" && "$ref" fmt files) > "$tmp/want.said" 2>&1; echo "exit $?" >> "$tmp/want.said"
    (cd "$tmp/got.d" && "$zepto" fmt files) > "$tmp/got.said" 2>&1; echo "exit $?" >> "$tmp/got.said"
    echo "no such file" > "$tmp/with-go"
    grep -lE '^[[:space:]]*import go' "$tmp"/in/* | while IFS= read -r f; do ! declares_go "$f" || echo "files/$(basename "$f"):"; done >> "$tmp/with-go"
    places "$tmp/want.said"; places "$tmp/got.said"
    while IFS= read -r name; do
        n=$((n + 1))
        if cmp -s "$tmp/want.d/files/$n.zepto" "$tmp/got.d/files/$n.zepto"; then same=$((same + 1)); continue; fi
        if grep -qxF "files/$n.zepto:" "$tmp/with-go"; then skipped=$((skipped + 1)); continue; fi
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
    n=0 same=0 skipped=0 new=0
    rm -f "build/diff-$stage.txt"
    rm -rf "$tmp/in"; mkdir "$tmp/in"; : > "$tmp/names"
    case $stage in
    env)
        compiler/front/tests/env.sh "$ref" "$zepto" || bad=1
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
            while IFS= read -r f; do known "$f" || echo "$f"; done < "$tmp/files" > "$tmp/unknown"
            python3 compiler/front/tests/mutate.py "$zepto" "$tmp/mut" "@$tmp/unknown" > /dev/null || { echo "mutate.py failed"; exit 2; }
            ls "$tmp"/mut/*.zepto > "$tmp/list"
        fi
        j=; [ $stage != json ] || j=--json
        while IFS= read -r f; do
            n=$((n + 1)); checks "$f" "$f" $j
        done < "$tmp/list" ;;
    *) echo "diff.sh: no stage $stage" >&2; exit 2 ;;
    esac
    apart=; [ $skipped = 0 ] || apart="; $skipped of $n declare \`import go\` and are counted apart"
    [ $new = 0 ] || apart="$apart; $new are answered otherwise since 0.2.7 (the list \`known\`)"
    echo "$stage: $same of $((n - skipped - new)) match$apart$partial"
    [ $same -gt 0 ] && [ $same = $((n - skipped - new)) ] || bad=1
done
if [ $bad = 0 ] && [ -z "$BENCH" ]; then
    echo "INCOMPLETE: all the same, but zepto-bench/results was not found (set BENCH), so the collected programs were not compared"
    exit 3
fi
exit $bad
