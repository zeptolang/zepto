#!/bin/sh
# Compares the compiler in self/ (written in Zepto) with the compiler in Go, stage by stage, on every
# program we have: the tests, the examples, self/ itself, self/tests/_cases and the collected model programs.
#   usage: self/tests/diff.sh [STAGE...]      stages: tokens ast fmt mangled check json typed env mutants (default: all)
# `mangled` formats four spoiled copies of each file: without indentation, without spaces around `,` `=` `+`
# and before `{`, with trailing spaces and blank lines, and with 'single quotes' and deeper indentation.
# `check` compares the messages of `zepto check` and the exit code, also on the folders that are programs;
# `json` the same for `zepto check --json` (what the Go compiler does not have is taken out before: see `as_go`); `typed` compares `zepto emit --typed` with `self typed`: what the
# checker writes into the tree for a code generator, node by node (programs with errors print only `errors`); `env` runs self/tests/env.sh (bad command lines, paths that cannot be read); `mutants` does the same on copies of the
# programs that compile, each spoiled at one place by self/tests/mutate.py. Programs whose source declares
# `import go` are counted apart (self does not read Go's types); every other file must give the same.
# MUTANTS=2 doubles the number of spoiled copies (default 1, about 4,600). Every stage compares the exit code too.
# Builds both compilers into build/; every difference goes to build/diff-STAGE.txt. Prints "STAGE: N of M match"
# and the first differences. Exit code 1 if any differ; 3 if all are the same but the collected programs were
# not found, so the corpus was not complete (the last line says so).
# SAMPLE=N compares only about N of the files (spread over the whole list), for a quick look.
# Set BENCH to the folder of collected programs (zepto-bench/results); by default it is looked for next to the repository.
cd "$(dirname "$0")/../.." || exit 2
stages=${*:-tokens ast fmt mangled check json typed env mutants}
mkdir -p build
CGO_ENABLED=0 go build -trimpath -o build/zepto . || exit 2
build/zepto build self -o build/self || exit 2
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
[ -n "$BENCH" ] || echo "note: no collected programs found (set BENCH); the corpus is not complete"
# what self says on purpose otherwise than the Go compiler: the fix of an error in the JSON, one help, and that there are no packages
as_go() {
    sed -E -e 's/,"fix":\{"line":[0-9]+,"col":[0-9]+,"end_line":[0-9]+,"end_col":[0-9]+,"text":"([^"\\]|\\.)*"\}\}/}/g' \
        -e 's/(must be bool, not bool\?","help":")write `x \?\? false` for its value, or `x != none` for whether it has one"/\1write `x != none`"/g' \
        -e 's/there are no imports: the common functions are built in, and all files of a folder are one program"/the common functions are built in; Go packages are imported with `import go \\"net\/http\\"`"/g' \
        -e 's/^(    help: )there are no imports: .*$/\1the common functions are built in; Go packages are imported with `import go "net\/http"`/' \
        -e 's/there is no type `([A-Za-z_0-9]+)\.[^`]*`","help":"there are no packages: [^"]*"/there is no package `\1`","help":"import it first: `import go \\"...\\"`"/g' \
        -e 's/there is no type `([A-Za-z_0-9]+)\.[^`]*`$/there is no package `\1`/' \
        -e 's/^(    help: )there are no packages: .*$/\1import it first: `import go "..."`/' \
        -e '/must be bool, not bool\?$/,/^    help: /s/^(    help: )write `x \?\? false` for its value, or `x != none` for whether it has one$/\1write `x != none`/' "$1" > "$1.go" && mv "$1.go" "$1"
}
# the programs whose source declares `import go`, found by their tokens
has_go() { grep -qxF -- "$1" "$tmp/go"; }
mkdir "$tmp/m"
: > "$tmp/m/names"
i=0
while IFS= read -r f; do
    i=$((i + 1))
    for k in a b c d; do printf '%s\t%s (spoiled copy %s)\n' "$tmp/m/$i-$k.zepto" "$f" "$k" >> "$tmp/m/names"; done
    sed 's/^[ 	]*//' "$f" > "$tmp/m/$i-a.zepto"
    sed 's/, /,/g; s/ = /=/g; s/ + /+/g; s/ {$/{/; s/) {/){/g' "$f" > "$tmp/m/$i-b.zepto"
    sed 's/$/   /; s/^\(.*\)$/\1\n/' "$f" > "$tmp/m/$i-c.zepto"
    sed 's/"\([^"\\'"'"'{}]*\)"/'"'"'\1'"'"'/g; s/^\(    \)\(.*\)$/\1\1\2/' "$f" > "$tmp/m/$i-d.zepto"
done < "$tmp/files"
ls "$tmp"/m/*.zepto > "$tmp/mangled"
# programs of several files, for check: every folder of tests/files, tests/testing, examples, and self
for d in tests/files/*/ tests/files/errors/*/ tests/testing/*/ examples/*/ self/tests/_cases/*/ self/; do echo "${d%/}"; done | grep -v '^tests/files/errors$' > "$tmp/folders"
cat "$tmp/files" "$tmp/folders" > "$tmp/both"
python3 self/tests/has_go.py build/zepto "@$tmp/both" > "$tmp/go" || { echo "has_go.py failed"; exit 2; }
bad=0
for stage in $stages; do
    if [ $stage = env ]; then
        self/tests/env.sh build/zepto build/self || bad=1
        continue
    fi
    n=0 same=0 shown=0 skipped=0 errors=0
    rm -f "build/diff-$stage.txt"
    list=$tmp/files
    [ $stage = mangled ] && list=$tmp/mangled
    if [ $stage = check ] || [ $stage = json ] || [ $stage = typed ]; then cat "$tmp/files" "$tmp/folders" > "$tmp/checked"; list=$tmp/checked; fi
    if [ $stage = mutants ]; then
        python3 self/tests/mutate.py build/zepto "$tmp/mut" "@$tmp/files" > /dev/null || { echo "mutate.py failed"; exit 2; }
        ls "$tmp"/mut/*.zepto > "$tmp/mutants"
        python3 self/tests/has_go.py build/zepto "@$tmp/mutants" >> "$tmp/go" || { echo "has_go.py failed"; exit 2; }
        list=$tmp/mutants
    fi
    while IFS= read -r f; do
        n=$((n + 1))
        case $stage in
        typed) # what the checker found, by node; a program with errors gives only `errors`
            if has_go "$f"; then skipped=$((skipped + 1)); continue; fi
            build/zepto emit --typed "$f" > "$tmp/want" 2>&1; echo "exit $?" >> "$tmp/want"
            build/self typed "$f" > "$tmp/got" 2>&1; echo "exit $?" >> "$tmp/got"
            [ "$(head -1 "$tmp/want")" = errors ] && errors=$((errors + 1)) ;;
        check|mutants|json) # the messages of `zepto check` (or `check --json`), and its exit code
            j=; [ $stage = json ] && j=--json
            if has_go "$f"; then skipped=$((skipped + 1)); continue; fi
            build/zepto check $j "$f" > "$tmp/want" 2>&1; echo "exit $?" >> "$tmp/want"
            build/self check $j "$f" > "$tmp/got" 2>&1; echo "exit $?" >> "$tmp/got"
            as_go "$tmp/got"
            # the Go compiler knows no warnings (self/early.zepto), and self shows them only where there are no errors
            if [ "$(tail -1 "$tmp/got")" = "exit 0" ]; then { [ -z "$j" ] || echo "[]"; echo "exit 0"; } > "$tmp/got"; fi ;;
        mangled)
            build/zepto emit --fmt "$f" > "$tmp/want" 2>&1; echo "exit $?" >> "$tmp/want"
            build/self fmt "$f" > "$tmp/got" 2>&1; echo "exit $?" >> "$tmp/got" ;;
        *)
            build/zepto emit --$stage "$f" > "$tmp/want" 2>&1; echo "exit $?" >> "$tmp/want"
            build/self $stage "$f" > "$tmp/got" 2>&1; echo "exit $?" >> "$tmp/got" ;;
        esac
        name=$f
        [ $stage = mangled ] && name=$(awk -F '\t' -v f="$f" '$1 == f { print $2 }' "$tmp/m/names")
        if cmp -s "$tmp/want" "$tmp/got"; then
            same=$((same + 1))
        else
            if [ $shown -lt 3 ]; then
                echo "--- $stage differs: $name (< go, > self)"
                diff "$tmp/want" "$tmp/got" | head -8
            fi
            shown=$((shown + 1))
            { echo "--- $name"; diff "$tmp/want" "$tmp/got" | head -8; } >> "build/diff-$stage.txt"
        fi
    done < "$list"
    if [ $stage = typed ]; then
        echo "$stage: $same of $((n - skipped)) match ($errors of them have errors, so only that is compared); $skipped of $n declare \`import go\` and are counted apart$partial"
    elif [ $stage = check ] || [ $stage = json ] || [ $stage = mutants ]; then
        echo "$stage: $same of $((n - skipped)) match; $skipped of $n declare \`import go\` and are counted apart$partial"
    else
        echo "$stage: $same of $n match$partial"
    fi
    [ $same = $((n - skipped)) ] || bad=1
done
if [ $bad = 0 ] && [ -n "$partial" ]; then
    echo "INCOMPLETE: all the same, but zepto-bench/results was not found, so the collected programs were not compared"
    exit 3
fi
exit $bad
