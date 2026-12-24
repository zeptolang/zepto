#!/bin/sh
# Compile and run every tests/*.zepto, compare with the .out file next to it; then the formatter, a web
# service, programs of several files (tests/files), a comparison with Python, and the tests of web services and tables.
# usage: tests/run.sh path/to/zepto [PART ...]      without a part: everything. The parts do not depend on each other:
#   language: programs folders python fuzz tools     web: storage tables hunts routes
# path/to/zepto is the command of an installed Zepto or of an unpacked package (release/build.sh): some tests look at
# lib/zepto beside it. Needs Python 3.12 or newer, and for some tests of storage and tables a runtime that fails when it is
# told to: tests/test_runtime.sh makes it, or ZEPTO_TEST_RT names one. Where there is neither (a Mac), they are left out.
# With CI set, as GitHub does, nothing may be left out on Linux: every tool is there, so it would hide that one is broken.
# After each group of tests the script says how long it took. macOS is slower: there every fsync waits for the drive.
parts=" "
command=$1; [ $# = 0 ] || shift
for p in "${@:-all}"; do
    case "$p" in
    all) parts="$parts programs folders python fuzz tools storage tables hunts routes " ;;
    language) parts="$parts programs folders python fuzz tools " ;;
    web) parts="$parts storage tables hunts routes " ;;
    programs | folders | python | fuzz | tools | storage | tables | hunts | routes) parts="$parts $p " ;;
    *) command= ;;
    esac
done
[ -n "$command" ] && [ -x "$command" ] || { echo "usage: tests/run.sh path/to/zepto [language|web|programs|folders|python|fuzz|tools|storage|tables|hunts|routes ...]"; exit 2; }
zepto=$(cd "$(dirname "$command")" && pwd)/$(basename "$command") bad=0
[ -z "$ZEPTO_TEST_RT" ] || ZEPTO_TEST_RT=$(cd "$(dirname "$ZEPTO_TEST_RT")" && pwd)/$(basename "$ZEPTO_TEST_RT")
cd "$(dirname "$0")" || exit 1
tmp=$(mktemp -d) && trap 'rm -rf "$tmp"' EXIT
part() { case "$parts" in *" $1 "*) ;; *) return 1 ;; esac; }
same() { cmp -s "$tmp/got" "$1" || { echo "FAIL $1"; diff "$tmp/got" "$1" | head -10; bad=1; }; }
# try LINES COMMAND ...: a script that says itself what is wrong; the last lines of what it said are shown if it fails,
# and always which checks it left out
all=; [ -z "$CI" ] || [ "$(uname -s)" != Linux ] || all=1
missed() { [ -z "$all" ] || { echo "FAIL $1: on CI nothing may be left out"; bad=1; }; }
try() {
    n=$1; shift
    "$@" > "$tmp/said" 2>&1 || { echo "FAIL $2"; tail -n "$n" "$tmp/said"; bad=1; }
    if grep "^left out: " "$tmp/said" > "$tmp/out"; then sed "s|^|$2: |" "$tmp/out"; missed "$2"; fi
}
last=$(date +%s)
mark() { now=$(date +%s); echo "  $((now - last)) s  $1"; last=$now; }

new() { "$1" -c 'import sys; sys.exit(sys.version_info < (3, 12))' 2> /dev/null; }
if ! new python3; then
    for v in 15 14 13 12; do
        if new python3.$v; then mkdir "$tmp/bin"; ln -s "$(command -v python3.$v)" "$tmp/bin/python3"; PATH=$tmp/bin:$PATH; break; fi
    done
    new python3 || echo "python3 is older than 3.12: it adds floats in another way, so the comparisons with Python may fail"
fi

if part programs; then

for f in *.zepto; do
    in=/dev/null; [ -f "${f%.zepto}.in" ] && in=${f%.zepto}.in
    "$zepto" run "$f" > "$tmp/got" 2>&1 < "$in"
    cmp -s "$tmp/got" "${f%.zepto}.out" || { echo "FAIL $f"; diff "$tmp/got" "${f%.zepto}.out" | head -10; bad=1; }
done
cp fmt/messy.txt "$tmp/messy.zepto"; "$zepto" fmt "$tmp/messy.zepto"
cmp -s "$tmp/messy.zepto" fmt/messy.out || { echo "FAIL fmt"; diff "$tmp/messy.zepto" fmt/messy.out | head -10; bad=1; }
try 20 python3 fmt_check.py "$zepto" *.zepto
"$zepto" fmt --check example.zepto || { echo "FAIL the example in SPEC.md is not in the standard style"; bad=1; }
try 20 python3 inside.py "$zepto"
try 10 ./rebuild.sh "$zepto"
# command lines that cannot be meant: a message and exit code 2
for a in "check --json" "check example.zepto basic.zepto" "build -o" "build example.zepto -o" "check --nope example.zepto" "emit example.zepto" \
    "" nonsense "version x" fmt "fmt --check" "test a b c" backup "backup a" "repair a b" "build example.zepto -o example.zepto/x" \
    explore "explore example.zepto --seed" "explore a b" "test --mutate" "test example.zepto --hostile" \
    "test --hostile --nope" "test --hostile a b c" "explore example.zepto --requests 0" "mcp a b" context "context --budget 1 example.zepto" "spec --nope" "diff example.zepto" "mcp --nope"; do
    "$zepto" $a > /dev/null 2> "$tmp/args"; code=$?
    [ $code = 2 ] && grep -q "^zepto: \|^usage:" "$tmp/args" || { echo "FAIL zepto $a: exit $code"; head -3 "$tmp/args"; bad=1; }
done
printf 'fn  main() {}\n' > "$tmp/ugly.zepto"; "$zepto" fmt --chek "$tmp/ugly.zepto" 2> /dev/null
grep -q "fn  main" "$tmp/ugly.zepto" || { echo "FAIL zepto fmt with a wrong option rewrote the file"; bad=1; }
# a program never takes the place of its source, nor of a file beside it that is not a program of ours
printf 'fn main() {}\n' > "$tmp/source"; cp "$tmp/source" "$tmp/one.zepto"; echo mine > "$tmp/one.new"
for a in "$tmp/source" "$tmp/one.zepto -o $tmp/one.zepto" "$tmp/one.zepto -o $tmp/two.zepto"; do
    "$zepto" build $a > /dev/null 2> "$tmp/args"; code=$?
    [ $code = 2 ] && grep -q "would replace a source file" "$tmp/args" || { echo "FAIL zepto build $a: exit $code"; bad=1; }
done
"$zepto" build "$tmp/one.zepto" && cmp -s "$tmp/source" "$tmp/one.zepto" && [ "$(cat "$tmp/one.new")" = mine ] || { echo "FAIL zepto build changed a file that is not its program"; bad=1; }
# started with a closed stdin, as some services start their children, a program reads nothing
printf 'fn main() { print(read_line() ?? "nothing") }\ntest "reads" { assert read_line() == none }\n' > "$tmp/reads.zepto"
for a in run test; do "$zepto" $a "$tmp/reads.zepto" > "$tmp/got" 2>&1 <&- && grep -Eq "^nothing$|, 0 failed" "$tmp/got" || { echo "FAIL zepto $a with a closed stdin"; cat "$tmp/got"; bad=1; }; done
mark "programs, formatter, command lines"

fi
if part folders; then

# a folder is one program: files/shop and files/web have several files each, files/errors holds broken ones
cp -R files/shop "$tmp/shop" && "$zepto" build "$tmp/shop" && for how in index none fail; do "$tmp/shop/shop" $how; done > "$tmp/got" 2>&1
same files/shop.out
for d in files/errors/*/; do "$zepto" check "${d%/}" > "$tmp/got" 2>&1; same "${d%/}.out"; done
(cd files/shop && "$zepto" check main.zepto; "$zepto" check users.zepto) > "$tmp/got" 2>&1 # one file of a program
same files/alone.out
cp -R files/shop "$tmp/two words" && "$zepto" check "$tmp/two words/users.zepto" 2>&1 | grep -q "build the folder: zepto check '.*/two words'$" || { echo "FAIL the folder in the help is not quoted"; bad=1; }
"$zepto" fmt --check files/shop files/web > "$tmp/got" 2>&1 || { echo "FAIL fmt of a folder"; cat "$tmp/got"; bad=1; }
"$zepto" build files/web -o "$tmp/fweb" && python3 files/test_web.py "$tmp/fweb" > "$tmp/web" 2>&1 || { echo "FAIL files/web"; cat "$tmp/web"; bad=1; }
# programs that must be refused, each with exactly this message
for f in errors/*.zepto; do "$zepto" check "$f" > "$tmp/got" 2>&1; same "${f%.zepto}.out"; done
for f in errors/*.json; do "$zepto" check --json "${f%.json}.zepto" > "$tmp/got"; echo "exit $?" >> "$tmp/got"; same "$f"; done
"$zepto" check files/errors/twice --json > "$tmp/got"; same files/errors/twice.json
"$zepto" check --json example.zepto > "$tmp/got"; echo "exit $?" >> "$tmp/got"; same errors/none.json.out
# tests in the language: testing/shop has tests that pass and tests that fail in every way, testing/slow one that never ends
tested() { "$zepto" test "$@" > "$tmp/got" 2>&1; echo "exit $?" >> "$tmp/got"; }
tested testing/shop; same testing/shop.out
# only --release needs clang
for a in darwin/arm64 linux/arm64 linux/amd64; do
    ZEPTO_CLANG=none "$zepto" build --target $a files/web -o "$tmp/none" > "$tmp/got" 2>&1 || { echo "FAIL a build for $a without clang"; cat "$tmp/got"; bad=1; }
done
ZEPTO_CLANG=none "$zepto" build --release example.zepto -o "$tmp/none" > "$tmp/got" 2>&1; [ $? = 2 ] && grep -q "^zepto: .--release. compiles with clang" "$tmp/got" || { echo "FAIL --release without clang"; cat "$tmp/got"; bad=1; }
tested testing/shop "every test"; same testing/shop.some.out
tested testing/shop "no such test"; same testing/shop.none.out
ZEPTO_RUNTIME_TESTS=1 ZEPTO_TEST_SECONDS=1 tested testing/slow; same testing/slow.out
for t in alias text page same names own_request own_row fetch held forms answers params rules inside refs unique events own moves lists lengths numbers tries partial; do tested testing/$t; same testing/$t.out; done
"$zepto" test ../examples/polls > "$tmp/got" 2>&1 || { echo "FAIL the tests of examples/polls"; cat "$tmp/got"; bad=1; }
# the same through LLVM: the module is written everywhere, and compiled where clang is
lib=$(python3 -c 'import os, sys; print(os.path.dirname(os.path.dirname(os.path.realpath(sys.argv[1]))))' "$zepto")/lib/zepto # it may be a link
if command -v clang > /dev/null; then
    sh "$lib/llvm.sh" test testing/shop "$tmp/shoptest" "$(cat "$lib/TARGET")" > "$tmp/got" 2>&1 && "$tmp/shoptest" > "$tmp/got" 2>&1
    echo "exit $?" >> "$tmp/got"; same testing/shop.out
    # a loop that Apple's clang 21 gets wrong with all its passes (release/llvm.sh)
    "$zepto" build --release loop_counters.zepto -o "$tmp/counters" && "$tmp/counters" > "$tmp/got" 2>&1; same loop_counters.out
    # nor may it get it wrong when this clang has lost another switch of LLVM's own
    printf '%s\n' '#!/bin/sh' "case \"\$*\" in *-hotcoldsplit-threshold*) echo \"clang: Unknown command line argument '-hotcoldsplit-threshold=1000000'.\" >&2; exit 1 ;; esac" 'exec clang "$@"' > "$tmp/oldclang"; chmod +x "$tmp/oldclang"
    ZEPTO_CLANG="$tmp/oldclang" "$zepto" build --release loop_counters.zepto -o "$tmp/counters" && "$tmp/counters" > "$tmp/got" 2>&1; same loop_counters.out
    # errors that inlined functions of the runtime find name the same places
    places=../native/release_test/places
    "$zepto" build $places.zepto -o "$tmp/places" && "$zepto" build --release $places.zepto -o "$tmp/places-release" || bad=1
    for i in $places-*.in; do
        "$tmp/places" < "$i" > "$tmp/want" 2>&1; "$tmp/places-release" < "$i" > "$tmp/got" 2>&1
        [ ! -f "${i%.in}.out" ] || cmp -s "${i%.in}.out" "$tmp/got" || { echo "FAIL the place of the error of $i"; diff "${i%.in}.out" "$tmp/got"; bad=1; }
        cmp -s "$tmp/want" "$tmp/got" || { echo "FAIL --release: the error of $i"; diff "$tmp/want" "$tmp/got"; bad=1; }
    done
else
    "$lib/zc" test --release testing/shop -o "$tmp/shop.ll" --rt "$lib/rt_arm64.elf" --tls "$lib/tls_arm64.elf" && grep -q "^define" "$tmp/shop.ll" ||
        { echo "FAIL zc test --release"; bad=1; }
fi
try 20 python3 spec_example.py "$zepto"
mark "folders, errors, zepto test"

fi
if part python; then

python3 diff_python.py > "$tmp/diff.zepto"
python3 diff_python.py --expected > "$tmp/want"
"$zepto" run "$tmp/diff.zepto" > "$tmp/got" 2>&1
cmp -s "$tmp/got" "$tmp/want" || { echo "FAIL diff_python"; diff "$tmp/got" "$tmp/want" | head -10; bad=1; }
try 5 python3 test_bytes.py "$zepto"
try 12 python3 test_base64.py "$zepto"
try 20 python3 lost.py "$zepto"
for seed in 1 2; do try 20 python3 top_sort.py "$zepto" $seed; done
mark "comparison with Python, Base64, lost changes, sorting"
try 20 python3 places.py "$zepto"
mark "the same program in other places"

fi
if part fuzz; then

python3 fuzz/zfuzz.py "$zepto" --quick --out "$tmp/fuzz" > "$tmp/fuzz.log" 2>&1 || { echo "FAIL fuzz: the programs are kept in tests/fuzz/last-failure (see tests/fuzz/README.md)"; rm -rf fuzz/last-failure; cp -r "$tmp/fuzz" fuzz/last-failure; cp "$tmp/fuzz.log" fuzz/last-failure/; tail -15 "$tmp/fuzz.log"; bad=1; }
try 20 python3 fuzz/inplace.py "$zepto" --seed 1
try 20 python3 fuzz/inplace.py "$zepto" --seed 2 --cases 20
mark fuzzer

# what a program calls its own things must not matter: names that mean something inside the compiler, and neutral ones
try 40 sh rename/short.sh "$(python3 -c 'import os, sys; print(os.path.dirname(os.path.dirname(os.path.realpath(sys.argv[1]))))' "$zepto")"
mark "names (rename)"

fi
if part tools; then

try 40 bash tools.sh "$zepto"
mark "spec, context, explore, mcp, test --hostile"

fi

# the runtime for the tests that make fsync fail or end the program at a named point
if [ -z "$ZEPTO_TEST_RT" ] && { part storage || part tables; }; then
    sh test_runtime.sh "$tmp/rt" > "$tmp/said" 2>&1; code=$?
    case $code in
    0) ZEPTO_TEST_RT=$(ls "$tmp"/rt/rt_*.elf) ;;
    3) echo "LEFT OUT: the tests that make fsync fail or end the program at a named point: they need a runtime of tests/test_runtime.sh, which cannot be made here; give one in ZEPTO_TEST_RT"; missed test_runtime.sh ;;
    *) echo "FAIL test_runtime.sh"; cat "$tmp/said"; bad=1 ;;
    esac
    mark "a runtime for the tests"
fi
export ZEPTO_TEST_RT

if part storage; then

"$zepto" build web/store.zepto -o "$tmp/store" || bad=1
try 20 python3 web/test_compact.py "$tmp/store"
try 20 python3 web/test_store.py "$tmp/store" 7 400
try 20 python3 web/test_crash.py "$zepto"
try 20 python3 web/test_turn.py "$zepto"
try 20 python3 web/test_backup.py "$zepto"
mark "storage, crashes, backup"
"$zepto" build web/rows.zepto -o "$tmp/rows" || bad=1
try 20 python3 web/test_rows.py "$tmp/rows"
for t in web/fixed/[0-9]*.py; do try 5 python3 "$t" "$zepto"; done # a finding that was fixed must stay fixed
mark "rows, fixed findings"
try 20 python3 web/test_reload.py "$zepto"
try 20 python3 web/test_doubt.py "$zepto"
try 20 python3 web/test_hooks.py "$zepto"
try 20 python3 web/test_own_data.py "$zepto"
"$zepto" build memory/serves -o "$tmp/serves" || bad=1
try 20 python3 memory/serves.py "$tmp/serves"
try 5 python3 memory/pops.py "$zepto"
try 5 python3 memory/grows.py "$zepto"
try 5 python3 memory/dead_texts.py "$zepto"
try 5 python3 memory/sorts.py "$zepto"
try 5 python3 memory/outlives.py "$zepto"
if command -v clang > /dev/null; then try 5 python3 memory/outlives.py "$zepto" --release; fi
try 10 python3 memory/least.py "$zepto"
mark "a disk that fails, the switches of the tests, own data"

fi
if part tables; then

try 40 python3 web/test_schema_syntax.py "$zepto"
try 20 python3 web/test_schema_cases.py "$zepto"
try 20 python3 web/test_schema.py "$zepto" 1 8
try 20 python3 web/test_migrate_place.py "$zepto"
try 20 python3 web/test_rename_unique.py "$zepto"
try 20 python3 web/test_old_rules.py "$zepto"
mark "changed tables"

fi
if part hunts; then

for t in http json escape atomic kill; do try 10 python3 web/hunt_$t.py "$zepto" --quick; mark "hunt_$t"; done
# findings of tests/web/found that are fixed must stay fixed
sh web/found/run.sh "$zepto" 07 10 12 16 > "$tmp/found" 2>&1 || { echo "FAIL a fixed finding is back"; cat "$tmp/found"; bad=1; }
mark "found"

fi
if part routes; then

try 20 python3 web/test_fetch.py "$zepto"
mark fetch
try 20 python3 web/test_every.py "$zepto"
mark every
for t in forms html params refs events full loop; do try 20 python3 web/test_$t.py "$zepto"; done
mark "forms, html, parameters, references, events, full memory, loop"

fi
[ $bad = 0 ] && echo "all tests pass"
exit $bad
