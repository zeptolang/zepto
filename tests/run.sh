#!/bin/sh
# Compile and run every tests/*.zepto, compare with the .out file next to it; then the formatter, a web
# service, programs of several files (tests/files), and a comparison with Python.
# usage: tests/run.sh path/to/zepto [language|web]      only one half; both halves are independent
# After each group of tests the script says how long it took. macOS is slower: there every fsync waits for the drive.
part=${2:-all}
case "$part" in all | language | web) ;; *) part= ;; esac
[ -x "$1" ] && [ "$part" ] || { echo "usage: tests/run.sh path/to/zepto [language|web]"; exit 2; }
zepto=$(cd "$(dirname "$1")" && pwd)/$(basename "$1") bad=0
cd "$(dirname "$0")" || exit 1
tmp=$(mktemp -d) && trap 'rm -rf "$tmp"' EXIT
same() { cmp -s "$tmp/got" "$1" || { echo "FAIL $1"; diff "$tmp/got" "$1" | head -10; bad=1; }; }
last=$(date +%s)
mark() { now=$(date +%s); echo "  $((now - last)) s  $1"; last=$now; }

# What the compiler written in Zepto does right and the older one in Go does not: that one gets no more fixes, so it skips these.
newer=" row_once.zepto row_nested.zepto int_times.zepto join_method.zepto lower_in.zepto password_none.zepto errors/early.zepto errors/early.json errors/rows_temp.zepto errors/imports.zepto errors/package_type.zepto errors/repeated.zepto errors/several.zepto errors/several.json row_same.zepto convert_once.zepto guard_void.zepto sort_grows.zepto errors/apply_part.zepto errors/void_type.zepto errors/void_later.zepto errors/changed_parts.zepto testing/moves "
[ "$("$zepto" version 2> /dev/null)" = "Zepto 0.2.6" ] || newer=
skip() { case "$newer" in *" $1 "*) echo "  skipped, only for the compiler in Zepto: $1" ;; *) return 1 ;; esac; }

if [ "$part" != web ]; then

for f in *.zepto; do
    skip "$f" && continue
    in=/dev/null; [ -f "${f%.zepto}.in" ] && in=${f%.zepto}.in
    "$zepto" run "$f" > "$tmp/got" 2>&1 < "$in"
    cmp -s "$tmp/got" "${f%.zepto}.out" || { echo "FAIL $f"; diff "$tmp/got" "${f%.zepto}.out" | head -10; bad=1; }
done
cp fmt/messy.txt "$tmp/messy.zepto"; "$zepto" fmt "$tmp/messy.zepto"
cmp -s "$tmp/messy.zepto" fmt/messy.out || { echo "FAIL fmt"; diff "$tmp/messy.zepto" fmt/messy.out | head -10; bad=1; }
python3 fmt_check.py "$zepto" *.zepto > "$tmp/fmt" || { echo "FAIL fmt_check"; cat "$tmp/fmt"; bad=1; }
"$zepto" fmt --check example.zepto || { echo "FAIL the example in SPEC.md is not in the standard style"; bad=1; }
"$zepto" emit words.zepto | grep -Eq "fetchAnswer|S_(Response|Request|Upload|Date|Json)|E_Json" && { echo "FAIL words.zepto: a word in a comment or a text added built-in text to the program"; bad=1; }
mark "programs and formatter"
# a folder is one program: files/shop and files/web have several files each, files/errors holds broken ones
cp -R files/shop "$tmp/shop" && "$zepto" build "$tmp/shop" && for how in index none fail; do "$tmp/shop/shop" $how; done > "$tmp/got" 2>&1
same files/shop.out
for d in files/errors/*/; do "$zepto" check "${d%/}" > "$tmp/got" 2>&1; same "${d%/}.out"; done
(cd files/shop && "$zepto" check main.zepto; "$zepto" check users.zepto) > "$tmp/got" 2>&1 # one file of a program
same files/alone.out
cp -R files/shop "$tmp/two words" && "$zepto" check "$tmp/two words/users.zepto" 2>&1 | grep -q "build the folder: zepto check '.*/two words'$" || { echo "FAIL the folder in the help is not quoted"; bad=1; }
"$zepto" fmt --check files/shop files/web > "$tmp/got" 2>&1 || { echo "FAIL fmt of a folder"; cat "$tmp/got"; bad=1; }
"$zepto" build files/web -o "$tmp/fweb" && python3 files/test_web.py "$tmp/fweb" > "$tmp/web" || { echo "FAIL files/web"; cat "$tmp/web"; bad=1; }
# programs that must be refused, each with exactly this message
for f in errors/*.zepto; do skip "$f" && continue; "$zepto" check "$f" > "$tmp/got" 2>&1; same "${f%.zepto}.out"; done
for f in errors/*.json; do skip "$f" && continue; "$zepto" check --json "${f%.json}.zepto" > "$tmp/got"; echo "exit $?" >> "$tmp/got"; same "$f"; done
"$zepto" check files/errors/twice --json > "$tmp/got"; same files/errors/twice.json
"$zepto" check --json example.zepto > "$tmp/got"; echo "exit $?" >> "$tmp/got"; same errors/none.json.out
# tests in the language: testing/shop has tests that pass and tests that fail in every way, testing/slow one that never ends
tested() { "$zepto" test "$@" > "$tmp/got" 2>&1; echo "exit $?" >> "$tmp/got"; }
tested testing/shop; same testing/shop.out
tested testing/shop "every test"; same testing/shop.some.out
tested testing/shop "no such test"; same testing/shop.none.out
ZEPTO_RUNTIME_TESTS=1 ZEPTO_TEST_SECONDS=1 tested testing/slow; same testing/slow.out
for t in alias text page same fetch forms answers params rules refs events own; do tested testing/$t; same testing/$t.out; done
skip testing/moves || { tested testing/moves; same testing/moves.out; }
"$zepto" emit testing/shop | grep -q "zeptoTests\|func test_\|fails: " && { echo "FAIL tests are in the built program"; bad=1; }
"$zepto" test ../examples/polls > "$tmp/got" 2>&1 || { echo "FAIL the tests of examples/polls"; cat "$tmp/got"; bad=1; }
python3 spec_example.py "$zepto" > "$tmp/got" 2>&1 || { echo "FAIL spec_example.py"; cat "$tmp/got"; bad=1; }
mark "folders, errors, zepto test"
python3 diff_python.py > "$tmp/diff.zepto"
python3 diff_python.py --expected > "$tmp/want"
"$zepto" run "$tmp/diff.zepto" > "$tmp/got" 2>&1
cmp -s "$tmp/got" "$tmp/want" || { echo "FAIL diff_python"; diff "$tmp/got" "$tmp/want" | head -10; bad=1; }
python3 test_bytes.py "$zepto" > "$tmp/bytes" 2>&1 || { echo "FAIL test_bytes.py"; tail -5 "$tmp/bytes"; bad=1; }
python3 lost.py "$zepto" > "$tmp/lost" || { echo "FAIL lost.py"; cat "$tmp/lost"; bad=1; }
for seed in 1 2; do python3 top_sort.py "$zepto" $seed > "$tmp/sort" || { echo "FAIL top_sort $seed"; cat "$tmp/sort"; bad=1; }; done
mark "comparison with Python, lost changes, sorting"
python3 fuzz/zfuzz.py "$zepto" --quick --out "$tmp/fuzz" > "$tmp/fuzz.log" 2>&1 || { echo "FAIL fuzz: the programs are kept in tests/fuzz/last-failure (see tests/fuzz/README.md)"; rm -rf fuzz/last-failure; cp -r "$tmp/fuzz" fuzz/last-failure; cp "$tmp/fuzz.log" fuzz/last-failure/; tail -15 "$tmp/fuzz.log"; bad=1; }
mark fuzzer
# command lines that cannot be meant: a message and exit code 2
for a in "check --json" "check example.zepto basic.zepto" "build -o" "build example.zepto -o" "check --nope example.zepto"; do
    "$zepto" $a > /dev/null 2> "$tmp/args"; code=$?
    [ $code = 2 ] && grep -q "^zepto: " "$tmp/args" || { echo "FAIL zepto $a: exit $code"; head -3 "$tmp/args"; bad=1; }
done

fi
if [ "$part" != language ]; then

ZEPTO_RUNTIME_TESTS=1 "$zepto" build web/store.zepto -o "$tmp/store" && python3 web/test_compact.py "$tmp/store" > "$tmp/web" && python3 web/test_store.py "$tmp/store" 7 400 >> "$tmp/web" &&
    python3 web/test_crash.py "$tmp/store" >> "$tmp/web" && python3 web/test_backup.py "$zepto" >> "$tmp/web" || { echo "FAIL web"; cat "$tmp/web"; bad=1; }
sh lock/run.sh > "$tmp/lock" 2>&1 || { echo "FAIL lock/run.sh"; tail -20 "$tmp/lock"; bad=1; }
mark "storage, crashes, backup, lock"
python3 web/test_schema_syntax.py "$zepto" > "$tmp/schema" || { echo "FAIL schema syntax"; cat "$tmp/schema"; bad=1; }
"$zepto" build web/rows.zepto -o "$tmp/rows" && python3 web/test_rows.py "$tmp/rows" > "$tmp/web" || { echo "FAIL web/test_rows.py"; cat "$tmp/web"; bad=1; }
mark "rows"
for t in web/fixed/[0-9]*.py; do python3 "$t" "$zepto" > "$tmp/fixed" 2>&1 || { echo "FAIL $t (a finding that was fixed is back)"; tail -5 "$tmp/fixed"; bad=1; }; done
mark "fixed findings"
ZEPTO_RUNTIME_TESTS=1 python3 web/test_schema_cases.py "$zepto" > "$tmp/schema" && python3 web/test_schema.py "$zepto" 1 8 >> "$tmp/schema" || { echo "FAIL schema changes"; cat "$tmp/schema"; bad=1; }
mark "changed tables"
for t in http json escape atomic kill; do python3 web/hunt_$t.py "$zepto" --quick > "$tmp/hunt" 2>&1 || { echo "FAIL web/hunt_$t.py"; tail -5 "$tmp/hunt"; bad=1; }; mark "hunt_$t"; done
python3 web/test_fetch.py "$zepto" > "$tmp/fetch" 2>&1 || { echo "FAIL web/test_fetch.py"; tail -20 "$tmp/fetch"; bad=1; }
mark fetch
python3 web/test_every.py "$zepto" > "$tmp/every" 2>&1 || { echo "FAIL web/test_every.py"; tail -20 "$tmp/every"; bad=1; }
mark every
python3 web/test_forms.py "$zepto" > "$tmp/forms" 2>&1 || { echo "FAIL web/test_forms.py"; tail -20 "$tmp/forms"; bad=1; }
# findings of tests/web/found that are fixed must stay fixed
python3 web/test_migrate_place.py "$zepto" > "$tmp/mplace" 2>&1 || { echo "FAIL web/test_migrate_place.py"; tail -20 "$tmp/mplace"; bad=1; }
python3 web/test_reload.py "$zepto" > "$tmp/reload" 2>&1 || { echo "FAIL web/test_reload.py"; tail -20 "$tmp/reload"; bad=1; }
python3 web/test_rename_unique.py "$zepto" > "$tmp/runique" 2>&1 || { echo "FAIL web/test_rename_unique.py"; tail -20 "$tmp/runique"; bad=1; }
python3 web/test_hooks.py "$zepto" > "$tmp/hooks" 2>&1 || { echo "FAIL web/test_hooks.py"; tail -20 "$tmp/hooks"; bad=1; }
python3 web/test_html.py "$zepto" > "$tmp/html" 2>&1 || { echo "FAIL web/test_html.py"; tail -20 "$tmp/html"; bad=1; }
sh web/found/run.sh "$zepto" 07 10 12 > "$tmp/found" 2>&1 || { echo "FAIL a fixed finding is back"; cat "$tmp/found"; bad=1; }
python3 web/test_params.py "$zepto" > "$tmp/params" 2>&1 || { echo "FAIL web/test_params.py"; tail -20 "$tmp/params"; bad=1; }
python3 web/test_refs.py "$zepto" > "$tmp/refs" 2>&1 || { echo "FAIL web/test_refs.py"; tail -20 "$tmp/refs"; bad=1; }
python3 web/test_own_data.py "$zepto" > "$tmp/own_data" 2>&1 || { echo "FAIL web/test_own_data.py"; tail -20 "$tmp/own_data"; bad=1; }
python3 web/test_events.py "$zepto" > "$tmp/events" 2>&1 || { echo "FAIL web/test_events.py"; tail -20 "$tmp/events"; bad=1; }
mark "forms, html, hooks, parameters, references, events"

fi
[ $bad = 0 ] && echo "all tests pass"
exit $bad
