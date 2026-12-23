#!/bin/sh
# Checks everything in proofs/: the theorems, then the compiler of this checkout against them, then the other parts (journal/, cores/).
# About a minute with 15 cores; exit status 0 only if every part said ok (and what this machine cannot run is named).
#   proofs/check.sh [compiler | PART...]      nothing: all; compiler: this folder without the other parts
#   ZC=build/zc (a compiler built from this checkout)   LEAN_BIN (the folder of lean and lake; else wt/lean/toolchain/bin in a folder above,
#   else the PATH)   TMPDIR   JOBS (programs at a time for each processor; else a quarter of the machine)
# By hand, after a change of the checker or of irgen.py: tests/rules.py (is every rule needed?), tests/planted.py and tests/planted_x86.py (are
# mistakes planted in the compiler found?), tests/flips.py (what one changed bit of the machine code does).
cd "$(dirname "$0")/.." || exit 2
zc=${ZC:-build/zc}; jobs=${JOBS:-$(($(getconf _NPROCESSORS_ONLN) / 4 + 1))}
up() { d=$PWD; while [ "$d" != / ] && [ ! -x "$d/$1" ]; do d=$(dirname "$d"); done; [ -x "$d/$1" ] && echo "$d/$1"; }  # in a folder above
if [ -z "$LEAN_BIN" ]; then
    lean=$(up lean/toolchain/bin/lean) || lean=$(command -v lean) || { echo "proofs/check.sh: no Lean; set LEAN_BIN" >&2; exit 2; }
    LEAN_BIN=$(dirname "$lean")
fi
export LEAN_BIN
work=$(mktemp -d "${TMPDIR:-/tmp}/proofs.XXXXXX") || exit 2
trap 'rm -r -- "${work:?}"' EXIT
cap=$(up bin/memcap)  # no program may take all the memory, where there is something that sees to it
start=$(date +%s)
expect() { echo "$@" >> "$work/expected"; }  # the parts that must end with ok; one that was killed says nothing
part() {  # part NAME COMMAND...: runs it, keeps what it says and how it ended
    name=$1; shift; t=$(date +%s)
    if "$@" > "$work/$name.log" 2>&1; then s=ok; else s=FAILED; fi
    echo "$s" > "$work/$name.end"
    echo "$s  $name ($(($(date +%s) - t)) s): $(tail -1 "$work/$name.log" | cut -c1-200)"
    [ "$s" = ok ] || head -20 "$work/$name.log" | cut -c1-400
}
lake() { (cd proofs && ${cap:+"$cap"} "$LEAN_BIN/lake" "$@"); }
theorems() {  # they rest on the three axioms of Lean and nothing else
    if grep -n -w -E 'sorry|axiom|native_decide|bv_decide|implemented_by|extern|unsafe|unsafeCast|skipKernelTC' proofs/Zepto/*.lean proofs/Main.lean proofs/Meaning.lean proofs/Proofs.lean; then echo "that is not a proof"; return 1; fi
    lake build && lake env lean Proofs.lean > "$work/axioms" || return 1
    tr '\n' ' ' < "$work/axioms" | sed 's/  */ /g; s/\] /]\
/g' > "$work/lines"; cat "$work/lines"
    [ "$(grep -c "depends on axioms: \[propext, Classical.choice, Quot.sound\]" "$work/lines")" = 4 ] || { echo "other axioms, or not four theorems"; return 1; }
    echo "checkFn_sound, checkX86_sound, needs_all, Ahead.needs: propext, Classical.choice, Quot.sound"
}
known() {  # tests/known/: bugs of the compiler that are not repaired and that no program reaches; `zcheck` must refuse what comes out
    for f in proofs/tests/known/*.ir; do
        [ -e "$f" ] || { echo "none is known"; return; }
        build/irdump "$f" "$work/known.dump" && build/irdump-x86 "$f" "$work/known86.dump" build/rt_amd64.elf || return 1
        for d in known known86; do
            proofs/.lake/build/bin/zcheck "$work/$d.dump"; [ $? = 1 ] || { echo "$f, $d: not refused. If the bug is repaired: move it to tests/planted/, see COVERAGE.md, irgen.py:wild"; return 1; }
        done
    done
}
compiler() {
    [ -x "$zc" ] || { echo "proofs/check.sh: no compiler at $zc" >&2; exit 2; }
    expect refuses dump dump86 known programs numbers laws programs86 numbers86
    part refuses python3 proofs/tests/refuses.py
    part dump env ZC="$zc" OUT=build/irdump sh proofs/dump/build.sh
    part dump86 env ZC="$zc" OUT=build/irdump-x86 sh proofs/dump/build-x86.sh
    part known known
    mkdir "$work/ir" "$work/ir86" && python3 proofs/tests/irgen.py "$work/ir" --numbers && python3 proofs/tests/irgen.py --wild "$work/ir" 1 200 || exit 1
    for f in "$work"/ir/*.ir; do sed 's|^target .*|target linux/amd64|' "$f" > "$work/ir86/$(basename "$f")"; done
    for f in proofs/tests/planted/*.ir; do sed 's|^target .*|target linux/amd64|' "$f" > "$work/ir86/$(basename "$f")"; done
    c="python3 proofs/tests/check.py --zc $zc --jobs 1 --exe"
    jobs_=
    part programs $c tests examples compiler/front proofs/tests/planted proofs/tests/planted/*.ir --random 300 & jobs_="$jobs_ $!"
    part numbers $c "$work"/ir/*.ir & jobs_="$jobs_ $!"
    part laws python3 proofs/tests/laws.py --zc "$zc" --random 50 & jobs_="$jobs_ $!"
    part programs86 $c --x86 tests examples compiler/front proofs/tests/planted & jobs_="$jobs_ $!"
    part numbers86 $c --x86 "$work"/ir86/*.ir & jobs_="$jobs_ $!"
    wait $jobs_
    jobs_=
    if [ "$(uname -m)" = arm64 ] || [ "$(uname -m)" = aarch64 ]; then
        expect meaning; part meaning python3 proofs/tests/meaning.py --zc "$zc" --jobs "$jobs" & jobs_="$!"
    else echo "meaning: only on ARM64" >> "$work/left"; fi
    if arch -x86_64 /usr/bin/true 2> /dev/null; then
        expect laws86; expect meaning86; part laws86 python3 proofs/tests/laws.py --x86 --zc "$zc" --random 50 & jobs_="$jobs_ $!"
        part meaning86 python3 proofs/tests/meaning_x86.py --zc "$zc" --on darwin --jobs "$jobs" & jobs_="$jobs_ $!"
    else echo "laws86, meaning86: only on a Mac with Rosetta (tests/meaning_x86.py --on linux: anywhere)" >> "$work/left"; fi
    wait $jobs_
}
[ $# -gt 0 ] || set -- compiler $(for d in proofs/journal proofs/cores; do [ ! -f "$d/check.sh" ] || basename "$d"; done)
others=; whole=
for p in "$@"; do if [ "$p" = compiler ]; then whole=1; expect theorems; else others="$others $p"; expect "$p"; fi; done
[ -z "$whole" ] || part theorems theorems
{ for p in $others; do part "$p" sh "proofs/$p/check.sh"; done; } &  # behind the theorems and one by one: never two `lean` at a time
[ -z "$whole" ] || [ "$(cat "$work/theorems.end")" != ok ] || compiler
wait
s=0
for p in $(cat "$work/expected"); do [ "$(cat "$work/$p.end" 2> /dev/null)" = ok ] || { echo "FAILED  $p"; s=1; }; done
[ ! -f "$work/left" ] || sed 's/^/NOT CHECKED HERE  /' "$work/left"
echo "$(($(date +%s) - start)) s$([ $s = 0 ] || echo ', FAILED')"
exit $s
