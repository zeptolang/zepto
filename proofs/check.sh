#!/bin/sh
# Checks everything in proofs/: the theorems, then the compiler of this checkout against them, then the other parts (journal/, cores/).
# About two minutes; exit status 1 if anything fails.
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
part() {  # part NAME COMMAND...: runs it, keeps what it says and how it ended
    name=$1; shift; t=$(date +%s)
    if "$@" > "$work/$name.log" 2>&1; then s=ok; else s=FAILED; fi
    echo "$s" > "$work/$name.end"
    echo "$s  $name ($(($(date +%s) - t)) s): $(tail -1 "$work/$name.log" | cut -c1-200)"
    [ "$s" = ok ] || head -20 "$work/$name.log" | cut -c1-400
}
lake() { (cd proofs && ${cap:+"$cap"} "$LEAN_BIN/lake" "$@"); }
theorems() {  # they rest on the three axioms of Lean and nothing else
    if grep -n -w -E 'sorry|axiom|native_decide|bv_decide|implemented_by|extern|unsafe|unsafeCast|skipKernelTC' proofs/Zepto/*.lean; then echo "that is not a proof"; return 1; fi
    lake build && lake env lean Proofs.lean > "$work/axioms" || return 1
    tr '\n' ' ' < "$work/axioms" | sed 's/  */ /g; s/\] /]\
/g' > "$work/lines"; cat "$work/lines"
    [ "$(grep -c "depends on axioms: \[propext, Classical.choice, Quot.sound\]" "$work/lines")" = 4 ] || { echo "other axioms, or not four theorems"; return 1; }
    echo "checkFn_sound, checkX86_sound, needs_all, Ahead.needs: propext, Classical.choice, Quot.sound"
}
compiler() {
    [ -x "$zc" ] || { echo "proofs/check.sh: no compiler at $zc" >&2; exit 2; }
    part theorems theorems
    [ "$(cat "$work/theorems.end")" = ok ] || return
    part dump env ZC="$zc" OUT=build/irdump sh proofs/dump/build.sh
    part dump86 env ZC="$zc" OUT=build/irdump-x86 sh proofs/dump/build-x86.sh
    mkdir "$work/ir" "$work/ir86" && python3 proofs/tests/irgen.py "$work/ir" --numbers && python3 proofs/tests/irgen.py --wild "$work/ir" 1 200 || exit 1
    for f in "$work"/ir/*.ir; do sed 's|^target .*|target linux/amd64|' "$f" > "$work/ir86/$(basename "$f")"; done
    c="python3 proofs/tests/check.py --zc $zc --jobs 1"
    part programs $c tests examples self proofs/tests/planted proofs/tests/planted/*.ir --random 300 &
    part numbers $c "$work"/ir/*.ir &
    part laws python3 proofs/tests/laws.py --zc "$zc" --random 50 &
    part programs86 $c --x86 tests examples self proofs/tests/planted &
    part numbers86 $c --x86 "$work"/ir86/*.ir &
    wait
    case $(uname -m) in arm64|aarch64) part meaning python3 proofs/tests/meaning.py --zc "$zc" --jobs "$jobs" ;; *) echo "--  meaning: only on ARM64" ;; esac &
    if arch -x86_64 /usr/bin/true 2> /dev/null; then part meaning86 python3 proofs/tests/meaning_x86.py --zc "$zc" --on darwin --jobs "$jobs"
    else echo "--  meaning86: only on a Mac with Rosetta (tests/meaning_x86.py --on linux: anywhere)"; fi &
    wait
}
[ $# -gt 0 ] || set -- compiler $(for d in proofs/journal proofs/cores; do [ ! -f "$d/check.sh" ] || basename "$d"; done)
for p in "$@"; do if [ "$p" = compiler ]; then compiler; else part "$p" sh "proofs/$p/check.sh"; fi; done
echo "$(($(date +%s) - start)) s"
! grep -q FAILED "$work"/*.end
