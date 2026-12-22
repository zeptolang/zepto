#!/bin/sh
# Checks everything in proofs/: the theorems, then the compiler of this checkout against them. About two minutes; exit status 1 if anything fails.
#   proofs/run.sh            ZC=build/zc (a built compiler)   LAKE=lake (Lean 4.37.1)   TMPDIR   JOBS=2
# The slower tests of the tests are by hand: tests/rules.py (is every rule of the checker needed?) and tests/planted.py (are mistakes
# planted in the compiler found?), after a change of Zepto/Walk.lean, Check.lean, Simp.lean or irgen.py.
cd "$(dirname "$0")/.." || exit 2
zc=${ZC:-build/zc}; lake=${LAKE:-lake}; jobs=${JOBS:-2}
[ -x "$zc" ] || { echo "proofs/run.sh: no compiler at $zc" >&2; exit 2; }
work=$(mktemp -d "${TMPDIR:-/tmp}/proofs.XXXXXX") || exit 2
trap 'rm -r -- "${work:?}"' EXIT
start=$(date +%s)
part() {  # part NAME COMMAND...: runs it, keeps what it says and how it ended
    name=$1; shift; t=$(date +%s)
    if "$@" > "$work/$name.log" 2>&1; then s=ok; else s=FAILED; fi
    echo "$s" > "$work/$name.end"
    echo "$s  $name ($(($(date +%s) - t)) s): $(tail -1 "$work/$name.log" | cut -c1-200)"
    [ "$s" = ok ] || head -20 "$work/$name.log" | cut -c1-400
}
theorems() {  # they rest on the three axioms of Lean and nothing else
    (cd proofs && "$lake" build) || return 1
    (cd proofs && "$lake" env lean Proofs.lean) > "$work/axioms" || return 1
    tr '\n' ' ' < "$work/axioms" | sed 's/  */ /g; s/\] /]\
/g' > "$work/lines"; cat "$work/lines"
    [ "$(grep -c "depends on axioms: \[propext, Classical.choice, Quot.sound\]" "$work/lines")" = 2 ] || { echo "other axioms, or not two theorems"; return 1; }
    if grep -n "sorry\|native_decide\|bv_decide\|^axiom" proofs/Zepto/*.lean; then echo "that is not a proof"; return 1; fi
    echo "checkFn_sound and checkX86_sound: propext, Classical.choice, Quot.sound"
}
part theorems theorems
[ "$(cat "$work/theorems.end")" = ok ] || exit 1
part dump env ZC="$zc" OUT=build/irdump sh proofs/dump/build.sh
mkdir "$work/ir" "$work/ir86" && python3 proofs/tests/irgen.py "$work/ir" --numbers && python3 proofs/tests/irgen.py --wild "$work/ir" 1 200 || exit 1
c="python3 proofs/tests/check.py --zc $zc --jobs 1"
part programs $c tests examples self proofs/tests/planted proofs/tests/planted/*.ir --random 300 &
part numbers $c "$work"/ir/*.ir &
part laws python3 proofs/tests/laws.py --zc "$zc" --random 50 &
wait
case $(uname -m) in arm64|aarch64) part meaning python3 proofs/tests/meaning.py --zc "$zc" --jobs "$jobs" ;; *) echo "--  meaning: only on ARM64" ;; esac &
if [ -d selfx86 ]; then src=.; elif git rev-parse -q --verify self-x86 > /dev/null; then src=; else src=none; fi
if [ "$src" = none ]; then echo "--  x86-64: no generator here"; else
    for f in "$work"/ir/*.ir; do sed 's|^target .*|target linux/amd64|' "$f" > "$work/ir86/$(basename "$f")"; done
    part dump86 env ZC="$zc" SRC="$src" OUT=build/irdump-x86 sh proofs/dump/build-x86.sh
    part programs86 $c --x86 tests examples self proofs/tests/planted &
    part numbers86 $c --x86 "$work"/ir86/*.ir &
    if [ "$src" = . ] && arch -x86_64 /usr/bin/true 2> /dev/null; then wait; part meaning86 python3 proofs/tests/meaning_x86.py --zc "$zc" --on darwin --jobs "$jobs" & fi
fi
wait
echo "$(($(date +%s) - start)) s"
! grep -q FAILED "$work"/*.end
