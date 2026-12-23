#!/bin/sh
# Builds build/irdump-x86 from the compiler's own sources (compiler/native/ and compiler/x86/, or those of the folder SRC) and dump/main.zepto,
# dump/x86.zepto. The runtime for x86-64 goes to build/rt_amd64.elf: it says which functions leave their result in al only.
#   ZC=build/zc proofs/dump/build-x86.sh            SRC=DIR   OUT=FILE
cd "$(dirname "$0")/../.." || exit 2
zc=${ZC:-build/zc}; src=${SRC:-.}; out=${OUT:-build/irdump-x86}
dir=$out-src
if [ -d "$dir" ]; then rm -r -- "${dir:?}"; fi
mkdir -p "$dir/compiler/native" "$dir/compiler/x86"
cp "$src"/compiler/native/*.zepto "$dir/compiler/native/" && cp "$src"/compiler/x86/*.zepto "$dir/compiler/x86/" || exit 1
if [ -f "$src/native/rt/rt_amd64.elf" ]; then cp "$src/native/rt/rt_amd64.elf" build/rt_amd64.elf || exit 1; fi
# The two lines that are added: where the code of each instruction begins, and what compile_x86 worked with.
add() {  # add LINE FILE NEW: NEW goes before LINE, which is there once
    [ "$(grep -cFx "$1" "$2")" = 1 ] || { echo "build-x86.sh: not once in $2: $1" >&2; exit 1; }
    L=$1 N=$3 awk '$0 == ENVIRON["L"] { print ENVIRON["N"] } { print }' "$2" > "$2.new" && mv "$2.new" "$2"
}
add '            x86_ins(c, ins, next, words)' "$dir/compiler/x86/amd64.zepto" '            dump_ins.append((len(c.w), len(c.jump_at)))'
add '    return Compiled(w, c.rels, c.lines)' "$dir/compiler/x86/amd64.zepto" '    dump_x86.append(DumpX86(c, before))'
sed 's/^fn main() {$/fn selfnative_main() {/' "$dir/compiler/native/main.zepto" > "$dir/main.new" && mv "$dir/main.new" "$dir/compiler/native/main.zepto"
sed 's/^fn main() {$/fn arm64_main() {/' proofs/dump/main.zepto > "$dir/dump.zepto"
cp proofs/dump/x86.zepto "$dir/x86.zepto"
"$zc" build "$dir" -o "$out"
