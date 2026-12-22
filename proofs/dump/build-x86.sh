#!/bin/sh
# Builds build/irdump-x86 from the sources of the compiler with the generator for x86-64 (selfnative/ and selfx86/ of the branch
# REF, or of the folder SRC) and dump/main.zepto, dump/x86.zepto. It also takes the runtime for x86-64 from there: build/rt_amd64.elf.
#   ZC=build/zc proofs/dump/build-x86.sh            REF=self-x86   SRC=DIR   OUT=FILE
cd "$(dirname "$0")/../.." || exit 2
zc=${ZC:-build/zc}; ref=${REF:-self-x86}; out=${OUT:-build/irdump-x86}
dir=$out-src
if [ -d "$dir" ]; then rm -r -- "${dir:?}"; fi
mkdir -p "$dir/selfnative" "$dir/selfx86"
if [ -n "$SRC" ]; then
    cp "$SRC"/selfnative/*.zepto "$dir/selfnative/" && cp "$SRC"/selfx86/*.zepto "$dir/selfx86/" || exit 1
    if [ -f "$SRC/native/rt/rt_amd64.elf" ]; then cp "$SRC/native/rt/rt_amd64.elf" build/rt_amd64.elf || exit 1; fi
else
    for f in $(git ls-tree --name-only "$ref" selfnative/ selfx86/ | grep '\.zepto$'); do git show "$ref:$f" > "$dir/$f" || exit 1; done
    git show "$ref:native/rt/rt_amd64.elf" > build/rt_amd64.elf || exit 1
fi
# The two lines that are added: where the code of each instruction begins, and what compile_x86 worked with.
add() {  # add LINE FILE NEW: NEW goes before LINE, which is there once
    [ "$(grep -cFx "$1" "$2")" = 1 ] || { echo "build-x86.sh: not once in $2: $1" >&2; exit 1; }
    L=$1 N=$3 awk '$0 == ENVIRON["L"] { print ENVIRON["N"] } { print }' "$2" > "$2.new" && mv "$2.new" "$2"
}
add '            x86_ins(c, ins, next, words)' "$dir/selfx86/amd64.zepto" '            dump_ins.append((len(c.w), len(c.jump_at)))'
add '    return Compiled(w, c.rels, c.lines)' "$dir/selfx86/amd64.zepto" '    dump_x86.append(DumpX86(c, before))'
sed 's/^fn main() {$/fn selfnative_main() {/' "$dir/selfnative/main.zepto" > "$dir/main.new" && mv "$dir/main.new" "$dir/selfnative/main.zepto"
sed 's/^fn main() {$/fn arm64_main() {/' proofs/dump/main.zepto > "$dir/dump.zepto"
cp proofs/dump/x86.zepto "$dir/x86.zepto"
"$zc" build "$dir" -o "$out"
