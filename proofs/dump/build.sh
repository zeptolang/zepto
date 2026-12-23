#!/bin/sh
# Builds build/irdump from the compiler's own sources (compiler/native/*.zepto, or those of the folder SRC) and dump/main.zepto.
#   ZC=build/zc proofs/dump/build.sh            SRC=DIR OUT=FILE: another copy of compiler/native/ (proofs/tests/planted.py)
cd "$(dirname "$0")/../.." || exit 2
zc=${ZC:-build/zc}; src=${SRC:-compiler/native}; out=${OUT:-build/irdump}
dir=$out-src
if [ -d "$dir" ]; then rm -r -- "${dir:?}"; fi
mkdir -p "$dir"
for f in "$src"/*.zepto; do
    sed 's/^fn main() {$/fn selfnative_main() {/' "$f" > "$dir/$(basename "$f")"
done
# The one line that is added: compile_arm64 leaves what it worked with.
n=$(grep -c '^    return Compiled(c.w, c.rels, c.lines)$' "$dir/arm64.zepto")
[ "$n" = 1 ] || { echo "build.sh: arm64.zepto has $n places where compile_arm64 ends, 1 expected" >&2; exit 1; }
sed 's/^    return Compiled(c.w, c.rels, c.lines)$/    dump_code.append(c)\
    return Compiled(c.w, c.rels, c.lines)/' "$dir/arm64.zepto" > "$dir/arm64.new" && mv "$dir/arm64.new" "$dir/arm64.zepto"
cp proofs/dump/main.zepto "$dir/dump.zepto"
"$zc" build "$dir" -o "$out"
