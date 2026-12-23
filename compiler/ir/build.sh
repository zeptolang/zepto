#!/bin/sh
# Puts the Zepto compiler written in Zepto together as one program folder, DIR (default build/zc-src):
# DIR/compiler/front/ (the files of compiler/front/), DIR/compiler/native/ and DIR/compiler/ir/. A folder is one program and Zepto has
# no imports, so the three parts are copied side by side; the `main` of compiler/front/ and of compiler/native/ become
# `self_main` and `selfnative_main` (compiler/ir/main.zepto calls the first for check, typed, ...). Nothing
# else is changed. Then, if ZEPTO is given (a zepto binary), builds it: ZEPTO build DIR -o OUT.
#   compiler/ir/build.sh [DIR]                      only the sources
#   ZEPTO=build/zepto/bin/zepto OUT=build/zc compiler/ir/build.sh
export LC_ALL=C  # the order of `*` is in the texts of tools/pack.sh
cd "$(dirname "$0")/../.." || exit 2
dir=${1:-build/zc-src}
case "$dir" in build/*) ;; *) echo "build.sh: the folder must be under build/" >&2; exit 2 ;; esac
[ -d "$dir" ] && rm -r "$dir"
mkdir -p "$dir/compiler/front" "$dir/compiler/native" "$dir/compiler/ir" "$dir/compiler/llvm" "$dir/compiler/x86" "$dir/replay"
for f in compiler/front/*.zepto; do
    sed 's/^fn main() {$/fn self_main() {/' "$f" > "$dir/$f"
done
for f in compiler/native/*.zepto; do
    sed 's/^fn main() {$/fn selfnative_main() {/' "$f" > "$dir/$f"
done
cp compiler/ir/*.zepto "$dir/compiler/ir/"
cp compiler/llvm/*.zepto "$dir/compiler/llvm/"  # the release build through LLVM (compiler/llvm/llgen.zepto)
cp compiler/x86/*.zepto "$dir/compiler/x86/"  # the generator for x86-64
cp replay/*.zepto "$dir/replay/"  # zepto replay and zepto diff
sh tools/pack.sh "$dir/tools"  # spec, explore, test --hostile, with the texts they carry
[ -z "$ZEPTO" ] || "$ZEPTO" build "$dir" -o "${OUT:-build/zc}"
