#!/bin/sh
# Puts the Zepto compiler written in Zepto together as one program folder, DIR (default build/zc-src):
# DIR/self/ (the files of self/), DIR/selfnative/ and DIR/selfgen/. A folder is one program and Zepto has
# no imports, so the three parts are copied side by side; the `main` of self/ and of selfnative/ become
# `self_main` and `selfnative_main` (selfgen/main.zepto calls the first for check, typed, ...). Nothing
# else is changed. Then, if ZEPTO is given (a zepto binary), builds it: ZEPTO build DIR -o OUT.
#   selfgen/build.sh [DIR]                      only the sources
#   ZEPTO=build/zepto/bin/zepto OUT=build/zc selfgen/build.sh
export LC_ALL=C  # the order of `*` is in the texts of selftools/pack.sh
cd "$(dirname "$0")/.." || exit 2
dir=${1:-build/zc-src}
case "$dir" in build/*) ;; *) echo "build.sh: the folder must be under build/" >&2; exit 2 ;; esac
[ -d "$dir" ] && rm -r "$dir"
mkdir -p "$dir/self" "$dir/selfnative" "$dir/selfgen" "$dir/selfll" "$dir/selfx86" "$dir/selfreplay"
for f in self/*.zepto; do
    sed 's/^fn main() {$/fn self_main() {/' "$f" > "$dir/$f"
done
for f in selfnative/*.zepto; do
    sed 's/^fn main() {$/fn selfnative_main() {/' "$f" > "$dir/$f"
done
cp selfgen/*.zepto "$dir/selfgen/"
cp selfll/*.zepto "$dir/selfll/"  # the release build through LLVM (selfll/llgen.zepto)
cp selfx86/*.zepto "$dir/selfx86/"  # the generator for x86-64
cp selfreplay/*.zepto "$dir/selfreplay/"  # zepto replay and zepto diff
sh selftools/pack.sh "$dir/selftools"  # spec, explore, test --hostile, with the texts they carry
[ -z "$ZEPTO" ] || "$ZEPTO" build "$dir" -o "${OUT:-build/zc}"
