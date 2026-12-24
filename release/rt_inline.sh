#!/bin/sh
# Writes native/rt/rt_inline.ll: the small functions of the runtime as LLVM IR, which `zepto build --release` gives to the
# clang of the user, so that it inlines them into the program. All else of the runtime comes from the images that every
# build uses, rt_arm64.elf and rt_amd64.elf; the file names their functions and data, so it is made after them and is
# committed with them. Run this after every change of the runtime, when both images are built, on a Mac, with the LLVM
# that also builds rt_amd64.elf:
#   release/rt_inline.sh [OUT]        LLVM=dir of clang, llvm-*   IMAGES=dir of the images
# The same sources, images and tools give the same bytes. rt_inline.py says what is taken.
set -e
export LC_ALL=C # the order of `*` is in the file
cd "$(dirname "$0")/.."
out=${1:-native/rt/rt_inline.ll}
llvm=${LLVM:-/opt/homebrew/opt/llvm@22/bin}
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
python3 release/rt_src.py "$t/src"
C="-std=gnu11 -O2 -w -ffreestanding -fPIC -fvisibility=hidden -ffp-contract=off -fno-strict-aliasing -fwrapv -fno-math-errno
   -fno-stack-protector -fno-asynchronous-unwind-tables -fno-unwind-tables -fno-ident -nostdlibinc"
module() { # module ARCH TRIPLE FLAGS: the runtime as one module, and the names and sizes of the image and of the module
    a=$1 triple=$2; shift 2
    mkdir "$t/$a"; pids=
    for f in "$t"/src/*.c; do
        (cd "$t/src" && "$llvm/clang" --target=$triple $C "$@" -flto -c "${f##*/}" -o "$t/$a/$(basename "$f" .c).bc") & pids="$pids $!"
    done
    for p in $pids; do wait "$p"; done
    "$llvm/llvm-link" -S -o "$t/$a.ll" "$t/$a"/*.bc
    "$llvm/clang" --target=$triple -fPIC -O0 -w -c "$t/$a.ll" -o "$t/$a.o"
    "$llvm/llvm-nm" -S "$t/$a.o" > "$t/$a.module"
    "$llvm/llvm-nm" -S "${IMAGES:-native/rt}/rt_$a.elf" > "$t/$a.image"
}
module arm64 aarch64-linux-gnu -ffixed-x18 -mno-outline-atomics & one=$!
module amd64 x86_64-linux-gnu & two=$!
wait $one; wait $two
python3 release/rt_inline.py "$t/arm64" "$t/amd64" "$t/out.ll" $WHY
names() { sed -n 's/^;;@\([^ ]*\).*/\1/p' "$1" | sort; }
if [ -f "$out" ]; then # a function that is no longer there makes programs slower, and no test sees that
    names "$out" > "$t/was"; names "$t/out.ll" > "$t/now"
    lost=$(comm -23 "$t/was" "$t/now" | tr '\n' ' ')
    [ -z "$lost" ] || echo "NO LONGER IN $out: $lost"
fi
cp "$t/out.ll" "$out"
