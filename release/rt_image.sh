#!/bin/sh
# After a change of the runtime (native/rt/*.[ch]): builds what is committed of it, native/rt/rt_arm64.elf, rt_amd64.elf
# and rt_inline.ll, and the sheets of its functions (native/release_test/sigs.txt, compiler/llvm/sigs.zepto), from which rt_inline.ll
# takes the names: so they come first. On a Mac, with LLVM 22; the same sources and tools give the same bytes. 10 to 30 seconds.
#   release/rt_image.sh            writes them
#   release/rt_image.sh --check    says whether those that are there are made from these sources
set -e
cd "$(dirname "$0")/.."
if [ "$1" = --check ]; then
    t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
    ARCH=arm64 sh native/x86/build.sh "$t/rt_arm64.elf" > /dev/null & one=$!
    ARCH=amd64 sh native/x86/build.sh "$t/rt_amd64.elf" > /dev/null & two=$!
    wait $one; wait $two
    IMAGES=$t sh release/rt_inline.sh "$t/rt_inline.ll" > /dev/null
    for f in rt_arm64.elf rt_amd64.elf rt_inline.ll; do
        cmp "$t/$f" "native/rt/$f" || { echo "rt_image.sh: native/rt/$f is not made from these sources" >&2; exit 1; }
    done
    sh compiler/llvm/sigs.sh --check
    echo "made from these sources: rt_arm64.elf rt_amd64.elf rt_inline.ll"
    exit
fi
ARCH=arm64 sh native/x86/build.sh & one=$!
ARCH=amd64 sh native/x86/build.sh & two=$!
sh native/release_test/sigs.sh
sh compiler/llvm/sigs.sh
wait $one; wait $two
sh release/rt_inline.sh
