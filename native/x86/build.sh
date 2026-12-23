#!/bin/sh
# Builds a runtime image, native/rt/rt_amd64.elf or with ARCH=arm64 native/rt/rt_arm64.elf, from the C files of native/rt:
# one position-independent image for Linux and macOS, without relocations and without a libc. The images are committed;
# after a change of the runtime run release/rt_image.sh, which calls this for both, on a Mac, with the LLVM that also
# builds the TLS blob (native/tls/build.sh):
#   native/x86/build.sh [OUT]        LLVM=dir of clang, llvm-*   LLD=ld.lld   RT_DIR=another folder of sources
# The same sources and tools give the same bytes.
# The files are compiled one by one and then joined to one module, only so that the few functions marked with EVERYWHERE
# in rt.h are inlined in all of them; to inline more between the files made the image larger and no program faster.
set -e
export LC_ALL=C # the order of `*` and sort is in the image
here=$(cd "$(dirname "$0")" && pwd)
arch=${ARCH:-amd64}
case $arch in
amd64) target="--target=x86_64-linux-gnu" ;;
arm64) target="--target=aarch64-linux-gnu -ffixed-x18 -mno-outline-atomics" ;; # macOS keeps x18 for itself
*) echo "build.sh: ARCH is amd64 or arm64" >&2; exit 2 ;;
esac
out=${1:-$here/../rt/rt_$arch.elf}
case $out in /*) ;; *) out=$PWD/$out ;; esac
llvm=${LLVM:-/opt/homebrew/opt/llvm@22/bin}
lld=${LLD:-/opt/homebrew/opt/lld@22/bin/ld.lld}
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
cd "${RT_DIR:-$here/../rt}"
CFLAGS="$target -std=c11 -O2 -ffreestanding -fno-builtin-printf -fPIC -fvisibility=hidden -ffp-contract=off -fno-strict-aliasing -fwrapv
    -fno-stack-protector -fno-omit-frame-pointer -fno-math-errno -fno-asynchronous-unwind-tables -fno-unwind-tables -fno-ident
    -nostdlibinc -Wall -Wextra -Werror"
pids=
for f in *.c; do "$llvm/clang" $CFLAGS -flto -c "$f" -o "$t/${f%.c}.bc" & pids="$pids $!"; done
for p in $pids; do wait "$p"; done
"$llvm/llvm-link" -S -o "$t/rt.ll" "$t"/*.bc
"$llvm/clang" $CFLAGS -Wno-override-module -mllvm -inline-threshold=-10000 -mllvm -hot-cold-split=false \
    -ffunction-sections -fdata-sections -c "$t/rt.ll" -o "$t/rt.o"
# A function with a result of 8 bits (bool) sets only al: the names go into the image as ret8$NAME, and the generator
# extends what such a function returns (compiler/x86/amd64.zepto). A result of 16 bits would need the same: there is none.
sed -n 's/^define [^@]* i\([0-9]*\) @\([A-Za-z0-9_.]*\)(.*/\1 \2/p' "$t/rt.ll" | sort -u > "$t/rets"
if grep -q '^16 ' "$t/rets"; then echo "build.sh: a function returns 16 bits: $(grep '^16 ' "$t/rets" | head -3)"; exit 1; fi
[ $arch = amd64 ] || : > "$t/rets"
sed -n -E 's/^(1|8) (.*)$/--defsym=ret8$\2=1/p' "$t/rets" | sort -u > "$t/ret8"
"$lld" -pie --no-dynamic-linker -T "$here/image.ld" -z noexecstack -z norelro -z max-page-size=65536 --build-id=none \
    --hash-style=sysv --no-undefined --no-relax -Map "$t/rt.map" -e rt_start @"$t/ret8" -o "$t/rt.elf" "$t/rt.o"
bad() { echo "build.sh: $1"; exit 1; }
[ -z "$("$llvm/llvm-nm" -u "$t/rt.elf")" ] || bad "undefined symbols: $("$llvm/llvm-nm" -u "$t/rt.elf")"
"$llvm/llvm-readelf" -rW "$t/rt.elf" | grep -q 'R_X86_64\|R_AARCH64' && bad "a relocation"
"$llvm/llvm-strip" --strip-debug -o "$t/out.elf" "$t/rt.elf"
# What refers to what, for `zc link --release`, which takes only the functions that a program can reach.
python3 "$here/../../release/rt_parts.py" "$t/rt.o" "$t/rt.map" "$t/rt.elf" "$t/parts"
"$llvm/llvm-objcopy" --add-section ".parts=$t/parts" "$t/out.elf"
cp "$t/out.elf" "$out"
echo "$(basename "$out"): $(wc -c < "$out" | tr -d ' ') bytes, $("$llvm/llvm-nm" "$out" | grep -c ' [Tt] ') functions, $(wc -l < "$t/ret8" | tr -d ' ') of them give 8 bits"
