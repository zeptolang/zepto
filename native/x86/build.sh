#!/bin/sh
# Builds the runtime for x86-64, native/rt/rt_amd64.elf, from the C files of native/rt: one position-independent image
# for Linux and macOS, without relocations and without a libc, as native/rt/build.sh does for ARM64. The image is committed; run this
# after every change of the runtime, on a Mac, with the LLVM that also builds the TLS blob (native/tls/build.sh):
#   native/x86/build.sh [OUT]        LLVM=dir of clang, llvm-*   LLD=ld.lld   RT_DIR=another folder of sources
# The same sources and tools give the same bytes.
set -e
export LC_ALL=C # the order of `*` and sort is in the image
here=$(cd "$(dirname "$0")" && pwd)
out=${1:-$here/../rt/rt_amd64.elf}
case $out in /*) ;; *) out=$PWD/$out ;; esac
llvm=${LLVM:-/opt/homebrew/opt/llvm@22/bin}
lld=${LLD:-/opt/homebrew/opt/lld@22/bin/ld.lld}
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
cd "${RT_DIR:-$here/../rt}"
CFLAGS="--target=x86_64-linux-gnu -std=c11 -O2 -ffreestanding -fno-builtin-printf -fPIC -fvisibility=hidden -ffp-contract=off
    -fno-stack-protector -fno-omit-frame-pointer -fno-math-errno -fno-asynchronous-unwind-tables -fno-unwind-tables -fno-ident
    -nostdlibinc -Wall -Wextra -Werror"
pids=
for f in *.c; do
    { "$llvm/clang" $CFLAGS -S -emit-llvm "$f" -o "$t/${f%.c}.ll" && "$llvm/clang" $CFLAGS -c "$f" -o "$t/${f%.c}.o"; } & pids="$pids $!"
done
for p in $pids; do wait "$p"; done
# A function with a result of 8 bits (bool) sets only al: the names go into the image as ret8$NAME, and the generator
# extends what such a function returns (selfx86/amd64.zepto). A result of 16 bits would need the same: there is none.
sed -n 's/^define [^@]* i\([0-9]*\) @\([A-Za-z0-9_.]*\)(.*/\1 \2/p' "$t"/*.ll | sort -u > "$t/rets"
if grep -q '^16 ' "$t/rets"; then echo "build.sh: a function returns 16 bits: $(grep '^16 ' "$t/rets" | head -3)"; exit 1; fi
sed -n -E 's/^(1|8) (.*)$/--defsym=ret8$\2=1/p' "$t/rets" | sort -u > "$t/ret8"
"$lld" -pie --no-dynamic-linker -T "$here/image.ld" -z noexecstack -z norelro -z max-page-size=65536 --build-id=none \
    --hash-style=sysv --no-undefined -e rt_start @"$t/ret8" -o "$t/rt.elf" $(ls "$t"/*.o | sort)
bad() { echo "build.sh: $1"; exit 1; }
[ -z "$("$llvm/llvm-nm" -u "$t/rt.elf")" ] || bad "undefined symbols: $("$llvm/llvm-nm" -u "$t/rt.elf")"
"$llvm/llvm-readelf" -rW "$t/rt.elf" | grep -q R_X86_64 && bad "a relocation"
"$llvm/llvm-strip" --strip-debug -o "$t/out.elf" "$t/rt.elf"
cp "$t/out.elf" "$out"
echo "$(basename "$out"): $(wc -c < "$out" | tr -d ' ') bytes, $("$llvm/llvm-nm" "$out" | grep -c ' [Tt] ') functions, $(wc -l < "$t/ret8" | tr -d ' ') of them give 8 bits"
