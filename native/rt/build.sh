#!/bin/sh
# Builds the runtime blob native/rt/rt_arm64.elf from the C files next to it. The blob is committed,
# so building the compiler needs no C compiler; run this only after changing the runtime:
#   bin/dx sh native/rt/build.sh        (GCC 14 and binutils for aarch64, as in the dev container)
# The blob is one position-independent image with no relocations and no libc. The compiler copies it
# into every program and calls its functions by the addresses in its symbol table.
# For tests: RT_FLAGS=-DZEPTO_RUNTIME_TESTS RT_OUT=/tmp/rt.elf makes another one, in which the disk can be made slow or fail.
set -e
cd "$(dirname "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
CFLAGS="-std=c11 -O2 -ffreestanding -fno-builtin-printf -fPIC -fvisibility=hidden -ffixed-x18 -ffp-contract=off
    -fno-stack-protector -fno-omit-frame-pointer -fno-math-errno -fno-asynchronous-unwind-tables -fno-unwind-tables -fno-ident -Wall -Wextra -Werror $RT_FLAGS"
out=${RT_OUT:-rt_arm64.elf}
objs=""
for f in *.c; do
    gcc $CFLAGS -c "$f" -o "$t/${f%.c}.o"
    objs="$objs $t/${f%.c}.o"
done
ld -pie -Ttext=0x400 --no-dynamic-linker -z noexecstack -z norelro --hash-style=sysv --build-id=none -e rt_start -o "$t/rt.elf" $objs
if readelf -rW "$t/rt.elf" | grep -q R_AARCH64; then
    echo "the runtime needs relocations: remove static tables of pointers"
    readelf -rW "$t/rt.elf" | head -20
    exit 1
fi
if nm -u "$t/rt.elf" | grep -q .; then
    echo "undefined symbols:"
    nm -u "$t/rt.elf"
    exit 1
fi
strip --strip-debug "$t/rt.elf"
cp "$t/rt.elf" "$out"
echo "$(basename "$out"): $(stat -c %s "$out") bytes, $(nm "$out" | grep -c ' [Tt] ') functions"
