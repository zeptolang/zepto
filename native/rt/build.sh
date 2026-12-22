#!/bin/sh
# Builds a runtime for tests from the C files next to it, where there is GCC and no LLVM, as in the dev container (GCC 14
# and binutils for aarch64). The committed images are of LLVM: after a change of the runtime run release/rt_image.sh.
#   HOOKS=FILE bin/dx sh native/rt/build.sh    it obeys ZEPTO_TEST_FSYNC and ZEPTO_TEST_KILL (journal.c)
# Without HOOKS it writes rt_arm64.elf beside itself, for a copy of the folder (tests/test_runtime.sh).
# The blob is one position-independent image with no relocations and no libc. The compiler copies it
# into every program and calls its functions by the addresses in its symbol table.
set -e
export LC_ALL=C # the order of `*` is in the blob
out=rt_arm64.elf hooks=
[ -z "$HOOKS" ] || { out=$(realpath -m "$HOOKS") hooks=-DZEPTO_RUNTIME_TESTS; mkdir -p "$(dirname "$out")"; }
cd "$(dirname "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
CFLAGS="-std=c11 -O2 -mno-outline-atomics -ffreestanding -fno-builtin-printf -fPIC -fvisibility=hidden -ffixed-x18 -ffp-contract=off
    -fno-stack-protector -fno-omit-frame-pointer -fno-math-errno -fno-asynchronous-unwind-tables -fno-unwind-tables -fno-ident -Wall -Wextra -Werror"
objs=""
for f in *.c; do
    gcc $CFLAGS $hooks -c "$f" -o "$t/${f%.c}.o"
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
