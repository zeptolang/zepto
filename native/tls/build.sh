#!/bin/sh
# Builds the TLS blob: build.sh [arm64|x86]   ->   native/tls/tls_arm64.elf, native/tls/tls_x86.elf
#
# One image for Linux and macOS, as with the runtime (native/rt/build.sh). Needs Rust with the target
# below, clang and lld; downloads nothing (--offline): the crates of Cargo.lock must be in cargo's cache.
# The blob is not committed. The same sources and tools give the same bytes.
#
# The target is Android, not Linux: there is no difference in the calling convention, and it has what we
# need for a blob that also runs on macOS: the compilers keep away from register x18, which macOS
# overwrites. Nothing of Android itself is used; -nostdlibinc and the check at the end make sure.
set -e
cd "$(dirname "$0")"
arch=${1:-arm64}
case $arch in
arm64) target=aarch64-linux-android; fixed="-ffixed-x18" ;;
x86) target=x86_64-linux-android; fixed="-mno-red-zone" ;;
*) echo "arm64 or x86?"; exit 2 ;;
esac
llvm=${LLVM:-/opt/homebrew/opt/llvm@22/bin}
lld=${LLD:-/opt/homebrew/opt/lld@22/bin/ld.lld}
[ -d /opt/homebrew/opt/rustup/bin ] && PATH=/opt/homebrew/opt/rustup/bin:$PATH
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$PWD/target}"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT

u=$(echo $target | tr - _)
# No paths of this computer in the blob.
home=$(cd && pwd)
export CARGO_ENCODED_RUSTFLAGS="--remap-path-prefix=$PWD=/tls$(printf '\037')--remap-path-prefix=$home=/home"
export "CC_$u=$llvm/clang" "AR_$u=$llvm/llvm-ar"
export "CFLAGS_$u=--target=$target -ffreestanding -nostdlibinc -DRING_CORE_NOSTDLIBINC=1 $fixed -ffile-prefix-map=$home=/home"
cargo build --offline --locked --release --target $target
"$llvm/clang" --target=$target -std=c11 -O2 -ffreestanding -fno-builtin -fPIC $fixed -Wall -Wextra -Werror \
    -fno-stack-protector -fno-unwind-tables -fno-asynchronous-unwind-tables -c mem.c -o "$t/mem.o"
keep=$(sed -n 's/.*LONG(\(ztls_[a-z_]*\)).*/\1/p' blob.ld; sed 's/LONG(/\
/g' blob.ld | sed -n 's/^\(ztls_[a-z_]*\)).*/\1/p')
"$lld" -pie --no-dynamic-linker -T blob.ld --gc-sections --pack-dyn-relocs=relr -z norelro -z rodynamic \
    -z max-page-size=4096 --build-id=none --hash-style=sysv $(for k in $keep; do echo "-u $k"; done) -e ztls_init \
    -o "$t/b.elf" "$t/mem.o" "$CARGO_TARGET_DIR/$target/release/libztls.a"

# What the runtime and the linker rely on.
bad() { echo "build.sh: $1"; exit 1; }
[ -z "$("$llvm/llvm-nm" -u "$t/b.elf")" ] || bad "undefined symbols: $("$llvm/llvm-nm" -u "$t/b.elf")"
"$llvm/llvm-readelf" -rW "$t/b.elf" | grep -qE " R_(AARCH64|X86_64)_" && bad "a relocation that is not RELATIVE"
"$llvm/llvm-objdump" -d --no-show-raw-insn "$t/b.elf" > "$t/b.s"
if [ $arch = arm64 ]; then
    grep -qwE '[xw]18' "$t/b.s" && bad "register x18 is used"
    grep -qwE 'svc|hvc|tpidr_el0' "$t/b.s" && bad "a system call or a thread register"
else
    grep -qE '[[:space:]]syscall$|%fs:' "$t/b.s" && bad "a system call or a thread register"
fi
"$llvm/llvm-strip" --strip-all -o "tls_$arch.elf" "$t/b.elf"
size() { "$llvm/llvm-readelf" -SW "$t/b.elf" | sed 's/\[ */[/' | awk -v s="$1" '$2 == s {print "0x" $6}'; }
words=$("$llvm/llvm-readelf" -rW "$t/b.elf" | sed -n '/\.relr\.dyn/s/.*contains \([0-9]*\) entries.*/\1/p')
printf 'tls_%s.elf: %d bytes: code %d, constants %d, tables with addresses %d, zero %d; %d relocations in %d bytes\n' $arch \
    "$(wc -c < tls_$arch.elf)" "$(size .text)" "$(size .rodata)" "$(size .data.rel.ro)" "$(size .bss)" "$words" "$(size .relr.dyn)"
