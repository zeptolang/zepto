#!/bin/sh
# Builds a program from its C with a runtime of rtlib.sh:   native/x86/link.sh TARGET RT.a PROG.c OUT
set -e
here=$(cd "$(dirname "$0")" && pwd)
target=$1 rt=$2 src=$3 out=$4
F="-O2 -std=gnu11 -w -fno-strict-aliasing -ffp-contract=off -fno-omit-frame-pointer -fno-math-errno -fwrapv"
case $target in
*-apple-*)
    clang -target "$target" -mmacos-version-min=11 $F -Dget_etext=x86_data_start -Dget_end=x86_data_end "$src" "$here/start.c" "$rt" -o "$out" ;;
*)
    lld=${LLD:-$(ls "$HOME"/.rustup/toolchains/stable-*/lib/rustlib/*/bin/rust-lld | head -1)} # any ld.lld will do
    clang -target "$target" $F -ffreestanding -fno-stack-protector -c "$src" -o "$out.o"
    clang -target "$target" $F -ffreestanding -fno-stack-protector -c "$here/start.c" -o "$out.start.o"
    "$lld" -flavor gnu -static -z noexecstack -o "$out" "$out.start.o" "$out.o" "$rt"
    rm -f "$out.o" "$out.start.o" ;;
esac
