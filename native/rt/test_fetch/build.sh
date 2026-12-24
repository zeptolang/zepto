#!/bin/sh
# Builds the harness: build.sh OUT [asan]   (clang on the Mac, gcc in the container)
case $1 in /*) out=$1 ;; *) out=$PWD/$1 ;; esac
cd "$(dirname "$0")" || exit 1
cc=${CC:-$(command -v clang || command -v gcc)}
flags="-std=gnu11 -g -DZEPTO_RT_VISIBLE -D_FORTIFY_SOURCE=0 -fno-strict-aliasing -Wall -Wextra -Wno-unused-function -Wno-unused-parameter -ffp-contract=off"
[ "$2" = asan ] && flags="$flags -O1 -DASAN -fsanitize=address,undefined -fno-sanitize-recover=undefined -fno-sanitize=nonnull-attribute -fno-omit-frame-pointer" || flags="$flags -O2"
exec $cc $flags -iquote .. -o "$out" harness.c ../dns.c ../wait.c ../str.c ../map.c ../escape.c ../desc.c ../list.c ../flat.c ../strings.c ../fmt.c ../files.c ../float.c ../math.c ../big.c -lm
