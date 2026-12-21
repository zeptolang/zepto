#!/bin/sh
# onel.sh TAG SRC OUT: as one.sh, for Linux on ARM64. TAG b*: as today; t*: x28 reserved, then tstate_elf.py on the finished program
set -e
abs() { echo "$(cd "$(dirname "$1")" && pwd -P)/$(basename "$1")"; }
tag=$1 src=$(abs "$2") out=$(abs "$3"); cd "$(dirname "$0")/.."
R=$(pwd -P) T=${MCT:-$R/../../mc-threads}
case $tag in b*) fl= ;; *) fl="-ffixed-x28 -DTHREAD_REG" ;; esac
export TARGET=linux/arm64
# ll.sh as it is, but the linker keeps the relocations (they are dropped again below)
mkdir -p "$R/build/lld"; real=$(ls "$HOME"/.rustup/toolchains/stable-*/lib/rustlib/*/bin/rust-lld | head -1)
printf '#!/bin/sh\nshift 2\nexec "%s" -flavor gnu --emit-relocs --no-relax -e _tstart --image-base=0x3a5c10000000 "$@"\n' "$real" > "$R/build/lld/lld-$tag"; chmod +x "$R/build/lld/lld-$tag"
case $tag in t*) export LLD="$R/build/lld/lld-$tag" ;; esac
RT=$R/build/rt$tag RT_FLAGS="$fl $RTX" ZC=1 sh "$T/native/release_test/ll.sh" "$R/../bin/zc" "$src" "$out" > "$out.log" 2>&1 || { tail -5 "$out.log"; exit 1; }
case $tag in t*) /usr/bin/python3 "$R/tools/tstate_elf.py" "$out" "$out.t" && mv "$out.t" "$out" && chmod +x "$out" ;; esac
