#!/bin/sh
# Makes the files of a release from this checkout and an earlier Zepto; no Go anywhere.
#   ZEPTO=path/to/zepto release/build.sh [TARGET ...]      TARGET: darwin/arm64 linux/arm64 linux/amd64 (default: all)
#   ZEPTO=path/to/zepto release/build.sh dev               only the compiler for this system: build/zepto/bin/zepto
#   release/build.sh --check-rt                            compares rt_src.py with the runtime of the trials (on a Mac)
# ZEPTO is the command of an installed or unpacked Zepto (default: the one in PATH); release/bootstrap.sh fetches one.
# Needs Python 3 and patch, and no clang: the compiler has generators of its own for both processors.
#
# The compiler is built three times: by ZEPTO, by the result, and by the result of that. The last two must be the same
# file, else nothing is written. The files are in build/release/: one archive for each target and SHA256SUMS. The same
# checkout gives the same bytes, whichever Zepto and system it started from.
set -e
export LC_ALL=C # one order of `*` and sort everywhere: it is in the files
cd "$(dirname "$0")/.."
say() { printf '%s\n' "$*"; }
die() { printf 'release/build.sh: %s\n' "$*" >&2; exit 1; }
if [ "$1" = --check-rt ]; then
    d=build/check-rt; rm -rf "$d"; mkdir -p "$d"
    python3 release/rt_src.py "$d/ours"
    sh native/release_test/rt.sh "$d/trial" -flto
    cp native/x86/start.c "$d/trial/native/rt/start.c" # rt.sh copies it only for Linux
    diff -r "$d/ours" "$d/trial/native/rt" && say "rt_src.py: the same sources as native/release_test/rt.sh"
    exit
fi
read -r version < VERSION
zepto=${ZEPTO:-$(command -v zepto || true)}
[ -n "$zepto" ] && [ -x "$zepto" ] || die "an earlier Zepto is needed: ZEPTO=path/to/zepto $0 (release/bootstrap.sh fetches one)"
[ $# -gt 0 ] || set -- darwin/arm64 linux/arm64 linux/amd64
case $(uname -s)/$(uname -m) in
Darwin/*) host=darwin/arm64 ;;
Linux/aarch64 | Linux/arm64) host=linux/arm64 ;;
Linux/x86_64) host=linux/amd64 ;;
*) die "no Zepto runs on $(uname -s)/$(uname -m)" ;;
esac
out=build/release
rm -rf "$out"; mkdir -p "$out"
say "Zepto $version, starting from $("$zepto" version) on $host"

# package ZC TARGET DIR: lays out a package
python3 release/rt_src.py build/rt-src
(cd build/rt-src && cksum *) > build/rt-src.sum
package() {
    rm -rf "$3"; mkdir -p "$3/bin" "$3/lib/zepto"
    cp release/zepto.sh "$3/bin/zepto"
    cp "$1" "$3/lib/zepto/zc"
    cp release/llvm.sh selftools/zt selftools/mcp.sh selfreplay/replay.sh native/rt/rt_arm64.elf native/rt/rt_amd64.elf \
        native/rt/tls_arm64.elf native/rt/tls_amd64.elf build/rt-src.sum VERSION "$3/lib/zepto"
    cp -R build/rt-src "$3/lib/zepto/rt-src"
    echo "$2" > "$3/lib/zepto/TARGET"
    cp LICENSE THIRD-PARTY.md SPEC.md SPEC-ops.md SPEC-python.md "$3"
    find "$3" -type f -exec chmod 644 {} +
    chmod 755 "$3/bin/zepto" "$3/lib/zepto/zc"
}

ZEPTO= sh selfgen/build.sh build/zc-src
"$zepto" build build/zc-src -o build/zc1
package build/zc1 $host build/stage1
build/stage1/bin/zepto build build/zc-src -o build/zc2
package build/zc2 $host build/zepto
build/zepto/bin/zepto build build/zc-src -o build/zc3
cmp build/zc2 build/zc3 || die "no fixed point: the compiler built by itself builds another compiler"
if cmp -s build/zc1 build/zc2; then say "fixed point: the first build already"; else say "fixed point: the second build"; fi

if [ "$1" = dev ]; then say "build/zepto/bin/zepto is ready"; exit; fi

for t in "$@"; do
    name=zepto-$version-$(echo "$t" | tr / -)
    build/zepto/bin/zepto build --target "$t" build/zc-src -o build/zc-target
    [ $t != $host ] || cmp build/zc-target build/zc2
    package build/zc-target "$t" "$out/$name"
    python3 release/pack.py "$out/$name" "$out/$name.tar.gz"
    rm -r "${out:?}/$name"
done
cd "$out"
if command -v sha256sum > /dev/null; then sha256sum *.tar.gz; else shasum -a 256 *.tar.gz; fi > SHA256SUMS
cat SHA256SUMS
