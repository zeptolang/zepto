#!/bin/sh
# From the source alone to a compiler: fetches the published Zepto that release/SEED names for this system, checks its
# SHA-256 sum, and builds the compiler of this checkout with it (release/build.sh): build/zepto/bin/zepto.
#   release/bootstrap.sh                 the compiler
#   release/bootstrap.sh all             and the files of a release
#   ZEPTO_SEED=DIR release/bootstrap.sh  takes the archive from a folder instead of from GitHub; the sum must be the same
# Needs Python 3, patch and curl; on x86-64 also clang and ld.lld.
set -eu
cd "$(dirname "$0")/.."
case $(uname -s)/$(uname -m) in
Darwin/arm64) system=darwin-arm64 ;;
Linux/aarch64 | Linux/arm64) system=linux-arm64 ;;
Linux/x86_64) system=linux-amd64 ;;
*) echo "bootstrap.sh: there is no Zepto for $(uname -s) on $(uname -m)" >&2; exit 1 ;;
esac
line=$(grep "$system\.tar\.gz\$" release/SEED)
want=${line%% *} archive=${line##* }
name=${archive%.tar.gz}
version=${name#zepto-} version=${version%-"$system"}
dir=build/seed-$version
mkdir -p "$dir"
if [ -n "${ZEPTO_SEED:-}" ]; then cp "$ZEPTO_SEED/$archive" "$dir/$archive"
elif [ ! -f "$dir/$archive" ]; then
    url=https://github.com/zeptolang/zepto/releases/download/v$version/$archive
    curl -fsSL -o "$dir/$archive" "$url" || { echo "bootstrap.sh: cannot download $url (ZEPTO_SEED=DIR takes it from a folder)" >&2; exit 1; }
fi
if command -v sha256sum > /dev/null; then sum=$(sha256sum "$dir/$archive"); else sum=$(shasum -a 256 "$dir/$archive"); fi
[ "${sum%% *}" = "$want" ] || { echo "bootstrap.sh: $dir/$archive has the SHA-256 sum ${sum%% *}, but release/SEED says $want" >&2; exit 1; }
tar -xzf "$dir/$archive" -C "$dir"
echo "seed: $archive, $want"
export ZEPTO="$PWD/$dir/$name/bin/zepto"
if [ "${1:-}" = all ]; then exec release/build.sh; else exec release/build.sh dev; fi
