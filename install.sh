#!/bin/sh
# Installs Zepto for this user:   curl -fsSL https://raw.githubusercontent.com/zeptolang/zepto/main/install.sh | sh
# It downloads one archive, compares it with its SHA-256 sum, unpacks it into ~/.zepto and links the command as
# ~/.zepto/bin/zepto. Nothing else is changed; to uninstall, delete ~/.zepto (and ~/.cache/zepto).
#   ZEPTO_VERSION  a version such as 0.2.7 (default: the latest release)
#   ZEPTO_HOME     the folder instead of ~/.zepto
#   ZEPTO_FROM     where the archives and SHA256SUMS are: a URL or a folder (default: the releases on GitHub)
set -eu
main() { # a function, so that a download that breaks off runs nothing
    die() { printf 'install.sh: %s\n' "$1" >&2; exit 1; }
    case $(uname -s)/$(uname -m) in
    Darwin/arm64) system=darwin-arm64 ;;
    Darwin/x86_64)
        # a terminal under Rosetta says x86_64 on an Apple processor too
        [ "$(sysctl -n hw.optional.arm64 2> /dev/null)" = 1 ] || die "there is no Zepto for Macs with an Intel processor"
        system=darwin-arm64 ;;
    Linux/aarch64 | Linux/arm64) system=linux-arm64 ;;
    Linux/x86_64) system=linux-amd64 ;;
    *) die "there is no Zepto for $(uname -s) on $(uname -m), only for macOS (arm64) and Linux (arm64, x86-64)" ;;
    esac
    [ -n "${ZEPTO_HOME:-}${HOME:-}" ] || die "HOME is not set; set ZEPTO_HOME to the folder for Zepto"
    home=${ZEPTO_HOME:-${HOME:-}/.zepto}
    github=https://github.com/zeptolang/zepto/releases
    if [ -n "${ZEPTO_FROM:-}" ]; then from=$ZEPTO_FROM
    elif [ -n "${ZEPTO_VERSION:-}" ]; then from=$github/download/v$ZEPTO_VERSION
    else from=$github/latest/download
    fi
    tmp=$(mktemp -d)
    new=
    trap 'rm -rf "$tmp"; [ -z "$new" ] || rm -rf "$new"' EXIT
    get() {
        case $from in
        http://* | https://*)
            if command -v curl > /dev/null; then curl -fsSL -o "$tmp/$1" "$from/$1"
            elif command -v wget > /dev/null; then wget -qO "$tmp/$1" "$from/$1"
            else die "curl or wget is needed to download Zepto"
            fi ;;
        *) cp "$from/$1" "$tmp/$1" ;;
        esac || die "cannot get $from/$1"
    }
    get SHA256SUMS
    line=$(grep " zepto-[0-9.]*-$system\.tar\.gz\$" "$tmp/SHA256SUMS") || die "this release has no archive for $system"
    want=${line%% *} archive=${line##* }
    name=${archive%.tar.gz}
    [ -z "${ZEPTO_VERSION:-}" ] || [ "$name" = "zepto-$ZEPTO_VERSION-$system" ] || die "$from has $archive, not version $ZEPTO_VERSION"
    echo "Downloading $archive"
    get "$archive"
    if command -v sha256sum > /dev/null; then sum=$(sha256sum "$tmp/$archive"); else sum=$(shasum -a 256 "$tmp/$archive"); fi
    [ "${sum%% *}" = "$want" ] || die "$archive is damaged: its SHA-256 sum is ${sum%% *}, not $want"
    mkdir -p "$home/bin"
    tar -xzf "$tmp/$archive" -C "$tmp"
    # First everything is in its place under another name: a full disk leaves what was installed before as it is.
    new=$home/$name.new old=$home/$name.old
    rm -rf "$new" "$old"
    mv "$tmp/$name" "$new" || die "cannot write to $home"
    if [ -e "$home/$name" ]; then mv "$home/$name" "$old"; fi # the same version once more
    mv "$new" "$home/$name"
    rm -rf "$old"
    ln -sf "../$name/bin/zepto" "$home/bin/zepto"
    "$home/$name/lib/zepto/zc" > /dev/null 2>&1 || [ $? -lt 126 ] || die "Zepto is in $home/$name, but this system does not run its compiler"
    echo "Installed $("$home/bin/zepto" version) in $home/$name"
    if [ $system = linux-amd64 ] && ! { command -v clang && command -v ld.lld; } > /dev/null; then
        echo "Programs for x86-64 are compiled with clang and ld.lld, version 18 or newer, which are missing: apt install clang lld"
    fi
    case ":$PATH:" in
    *":$home/bin:"*) ;;
    *) printf 'To have the command `zepto`, add this line to the profile of your shell:\n    export PATH="%s/bin:$PATH"\n' "$home" ;;
    esac
}
main
