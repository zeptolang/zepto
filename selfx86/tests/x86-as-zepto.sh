#!/bin/sh
# zc in place of `zepto` for the suites of tests/native: what they build or test with --native is for x86-64, and what they build
# through Go as the reference is for ARM64, by the own generator too. So every suite compares the two processors:
#   python3 tests/native/webfetch.py selfx86/tests/x86-as-zepto.sh        (Mac or container; webdiff.py: x86-webdiff.py)
# ZEPTO_ZC: a zc for this system, default build/zc on a Mac and build/zc-linux in the container.
root=$(cd "$(dirname "$(readlink -f "$0")")/../.." && pwd)
case $(uname -s) in Darwin) os=darwin; zc=$root/build/zc ;; *) os=linux; zc=$root/build/zc-linux ;; esac
export ZEPTO_ZC="${ZEPTO_ZC:-$zc}"
arch=arm64
[ "$ZEPTO_NATIVE" = 1 ] && arch=amd64
for a in "$@"; do [ "$a" = --native ] && arch=amd64; done
export ZEPTO_TARGET=$os/$arch ZEPTO_RT="$root/native/rt/rt_$arch.elf" ZEPTO_TLS="$root/native/rt/tls_$arch.elf" ZEPTO_NATIVE=1
exec sh "$root/selfgen/tests/zc-as-zepto.sh" "$@"
