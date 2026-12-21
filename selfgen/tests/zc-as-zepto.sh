#!/bin/sh
# zc in place of zepto for tests/native/webdiff.py: `zc-as-zepto.sh build --native SVC -o OUT` is
# `build/zc build SVC -o OUT --target $ZEPTO_TARGET` (default linux/arm64) with the runtime of this
# working copy; any other command goes to build/zepto. Give the Go build as the reference:
#   python3 tests/native/webdiff.py selfgen/tests/zc-as-zepto.sh tests/native/web/kinds.zepto --ref build/zepto
#   ln -s ../selfgen/tests/zc-as-zepto.sh build/zcz; python3 tests/native/diff.py build/zcz --ref build/zepto tests/native
root=$(cd "$(dirname "$(readlink -f "$0")")/../.." && pwd)  # also through a link (tests/native/diff.py keeps its caches next to it)
if [ "$1" = build ] && [ "$2" = --native ]; then
    shift 2
    src="" out=""
    while [ $# -gt 0 ]; do
        case "$1" in
            -o) out=$2; shift 2 ;;
            *) src=$1; shift ;;
        esac
    done
    exec "$root/build/zc" build "$src" -o "$out" --target "${ZEPTO_TARGET:-linux/arm64}" --rt "$root/native/rt/rt_arm64.elf"
fi
exec "$root/build/zepto" "$@"
