#!/bin/sh
# Builds the compiler of branch `next` as build/zepto-next: the reference of the differential test
# (tests/native/diff.sh uses it when it exists). Run on the host from the working copy: it needs git
# and the dev container (../../bin/dx).
set -e
cd "$(dirname "$0")/../.."
rm -rf build/next-src
mkdir -p build/next-src
git archive "${1:-next}" | tar -x -C build/next-src
../../bin/dx sh -c 'cd build/next-src && CGO_ENABLED=0 go build -trimpath -o ../zepto-next . && cd .. && rm -rf next-src'
echo "build/zepto-next is the compiler of $(git rev-parse --short "${1:-next}")"
