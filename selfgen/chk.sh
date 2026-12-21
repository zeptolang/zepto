#!/bin/sh
# Development: put the compiler together and check it (no build).
cd "$(dirname "$0")/.." && sh selfgen/build.sh build/zc-src && build/zepto check build/zc-src 2>&1 | head -${1:-40}
