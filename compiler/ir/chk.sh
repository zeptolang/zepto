#!/bin/sh
# Development: put the compiler together and check it (no build).   ZEPTO=path/to/zepto compiler/ir/chk.sh [LINES]
cd "$(dirname "$0")/../.." && sh compiler/ir/build.sh build/zc-src && "${ZEPTO:-build/zepto/bin/zepto}" check build/zc-src 2>&1 | head -${1:-40}
