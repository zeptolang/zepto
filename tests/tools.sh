#!/bin/bash
# The tools around a program (spec, context, explore, mcp, test --hostile) as the installed command gives
# them: the tests of tools/, with `zepto` in place of the scripts that they call there.   usage: tests/tools.sh path/to/zepto
zepto=$(cd "$(dirname "$1")" && pwd)/$(basename "$1") && [ -x "$zepto" ] || { echo "usage: tests/tools.sh path/to/zepto"; exit 2; }
lib=$(python3 -c 'import os, sys; print(os.path.dirname(os.path.dirname(os.path.realpath(sys.argv[1]))))' "$zepto")/lib/zepto # it may be a link
ZEPTO_TARGET=$(cat "$lib/TARGET") ZEPTO_ZC=$lib/zc bad=0
ZEPTO_RT=$lib/rt_${ZEPTO_TARGET#*/}.elf ZEPTO_TLS=$lib/tls_${ZEPTO_TARGET#*/}.elf
export ZEPTO_TARGET ZEPTO_ZC ZEPTO_RT ZEPTO_TLS # for the tests that call the compiler itself
top=$(cd "$(dirname "$0")/.." && pwd) d=$(mktemp -d) && trap 'rm -rf "$d"' EXIT
mkdir "$d/build" "$d/tests" "$d/native" && cd "$top" && cp -R tools examples SPEC.md "$d" && cp tests/example.* "$d/tests" && ln -s "$lib" "$d/native/rt" && ln -s "$lib/zc" "$d/build/zc" && cd "$d" || exit 2
for x in "zt:" "mcp.sh:mcp"; do
    printf '#!/bin/sh\nunset ZEPTO_TARGET ZEPTO_ZC ZEPTO_RT ZEPTO_TLS\nexec "%s" %s "$@"\n' "$zepto" "${x#*:}" > "tools/${x%%:*}"
    chmod +x "tools/${x%%:*}"
done
sed 's/\["--help"\]/["--nope"]/' "$top/tools/tests/mcp/client.py" > tools/tests/mcp/client.py # `zepto mcp --help` is no mistake
one() { "$@" > said 2>&1 || { echo "FAIL $*"; grep -v "^ok\|^done" said | tail -n 12; bad=1; }; }
for t in spec explore hostile; do one bash tools/tests/$t.sh; done
one python3 tools/tests/mcp/test_context.py
one python3 tools/tests/mcp/client.py
[ $bad = 0 ] && echo "TOOLS OK" || { echo "TOOLS FAILED"; exit 1; }
