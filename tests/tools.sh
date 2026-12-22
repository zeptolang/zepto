#!/bin/bash
# The tools around a program (spec, context, explore, diff, mcp, test --hostile and --mutate) as the installed command gives
# them: the tests of selftools/, with `zepto` in place of the scripts that they call there.   usage: tests/tools.sh path/to/zepto
zepto=$(cd "$(dirname "$1")" && pwd)/$(basename "$1") && [ -x "$zepto" ] || { echo "usage: tests/tools.sh path/to/zepto"; exit 2; }
lib=$(python3 -c 'import os, sys; print(os.path.dirname(os.path.dirname(os.path.realpath(sys.argv[1]))))' "$zepto")/lib/zepto # it may be a link
ZEPTO_TARGET=$(cat "$lib/TARGET") ZEPTO_ZC=$lib/zc bad=0
ZEPTO_RT=$lib/rt_${ZEPTO_TARGET#*/}.elf ZEPTO_TLS=$lib/tls_${ZEPTO_TARGET#*/}.elf
export ZEPTO_TARGET ZEPTO_ZC ZEPTO_RT ZEPTO_TLS # for the tests that call the compiler itself
top=$(cd "$(dirname "$0")/.." && pwd) d=$(mktemp -d) && trap 'rm -rf "$d"' EXIT
mkdir "$d/build" "$d/tests" "$d/native" && cd "$top" && cp -R selftools examples SPEC.md "$d" && cp tests/example.* "$d/tests" && ln -s "$lib" "$d/native/rt" && ln -s "$lib/zc" "$d/build/zc" && cd "$d" || exit 2
for x in "zt:" "mcp.sh:mcp" "changes.sh:diff"; do
    printf '#!/bin/sh\nunset ZEPTO_TARGET ZEPTO_ZC ZEPTO_RT ZEPTO_TLS\nexec "%s" %s "$@"\n' "$zepto" "${x#*:}" > "selftools/${x%%:*}"
    chmod +x "selftools/${x%%:*}"
done
sed 's/\["--help"\]/["--nope"]/' "$top/selftools/tests/mcp/client.py" > selftools/tests/mcp/client.py # `zepto mcp --help` is no mistake
one() { "$@" > said 2>&1 || { echo "FAIL $*"; grep -v "^ok\|^done" said | tail -n 12; bad=1; }; }
for t in spec explore hostile mutate; do one bash selftools/tests/$t.sh; done
one python3 selftools/tests/changes/test_changes.py
one python3 selftools/tests/mcp/test_context.py
one python3 selftools/tests/mcp/client.py
[ $bad = 0 ] && echo "TOOLS OK" || { echo "TOOLS FAILED"; exit 1; }
