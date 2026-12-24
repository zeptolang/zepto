#!/bin/sh
# Builds wide.c (texts in JSON and cells in CSV, 16 bytes at a time, against the plain ways) and runs it: as it is, with the address and
# undefined behaviour sanitizers, on a Mac with ARM64 also for x86-64; each with random texts of its own.
#   native/rt/test_json/wide.sh [CASES] [SEED]        the last line is WIDE OK or FAILED
cd "$(dirname "$0")" || exit 1
t=$(mktemp -d) || exit 1
trap 'rm -r -- "${t:?}"' EXIT
n=${1:-300000} seed=${2:-1}
# What json.c and misc.c name and these texts never reach.
echo '#include <stdlib.h>' >"$t/rest.c"
for f in badIndex bigAdd bigDiv bigLit bigMod bigOf cmpBig clock_before clock_told eqMap eqSet fail failc failf iadd idiv imod list_new_far map_has map_key map_new \
    map_next map_set map_val pw_keep_token pw_token rec_date rec_sha rec_text rec_time rec_token rt_begins rt_carry rt_clock_linux rt_extend \
    rt_now rt_plenty rt_show_map rt_sprintf setFrom showBig showInt text_own value_copy; do echo "void $f(void) { abort(); }"; done >>"$t/rest.c"
for v in rec_on rec_run rt_os rt_stack_hi rt_stack_lo; do echo "long long $v;"; done >>"$t/rest.c"
one() { # NAME CASES SEED FLAGS...
    name=$1 cases=$2 s=$3; shift 3
    ${CC:-cc} -std=gnu11 -DZEPTO_RT_VISIBLE -D_FORTIFY_SOURCE=0 -I.. "$@" wide.c "$t/rest.c" ../desc.c ../str.c ../strings.c ../float.c ../list.c ../flat.c ../math.c \
        -o "$t/$name" -lm >"$t/$name.txt" 2>&1 && "$t/$name" "$cases" "$s" >>"$t/$name.txt" 2>&1
    echo $? >"$t/$name.exit"
}
one plain "$n" "$seed" -O2 -Wall & one checked $((n / 5)) $((seed + 1)) -g -O1 -fsanitize=address,undefined -fno-sanitize-recover=all &
all="plain checked"
if [ "$(uname -sm)" = "Darwin arm64" ]; then one x86-64 "$n" $((seed + 2)) -O2 -arch x86_64 & all="$all x86-64"; fi
wait
bad=0
for a in $all; do
    echo "== $a"; tail -12 "$t/$a.txt" | cut -c1-400
    [ "$(cat "$t/$a.exit")" = 0 ] || bad=1
done
[ $bad = 0 ] && echo "WIDE OK" || { echo "WIDE FAILED"; exit 1; }
