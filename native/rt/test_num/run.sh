#!/bin/sh
# Tests native/rt/big.c and native/rt/float.c against Go (math/big, strconv, runtime/rt.go).
# Run it in the dev container from the working copy:   bin/heavy sh native/rt/test_num/run.sh
# NUM_SCALE (default 1) multiplies the number of cases, NUM_SEED (default 1) picks them, and
# NUM_COVER=1 also lists the lines of big.c and float.c that no case reaches (gcov).
# The last line is NUM OK or NUM FAILED.
cd "$(dirname "$0")" || exit 1
t=$(mktemp -d) || exit 1
trap 'rm -rf "$t"' EXIT
scale=${NUM_SCALE:-1}
seed=${NUM_SEED:-1}
status=0
start=$(date +%s)
elapsed() { echo "($(($(date +%s) - start)) s)"; }
failed() {
    echo "FAILED: $*"
    status=1
}

# The flags of the real runtime build.
CFLAGS="-std=c11 -O2 -ffreestanding -fno-builtin-printf -fPIC -fvisibility=hidden -ffixed-x18 -ffp-contract=off -fno-stack-protector -DZEPTO_RT_VISIBLE"
WARN="-Wall -Wextra -Werror"
for f in big float; do
    gcc $CFLAGS $WARN -c ../$f.c -o "$t/$f.o" || failed "cannot compile $f.c"
done

# 1. Undefined symbols: only what rt.h declares.
allowed="rt_alloc str_new str_buf str_c fail failc failf overflow rt_sprintf memcpy memmove memset memcmp
    math_Sin math_Cos math_Tan math_Asin math_Acos math_Atan math_Atan2 math_Exp math_Log math_Log2 math_Log10
    math_Pow math_Mod math_Floor math_Ceil math_Round math_RoundToEven math_Sqrt math_Abs math_Trunc"
for f in big float; do
    for s in $(nm -u "$t/$f.o" | awk '{print $2}'); do
        case " $(echo $allowed) " in
        *" $s "*) ;;
        *) failed "$f.o needs $s, which the runtime does not have" ;;
        esac
    done
    echo "$f.o needs: $(nm -u "$t/$f.o" | awk '{print $2}' | tr '\n' ' ')"
done

# 2. No relocations: link both objects into a shared object and look.
if gcc -shared -nostdlib -o "$t/num.so" "$t/big.o" "$t/float.o"; then
    echo "relocations in a shared link: $(readelf -rW "$t/num.so" | awk '$3 ~ /^R_/ {print $3}' | sort | uniq -c | tr -s ' \n' ' ')(calls into the runtime only)"
    if readelf -rW "$t/num.so" | awk '$3 ~ /^R_/ && $3 != "R_AARCH64_JUMP_SLOT"' | grep .; then
        failed "the objects need relocations"
    fi
    for f in big float; do
        size -A "$t/$f.o" | awk -v f="$f.o" '$1 ~ /^\.(data|bss)/ && $2 > 0 {print "FAILED: " f " has writable data in " $1; bad = 1} END {exit bad}' ||
            status=1
    done
else
    failed "cannot link a shared object"
fi

# 3. The hosted harness and the Go reference.
gcc -std=c11 -O2 -Wall -Wextra -Werror -DZEPTO_RT_VISIBLE -c harness.c -o "$t/harness.o" &&
    gcc -o "$t/harness" "$t/harness.o" "$t/big.o" "$t/float.o" -lm || failed "cannot build the harness"
go build -o "$t/gen" gen.go || failed "cannot build gen.go"

# The harness must notice wrong answers: five wrong cases.
if [ $status -eq 0 ]; then
    printf '%s\n' 'F 3ff0000000000000 e -1 1e+01' 'P -31 0 0' 'B add 1 1 3' 'B div 1 0 !00' 'S 0 0' 'END 6' |
        "$t/harness" >"$t/wrong"
    grep -q '^total .* 5 cases, 5 mismatches$' "$t/wrong" || {
        cat "$t/wrong"
        failed "the harness does not notice wrong answers"
    }
fi

# 4. Every case, byte for byte.
if [ $status -eq 0 ]; then
    echo "== cases (seed $seed, scale $scale) $(elapsed)"
    "$t/gen" -seed "$seed" -scale "$scale" | "$t/harness" || failed "mismatches"
fi

# 5. Fewer cases again, with the address and undefined-behaviour sanitizers.
if [ $status -eq 0 ]; then
    echo "== sanitizers $(elapsed)"
    SAN="-fsanitize=address,undefined -fno-sanitize-recover=all -g"
    for f in big float; do
        gcc $CFLAGS $WARN $SAN -c ../$f.c -o "$t/san-$f.o" || failed "cannot compile $f.c with sanitizers"
    done
    gcc -std=c11 -O1 $SAN -DNUM_ASAN -DZEPTO_RT_VISIBLE -Wall -Wextra -c harness.c -o "$t/san-harness.o" &&
        gcc $SAN -o "$t/san-harness" "$t/san-harness.o" "$t/san-big.o" "$t/san-float.o" -lm ||
        failed "cannot build the sanitizer harness"
    if [ $status -eq 0 ]; then
        "$t/gen" -seed $((seed + 1)) -scale 0.05 | ASAN_OPTIONS=detect_leaks=0 "$t/san-harness" ||
            failed "sanitizer run"
    fi
fi

# Optionally (NUM_COVER=1): which lines of big.c and float.c the cases never reach.
if [ "${NUM_COVER:-0}" = 1 ] && [ $status -eq 0 ]; then
    echo "== coverage $(elapsed)"
    src=$(cd .. && pwd)
    mkdir "$t/cov"
    for f in big float; do
        gcc $(echo $CFLAGS | sed 's/-O2/-O0/') --coverage -c "$src/$f.c" -o "$t/cov/$f.o" || failed "coverage build"
    done
    gcc -std=c11 -O2 -DZEPTO_RT_VISIBLE -c harness.c -o "$t/cov/harness.o" &&
        gcc --coverage -o "$t/cov/harness" "$t/cov/harness.o" "$t/cov/big.o" "$t/cov/float.o" -lm || failed "coverage build"
    "$t/gen" -seed "$seed" -scale "$scale" | "$t/cov/harness" >/dev/null
    (cd "$t/cov" && gcov -o . "$src/big.c" "$src/float.c" >/dev/null 2>&1)
    for f in big float; do
        echo "$f.c: lines never run:"
        grep -E '^ *#####:' "$t/cov/$f.c.gcov" | grep -vE '#####: *[0-9]+: *[{}]? *$' | sed 's/^ *#####: *//'
    done
fi

# 6. Speed of common operations (informational; it fails only if a float takes over 3 µs).
if [ $status -eq 0 ]; then
    echo "== speed $(elapsed)"
    "$t/harness" perf >"$t/perf" || failed "perf run"
    cat "$t/perf"
    awk '/formatFloat (shortest|.e. prec 6|.f. prec 2)|showFloat/ { if ($(NF-1) > 3000) bad = 1 } END { exit bad }' "$t/perf" ||
        failed "formatting a float takes over 3 µs"
fi

if [ $status -eq 0 ]; then
    echo "all done $(elapsed)"
    echo "NUM OK"
else
    echo "NUM FAILED"
fi
exit $status
