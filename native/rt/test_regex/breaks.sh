#!/bin/sh
# Breaks password.c, regex.c and program.go on purpose, one place at a time, in a copy (build/breaks), and checks that run.sh notices.
#   native/rt/test_regex/breaks.sh [regex]        after test_password/run.sh and test_regex/run.sh (it uses their cases), on the
# Mac. With an argument: only regex.c and program.go. The last line is BREAKS OK or BREAKS FAILED.
cd "$(dirname "$0")/../../.." || exit 1
c=build/breaks missed=0 made=0
export DX="${DX-$(cd ../bin && pwd)/dx}"
mkdir -p "$c/native/rt" "$c/build/test_password" "$c/build/test_regex" "$c/runtime" "$c/tests" "$c/examples" || exit 1
cp -R native/rt/*.h native/rt/password.c native/rt/regex.c native/rt/test_regex native/rt/test_password "$c/native/rt/"
cp runtime/web.go "$c/runtime/"
cp native/rt/test_regex/rules.zepto "$c/tests/"
cp build/test_regex/random build/test_regex/files build/test_regex/hostile "$c/build/test_regex/"
{ grep '^K' build/test_password/cases | head -2000; grep '^C' build/test_password/cases | head -60; tail -6 build/test_password/cases; } >"$c/build/test_password/cases"

# whole part settings: without a change the test must pass
whole() {
    (cd "$c" && env $2 "native/rt/$1/run.sh") >"$c/log" 2>&1 && return
    tail -5 "$c/log"
    echo "BREAKS FAILED: $1 does not pass unbroken"
    exit 1
}

# broken part file sed-command: the file must change, and the test of the part must fail
broken() {
    f="$c/native/rt/$2"
    cp "$f" "$c/saved"
    sed "$3" "$c/saved" >"$f"
    made=$((made + 1))
    if cmp -s "$f" "$c/saved"; then
        echo "NOT BROKEN $2: $3" && missed=$((missed + 1))
    elif (cd "$c" && env $4 perl -e "alarm 60; exec @ARGV" "native/rt/$1/run.sh") >"$c/log" 2>&1; then
        echo "MISSED  $2: $3" && missed=$((missed + 1))
    elif grep -q 'errors* generated' "$c/log"; then
        echo "DOES NOT COMPILE $2: $3" && missed=$((missed + 1))
    else
        echo "noticed $2: $3   [$(grep -aE 'DIFFERENT|ERROR|error|LINEAR|panic|FAILED' "$c/log" | head -1 | cut -c1-90)]"
    fi
    cp "$c/saved" "$f"
}

pw() { broken test_password password.c "$1" "SKIP_GO=1 PW_VARIANTS=${2:-fast}"; }
if [ -z "$1" ]; then
whole test_password SKIP_GO=1
pw 's/0xc67178f2/0xc67178f3/'
pw 's/96 \* 8}/64 * 8}/'
pw 's/r < 56 ? 64/r < 57 ? 64/'
pw 's/p->len > 64/p->len >= 64/'
pw 's/(before + n) \* 8/(before * 0 + n) * 8/'
pw 's/se = veorq_u32(se, e)/se = veorq_u32(se, a)/'
pw 's/j->sum\[i\] ^= t\[i\]/j->sum[i] = t[i]/' plain
pw 's/diff |=/diff =/'
pw 's/rounds < 100000/rounds < 99999/'
pw 's/rounds < 100000/rounds <= 100000/'
pw 's/rounds > 10000000/rounds >= 10000000/'
pw 's/rounds > 10000000/rounds > 10000001/'
pw 's/nsalt < 32/nsalt < 30/'
pw 's/nkey != 64/nkey < 64/'
pw 's/if (parts == 4) return j;/if (parts == 9) return j;/' san
pw 's/c |= 0x20;//'
pw "s/hash->p\[i\] == '+'/hash->p[i] == '-'/"
pw 's/m\[nsalt + 3\] = 1/m[nsalt + 2] = 1/'
pw 's/return j->left == 0/return j->left <= 100/'
fi

rx() { broken test_regex regex.c "$1" SKIP_GO=1; }
whole test_regex SKIP_GO=1
rx 's/r > word(set, 6/r >= word(set, 6/'
rx 's/word(set, 4) - 1/word(set, 4) - 2/'
rx 's/word(set, 4) - 1/word(set, 4)/'
rx "s/ || r == '_'//"
rx "s/if (a == '.n') c |= BEGIN_LINE;//"
rx "s/if (b < 0) c |= END_TEXT | END_LINE;/if (b < 0) c |= END_TEXT;/"
rx 's/is_word(a) != is_word(b) ? WORD : NO_WORD/is_word(a) != is_word(b) ? NO_WORD : WORD/'
rx 's/t.pos++, t.match = false/t.pos++/'
rx 's/t.pos++, /t.pos += list[0] > 0, /'
rx 's/t->seen\[i\] = t->pos;//'
rx 's/n <= 64 ?/n <= 128 ?/'
rx 's/conditions(r, ahead)/conditions(ahead, r)/'
rx 's/s->len - at, &ahead/s->len - at + 1, \&ahead/'
rx 's/t->todo\[k++\] = x >> 3, t->todo/t->todo/'
rx 's/== (u32)r : in_set/== ((u32)r \& 0xffff) : in_set/'
rx 's/if (nlist == 0) return 0;/& for (volatile i64 q = 0; q < at \/ 1024; q++);/' # time that grows with the square

whole test_regex RX_N=24000
pg() { broken test_regex test_regex/program.go "$1" RX_N=24000; }
pg 's/syntax.FoldCase != 0/syntax.FoldCase == 99/'
pg 's/f != r; f =/f == 0; f =/'
pg 's/p\[1\] >= 0x80/p[1] > 0x80/'
pg 's/opAlt|to(in.Arg)/opAlt|to(in.Out)/'
pg 's/	*looks = 1$//'
pg 's/r <= p\[1\] \&\& r < 0x80/r < p[1] \&\& r < 0x80/'
pg 's/key := fmt.Sprint(set)/key := fmt.Sprint(set[:5])/'
pg 's/uint32(3+len(code)+u.set)/uint32(4+len(code)+u.set)/'
echo "$made places broken, $missed not noticed"
[ $missed -eq 0 ] && echo "BREAKS OK" || { echo "BREAKS FAILED"; exit 1; }
