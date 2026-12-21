cd "$(dirname "$0")/../.."; export RT_LIB=/tmp/rt.a; rm -f $RT_LIB
for p in "$@"; do n=$(basename $p .zepto); KEEP=/tmp/p.c sh native/release_test/release.sh build/zepto $p /tmp/c_$n 2>/tmp/err || { echo "$n: does not build: $(grep -m2 'error\|not supp\|undefined' /tmp/err | cut -c1-200)"; continue; }
[ -f /tmp/rt.a ] || :
build/zepto build --native $p -o /tmp/n_$n; /tmp/n_$n < /dev/null > /tmp/a 2>/tmp/ae; a=$?; /tmp/c_$n < /dev/null > /tmp/b 2>/tmp/be; b=$?
grep -v '^    at ' /tmp/ae > /tmp/ae2; cmp -s /tmp/a /tmp/b && cmp -s /tmp/ae2 /tmp/be && [ $a = $b ] && echo "$n: same ($(wc -l < /tmp/a) lines, status $a)" || { echo "$n DIFFERS: status $a $b"; diff /tmp/a /tmp/b | head -4; diff /tmp/ae2 /tmp/be | head -4; }; done
