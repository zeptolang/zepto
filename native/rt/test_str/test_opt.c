// Exhaustive unit tests for str.c (strEq, strCmp, str_new, str_c, str_buf) and
// strings.c fast paths (canonical 0/1-byte table, SWAR find/count, chunked splits,
// fast intBase/strToInt, str_join, strCat, strSlice).
#define _GNU_SOURCE
#define _FORTIFY_SOURCE 0
#include <assert.h>
#include <limits.h>
#include <setjmp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "rt.h"
#include "strings.h"

i64 strEq(Str *a, Str *b);
i64 strCmp(Str *a, Str *b);

// Minimal freestanding runtime stand-ins (linked with str.c and strings.c).
#ifndef ZEPTO_RT_VISIBLE
void *memcpy(void *d, const void *s, size_t n) {
    unsigned char *p = d;
    const unsigned char *q = s;
    while (n--) *p++ = *q++;
    return d;
}
void *memmove(void *d, const void *s, size_t n) {
    unsigned char *p = d;
    const unsigned char *q = s;
    if (p < q) {
        while (n--) *p++ = *q++;
    } else {
        while (n--) p[n] = q[n];
    }
    return d;
}
void *memset(void *d, int c, size_t n) {
    unsigned char *p = d;
    while (n--) *p++ = (unsigned char)c;
    return d;
}
int memcmp(const void *a, const void *b, size_t n) {
    const unsigned char *p = a, *q = b;
    for (; n--; p++, q++)
        if (*p != *q) return *p < *q ? -1 : 1;
    return 0;
}
#endif

void *rt_alloc(u64 size, int kind) {
    (void)kind;
    void *p = calloc(1, size ? (size_t)size : 1);
    if (!p) abort();
    return p;
}

List *list_new(i64 len, i64 esz, int kind) {
    List *l = rt_alloc(sizeof(List), SCAN);
    l->len = l->cap = len;
    l->esz = esz;
    l->kind = kind;
    if (len > 0) l->data = rt_alloc((u64)(len * esz), kind);
    return l;
}

void list_push(List *l, u64 w) {
    if (l->len == l->cap) {
        i64 cap = l->cap < 8 ? 8 : l->cap * 2;
        void *d = rt_alloc((u64)(cap * 8), l->kind);
        if (l->len > 0) memcpy(d, l->data, (size_t)(l->len * 8));
        l->data = d;
        l->cap = cap;
    }
    ((u64 *)l->data)[l->len++] = w;
}

void *rt_box(u64 w) {
    u64 *p = rt_alloc(8, SCAN);
    *p = w;
    return p;
}

static jmp_buf *fail_jb;
static char last_err[512];

_Noreturn void fail(Str *m) {
    size_t n = (size_t)m->len < sizeof(last_err) - 1 ? (size_t)m->len : sizeof(last_err) - 1;
    memcpy(last_err, m->p, n);
    last_err[n] = 0;
    if (!fail_jb) {
        fprintf(stderr, "unexpected fail: %s\n", last_err);
        exit(2);
    }
    longjmp(*fail_jb, 1);
}
_Noreturn void failc(const char *m) {
    snprintf(last_err, sizeof last_err, "%s", m);
    if (!fail_jb) {
        fprintf(stderr, "unexpected failc: %s\n", last_err);
        exit(2);
    }
    longjmp(*fail_jb, 1);
}
_Noreturn void failf(const char *fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    vsnprintf(last_err, sizeof last_err, fmt, ap);
    va_end(ap);
    if (!fail_jb) {
        fprintf(stderr, "unexpected failf: %s\n", last_err);
        exit(2);
    }
    longjmp(*fail_jb, 1);
}
bool rt_short_float(const u8 *s, i64 n, f64 *out) { (void)s, (void)n, (void)out; return false; }
i64 rt_parse_float(const u8 *s, i64 n, f64 *out) {
    (void)s;
    (void)n;
    (void)out;
    return 2;
}

static int ref_cmp(const u8 *a, i64 an, const u8 *b, i64 bn) {
    i64 n = an < bn ? an : bn;
    for (i64 i = 0; i < n; i++) {
        if (a[i] != b[i]) return a[i] < b[i] ? -1 : 1;
    }
    return an < bn ? -1 : an > bn ? 1 : 0;
}

static void check_eq_cmp(Str *a, Str *b) {
    int want_cmp = ref_cmp(a->p, a->len, b->p, b->len);
    int want_eq = want_cmp == 0;
    i64 got_eq = strEq(a, b);
    i64 got_cmp = strCmp(a, b);
    int got_sign = got_cmp < 0 ? -1 : got_cmp > 0 ? 1 : 0;
    if (got_eq != want_eq || got_sign != want_cmp) {
        fprintf(stderr, "FAIL eq/cmp len=(%lld,%lld) want=(%d,%d) got=(%lld,%lld)\n",
                (long long)a->len, (long long)b->len, want_eq, want_cmp, (long long)got_eq, (long long)got_cmp);
        exit(1);
    }
}

static void test_one_byte_and_eq_cmp(void) {
    // 1. Canonical empty and 256 one-byte strings across all constructors
    Str *e1 = str_new((const u8 *)"", 0);
    Str *e2 = str_c("");
    Str *e3 = strSlice(str_c("abc"), 2, FROM_START, 1, FROM_START, 1);
    assert(e1 == e2 && e2 == e3 && e1->len == 0);

    u8 all[256];
    for (int i = 0; i < 256; i++) all[i] = (u8)i;
    Str *sall = str_new(all, 256);

    for (int i = 0; i < 256; i++) {
        u8 b = (u8)i;
        Str *a = str_new(&b, 1);
        Str *at = strAt(sall, i);
        Str *bk = strBack(sall, i - 256);
        Str *sub = strSub(sall, i, 1);
        assert(a == at && at == bk && bk == sub);
        assert(a->len == 1 && a->p[0] == b);
        if (i < 128) assert(chr(i) == a);
        if (i > 0) {
            char cs[2] = {(char)i, 0};
            assert(str_c(cs) == a);
        }
    }

    // 2. Canonical 1-byte vs non-canonical 1-byte (stack literal / str_buf)
    for (int i = 0; i < 256; i++) {
        u8 bi = (u8)i;
        Str lit_i = {1, &bi};
        Str *can_i = strAt(sall, i);
        for (int j = 0; j < 256; j += (j == i || j == i - 1 || j == i + 1 ? 1 : 17)) {
            u8 bj = (u8)j;
            Str lit_j = {1, &bj};
            Str *can_j = strAt(sall, j);
            check_eq_cmp(can_i, can_j);
            check_eq_cmp(can_i, &lit_j);
            check_eq_cmp(&lit_i, can_j);
            check_eq_cmp(&lit_i, &lit_j);
        }
        check_eq_cmp(can_i, e1);
        check_eq_cmp(e1, can_i);
    }

    // 3. Exhaustive lengths 0..64 differing at every position + high bytes 0x80..0xFF
    u8 buf1[80], buf2[80];
    for (int len = 0; len <= 40; len++) {
        for (int k = 0; k < len; k++) buf1[k] = (u8)(0x40 + (k * 37) % 190);
        Str *a = str_new(buf1, len);
        Str *same = str_new(buf1, len);
        check_eq_cmp(a, a);
        check_eq_cmp(a, same);
        // Prefix / suffix length differences
        if (len > 0) {
            Str sh = {len - 1, a->p}; // shared p!
            check_eq_cmp(a, &sh);
            check_eq_cmp(&sh, a);
        }
        // Single-byte differences at every position
        for (int pos = 0; pos < len; pos++) {
            memcpy(buf2, buf1, (size_t)len);
            buf2[pos] = (u8)(buf1[pos] ^ 0x01);
            Str *b1 = str_new(buf2, len);
            check_eq_cmp(a, b1);
            check_eq_cmp(b1, a);
            buf2[pos] = (u8)(buf1[pos] ^ 0x80); // sign bit flip
            Str *b2 = str_new(buf2, len);
            check_eq_cmp(a, b2);
            check_eq_cmp(b2, a);
        }
    }
}

static void test_count_and_splits(void) {
    // 1. SWAR count_byte across 255*8 accumulator boundaries (all matching!)
    const i64 N = 5000;
    u8 *buf = malloc((size_t)N);
    memset(buf, '7', (size_t)N);
    Str *all7 = str_new(buf, N);
    Str *s7 = str_c("7");
    for (i64 len = 0; len <= N; len += (len < 64 ? 1 : len < 2200 ? 17 : 131)) {
        Str sub = {len, all7->p};
        assert(str_count(&sub, s7) == len);
    }
    // Periodic pattern
    for (i64 i = 0; i < N; i++) buf[i] = (i % 7 == 0) ? '7' : (u8)('a' + (i % 26));
    Str *per = str_new(buf, N);
    assert(str_count(per, s7) == (N + 6) / 7);
    free(buf);

    // 2. split_byte / str_split / str_splitlines across chunk boundaries (0,1,2,3,4,63,64,65,255,256,257,600)
    int counts[] = {0, 1, 2, 3, 4, 5, 63, 64, 65, 66, 255, 256, 257, 512, 600};
    for (size_t ci = 0; ci < sizeof(counts) / sizeof(counts[0]); ci++) {
        int c = counts[ci];
        // Build c tokens separated by ':' and ' ' and '\n'
        size_t cap = (size_t)c * 8 + 16;
        u8 *b_col = malloc(cap), *b_sp = malloc(cap), *b_nl = malloc(cap);
        size_t p_col = 0, p_sp = 0, p_nl = 0;
        for (int i = 0; i < c; i++) {
            if (i > 0) {
                b_col[p_col++] = ':';
                b_sp[p_sp++] = ' ';
                if (i % 5 == 0) b_sp[p_sp++] = '\t';
            }
            int w = snprintf((char *)b_col + p_col, 16, "t%d", i);
            memcpy(b_sp + p_sp, b_col + p_col, (size_t)w);
            memcpy(b_nl + p_nl, b_col + p_col, (size_t)w);
            p_col += (size_t)w;
            p_sp += (size_t)w;
            p_nl += (size_t)w;
            b_nl[p_nl++] = '\n';
        }
        Str *sc = str_new(b_col, (i64)p_col);
        Str *ss = str_new(b_sp, (i64)p_sp);
        Str *sn = str_new(b_nl, (i64)p_nl);

        List *lc = str_split_(sc, str_c(":"));
        assert(lc->len == (c == 0 ? 1 : c));
        List *ls = str_split(ss);
        assert(ls->len == c);
        List *ln = str_splitlines(sn);
        assert(ln->len == c);

        for (int i = 0; i < c; i++) {
            char exp[16];
            int w = snprintf(exp, sizeof exp, "t%d", i);
            Str *es = str_new((const u8 *)exp, w);
            assert(strEq(((Str **)lc->data)[i], es));
            assert(strEq(((Str **)ls->data)[i], es));
            assert(strEq(((Str **)ln->data)[i], es));
        }

        // Round-trip via str_join
        if (c > 0) {
            Str *jc = str_join(str_c(":"), lc);
            assert(strEq(jc, sc));
        }
        // Test limited split_byte across 64 boundary
        if (c > 100) {
            List *lim = str_split__(sc, str_c(":"), 70);
            assert(lim->len == 71);
            assert(strEq(((Str **)lim->data)[0], str_c("t0")));
            assert(strEq(((Str **)lim->data)[69], str_c("t69")));
        }

        free(b_col);
        free(b_sp);
        free(b_nl);
    }

    // 3. str_split with mixed ASCII and non-ASCII spaces (U+00A0, U+3000) across >64 words
    u8 *ub = malloc(4096);
    size_t up = 0;
    for (int i = 0; i < 300; i++) {
        if (i > 0) {
            if (i % 10 == 0) {
                ub[up++] = 0xC2;
                ub[up++] = 0xA0; // U+00A0 NBSP
            } else {
                ub[up++] = ' ';
            }
        }
        up += (size_t)snprintf((char *)ub + up, 16, "w%d", i);
    }
    Str *us = str_new(ub, (i64)up);
    List *ul = str_split(us);
    assert(ul->len == 300);
    for (int i = 0; i < 300; i++) {
        char exp[16];
        int w = snprintf(exp, sizeof exp, "w%d", i);
        assert(strEq(((Str **)ul->data)[i], str_new((const u8 *)exp, w)));
    }
    free(ub);
}

static void test_int_parsing(void) {
    assert(strToInt(str_c("0")) == 0);
    assert(strToInt(str_c("-0")) == 0);
    assert(strToInt(str_c("+42")) == 42);
    assert(strToInt(str_c("-999999999999999999")) == -999999999999999999LL);
    assert(strToInt(str_c("9223372036854775807")) == INT64_MAX);
    assert(strToInt(str_c("-9223372036854775808")) == INT64_MIN);
    assert(strToInt(str_c("  1_000_000  ")) == 1000000);
    assert(intBase(str_c("1e240"), 16) == 0x1e240);
    assert(intBase(str_c("0x1e240"), 16) == 0x1e240);
    assert(intBase(str_c("0Xff"), 16) == 255);
    assert(intBase(str_c("0x-1"), 16) == -1);
    assert(intBase(str_c("-1a"), 16) == -26);
    assert(intBase(str_c("7fffffffffffffff"), 16) == INT64_MAX);
    assert(intBase(str_c("-8000000000000000"), 16) == INT64_MIN);

    // Must fail on invalid inputs and overflow
    const char *bad_dec[] = {"", "-", "+", "12a", "9223372036854775808", "-9223372036854775809"};
    for (volatile size_t i = 0; i < sizeof(bad_dec) / sizeof(bad_dec[0]); i++) {
        jmp_buf jb;
        fail_jb = &jb;
        volatile int caught = 0;
        if (setjmp(jb) == 0) {
            (void)strToInt(str_c(bad_dec[i]));
        } else {
            caught = 1;
        }
        fail_jb = NULL;
        assert(caught);
    }
    const char *bad_hex[] = {"", "0x", "-0x1", "8000000000000000"};
    for (volatile size_t i = 0; i < sizeof(bad_hex) / sizeof(bad_hex[0]); i++) {
        jmp_buf jb;
        fail_jb = &jb;
        volatile int caught = 0;
        if (setjmp(jb) == 0) {
            (void)intBase(str_c(bad_hex[i]), 16);
        } else {
            caught = 1;
        }
        fail_jb = NULL;
        assert(caught);
    }
    // Invalid base must fail with base message even on valid digits
    {
        jmp_buf jb;
        fail_jb = &jb;
        volatile int caught = 0;
        if (setjmp(jb) == 0) {
            (void)intBase(str_c("1"), 1);
        } else {
            caught = 1;
        }
        fail_jb = NULL;
        assert(caught && strcmp(last_err, "the base must be from 2 to 36") == 0);
    }
}

int main(void) {
    test_one_byte_and_eq_cmp();
    test_count_and_splits();
    test_int_parsing();
    puts("STR OPT OK");
    return 0;
}
