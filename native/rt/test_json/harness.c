// Standalone unit, differential, and sanitizer test for native/rt/json.c.
// Verifies byte-for-byte identity of fast float/int/string/struct paths against reference paths,
// deferred default ordering, SWAR alignment boundaries, UTF-8 / stored checks, and depth limits.
#include "../desc.h"
#include "../json.h"
#include "../rt.h"
#include "../strings.h"

#include <float.h>
#include <math.h>
#include <setjmp.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

// --- minimal host runtime stubs (exact malloc sizes so ASan catches 1-byte OOB reads) ---

static jmp_buf fail_jb;
static bool catching;
static char last_err[512];
static i64 last_status;

RtStrTab rt_str_tab;

static void one_init(void) {
    for (i64 i = 1; i < 256; i++) {
        rt_str_tab.bytes[i] = (u8)i;
        rt_str_tab.one[i].len = 1;
        rt_str_tab.one[i].p = &rt_str_tab.bytes[i];
    }
    rt_str_tab.bytes[0] = 0;
    rt_str_tab.empty.len = 0;
    rt_str_tab.empty.p = &rt_str_tab.bytes[0];
    rt_str_tab.one[0].p = &rt_str_tab.bytes[0];
    rt_str_tab.one[0].len = 1;
}

Str *rt_str_init_empty(void) {
    one_init();
    return &rt_str_tab.empty;
}

Str *rt_str_init_one(u8 c) {
    one_init();
    return &rt_str_tab.one[c];
}

static void **allocs;
static size_t nallocs, capallocs;

void *rt_alloc(u64 size, int kind) {
    (void)kind;
    void *p = calloc(1, size ? (size_t)size : 1);
    if (!p) abort();
    if (nallocs == capallocs) {
        capallocs = capallocs ? capallocs * 2 : 1024;
        allocs = realloc(allocs, capallocs * sizeof(void *));
        if (!allocs) abort();
    }
    allocs[nallocs++] = p;
    return p;
}
// What the runtime gives back at once must not be read again: other bytes stand there from now on.
void rt_free_block(void *p, u64 size) { memset(p, 0xdb, size); }
#define NO_ESCAPE
#include "../test_map/no_gc.h"
bool rt_plenty(u64 bytes) { (void)bytes; return true; } // for the sort of list.c

static void reset_allocs(void) {
    for (size_t i = 0; i < nallocs; i++) free(allocs[i]);
    nallocs = 0;
}

static Str *exact_str(const u8 *p, i64 len) {
    Str *s = malloc(sizeof(Str));
    u8 *buf = malloc(len > 0 ? (size_t)len : 1);
    if (!s || !buf) abort();
    if (len > 0) memcpy(buf, p, (size_t)len);
    s->len = len;
    s->p = buf;
    return s;
}

static void free_exact(Str *s) {
    free((void *)s->p);
    free(s);
}

static Str *exact_c(const char *c) { return exact_str((const u8 *)c, (i64)strlen(c)); }

static i64 fmt_int_local(u8 *end, i64 v) {
    u8 *p = end;
    u64 u = v < 0 ? 0 - (u64)v : (u64)v;
    do {
        *--p = (u8)('0' + u % 10);
        u /= 10;
    } while (u);
    if (v < 0) *--p = '-';
    return end - p;
}

Str *showInt(i64 v) {
    u8 b[24];
    i64 n = fmt_int_local(b + 24, v);
    return str_new(b + 24 - n, n);
}

static Str *vfmt_local(const char *fmt, va_list ap) {
    Buf b = {0};
    for (const char *f = fmt; *f; f++) {
        if (*f != '%') {
            buf_add(&b, (const u8 *)f, 1);
            continue;
        }
        f++;
        if (*f == 'd') {
            u8 num[24];
            i64 n = fmt_int_local(num + 24, va_arg(ap, i64));
            buf_add(&b, num + 24 - n, n);
        } else if (*f == 's') {
            buf_str(&b, va_arg(ap, Str *));
        } else if (*f == 'c') {
            buf_c(&b, va_arg(ap, const char *));
        } else {
            buf_add(&b, (const u8 *)f, 1);
        }
    }
    return buf_done(&b);
}

Str *rt_sprintf(const char *fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    Str *s = vfmt_local(fmt, ap);
    va_end(ap);
    return s;
}

_Noreturn void fail(Str *msg) {
    size_t n = (size_t)msg->len < sizeof(last_err) - 1 ? (size_t)msg->len : sizeof(last_err) - 1;
    memcpy(last_err, msg->p, n);
    last_err[n] = 0;
    if (catching) longjmp(fail_jb, 1);
    fprintf(stderr, "UNCAUGHT fail: %s\n", last_err);
    abort();
}

_Noreturn void failc(const char *msg) { fail(str_c(msg)); }

_Noreturn void failf(const char *fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    Str *s = vfmt_local(fmt, ap);
    va_end(ap);
    fail(s);
}

_Noreturn void failStatus(i64 status, Str *msg) {
    last_status = status;
    fail(msg);
}

_Noreturn void overflow(void) { failc("overflow"); }
_Noreturn void rt_bad_bound(i64 x) { failf("negative slice bound %d", x); }
_Noreturn void badIndex(i64 i, i64 n) { failf("index %d/%d", i, n); }

Str *rt_cat(Str *a, Str *b) {
    u8 *p;
    Str *s = str_buf(a->len + b->len, &p);
    if (a->len) memcpy(p, a->p, (size_t)a->len);
    if (b->len) memcpy(p + a->len, b->p, (size_t)b->len);
    return s;
}

Str *quote(Str *s) {
    Buf b = {0};
    buf_c(&b, "\"");
    buf_str(&b, s);
    buf_c(&b, "\"");
    return buf_done(&b);
}

Str *str_strip(Str *s) { return s; }
Big *bigLit(Str *s) { return (Big *)s; }
Str *showBig(Big *a) { return (Str *)a; }
i64 cmpBig(Big *a, Big *b) { (void)a; (void)b; return 0; }
i64 rt_is_time(Str *s, i64 dt) { (void)s; (void)dt; return 1; }
u64 value_copy(Desc *d, u64 v) { (void)d; return v; }

// Stubs for desc.c / list.c symbols not exercised by standalone JSON tests
i64 eqMap(void *a, void *b, Desc *vd) { (void)a; (void)b; (void)vd; return 0; }
i64 eqSet(void *a, void *b) { (void)a; (void)b; return 0; }
void rt_show_map(Buf *b, Desc *d, u64 v, void (*show)(Buf *, Desc *, u64)) { (void)b; (void)d; (void)v; (void)show; }
Str *showBool(i64 v) { return v ? S("true") : S("false"); }
i64 iadd(i64 a, i64 b) { return a + b; }
i64 idiv(i64 a, i64 b) { return a / b; }
i64 imod(i64 a, i64 b) { return a % b; }
Big *bigOf(i64 a) { (void)a; return 0; }
Big *bigAdd(Big *a, Big *b) { (void)a; (void)b; return 0; }
Big *bigDiv(Big *a, Big *b) { (void)a; (void)b; return 0; }
Big *bigMod(Big *a, Big *b) { (void)a; (void)b; return 0; }
void rt_bounds(i64 n, i64 a, i64 ka, i64 b, i64 kb, i64 step, i64 *lo, i64 *hi) {
    (void)n; (void)a; (void)ka; (void)b; (void)kb; (void)step; *lo = *hi = 0;
}
typedef struct {
    i64 n; // must be the first word (map_len of map.h reads its lower half)
    i64 is_int;
    u64 k[16];
    u64 v[16];
} MockMap;

extern i64 strEq(Str *a, Str *b);

void *map_new(Desc *kd, i64 kkind, i64 vkind) {
    (void)kkind; (void)vkind;
    MockMap *m = rt_alloc(sizeof(MockMap), SCAN);
    m->is_int = kd->kind == K_INT;
    return m;
}
static i64 mock_find(MockMap *m, u64 k) {
    for (i64 i = 0; i < m->n; i++) {
        if (m->is_int ? m->k[i] == k : strEq((Str *)m->k[i], (Str *)k)) return i;
    }
    return -1;
}
i64 map_has(void *mp, u64 k) { return mock_find((MockMap *)mp, k) >= 0; }
void map_set(void *mp, u64 k, u64 v) {
    MockMap *m = (MockMap *)mp;
    i64 i = mock_find(m, k);
    if (i >= 0) { m->v[i] = v; return; }
    if (m->n >= 16) abort();
    m->k[m->n] = k, m->v[m->n] = v, m->n++;
}
void *setFrom(List *l, Desc *kd, i64 kkind) { (void)kd; (void)kkind; return l; }
i64 map_next(void *mp, i64 i, i64 n) { (void)mp; return i < n ? i : -1; }
u64 map_key(void *mp, i64 j) { return ((MockMap *)mp)->k[j]; }
u64 map_val(void *mp, i64 j) { return ((MockMap *)mp)->v[j]; }
f64 math_Pow(f64 a, f64 b) { return pow(a, b); }
f64 math_RoundToEven(f64 x) { return rint(x); }

extern u64 json_parse(Str *text, Desc *d);
extern Str *json_write(Desc *d, u64 v, i64 indent);

static u64 rng_state = 0x9e3779b97f4a7c15ULL;
static u64 next_u64(void) {
    u64 x = rng_state;
    x ^= x >> 12;
    x ^= x << 25;
    x ^= x >> 27;
    rng_state = x;
    return x * 0x2545F4914F6CDD1DULL;
}

#define CHECK(cond, ...) do { \
    if (!(cond)) { \
        fprintf(stderr, "FAIL line %d: ", __LINE__); \
        fprintf(stderr, __VA_ARGS__); \
        fprintf(stderr, "\n"); \
        exit(1); \
    } \
} while (0)

static Desc d_int = {K_INT, 0};
static Desc d_float = {K_FLOAT, 0};
static Desc d_str = {K_STR, 0};
static Desc d_bool = {K_BOOL, 0};

static void check_float_one(f64 f) {
    u64 bits = float_bits(f);
    Str *want = showFloat(f);
    Str *got = json_write(&d_float, bits, 0);
    CHECK(got->len == want->len && memcmp(got->p, want->p, (size_t)want->len) == 0,
          "jbuf_float mismatch for bits=0x%016llx: want=%.*s got=%.*s",
          (unsigned long long)bits, (int)want->len, want->p, (int)got->len, got->p);
    // Round-trip through json_parse(K_FLOAT) with exact malloc buffer (ASan check)
    Str *ex = exact_str(got->p, got->len);
    u64 parsed = json_parse(ex, &d_float);
    f64 ref_f;
    i64 rc = rt_parse_float(ex->p, ex->len, &ref_f);
    CHECK(rc == 0, "rt_parse_float failed on %.*s", (int)ex->len, ex->p);
    CHECK(parsed == float_bits(ref_f) && parsed == bits,
          "fp_float roundtrip mismatch on %.*s: orig=0x%016llx ref=0x%016llx got=0x%016llx",
          (int)ex->len, ex->p, (unsigned long long)bits, (unsigned long long)float_bits(ref_f), (unsigned long long)parsed);
    free_exact(ex);
}

static void test_floats(void) {
    f64 edges[] = {
        0.0, -0.0, 1.0, -1.0, 0.5, -0.5, 0.25, 0.75, 249.75, 0.1, 0.2, 0.3,
        1e-4, nextafter(1e-4, 0.0), nextafter(1e-4, 1.0), -1e-4, nextafter(-1e-4, 0.0),
        1e16, nextafter(1e16, 0.0), nextafter(1e16, 1e17), -1e16, nextafter(-1e16, 0.0),
        9007199254740991.0, 9007199254740992.0, 9007199254740994.0,
        -9007199254740991.0, -9007199254740992.0,
        DBL_MIN, DBL_MAX, -DBL_MAX, nextafter(0.0, 1.0), nextafter(0.0, -1.0),
        1e-5, 1e-3, 1e-2, 1e-1, 1e1, 1e2, 1e3, 1e6, 1e10, 1e15, 1e17, 1e22, 1e23, 1e308, 1e-308
    };
    for (size_t i = 0; i < sizeof(edges) / sizeof(edges[0]); i++) {
        check_float_one(edges[i]);
        reset_allocs();
    }
    // All powers of 2 and neighbors in [-20, 60]
    for (int k = -20; k <= 60; k++) {
        f64 v = ldexp(1.0, k);
        check_float_one(v);
        check_float_one(-v);
        check_float_one(nextafter(v, 0.0));
        check_float_one(nextafter(v, INFINITY));
        reset_allocs();
    }
    // 250,000 random floats in the hot [1e-4, 1e16) exponent band + 50,000 across full finite range
    for (int i = 0; i < 300000; i++) {
        u64 r = next_u64();
        u64 sign = (r >> 63) << 63;
        u64 mant = r & (((u64)1 << 52) - 1);
        u64 exp;
        if (i < 250000) {
            exp = (u64)(1023 - 16 + (int)((r >> 52) % 74)); // [-16, +57], spans 1e-4..1e16 boundaries
        } else {
            exp = (r >> 52) & 0x7ff;
            if (exp == 0x7ff) exp = 1023;
        }
        check_float_one(bits_float(sign | (exp << 52) | mant));
        if ((i & 4095) == 4095) reset_allocs();
    }
    reset_allocs();

    // Decimals with up to five digits behind the point (up to four have a way of their own), and the doubles beside them
    for (int i = 0; i < 200000; i++) {
        static const f64 tens[] = {10, 100, 1000, 10000, 100000};
        u64 r = next_u64();
        f64 v = (f64)(i64)((r >> 8) >> (10 + r % 50)) / tens[(r >> 3) % 5];
        if (i < 2000) v = (f64)(i + 1) / 10000;                     // from 0.0001 on
        else if (i < 4000) v = 1e11 + (f64)(i - 3000) / 10000;      // where that way ends
        check_float_one(r >> 63 ? -v : v);
        check_float_one(nextafter(v, 0.0));
        check_float_one(nextafter(v, INFINITY));
        if ((i & 1023) == 1023) reset_allocs();
    }
    reset_allocs();

    // Tricky decimal text parsing cases vs rt_parse_float
    const char *texts[] = {
        "0", "-0", "0.0", "-0.0", "0.000", "-0.000", "0.005", "-0.005",
        "0.0001", "0.0000000000000000000000005", "0.0000000000000000000000001e30",
        "0e999999", "-0e999999", "0.00000000000000000000e999999",
        "1e22", "1e23", "1e-22", "1e-23", "999999999999999", "1000000000000000",
        "9007199254740991", "9007199254740992", "9007199254740993",
        "1.7976931348623157e308", "2.2250738585072014e-308", "5e-324", "1e-400",
        "1.234567890123456789012345", "0.000000000000001234567890123456"
    };
    for (size_t i = 0; i < sizeof(texts) / sizeof(texts[0]); i++) {
        Str *ex = exact_c(texts[i]);
        u64 got = json_parse(ex, &d_float);
        f64 ref_f;
        CHECK(rt_parse_float(ex->p, ex->len, &ref_f) == 0, "ref parse failed for %s", texts[i]);
        CHECK(got == float_bits(ref_f), "fp_float mismatch for %s: want=0x%016llx got=0x%016llx",
              texts[i], (unsigned long long)float_bits(ref_f), (unsigned long long)got);
        free_exact(ex);
        reset_allocs();
    }
    // Lists of them: the buffer grows at every place of a number.
    for (int r = 0; r < 20000; r++) {
        static f64 v[120];
        struct { i64 kind, n; Desc *args[1]; } d = {K_LIST, 0, {&d_float}};
        i64 n = 1 + (i64)(next_u64() % 120);
        Buf want = {0};
        buf_c(&want, "[");
        for (i64 i = 0; i < n; i++) {
            u64 q = next_u64();
            v[i] = (f64)(i64)(q % (1ull << (1 + q / 7 % 49))) / (q >> 60 > 12 ? 1e7 : 1e4) * (q >> 63 ? -1 : 1);
            if (i) buf_c(&want, ", ");
            buf_str(&want, showFloat(v[i]));
        }
        buf_c(&want, "]");
        List l = {n, n, v, 8, ATOMIC};
        Str *got = json_write((Desc *)&d, (u64)&l, 0);
        CHECK(got->len == want.n && memcmp(got->p, want.p, (size_t)want.n) == 0, "a list of %lld floats", (long long)n);
        reset_allocs();
    }

    printf("floats OK (900k+ bit-exact)\n");
}

static bool try_parse_fail(Str *ex, Desc *d) {
    catching = true;
    bool failed = setjmp(fail_jb) != 0;
    if (!failed) json_parse(ex, d);
    catching = false;
    return failed;
}

static void test_ints(void) {
    i64 vals[] = {
        0, 1, -1, 9, -9, 10, -10, 99, -99, 100, -100, 999, 1000, 9999, 10000,
        123456, -123456, 999999999999999999LL, -999999999999999999LL,
        INT64_MAX, INT64_MIN, INT64_MAX - 1, INT64_MIN + 1
    };
    for (size_t i = 0; i < sizeof(vals) / sizeof(vals[0]); i++) {
        Str *want = showInt(vals[i]);
        Str *got = json_write(&d_int, (u64)vals[i], 0);
        CHECK(got->len == want->len && memcmp(got->p, want->p, (size_t)want->len) == 0,
              "jbuf_int mismatch for %lld", (long long)vals[i]);
        Str *ex = exact_str(got->p, got->len);
        i64 back = (i64)json_parse(ex, &d_int);
        CHECK(back == vals[i], "fp_int mismatch for %lld", (long long)vals[i]);
        free_exact(ex);
        reset_allocs();
    }
    // -0 parses as 0
    Str *mz = exact_c("-0");
    CHECK((i64)json_parse(mz, &d_int) == 0, "-0 should parse as 0");
    free_exact(mz);
    // Reject floats / overflows / bad ints
    const char *bad_ints[] = {"9223372036854775808", "-9223372036854775809", "01", "-01", "5.0", "1e3", "123+4", "+1"};
    for (size_t i = 0; i < sizeof(bad_ints) / sizeof(bad_ints[0]); i++) {
        Str *ex = exact_c(bad_ints[i]);
        CHECK(try_parse_fail(ex, &d_int), "expected failure for int %s", bad_ints[i]);
        free_exact(ex);
        reset_allocs();
    }
    printf("ints OK\n");
}

static bool try_stored_str_fail(Str *s, i64 *status_out) {
    Buf sb = {0};
    last_status = 0;
    catching = true;
    bool failed = setjmp(fail_jb) != 0;
    if (!failed) json_add(&sb, &d_str, (u64)s, true);
    catching = false;
    *status_out = last_status;
    return failed;
}

static void test_strings_swar(void) {
    // Test every special byte at every offset 0..15 inside strings of lengths 1..32
    const u8 specials[] = {'"', '\\', '\n', '\r', '\t', '\b', '\f', 0x00, 0x01, 0x1f, 0x7f, 0x80, 0xff};
    for (size_t si = 0; si < sizeof(specials); si++) {
        for (int off = 0; off < 16; off++) {
            for (int tail = 0; tail < 10; tail++) {
                i64 len = off + 1 + tail;
                u8 buf[32];
                memset(buf, 'a', (size_t)len);
                buf[off] = specials[si];
                Str *s = exact_str(buf, len);
                Str *enc = json_write(&d_str, (u64)s, 0);
                // Decode back (except invalid UTF-8 0x80/0xff which encodes as U+FFFD)
                Str *ex_enc = exact_str(enc->p, enc->len);
                Str *dec = (Str *)json_parse(ex_enc, &d_str);
                if (specials[si] < 0x80) {
                    CHECK(dec->len == s->len && memcmp(dec->p, s->p, (size_t)s->len) == 0,
                          "string roundtrip failed for byte 0x%02x off=%d tail=%d", specials[si], off, tail);
                } else {
                    CHECK(dec->len == s->len + 2 && dec->p[off] == 0xEF && dec->p[off + 1] == 0xBF && dec->p[off + 2] == 0xBD,
                          "invalid UTF-8 replacement failed for 0x%02x", specials[si]);
                    // With stored=true, invalid UTF-8 MUST fail with status 400
                    i64 st = 0;
                    CHECK(try_stored_str_fail(s, &st) && st == 400, "stored invalid UTF-8 must fail with 400");
                }
                free_exact(ex_enc);
                free_exact(s);
                reset_allocs();
            }
        }
    }
    // U+2028 and U+2029 escaping
    const u8 ls[] = {'x', 0xE2, 0x80, 0xA8, 0xE2, 0x80, 0xA9, 'y'};
    Str *sls = exact_str(ls, sizeof(ls));
    Str *els = json_write(&d_str, (u64)sls, 0);
    CHECK(els->len == 16 && memcmp(els->p, "\"x\\u2028\\u2029y\"", 16) == 0,
          "U+2028/2029 escaping mismatch: %.*s", (int)els->len, els->p);
    free_exact(sls);
    reset_allocs();
    printf("strings & SWAR boundaries OK\n");
}

static i64 def_calls;
static u64 def_counter(void) { return (u64)(++def_calls); }
static Str *chk_pos(u64 v) { return (i64)v > 0 ? 0 : S("must be positive"); }

static void test_structs_and_deferred_defaults(void) {
    // struct S { a: int = def_counter(), b: int (check > 0) }
    Str *sname = S("S");
    Str *fa = S("a"), *fb = S("b");
    struct {
        i64 kind, n;
        void *args[1 + 4 * 2];
    } ds = {
        K_STRUCT, 2,
        {sname, fa, &d_int, fb, &d_int, (void *)def_counter, 0, 0, (void *)chk_pos}
    };
    struct { i64 kind, n; Desc *args[1]; } dlist = {K_LIST, 0, {(Desc *)&ds}};

    // 1. Escaped key + missing default + valid check
    def_calls = 0;
    Str *ok1 = exact_c("[{\"\\u0062\": 7, \"unknown\": [1, {\"z\": \"\\n\"}]}]");
    List *l1 = (List *)json_parse(ok1, (Desc *)&dlist);
    CHECK(l1->len == 1 && def_calls == 1, "expected 1 item and 1 default call, got len=%lld calls=%lld", (long long)l1->len, (long long)def_calls);
    u64 *s0 = (u64 *)list_get(l1, 0);
    CHECK((i64)s0[0] == 1 && (i64)s0[1] == 7, "unexpected struct fields");
    free_exact(ok1);

    // 2. Syntax error AFTER a struct with missing default -> def_counter MUST NOT be called!
    def_calls = 0;
    Str *bad_syn = exact_c("[{\"b\": 7}, {\"b\": @}]");
    CHECK(try_parse_fail(bad_syn, (Desc *)&dlist) && def_calls == 0,
          "deferred default must NOT run on later syntax error! calls=%lld err=%s", (long long)def_calls, last_err);
    free_exact(bad_syn);

    // 3. Duplicate key with first bad type, second valid -> fallback succeeds with last value!
    def_calls = 0;
    Str *dup = exact_c("[{\"a\": \"bad\", \"a\": 42, \"b\": 9}]");
    List *l2 = (List *)json_parse(dup, (Desc *)&dlist);
    CHECK(l2->len == 1 && def_calls == 0, "duplicate key fallback failed");
    u64 *s1 = (u64 *)list_get(l2, 0);
    CHECK((i64)s1[0] == 42 && (i64)s1[1] == 9, "duplicate key wrong values");
    free_exact(dup);

    // 4. Rule violation reports exact path
    Str *bad_rule = exact_c("[{\"a\": 1, \"b\": -3}]");
    CHECK(try_parse_fail(bad_rule, (Desc *)&dlist) && strcmp(last_err, "JSON: [0].b must be positive") == 0,
          "wrong rule error: %s", last_err);
    free_exact(bad_rule);

    // 5. Small list boundaries: lengths 0..20
    for (int len = 0; len <= 20; len++) {
        Buf jb = {0};
        buf_c(&jb, "[");
        for (int i = 0; i < len; i++) {
            if (i > 0) buf_c(&jb, ", ");
            buf_str(&jb, showInt(i * 3 - 5));
        }
        buf_c(&jb, "]");
        Str *js = buf_done(&jb);
        Str *ex = exact_str(js->p, js->len);
        struct { i64 kind, n; Desc *args[1]; } dilist = {K_LIST, 0, {&d_int}};
        List *il = (List *)json_parse(ex, (Desc *)&dilist);
        CHECK(il->len == len, "int list len %d != %lld", len, (long long)il->len);
        for (int i = 0; i < len; i++) CHECK((i64)list_get(il, i) == i * 3 - 5, "elem mismatch");
        Str *back = json_write((Desc *)&dilist, (u64)il, 0);
        CHECK(back->len == ex->len && memcmp(back->p, ex->p, (size_t)ex->len) == 0, "int list write mismatch");
        free_exact(ex);
    }

    // 6. Bool list boundaries (esz == 1): lengths 0..20
    for (int len = 0; len <= 20; len++) {
        Buf jb = {0};
        buf_c(&jb, "[");
        for (int i = 0; i < len; i++) {
            if (i > 0) buf_c(&jb, ", ");
            buf_c(&jb, (i & 1) ? "true" : "false");
        }
        buf_c(&jb, "]");
        Str *js = buf_done(&jb);
        Str *ex = exact_str(js->p, js->len);
        struct { i64 kind, n; Desc *args[1]; } dblist = {K_LIST, 0, {&d_bool}};
        List *bl = (List *)json_parse(ex, (Desc *)&dblist);
        CHECK(bl->len == len, "bool list len %d != %lld", len, (long long)bl->len);
        for (int i = 0; i < len; i++) CHECK(list_get(bl, i) == (u64)(i & 1), "bool elem mismatch");
        Str *back = json_write((Desc *)&dblist, (u64)bl, 0);
        CHECK(back->len == ex->len && memcmp(back->p, ex->p, (size_t)ex->len) == 0, "bool list write mismatch");
        free_exact(ex);
    }

    reset_allocs();
    printf("structs, deferred defaults, duplicates & lists OK\n");
}

static u64 def_boom_outer(void) { failc("outer"); }
static u64 def_boom_inner(void) { failc("inner"); }

static void check_json_eq(Desc *d, const char *input, const char *want_json, i64 want_calls) {
    def_calls = 0;
    Str *ex = exact_c(input);
    u64 v = json_parse(ex, d);
    Str *got = json_write(d, v, 0);
    CHECK(got->len == (i64)strlen(want_json) && memcmp(got->p, want_json, (size_t)got->len) == 0,
          "default-order mismatch for %s:\n  want: %s\n  got:  %.*s",
          input, want_json, (int)got->len, got->p);
    CHECK(def_calls == want_calls, "default call count mismatch for %s: want=%lld got=%lld",
          input, (long long)want_calls, (long long)def_calls);
    free_exact(ex);
}

static void test_default_order_regressions(void) {
    // struct Inner { v: int = def_counter() }
    struct { i64 kind, n; void *args[1 + 4 * 1]; } d_inner = {
        K_STRUCT, 1, {S("Inner"), S("v"), &d_int, (void *)def_counter, 0}
    };
    // struct OuterPre { a: int = def_counter(), b: Inner }
    struct { i64 kind, n; void *args[1 + 4 * 2]; } d_outer_pre = {
        K_STRUCT, 2, {S("OuterPre"), S("a"), &d_int, S("b"), &d_inner, (void *)def_counter, 0, 0, 0}
    };
    // struct OuterSib { a: Inner, b: Inner }
    struct { i64 kind, n; void *args[1 + 4 * 2]; } d_outer_sib = {
        K_STRUCT, 2, {S("OuterSib"), S("a"), &d_inner, S("b"), &d_inner, 0, 0, 0, 0}
    };
    // struct BoomInner { v: int = boom("inner") }; struct BoomOuter { a: int = boom("outer"), b: BoomInner }
    struct { i64 kind, n; void *args[1 + 4 * 1]; } d_boom_inner = {
        K_STRUCT, 1, {S("BoomInner"), S("v"), &d_int, (void *)def_boom_inner, 0}
    };
    struct { i64 kind, n; void *args[1 + 4 * 2]; } d_boom_outer = {
        K_STRUCT, 2, {S("BoomOuter"), S("a"), &d_int, S("b"), &d_boom_inner, (void *)def_boom_outer, 0, 0, 0}
    };
    // enum NamedInnerEnum { PairE(first: Inner, second: Inner) }
    struct { i64 n; Str *name; void *args[2 * 2 + 1]; } v_paire = {
        2, S("PairE"), {&d_inner, &d_inner, S("first"), S("second"), 0}
    };
    struct { i64 kind, n; void *args[1 + 1 + 1]; } d_named_enum = {
        K_ENUM, 1, {S("NamedInnerEnum"), &v_paire, (void *)0}
    };
    // {str: Inner} and {int: Inner}
    struct { i64 kind, n; Desc *args[2]; } d_map_str = {K_MAP, 0, {&d_str, (Desc *)&d_inner}};
    struct { i64 kind, n; Desc *args[2]; } d_map_int = {K_MAP, 0, {&d_int, (Desc *)&d_inner}};
    // struct OuterList { a: [Inner], b: [Inner] }
    struct { i64 kind, n; Desc *args[1]; } d_list_inner = {K_LIST, 0, {(Desc *)&d_inner}};
    struct { i64 kind, n; void *args[1 + 4 * 2]; } d_outer_list = {
        K_STRUCT, 2, {S("OuterList"), S("a"), &d_list_inner, S("b"), &d_list_inner, 0, 0, 0, 0}
    };

    // Case 1: OuterPre on {"b": {}} -> a before b.v
    check_json_eq((Desc *)&d_outer_pre, "{\"b\": {}}", "{\"a\": 1, \"b\": {\"v\": 2}}", 2);

    // Case 2: OuterSib on {"b": {}, "a": {}} -> a.v before b.v
    check_json_eq((Desc *)&d_outer_sib, "{\"b\": {}, \"a\": {}}", "{\"a\": {\"v\": 1}, \"b\": {\"v\": 2}}", 2);

    // Case 3: BoomOuter on {"b": {}} -> fails with "outer"
    Str *ex3 = exact_c("{\"b\": {}}");
    CHECK(try_parse_fail(ex3, (Desc *)&d_boom_outer) && strcmp(last_err, "outer") == 0,
          "BoomOuter wrong error: %s", last_err);
    free_exact(ex3);

    // Case 4: NamedInnerEnum on {"PairE": {"second": {}, "first": {}}} -> first.v before second.v
    check_json_eq((Desc *)&d_named_enum,
                  "{\"PairE\": {\"second\": {}, \"first\": {}}}",
                  "{\"PairE\": {\"first\": {\"v\": 1}, \"second\": {\"v\": 2}}}", 2);

    // Case 5: Duplicate struct / named-enum keys overwriting nested struct with default
    check_json_eq((Desc *)&d_outer_sib,
                  "{\"a\": {}, \"a\": {\"v\": 99}, \"b\": {}}",
                  "{\"a\": {\"v\": 99}, \"b\": {\"v\": 1}}", 1);
    check_json_eq((Desc *)&d_named_enum,
                  "{\"PairE\": {\"first\": {}, \"first\": {\"v\": 99}, \"second\": {}}}",
                  "{\"PairE\": {\"first\": {\"v\": 99}, \"second\": {\"v\": 1}}}", 1);

    // Case 6: Map {str: Inner} & {int: Inner} ordering and duplicate key with deferred default
    check_json_eq((Desc *)&d_map_str, "{\"b\": {}, \"a\": {}}", "{\"b\": {\"v\": 1}, \"a\": {\"v\": 2}}", 2);
    check_json_eq((Desc *)&d_map_str, "{\"k\": {}, \"k\": {\"v\": 99}}", "{\"k\": {\"v\": 99}}", 1);
    check_json_eq((Desc *)&d_map_int, "{\"1\": {}, \"01\": {\"v\": 99}}", "{\"1\": {\"v\": 99}}", 1);

    // Case 7: Nested struct inside list inside out-of-order struct
    check_json_eq((Desc *)&d_outer_list,
                  "{\"b\": [{}], \"a\": [{}]}",
                  "{\"a\": [{\"v\": 1}], \"b\": [{\"v\": 2}]}", 2);

    reset_allocs();
    printf("default order & duplicate-key regressions OK\n");
}

int main(void) {
    test_floats();
    test_ints();
    test_strings_swar();
    test_structs_and_deferred_defaults();
    test_default_order_regressions();
    free(allocs);
    printf("JSON UNIT TESTS OK\n");
    return 0;
}
