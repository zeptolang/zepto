// The functions of html.c and rt_http_date of misc.c against those of an older commit (parts.sh makes
// old_html.c, old_date.c and new_date.c): every named reference, all its prefixes and changed bytes,
// random addresses and texts, dates over clocks that stand, run, jump back, and lie far away.
#define ZEPTO_RT_VISIBLE 1
#include "rt.h"
#include "desc.h"
#include "strings.h"
#include "test_replay/off.h" // rt_http_date asks whether the service records
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static u8 heap[64 << 20];
static u64 used;
void *rt_alloc(u64 n, int kind) { // each block ends at a red zone under ASan when it comes from calloc
    (void)kind;
#ifdef ASAN
    return calloc(1, n ? n : 1);
#endif
    n = (n + 15) & ~15ull;
    if (used + n > sizeof heap) abort();
    void *p = heap + used;
    used += n;
    return p;
}
Str *str_buf(i64 n, u8 **p) { Str *s = rt_alloc(sizeof(Str), 0); u8 *q = rt_alloc((u64)n, 1); s->len = n, s->p = q, *p = q; return s; }
Str *str_new(const u8 *p, i64 n) { u8 *q; Str *s = str_buf(n, &q); if (n) memcpy(q, p, (size_t)n); return s; }
void buf_add(Buf *b, const u8 *p, i64 n) {
    if (n <= 0) return;
    if (b->n + n > b->cap) {
        i64 cap = b->cap ? b->cap * 2 : 64;
        while (cap < b->n + n) cap *= 2;
        u8 *q = rt_alloc((u64)cap, 1);
        if (b->n) memcpy(q, b->p, (size_t)b->n);
        b->p = q, b->cap = cap;
    }
    memcpy(b->p + b->n, p, (size_t)n), b->n += n;
}
void buf_str(Buf *b, Str *s) { buf_add(b, s->p, s->len); }
void buf_c(Buf *b, const char *s) { buf_add(b, (const u8 *)s, (i64)strlen(s)); }
Str *buf_done(Buf *b) { Str *s = rt_alloc(sizeof(Str), 0); s->len = b->n, s->p = b->p ? b->p : (const u8 *)""; return s; }

#include "html.c"
bool old_entity(const u8 *, i64, u8 *, int *);
Str *old_address(i64, Str *), *old_escapeHTML(Str *), *old_joinHtml(List *);
static i64 clock_s;
#define wall(s, n) (*(s) = clock_s, *(n) = 0)
#include "new_date.c"
#undef DATE
#include "old_date.c"

static u64 seed = 88172645463325252ull, checks;
static u64 rnd(void) { seed ^= seed << 13, seed ^= seed >> 7, seed ^= seed << 17; return seed; }
static void bad(const char *what, const u8 *p, i64 n, Str *a, Str *b) {
    printf("PARTS FAILED: %s of", what);
    for (i64 i = 0; i < n; i++) printf(" %02x", p[i]);
    printf("\n old %.*s\n new %.*s\n", (int)a->len, a->p, (int)b->len, b->p);
    exit(1);
}
static void fresh(void) { if (used > sizeof heap / 2) memset(heap, 0, used), used = 0; } // between two checks
static bool same(Str *a, Str *b) { return a->len == b->len && !memcmp(a->p, b->p, (size_t)a->len); }
static void ent(const u8 *raw, i64 n) {
    u8 *p = malloc(n ? (size_t)n : 1), a[2] = {0}, b[2] = {0}; // exact size: a read past the end is seen by ASan
    memcpy(p, raw, (size_t)n);
    int x = 0, y = 0;
    bool r = n > 0 && old_entity(p, n, a, &x), q = n > 0 && entity(p, n, b, &y);
    checks++;
    if (r != q || (r && (x != y || memcmp(a, b, (size_t)x)))) { printf("PARTS FAILED: entity %.*s: %d %d\n", (int)n, p, r, q); exit(1); }
    free(p);
}
static void text(const u8 *raw, i64 n) {
    fresh();
    u8 *p = malloc(n ? (size_t)n : 1);
    memcpy(p, raw, (size_t)n);
    Str s = {n, p}, *a, *b;
    for (i64 l = 0; l < 2; l++) if (!same(a = old_address(l, &s), b = address(l, &s))) bad(l ? "address list" : "address", p, n, a, b);
    if (!same(a = old_escapeHTML(&s), b = escapeHTML(&s))) bad("escapeHTML", p, n, a, b);
    checks += 3;
    free(p);
}
static void date(i64 s) {
    fresh(), clock_s = s;
    Str *a = old_date(), *b = new_date();
    checks++;
    if (!same(a, b)) { printf("PARTS FAILED: date %lld: %.*s %.*s\n", (long long)s, (int)a->len, a->p, (int)b->len, b->p); exit(1); }
}

int main(int argc, char **argv) {
    i64 n = argc > 1 ? atoll(argv[1]) : 300000;
    date(0), date(0), date(1), date(0), date(-1), date(59), date(60); // the first call at second 0
    for (i64 i = 0; i < n; i++) {
        static const i64 at[] = {0, 1798761600, 253402300799, 253402300800, -62135596800, -62167219200, -62167219201, 951782400, 4107542400};
        i64 s = at[rnd() % 9] + (i64)(rnd() % 7) - 3;
        if (i % 3 == 0) s = (i64)(rnd() % 400000000000ull) - 70000000000;
        if (i % 1000 == 0) s = (i64)rnd();
        date(s), date(s), date(s + 1), date(s);
    }
    u8 cur[80], t[80];
    for (const u8 *p = entity_names, *end = p + sizeof entity_names; p < end;) {
        i64 k = *p++;
        while (*p > 2) cur[k++] = *p++;
        u8 kind = *p++;
        p += kind == 1 ? 1 : kind == 2 ? 2 : 0;
        for (i64 j = 1; j <= k; j++) ent(cur, j);
        cur[k] = 'x', ent(cur, k + 1), cur[k] = ';', ent(cur, k + 1);
        for (i64 j = 0; j < k; j++)
            for (int c = 0; c < 8; c++) {
                memcpy(t, cur, (size_t)k);
                t[j] = c < 3 ? (u8)(t[j] + c - 1) : c == 3 ? t[j] ^ 32 : (u8)rnd();
                ent(t, k);
                if (c < 2) { u8 u[90] = "x:"; u[1] = '&', memcpy(u + 2, t, (size_t)k), u[k + 2] = ':', text(u, k + 3); }
            }
    }
    for (int a = 0; a < 256; a++) {
        t[0] = (u8)a, ent(t, 1), text(t, 1);
        for (int b = 0; b < 256; b++) t[1] = (u8)b, ent(t, 2), text(t, 2), memset(t + 2, b, 60), ent(t, 32), ent(t, 33), ent(t, 34), ent(t, 60);
    }
    static const char *w[] = {"javascript:", "http:", "HTTPS:", "mailto:", "tel:", "sms:", "x:", "&colon;", "&#58;", "&#x3a", "&#", "&amp", "&lt;", "&notit;", "&", ";", ":", "/", "?", "#", " ", "\t", "\n", "\x7f", "\x01", "<", ">", "\"", "'",
        "\xc3\xa9", "\xc3", "\xe2\x82\xac", "\xe2\x82", "\xf0\x9f\x98\x80", "\xf0\x9f", "\xff", "\xed\xa0\x80", "a", "bc", "&nbsp;", "&#128;", "&#xD800;", "&#0;", "&#4294967354;", "&CounterClockwiseContourIntegral;", "&bne;", "&nvlt;", "&Tab;", "&NewLine;"};
    static u8 l[4096];
    for (i64 i = 0; i < n; i++) {
        i64 k = 0, m = (i64)(rnd() % (i % 50 == 0 ? 300 : 12));
        for (i64 j = 0; j < m; j++) {
            const char *x = w[rnd() % (sizeof w / sizeof *w)];
            memcpy(l + k, x, strlen(x)), k += (i64)strlen(x);
            if (rnd() % 9 == 0) l[k++] = (u8)rnd();
        }
        text(l, k);
        Str parts[4], *ps[4];
        i64 np = (i64)(rnd() % 5);
        for (i64 j = 0; j < np; j++) parts[j] = (Str){(i64)(rnd() % (u64)(k + 1)), l}, ps[j] = &parts[j];
        List li = {np, np, ps, 8, SCAN};
        if (!same(old_joinHtml(&li), joinHtml(&li))) bad("joinHtml", l, k, old_joinHtml(&li), joinHtml(&li));
    }
    printf("PARTS OK (%llu checks)\n", (unsigned long long)checks);
}
