// sortList, sorted and sortByKeys of desc.c and list.c for texts, pairs with a text and pairs of ints, against a plain
// stable sort. Every block and every text has exactly its size, so the sanitizers see a byte read too far. Run by pieces.sh.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "rt.h"
#include "desc.h"

void sortByKeys(List *l, List *keys, Desc *kd, i64 rev);
void sortList(List *l, Desc *d, i64 rev);
List *list_new(i64 len, i64 esz, int kind);

static void **bl;
static i64 nbl, cbl;
bool rt_arena_on = true;
void *rt_alloc(u64 size, int kind) {
    (void)kind;
    if (nbl == cbl) bl = realloc(bl, (size_t)(cbl = cbl * 2 + 64) * sizeof(void *));
    return bl[nbl++] = calloc(1, size ? size : 1);
}
// What the runtime gives back at once must not be read again: other bytes stand there from now on.
void rt_free_block(void *p, u64 size) { memset(p, 0xdb, size); }
#define TEXT_(x) #x
#define TEXT(x) TEXT_(x)
#define DIE(name) void die_##name(void) __asm__(TEXT(__USER_LABEL_PREFIX__) #name); void die_##name(void) { fprintf(stderr, #name " called\n"); abort(); }
DIE(badIndex) DIE(bigAdd) DIE(bigDiv) DIE(bigMod) DIE(bigOf) DIE(cmpBig) DIE(eqMap) DIE(eqSet) DIE(iadd) DIE(idiv) DIE(imod)
DIE(rt_parse_float) DIE(rt_short_float) DIE(rt_show_map) DIE(showBig) DIE(showFloat) DIE(showInt)
_Noreturn void fail(Str *m) { (void)m; abort(); }
_Noreturn void failc(const char *m) { fprintf(stderr, "%s\n", m); abort(); }
_Noreturn void failf(const char *f, ...) { fprintf(stderr, "%s\n", f); abort(); }

static u64 rs = 1;
static u64 rnd(u64 n) { rs ^= rs << 13, rs ^= rs >> 7, rs ^= rs << 17; return rs % n; }

static Str *text(i64 pre, int alpha, i64 tail) { // pre equal bytes, then up to tail bytes of a small alphabet
    i64 n = pre + (i64)rnd((u64)tail + 1);
    if (rnd(50) == 0) n = (i64)rnd((u64)n + 1);
    u8 *p = rt_alloc((u64)n, 1);
    for (i64 i = 0; i < n; i++) p[i] = i < pre ? (u8)('k' + i % 3) : (u8)(alpha == 256 ? rnd(256) : 'a' + rnd((u64)alpha));
    Str *s = rt_alloc(sizeof(Str), 0);
    s->len = n, s->p = p;
    return s;
}
static int mode; // 0 texts, 1 (int, text), 2 (int, int)
static int cmp_text(const Str *a, const Str *b) {
    for (i64 i = 0; i < a->len && i < b->len; i++)
        if (a->p[i] != b->p[i]) return a->p[i] < b->p[i] ? -1 : 1;
    return a->len < b->len ? -1 : a->len > b->len;
}
static int cmp(u64 x, u64 y) {
    if (mode == 0) return cmp_text((Str *)x, (Str *)y);
    i64 *a = (i64 *)x, *b = (i64 *)y;
    if (a[0] != b[0]) return a[0] < b[0] ? -1 : 1;
    if (mode == 1) return cmp_text((Str *)a[1], (Str *)b[1]);
    return a[1] < b[1] ? -1 : a[1] > b[1];
}
static void model(u64 *k, u64 *v, u64 *tk, u64 *tv, i64 n, int rev) { // merge sort, stable
    if (n < 2) return;
    i64 m = n / 2, i = 0, j = m, o = 0;
    model(k, v, tk, tv, m, rev), model(k + m, v + m, tk, tv, n - m, rev);
    while (i < m || j < n) {
        bool right = i == m || (j < n && (rev ? cmp(k[j], k[i]) > 0 : cmp(k[j], k[i]) < 0));
        i64 at = right ? j++ : i++;
        tk[o] = k[at], tv[o++] = v[at];
    }
    memcpy(k, tk, (size_t)n * 8), memcpy(v, tv, (size_t)n * 8);
}

int main(int argc, char **argv) {
    i64 lists = argc > 1 ? atoll(argv[1]) : 4000, bad = 0, items = 0;
    rs = (argc > 2 ? strtoull(argv[2], 0, 10) : 1) * 2654435761u + 1;
    static Desc ti = {.kind = K_INT}, ts = {.kind = K_STR};
    static Desc tis = {.kind = K_TUPLE, .n = 2, .args = {&ti, &ts}}, tii = {.kind = K_TUPLE, .n = 2, .args = {&ti, &ti}};
    Desc *ds[] = {&ts, &tis, &tii};
    for (i64 r = 0; r < lists; r++) {
        static const i64 sizes[] = {0, 1, 2, 3, 24, 25, 48, 49, 64, 65, 200, 255, 256, 511, 512, 900, 3000};
        static const i64 pres[] = {0, 0, 1, 7, 8, 9, 40}, tails[] = {1, 7, 8, 9, 20};
        static const int alphas[] = {1, 2, 26, 256};
        i64 n = sizes[rnd(r % 20 ? 14 : 17)], pre = pres[rnd(7)], tail = tails[rnd(5)];
        int alpha = alphas[rnd(4)], rev = (int)rnd(2);
        mode = (int)rnd(3);
        i64 span = rnd(3) ? 3 : 1000000;
        List *keys = list_new(n, 8, 0), *vals = list_new(n, 8, 0);
        u64 *k = (u64 *)keys->data, *v = (u64 *)vals->data;
        u64 *mk = malloc((size_t)(n + 1) * 32), *mv = mk + n, *t = mv + n;
        for (i64 i = 0; i < n; i++) {
            if (mode == 0) k[i] = (u64)text(pre, alpha, tail);
            else {
                i64 *p = rt_alloc(16, 0);
                p[0] = rnd(40) == 0 ? (rnd(2) ? INT64_MIN : INT64_MAX) : (i64)rnd((u64)span) - span / 2;
                p[1] = mode == 1 ? (i64)text(pre, alpha, tail) : (i64)rnd((u64)span) - span / 2;
                k[i] = (u64)p;
            }
            v[i] = (u64)i, mk[i] = k[i], mv[i] = v[i];
        }
        model(mk, mv, t, t + n, n, rev);
        List of = *keys; // the sort takes the list of the keys with it
        of.data = rt_alloc((u64)n * 8, 0);
        if (n > 0) memcpy(of.data, keys->data, (size_t)n * 8);
        sortByKeys(vals, keys, ds[mode], rev);
        *keys = of;
        for (i64 i = 0; i < n; i++)
            if (((u64 *)vals->data)[i] != mv[i]) { printf("sortByKeys: list %lld, n %lld, mode %d, rev %d, place %lld\n", (long long)r, (long long)n, mode, rev, (long long)i); bad++; break; }
        sortList(keys, ds[mode], rev); // stable too: the same pointers in the same order
        for (i64 i = 0; i < n; i++)
            if (((u64 *)keys->data)[i] != mk[i]) { printf("sortList: list %lld, n %lld, mode %d, rev %d, place %lld\n", (long long)r, (long long)n, mode, rev, (long long)i); bad++; break; }
        items += n;
        free(mk);
        for (i64 i = 0; i < nbl; i++) free(bl[i]);
        nbl = 0;
    }
    printf("%lld lists, %lld elements, %lld wrong\n%s\n", (long long)lists, (long long)items, (long long)bad, bad ? "SORTS FAILED" : "SORTS OK");
    return bad != 0;
}
