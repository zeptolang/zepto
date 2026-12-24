// sortList, sorted and sortByKeys of desc.c and list.c for texts, floats, pairs and tuples of up to ten ints, bools, floats and
// texts, against a plain stable sort. Every block and every text has exactly its size, so the sanitizers see a byte read too far. Run by pieces.sh.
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
#define HAS_FREE
#include "no_places.h"
static bool plenty; // false: the sort has to do with less memory
static u64 most;    // the largest block since it was set
bool rt_plenty(u64 bytes) { (void)bytes; return plenty; }
void *rt_alloc(u64 size, int kind) {
    (void)kind;
    if (size > most) most = size;
    if (nbl == cbl) bl = realloc(bl, (size_t)(cbl = cbl * 2 + 64) * sizeof(void *));
    return bl[nbl++] = calloc(1, size ? size : 1);
}
// What the runtime gives back at once must not be read again: other bytes stand there from now on.
void rt_free_block(void *p, u64 size) { memset(p, 0xdb, size); }
#define NO_ESCAPE
#include "../test_map/no_gc.h"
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
static Desc *now; // what is sorted
static int cmp_text(const Str *a, const Str *b) {
    for (i64 i = 0; i < a->len && i < b->len; i++)
        if (a->p[i] != b->p[i]) return a->p[i] < b->p[i] ? -1 : 1;
    return a->len < b->len ? -1 : a->len > b->len;
}
static f64 real(u64 b) { f64 x; memcpy(&x, &b, 8); return x; }
static int cmp_one(i64 kind, u64 x, u64 y) {
    if (kind == K_STR) return cmp_text((Str *)x, (Str *)y);
    if (kind == K_FLOAT) { // NaN is below everything and equal to itself
        f64 a = real(x), b = real(y);
        return a != a || b != b ? (b != b) - (a != a) : a < b ? -1 : a > b;
    }
    return (i64)x < (i64)y ? -1 : (i64)x > (i64)y;
}
static int cmp(u64 x, u64 y) {
    if (now->kind != K_TUPLE) return cmp_one(now->kind, x, y);
    for (i64 i = 0; i < now->n; i++) {
        int c = cmp_one(now->args[i]->kind, ((u64 *)x)[i], ((u64 *)y)[i]);
        if (c) return c;
    }
    return 0;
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

static u64 one(i64 kind, u64 i, Str *same, i64 pre, int alpha, i64 tail) {
    if (kind == K_BOOL) return rnd(2);
    if (kind == K_STR) {
        if (rnd(4) || same->len == 0) return (u64)text(pre, alpha, tail);
        Str *s = rt_alloc(sizeof(Str), 0);
        u8 *p = rt_alloc((u64)same->len, 1);
        memcpy(p, same->p, (u64)same->len);
        p[same->len - 1] += (u8)rnd(2);
        s->len = same->len, s->p = rnd(2) ? p : same->p;
        return (u64)s;
    }
    if (kind == K_FLOAT) {
        static const u64 odd[] = {0, 0x8000000000000000, 0x7ff0000000000000, 0xfff0000000000000, 0x7ff8000000000000, 0xfff8000000000001, 1, 0x8000000000000001};
        f64 x = (f64)(i64)i / 8;
        if (rnd(6) == 0) return odd[rnd(8)];
        memcpy(&i, &x, 8);
    }
    return i;
}

static void endings(u64 *k, i64 n) { // the texts of a column become ends of one text of a's: every two of them are the same for long
    i64 col = now->kind == K_TUPLE ? (i64)rnd((u64)now->n) : 0, period = 1 + (i64)rnd(3);
    if ((now->kind == K_TUPLE ? now->args[col]->kind : now->kind) != K_STR) return;
    for (i64 i = 0; i < n; i++) {
        i64 len = (i64)rnd((u64)n + 1);
        u8 *p = rt_alloc((u64)len, 1);
        for (i64 q = 0; q < len; q++) p[q] = (u8)('a' + (len - q) % period);
        Str *s = rt_alloc(sizeof(Str), 0);
        s->len = len, s->p = p;
        if (now->kind == K_TUPLE) ((u64 *)k[i])[col] = (u64)s;
        else k[i] = (u64)s;
    }
}

int main(int argc, char **argv) {
    i64 lists = argc > 1 ? atoll(argv[1]) : 4000, bad = 0, items = 0;
    rs = (argc > 2 ? strtoull(argv[2], 0, 10) : 1) * 2654435761u + 1;
    static Desc ti = {.kind = K_INT}, ts = {.kind = K_STR}, tf = {.kind = K_FLOAT}, tb = {.kind = K_BOOL};
    static Desc tis = {.kind = K_TUPLE, .n = 2, .args = {&ti, &ts}}, tii = {.kind = K_TUPLE, .n = 2, .args = {&ti, &ti}};
    Desc *kinds[] = {&ti, &ts, &tf, &tb}, *any = calloc(1, sizeof(Desc) + 10 * sizeof(Desc *));
    Desc *ds[] = {&ts, &tis, &tii, &tf, any, any, any, &ti};
    for (i64 r = 0; r < lists; r++) {
        static const i64 sizes[] = {0, 1, 2, 3, 24, 25, 48, 49, 64, 65, 200, 255, 256, 511, 512, 900, 3000};
        static const i64 pres[] = {0, 0, 1, 7, 8, 9, 40}, tails[] = {1, 7, 8, 9, 20};
        static const int alphas[] = {1, 2, 26, 256};
        i64 n = sizes[rnd(r % 20 ? 14 : 17)], pre = pres[rnd(7)], tail = tails[rnd(5)];
        int alpha = alphas[rnd(4)], rev = (int)rnd(2);
        int mode = (int)rnd(8);
        int shape = (int)rnd(9); // 0: sorted, 1: nearly, 2: backwards, 3: long texts that begin alike (endings), 4: nearly backwards, 5 and 6: the same as 0 and 2, but for a few at the end
        now = ds[mode];
        any->kind = K_TUPLE, any->n = 1 + (i64)rnd(rnd(8) ? 4 : 10);
        for (i64 i = 0; i < any->n; i++) any->args[i] = kinds[rnd(4)];
        Str *same = text(pre, alpha, 40); // some texts of the tuples are this one, or differ only at its end
        i64 span = rnd(3) ? 3 : 1000000;
        List *keys = list_new(n, 8, 0), *vals = list_new(n, 8, 0), *own = list_new(n, 8, 0);
        u64 *k = (u64 *)keys->data, *v = (u64 *)vals->data;
        u64 *mk = malloc((size_t)(n + 1) * 32), *mv = mk + n, *t = mv + n;
        for (i64 i = 0; i < n; i++) {
#define INT() (u64)(rnd(40) == 0 ? (rnd(2) ? INT64_MIN : INT64_MAX) : (i64)rnd((u64)span) - span / 2)
#define ONE(d) one((d)->kind, INT(), same, pre, alpha, tail)
            if (now->kind != K_TUPLE) k[i] = ONE(now);
            else {
                u64 *p = rt_alloc((u64)now->n * 8, 0);
                for (i64 q = 0; q < now->n; q++) p[q] = ONE(now->args[q]);
                k[i] = (u64)p;
            }
        }
        if (shape == 3 && n <= 900) endings(k, n);
        if (shape < 3 || shape == 4 || shape == 5 || shape == 6) {
            i64 end = shape < 5 || n < 12 ? n : n - 1 - (i64)rnd(12), all = n;
            n = end; // what is behind it stays as it is
            model(k, v, t, t + n, n, rev);
            i64 back = shape == 2 || shape == 4 || shape == 6 ? n / 2 : 0, near = (shape == 1 || shape == 4) && n ? 1 + (i64)rnd(rnd(2) ? 1 : (u64)n / 30 + 1) : 0;
            for (i64 i = 0; i < back + near; i++) {
                i64 a = i < back ? i : (i64)rnd((u64)n), b = i < back ? n - 1 - i : (i64)rnd((u64)n);
                u64 x = k[a];
                k[a] = k[b], k[b] = x;
            }
            n = all;
        }
        for (i64 i = 0; i < n; i++) v[i] = (u64)i, mk[i] = k[i], mv[i] = v[i], ((u64 *)own->data)[i] = k[i];
        model(mk, mv, t, t + n, n, rev);
        List of = *keys; // the sort takes the list of the keys with it
        of.data = rt_alloc((u64)n * 8, 0);
        if (n > 0) memcpy(of.data, keys->data, (size_t)n * 8);
        List of2 = of; // and once more for the bools
        of2.data = rt_alloc((u64)n * 8, 0);
        if (n > 0) memcpy(of2.data, of.data, (size_t)n * 8);
        sortByKeys(vals, keys, now, rev);
        *keys = of2;
        for (i64 i = 0; i < n; i++)
            if (((u64 *)vals->data)[i] != mv[i]) { printf("sortByKeys: list %lld, n %lld, mode %d, rev %d, place %lld\n", (long long)r, (long long)n, mode, rev, (long long)i); bad++; break; }
        List *bools = list_new(n, 1, 0); // elements of one byte
        for (i64 i = 0; i < n; i++) ((u8 *)bools->data)[i] = (u8)(i * 7 % 5 % 2);
        sortByKeys(bools, keys, now, rev);
        *keys = of;
        for (i64 i = 0; i < n; i++)
            if (((u8 *)bools->data)[i] != (u8)(mv[i] * 7 % 5 % 2)) { printf("sortByKeys of bools: list %lld, n %lld, mode %d, rev %d, place %lld\n", (long long)r, (long long)n, mode, rev, (long long)i); bad++; break; }
        plenty = rnd(2), most = 0;
        sortList(own, now, rev); // stable too: the same pointers in the same order; sortByKeys has freed the other list
        for (i64 i = 0; i < n; i++)
            if (((u64 *)own->data)[i] != mk[i]) { printf("sortList: list %lld, n %lld, mode %d, rev %d, place %lld\n", (long long)r, (long long)n, mode, rev, (long long)i); bad++; break; }
        if (!plenty && n >= 256 && (now == &ti || now == &tf) && most > (u64)n * 8) { printf("sortList: list %lld, n %lld takes %llu bytes\n", (long long)r, (long long)n, (unsigned long long)most); bad++; }
        items += n;
        free(mk);
        for (i64 i = 0; i < nbl; i++) free(bl[i]);
        nbl = 0;
    }
    free(any);
    printf("%lld lists, %lld elements, %lld wrong\n%s\n", (long long)lists, (long long)items, (long long)bad, bad ? "SORTS FAILED" : "SORTS OK");
    return bad != 0;
}
