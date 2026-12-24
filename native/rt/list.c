// Lists. Elements are 8-byte words, or single bytes in a list of bool.
#include "desc.h"
#include "escape.h"
#include "limit.h"
#include "strings.h"

_Noreturn void badIndex(i64 i, i64 n);
i64 iadd(i64 a, i64 b);

void *rt_box(u64 word) {
    u64 *p = rt_alloc(8, SCAN);
    *p = word;
    return p;
}

// The header lies inside a new struct (compiler/ir/embed.zepto), whose block is zeroed.
void list_new_at(List *l, i64 len, i64 esz, int kind) {
    l->len = l->cap = len, l->esz = esz, l->kind = kind;
    if (len > 0) l->data = rt_alloc(len * esz, kind);
}

List *list_new(i64 len, i64 esz, int kind) {
    List *l = rt_alloc(sizeof(List), SCAN);
    list_new_at(l, len, esz, kind);
    return l;
}

// The same for a list that exists: nobody uses `from` afterwards.
void list_put(List *at, List *from) { *at = *from; }

static __attribute__((noinline)) void grow(List *l, i64 need) {
    if (need <= l->cap) return;
    i64 cap = l->cap < 8 ? 8 : l->cap * 2;
    if (cap < need) cap = need;
    void *d = rt_alloc(cap * l->esz, l->kind);
    if (l->len > 0) memcpy(d, l->data, l->len * l->esz);
    if (in_place(l)) place_left(l);
    else if (l->cap) rt_free(l->data, l->cap * l->esz);
    l->data = d, l->cap = cap;
}

// The room that a list of n elements would have after n times append, if that is at most a third more than n; else n. A list
// made with exactly 30 elements would have room for 60 after the first append, and one of 4,000,000 for twice as many.
// (grow() must double, not go to the next power of two: pop(0) makes the room smaller, too, and a queue of 65,535 elements would
// be copied at every append.)
static inline u64 room_for(u64 n) {
    u64 p = (u64)2 << (63 - __builtin_clzll((n - 1) | 7)); // the power of two from n on, at least 8; 0 for 0
    return n < p - p / 4 ? n : p;
}

// A comprehension that knows how many elements it makes, n: its list has room for them, and its length, from the start,
// since nobody sees it before it is full. If there are more than `first`, that is its first room, and it grows to so many
// times its size when the elements have come so far (list_more). list_cut: fewer came than expected.
List *list_for(u64 n, i64 esz, int kind, u64 first) {
    List *l = rt_alloc(sizeof(List), SCAN);
    l->esz = esz, l->kind = kind;
    list_first_room(l, n, first);
    return l;
}

void list_first_room(List *l, u64 n, u64 first) {
    u64 cap = n < first ? room_for(n) : first;
    if (n > 0) l->data = rt_alloc(cap * l->esz, l->kind);
    l->len = n < first ? n : first, l->cap = cap;
}

// The source of the elements may have become longer, by one element each time: then only the length changes, until the room is full.
void list_more(List *l, u64 n, u64 times) {
    u64 old = l->len, len = old * times;
    if (len == 0 || len > n) len = n;
    if (len > (u64)l->cap) {
        u64 cap = len < n ? len : room_for(n);
        if (cap < old + old / 2) cap = old + old / 2;
        void *d = rt_alloc(cap * l->esz, l->kind);
        if (old > 0) memcpy(d, l->data, old * l->esz);
        if (in_place(l)) place_left(l);
        else if (l->cap) rt_free(l->data, l->cap * l->esz);
        l->data = d, l->cap = cap;
    }
    l->len = len;
}

void list_cut(List *l, i64 n) { l->len = n; }

// not static: list_push is inlined into programs too (release/rt_inline.sh)
__attribute__((noinline)) void list_push_grow(List *l, u64 w) {
    grow(l, l->len + 1);
    i64 len = l->len++;
    if (l->esz == 8) ((u64 *)l->data)[len] = w;
    else ((u8 *)l->data)[len] = (u8)w;
}

// clang puts it into the program (LTO): appending is the most frequent call of most loops.
#ifdef __clang__
__attribute__((always_inline))
#endif
void list_push(List *l, u64 w) {
    i64 len = l->len;
    if (__builtin_expect(len == LONE(l->cap), 0)) {
        list_push_grow(l, w);
        return;
    }
    l->len = len + 1;
    if (__builtin_expect(l->esz == 8, 1)) ((u64 *)l->data)[len] = w;
    else ((u8 *)l->data)[len] = (u8)w;
}

void list_extend(List *l, List *m) {
    i64 n = m->len; // m may be l itself
    if (n <= 0) return;
    grow(l, l->len + n);
    memmove((u8 *)l->data + l->len * l->esz, m->data, n * l->esz);
    l->len += n;
}

List *list_copy(List *l) {
    List *r = list_new(l->len, l->esz, l->kind);
    if (l->len > 0) memcpy(r->data, l->data, l->len * l->esz);
    return r;
}

void list_reverse(List *l) {
    if (l->esz > 8) {
        flat_reverse(l);
    } else if (l->esz == 8) {
        u64 *a = (u64 *)l->data;
        for (i64 i = 0, j = l->len - 1; i < j; i++, j--) {
            u64 t = a[i];
            a[i] = a[j];
            a[j] = t;
        }
    } else {
        u8 *a = (u8 *)l->data;
        for (i64 i = 0, j = l->len - 1; i < j; i++, j--) {
            u8 t = a[i];
            a[i] = a[j];
            a[j] = t;
        }
    }
}

void list_clear(List *l) {
    if (in_place(l)) place_left(l);
    l->len = l->cap = 0, l->data = 0;
}

void list_insert(List *l, i64 i, u64 x) {
    if (i < 0) {
        i += l->len;
        if (i < 0) i = 0;
    }
    if (i > l->len) i = l->len;
    grow(l, l->len + 1);
    u8 *d = l->data;
    memmove(d + (i + 1) * l->esz, d + i * l->esz, (l->len - i) * l->esz);
    l->len++;
    list_set(l, i, x);
}

u64 list_pop(List *l) { // short enough to be put into programs (release/rt_inline.py)
    i64 n = l->len - 1;
    if (__builtin_expect(n < 0, 0)) failc("pop from an empty list");
    u64 x;
    if (__builtin_expect(l->esz == 8, 1)) {
        u64 *p = (u64 *)l->data + n;
        x = *p, *p = 0;  // so that the list keeps nothing alive
    } else {
        u8 *p = (u8 *)l->data + n;
        x = *p, *p = 0;
    }
    l->len = n;
    return x;
}

u64 list_popFront(List *l) {
    i64 n = l->len - 1;
    if (__builtin_expect(n < 0, 0)) failc("pop from an empty list");
    u64 x;
    if (__builtin_expect(l->esz == 8, 1)) {
        u64 *p = LONE(l->data);
        x = *p, *p = 0;
        LONE(l->data) = p + 1;
    } else {
        u8 *p = LONE(l->data);
        x = *p, *p = 0;
        LONE(l->data) = p + 1;
    }
    LONE(l->len) = n;
    LONE(l->cap)--;
    return x;
}

static void delete_at(List *l, i64 i) {
    if (l->esz > 8) {
        flat_delete(l, i);
        return;
    }
    u8 *d = l->data;
    memmove(d + i * l->esz, d + (i + 1) * l->esz, (l->len - i - 1) * l->esz);
    list_set(l, l->len - 1, 0);
    l->len--;
}

u64 list_popAt(List *l, i64 i) {
    if (i < 0 || i >= l->len) failf("pop position %d out of range for a list of %d", i, l->len);
    u64 x = list_get(l, i);
    delete_at(l, i);
    return x;
}

static inline __attribute__((always_inline)) i64 find(List *l, u64 x, Desc *d) {
    i64 n = l->len;
    if (d->kind == K_STRUCT && l->esz > 8) return flat_place(l, x);
    if (d->kind == K_INT || d->kind == K_STRUCT) {
        const u64 *a = (const u64 *)l->data;
        for (i64 i = 0; i < n; i++)
            if (a[i] == x) return i;
        return -1;
    }
    if (d->kind == K_BOOL) {
        const u8 *a = (const u8 *)l->data;
        u8 b = (u8)x;
        for (i64 i = 0; i < n; i++)
            if (a[i] == b) return i;
        return -1;
    }
    if (d->kind == K_STR) {
        Str *const *a = l->data;
        for (i64 i = 0; i < n; i++)
            if (eq_str(a[i], (Str *)x)) return i;
        return -1;
    }
    for (i64 i = 0; i < n; i++)
        if (rt_eq(d, list_get(l, i), x)) return i;
    return -1;
}

i64 listFind(List *l, u64 x, Desc *d) { return find(l, x, d); }
i64 listHas(List *l, u64 x, Desc *d) { return find(l, x, d) >= 0; }

i64 listIndex(List *l, u64 x, Desc *d) {
    i64 i = find(l, x, d);
    if (i < 0) failc("the value is not in the list");
    return i;
}

void listRemove(List *l, u64 x, Desc *d) { delete_at(l, listIndex(l, x, d)); }

i64 listCount(List *l, u64 x, Desc *d) {
    i64 n = l->len, c = 0;
    if (d->kind == K_STRUCT && l->esz > 8) return flat_place(l, x) >= 0;
    if (d->kind == K_INT || d->kind == K_STRUCT) {
        const u64 *a = (const u64 *)l->data;
        for (i64 i = 0; i < n; i++) c += (a[i] == x);
        return c;
    }
    if (d->kind == K_BOOL) {
        const u8 *a = (const u8 *)l->data;
        u8 b = (u8)x;
        for (i64 i = 0; i < n; i++) c += (a[i] == b);
        return c;
    }
    if (d->kind == K_STR) {
        Str *const *a = l->data;
        for (i64 i = 0; i < n; i++) c += eq_str(a[i], (Str *)x);
        return c;
    }
    for (i64 i = 0; i < n; i++) c += rt_eq(d, list_get(l, i), x) != 0;
    return c;
}

List *listConcat(List *a, List *b) {
    List *r = list_new(a->len + b->len, a->esz, a->kind);
    if (a->len > 0) memcpy(r->data, a->data, a->len * a->esz);
    if (b->len > 0) memcpy((u8 *)r->data + a->len * a->esz, b->data, b->len * a->esz);
    return r;
}

List *listRepeat(List *a, i64 n) {
    if (n < 0 || a->len == 0) n = 0;
    if (a->len != 0 && n > ((i64)1 << 40) / a->len) failc("out of memory");
    List *r = list_new(a->len * n, a->esz, a->kind);
    if (a->len == 1 && a->esz <= 8) {
        u64 x = list_get(a, 0);
        if (a->esz == 1) memset(r->data, (int)x, n);
        else if (x != 0)
            for (i64 i = 0; i < n; i++) ((u64 *)r->data)[i] = x;
        return r;
    }
    for (i64 i = 0; i < n; i++) memcpy((u8 *)r->data + i * a->len * a->esz, a->data, a->len * a->esz);
    return r;
}

// rangeCount is how many numbers range(lo, hi, step) has: counting them ends it also
// next to the largest and the smallest int.
u64 rangeCount(i64 lo, i64 hi, i64 step) {
    if (step > 0 && lo < hi) return ((u64)hi - (u64)lo - 1) / (u64)step + 1;
    if (step < 0 && lo > hi) return ((u64)lo - (u64)hi - 1) / (0 - (u64)step) + 1;
    if (step == 0) failc("the step of range cannot be 0");
    return 0;
}

List *listSlice(List *l, i64 a, i64 ka, i64 b, i64 kb, i64 step) {
    i64 lo, hi;
    if (step == 1) {
        lo = bound1(l->len, a, ka, 0), hi = bound1(l->len, b, kb, l->len);
        if (hi <= lo) return list_new(0, l->esz, l->kind);
        List *r = list_new(hi - lo, l->esz, l->kind);
        memcpy(r->data, (u8 *)l->data + lo * l->esz, (hi - lo) * l->esz);
        return r;
    }
    rt_bounds(l->len, a, ka, b, kb, step, &lo, &hi);
    u64 n = rangeCount(lo, hi, step);
    List *r = list_new((i64)n, l->esz, l->kind);
    if (l->esz > 8) {
        for (u64 k = 0; k < n; k++, lo = (i64)((u64)lo + (u64)step)) memcpy((u8 *)r->data + k * l->esz, (u8 *)l->data + lo * l->esz, l->esz);
    } else if (l->esz == 8) {
        const u64 *src = (const u64 *)l->data;
        u64 *dst = (u64 *)r->data;
        for (u64 k = 0; k < n; k++, lo = (i64)((u64)lo + (u64)step)) dst[k] = src[lo];
    } else {
        const u8 *src = (const u8 *)l->data;
        u8 *dst = (u8 *)r->data;
        for (u64 k = 0; k < n; k++, lo = (i64)((u64)lo + (u64)step)) dst[k] = src[lo];
    }
    return r;
}

List *rangeList(i64 lo, i64 hi, i64 step) {
    u64 n = rangeCount(lo, hi, step);
    if (n > ((u64)1 << 40)) failc("out of memory");
    List *l = list_new((i64)n, 8, ATOMIC);
    u64 *d = (u64 *)l->data;
    i64 v = lo;
    for (u64 i = 0; i < n; i++, v = (i64)((u64)v + (u64)step)) d[i] = (u64)v;
    return l;
}

static u64 *tuple(i64 n, int kind) { return rt_alloc(8 * n, kind); }

List *enumerate(List *l, i64 start) {
    List *r = list_new(l->len, 8, SCAN);
    for (i64 i = 0; i < l->len; i++) {
        u64 *t = tuple(2, l->kind);
        t[0] = (u64)i + (u64)start, t[1] = list_get(l, i);
        ((u64 **)r->data)[i] = t;
    }
    return r;
}

List *zip2(List *a, List *b) {
    i64 n = a->len < b->len ? a->len : b->len;
    List *r = list_new(n, 8, SCAN);
    for (i64 i = 0; i < n; i++) {
        u64 *t = tuple(2, a->kind && b->kind);
        t[0] = list_get(a, i), t[1] = list_get(b, i);
        ((u64 **)r->data)[i] = t;
    }
    return r;
}

List *zip3(List *a, List *b, List *c) {
    i64 n = a->len < b->len ? a->len : b->len;
    if (c->len < n) n = c->len;
    List *r = list_new(n, 8, SCAN);
    for (i64 i = 0; i < n; i++) {
        u64 *t = tuple(3, a->kind && b->kind && c->kind);
        t[0] = list_get(a, i), t[1] = list_get(b, i), t[2] = list_get(c, i);
        ((u64 **)r->data)[i] = t;
    }
    return r;
}

List *reversed(List *l) {
    List *r = list_copy(l);
    list_reverse(r);
    return r;
}

static inline i64 cmp_f64(f64 a, f64 b) { // NaN < everything, NaN == NaN, -0.0 == +0.0
    if (a < b) return -1;
    if (a > b) return 1;
    if (a == b) return 0;
    return a != a ? (b != b ? 0 : -1) : 1;
}

static inline bool less_f64(f64 a, f64 b) { return a < b || (a != a && b == b); }

static inline bool lt_f64(u64 a, u64 b, i64 rev) {
    return rev ? less_f64(bits_float(b), bits_float(a)) : less_f64(bits_float(a), bits_float(b));
}

static inline bool lt_gen_u64(u64 a, u64 b, Desc *d, i64 rev) {
    return (rev ? rt_cmp(d, b, a) : rt_cmp(d, a, b)) < 0;
}

// Stable ping-pong merge sorts for sortList.
static void msort_i64(i64 *dst, i64 *src, i64 n, i64 rev) {
    if (n <= 24) {
        if (dst != src) memcpy(dst, src, (size_t)n * 8);
        if (!rev) {
            for (i64 i = 1; i < n; i++) {
                i64 x = dst[i], j = i;
                for (; j > 0 && x < dst[j - 1]; j--) dst[j] = dst[j - 1];
                dst[j] = x;
            }
        } else {
            for (i64 i = 1; i < n; i++) {
                i64 x = dst[i], j = i;
                for (; j > 0 && x > dst[j - 1]; j--) dst[j] = dst[j - 1];
                dst[j] = x;
            }
        }
        return;
    }
    i64 m = n >> 1;
    msort_i64(src, dst, m, rev);
    msort_i64(src + m, dst + m, n - m, rev);
    if (rev ? src[m - 1] >= src[m] : src[m - 1] <= src[m]) {
        memcpy(dst, src, (size_t)n * 8);
        return;
    }
    i64 i = 0, j = m, k = 0;
    if (!rev) {
        while (i < m && j < n) {
            bool r = src[j] < src[i];
            dst[k++] = r ? src[j] : src[i];
            j += r;
            i += !r;
        }
    } else {
        while (i < m && j < n) {
            bool r = src[j] > src[i];
            dst[k++] = r ? src[j] : src[i];
            j += r;
            i += !r;
        }
    }
    if (i < m) memcpy(dst + k, src + i, (size_t)(m - i) * 8);
    else if (j < n) memcpy(dst + k, src + j, (size_t)(n - j) * 8);
}

// int_room is how many bytes it takes to sort n > 24 numbers: 8 for each to merge them, or 16 to sort them byte by byte, which is
// faster and only done if there is plenty of memory. Equal numbers have equal bits, so nobody sees which way it was.
static u64 int_room(i64 n) {
    u64 fast = (u64)n * 16;
    return n >= 256 && n <= 0x7fffffff && rt_plenty(fast) ? fast : (u64)n * 8;
}

// given: null, or int_room(n) bytes. Room is taken only if the list is not sorted yet.
static void sort_int_list(i64 *a, i64 n, i64 rev, const Scratch *given) {
    i64 mn = a[0], mx = a[0];
    i64 down = 0;
    if (!rev) {
        for (i64 i = 1; i < n; i++) {
            i64 v = a[i];
            down += v < a[i - 1];
            if (v < mn) mn = v;
            if (v > mx) mx = v;
        }
    } else {
        for (i64 i = 1; i < n; i++) {
            i64 v = a[i];
            down += v > a[i - 1];
            if (v < mn) mn = v;
            if (v > mx) mx = v;
        }
    }
    if (down == 0) return;
    if (n <= 24) {
        msort_i64(a, a, n, rev);
        return;
    }
    Scratch own __attribute__((cleanup(scratch_end))) = {0, 0};
    u64 range = (u64)mx - (u64)mn;
    bool merge = few_runs(down, range);
    if (!given) own.size = merge ? (u64)n * 8 : int_room(n), own.p = rt_alloc(own.size, ATOMIC), given = &own;
    void *room = given->p;
    if (merge || given->size < (u64)n * 16) {
        memcpy(room, a, (size_t)n * 8);
        msort_i64(a, room, n, rev);
        return;
    }
    int npass = 0;
    for (u64 r = range; r; r >>= 8) npass++;
    u32 cnt[8][256];
    memset(cnt, 0, (size_t)npass * 256 * sizeof(u32));
    u64 *cur = room;
    u64 *alt = cur + n;
    if (!rev) {
        for (i64 i = 0; i < n; i++) {
            u64 u = (u64)a[i] - (u64)mn;
            cur[i] = u;
            for (int p = 0; p < npass; p++) cnt[p][(u >> (p * 8)) & 255]++;
        }
    } else {
        for (i64 i = 0; i < n; i++) {
            u64 u = (u64)mx - (u64)a[i];
            cur[i] = u;
            for (int p = 0; p < npass; p++) cnt[p][(u >> (p * 8)) & 255]++;
        }
    }
    for (int p = 0; p < npass; p++) {
        u32 *c = cnt[p];
        int shift = p * 8;
        if (c[(cur[0] >> shift) & 255] == (u32)n) continue;
        u32 sum = 0;
        for (int b = 0; b < 256; b++) {
            u32 t = c[b];
            c[b] = sum;
            sum += t;
        }
        for (i64 i = 0; i < n; i++) {
            u64 u = cur[i];
            alt[c[(u >> shift) & 255]++] = u;
        }
        u64 *sw = cur;
        cur = alt, alt = sw;
    }
    if (!rev) {
        for (i64 i = 0; i < n; i++) a[i] = (i64)(cur[i] + (u64)mn);
    } else {
        for (i64 i = 0; i < n; i++) a[i] = (i64)((u64)mx - cur[i]);
    }
}

static void msort_f64(u64 *dst, u64 *src, i64 n, i64 rev) {
    if (n <= 24) {
        if (dst != src) memcpy(dst, src, (size_t)n * 8);
        for (i64 i = 1; i < n; i++) {
            u64 x = dst[i];
            i64 j = i;
            for (; j > 0 && lt_f64(x, dst[j - 1], rev); j--) dst[j] = dst[j - 1];
            dst[j] = x;
        }
        return;
    }
    i64 m = n >> 1;
    msort_f64(src, dst, m, rev);
    msort_f64(src + m, dst + m, n - m, rev);
    if (!lt_f64(src[m], src[m - 1], rev)) {
        memcpy(dst, src, (size_t)n * 8);
        return;
    }
    i64 i = 0, j = m, k = 0;
    while (i < m && j < n) {
        if (lt_f64(src[j], src[i], rev)) dst[k++] = src[j++];
        else dst[k++] = src[i++];
    }
    if (i < m) memcpy(dst + k, src + i, (size_t)(m - i) * 8);
    else if (j < n) memcpy(dst + k, src + j, (size_t)(n - j) * 8);
}

// Floats are sorted as ints that keep their order. Every NaN and -0.0 has one such int, so with one of them the bits of the
// elements would be lost: then they are sorted as they are. All memory is taken before the first element is changed.
static void sort_float_list(u64 *a, i64 n, i64 rev) {
    if (n <= 24) {
        msort_f64(a, a, n, rev);
        return;
    }
    bool odd = false, sorted = true;
    for (i64 i = 0; i < n; i++) odd |= a[i] == (u64)1 << 63 || a[i] << 1 > (u64)0x7ff << 53;
    for (i64 i = 1; i < n && sorted; i++) sorted = !lt_f64(a[i], a[i - 1], rev);
    if (sorted) return;
    SCRATCH(room, odd ? (u64)n * 8 : int_room(n));
    if (odd) {
        memcpy(room.p, a, (size_t)n * 8);
        msort_f64(a, room.p, n, rev);
        return;
    }
    for (i64 i = 0; i < n; i++) a[i] = (u64)float_order(a[i]);
    sort_int_list((i64 *)a, n, rev, &room);
    for (i64 i = 0; i < n; i++) a[i] = (i64)a[i] < 0 ? (u64)1 << 63 | -a[i] : a[i];
}

static void msort_gen_u64(u64 *dst, u64 *src, i64 n, Desc *d, i64 rev) {
    if (n <= 24) {
        if (dst != src) memcpy(dst, src, (size_t)n * 8);
        for (i64 i = 1; i < n; i++) {
            u64 x = dst[i];
            i64 j = i;
            for (; j > 0 && lt_gen_u64(x, dst[j - 1], d, rev); j--) dst[j] = dst[j - 1];
            dst[j] = x;
        }
        return;
    }
    i64 m = n >> 1;
    msort_gen_u64(src, dst, m, d, rev);
    msort_gen_u64(src + m, dst + m, n - m, d, rev);
    if (!lt_gen_u64(src[m], src[m - 1], d, rev)) {
        memcpy(dst, src, (size_t)n * 8);
        return;
    }
    i64 i = 0, j = m, k = 0;
    while (i < m && j < n) {
        if (lt_gen_u64(src[j], src[i], d, rev)) {
            __asm__ volatile(""); // a jump, not a select: behind it the next two are loaded and compared before this answer is certain
            dst[k++] = src[j++];
        } else {
            dst[k++] = src[i++];
        }
    }
    if (i < m) memcpy(dst + k, src + i, (size_t)(m - i) * 8);
    else if (j < n) memcpy(dst + k, src + j, (size_t)(n - j) * 8);
}

void sortByKeys(List *l, List *keys, Desc *kd, i64 rev); // desc.c
void sortList(List *l, Desc *d, i64 rev) {
    i64 n = l->len;
    if (n < 2) return;
    if (l->esz > 8) {
        flat_sort(l, 0, d, rev);
        return;
    }
    if (l->esz == 1) { // bools: false first
        i64 t = 0;
        const u8 *p = (const u8 *)l->data;
        for (i64 i = 0; i < n; i++) t += p[i] != 0;
        i64 f = n - t;
        memset(l->data, rev ? 1 : 0, rev ? t : f);
        memset((u8 *)l->data + (rev ? t : f), rev ? 0 : 1, rev ? f : t);
        return;
    }
    if (d->kind == K_INT) {
        sort_int_list((i64 *)l->data, n, rev, 0);
        return;
    }
    u64 *a = (u64 *)l->data;
    if (d->kind == K_FLOAT) {
        sort_float_list(a, n, rev);
        return;
    }
    if (n <= 24) {
        msort_gen_u64(a, a, n, d, rev);
        return;
    }
    if (d->kind == K_STR || d->kind == K_TUPLE) {
        sortByKeys(l, l, d, rev); // the elements are their own keys
        return;
    }
    SCRATCH(room, (u64)n * 8);
    u64 *tmp = room.p;
    memcpy(tmp, a, (size_t)n * 8);
    msort_gen_u64(a, tmp, n, d, rev);
    __asm__ volatile("" :: "r"(l));
}

List *sorted(List *l, Desc *d, i64 rev) {
    List *r = list_copy(l);
    sortList(r, d, rev);
    return r;
}

// best returns the first smallest (sign -1) or largest (sign 1) element.
u64 best(List *l, i64 sign, Desc *d) {
    i64 n = l->len;
    if (n == 0) failc("min or max of an empty list");
    if (d->kind == K_INT) {
        const i64 *a = (const i64 *)l->data;
        i64 x = a[0];
        if (sign > 0) {
            for (i64 i = 1; i < n; i++)
                if (a[i] > x) x = a[i];
        } else {
            for (i64 i = 1; i < n; i++)
                if (a[i] < x) x = a[i];
        }
        return (u64)x;
    }
    if (d->kind == K_FLOAT) {
        const f64 *a = (const f64 *)l->data;
        f64 x = a[0];
        for (i64 i = 1; i < n; i++)
            if (cmp_f64(a[i], x) * sign > 0) x = a[i];
        return float_bits(x);
    }
    u64 x = list_get(l, 0);
    for (i64 i = 1; i < n; i++) {
        u64 y = list_get(l, i);
        if (rt_cmp(d, y, x) * sign > 0) x = y;
    }
    return x;
}

u64 bestOr(List *l, i64 sign, Desc *d, u64 def) { return l->len == 0 ? def : best(l, sign, d); }

i64 sumInt(List *l) {
    i64 s = 0;
    for (i64 i = 0; i < l->len; i++) s = iadd(s, ((i64 *)l->data)[i]);
    return s;
}

// sumFloatFrom adds floats as Python's sum does: what each addition loses is collected and added at the end.
f64 sumFloatFrom(List *l, f64 s) {
    f64 lost = 0;
    for (i64 i = 0; i < l->len; i++) {
        f64 x = ((f64 *)l->data)[i], t = s + x;
        if (__builtin_fabs(s) >= __builtin_fabs(x)) lost += (s - t) + x;
        else lost += (x - t) + s;
        s = t;
    }
    if (lost != 0 && lost - lost == 0) s += lost; // not inf, not NaN
    return s;
}

f64 sumFloat(List *l) { return sumFloatFrom(l, 0); }

Big *sumBig(List *l) {
    Big *s = bigOf(0);
    for (i64 i = 0; i < l->len; i++) s = bigAdd(s, ((Big **)l->data)[i]);
    return s;
}

i64 anyOf(List *l) {
    for (i64 i = 0; i < l->len; i++)
        if (list_get(l, i)) return 1;
    return 0;
}

i64 allOf(List *l) {
    for (i64 i = 0; i < l->len; i++)
        if (!list_get(l, i)) return 0;
    return 1;
}

// --- priority queue ---
// Hole sifting produces the exact same heap array as sifting by swaps, which is what version 0.2.6 did.

static inline bool is_t2ii(Desc *d) {
    return d->kind == K_TUPLE && d->n == 2 && d->args[0]->kind == K_INT && d->args[1]->kind == K_INT;
}

static inline void sift_down_i64(i64 *a, i64 n, i64 i, i64 v) {
    i64 full = (n - 1) >> 1;
    while (i < full) {
        i64 k = (i << 1) + 1;
        i64 lc = a[k], rc = a[k + 1];
        bool right = rc < lc;
        i64 c = right ? rc : lc;
        if (c >= v) {
            a[i] = v;
            return;
        }
        a[i] = c;
        i = k + right;
    }
    i64 k = (i << 1) + 1;
    if (k < n) {
        i64 c = a[k];
        if (c < v) {
            a[i] = c;
            i = k;
        }
    }
    a[i] = v;
}

static __attribute__((noinline)) void sift_down_f64(u64 *a, i64 n, i64 i, u64 v) {
    f64 vf = bits_float(v);
    i64 half = n >> 1;
    while (i < half) {
        i64 k = (i << 1) + 1;
        u64 ck = a[k];
        f64 cf = bits_float(ck);
        if (k + 1 < n) {
            u64 rk = a[k + 1];
            f64 rf = bits_float(rk);
            if (cmp_f64(rf, cf) < 0) k++, ck = rk, cf = rf;
        }
        if (cmp_f64(cf, vf) >= 0) break;
        a[i] = ck;
        i = k;
    }
    a[i] = v;
}

#define SIGN64 ((u64)1 << 63)

static inline i128 pack_t2ii(const i64 *p) {
    return (i128)(((u128)(u64)p[0] << 64) | (u128)((u64)p[1] ^ SIGN64));
}

// For a large heap. The pairs are blocks of their own, so each step would wait for the two that it compares: the four of the next
// step are fetched while it still works on these. Below some thousand pairs all of them are near, and it would only cost.
// Not for heapify, which goes through them in the order in which most were made.
static __attribute__((noinline)) void sift_down_t2ii_far(u64 *a, i64 n, i64 i, u64 v) {
    i128 vv = pack_t2ii((const i64 *)v);
    i64 full = (n - 1) >> 1;
    while (i < full) {
        i64 k = (i << 1) + 1;
        u64 c = a[k], rk = a[k + 1];
        i64 g = (k << 1) + 1; // the pairs that the next step compares: they are blocks of their own, so each one is a wait
        if (g >= 256 && g + 3 < n) {
            __builtin_prefetch((void *)a[g]), __builtin_prefetch((void *)a[g + 1]);
            __builtin_prefetch((void *)a[g + 2]), __builtin_prefetch((void *)a[g + 3]);
        }
        i128 cv = pack_t2ii((const i64 *)c);
        i128 rv = pack_t2ii((const i64 *)rk);
        bool right = rv < cv;
        cv = right ? rv : cv, c = right ? rk : c, k += right;
        if (cv >= vv) {
            a[i] = v;
            return;
        }
        a[i] = c;
        i = k;
    }
    i64 k = (i << 1) + 1;
    if (k < n) {
        u64 lk = a[k];
        if (pack_t2ii((const i64 *)lk) < vv) {
            a[i] = lk;
            i = k;
        }
    }
    a[i] = v;
}

static inline void sift_down_t2ii(u64 *a, i64 n, i64 i, u64 v) {
    i128 vv = pack_t2ii((const i64 *)v);
    i64 full = (n - 1) >> 1;
    while (i < full) {
        i64 k = (i << 1) + 1;
        u64 lk = a[k], rk = a[k + 1];
        i128 kv = pack_t2ii((const i64 *)lk);
        i128 rv = pack_t2ii((const i64 *)rk);
        bool right = rv < kv;
        i128 cv = right ? rv : kv;
        if (cv >= vv) {
            a[i] = v;
            return;
        }
        a[i] = right ? rk : lk;
        i = k + right;
    }
    i64 k = (i << 1) + 1;
    if (k < n) {
        u64 lk = a[k];
        if (pack_t2ii((const i64 *)lk) < vv) {
            a[i] = lk;
            i = k;
        }
    }
    a[i] = v;
}

static __attribute__((noinline)) void sift_down_t_int0(u64 *a, i64 n, i64 i, u64 v, Desc *d) {
    i64 v0 = *(const i64 *)v;
    i64 half = n >> 1;
    while (i < half) {
        i64 k = (i << 1) + 1;
        u64 lk = a[k];
        i64 k0 = *(const i64 *)lk;
        if (k + 1 < n) {
            u64 rk = a[k + 1];
            i64 r0 = *(const i64 *)rk;
            if (r0 < k0 || (r0 == k0 && rt_cmp(d, rk, lk) < 0)) k++, lk = rk, k0 = r0;
        }
        if (k0 > v0 || (k0 == v0 && rt_cmp(d, lk, v) >= 0)) break;
        a[i] = lk;
        i = k;
    }
    a[i] = v;
}

static __attribute__((noinline)) void sift_down_u64(u64 *a, i64 n, i64 i, u64 v, Desc *d) {
    i64 half = n >> 1;
    while (i < half) {
        i64 k = (i << 1) + 1;
        u64 lk = a[k];
        if (k + 1 < n) {
            u64 rk = a[k + 1];
            if (rt_cmp(d, rk, lk) < 0) k++, lk = rk;
        }
        if (rt_cmp(d, lk, v) >= 0) break;
        a[i] = lk;
        i = k;
    }
    a[i] = v;
}

static __attribute__((noinline)) void sift_down_u8(u8 *a, i64 n, i64 i, u8 v) {
    i64 half = n >> 1;
    while (i < half) {
        i64 k = (i << 1) + 1;
        u8 c = a[k];
        if (k + 1 < n && a[k + 1] < c) c = a[++k];
        if (c >= v) break;
        a[i] = c;
        i = k;
    }
    a[i] = v;
}

static __attribute__((noinline)) void heappush_slow(List *h, i64 i, u64 x, Desc *d) {
    if (h->esz == 8) {
        u64 *a = (u64 *)h->data;
        if (d->kind == K_FLOAT) {
            f64 xf = bits_float(x);
            while (i > 0) {
                i64 p = (i - 1) >> 1;
                u64 pv = a[p];
                if (cmp_f64(xf, bits_float(pv)) >= 0) break;
                a[i] = pv;
                i = p;
            }
            a[i] = x;
            return;
        }
        if (d->kind == K_TUPLE && d->n >= 1 && d->args[0]->kind == K_INT) {
            i64 x0 = *(const i64 *)x;
            while (i > 0) {
                i64 p = (i - 1) >> 1;
                u64 pv = a[p];
                i64 p0 = *(const i64 *)pv;
                if (x0 > p0 || (x0 == p0 && rt_cmp(d, x, pv) >= 0)) break;
                a[i] = pv;
                i = p;
            }
            a[i] = x;
            return;
        }
        while (i > 0) {
            i64 p = (i - 1) >> 1;
            u64 pv = a[p];
            if (rt_cmp(d, x, pv) >= 0) break;
            a[i] = pv;
            i = p;
        }
        a[i] = x;
        return;
    }
    u8 *a = (u8 *)h->data;
    u8 xv = (u8)x;
    while (i > 0) {
        i64 p = (i - 1) >> 1;
        u8 pv = a[p];
        if (xv >= pv) break;
        a[i] = pv;
        i = p;
    }
    a[i] = xv;
}

void heappush(List *h, u64 x, Desc *d);

static __attribute__((noinline)) void heappush_grow(List *h, u64 x, Desc *d) {
    grow(h, h->len + 1);
    heappush(h, x, d);
}

void heappush(List *h, u64 x, Desc *d) {
    i64 i = h->len;
    if (__builtin_expect(i == LONE(h->cap), 0)) {
        heappush_grow(h, x, d);
        return;
    }
    h->len = i + 1;
    if (__builtin_expect(h->esz == 8, 1)) {
        u64 *a = (u64 *)h->data;
        if (is_t2ii(d)) {
            i128 xv = pack_t2ii((const i64 *)x);
            while (i > 0) {
                i64 p = (i - 1) >> 1;
                u64 pv = a[p];
                if (xv >= pack_t2ii((const i64 *)pv)) break;
                a[i] = pv;
                i = p;
            }
            a[i] = x;
            return;
        }
        if (d->kind == K_INT) {
            i64 *ai = (i64 *)a;
            i64 xv = (i64)x;
            while (i > 0) {
                i64 p = (i - 1) >> 1;
                i64 pv = ai[p];
                if (xv >= pv) break;
                ai[i] = pv;
                i = p;
            }
            ai[i] = xv;
            return;
        }
    }
    heappush_slow(h, i, x, d);
}

static __attribute__((noinline)) u64 heappop_slow(List *h, i64 n, Desc *d) {
    if (h->esz == 8) {
        u64 *a = (u64 *)h->data;
        u64 x = a[0], last = a[n];
        a[n] = 0;
        if (n > 0) {
            if (d->kind == K_FLOAT) sift_down_f64(a, n, 0, last);
            else if (d->kind == K_TUPLE && d->n >= 1 && d->args[0]->kind == K_INT) sift_down_t_int0(a, n, 0, last, d);
            else sift_down_u64(a, n, 0, last, d);
        }
        return x;
    }
    u8 *a = (u8 *)h->data;
    u8 x = a[0], last = a[n];
    a[n] = 0;
    if (n > 0) sift_down_u8(a, n, 0, last);
    return x;
}

u64 heappop(List *h, Desc *d) {
    i64 n = h->len;
    if (__builtin_expect(n == 0, 0)) failc("heappop from an empty list");
    n--;
    h->len = n;
    if (__builtin_expect(h->esz == 8, 1)) {
        if (is_t2ii(d)) {
            u64 *a = (u64 *)h->data;
            u64 x = a[0], last = a[n];
            a[n] = 0;
            if (n > 8192) sift_down_t2ii_far(a, n, 0, last);
            else if (n > 0) sift_down_t2ii(a, n, 0, last);
            return x;
        }
        if (d->kind == K_INT) {
            i64 *a = (i64 *)h->data;
            i64 x = a[0], last = a[n];
            a[n] = 0;
            if (n > 0) sift_down_i64(a, n, 0, last);
            return (u64)x;
        }
    }
    return heappop_slow(h, n, d);
}

void heapify(List *h, Desc *d) {
    i64 n = h->len;
    if (n < 2) return;
    if (h->esz > 8) {
        flat_heapify(h, d);
        return;
    }
    if (h->esz == 8) {
        u64 *a = (u64 *)h->data;
        if (is_t2ii(d)) {
            for (i64 i = (n >> 1) - 1; i >= 0; i--) sift_down_t2ii(a, n, i, a[i]);
        } else if (d->kind == K_INT) {
            i64 *ai = (i64 *)a;
            for (i64 i = (n >> 1) - 1; i >= 0; i--) sift_down_i64(ai, n, i, ai[i]);
        } else if (d->kind == K_FLOAT) {
            for (i64 i = (n >> 1) - 1; i >= 0; i--) sift_down_f64(a, n, i, a[i]);
        } else if (d->kind == K_TUPLE && d->n >= 1 && d->args[0]->kind == K_INT) {
            for (i64 i = (n >> 1) - 1; i >= 0; i--) sift_down_t_int0(a, n, i, a[i], d);
        } else {
            for (i64 i = (n >> 1) - 1; i >= 0; i--) sift_down_u64(a, n, i, a[i], d);
        }
        return;
    }
    u8 *a = (u8 *)h->data;
    for (i64 i = (n >> 1) - 1; i >= 0; i--) sift_down_u8(a, n, i, a[i]);
}

void splitCheck(i64 have, i64 want) {
    if (have != want) failf("expected %d values, got %d", want, have);
}

_Noreturn void rt_bad_index(List *l, i64 i) { badIndex(i, l->len); }

i64 idiv(i64 a, i64 b);
i64 imod(i64 a, i64 b);

u64 *iDivMod(i64 a, i64 b) { // divmod: a tuple
    u64 *t = tuple(2, ATOMIC);
    t[0] = (u64)idiv(a, b), t[1] = (u64)imod(a, b);
    return t;
}

u64 *bigDivMod(Big *a, Big *b) {
    u64 *t = tuple(2, SCAN);
    t[0] = (u64)bigDiv(a, b), t[1] = (u64)bigMod(a, b);
    return t;
}
