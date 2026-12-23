// Lists whose elements (pairs, structs, heads of lists) lie side by side in the block of the list: selfgen/flat.zepto decides which
// ones. esz is more than 8 then, and a value that means an element is the address of its words, as for a block of its own
// (list_get of desc.h). An element that is taken out is copied to `to`, an array in the frame of the caller.
#include "desc.h"

#define MOST 4 // words of an element: flat_most
typedef struct Side { u64 w[MOST]; } Side;

List *list_for(u64 n, i64 esz, int kind, u64 first);
void sortList(List *l, Desc *d, i64 rev);
void sortByKeys(List *l, List *keys, Desc *kd, i64 rev);

static inline u64 *at(List *l, i64 i) { return (u64 *)((u8 *)l->data + i * l->esz); }
static inline void put(u64 *to, const u64 *from, i64 esz) { // the elements are short, and their size is no constant here
    to[0] = from[0], to[1] = from[1];
    if (esz > 16) to[2] = from[2];
    if (esz > 24) to[3] = from[3];
}
static inline void wipe(u64 *p, i64 esz) { // so that the list keeps nothing alive
    p[0] = p[1] = 0;
    if (esz > 16) p[2] = 0;
    if (esz > 24) p[3] = 0;
}

// Names of their own, so that escape.zepto gives these lists no place in a frame.
List *flat_new(i64 len, i64 esz, int kind) { return list_new(len, esz, kind); }
List *flat_for(u64 n, i64 esz, int kind, u64 first) { return list_for(n, esz, kind, first); }

// The room is 128 bytes at first, and then twice as many each time: as many elements as fill the block. (Eight elements of 24 bytes, 16, 32
// and so on would leave a quarter of the larger blocks unused, and share the blocks of 192 bytes with structs, which then lie apart.)
__attribute__((noinline)) void flat_room_grow(List *l) {
    u64 esz = l->esz, size = 2 * l->cap * esz;
    if (size <= 128) size = 128;
    else if (size <= 8192) size = (u64)2 << (63 - __builtin_clzll(size - 1));
    void *d = rt_alloc(size / esz * esz, l->kind);
    if (l->len > 0) memcpy(d, l->data, l->len * esz);
    if (l->cap) rt_free(l->data, l->cap * esz);
    l->data = d, l->cap = size / esz;
}

// flat_room makes the list longer by one element and says where its words go. Nothing may be allocated before they are there.
#ifdef __clang__
__attribute__((always_inline))
#endif
void *flat_room(List *l, i64 esz) {
    i64 len = l->len;
    if (__builtin_expect(len == LONE(l->cap), 0)) flat_room_grow(l);
    l->len = len + 1;
    return (u8 *)l->data + len * esz;
}

void flat_pop(List *l, u64 *to, i64 esz) {
    i64 n = l->len - 1;
    if (__builtin_expect(n < 0, 0)) failc("pop from an empty list");
    u64 *p = (u64 *)((u8 *)l->data + n * esz);
    put(to, p, esz), wipe(p, esz);
    l->len = n;
}

void flat_popFront(List *l, u64 *to) {
    i64 n = l->len - 1, esz = l->esz;
    if (__builtin_expect(n < 0, 0)) failc("pop from an empty list");
    u64 *p = l->data;
    put(to, p, esz), wipe(p, esz);
    l->data = (u8 *)p + esz, l->len = n, l->cap--;
}

void flat_delete(List *l, i64 i) {
    i64 esz = l->esz, n = l->len - 1;
    memmove(at(l, i), at(l, i + 1), (size_t)((n - i) * esz));
    wipe(at(l, n), esz);
    l->len = n;
}

void flat_popAt(List *l, i64 i, u64 *to) {
    if (i < 0 || i >= l->len) failf("pop position %d out of range for a list of %d", i, l->len);
    put(to, at(l, i), l->esz);
    flat_delete(l, i);
}

void flat_insert(List *l, i64 i, const u64 *v) { // v may be an element of the list itself
    Side x;
    i64 esz = l->esz;
    put(x.w, v, esz);
    if (i < 0) {
        i += l->len;
        if (i < 0) i = 0;
    }
    if (i > l->len) i = l->len;
    if (l->len == l->cap) flat_room_grow(l);
    memmove(at(l, i + 1), at(l, i), (size_t)((l->len - i) * esz));
    l->len++;
    put(at(l, i), x.w, esz);
}

void flat_reverse(List *l) {
    i64 esz = l->esz;
    for (i64 i = 0, j = l->len - 1; i < j; i++, j--) {
        Side x;
        put(x.w, at(l, i), esz), put(at(l, i), at(l, j), esz), put(at(l, j), x.w, esz);
    }
}

// The index of the struct x: structs are compared by where they lie.
i64 flat_place(List *l, u64 x) {
    u64 off = x - (u64)l->data;
    return off < (u64)(l->len * l->esz) ? (i64)(off / (u64)l->esz) : -1;
}

// flat_sort sorts the addresses of the elements, with the sorts of list.c and desc.c, then the elements. keys: null, or the list of the
// keys, whose elements may lie side by side, too, or alone.
void flat_sort(List *l, List *keys, Desc *d, i64 rev) {
    i64 n = l->len;
    if (keys && n != keys->len) failc("the list was changed while the keys to sort it were calculated");
    if (n < 2) return;
    bool both = l->esz > 8 && keys && keys->esz > 8;
    SCRATCH(room, (u64)n * (both ? 16 : 8));
    u64 *a = room.p, *b = both ? a + n : a;
    List order = *l, by = {0};
    if (l->esz > 8) {
        for (i64 i = 0; i < n; i++) a[i] = (u64)at(l, i);
        order.data = a, order.esz = 8, order.cap = 0;
    }
    if (keys && keys->esz > 8) {
        for (i64 i = 0; i < n; i++) b[i] = (u64)at(keys, i);
        by = *keys, by.data = b, by.esz = 8, by.cap = 0; // cap 0: sortByKeys does not give it back
    }
    if (!keys) sortList(&order, d, rev);
    else sortByKeys(&order, by.data ? &by : keys, d, rev);
    if (l->esz > 8) {
        i64 esz = l->esz, i = 0;
        while (i < n && a[i] == (u64)at(l, i)) i++;
        if (i < n) {
            SCRATCH(sorted, (u64)(n * esz));
            u8 *p = sorted.p;
            for (i64 j = 0; j < n; j++, p += esz) put((u64 *)p, (const u64 *)a[j], esz);
            memcpy(l->data, sorted.p, (size_t)(n * esz));
        }
    }
    __asm__ volatile("" :: "r"(l), "r"(keys)); // the scratch blocks are not looked into by the collector
    if (by.data && keys->cap) {
        rt_free(keys->data, (u64)keys->cap * (u64)keys->esz);
        keys->data = 0, keys->len = keys->cap = 0;
    }
}

// --- heaps: the same order of the elements as with those of list.c ---

typedef struct Pair { i64 a, b; } Pair;
static inline i128 pair_order(Pair p) { return (i128)(((u128)(u64)p.a << 64) | (u128)((u64)p.b ^ (u64)1 << 63)); }

void flat_heappush2(List *h, i64 a, i64 b) { // two ints
    if (__builtin_expect(h->len == LONE(h->cap), 0)) flat_room_grow(h);
    i64 i = h->len++;
    Pair *d = h->data, x = {a, b};
    i128 v = pair_order(x);
    while (i > 0) {
        i64 p = (i - 1) >> 1;
        if (v >= pair_order(d[p])) break;
        d[i] = d[p];
        i = p;
    }
    d[i] = x;
}

static inline void down2(Pair *d, i64 n, i64 i, Pair x) {
    i128 v = pair_order(x);
    i64 full = (n - 1) >> 1;
    while (i < full) {
        i64 k = (i << 1) + 1;
        i128 c = pair_order(d[k]), r = pair_order(d[k + 1]);
        bool right = r < c;
        c = right ? r : c, k += right;
        if (c >= v) {
            d[i] = x;
            return;
        }
        d[i] = d[k];
        i = k;
    }
    i64 k = (i << 1) + 1;
    if (k < n && pair_order(d[k]) < v) d[i] = d[k], i = k;
    d[i] = x;
}

void flat_heappop2(List *h, Pair *to) {
    i64 n = h->len;
    if (__builtin_expect(n == 0, 0)) failc("heappop from an empty list");
    h->len = --n;
    Pair *d = h->data, last = d[n];
    *to = d[0];
    if (n > 0) down2(d, n, 0, last);
}

static bool two_ints(Desc *d) { return d->kind == K_TUPLE && d->n == 2 && d->args[0]->kind == K_INT && d->args[1]->kind == K_INT; }

void flat_heappush(List *h, const u64 *v, Desc *d) {
    Side x;
    i64 esz = h->esz;
    put(x.w, v, esz);
    if (h->len == h->cap) flat_room_grow(h);
    i64 i = h->len++;
    while (i > 0) {
        i64 p = (i - 1) >> 1;
        if (rt_cmp(d, (u64)x.w, (u64)at(h, p)) >= 0) break;
        put(at(h, i), at(h, p), esz);
        i = p;
    }
    put(at(h, i), x.w, esz);
}

static void down(List *h, i64 n, i64 i, const u64 *x, Desc *d) {
    i64 esz = h->esz, half = n >> 1;
    while (i < half) {
        i64 k = (i << 1) + 1;
        if (k + 1 < n && rt_cmp(d, (u64)at(h, k + 1), (u64)at(h, k)) < 0) k++;
        if (rt_cmp(d, (u64)at(h, k), (u64)x) >= 0) break;
        put(at(h, i), at(h, k), esz);
        i = k;
    }
    put(at(h, i), x, esz);
}

void flat_heappop(List *h, Desc *d, u64 *to) {
    i64 n = h->len, esz = h->esz;
    if (__builtin_expect(n == 0, 0)) failc("heappop from an empty list");
    h->len = --n;
    Side last;
    put(last.w, at(h, n), esz), put(to, at(h, 0), esz), wipe(at(h, n), esz);
    if (n > 0) down(h, n, 0, last.w, d);
}

void flat_heapify(List *h, Desc *d) {
    i64 n = h->len;
    bool two = two_ints(d);
    for (i64 i = (n >> 1) - 1; i >= 0; i--) {
        Side x;
        put(x.w, at(h, i), h->esz);
        if (two) down2(h->data, n, i, *(Pair *)x.w);
        else down(h, n, i, x.w, d);
    }
}

// --- for tests (ZEPTO_FLAT=check) ---

void flat_is(List *l, i64 esz) {
    if (l->esz != esz) failf("internal error: a list with elements of %d bytes, not %d", l->esz, esz);
}

// flat_spoil moves the elements to a new block and fills the old one with what no element is.
void flat_spoil(List *l, i64 esz) {
    flat_is(l, esz);
    if (!l->cap) return;
    u8 *old = l->data, *d = rt_alloc((u64)(l->cap * esz), l->kind);
    memcpy(d, old, (size_t)(l->len * esz));
    memset(old, 0x5b, (size_t)(l->cap * esz));
    l->data = d;
}
