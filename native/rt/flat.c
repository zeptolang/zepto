// Lists whose elements (pairs, structs, heads of lists) lie side by side in the block of the list: compiler/ir/flat.zepto decides which
// ones. esz is more than 8 then, and a value that means an element is the address of its words, as for a block of its own
// (list_get of desc.h). The functions that take an element out say where its words still are, in the room of the list; the caller reads
// them at once, before anything else is allocated, and wipes the addresses among them, so that the list keeps nothing alive.
#include "desc.h"
#include "escape.h"

#ifndef __clang__ // gcc does not see that a size says both times which words of a Side are there (flat_heappop)
#pragma GCC diagnostic ignored "-Wmaybe-uninitialized"
#endif
#define MOST 4 // words of an element: flat_most
#define FEW 32 // so many elements are sorted without a block of the heap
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

// Names of their own, for escape.zepto. A list that does not leave its function lies in the frame (escape.c), and as many elements as
// fit into its place.
List *flat_new(i64 len, i64 esz, int kind) { return list_new(len, esz, kind); }
List *flat_for(u64 n, i64 esz, int kind, u64 first) { return list_for(n, esz, kind, first); }
List *list_new_far(List *l, i64 len, i64 esz, int kind);

_Static_assert(sizeof(FlatPlace) == 20 * 8, "ESC_WORDS of compiler/ir/escape.zepto");
static inline void framed_list(FlatPlace *to, i64 len, i64 esz, int kind) {
    to->l.len = len, to->l.esz = (int)esz, to->l.kind = kind, to->l.data = to->words;
    to->l.cap = esz == 16 ? 8 : esz == 24 ? 5 : 4;
    __builtin_memset(to->words, 0, sizeof to->words); // all of them: the collector would keep alive what earlier calls have left
}
List *flat_new_at(FlatPlace *to, i64 len, i64 esz, int kind) {
    if (__builtin_expect(len * esz > (i64)sizeof to->words, 0)) return list_new_far(&to->l, len, esz, kind);
    framed_list(to, len, esz, kind);
    return &to->l;
}
List *flat_for_at(FlatPlace *to, u64 n, i64 esz, int kind, u64 first) {
    u64 len = n < first ? n : first;
    if (__builtin_expect(len * (u64)esz > sizeof to->words, 0)) {
        to->l.esz = (int)esz, to->l.kind = kind, to->l.data = to->words;
        to->l.len = to->l.cap = 0; // rt_alloc can fail or collect
        list_first_room(&to->l, n, first);
    } else framed_list(to, (i64)len, esz, kind);
    return &to->l;
}

// The room is 64 bytes at first, 96 for elements of 24 and 32, and then a power of two: as many elements as fill the block. (Eight elements of
// 24 bytes, 16, 32 and so on would leave a quarter of the larger blocks unused, and share the blocks of 192 bytes with structs, which then
// lie apart.) Most lists of many are short: with 128 bytes at first, 400,000 lists with one to three pairs took a fifth more memory than
// with blocks.

// moved_on: may pop(0) have moved the data on from the beginning of their block? A block of 64, 128, 256 ... 8192 bytes
// begins at a multiple of its size, and one of 96 so far behind the beginning of its page, so most often the address says no. (It may say
// no for a rest that is half of its block, too: then the block is left to the collector.)
static inline bool moved_on(List *l) {
    u64 size = (u64)(l->cap * l->esz);
    if (size == 96) return (u32)((u64)l->data & 16383) % 96 != 0;
    if (size < 64) return true; // hardly ever a whole block, and most often what a queue has left of a large one
    return size > 8192 || ((u64)l->data & (((u64)2 << (63 - __builtin_clzll(size - 1))) - 1)) != 0;
}

// flat_leave gives back the block of a list whose elements have moved, or are not needed any more.
void flat_leave(List *l) {
    if (l->cap == 0) return;
    if (in_place(l)) {
        place_left(l);
        return;
    }
    u8 *start = moved_on(l) ? rt_begins(l->data) : l->data;
    rt_free(start, (u64)(l->cap * l->esz) + ((u8 *)l->data - start));
}

// pop(0) leaves room in front of the elements. A queue would otherwise move to a new block again and again, twice as large as what is in it:
// once half of its block is free, the elements go back to the beginning. (Each of them moves at most once for each element that was taken out.)
__attribute__((noinline)) void flat_room_grow(List *l) {
    u64 esz = l->esz, size = 2 * l->cap * esz, full = l->len * esz, had = l->cap * esz;
    u8 *from = l->data, *start = from;
    if (had) start = in_place(l) && in_stack(l) ? (u8 *)(l + 1) // (behind the last list of a page the data of any other one may begin)
                   : moved_on(l)                ? rt_begins(from)
                                                : from;
    u64 front = from - start;
    if (front >= full && front > 0) {
        memcpy(start, from, full);
        if (l->kind == SCAN) memset(from, 0, full); // so that the list keeps nothing alive
        l->data = start, l->cap += front / esz;
        return;
    }
    if (size <= (esz == 16 ? 64 : 96)) size = esz == 16 ? 64 : 96;
    else if (size <= 8192) size = (u64)2 << (63 - __builtin_clzll(size - 1));
    size = size / esz * esz;
    bool pages = had > 8192 && front == 0;
    if (pages && rt_extend(from, had, size)) {
        l->cap = size / esz;
        return;
    }
    void *d = rt_alloc(size, l->kind);
    if (pages) rt_carry(d, from, full, had);
    else {
        if (full > 0) memcpy(d, from, full);
        if (had && !in_place(l)) rt_free(start, had + front);
        else flat_leave(l);
    }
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

u64 *flat_pop(List *l, i64 esz) {
    i64 n = l->len - 1;
    if (__builtin_expect(n < 0, 0)) failc("pop from an empty list");
    l->len = n;
    return (u64 *)((u8 *)l->data + n * esz);
}

u64 *flat_popFront(List *l, i64 esz) {
    i64 n = l->len - 1;
    u64 *p = LONE(l->data);
    if (__builtin_expect(n <= 0, 0)) {
        if (n < 0) failc("pop from an empty list");
        l->len = 0; // the last one stays where it is: without any room the list would not know its block any more
        return p;
    }
    LONE(l->data) = (u8 *)p + esz;
    LONE(l->len) = n;
    LONE(l->cap)--;
    return p;
}

u64 *flat_popAt(List *l, i64 i) { // the element goes behind the last one
    if (i < 0 || i >= l->len) failf("pop position %d out of range for a list of %d", i, l->len);
    i64 esz = l->esz, n = l->len - 1;
    Side x;
    put(x.w, at(l, i), esz);
    memmove(at(l, i), at(l, i + 1), (size_t)((n - i) * esz));
    put(at(l, n), x.w, esz);
    l->len = n;
    return at(l, n);
}

void flat_delete(List *l, i64 i) { wipe(flat_popAt(l, i), l->esz); }

void flat_insert(List *l, i64 i, u64 a, u64 b, u64 c, u64 d) { // the words of the element; zero where it has none
    Side x = {{a, b, c, d}};
    i64 esz = l->esz;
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
// keys, whose elements may lie side by side, too, or alone. a and b have room for the addresses of both.
static void sort_places(List *l, List *keys, Desc *d, i64 rev, u64 *a, u64 *b) {
    i64 n = l->len, esz = l->esz, i = 0;
    List order = *l, by = {0};
    if (esz > 8) {
        for (i64 j = 0; j < n; j++) a[j] = (u64)at(l, j);
        order.data = a, order.esz = 8, order.cap = 0;
    }
    if (keys && keys->esz > 8) {
        for (i64 j = 0; j < n; j++) b[j] = (u64)at(keys, j);
        by = *keys, by.data = b, by.esz = 8, by.cap = 0; // cap 0: sortByKeys does not give it back
    }
    if (!keys) sortList(&order, d, rev);
    else sortByKeys(&order, by.data ? &by : keys, d, rev);
    if (esz <= 8) return;
    while (i < n && a[i] == (u64)at(l, i)) i++;
    if (i == n) return;
    if (n <= FEW) {
        u64 few[FEW * MOST], *p = few;
        for (i64 j = i; j < n; j++, p += esz / 8) put(p, (const u64 *)a[j], esz);
        p = few;
        for (i64 j = i; j < n; j++, p += esz / 8) put(at(l, j), p, esz);
        return;
    }
    u8 *to = rt_alloc((u64)(n * esz), l->kind), *p = to;
    for (i64 j = 0; j < n; j++, p += esz) put((u64 *)p, (const u64 *)a[j], esz);
    flat_leave(l);
    l->data = to, l->cap = n;
}

void flat_sort(List *l, List *keys, Desc *d, i64 rev) {
    i64 n = l->len;
    if (keys && n != keys->len) failc("the list was changed while the keys to sort it were calculated");
    if (n < 2) return;
    if (n <= FEW) {
        u64 a[2 * FEW];
        sort_places(l, keys, d, rev, a, a + n);
    } else {
        SCRATCH(room, (u64)n * (l->esz > 8 && keys && keys->esz > 8 ? 16 : 8));
        sort_places(l, keys, d, rev, room.p, (u64 *)room.p + (l->esz > 8 ? n : 0));
    }
    __asm__ volatile("" :: "r"(l), "r"(keys)); // the scratch blocks are not looked into by the collector
    if (keys && keys->esz > 8 && keys->cap) {
        flat_leave(keys);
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

Pair *flat_heappop2(List *h) { // the first element goes behind the last one
    i64 n = h->len;
    if (__builtin_expect(n == 0, 0)) failc("heappop from an empty list");
    h->len = --n;
    Pair *d = h->data, last = d[n], x = d[0];
    if (n > 0) down2(d, n, 0, last);
    d[n] = x;
    return d + n;
}

static bool two_ints(Desc *d) { return d->kind == K_TUPLE && d->n == 2 && d->args[0]->kind == K_INT && d->args[1]->kind == K_INT; }
static bool int_first(Desc *d) { return d->kind == K_TUPLE && d->args[0]->kind == K_INT; }

// Is x before y? x0 and y0 are their first words. If these are numbers, they decide most often; they stay in registers for the next step.
#define BEFORE(x, x0, y, y0) (ints ? (x0) < (y0) || ((x0) == (y0) && rt_cmp(d, (u64)(x), (u64)(y)) < 0) : rt_cmp(d, (u64)(x), (u64)(y)) < 0)

static inline void up(u8 *a, i64 i, const Side x, Desc *d, bool ints, i64 esz) {
    i64 x0 = (i64)x.w[0];
    while (i > 0) {
        i64 p = (i - 1) >> 1;
        u64 *q = (u64 *)(a + p * esz);
        i64 q0 = (i64)q[0];
        if (!BEFORE(x.w, x0, q, q0)) break;
        put((u64 *)(a + i * esz), q, esz);
        i = p;
    }
    put((u64 *)(a + i * esz), x.w, esz);
}

static inline void down(u8 *a, i64 n, i64 i, const Side x, Desc *d, bool ints, i64 esz) {
    i64 half = n >> 1, x0 = (i64)x.w[0];
    while (i < half) {
        i64 k = (i << 1) + 1;
        u64 *q = (u64 *)(a + k * esz);
        i64 q0 = (i64)q[0];
        if (k + 1 < n) {
            u64 *r = (u64 *)((u8 *)q + esz);
            i64 r0 = (i64)r[0];
            if (BEFORE(r, r0, q, q0)) k++, q = r, q0 = r0;
        }
        if (!BEFORE(q, q0, x.w, x0)) break;
        put((u64 *)(a + i * esz), q, esz);
        i = k;
    }
    put((u64 *)(a + i * esz), x.w, esz);
}

// one loop for each size of the elements
#define SIZES(f, ...) (esz == 16 ? f(__VA_ARGS__, 16) : esz == 24 ? f(__VA_ARGS__, 24) : f(__VA_ARGS__, 32))
static void sift_up(u8 *a, i64 i, const Side *x, Desc *d, i64 esz) {
    if (int_first(d)) SIZES(up, a, i, *x, d, true);
    else SIZES(up, a, i, *x, d, false);
}
static void sift_down(u8 *a, i64 n, i64 i, const Side *x, Desc *d, i64 esz) {
    if (int_first(d)) SIZES(down, a, n, i, *x, d, true);
    else SIZES(down, a, n, i, *x, d, false);
}

void flat_heappush(List *h, Desc *d, u64 a, u64 b, u64 c, u64 e) { // the words of the element, as for flat_insert
    Side x = {{a, b, c, e}};
    if (__builtin_expect(h->len == LONE(h->cap), 0)) flat_room_grow(h);
    sift_up(h->data, h->len++, &x, d, h->esz);
}

u64 *flat_heappop(List *h, Desc *d) { // as flat_heappop2
    i64 n = h->len, esz = h->esz;
    if (__builtin_expect(n == 0, 0)) failc("heappop from an empty list");
    h->len = --n;
    Side x, last;
    put(x.w, at(h, 0), esz), put(last.w, at(h, n), esz);
    if (n > 0) sift_down(h->data, n, 0, &last, d, esz);
    put(at(h, n), x.w, esz);
    return at(h, n);
}

void flat_heapify(List *h, Desc *d) {
    i64 n = h->len;
    bool two = two_ints(d);
    for (i64 i = (n >> 1) - 1; i >= 0; i--) {
        Side x;
        put(x.w, at(h, i), h->esz);
        if (two) down2(h->data, n, i, *(Pair *)x.w);
        else sift_down(h->data, n, i, &x, d, h->esz);
    }
}

// min and max: the address of an element of the list, which may lie in a frame. (best gives an element that lies alone.)
u64 best(List *l, i64 sign, Desc *d);
u64 flat_best(List *l, i64 sign, Desc *d) { return best(l, sign, d); }
u64 flat_bestOr(List *l, i64 sign, Desc *d, u64 def) { return l->len == 0 ? def : best(l, sign, d); }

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
