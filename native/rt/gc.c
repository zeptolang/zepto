// Memory: a mark-and-sweep collector for ordinary programs.
//
// Blocks of up to 8 KB come from 16 KB pages that hold one size each; larger blocks take whole pages.
// Nothing is moved. The collector is conservative: every word of the stack, of the saved registers,
// of the global variables and of every SCAN block that looks like an address inside a block keeps
// that block alive, so compiled code needs no bookkeeping at all. ATOMIC blocks (text, numbers) are
// not read. A collection runs when as much has been allocated as was alive after the last one (at
// least 16 MB), so its cost is proportional to the allocation it follows.
//
// ZEPTO_GC_STATS=1 prints the totals to stderr when the program ends (tests/native/leak.sh).
#include "rt.h"
#include "sys.h"

#define PAGE 16384ull
#define PAGE_SHIFT 14
#define ARENA_PAGES 256
#define ARENA_BYTES (ARENA_PAGES * PAGE)
#define HEAD_PAGES 3 // the arena's own table lives in its first pages
#define MAX_ARENAS 8192
#define NCLS 15
#define MAX_SMALL 8192
#define MIN_HEAP (16ull << 20)
#define SLOT_SHIFT 21 // 2 MB slots relative to heap_lo; every arena is > 2 MB so at most 2 overlap any slot
#define SLOT_N 8192   // covers 16 GB of virtual address span in O(1)
#define SCAN_CHUNK_WORDS 512ull

enum { P_FREE, P_SMALL, P_LARGE, P_CONT, P_HEAD };

typedef struct Arena {
    u8 *base;
    u64 npages;
    struct Arena *prev; // previous arena in sorted arenas[] during mark phase
    u64 dirty[ARENA_PAGES / 64]; // pages freed by sweep that must be zeroed before reuse
    u16 free_pages;
    u16 first_free;
    u8 used;
    // Packed page descriptor for O(1) mark dispatch:
    //   0: P_FREE / P_HEAD, 1: P_CONT, 2: P_LARGE(SCAN), 3: P_LARGE(ATOMIC),
    //   8..27: P_SMALL power-of-2 size (sh = info >> 1 in 4..13, atomic = info & 1),
    //   32..41: P_SMALL non-power-of-2 size (idx = (info - 32) >> 1 in 0..4, atomic = info & 1).
    __attribute__((aligned(128))) u8 pinfo[ARENA_PAGES];
    u8 state[ARENA_PAGES];
    u8 cls[ARENA_PAGES];
    u8 atomic[ARENA_PAGES];
    u16 back[ARENA_PAGES];  // P_CONT: pages back to the first page of the block
    u64 lsize[ARENA_PAGES]; // P_LARGE: bytes
    __attribute__((aligned(128))) u64 mark[ARENA_PAGES][16];
} Arena;

_Static_assert(sizeof(Arena) <= HEAD_PAGES * PAGE - 8, "Arena exceeds HEAD_PAGES");

static const u16 class_size[NCLS] = {16, 32, 48, 64, 96, 128, 192, 256, 384, 512, 768, 1024, 2048, 4096, 8192};
static const u16 class_cnt[NCLS] = {1024, 512, 341, 256, 170, 128, 85, 64, 42, 32, 21, 16, 8, 4, 2};
static const u8 class_words[NCLS] = {16, 8, 6, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1};
static const u8 class_pinfo[NCLS] = {8, 10, 32, 12, 34, 14, 36, 16, 38, 18, 40, 20, 22, 24, 26};
static const u64 class_last_mask[NCLS] = {
    0xffffffffffffffffull, 0xffffffffffffffffull, 0x00000000001fffffull, 0xffffffffffffffffull,
    0x000003ffffffffffull, 0xffffffffffffffffull, 0x00000000001fffffull, 0xffffffffffffffffull,
    0x000003ffffffffffull, 0x00000000ffffffffull, 0x00000000001fffffull, 0x000000000000ffffull,
    0x00000000000000ffull, 0x000000000000000full, 0x0000000000000003ull,
};

// Multiplicative inverse + slot count + size for the 5 non-power-of-2 classes (48, 96, 192, 384, 768).
typedef struct PInfo {
    u32 mul;
    u16 cnt;
    u16 size;
} PInfo;

static const PInfo nonpow2_tab[5] = {
    {89478486u, 341, 48},
    {44739243u, 170, 96},
    {22369622u, 85, 192},
    {11184811u, 42, 384},
    {5592406u, 21, 768},
};

typedef struct Bump {
    u64 cur, end;
} Bump;

static u8 class_of[MAX_SMALL / 16 + 1];
static Arena *arenas[MAX_ARENAS]; // sorted by address
static i64 narenas;
static u64 heap_lo, heap_hi;
static u64 slot_span;
// Direct-mapped 2 MB slot table relative to heap_lo:
//   0 = empty; otherwise (u64)Arena* | flags (bit 0 = 2 overlapping arenas, bit 1 = oversized arena present).
static u64 slot_a[SLOT_N];
static void *freelist[NCLS][2];
static Bump bump[NCLS][2];
static u64 since_gc, threshold = MIN_HEAP, live_bytes;
static u64 st_collections, st_allocated, st_mapped, st_max_live;
static u8 *roots[3][2];
static u8 *stack_top;
static RtStack *gc_stacks;
static i64 hint; // where the search for a free page starts

void rt_gc_set_stack(u8 *top) { stack_top = top; }

void rt_gc_stack_add(RtStack *s) {
    s->prev = 0;
    s->next = gc_stacks;
    if (gc_stacks) gc_stacks->prev = s;
    gc_stacks = s;
}

void rt_gc_stack_del(RtStack *s) {
    if (s->prev) s->prev->next = s->next;
    else if (gc_stacks == s) gc_stacks = s->next;
    if (s->next) s->next->prev = s->prev;
    s->prev = s->next = 0;
}

typedef struct Item {
    u64 *p;
    u64 *end;
} Item;
static Item *stack;
static u64 stack_n, stack_cap;

void rt_gc_init(u8 *globals, u8 *globals_end, u8 *rtdata, u8 *rtdata_end, void *top) {
    roots[0][0] = globals, roots[0][1] = globals_end;
    roots[1][0] = rtdata, roots[1][1] = rtdata_end;
    stack_top = top;
    int c = 0;
    for (int i = 0; i <= MAX_SMALL / 16; i++) {
        if ((u64)i * 16 > class_size[c]) c++;
        class_of[i] = (u8)c;
    }
}

extern bool rt_arena_on;
static u8 *ar_base;
#define AR_N 64
static u64 ar_used[AR_N], ar_top[AR_N];
static bool ar_held[AR_N];
void rt_cat_forget(u8 *lo, u8 *hi);

static _Noreturn void oom(void) { failc("out of memory"); }

static Arena *new_arena(u64 npages) {
    if (narenas == MAX_ARENAS) oom();
    Arena *a = sys_mmap(npages * PAGE);
    if (!a) oom();
    st_mapped += npages * PAGE;
    a->base = (u8 *)a;
    a->npages = npages;
    for (int i = 0; i < HEAD_PAGES; i++) a->state[i] = P_HEAD;
    if (npages == ARENA_PAGES) {
        a->free_pages = ARENA_PAGES - HEAD_PAGES;
        a->first_free = HEAD_PAGES;
    }
    i64 i = narenas++;
    for (; i > 0 && arenas[i - 1]->base > a->base; i--) arenas[i] = arenas[i - 1];
    arenas[i] = a;
    if (!heap_lo || (u64)a->base < heap_lo) heap_lo = (u64)a->base;
    if ((u64)a->base + npages * PAGE > heap_hi) heap_hi = (u64)a->base + npages * PAGE;
    return a;
}

// take finds n free pages in a row and returns the first (zeroed).
static u8 *take(u64 n, int state, int cls, int kind, Arena **out, u64 *page) {
    for (i64 k = 0; k <= narenas; k++) {
        Arena *a;
        if (k == narenas) {
            a = new_arena(ARENA_PAGES);
        } else {
            a = arenas[(hint + k) % narenas];
            if (a->npages != ARENA_PAGES || a->free_pages < n) continue;
        }
        u64 run = 0;
        for (u64 p = a->first_free; p < ARENA_PAGES; p++) {
            run = a->state[p] == P_FREE ? run + 1 : 0;
            if (run == n) {
                u64 first = p + 1 - n;
                u8 head_info = (u8)(state == P_SMALL ? (class_pinfo[cls] | kind) : (2 + kind));
                for (u64 q = first; q <= p; q++) {
                    u64 dbit = 1ull << (q & 63);
                    if (a->dirty[q >> 6] & dbit) {
                        memset(a->base + q * PAGE, 0, PAGE);
                        a->dirty[q >> 6] &= ~dbit;
                    }
                    a->state[q] = (u8)(q == first ? state : P_CONT);
                    a->back[q] = (u16)(q - first);
                    a->cls[q] = (u8)cls, a->atomic[q] = (u8)kind;
                    a->pinfo[q] = q == first ? head_info : 1;
                }
                a->free_pages -= (u16)n;
                if (first == a->first_free) {
                    u64 nxt = p + 1;
                    while (nxt < ARENA_PAGES && a->state[nxt] != P_FREE) nxt++;
                    a->first_free = (u16)nxt;
                }
                if (k < narenas) hint = (hint + k) % narenas;
                *out = a, *page = first;
                return a->base + first * PAGE;
            }
        }
    }
    oom();
}

void rt_gc(void);

// Prototype mc-threads: a thread that starts with a copy of the state gets an empty heap of its own; the blocks that exist
// stay where they are, for ever and read by all. lo and hi: from the first to the last of them (to protect them in tests).
void rt_gc_fresh(u8 *top, u64 *lo, u64 *hi) {
    if (lo) *lo = heap_lo, *hi = heap_hi;
    memset(arenas, 0, narenas * sizeof *arenas);
    narenas = 0, heap_lo = heap_hi = slot_span = 0, hint = 0;
    memset(freelist, 0, sizeof freelist), memset(bump, 0, sizeof bump);
    since_gc = live_bytes = 0, threshold = MIN_HEAP;
    stack = 0, stack_n = stack_cap = 0;
    stack_top = top, gc_stacks = 0;
    ar_base = 0, rt_arena_on = false, rt_arena_cur = -1;
    memset(ar_used, 0, sizeof ar_used), memset(ar_top, 0, sizeof ar_top), memset(ar_held, 0, sizeof ar_held);
    rt_cat_forget(0, (u8 *)~(u64)0);
}
i64 rt_gc_arena_list(u64 *out, i64 max) { // pairs: start, bytes
    i64 n = 0;
    for (i64 i = 0; i < narenas && n + 2 <= max; i++) out[n++] = (u64)arenas[i], out[n++] = arenas[i]->npages * PAGE;
    return n;
}

static __attribute__((noinline)) void *large(u64 size, int kind) {
    kind = kind != 0;
    if (since_gc + size >= threshold) rt_gc();
    since_gc += size;
    u64 n = (size + PAGE - 1) >> PAGE_SHIFT;
    Arena *a;
    u64 page;
    if (n <= ARENA_PAGES / 2) {
        u8 *p = take(n, P_LARGE, 0, kind, &a, &page);
        a->lsize[page] = size;
        return p;
    }
    a = new_arena(n + HEAD_PAGES + (n + HEAD_PAGES == ARENA_PAGES)); // a mapping of its own, given back when the block dies
    a->state[HEAD_PAGES] = P_LARGE, a->atomic[HEAD_PAGES] = (u8)kind, a->lsize[HEAD_PAGES] = size;
    a->pinfo[HEAD_PAGES] = (u8)(2 + kind);
    return a->base + HEAD_PAGES * PAGE;
}

static __attribute__((noinline)) void *refill(int c, int kind) {
    if (since_gc >= threshold) {
        rt_gc();
        u64 *f = freelist[c][kind];
        if (f) {
            freelist[c][kind] = (void *)~*f;
            *f = 0;
            since_gc += class_size[c];
            return f;
        }
    }
    Arena *a;
    u64 page;
    u8 *p = take(1, P_SMALL, c, kind, &a, &page);
    u64 sz = class_size[c];
    u64 bytes = (u64)class_cnt[c] * sz;
    since_gc += bytes;
    bump[c][kind].cur = (u64)p + sz;
    bump[c][kind].end = (u64)p + bytes;
    return p;
}

// --- memory of a request (web.c) ---
// One reserved range of addresses (4 GB; pages are taken when written) is cut into 64 arenas of 64 MB.
// A request takes one with rt_arena_begin and gives it back with rt_arena_end when nothing of it is
// used any more (its answer is bytes in the connection's buffer): the arena is zeroed and its resident
// pages beyond 1 MB go back to the system. While rt_arena_on is set, rt_alloc cuts blocks of up to
// 1 MB one after the other from the current arena (rt_arena_cur); what does not fit comes from the
// heap. Several requests may hold arenas at once (a route that waits and one that runs meanwhile): the
// loop of events switches rt_arena_cur together with the stack of the route it resumes. The collector
// never frees anything in an arena and reads the used part of every arena that is held, as roots (it
// may hold the only pointers to blocks of the heap). Contract for other runtime code: see rt.h.
#define AR_SIZE ((u64)64 << 20)
#define AR_MAX_BLOCK ((u64)1 << 20)
#define AR_KEEP ((u64)1 << 20)
bool rt_arena_on;
i64 rt_arena_cur = -1;
static u8 *ar_base; // AR_N * AR_SIZE bytes
static u64 ar_used[AR_N], ar_top[AR_N]; // bytes used; the highest that is resident
static bool ar_held[AR_N];

bool rt_in_arena(const void *p) { return ar_base && (u64)p - (u64)ar_base < AR_N * AR_SIZE; }

i64 rt_arena_begin(void) {
    if (!ar_base && !(ar_base = sys_mmap(AR_N * AR_SIZE))) return rt_arena_cur = -1;
    for (i64 i = 0; i < AR_N; i++)
        if (!ar_held[i]) {
            ar_held[i] = true, ar_used[i] = 0;
            return rt_arena_cur = i;
        }
    return rt_arena_cur = -1; // all held: the request allocates from the heap
}

void rt_cat_forget(u8 *lo, u8 *hi); // strings.c: its buffers of s += x in the range

void rt_arena_end(i64 h) {
    if (h < 0 || !ar_held[h]) return;
    u8 *base = ar_base + h * AR_SIZE;
    rt_cat_forget(base, base + ar_used[h]);
    memset(base, 0, ar_used[h]); // zero before the pages may be given back: macOS may keep them
    if (ar_top[h] > AR_KEEP) {
        sys_call(233, 75, (i64)(base + AR_KEEP), (i64)(ar_top[h] - AR_KEEP), 4, 0, 0, 0); // MADV_DONTNEED
        ar_top[h] = AR_KEEP;
    }
    ar_used[h] = 0, ar_held[h] = false;
    if (rt_arena_cur == h) rt_arena_cur = -1;
}

static void *arena_alloc(u64 size) {
    i64 h = rt_arena_cur;
    if (h < 0) return 0;
    size = (size + 15) & ~(u64)15;
    u64 u = ar_used[h];
    u64 nu = u + size;
    if (nu > AR_SIZE) return 0;
    ar_used[h] = nu;
    if (nu > ar_top[h]) ar_top[h] = nu;
    return ar_base + (u64)h * AR_SIZE + u;
}

void *mc_alloc(u64 size);

static __attribute__((noinline)) void *alloc_slow(u64 size, int kind) {
    if (__builtin_expect(rt_arena_on && rt_arena_cur == AR_STORE, 0)) return mc_alloc(size);
    if (rt_arena_on && size <= AR_MAX_BLOCK) {
        void *r = arena_alloc(size);
        if (r) return r;
    }
    if (size > MAX_SMALL) return large(size, kind);
    u64 c = class_of[(size + 15) >> 4];
    u64 k = kind != 0;
    u64 sz = class_size[c];
    Bump *b = &bump[c][k];
    u64 p = b->cur;
    u64 next = p + sz;
    if (next <= b->end) {
        b->cur = next;
        return (void *)p;
    }
    u64 *f = freelist[c][k];
    if (f) {
        freelist[c][k] = (void *)~*f;
        *f = 0;
        since_gc += sz;
        return f;
    }
    return refill((int)c, (int)k);
}

void *rt_alloc(u64 size, int kind) {
    u64 sm1 = size - 1;
    u64 c, sz;
    if (__builtin_expect((int)rt_arena_on | (sm1 >= 64), 0)) {
        if (__builtin_expect((int)rt_arena_on | (sm1 >= MAX_SMALL), 0))
            return alloc_slow(size, kind);
        c = class_of[(sm1 >> 4) + 1];
        sz = class_size[c];
    } else {
        c = sm1 >> 4;
        sz = (c + 1) << 4;
    }
    u64 k = kind != 0;
    Bump *b = &bump[c][k];
    u64 p = b->cur;
    u64 next = p + sz;
    if (__builtin_expect(next <= b->end, 1)) {
        b->cur = next;
        return (void *)p;
    }
    u64 *f = freelist[c][k];
    if (__builtin_expect(f != 0, 1)) {
        freelist[c][k] = (void *)~*f;
        *f = 0;
        since_gc += sz;
        return f;
    }
    return refill((int)c, (int)k);
}

// --- collection ---

static __attribute__((noinline, cold)) void push_grow(void) {
    u64 cap = stack_cap ? stack_cap * 2 : 1 << 16;
    Item *s = sys_mmap(cap * sizeof(Item));
    if (!s) oom();
    if (stack) {
        memcpy(s, stack, stack_n * sizeof(Item));
        sys_munmap(stack, stack_cap * sizeof(Item));
    }
    stack = s, stack_cap = cap;
}

static __attribute__((noinline)) Arena *find_arena_slow(u64 w) {
    i64 lo = 0, hi = narenas - 1;
    while (lo < hi) { // the last arena that starts at or before w
        i64 mid = (lo + hi + 1) >> 1;
        if ((u64)arenas[mid] <= w) lo = mid;
        else hi = mid - 1;
    }
    Arena *a = arenas[lo];
    return (w - (u64)a < a->npages * PAGE) ? a : 0;
}

static void build_slot_table(void) {
    if (narenas == 0) {
        slot_span = 0;
        return;
    }
    u64 lo = heap_lo;
    u64 span = ((heap_hi - lo - 1) >> SLOT_SHIFT) + 1;
    slot_span = span;
    if (span > SLOT_N) return;
    memset(slot_a, 0, span * sizeof(u64));
    for (i64 k = 0; k < narenas; k++) {
        Arena *a = arenas[k];
        a->prev = k > 0 ? arenas[k - 1] : 0;
        u64 s0 = ((u64)a - lo) >> SLOT_SHIFT;
        u64 s1 = ((u64)a + a->npages * PAGE - 1 - lo) >> SLOT_SHIFT;
        u64 flag = a->npages != ARENA_PAGES ? 2ull : 0ull;
        for (u64 s = s0; s <= s1; s++) {
            u64 prev = slot_a[s];
            slot_a[s] = (u64)a | flag | (prev ? (1ull | (prev & 2ull)) : 0ull);
        }
    }
}

#if defined(__SANITIZE_ADDRESS__)
#define GC_NO_ASAN __attribute__((no_sanitize("address")))
#elif defined(__has_feature)
#if __has_feature(address_sanitizer)
#define GC_NO_ASAN __attribute__((no_sanitize("address")))
#else
#define GC_NO_ASAN
#endif
#else
#define GC_NO_ASAN
#endif

#define PUSH_RANGE(lo_ptr_, hi_ptr_) do { \
    if (__builtin_expect(sn == sc, 0)) { \
        stack_n = sn; \
        push_grow(); \
        st = stack; \
        sc = stack_cap; \
    } \
    st[sn].p = (lo_ptr_); \
    st[sn].end = (hi_ptr_); \
    sn++; \
} while (0)

#define MARK_REGULAR_ARENA(_a, _off, PUSH_SMALL_) do { \
    u64 _pg = (_off) >> PAGE_SHIFT; \
    u8 _info = (_a)->pinfo[_pg]; \
    if (__builtin_expect((u32)(_info - 8u) < 20u, 1)) { \
        u32 _sh = (u32)_info >> 1; \
        u64 _i = ((_off) & (PAGE - 1)) >> _sh; \
        u64 _bit = 1ull << (_i & 63); \
        u64 *_mw = &(_a)->mark[_pg][_i >> 6]; \
        if (*_mw & _bit) break; \
        *_mw |= _bit; \
        if (!(_info & 1)) { \
            u64 _sz = 1ull << _sh; \
            u8 *_obj = (u8 *)(_a) + ((_off) & ~(_sz - 1)); \
            PUSH_SMALL_((u64 *)_obj, (u64 *)(_obj + _sz)); \
        } \
    } else if (_info >= 32) { \
        PInfo _pi = nonpow2_tab[(_info - 32) >> 1]; \
        u64 _i = ((u64)((_off) & (PAGE - 1)) * _pi.mul) >> 32; \
        if (__builtin_expect(_i >= _pi.cnt, 0)) break; \
        u64 _bit = 1ull << (_i & 63); \
        u64 *_mw = &(_a)->mark[_pg][_i >> 6]; \
        if (*_mw & _bit) break; \
        *_mw |= _bit; \
        if (!(_info & 1)) { \
            u64 _sz = _pi.size; \
            u8 *_obj = (u8 *)(_a) + (_pg << PAGE_SHIFT) + _i * _sz; \
            PUSH_SMALL_((u64 *)_obj, (u64 *)(_obj + _sz)); \
        } \
    } else if (_info != 0) { \
        if (_info == 1) _pg -= (_a)->back[_pg]; \
        u64 *_mw = &(_a)->mark[_pg][0]; \
        if (*_mw & 1ull) break; \
        *_mw |= 1ull; \
        if (!((_a)->pinfo[_pg] & 1)) { \
            u64 _lsz = (_a)->lsize[_pg] & ~7ull; \
            if (_lsz) { \
                u8 *_obj = (u8 *)(_a) + (_pg << PAGE_SHIFT); \
                PUSH_RANGE((u64 *)_obj, (u64 *)(_obj + _lsz)); \
            } \
        } \
    } \
} while (0)

#define MARK_OVERSIZED_ARENA(_a, _off) do { \
    if ((_off) < HEAD_PAGES * PAGE) break; \
    u64 *_mw = &(_a)->mark[HEAD_PAGES][0]; \
    if (*_mw & 1ull) break; \
    *_mw |= 1ull; \
    if (!(_a)->atomic[HEAD_PAGES]) { \
        u64 _lsz = (_a)->lsize[HEAD_PAGES] & ~7ull; \
        if (_lsz) { \
            u8 *_obj = (u8 *)(_a) + HEAD_PAGES * PAGE; \
            PUSH_RANGE((u64 *)_obj, (u64 *)(_obj + _lsz)); \
        } \
    } \
} while (0)

#define MARK_WORD_FAST(w_, PUSH_SMALL_) do { \
    u64 _w = (w_); \
    u64 _d = _w - lo; \
    if (_d >= span) break; \
    u64 _entry = sa[_d >> SLOT_SHIFT]; \
    if (!_entry) break; \
    Arena *_a; \
    u64 _off; \
    if (__builtin_expect((_entry & 3ull) == 0, 1)) { \
        _a = (Arena *)_entry; \
        _off = _w - _entry; \
        if (_off >= ARENA_BYTES) break; \
    } else { \
        _a = (Arena *)(_entry & ~3ull); \
        if (_w < (u64)_a) { \
            if (!(_entry & 1ull)) break; \
            _a = _a->prev; \
        } \
        _off = _w - (u64)_a; \
        if (_entry & 2ull) { \
            if (_off >= _a->npages * PAGE) break; \
            if (_a->npages != ARENA_PAGES) { \
                MARK_OVERSIZED_ARENA(_a, _off); \
                break; \
            } \
        } else { \
            if (_off >= ARENA_BYTES) break; \
        } \
    } \
    MARK_REGULAR_ARENA(_a, _off, PUSH_SMALL_); \
} while (0)

#define MARK_WORD_SLOW(w_, PUSH_SMALL_) do { \
    u64 _w = (w_); \
    if (_w - lo >= span) break; \
    Arena *_a = find_arena_slow(_w); \
    if (!_a) break; \
    u64 _off = _w - (u64)_a; \
    if (_a->npages != ARENA_PAGES) { \
        MARK_OVERSIZED_ARENA(_a, _off); \
        break; \
    } \
    MARK_REGULAR_ARENA(_a, _off, PUSH_SMALL_); \
} while (0)

#define PUSH_OR_TAIL(lo_ptr_, hi_ptr_) do { \
    if (p + 1 == end) { \
        p = (lo_ptr_); \
        end = (hi_ptr_); \
        goto next_word; \
    } \
    PUSH_RANGE((lo_ptr_), (hi_ptr_)); \
} while (0)

GC_NO_ASAN static void scan(u8 *from, u8 *to) {
    if (!from || from >= to) return;
    u64 lo = heap_lo, span = heap_hi - lo;
    if (span == 0) return;
    Item *st = stack;
    u64 sn = stack_n, sc = stack_cap;
    if (__builtin_expect(slot_span <= SLOT_N, 1)) {
        const u64 *sa = slot_a;
        for (u64 *p = (u64 *)((u64)from & ~7ull); (u8 *)p + 8 <= to; p++) {
            MARK_WORD_FAST(*p, PUSH_RANGE);
        }
    } else {
        for (u64 *p = (u64 *)((u64)from & ~7ull); (u8 *)p + 8 <= to; p++) {
            MARK_WORD_SLOW(*p, PUSH_RANGE);
        }
    }
    stack_n = sn;
}

GC_NO_ASAN static __attribute__((noinline)) void drain_mark_fast(void) {
    u64 lo = heap_lo, span = heap_hi - lo;
    const u64 *sa = slot_a;
    Item *st = stack;
    u64 sn = stack_n, sc = stack_cap;
    while (sn > 0) {
        Item it = st[--sn];
        u64 *p = it.p;
        u64 *end = it.end;
        if (__builtin_expect((u64)(end - p) > SCAN_CHUNK_WORDS, 0)) {
            u64 *mid = p + SCAN_CHUNK_WORDS;
            PUSH_RANGE(mid, end);
            end = mid;
        }
    next_word:
        while (p < end) {
            MARK_WORD_FAST(*p, PUSH_OR_TAIL);
            p++;
        }
    }
    stack_n = 0;
}

GC_NO_ASAN static __attribute__((noinline, cold)) void drain_mark_slow(void) {
    u64 lo = heap_lo, span = heap_hi - lo;
    Item *st = stack;
    u64 sn = stack_n, sc = stack_cap;
    while (sn > 0) {
        Item it = st[--sn];
        u64 *p = it.p;
        u64 *end = it.end;
        if (__builtin_expect((u64)(end - p) > SCAN_CHUNK_WORDS, 0)) {
            u64 *mid = p + SCAN_CHUNK_WORDS;
            PUSH_RANGE(mid, end);
            end = mid;
        }
    next_word:
        while (p < end) {
            MARK_WORD_SLOW(*p, PUSH_OR_TAIL);
            p++;
        }
    }
    stack_n = 0;
}

static void sweep(void) {
    for (int c = 0; c < NCLS; c++) freelist[c][0] = freelist[c][1] = 0;
    live_bytes = 0;
    i64 empty_count = 0;
    i64 out_n = 0;
    for (i64 k = 0; k < narenas; k++) {
        Arena *a = arenas[k];
        if (a->npages != ARENA_PAGES) { // one large block
            if (a->mark[HEAD_PAGES][0]) {
                a->mark[HEAD_PAGES][0] = 0;
                live_bytes += a->lsize[HEAD_PAGES];
                arenas[out_n++] = a;
            } else {
                st_mapped -= a->npages * PAGE;
                sys_munmap(a, a->npages * PAGE);
            }
            continue;
        }
        arenas[out_n++] = a;
        bool used = false;
        u16 fp = 0, ff = ARENA_PAGES;
        for (u64 pg = HEAD_PAGES; pg < ARENA_PAGES; pg++) {
            u8 st = a->state[pg];
            if (st == P_FREE) {
                fp++;
                if (pg < ff) ff = (u16)pg;
                continue;
            }
            u8 *page = a->base + pg * PAGE;
            if (st == P_LARGE) {
                u64 n = (a->lsize[pg] + PAGE - 1) >> PAGE_SHIFT;
                if (a->mark[pg][0]) {
                    a->mark[pg][0] = 0;
                    live_bytes += a->lsize[pg];
                    used = true;
                } else {
                    for (u64 q = pg; q < pg + n; q++) {
                        a->dirty[q >> 6] |= 1ull << (q & 63);
                        a->state[q] = P_FREE;
                        a->pinfo[q] = 0;
                    }
                    fp += (u16)n;
                    if (pg < ff) ff = (u16)pg;
                }
                pg += n - 1;
                continue;
            }
            if (st != P_SMALL) continue;
            int c = a->cls[pg], kind = a->atomic[pg];
            u64 size = class_size[c], n = class_cnt[c], nwords = class_words[c], alive = 0;
            u64 *mw = a->mark[pg];
            for (u64 w = 0; w < nwords; w++) alive += (u64)__builtin_popcountll(mw[w]);
            if (alive == 0) {
                a->dirty[pg >> 6] |= 1ull << (pg & 63);
                a->state[pg] = P_FREE;
                a->pinfo[pg] = 0;
                fp++;
                if (pg < ff) ff = (u16)pg;
                continue;
            }
            used = true;
            live_bytes += alive * size;
            if (alive == n) {
                for (u64 w = 0; w < nwords; w++) mw[w] = 0;
                continue;
            }
            u64 last_mask = class_last_mask[c];
            for (u64 w = 0; w < nwords; w++) {
                u64 bits = mw[w];
                mw[w] = 0;
                u64 dead = (~bits) & (w + 1 == nwords ? last_mask : ~0ull);
                while (dead) {
                    u64 b = (u64)__builtin_ctzll(dead);
                    dead &= dead - 1;
                    u64 i = (w << 6) + b;
                    u64 *obj = (u64 *)(page + i * size);
                    switch (c) {
                    case 0:
                        obj[1] = 0;
                        break;
                    case 1:
                        obj[1] = 0, obj[2] = 0, obj[3] = 0;
                        break;
                    case 2:
                        obj[1] = 0, obj[2] = 0, obj[3] = 0, obj[4] = 0, obj[5] = 0;
                        break;
                    case 3:
                        obj[1] = 0, obj[2] = 0, obj[3] = 0, obj[4] = 0, obj[5] = 0, obj[6] = 0, obj[7] = 0;
                        break;
                    default:
                        memset(obj + 1, 0, size - 8);
                        break;
                    }
                *obj = ~(u64)freelist[c][kind];
                    freelist[c][kind] = obj;
                }
            }
        }
        a->free_pages = fp;
        a->first_free = ff;
        a->used = (u8)used;
        if (!used) empty_count++;
    }
    narenas = out_n;
    i64 keep = (i64)(live_bytes / ARENA_BYTES);
    if (keep < 4) keep = 4;
    if (keep > 64) keep = 64;
    if (empty_count > keep) {
        i64 kept = 0, out2 = 0;
        for (i64 k = 0; k < narenas; k++) {
            Arena *a = arenas[k];
            if (a->npages == ARENA_PAGES && !a->used) {
                if (kept < keep) {
                    kept++;
                    arenas[out2++] = a;
                } else {
                    st_mapped -= a->npages * PAGE;
                    sys_munmap(a, a->npages * PAGE);
                }
            } else {
                arenas[out2++] = a;
            }
        }
        narenas = out2;
    }
    heap_lo = narenas ? (u64)arenas[0]->base : 0;
    heap_hi = narenas ? (u64)arenas[narenas - 1]->base + arenas[narenas - 1]->npages * PAGE : 0;
    hint = 0;
}

// rt_gc_from is called by rt_gc with the callee-saved registers stored at sp.
__attribute__((used)) void rt_gc_from(u8 *sp) {
    st_collections++;
    for (int c = 0; c < NCLS; c++) {
        for (int k = 0; k < 2; k++) {
            since_gc -= bump[c][k].end - bump[c][k].cur;
            bump[c][k].cur = bump[c][k].end = 0;
            freelist[c][k] = 0;
        }
    }
    st_allocated += since_gc;
    build_slot_table();
    if (stack_top && sp < stack_top) scan(sp, stack_top);
    for (RtStack *s = gc_stacks; s; s = s->next)
        if (s->saved_sp && (u8 *)s->saved_sp < s->hi) scan((u8 *)s->saved_sp, s->hi);
    for (int i = 0; i < 2; i++) scan(roots[i][0], roots[i][1]);
    for (i64 h = 0; h < AR_N; h++) // the memory of the requests that are held
        if (ar_held[h]) scan(ar_base + h * AR_SIZE, ar_base + h * AR_SIZE + ar_used[h]);
    if (stack_n > 0) {
        if (__builtin_expect(slot_span <= SLOT_N, 1)) drain_mark_fast();
        else drain_mark_slow();
    }
    if (stack_cap > (1 << 16)) {
        sys_munmap(stack, stack_cap * sizeof(Item));
        stack = 0, stack_cap = 0;
    }
    sweep();
    if (live_bytes > st_max_live) st_max_live = live_bytes;
    threshold = live_bytes > MIN_HEAP ? live_bytes : MIN_HEAP;
    since_gc = 0;
}

__asm__(CPU_GC_ASM); // rt_gc: sys_arm64.h, sys_x86.h

void rt_gc_stats(void) {
    rt_gc();
    Str *s = rt_sprintf("gc: %d collections, %d bytes allocated, %d bytes alive at most after a collection, %d bytes alive at the end, %d bytes mapped\n",
                        (i64)st_collections, (i64)st_allocated, (i64)st_max_live, (i64)live_bytes, (i64)st_mapped);
    sys_write(2, s->p, s->len);
}
