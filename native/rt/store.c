// The memory of the tables (store.h): blocks that are freed by name.
//
// Blocks of up to 8 KB come from pages that hold one size each, in steps of an eighth or less; larger ones take whole
// pages. Two bits for every block say how it stands: in use, and waiting (retired, until nothing points to it). Blocks have
// no head of their own, and arenas begin at multiples of their size, so a block finds its page by its address.
//
// A page with waiting blocks tells the collector so (P_WAITS). It asks store_mark about words that point there; a block that
// waits and is seen loses its bit "in use" until store_sweep, which frees those that kept it: no other list is needed, and
// retiring a block never needs memory.
#include "store.h"
#include "gc.h"
#include "limit.h"
#include "sys.h"

#define HEAD_PAGES 5
#define SMALL_MAX 8192
#define NSIZES 52
#define ALIGN ARENA_BYTES

static const u16 sizes[NSIZES] = {
    16, 24, 32, 40, 48, 56, 64, 72, 80, 88, 96, 104, 112, 120, 128,
    144, 160, 176, 192, 208, 224, 240, 256, 288, 320, 352, 384, 416, 448, 480, 512,
    576, 640, 704, 768, 832, 896, 960, 1024,
    1168, 1256, 1360, 1488, 1632, 1816, 2048, 2336, 2728, 3272, 4096, 5456, 8192, // the most that 14, 13, ... on a page can have
};

typedef struct SArena {
    Arena a; // a.mark: blocks in use
    u64 waits[ARENA_PAGES][16];
    u8 *next[ARENA_PAGES], *before[ARENA_PAGES]; // the pages of a size that have room
    u16 live[ARENA_PAGES];
    u8 from[ARENA_PAGES]; // there is no room in the words of a.mark before this one
    u64 free[ARENA_PAGES / 64], waiting[ARENA_PAGES / 64]; // pages
    u64 idle[ARENA_PAGES / 64], given[ARENA_PAGES / 64];   // free since the last visit of give_back; without memory
    struct SArena *anext, *abefore; // the arenas that have free pages
    struct SArena *wnext;           // the arenas that have pages with waiting blocks
    bool listed, wlisted;
} SArena;

_Static_assert(sizeof(SArena) <= HEAD_PAGES * PAGE, "SArena exceeds HEAD_PAGES");

Arena *store_arenas[MAX_ARENAS];
i64 store_narenas;
static u8 size_no[SMALL_MAX / 8 + 1];
static u32 inverse[NSIZES]; // 2^32 / size, rounded up
static u16 count[NSIZES];   // blocks on a page
static u8 *room[NSIZES];    // the first page with room
static SArena *with_pages, *with_waiting, *spare;
static u64 st_used, st_waiting, st_mapped, st_most, st_given;
u64 store_took;

#define ARENA_OF(p) ((SArena *)((u64)(p) & ~(ALIGN - 1)))
#define PAGE_OF(p) (((u64)(p) & (ALIGN - 1)) >> PAGE_SHIFT)

static _Noreturn void broken(const char *what) {
    static const char say[] = "internal error in the memory of the tables: ";
    i64 n = 0;
    while (what[n]) n++;
    sys_write(2, (const u8 *)say, sizeof say - 1);
    sys_write(2, (const u8 *)what, n);
    sys_write(2, (const u8 *)"\n", 1);
    sys_exit(70);
}

static void init(void) {
    i64 c = 0;
    for (i64 i = 0; i <= SMALL_MAX / 8; i++) {
        if (i * 8 > sizes[c]) c++;
        size_no[i] = (u8)c;
    }
    for (c = 0; c < NSIZES; c++) inverse[c] = (u32)((((u64)1 << 32) + sizes[c] - 1) / sizes[c]), count[c] = (u16)(PAGE / sizes[c]);
}

// --- arenas ---

// thin: its pages count when they are taken. The system gives them only then.
static SArena *map_arena(u64 npages, bool thin) {
    if (store_narenas == MAX_ARENAS) return 0;
    u64 size = npages * PAGE;
    u8 *p = sys_mmap(size + ALIGN);
    if (!p) return 0;
    u8 *base = (u8 *)(((u64)p + ALIGN - 1) & ~(ALIGN - 1));
    if (base > p) sys_munmap(p, (u64)(base - p));
    if (base < p + ALIGN) sys_munmap(base + size, (u64)(p + ALIGN - base));
    SArena *a = (SArena *)base;
    a->a.base = base, a->a.npages = npages, a->a.store = 1;
    for (i64 i = 0; i < HEAD_PAGES; i++) a->a.state[i] = P_HEAD;
    u64 later = thin ? size - HEAD_PAGES * PAGE : 0;
    for (u64 p = HEAD_PAGES; thin && p < npages; p++) a->given[p >> 6] |= (u64)1 << (p & 63);
    st_mapped += size, st_given += later, rt_held += size - later, store_took += size - later;
    i64 i = store_narenas++;
    for (; i > 0 && store_arenas[i - 1] > &a->a; i--) store_arenas[i] = store_arenas[i - 1];
    store_arenas[i] = &a->a;
    rt_arena_changes++;
    return a;
}

static void unmap_arena(SArena *a) {
    if (a->wlisted) { // what waited there was kept (store_keep), and then freed
        SArena **p = &with_waiting;
        while (*p != a) p = &(*p)->wnext;
        *p = a->wnext;
    }
    i64 lo = 0, hi = store_narenas;
    while (lo < hi) {
        i64 m = lo + (hi - lo) / 2;
        if (store_arenas[m] < &a->a) lo = m + 1;
        else hi = m;
    }
    memmove(store_arenas + lo, store_arenas + lo + 1, (store_narenas - lo - 1) * sizeof(Arena *));
    store_narenas--;
    u64 given = 0;
    for (u64 w = 0; w < ARENA_PAGES / 64; w++) given += (u64)__builtin_popcountll(a->given[w]) * PAGE;
    st_mapped -= a->a.npages * PAGE, st_given -= given, rt_held -= a->a.npages * PAGE - given;
    rt_arena_changes++;
    sys_munmap(a, a->a.npages * PAGE);
}

static void advise(SArena *a, u64 first, u64 n, i64 on_linux, i64 on_mac) {
    sys_call(233, 75, (i64)((u8 *)a + first * PAGE), (i64)(n * PAGE), rt_os ? on_mac : on_linux, 0, 0, 0);
}

static void list_arena(SArena *a) {
    if (a->listed) return;
    a->listed = true, a->abefore = 0, a->anext = with_pages;
    if (with_pages) with_pages->abefore = a;
    with_pages = a;
}

static void unlist_arena(SArena *a) {
    if (!a->listed) return;
    if (a->abefore) a->abefore->anext = a->anext;
    else with_pages = a->anext;
    if (a->anext) a->anext->abefore = a->abefore;
    a->listed = false;
}

// The first of n free pages in a row, or 0 (which is a page of the head).
static u64 free_run(SArena *a, u64 n) {
    if (a->a.free_pages < n) return 0;
    if (n == 1) {
        for (u64 w = 0; w < ARENA_PAGES / 64; w++)
            if (a->free[w]) return w * 64 + (u64)__builtin_ctzll(a->free[w]);
        return 0;
    }
    u64 run = 0;
    for (u64 p = HEAD_PAGES; p < ARENA_PAGES; p++) {
        run = a->free[p >> 6] >> (p & 63) & 1 ? run + 1 : 0;
        if (run == n) return p + 1 - n;
    }
    return 0;
}

static bool now; // no collection
static bool more_room(u64 bytes) { return now ? rt_held + bytes <= rt_limit : rt_room(bytes); }

// Near the limit there may be room for some pages, but not for a whole arena.
static bool whole_fits(void) {
    do {
        if (rt_held + ARENA_BYTES <= rt_limit) return true;
    } while (rt_limit_look());
    return false;
}

// n free pages in a row (at most half an arena) as one block of a state, or 0.
static u8 *take_pages(u64 n, u8 state) {
    SArena *a;
    u64 first, granted = 0;
    for (;;) {
        a = with_pages, first = 0;
        for (i64 tries = 0; a && tries < 16; a = a->anext, tries++)
            if ((first = free_run(a, n))) break;
        u64 more = first ? 0 : (HEAD_PAGES + n) * PAGE; // what this takes from the system
        for (u64 p = first; first && p < first + n; p++) more += (a->given[p >> 6] >> (p & 63) & 1) * PAGE;
        if (more <= granted) break;
        if (!more_room(more)) return 0;
        granted = more; // it may have collected and given pages back: look again
    }
    if (!first) {
        if (!(a = map_arena(ARENA_PAGES, !whole_fits()))) return 0;
        for (u64 p = HEAD_PAGES; p < ARENA_PAGES; p++) a->free[p >> 6] |= (u64)1 << (p & 63);
        a->a.free_pages = ARENA_PAGES - HEAD_PAGES;
        list_arena(a);
        first = HEAD_PAGES;
    }
    bool given = false;
    for (u64 p = first; p < first + n; p++) {
        u64 bit = (u64)1 << (p & 63);
        if (a->given[p >> 6] & bit) given = true, st_given -= PAGE, rt_held += PAGE, store_took += PAGE;
        a->free[p >> 6] &= ~bit, a->idle[p >> 6] &= ~bit, a->given[p >> 6] &= ~bit;
        a->a.state[p] = p == first ? state : P_CONT, a->a.back[p] = (u16)(p - first);
    }
    if (given && rt_os) advise(a, first, n, 0, 8); // MADV_FREE_REUSE: macOS counts them again
    if ((a->a.free_pages -= (u16)n) == 0) unlist_arena(a);
    return (u8 *)a + first * PAGE;
}

static void give_pages(SArena *a, u64 first, u64 n) {
    for (u64 p = first; p < first + n; p++) a->free[p >> 6] |= (u64)1 << (p & 63), a->a.state[p] = P_FREE, a->a.pinfo[p] = 0;
    a->a.free_pages += (u16)n;
    list_arena(a);
}

// One arena without a block is kept, so that a table that grows and shrinks does not map and unmap one all the time.
static void drop_if_empty(SArena *a) {
    if (a->a.free_pages != ARENA_PAGES - HEAD_PAGES || a == spare) return;
    if (!spare || spare->a.free_pages != ARENA_PAGES - HEAD_PAGES) {
        spare = a;
        return;
    }
    unlist_arena(a);
    unmap_arena(a);
}

// --- pages of one size ---

static void link_page(SArena *a, u64 pg, i64 c) {
    u8 *page = (u8 *)a + pg * PAGE;
    a->before[pg] = 0, a->next[pg] = room[c];
    if (room[c]) ARENA_OF(room[c])->before[PAGE_OF(room[c])] = page;
    room[c] = page;
}

static void unlink_page(SArena *a, u64 pg, i64 c) {
    u8 *n = a->next[pg], *b = a->before[pg];
    if (b) ARENA_OF(b)->next[PAGE_OF(b)] = n;
    else room[c] = n;
    if (n) ARENA_OF(n)->before[PAGE_OF(n)] = b;
}

static __attribute__((noinline)) u8 *new_page(i64 c) {
    if (!count[0]) {
        init();
        return 0;
    }
    if (!now && rt_held > rt_limit_grow && st_waiting > rt_limit / 64) { // the places of rows that went, before another page
        rt_gc_try();
        if (room[c]) return room[c];
    }
    u8 *page = take_pages(1, P_SMALL);
    if (!page) return 0;
    SArena *a = ARENA_OF(page);
    u64 pg = PAGE_OF(page);
    a->a.cls[pg] = (u8)c, a->live[pg] = 0, a->from[pg] = 0;
    memset(a->a.mark[pg], 0, sizeof a->a.mark[pg]);
    link_page(a, pg, c);
    return page;
}

static __attribute__((noinline)) void *large(u64 size) {
    u64 n = (size + PAGE - 1) >> PAGE_SHIFT;
    u8 *p;
    if (n <= ARENA_PAGES / 2) {
        if (!(p = take_pages(n, P_LARGE))) return 0;
    } else { // a mapping of its own; if it had the pages of an ordinary arena it would be taken for one
        u64 all = n + HEAD_PAGES + (n + HEAD_PAGES == ARENA_PAGES);
        SArena *a = more_room(all * PAGE) ? map_arena(all, false) : 0;
        if (!a) return 0;
        a->a.state[HEAD_PAGES] = P_LARGE;
        p = (u8 *)a + HEAD_PAGES * PAGE;
    }
    SArena *a = ARENA_OF(p);
    u64 pg = PAGE_OF(p);
    a->a.lsize[pg] = size, a->a.mark[pg][0] = 1;
    st_used += n * PAGE;
    if (st_used > st_most) st_most = st_used;
    return p;
}

u64 store_size(u64 size) {
    if (size > SMALL_MAX) return (size + PAGE - 1) & ~(PAGE - 1);
    if (!count[0]) init();
    return sizes[size_no[(size + 7) >> 3]];
}

void *store_alloc(u64 size) {
#ifdef STORE_POISON
    if (!now) rt_gc_poll(); // the tests collect here too: near the limit for memory a collection may run in any allocation
#endif
    if (__builtin_expect(size > SMALL_MAX, 0)) return large(size);
    i64 c = size_no[(size + 7) >> 3];
    u8 *page = room[c];
    if (__builtin_expect(!page, 0)) {
        if (!count[0]) init(), c = size_no[(size + 7) >> 3];
        if (!(page = new_page(c))) return 0;
    }
    SArena *a = ARENA_OF(page);
    u64 pg = PAGE_OF(page), w = a->from[pg], *m = a->a.mark[pg];
    while (m[w] == ~(u64)0) w++;
    u64 b = (u64)__builtin_ctzll(~m[w]);
    m[w] |= (u64)1 << b, a->from[pg] = (u8)w;
    if (++a->live[pg] == count[c]) unlink_page(a, pg, c);
    st_used += sizes[c];
    if (st_used > st_most) st_most = st_used;
    return page + (w * 64 + b) * sizes[c];
}

void *store_alloc_now(u64 size) {
    now = true;
    void *p = store_alloc(size);
    now = false;
    return p;
}

// n blocks of a page are free now: it had `had` before.
static void page_lost(SArena *a, u64 pg, i64 c, u64 had) {
    if (a->live[pg] == 0) {
        if (had != count[c]) unlink_page(a, pg, c);
        give_pages(a, pg, 1);
    } else if (had == count[c]) link_page(a, pg, c);
}

typedef struct Place {
    SArena *a;
    u64 pg, w, bit;
} Place;

static Place place_of(void *p) {
    SArena *a = ARENA_OF(p);
    u64 pg = PAGE_OF(p), i = 0, off = (u64)p & (PAGE - 1);
    if (a->a.state[pg] == P_SMALL) {
        i64 c = a->a.cls[pg];
        i = off * inverse[c] >> 32;
        off -= i * sizes[c];
    } else if (a->a.state[pg] != P_LARGE) broken("not a block");
    if (off) broken("not the beginning of a block");
    return (Place){a, pg, i >> 6, (u64)1 << (i & 63)};
}

static void free_large(SArena *a, u64 pg) {
    u64 n = (a->a.lsize[pg] + PAGE - 1) >> PAGE_SHIFT;
    st_used -= n * PAGE;
    if (a->a.npages != ARENA_PAGES) {
        unmap_arena(a);
        return;
    }
    a->a.mark[pg][0] = 0;
    give_pages(a, pg, n);
    drop_if_empty(a);
}

void store_free(void *p) {
    Place at = place_of(p);
    SArena *a = at.a;
    u64 pg = at.pg;
    if (!(a->a.mark[pg][at.w] & at.bit)) broken("a block was freed twice");
    if (a->waits[pg][at.w] & at.bit) broken("a block that waits was freed");
    if (a->a.state[pg] == P_LARGE) {
        free_large(a, pg);
        return;
    }
    i64 c = a->a.cls[pg];
#ifdef STORE_POISON
    memset(p, 0xdb, sizes[c]);
#endif
    a->a.mark[pg][at.w] &= ~at.bit;
    if (at.w < a->from[pg]) a->from[pg] = (u8)at.w;
    st_used -= sizes[c];
    page_lost(a, pg, c, a->live[pg]--);
    drop_if_empty(a);
}

u64 store_room(void *p) {
    Place at = place_of(p);
    return at.a->a.state[at.pg] == P_LARGE ? at.a->a.lsize[at.pg] : sizes[at.a->a.cls[at.pg]];
}

// --- waiting ---

void store_retire(void *p) {
    Place at = place_of(p);
    SArena *a = at.a;
    u64 pg = at.pg, n = 1, size;
    if (!(a->a.mark[pg][at.w] & at.bit)) broken("a free block was retired");
    if (a->waits[pg][at.w] & at.bit) broken("a block was retired twice");
    if (a->a.state[pg] == P_LARGE) {
        size = (a->a.lsize[pg] + PAGE - 1) & ~(PAGE - 1);
        if (a->a.npages == ARENA_PAGES) n = size >> PAGE_SHIFT;
    } else size = sizes[a->a.cls[pg]];
    a->waits[pg][at.w] |= at.bit;
    if (a->a.pinfo[pg] != P_WAITS) {
        for (u64 q = pg; q < pg + n; q++) a->a.pinfo[q] = P_WAITS;
        a->waiting[pg >> 6] |= (u64)1 << (pg & 63);
        if (!a->wlisted) a->wlisted = true, a->wnext = with_waiting, with_waiting = a;
    }
    st_waiting += size;
    rt_gc_owe(size);
}

void store_keep(void *p) {
    Place at = place_of(p);
    SArena *a = at.a;
    u64 pg = at.pg, n = 1, size, left = 0;
    if (!(a->waits[pg][at.w] & at.bit)) broken("a block was kept that does not wait");
    a->waits[pg][at.w] &= ~at.bit;
    if (a->a.state[pg] == P_LARGE) {
        size = (a->a.lsize[pg] + PAGE - 1) & ~(PAGE - 1);
        if (a->a.npages == ARENA_PAGES) n = size >> PAGE_SHIFT;
    } else size = sizes[a->a.cls[pg]];
    st_waiting -= size;
    for (i64 w = 0; w < 16; w++) left |= a->waits[pg][w];
    if (left) return;
    for (u64 q = pg; q < pg + n; q++) a->a.pinfo[q] = 0;
    a->waiting[pg >> 6] &= ~((u64)1 << (pg & 63));
}

bool store_dying(void *p) {
    Place at = place_of(p);
    return at.a->waits[at.pg][at.w] & at.a->a.mark[at.pg][at.w] & at.bit;
}

bool store_mark(Arena *x, u64 off, u64 **from, u64 **to) {
    SArena *a = (SArena *)x;
    u64 pg = off >> PAGE_SHIFT, i = 0, size;
    if (x->npages != ARENA_PAGES) {
        if (pg < HEAD_PAGES) return false;
        pg = HEAD_PAGES;
    } else if (x->state[pg] == P_CONT) pg -= x->back[pg];
    if (x->state[pg] == P_SMALL) {
        i64 c = x->cls[pg];
        i = (off & (PAGE - 1)) * inverse[c] >> 32, size = sizes[c];
        if (i >= count[c]) return false;
    } else size = x->lsize[pg];
    u64 bit = (u64)1 << (i & 63);
    if (!(a->waits[pg][i >> 6] & bit) || !(x->mark[pg][i >> 6] & bit)) return false;
    x->mark[pg][i >> 6] &= ~bit;
    *from = (u64 *)((u8 *)a + pg * PAGE + i * size), *to = *from + size / 8;
    return true;
}

// Frees the blocks of a page that nothing points to. Returns false if none waits there any more.
static bool sweep_page(SArena *a, u64 pg) {
    if (a->a.state[pg] == P_LARGE) {
        u64 size = (a->a.lsize[pg] + PAGE - 1) & ~(PAGE - 1);
        if (!a->a.mark[pg][0]) {
            a->a.mark[pg][0] = 1; // seen: it goes on waiting
            return true;
        }
        a->waits[pg][0] = 0, st_waiting -= size;
        if (a->a.npages != ARENA_PAGES) a->a.free_pages = 1; // store_sweep gives it back
        else a->a.mark[pg][0] = 0, st_used -= size, give_pages(a, pg, size >> PAGE_SHIFT);
        return false;
    }
    i64 c = a->a.cls[pg];
    u64 had = a->live[pg], left = 0, gone = 0;
    for (u64 w = 0; w < 16 && w * 64 < count[c]; w++) {
        u64 waits = a->waits[pg][w];
        if (!waits) continue;
        u64 dead = waits & a->a.mark[pg][w], seen = waits & ~dead;
#ifdef STORE_POISON
        for (u64 d = dead; d; d &= d - 1) memset((u8 *)a + pg * PAGE + (w * 64 + (u64)__builtin_ctzll(d)) * sizes[c], 0xdd, sizes[c]);
#endif
        a->a.mark[pg][w] = (a->a.mark[pg][w] & ~dead) | seen;
        a->waits[pg][w] = seen;
        if (dead && w < a->from[pg]) a->from[pg] = (u8)w;
        gone += (u64)__builtin_popcountll(dead), left += (u64)__builtin_popcountll(seen);
    }
    st_used -= gone * sizes[c], st_waiting -= gone * sizes[c];
    if (gone) a->live[pg] -= (u16)gone, page_lost(a, pg, c, had);
    if (left) return true;
    a->a.pinfo[pg] = 0;
    return false;
}

// Gives the memory of free pages back to the system if they were already free at the last visit. Every collection visits a
// few arenas and makes a few calls, so this takes no time that anybody notices, whatever the size of the tables. With `all`
// every free page goes: there is no room left.
static void give_back(bool all) {
    static i64 at;
    i64 calls = 0, most = all ? INT64_MAX : 32;
    for (i64 k = 0; k < most && k < store_narenas && calls < most; k++) {
        if (++at >= store_narenas) at = 0;
        SArena *a = (SArena *)store_arenas[at];
        if (a->a.npages != ARENA_PAGES || a->a.free_pages < (all ? 1 : 8)) continue;
        for (u64 p = HEAD_PAGES, n; p < ARENA_PAGES && calls < most; p += n) {
            n = 1;
#define GIVE(p) ((a->free[(p) >> 6] & (all ? ~(u64)0 : a->idle[(p) >> 6]) & ~a->given[(p) >> 6]) >> ((p) & 63) & 1)
            if (!GIVE(p)) continue;
            while (p + n < ARENA_PAGES && GIVE(p + n)) n++;
#undef GIVE
            advise(a, p, n, 4, 7); // MADV_DONTNEED, MADV_FREE_REUSABLE
            calls++, st_given += n * PAGE, rt_held -= n * PAGE;
            for (u64 q = p; q < p + n; q++) a->given[q >> 6] |= (u64)1 << (q & 63);
        }
        for (u64 w = 0; w < ARENA_PAGES / 64; w++) a->idle[w] = a->free[w];
    }
}

void store_release(void) { give_back(true); }

void store_sweep(void) {
    SArena *a = with_waiting, *next;
    with_waiting = 0;
    for (; a; a = next) {
        next = a->wnext, a->wlisted = false;
        bool more = false;
        for (u64 w = 0; w < ARENA_PAGES / 64; w++)
            for (u64 pages = a->waiting[w]; pages; pages &= pages - 1) {
                u64 b = (u64)__builtin_ctzll(pages);
                if (sweep_page(a, w * 64 + b)) more = true;
                else a->waiting[w] &= ~((u64)1 << b);
            }
        if (more) {
            a->wlisted = true, a->wnext = with_waiting, with_waiting = a;
        } else if (a->a.npages != ARENA_PAGES) {
            if (a->a.free_pages) free_large(a, HEAD_PAGES);
        } else drop_if_empty(a);
    }
    give_back(false);
}

u64 store_shared, store_shared_free;
u64 store_held(void) { return st_mapped - st_given + store_shared; }
u64 store_used(void) { return st_used; }
u64 store_holes(void) { return st_mapped - st_given - st_used + store_shared_free; } // free, and of the system all the same

void store_stats(void) {
    Str *s = rt_sprintf("tables: %d bytes in rows, values and indexes, %d bytes at most, %d of them wait for a collection, %d bytes of the system\n",
                        (i64)st_used, (i64)st_most, (i64)st_waiting, (i64)(st_mapped - st_given));
    sys_write(2, s->p, s->len);
}
