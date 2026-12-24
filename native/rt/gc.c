// Memory: a mark-and-sweep collector for ordinary programs.
//
// Blocks of up to 8 KB come from 16 KB pages that hold one size each; larger blocks take whole pages.
// Nothing is moved. The collector is conservative: every word of the stack, of the saved registers,
// of the global variables and of every SCAN block that looks like an address inside a block keeps
// that block alive, so compiled code needs no bookkeeping at all. ATOMIC blocks (text, numbers) are
// not read. A collection runs when as much has been allocated as was alive after the last one, or earlier if it
// costs little (MADE_PER_CYCLE), so its cost is proportional to the allocation it follows.
//
// ZEPTO_GC_STATS=1 prints the totals and the pauses to stderr when the program ends (tests/native/leak.sh).
#include "gc.h"
#include "limit.h"
#include "rt.h"
#include "sys.h"

#define HEAD_PAGES 3 // the arena's own table lives in its first pages
#define NCLS 29
#define MAX_SMALL 8192
// How much may be made until the next collection: as much as is alive, or 16 MB. But less if the collection will cost little, because
// little is alive or most of it are texts and numbers, which nobody reads: 16 bytes for every cycle of marking, and at least 8 MB.
#define MIN_HEAP (16ull << 20)
#define LEAST_MADE (8ull << 20)
#define MADE_PER_CYCLE 16
#define GROWING (64ull << 20) // how much later at most, while the heap is being filled
#define SLOT_SHIFT 21 // 2 MB slots relative to heap_lo; every arena is > 2 MB so at most 2 overlap any slot
#define SLOT_N 8192   // covers 16 GB of virtual address span in O(1)
#define SCAN_CHUNK_WORDS 512ull
#define CARRY (1ull << 20) // rt_carry

_Static_assert(sizeof(Arena) <= HEAD_PAGES * PAGE - 8, "Arena exceeds HEAD_PAGES");

// Up to 64 bytes a class for every 8 (the first two are the same: a run of free blocks needs two words), then four between a power of two
// and the next where programs have many blocks, fewer above. All but the powers of two are found by a multiplication.
static const u16 class_size[NCLS] = {16, 16, 24, 32, 40, 48, 56, 64, 80, 96, 112, 128, 160, 192, 224, 256, 320, 384, 448, 512, 640, 768, 1024, 1360, 2048, 2720, 4096, 5456, 8192};
static const u16 class_cnt[NCLS] = {1024, 1024, 682, 512, 409, 341, 292, 256, 204, 170, 146, 128, 102, 85, 73, 64, 51, 42, 36, 32, 25, 21, 16, 12, 8, 6, 4, 3, 2};
static const u8 class_words[NCLS] = {16, 16, 11, 8, 7, 6, 5, 4, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1};
static const u8 class_pinfo[NCLS] = {8, 8, 32, 10, 34, 36, 38, 12, 40, 42, 44, 14, 46, 48, 50, 16, 52, 54, 56, 18, 58, 60, 20, 62, 22, 64, 24, 66, 26};
// Multiplicative inverse + slot count + size for the classes that are no powers of 2.
typedef struct PInfo {
    u32 mul;
    u16 cnt;
    u16 size;
} PInfo;

static const PInfo nonpow2_tab[18] = {
    {178956971u, 682, 24},
    {107374183u, 409, 40},
    {89478486u, 341, 48},
    {76695845u, 292, 56},
    {53687092u, 204, 80},
    {44739243u, 170, 96},
    {38347923u, 146, 112},
    {26843546u, 102, 160},
    {22369622u, 85, 192},
    {19173962u, 73, 224},
    {13421773u, 51, 320},
    {11184811u, 42, 384},
    {9586981u, 36, 448},
    {6710887u, 25, 640},
    {5592406u, 21, 768},
    {3158065u, 12, 1360},
    {1579033u, 6, 2720},
    {787201u, 3, 5456},
};

typedef struct Bump {
    u64 cur, end;
    u64 size; // of the class
    u64 room;
} Bump;

static u8 class_of[MAX_SMALL / 8 + 1]; // by the size in words
static Arena *arenas[MAX_ARENAS]; // of the heap, sorted by address
static i64 narenas;
static Arena *all[2 * MAX_ARENAS]; // with those of the tables, while marking
static i64 nall;
i64 rt_arena_changes;
static i64 all_made; // rt_arena_changes when `all` and the slot table were made
static u64 heap_lo, heap_hi;
static u64 slot_span;
// Direct-mapped 2 MB slot table relative to heap_lo:
//   0 = empty; otherwise (u64)Arena* | flags (bit 0 = 2 overlapping arenas, bit 1 = oversized arena present).
static u64 slot_a[SLOT_N];
// The free blocks of a page lie in runs. The first two words of a run are the next run of its class and the end of this one, both as
// complements, so that the collector never takes them for pointers. rt_alloc cuts blocks from one run after the other, as from a
// new page. The rest of a SCAN run is zero; an ATOMIC one still holds what was there and is zeroed when it is taken.
static u64 *runs[NCLS][2];
#define OF(n) {{.size = n}, {.size = n}}
static Bump bump[NCLS][2] = {OF(16), OF(16), OF(24), OF(32), OF(40), OF(48), OF(56), OF(64), OF(80), OF(96), OF(112), OF(128), OF(160), OF(192), OF(224), OF(256), OF(320), OF(384), OF(448), OF(512), OF(640), OF(768), OF(1024), OF(1360), OF(2048), OF(2720), OF(4096), OF(5456), OF(8192)};
#undef OF
static u64 since_gc, threshold = LEAST_MADE, live_bytes;
static u64 ready; // bytes in free pages that have not gone back to the system
static u64 work, roots_read; // about how many cycles it takes to mark what is alive; bytes of stacks, globals and requests to read
static u64 st_collections, st_allocated, st_mapped, st_max_live;
static u32 st_pauses[40 * 8]; // how many collections took so long: 8 steps for each power of two of nanoseconds
static u64 st_longest, st_paused;
i64 rt_now(void); // wait.c
static u8 *roots[3][2];
static i64 last_changes; // rt_free_block: rt_arena_changes when it found its last arena
static Arena *last_found;
#define NQUIET 8
// What is not read among the global variables, sorted: the tables of the collector itself (0.3 MB), and numbers that can look like
// an address: a quarter of the limit is 0x120000000 where the machine has 24 GB, and there macOS puts the heap.
static u8 *quiet[NQUIET + 1][2];
static u8 *stack_top;
static RtStack *gc_stacks;
static i64 hint; // where the search for a free page starts
u64 rt_held, st_most_held;
// Other processes count in the limit, too (workers.c). rt_others brings what they hold in rt_held up to date. more: what this one is about to
// take; they see it from now on. rt_ask: they shall give back what they do not need, and it waits a moment until rt_held is down to
// `enough`. 0: as much as there is. True, only in main: there is so much room now.
void (*rt_others)(u64 more);
bool (*rt_ask)(u64 enough);
void (*rt_shrink)(void);
static bool saying;          // an error is being written or a change taken back: that may go beyond the limit
static u64 own, coming;      // what only the running route held at the last collection; a large block that is about to be made
void rt_cat_swap(u64 hold[]); // strings.c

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

static void be_quiet(void *from, u64 size) {
    int k = 0;
    while (k < NQUIET && quiet[k][0]) k++;
    for (; k > 0 && quiet[k - 1][0] > (u8 *)from; k--) quiet[k][0] = quiet[k - 1][0], quiet[k][1] = quiet[k - 1][1];
    quiet[k][0] = from, quiet[k][1] = (u8 *)from + size;
}

void rt_gc_init(u8 *globals, u8 *globals_end, u8 *rtdata, u8 *rtdata_end, void *top) {
    roots[0][0] = globals, roots[0][1] = globals_end;
    roots[1][0] = rtdata, roots[1][1] = rtdata_end;
    stack_top = top;
    int c = 0;
    for (int i = 0; i <= MAX_SMALL / 8; i++) {
        if (i == 2 || (u64)i * 8 > class_size[c]) c++;
        class_of[i] = (u8)c;
    }
    memset(quiet, 0, sizeof quiet); // the tests call this again
    be_quiet(arenas, sizeof arenas), be_quiet(all, sizeof all), be_quiet(slot_a, sizeof slot_a), be_quiet(store_arenas, sizeof store_arenas);
    be_quiet(&rt_limit, 8), be_quiet(&rt_limit_one, 8), be_quiet(&rt_limit_grow, 8), be_quiet(&st_allocated, 8);
    rt_limit_init();
}

// --- the limit for memory (limit.c) ---

void (*rt_not_here)(bool room); // workers.h

static void main_instead(void) { // in a reader main has the last word. What the route has here is garbage from now on
    if (rt_not_here && !saying) since_gc = rt_limit, rt_not_here(true);
}

Str *(*rt_full_because)(void);

static _Noreturn void oom(bool limit) { // because of the limit, or the system has no more
    static Str last;
    main_instead();
    if (saying) { // not even for the text
        saying = false, last = (Str){13, (const u8 *)"out of memory"};
        fail(&last);
    }
    saying = true;
    Str *s = limit && rt_full_because ? rt_full_because() : 0;
    if (!s) s = limit ? rt_sprintf("out of memory: the limit is %s", rt_limit_text()) : S("out of memory");
    saying = false;
    fail(s);
}

static _Noreturn void oom_one(void) {
    saying = true;
    Str *s = rt_sprintf("out of memory: one request may hold %s, a quarter of the limit (%s)", rt_size_text(rt_limit_one), rt_limit_text());
    saying = false;
    fail(s);
}

_Noreturn void rt_no_memory(void) { // a table found no room
    main_instead();
    if (rt_held + ARENA_BYTES <= rt_limit_grow) oom(false);
    saying = true;
    Str *s = rt_full_because ? rt_full_because() : 0;
    if (!s) s = rt_sprintf("out of memory: the tables hold %s, and the limit for the whole program is %s", rt_size_text(store_held()), rt_limit_text());
    saying = false;
    fail(s);
}

static void hold(u64 bytes) {
    if ((rt_held += bytes) > st_most_held) st_most_held = rt_held;
}

bool rt_reserve(bool on) { // gives what it was
    bool was = saying;
    saying = on;
    return was;
}

// Is there room for so much more? Whoever takes it says so before looking at the others: of two at the same time none may get it, but never both.
static u64 enough;
static bool promised; // rt_ask has found room, and nobody has looked yet whether it is still there
static void want(u64 bytes, u64 limit) { // what `release` asks the others for
    u64 wanted = bytes + rt_limit / 64; // or the next one would have to ask again
    enough = limit > wanted ? limit - wanted : 0;
}
static bool room(u64 bytes, u64 limit) {
    if (rt_others) rt_others(bytes);
    if (rt_held + bytes <= limit) return promised = false, true;
    if (rt_others) rt_others(0); // it takes nothing
    want(bytes, limit);
    return false;
}

// Who asks for memory. The server and the program itself may have an eighth more than the limit. A route that reads may go on until
// close to that: the last MB, one page for each size of small blocks, and a 64th are for the server. But not in another process: main
// runs it again if it needs so much, and what it holds there above the limit would be missing for the changes.
static int who = RT_PROGRAM;
static bool went_on = true;
void rt_gc_for(int w) { who = w, went_on = w != RT_READS; } // web.c, at each switch
static u64 bound(void) {
    u64 most = rt_limit + rt_limit / 8;
    return !rt_in_route ? most : who == RT_READS && !rt_not_here ? most - rt_limit / 64 - (1 << 20) : rt_limit;
}

// An answer that is ready may go beyond the limit as well, but not all answers together, to clients that do not read them.
bool rt_room_to_answer(void) {
    if (rt_others) rt_others(0);
    return rt_held <= rt_limit + rt_limit / 8 + ARENA_BYTES;
}

// May the heap and the requests have so much more from the system?
static bool within(u64 bytes) {
    do {
        if (room(bytes, bound())) return true;
    } while (rt_limit_look());
    return false;
}
static bool fits(u64 bytes) { return saying || within(bytes); }

static u64 given_in(Arena *a, u64 first, u64 n) {
    u64 k = 0;
    for (u64 p = first; p < first + n; p++) k += a->given[p >> 6] >> (p & 63) & 1;
    return k;
}

static void unmap_heap(Arena *a) {
    if (a == last_found) last_found = 0; // a large block at the same place would be kept by it, and be nobody's: it is read as a root
    st_mapped -= a->npages * PAGE;
    rt_held -= (a->npages - (a->npages == ARENA_PAGES ? given_in(a, 0, ARENA_PAGES) : 0)) * PAGE;
    rt_arena_changes++;
    sys_munmap(a, a->npages * PAGE);
}

// start.c: another program begins in this process.
void rt_gc_leave(void) {
    for (i64 i = 0; i < narenas; i++) sys_munmap(arenas[i], arenas[i]->npages * PAGE);
    if (stack) sys_munmap(stack, stack_cap * sizeof(Item));
}

void rt_gc(void);
static void release(void);

// Near the limit a program could collect again and again for a few blocks each time. worn: collections took a second more than
// all the rest between them, and since the last one little was made or deleted that another could free, so the program is told
// that there is no memory. Any pause ends this.
static i64 gc_debt, gc_ended; // nanoseconds; when the last one ended
static bool worn(void) { return since_gc < rt_limit / 32 && gc_debt - (rt_now() - gc_ended) > 1000000000; }

static bool below(const u64 *limit, u64 over, u64 bytes) { // for the tables
    if (saying) return true;
    for (int tried = 0;;) {
        if (room(bytes, *limit + *limit / 8 * over)) return true;
        if (rt_limit_look()) continue;
        if (tried > 1 && !promised) return false;
        if (tried++) release();
        else if (!worn()) rt_gc();
    }
}

bool rt_room(u64 bytes) { return below(&rt_limit, !rt_in_route, bytes); }

// The start may have an eighth more than the limit, the routes may not: a delete needs a page, and each connection some.
bool rt_room_to_serve(void) {
    for (bool tried = false; rt_held + rt_limit / 32 > rt_limit;) {
        if (rt_limit_look()) continue;
        if (tried) return false;
        rt_gc(), release(), tried = true; // what reading the data has left
    }
    return true;
}

// Rows that went leave holes in pages that others still use. Those pages stay, so the tables can be over their limit for long,
// but what fits into the holes takes nothing from the system and is let in. A few pages of another size are, too.
bool rt_room_to_grow(void) {
    static u64 seen; // store_took when a row was let in last. Not when one was refused: its pages are free now, but no holes
    if (store_took == seen) return true;
    if (!below(&rt_limit_grow, 0, 0) && !(rt_held - store_shared_free <= rt_limit_grow + rt_limit / 32 && store_holes() > rt_limit / 32)) return false;
    seen = store_took;
    return true;
}
void rt_gc_try(void) {
    if (!worn()) rt_gc();
}
void rt_make_room(void) {
    rt_gc_try();
    enough = 0;
    release();
}
u64 rt_made(void) { return st_allocated + since_gc; }

// What the one who asks can still have, in pages that are free or not made yet. A route that stores opens no arena above the limit,
// but what others opened there it may use until all that is in use comes to half the eighth: that stays, and may not take all.
// Pages that have gone back to the system count as not made.
static u64 left(void) {
    u64 used = rt_held - ready, b = bound(), most = rt_in_route && who == RT_STORES ? rt_limit + rt_limit / 16 : b, have = ready + (rt_held < b ? b - rt_held : 0);
    return used >= most ? 0 : most - used < have ? most - used : have;
}
static bool not_for_route(u64 bytes) { return rt_in_route && !saying && rt_held > rt_limit && left() < bytes; }

// Who finds no free page collects. If little is left after that a route or the program fails, or it would collect again for every
// few blocks, and what comes after a caught error would have nothing. But most routes that read need only a few pages, so each of
// them may go on once with what the collection has found, and once more each time that it has waited.
// Those that store may not: they would keep the last free blocks, and nothing would be left for the others.
static bool poor(void) {
    if (!(rt_in_route || who == RT_PROGRAM) || left() >= rt_limit / 64) return false;
    bool was = went_on;
    went_on = true;
    return was;
}

u64 rt_since_gc(void) { return since_gc; }
static void collect(u64 size) { // before a block of this size is made
    coming = size;
    rt_gc();
    coming = 0;
    if (own + size > rt_limit_one && !saying && rt_in_route) oom_one(); // own is 0 outside of a route
}

// thin: its pages count when they are taken. The system gives them only then.
static Arena *new_arena(u64 npages, bool thin) {
    if (narenas == MAX_ARENAS) oom(false);
    u64 size = npages * PAGE;
    Arena *a = sys_mmap(size);
    if (a && npages > ARENA_PAGES && (u64)a >> 32 != ((u64)a + size - 1) >> 32 && size < (u64)1 << 32) {
        // An int of 32 bits in a slot of a stack that held a pointer before looks like k * 2^32 + a small number. It would
        // keep a large block that lies there, and it is found at every collection: take the place beside it.
        Arena *b = sys_mmap(size);
        if (b) sys_munmap(a, size), a = b; // if there is no room for both at once, the first one is good enough
    }
    if (!a) oom(false);
    st_mapped += npages * PAGE;
    hold((thin ? HEAD_PAGES : npages) * PAGE);
    a->base = (u8 *)a;
    a->npages = npages;
    for (int i = 0; i < HEAD_PAGES; i++) a->state[i] = P_HEAD;
    if (npages == ARENA_PAGES) {
        a->free_pages = ARENA_PAGES - HEAD_PAGES;
        a->first_free = HEAD_PAGES;
        if (!thin) ready += (ARENA_PAGES - HEAD_PAGES) * PAGE;
        else
            for (u64 p = HEAD_PAGES; p < ARENA_PAGES; p++) a->given[p >> 6] |= 1ull << (p & 63);
    }
    i64 i = narenas++;
    for (; i > 0 && arenas[i - 1]->base > a->base; i--) arenas[i] = arenas[i - 1];
    arenas[i] = a;
    rt_arena_changes++;
    return a;
}

// take finds n free pages in a row and returns the first (zeroed); 0 if a collection has found free blocks of this small size.
static u8 *take(u64 n, int state, int cls, int kind, Arena **out, u64 *page) {
    int tried = 0;
    for (i64 k = 0; k <= narenas; k++) {
        Arena *a;
        if (k == narenas || not_for_route(n * PAGE)) {
            // Look again after a collection, and after free pages have gone back to the system. If there is room then, but not for
            // a whole arena or not in a row, a thin one has it. So what an error says takes a few pages and no more.
            bool whole = k == narenas && within(ARENA_BYTES);
            if (!whole && (tried < 2 || (promised && !saying))) {
                if (k < narenas) want(n * PAGE, rt_limit);
                if (tried == 0 && !worn()) {
                    collect(0);
                    if (!saying && (rt_shrink || rt_others) && left() < rt_limit / 64) release(); // before anything is refused, all give back what they do not need
                    if (!saying && poor()) oom(true);
                    if (state == P_SMALL && runs[cls][kind]) return 0;
                } else if (!saying) release(), tried = 1;
                tried++, k = -1;
                continue;
            }
            if (!whole && !fits((n + HEAD_PAGES) * PAGE)) oom(true);
            a = new_arena(ARENA_PAGES, !whole);
        } else {
            a = arenas[(hint + k) % narenas];
            if (a->npages != ARENA_PAGES || a->free_pages < n) continue;
        }
        u64 run = 0;
        for (u64 p = a->first_free; p < ARENA_PAGES; p++) {
            run = a->state[p] == P_FREE ? run + 1 : 0;
            if (run == n) {
                u64 first = p + 1 - n, back = given_in(a, first, n);
                if (back) {
                    if (!fits(back * PAGE)) break;
                    hold(back * PAGE);
                    if (rt_os) sys_darwin(75, (i64)(a->base + first * PAGE), (i64)(n * PAGE), 8, 0, 0, 0); // MADV_FREE_REUSE
                }
                u8 head_info = (u8)(state == P_SMALL ? (class_pinfo[cls] | kind) : (2 + kind));
                for (u64 q = first; q <= p; q++) {
                    u64 dbit = 1ull << (q & 63);
                    if (a->dirty[q >> 6] & dbit) {
                        memset(a->base + q * PAGE, 0, PAGE);
                        a->dirty[q >> 6] &= ~dbit;
                    }
                    a->given[q >> 6] &= ~dbit;
                    a->state[q] = (u8)(q == first ? state : P_CONT);
                    a->back[q] = (u16)(q - first);
                    a->cls[q] = (u8)cls, a->atomic[q] = (u8)kind;
                    a->pinfo[q] = q == first ? head_info : 1;
                }
                a->free_pages -= (u16)n, ready -= (n - back) * PAGE;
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
    oom(false);
}

// A block that was counted, but has found its place only after a collection, is neither in live_bytes nor made since.
static void made_after(u64 collections, u64 size) {
    if (st_collections != collections) since_gc += size, st_allocated -= size;
}

static __attribute__((noinline)) void *large_block(u64 size, int kind) {
    kind = kind != 0;
    if (__builtin_expect(size > rt_limit_one, 0)) { // no collection can help
        rt_limit_look();
        if (size > rt_limit_one && rt_in_route && gc_stacks) oom_one();
        if (size > rt_limit + rt_limit / 8) oom(true);
    }
    if (since_gc + size >= threshold) collect(size);
    since_gc += size;
    u64 n = (size + PAGE - 1) >> PAGE_SHIFT, before = st_collections;
    Arena *a;
    u64 page;
    if (n <= ARENA_PAGES / 2) {
        u8 *p = take(n, P_LARGE, 0, kind, &a, &page);
        a->lsize[page] = size;
        made_after(before, size);
        return p;
    }
    n += HEAD_PAGES + (n + HEAD_PAGES == ARENA_PAGES);
    if (!fits(n * PAGE)) {
        collect(size);
        if (!fits(n * PAGE)) release();
        if (!fits(n * PAGE) && promised) release();
        if (!fits(n * PAGE)) oom(true);
    }
    a = new_arena(n, false); // a mapping of its own, given back when the block dies
    a->state[HEAD_PAGES] = P_LARGE, a->atomic[HEAD_PAGES] = (u8)kind, a->lsize[HEAD_PAGES] = size;
    a->pinfo[HEAD_PAGES] = (u8)(2 + kind);
    made_after(before, size);
    return a->base + HEAD_PAGES * PAGE;
}

// The frames from here to rt_gc have places that the compiler leaves unwritten (to align, or for a later branch), and the collector reads
// them all. What an older call has left there must not keep a large block alive: "a pointer" can also be the address behind a block, less 1.
void rt_clean_below(void); // sys_arm64.h, sys_x86.h: 512 bytes, from its own stack pointer down. In C it had gaps, by the compiler's choice
static __attribute__((noinline)) void *large(u64 size, int kind) {
    if (size >= 1 << 16 || since_gc + size >= threshold) rt_clean_below();
    return large_block(size, kind);
}

// next_run, refill and alloc_slow are not static: rt_alloc is inlined into programs too (release/rt_inline.sh)
__attribute__((noinline)) void *next_run(u64 c, u64 k) {
    u64 *r = runs[c][k], end = ~r[1], sz = class_size[c];
    runs[c][k] = (u64 *)~r[0];
    since_gc += end - (u64)r;
    if (k) memset(r, 0, end - (u64)r);
    else r[0] = r[1] = 0;
    bump[c][k].cur = (u64)r + sz, bump[c][k].end = end;
    return r;
}

__attribute__((noinline)) void *refill(int c, int kind) {
    if (since_gc >= threshold) {
        collect(0);
        if (runs[c][kind]) return next_run((u64)c, (u64)kind);
    }
    Arena *a;
    u64 page;
    u8 *p = take(1, P_SMALL, c, kind, &a, &page);
    if (!p) return next_run((u64)c, (u64)kind);
    u64 sz = class_size[c];
    u64 bytes = (u64)class_cnt[c] * sz;
    since_gc += bytes;
    bump[c][kind].cur = (u64)p + sz;
    bump[c][kind].end = (u64)p + bytes;
    return p;
}

static void given_back(u64 size) { // no garbage for the next collection, but made it was (rt_made)
    if (size > since_gc) size = since_gc;
    since_gc -= size, st_allocated += size;
}

// rt_free gives a block back at once, without a collection. Only for what nothing else can still use: the buffer of a sort, the data
// of a list or a map that has just moved to a larger block. size is what rt_alloc was asked for. If p is not the beginning of
// such a block of the heap (the data can lie behind the header of its list, in the memory of a request, in the row of a
// table, or pop(0) has moved it on), nothing happens.
void rt_free_block(void *p, u64 size) {
    if (rt_in_arena(p)) return;
    Arena *a = 0;
    if (last_found && (u64)p - (u64)last_found < ARENA_BYTES && last_changes == rt_arena_changes) a = last_found;
    else {
        i64 lo = 0, hi = narenas - 1;
        while (lo < hi) { // the last arena that starts at or before p
            i64 mid = (lo + hi + 1) >> 1;
            if ((u64)arenas[mid] <= (u64)p) lo = mid;
            else hi = mid - 1;
        }
        if (hi < 0 || (u64)p - (u64)arenas[lo] >= arenas[lo]->npages * PAGE) return;
        a = arenas[lo];
        if (a->npages != ARENA_PAGES) { // a mapping of its own
            if ((u64)p != (u64)a + HEAD_PAGES * PAGE || a->lsize[HEAD_PAGES] != size) return;
            for (narenas--; lo < narenas; lo++) arenas[lo] = arenas[lo + 1];
            unmap_heap(a);
            hint = 0;
            given_back(size);
            return;
        }
        last_found = a, last_changes = rt_arena_changes;
    }
    u64 off = (u64)p - (u64)a, pg = off >> PAGE_SHIFT;
    off &= PAGE - 1;
    if (a->state[pg] == P_LARGE) {
        if (off || a->lsize[pg] != size) return;
        u64 n = (size + PAGE - 1) >> PAGE_SHIFT;
        for (u64 q = pg; q < pg + n; q++) {
            a->dirty[q >> 6] |= 1ull << (q & 63);
            a->state[q] = P_FREE;
            a->pinfo[q] = 0;
        }
        a->free_pages += (u16)n, ready += n * PAGE;
        if (pg < a->first_free) a->first_free = (u16)pg;
    } else {
        if (a->state[pg] != P_SMALL || size > MAX_SMALL || a->cls[pg] != class_of[(size + 7) >> 3]) return;
        u64 c = a->cls[pg], k = a->atomic[pg], sz = class_size[c];
        if ((u32)off % (u32)sz) return;
        u64 *r = p;
        if (!k) memset(r + 2, 0, sz - 16);
        r[0] = ~(u64)runs[c][k], r[1] = ~((u64)p + sz);
        runs[c][k] = r;
        size = sz;
    }
    given_back(size);
}

// --- for lists whose elements lie side by side (flat.c), and which are therefore large ---

static Arena *arena_of(void *p) { // as in rt_free_block; 0 if p does not lie in the heap
    if (rt_in_arena(p)) return 0;
    i64 lo = 0, hi = narenas - 1;
    while (lo < hi) {
        i64 mid = (lo + hi + 1) >> 1;
        if ((u64)arenas[mid] <= (u64)p) lo = mid;
        else hi = mid - 1;
    }
    return hi < 0 || (u64)p - (u64)arenas[lo] >= arenas[lo]->npages * PAGE ? 0 : arenas[lo];
}

// The beginning of the block of the heap that p points into: for a list whose data pop(0) has moved on. p itself, if it lies in
// no block that rt_free could give back.
void *rt_begins(void *p) {
    Arena *a = arena_of(p);
    if (!a) return p;
    if (a->npages != ARENA_PAGES) return (u8 *)a + HEAD_PAGES * PAGE; // a mapping of its own
    u64 off = (u64)p - (u64)a, pg = off >> PAGE_SHIFT;
    if (a->state[pg] == P_SMALL) return (u8 *)p - (u32)(off & (PAGE - 1)) % (u32)class_size[a->cls[pg]];
    if (a->state[pg] == P_CONT) pg -= a->back[pg];
    return a->state[pg] == P_LARGE ? (u8 *)a + (pg << PAGE_SHIFT) : p;
}

static bool all_free(Arena *a, u64 from, u64 to) {
    for (u64 q = from; q < to; q++)
        if (a->state[q] != P_FREE || a->given[q >> 6] >> (q & 63) & 1) return false;
    return true;
}

// rt_extend makes the block p of `size` bytes (what rt_alloc was asked for) `want` bytes long where it stands, if it has whole pages and
// those behind it are free. The new bytes are zero. A collection that is due comes first, as in rt_alloc; it finds more free pages, never fewer.
bool rt_extend(void *p, u64 size, u64 want) {
    if (size <= MAX_SMALL || want > rt_limit_one) return false;
    Arena *a = arena_of(p);
    if (!a || a->npages != ARENA_PAGES) return false;
    u64 off = (u64)p - (u64)a, pg = off >> PAGE_SHIFT;
    if (off & (PAGE - 1) || a->state[pg] != P_LARGE || a->lsize[pg] != size) return false;
    u64 from = pg + ((size + PAGE - 1) >> PAGE_SHIFT), to = pg + ((want + PAGE - 1) >> PAGE_SHIFT);
    if (to > ARENA_PAGES || !all_free(a, from, to)) return false;
    if (since_gc + (want - size) >= threshold) collect(want - size);
    if (not_for_route((to - from) * PAGE)) return false;
    for (u64 q = from; q < to; q++) { // as in take
        u64 dbit = 1ull << (q & 63);
        if (a->dirty[q >> 6] & dbit) {
            memset(a->base + q * PAGE, 0, PAGE);
            a->dirty[q >> 6] &= ~dbit;
        }
        a->state[q] = P_CONT, a->back[q] = (u16)(q - pg);
        a->cls[q] = 0, a->atomic[q] = a->atomic[pg];
        a->pinfo[q] = 1;
    }
    a->free_pages -= (u16)(to - from), ready -= (to - from) * PAGE;
    if (a->first_free >= from && a->first_free < to) {
        while (to < ARENA_PAGES && a->state[to] != P_FREE) to++;
        a->first_free = (u16)to;
    }
    a->lsize[pg] = want;
    since_gc += want - size;
    return true;
}

// rt_carry copies n bytes from p to another block and gives the block of p, of `size` bytes, back. One with a mapping of its own goes back to
// the system piece by piece on the way, so that both are never in memory as a whole. (A smaller one stays in the heap: the next list of this
// length would only have to fetch its pages again.)
void rt_carry(void *to, void *p, u64 n, u64 size) {
    Arena *a = n > CARRY ? arena_of(p) : 0;
    u64 k = 0;
    if (a && a->npages != ARENA_PAGES && (u64)p == (u64)a + HEAD_PAGES * PAGE && a->lsize[HEAD_PAGES] == size) {
        for (; n - k > CARRY; k += CARRY) {
            memcpy((u8 *)to + k, (u8 *)p + k, CARRY);
            sys_munmap((u8 *)p + k, CARRY);
        }
    }
    memcpy((u8 *)to + k, (u8 *)p + k, n - k);
    rt_free(p, size); // unmaps the whole mapping, with the holes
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
#define AR_N 64
#define AR_SIZE ((u64)64 << 20)
#define AR_MAX_BLOCK ((u64)1 << 20)
#define AR_KEEP ((u64)1 << 20)
bool rt_arena_on;
i64 rt_arena_cur = -1;
static u8 *ar_base; // AR_N * AR_SIZE bytes
static u64 ar_used[AR_N], ar_top[AR_N]; // bytes used; the highest that is resident
static bool ar_held[AR_N];

bool rt_in_arena(const void *p) { return ar_base && (u64)p - (u64)ar_base < AR_N * AR_SIZE; }

// Shared tables may fill all but a sixteenth of the limit (view.c): then a request has only what it uses. (To give all of it back after each
// request would cost a third more for one that makes 100 KB; whoever finds no room asks for it: release.)
static bool narrow(void) { return store_shared && rt_held > rt_limit_grow; }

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
        rt_held -= ar_top[h] - AR_KEEP, ar_top[h] = AR_KEEP;
    }
    ar_used[h] = 0, ar_held[h] = false;
    if (rt_arena_cur == h) rt_arena_cur = -1;
}

// May this request hold so much more? Only a collection looks at that (collect). Where one is due with a block of this size, and what
// is alive in the whole program does not answer it, it runs here instead of there: it measures what is held by this request alone.
static bool share_has(u64 bytes) {
    if (bytes > rt_limit_one) return false;
    if (since_gc + bytes < threshold) return true;
    i64 cur = rt_arena_on ? rt_arena_cur : -1;
    if (live_bytes + since_gc + (cur < 0 ? 0 : ar_used[cur]) + bytes <= rt_limit_one) return true;
    coming = bytes;
    rt_gc();
    coming = 0;
    return own + bytes <= rt_limit_one; // own is 0 if nobody holds so much
}

// For a block that only makes something faster: would rt_alloc(bytes) succeed? It asks for a little more than that, so it says no
// before the memory is really full. A block below 1 MB is not worth the question.
bool rt_plenty(u64 bytes) {
    if (bytes < 1 << 20) return true;
    if (rt_others) rt_others(0);
    do {
        if (rt_held + bytes + ARENA_BYTES + rt_limit / 32 <= bound() && (!rt_in_route || share_has(bytes))) return true;
    } while (rt_limit_look());
    return false;
}

// The current request goes on beyond what its arena ever had: the system is asked in steps of 1 MB. An arena frees nothing,
// so all of it counts as held, garbage too: it may be a quarter of what the request may have, then the heap goes on.
static bool arena_grow(i64 h, u64 used) {
    if (used > rt_limit_one / 4) rt_limit_look();
    if (used > rt_limit_one / 4) return false;
    u64 step = narrow() ? AR_KEEP / 16 : AR_KEEP, top = (used + step - 1) & ~(step - 1);
    if (!fits(top - ar_top[h])) return false;
    hold(top - ar_top[h]);
    ar_top[h] = top;
    return true;
}

u64 rt_gives(u64 size) {
    return rt_arena_on ? size : size <= MAX_SMALL ? class_size[class_of[(size + 7) >> 3]] : (size + PAGE - 1) & ~(u64)(PAGE - 1);
}

static void *alloc_heap(u64 size, int kind) {
    if (size > MAX_SMALL) return large(size, kind);
    u64 c = class_of[(size + 7) >> 3];
    u64 k = kind != 0;
    u64 sz = class_size[c];
    Bump *b = &bump[c][k];
    u64 p = b->cur;
    u64 next = p + sz;
    if (next <= b->end) {
        b->cur = next;
        return (void *)p;
    }
    if (runs[c][k]) return next_run(c, k);
    return refill((int)c, (int)k);
}

static __attribute__((noinline)) void *arena_more(u64 size, int kind) {
    i64 h = rt_arena_cur;
    u64 u = ar_used[h], used = u + ((size + 15) & ~(u64)15);
    if (used > AR_SIZE || !arena_grow(h, used)) return alloc_heap(size, kind);
    ar_used[h] = used;
    return ar_base + (u64)h * AR_SIZE + u;
}

// Nothing here may be more than a last call: a route that reads comes through here for every block.
__attribute__((noinline)) void *alloc_slow(u64 size, int kind) {
    i64 h = rt_arena_cur;
    if (rt_arena_on && size <= AR_MAX_BLOCK && h >= 0) {
        u64 u = ar_used[h], used = u + ((size + 15) & ~(u64)15);
        if (__builtin_expect(used > ar_top[h], 0)) return arena_more(size, kind);
        ar_used[h] = used;
        return ar_base + (u64)h * AR_SIZE + u;
    }
    return alloc_heap(size, kind);
}

#ifdef ZEPTO_RUNTIME_TESTS
extern struct TryFrame *rt_try_top;
#endif

void *rt_alloc(u64 size, int kind) {
#ifdef ZEPTO_RUNTIME_TESTS // without memory it would end the service, so it ends it always
    if (rt_in_route && !rt_try_top) rt_in_route = false, fail(str_c("a route allocates outside of its frame"));
#endif
    u64 sm1 = size - 1, c = sm1 >> 3;
    if (__builtin_expect((int)rt_arena_on | (sm1 >= 64), 0)) {
        if (__builtin_expect((int)rt_arena_on | (sm1 >= MAX_SMALL), 0))
            return alloc_slow(size, kind);
        c = class_of[c + 1];
    }
    u64 k = kind != 0;
    Bump *b = &bump[c][k];
    u64 p = b->cur;
    u64 next = p + (__builtin_constant_p(size) && sm1 < 64 ? sm1 < 16 ? 16 : (sm1 | 7) + 1 : b->size);
    if (__builtin_expect(next <= LONE(b->end), 1)) {
        b->cur = next;
        return (void *)p;
    }
    if (runs[c][k]) return next_run(c, k);
    return refill((int)c, (int)k);
}

// --- collection ---

static __attribute__((noinline, cold)) void push_grow(void) {
    u64 cap = stack_cap ? stack_cap * 2 : 1 << 16;
    Item *s = sys_mmap(cap * sizeof(Item));
    if (!s) oom(false);
    if (stack) {
        memcpy(s, stack, stack_n * sizeof(Item));
        sys_munmap(stack, stack_cap * sizeof(Item));
    }
    stack = s, stack_cap = cap;
}

static __attribute__((noinline)) Arena *find_arena_slow(u64 w) {
    i64 lo = 0, hi = nall - 1;
    while (lo < hi) { // the last arena that starts at or before w
        i64 mid = (lo + hi + 1) >> 1;
        if ((u64)all[mid] <= w) lo = mid;
        else hi = mid - 1;
    }
    Arena *a = all[lo];
    return (w - (u64)a < a->npages * PAGE) ? a : 0;
}

// The entries behind the end still name arenas that are gone. The collector would take one for a pointer into whatever
// lies at that address now, and a large block there, with all that it reaches, would stay for ever.
static void clear_behind(Arena **list, i64 n, i64 size) {
    for (; n < size && list[n]; n++) list[n] = 0;
}

static void build_slot_table(void) {
    if (all_made == rt_arena_changes) return;
    all_made = rt_arena_changes;
    memset(slot_a, 0, (slot_span < SLOT_N ? slot_span : SLOT_N) * sizeof(u64));
    clear_behind(arenas, narenas, MAX_ARENAS), clear_behind(store_arenas, store_narenas, MAX_ARENAS);
    nall = 0;
    for (i64 i = 0, k = 0; i < narenas || k < store_narenas;)
        all[nall++] = k == store_narenas || (i < narenas && arenas[i] < store_arenas[k]) ? arenas[i++] : store_arenas[k++];
    clear_behind(all, nall, 2 * MAX_ARENAS);
    heap_lo = nall ? (u64)all[0] : 0;
    heap_hi = nall ? (u64)all[nall - 1] + all[nall - 1]->npages * PAGE : 0;
    if (nall == 0) {
        slot_span = 0;
        return;
    }
    u64 lo = heap_lo;
    u64 span = ((heap_hi - lo - 1) >> SLOT_SHIFT) + 1;
    slot_span = span;
    if (span > SLOT_N) return;
    for (i64 k = 0; k < nall; k++) {
        Arena *a = all[k];
        a->prev = k > 0 ? all[k - 1] : 0;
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

// The word _w = *p comes from the words up to end. The texts of a split lie many to a block, and the list has them one after
// the other: where a block of 1 KB or more without pointers is marked already, the next words that point into it are passed over.
// Blocks are aligned from the start of the arena on, which itself is aligned to a page of the system only.
#define MARK_REGULAR_ARENA(_a, _off, PUSH_SMALL_) do { \
    u64 _pg = (_off) >> PAGE_SHIFT; \
    u8 _info = (_a)->pinfo[_pg]; \
    if (__builtin_expect((u32)(_info - 8u) < 20u, 1)) { \
        u32 _sh = (u32)_info >> 1; \
        u64 _i = ((_off) & (PAGE - 1)) >> _sh; \
        u64 _bit = 1ull << (_i & 63); \
        u64 *_mw = &(_a)->mark[_pg][_i >> 6]; \
        if (*_mw & _bit) { \
            if (_info > 20 && (_info & 1)) \
                while (p + 1 < end && ((p[1] - (u64)(_a)) ^ (_off)) >> _sh == 0) p++; \
            break; \
        } \
        *_mw |= _bit; \
        if (!(_info & 1)) { \
            u64 _sz = 1ull << _sh; \
            u8 *_obj = (u8 *)(_a) + ((_off) & ~(_sz - 1)); \
            PUSH_SMALL_((u64 *)_obj, (u64 *)(_obj + _sz)); \
        } \
    } else if (_info >= 32) { \
        if (__builtin_expect(_info == P_WAITS, 0)) { \
            u64 *_from, *_to; \
            if (store_mark(_a, _off, &_from, &_to)) PUSH_RANGE(_from, _to); \
            break; \
        } \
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
    if ((_a)->store) { \
        u64 *_from, *_to; \
        if (store_mark(_a, _off, &_from, &_to)) PUSH_RANGE(_from, _to); \
        break; \
    } \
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
    roots_read += (u64)(to - from);
    u64 lo = heap_lo, span = heap_hi - lo;
    if (span == 0) return;
    u64 *p = (u64 *)((u64)from & ~7ull), *end = (u64 *)((u64)to & ~7ull);
    Item *st = stack;
    u64 sn = stack_n, sc = stack_cap;
    if (__builtin_expect(slot_span <= SLOT_N, 1)) {
        const u64 *sa = slot_a;
        for (; p < end; p++) {
            MARK_WORD_FAST(*p, PUSH_RANGE);
        }
    } else {
        for (; p < end; p++) {
            MARK_WORD_SLOW(*p, PUSH_RANGE);
        }
    }
    stack_n = sn;
}

static void scan_roots(u8 *from, u8 *to) { // without what is quiet
    for (int i = 0; quiet[i][0]; i++) {
        if (quiet[i][0] < from || quiet[i][1] > to) continue;
        scan(from, quiet[i][0]);
        from = quiet[i][1];
    }
    scan(from, to);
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

// The first of the bits i to n - 1 that is set, or with flip = ~0 that is not; n if there is none.
static inline u64 next_bit(const u64 *bits, u64 i, u64 n, u64 flip) {
    u64 w = (bits[i >> 6] ^ flip) >> (i & 63);
    if (w) i += (u64)__builtin_ctzll(w);
    else
        for (i = (i | 63) + 1; i < n; i += 64)
            if ((w = bits[i >> 6] ^ flip)) {
                i += (u64)__builtin_ctzll(w);
                break;
            }
    return i < n ? i : n;
}

static u64 to_mark(u64 size, bool atomic) { return atomic ? 8 : 4 + size / 2; } // cycles for one block, measured on an Apple M5

static void sweep(void) {
    u64 *tail[NCLS][2]; // the runs of a class stand in the order of their addresses
    for (int c = 0; c < NCLS; c++) runs[c][0] = runs[c][1] = tail[c][0] = tail[c][1] = 0;
    live_bytes = 0, work = roots_read / 2;
    i64 empty_count = 0;
    i64 out_n = 0;
    for (i64 k = 0; k < narenas; k++) {
        Arena *a = arenas[k];
        if (a->npages != ARENA_PAGES) { // one large block
            if (a->mark[HEAD_PAGES][0]) {
                a->mark[HEAD_PAGES][0] = 0;
                live_bytes += a->lsize[HEAD_PAGES];
                work += to_mark(a->lsize[HEAD_PAGES], a->atomic[HEAD_PAGES]);
                arenas[out_n++] = a;
            } else unmap_heap(a);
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
                    work += to_mark(a->lsize[pg], a->atomic[pg]);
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
            work += alive * to_mark(size, kind);
            if (alive == n) {
                for (u64 w = 0; w < nwords; w++) mw[w] = 0;
                continue;
            }
            for (u64 i = 0; (i = next_bit(mw, i, n, ~0ull)) < n;) {
                u64 to = next_bit(mw, i, n, 0);
                u64 *run = (u64 *)(page + i * size), end = (u64)page + to * size;
                if (!kind) memset(run + 2, 0, end - (u64)run - 16);
                run[0] = ~0ull, run[1] = ~end;
                if (tail[c][kind]) tail[c][kind][0] = ~(u64)run;
                else runs[c][kind] = run;
                tail[c][kind] = run;
                i = to;
            }
            for (u64 w = 0; w < nwords; w++) mw[w] = 0;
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
                } else unmap_heap(a);
            } else {
                arenas[out2++] = a;
            }
        }
        narenas = out2;
    }
    hint = 0, ready = 0;
    for (i64 k = 0; k < narenas; k++)
        if (arenas[k]->npages == ARENA_PAGES) ready += (arenas[k]->free_pages - given_in(arenas[k], 0, ARENA_PAGES)) * PAGE;
}

// Gives back to the system what lies free since the last collection: there is no room, and something else needs it.
static void release(void) {
    i64 out = 0;
    for (i64 k = 0; k < narenas; k++) {
        Arena *a = arenas[k];
        if (a->npages == ARENA_PAGES && a->free_pages == ARENA_PAGES - HEAD_PAGES) {
            unmap_heap(a);
            continue;
        }
        arenas[out++] = a;
        if (a->npages != ARENA_PAGES || !a->free_pages) continue;
        for (u64 p = HEAD_PAGES, n; p < ARENA_PAGES; p += n) {
            n = 1;
#define GIVE(p) (a->state[p] == P_FREE && !(a->given[(p) >> 6] >> ((p) & 63) & 1))
            if (!GIVE(p)) continue;
            while (p + n < ARENA_PAGES && GIVE(p + n)) n++;
#undef GIVE
            sys_call(233, 75, (i64)(a->base + p * PAGE), (i64)(n * PAGE), rt_os ? 7 : 4, 0, 0, 0); // MADV_FREE_REUSABLE, MADV_DONTNEED
            rt_held -= n * PAGE;
            for (u64 q = p; q < p + n; q++) a->given[q >> 6] |= 1ull << (q & 63); // still dirty: macOS and QEMU keep what was there
        }
    }
    narenas = out, hint = 0, ready = 0;
    for (i64 h = 0; h < AR_N; h++)
        if (!ar_held[h] && ar_top[h]) {
            sys_call(233, 75, (i64)(ar_base + h * AR_SIZE), (i64)ar_top[h], 4, 0, 0, 0);
            rt_held -= ar_top[h], ar_top[h] = 0;
        }
    store_release();
    if (rt_shrink) rt_shrink();
    if (rt_ask) promised = rt_ask(enough) && !promised; // somebody else may take the room before this one looks: then it asks once more
}

static void drain(void) {
    if (stack_n == 0) return;
    if (__builtin_expect(slot_span <= SLOT_N, 1)) drain_mark_fast();
    else drain_mark_slow();
}

static u64 marked(void) { // the bytes of the heap that are marked so far
    u64 sum = 0;
    for (i64 k = 0; k < narenas; k++) {
        Arena *a = arenas[k];
        for (u64 pg = HEAD_PAGES; pg < (a->npages == ARENA_PAGES ? ARENA_PAGES : HEAD_PAGES + 1); pg++) {
            if (a->state[pg] == P_LARGE) sum += (a->mark[pg][0] & 1) * a->lsize[pg];
            if (a->state[pg] != P_SMALL) continue;
            u64 n = 0;
            for (u64 w = 0; w < class_words[a->cls[pg]]; w++) n += (u64)__builtin_popcountll(a->mark[pg][w]);
            sum += n * class_size[a->cls[pg]];
        }
    }
    return sum;
}

static bool unreached(u64 p) { // the beginning of a block of the heap that no mark was set for
    if (p < heap_lo || p >= heap_hi) return false;
    Arena *a = find_arena_slow(p);
    if (!a || a->store) return false;
    u64 off = p - (u64)a, pg = a->npages == ARENA_PAGES ? off >> PAGE_SHIFT : HEAD_PAGES, i = 0;
    if (a->state[pg] == P_SMALL) i = (off & (PAGE - 1)) / class_size[a->cls[pg]];
    return !(a->mark[pg][i >> 6] >> (i & 63) & 1);
}

void (*rt_gc_more)(void);
void rt_gc_scan(void *from, void *to) { scan(from, to); }

void (*rt_gc_dead)(void); // everything that is alive has been found, and nothing has been freed yet

void rt_gc_owe(u64 bytes) { since_gc += bytes; }
void rt_gc_poll(void) {
    if (since_gc >= threshold) rt_gc();
}

// rt_gc_from is called by rt_gc with the callee-saved registers stored at sp.
__attribute__((used)) void rt_gc_from(u8 *sp) {
    i64 began = rt_now();
    rt_limit_look();
    st_collections++;
    for (int c = 0; c < NCLS; c++) {
        for (int k = 0; k < 2; k++) {
            since_gc -= bump[c][k].end - bump[c][k].cur;
            bump[c][k].cur = bump[c][k].end = 0;
            runs[c][k] = 0;
        }
    }
    st_allocated += since_gc;
    u64 made = since_gc, before = live_bytes;
    build_slot_table();
    roots_read = 0;
    // If the route that runs could hold more than one request may, everything else is marked first: what its stack and its
    // arena reach after that is held by this request alone.
    i64 cur = rt_arena_on ? rt_arena_cur : -1;
    bool one = rt_in_route && gc_stacks && st_mapped + coming + (cur < 0 ? 0 : ar_used[cur]) > rt_limit_one;
    u64 cat[8], others = 0;
    rt_cat_swap(cat); // the buffers of s += x live as long as a string in them
    if (!one && stack_top && sp < stack_top) scan(sp, stack_top);
    for (RtStack *s = gc_stacks; s; s = s->next)
        if (s->saved_sp && (u8 *)s->saved_sp < s->hi && !(one && s->hi == stack_top)) scan((u8 *)s->saved_sp, s->hi);
    for (int i = 0; i < 2; i++) scan_roots(roots[i][0], roots[i][1]);
    for (i64 h = 0; h < AR_N; h++) // the memory of the requests that are held
        if (ar_held[h] && !(one && h == cur)) scan(ar_base + h * AR_SIZE, ar_base + h * AR_SIZE + ar_used[h]);
    if (rt_gc_more) rt_gc_more();
    drain();
    own = 0;
    if (one) {
        others = marked();
        scan(sp, stack_top);
        if (cur >= 0) scan(ar_base + cur * AR_SIZE, ar_base + cur * AR_SIZE + ar_used[cur]);
        drain();
        own = marked() - others + (cur < 0 ? 0 : ar_used[cur]);
    }
    for (int i = 0; i < 8; i++)
        if (unreached(cat[i])) cat[i] = 0;
    rt_cat_swap(cat);
    if (stack_cap > (1 << 16)) {
        sys_munmap(stack, stack_cap * sizeof(Item));
        stack = 0, stack_cap = 0;
    }
    if (rt_gc_dead) rt_gc_dead();
    sweep();
    store_sweep();
    if (live_bytes > st_max_live) st_max_live = live_bytes;
    threshold = live_bytes > MIN_HEAP ? live_bytes : MIN_HEAP;
    if (threshold > work * MADE_PER_CYCLE) threshold = work * MADE_PER_CYCLE > LEAST_MADE ? work * MADE_PER_CYCLE : LEAST_MADE;
    // Where more than half of what was made is still alive, the heap is being filled, and the next collection would find little to
    // free as well: it comes later, but after GROWING more at most, so that a large heap does not take much more memory. A small
    // one would only take more: marking it costs nothing.
    if (live_bytes > 2 * MIN_HEAP && live_bytes > before && live_bytes - before > made / 2) threshold += threshold < GROWING ? threshold : GROWING;
    // What the request may still take, so that it is stopped in time, but at least an eighth of its share. If nobody has
    // measured what it holds, it can be all that is alive.
    u64 holds = one || !rt_in_route ? own : live_bytes, left = holds < rt_limit_one / 8 * 7 ? rt_limit_one - holds : rt_limit_one / 8;
    if (threshold > left) threshold = left;
    since_gc = 0;
    i64 since = began - gc_ended;
    gc_ended = rt_now();
    u64 took = (u64)(gc_ended - began) | 8;
    gc_debt = (gc_debt > since ? gc_debt - since : 0) + (i64)took;
    if (gc_debt > 1100000000) gc_debt = 1100000000;
    i64 e = 63 - __builtin_clzll(took), b = (e - 3) * 8 + (i64)(took >> (e - 3) & 7);
    st_pauses[b < 40 * 8 ? b : 40 * 8 - 1]++;
    st_paused += took;
    if (took > st_longest) st_longest = took;
}

// The time that q thousandths of the collections did not exceed, in nanoseconds.
static i64 pause_at(u64 q) {
    u64 seen = 0;
    for (i64 b = 0; b < 40 * 8; b++)
        if ((seen += st_pauses[b]) * 1000 >= st_collections * q) return (i64)((8 + (u64)(b & 7) + 1) << (b >> 3)) - 1;
    return (i64)st_longest;
}

__asm__(CPU_GC_ASM); // rt_gc: sys_arm64.h, sys_x86.h

void rt_gc_stats(void) {
    rt_gc();
    Str *s = rt_sprintf("gc: %d collections, %d bytes allocated, %d bytes alive at most after a collection, %d bytes alive at the end, %d bytes mapped\n",
                        (i64)st_collections, (i64)st_allocated, (i64)st_max_live, (i64)live_bytes, (i64)st_mapped);
    sys_write(2, s->p, s->len);
    s = rt_sprintf("pauses: longest %d ns, p99 %d ns, p50 %d ns, all %d ns\n", (i64)st_longest, pause_at(990), pause_at(500), (i64)st_paused);
    sys_write(2, s->p, s->len);
    s = rt_sprintf("limit: %s; %d bytes of the system at most\n", rt_limit_text(), (i64)st_most_held);
    sys_write(2, s->p, s->len);
    store_stats();
}
