// Memory: a mark-and-sweep collector for ordinary programs.
//
// Blocks of up to 4 KB come from 16 KB pages that hold one size each; larger blocks take whole pages.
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
#define ARENA_PAGES 256
#define HEAD_PAGES 3 // the arena's own table lives in its first pages
#define MAX_ARENAS 8192
#define NCLS 14
#define MAX_SMALL 4096
#define MIN_HEAP (16ull << 20)

enum { P_FREE, P_SMALL, P_LARGE, P_CONT, P_HEAD };

typedef struct Arena {
    u8 *base;
    u64 npages;
    u8 state[ARENA_PAGES];
    u8 cls[ARENA_PAGES];
    u8 atomic[ARENA_PAGES];
    u16 back[ARENA_PAGES];  // P_CONT: pages back to the first page of the block
    u64 lsize[ARENA_PAGES]; // P_LARGE: bytes
    u64 mark[ARENA_PAGES][16];
} Arena;

static const u16 class_size[NCLS] = {16, 32, 48, 64, 96, 128, 192, 256, 384, 512, 768, 1024, 2048, 4096};
static u8 class_of[MAX_SMALL / 16 + 1];
static Arena *arenas[MAX_ARENAS]; // sorted by address
static i64 narenas;
static u64 heap_lo, heap_hi;
static void *freelist[NCLS][2];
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
    u8 *p;
    u64 size;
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
        class_of[i] = c;
    }
}

static _Noreturn void oom(void) { failc("out of memory"); }

static Arena *new_arena(u64 npages) {
    if (narenas == MAX_ARENAS) oom();
    Arena *a = sys_mmap(npages * PAGE);
    if (!a) oom();
    st_mapped += npages * PAGE;
    a->base = (u8 *)a;
    a->npages = npages;
    for (int i = 0; i < HEAD_PAGES; i++) a->state[i] = P_HEAD;
    i64 i = narenas++;
    for (; i > 0 && arenas[i - 1]->base > a->base; i--) arenas[i] = arenas[i - 1];
    arenas[i] = a;
    if (!heap_lo || (u64)a->base < heap_lo) heap_lo = (u64)a->base;
    if ((u64)a->base + npages * PAGE > heap_hi) heap_hi = (u64)a->base + npages * PAGE;
    return a;
}

// take finds n free pages in a row and returns the first.
static u8 *take(u64 n, int state, int cls, int kind, Arena **out, u64 *page) {
    for (i64 k = 0; k <= narenas; k++) {
        Arena *a;
        if (k == narenas) {
            a = new_arena(ARENA_PAGES);
        } else {
            a = arenas[(hint + k) % narenas];
            if (a->npages != ARENA_PAGES) continue;
        }
        u64 run = 0;
        for (u64 p = HEAD_PAGES; p < ARENA_PAGES; p++) {
            run = a->state[p] == P_FREE ? run + 1 : 0;
            if (run == n) {
                u64 first = p + 1 - n;
                for (u64 q = first; q <= p; q++) {
                    a->state[q] = q == first ? state : P_CONT;
                    a->back[q] = q - first;
                    a->cls[q] = cls, a->atomic[q] = kind;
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

static void *large(u64 size, int kind) {
    if (since_gc + size >= threshold) rt_gc();
    since_gc += size, st_allocated += size;
    u64 n = (size + PAGE - 1) / PAGE;
    Arena *a;
    u64 page;
    if (n <= ARENA_PAGES / 2) {
        u8 *p = take(n, P_LARGE, 0, kind, &a, &page);
        a->lsize[page] = size;
        return p;
    }
    a = new_arena(n + HEAD_PAGES + (n + HEAD_PAGES == ARENA_PAGES)); // a mapping of its own, given back when the block dies
    a->state[HEAD_PAGES] = P_LARGE, a->atomic[HEAD_PAGES] = kind, a->lsize[HEAD_PAGES] = size;
    return a->base + HEAD_PAGES * PAGE;
}

static void *refill(int c, int kind) {
    if (since_gc >= threshold) {
        rt_gc();
        if (freelist[c][kind]) return freelist[c][kind];
    }
    Arena *a;
    u64 page;
    u8 *p = take(1, P_SMALL, c, kind, &a, &page);
    u64 size = class_size[c];
    void *next = 0;
    for (i64 off = (PAGE / size - 1) * size; off >= 0; off -= size) { // a free block holds the inverted address of the next
        *(u64 *)(p + off) = ~(u64)next;
        next = p + off;
    }
    return freelist[c][kind] = next;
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
    if (ar_used[h] + size > AR_SIZE) return 0;
    void *r = ar_base + h * AR_SIZE + ar_used[h];
    ar_used[h] += size;
    if (ar_used[h] > ar_top[h]) ar_top[h] = ar_used[h];
    return r;
}

void *rt_alloc(u64 size, int kind) {
    if (rt_arena_on && size <= AR_MAX_BLOCK) {
        void *r = arena_alloc(size);
        if (r) return r;
    }
    if (size > MAX_SMALL) return large(size, kind);
    int c = class_of[(size + 15) >> 4];
    kind = kind != 0;
    u64 *p = freelist[c][kind];
    if (!p) p = refill(c, kind);
    freelist[c][kind] = (void *)~*p;
    *p = 0;
    since_gc += class_size[c], st_allocated += class_size[c];
    return p;
}

// --- collection ---

static void push(u8 *p, u64 size) {
    if (stack_n == stack_cap) {
        u64 cap = stack_cap ? stack_cap * 2 : 1 << 16;
        Item *s = sys_mmap(cap * sizeof(Item));
        if (!s) oom();
        memcpy(s, stack, stack_n * sizeof(Item));
        if (stack) sys_munmap(stack, stack_cap * sizeof(Item));
        stack = s, stack_cap = cap;
    }
    stack[stack_n].p = p, stack[stack_n].size = size;
    stack_n++;
}

static void mark(u64 w) {
    if (w - heap_lo >= heap_hi - heap_lo) return;
    i64 lo = 0, hi = narenas - 1;
    while (lo < hi) { // the last arena that starts at or before w
        i64 mid = (lo + hi + 1) / 2;
        if ((u64)arenas[mid]->base <= w) lo = mid;
        else hi = mid - 1;
    }
    Arena *a = arenas[lo];
    u64 off = w - (u64)a->base;
    if (off >= a->npages * PAGE) return;
    u64 pg = off / PAGE, i = 0, size;
    u8 *obj;
    if (a->npages != ARENA_PAGES) { // one large block after the table
        if (pg < HEAD_PAGES) return;
        pg = HEAD_PAGES;
        size = a->lsize[pg];
        obj = a->base + pg * PAGE;
    } else {
        switch (a->state[pg]) {
        case P_SMALL:
            size = class_size[a->cls[pg]];
            i = (off % PAGE) / size;
            if ((i + 1) * size > PAGE) return;
            obj = a->base + pg * PAGE + i * size;
            break;
        case P_CONT:
            pg -= a->back[pg];
            // fall through
        case P_LARGE:
            size = a->lsize[pg];
            obj = a->base + pg * PAGE;
            break;
        default:
            return;
        }
    }
    u64 bit = 1ull << (i & 63);
    if (a->mark[pg][i >> 6] & bit) return;
    a->mark[pg][i >> 6] |= bit;
    if (!a->atomic[pg]) push(obj, size);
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

GC_NO_ASAN static void scan(u8 *from, u8 *to) {
    if (!from || from >= to) return;
    for (u64 *p = (u64 *)((u64)from & ~7ull); (u8 *)p + 8 <= to; p++) mark(*p);
}

static void sweep(void) {
    for (int c = 0; c < NCLS; c++) freelist[c][0] = freelist[c][1] = 0;
    live_bytes = 0;
    i64 free_arenas = 0;
    for (i64 k = 0; k < narenas; k++) {
        Arena *a = arenas[k];
        if (a->npages != ARENA_PAGES) { // one large block
            if (a->mark[HEAD_PAGES][0]) {
                a->mark[HEAD_PAGES][0] = 0;
                live_bytes += a->lsize[HEAD_PAGES];
                continue;
            }
            st_mapped -= a->npages * PAGE;
            sys_munmap(a, a->npages * PAGE);
            for (i64 j = k; j + 1 < narenas; j++) arenas[j] = arenas[j + 1];
            narenas--, k--;
            continue;
        }
        bool used = false;
        for (u64 pg = HEAD_PAGES; pg < ARENA_PAGES; pg++) {
            u8 *page = a->base + pg * PAGE;
            if (a->state[pg] == P_LARGE) {
                u64 n = (a->lsize[pg] + PAGE - 1) / PAGE;
                if (a->mark[pg][0]) {
                    a->mark[pg][0] = 0;
                    live_bytes += a->lsize[pg];
                    used = true;
                } else {
                    memset(page, 0, n * PAGE);
                    for (u64 q = pg; q < pg + n; q++) a->state[q] = P_FREE;
                }
                pg += n - 1;
                continue;
            }
            if (a->state[pg] != P_SMALL) continue;
            int c = a->cls[pg], kind = a->atomic[pg];
            u64 size = class_size[c], n = PAGE / size, alive = 0;
            for (u64 w = 0; w < 16; w++) alive += __builtin_popcountll(a->mark[pg][w]);
            if (alive == 0) {
                memset(page, 0, PAGE);
                a->state[pg] = P_FREE;
                continue;
            }
            used = true;
            live_bytes += alive * size;
            for (u64 i = 0; i < n; i++) {
                u64 *obj = (u64 *)(page + i * size);
                if (a->mark[pg][i >> 6] >> (i & 63) & 1) continue;
                if (size > 8) memset(obj + 1, 0, size - 8);
                *obj = ~(u64)freelist[c][kind];
                freelist[c][kind] = obj;
            }
            memset(a->mark[pg], 0, sizeof a->mark[pg]);
        }
        if (!used) {
            if (free_arenas < 4) {
                free_arenas++;
            } else {
                st_mapped -= a->npages * PAGE;
                sys_munmap(a, a->npages * PAGE);
                for (i64 j = k; j + 1 < narenas; j++) arenas[j] = arenas[j + 1];
                narenas--, k--;
            }
        }
    }
    heap_lo = narenas ? (u64)arenas[0]->base : 0;
    heap_hi = narenas ? (u64)arenas[narenas - 1]->base + arenas[narenas - 1]->npages * PAGE : 0;
    hint = 0;
}

// rt_gc_from is called by rt_gc with the callee-saved registers stored at sp.
__attribute__((used)) void rt_gc_from(u8 *sp) {
    st_collections++;
    if (stack_top && sp < stack_top) scan(sp, stack_top);
    for (RtStack *s = gc_stacks; s; s = s->next)
        if (s->saved_sp && (u8 *)s->saved_sp < s->hi) scan((u8 *)s->saved_sp, s->hi);
    for (int i = 0; i < 2; i++) scan(roots[i][0], roots[i][1]);
    for (i64 h = 0; h < AR_N; h++) // the memory of the requests that are held
        if (ar_held[h]) scan(ar_base + h * AR_SIZE, ar_base + h * AR_SIZE + ar_used[h]);
    while (stack_n > 0) {
        Item it = stack[--stack_n];
        scan(it.p, it.p + it.size);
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

#ifdef __APPLE__
#define GC_ASM \
    ".text\n.globl _rt_gc\n.private_extern _rt_gc\n.p2align 2\n_rt_gc:\n" \
    "  stp x29, x30, [sp, #-96]!\n  mov x29, sp\n" \
    "  stp x19, x20, [sp, #16]\n  stp x21, x22, [sp, #32]\n  stp x23, x24, [sp, #48]\n" \
    "  stp x25, x26, [sp, #64]\n  stp x27, x28, [sp, #80]\n" \
    "  mov x0, sp\n  bl _rt_gc_from\n" \
    "  ldp x29, x30, [sp], #96\n  ret\n"
#else
#define GC_ASM \
    ".text\n.globl rt_gc\n.hidden rt_gc\n.type rt_gc,%function\nrt_gc:\n" \
    "  stp x29, x30, [sp, #-96]!\n  mov x29, sp\n" \
    "  stp x19, x20, [sp, #16]\n  stp x21, x22, [sp, #32]\n  stp x23, x24, [sp, #48]\n" \
    "  stp x25, x26, [sp, #64]\n  stp x27, x28, [sp, #80]\n" \
    "  mov x0, sp\n  bl rt_gc_from\n" \
    "  ldp x29, x30, [sp], #96\n  ret\n"
#endif
__asm__(GC_ASM);

void rt_gc_stats(void) {
    rt_gc();
    Str *s = rt_sprintf("gc: %d collections, %d bytes allocated, %d bytes alive at most after a collection, %d bytes alive at the end, %d bytes mapped\n",
                        (i64)st_collections, (i64)st_allocated, (i64)st_max_live, (i64)live_bytes, (i64)st_mapped);
    sys_write(2, s->p, s->len);
}
