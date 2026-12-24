// Added to the end of gc.c for the check mode of compiler/llvm/ (rt.sh with CHECK=1), the part after //--- to store.c. The block at i of page pg of an arena
// knows how many bytes were asked for: want[pg * 1024 + i], 0 for a free one.
#define WANT(a) (*(u16 **)((u8 *)(a) + HEAD_PAGES * PAGE - 8))

// The named parts of the memory (llgen.zepto): for each word of an arena the part that it was in this life of its block, 0 if nobody
// has said one: 255 for an element that is a number, 254 for an address, n + 1 for field n.
static struct { u8 *base, *parts; u64 bytes; } part_of[4096];

static u8 *part_at(u64 p) {
    for (i64 k = 0; k < narenas; k++) {
        u64 off = p - (u64)arenas[k]->base, bytes = arenas[k]->npages * PAGE;
        if (off >= bytes) continue;
        for (i64 j = 0; j < 4096; j++) { // an arena may go and another come at the same address
            if (part_of[j].base && (part_of[j].base != arenas[k]->base || part_of[j].bytes < bytes)) continue;
            if (!part_of[j].base) part_of[j].parts = sys_mmap((bytes / 8 + PAGE - 1) / PAGE * PAGE), part_of[j].base = arenas[k]->base, part_of[j].bytes = bytes;
            return part_of[j].parts + off / 8;
        }
    }
    return 0;
}

static void part_new(void *p, u64 size) { // a new block: nothing has been said about its words
    u8 *w = part_at((u64)p);
    if (w) memset(w, 0, (size + 7) / 8);
}

i64 rt_check_part(u64 p, i64 part) {
    u8 *w = part_at(p);
    if (!w || part > 255) return 0;
    if (*w && *w != part) return *w;
    *w = part;
    return 0;
}

static void want_set(void *p, u64 size) {
    Arena *a = 0;
    for (i64 k = 0; k < narenas; k++)
        if ((u64)p - (u64)arenas[k]->base < arenas[k]->npages * PAGE) a = arenas[k];
    if (a->npages != ARENA_PAGES) return;
    if (!WANT(a)) WANT(a) = sys_mmap(ARENA_PAGES * 1024 * 2);
    u64 off = (u64)p - (u64)a->base, pg = off / PAGE;
    if (a->state[pg] == P_SMALL) WANT(a)[pg * 1024 + off % PAGE / class_size[a->cls[pg]]] = size ? size : 1;
}

static void want_clear(Arena *a, u64 pg, i64 i) {
    if (!WANT(a)) return;
    if (i >= 0) WANT(a)[pg * 1024 + i] = 0;
    else memset(WANT(a) + pg * 1024, 0, 2048);
}

#ifdef __APPLE__
extern char image_start[] __asm("segment$start$__TEXT"), data_start[] __asm("segment$start$__DATA"), data_end[] __asm("segment$end$__DATA");
#else
extern char image_start[] __asm("__ehdr_start"), data_start[] __asm("__data_start"), data_end[] __asm("_end");
#endif

i64 store_check(u64 p, u64 size);
extern u8 *shared_base; // shared.h
extern u64 shared_bytes;

// rt_check is 0 if the size bytes at p lie in one living block, in the program itself or on its stack.
i64 rt_check(u64 p, u64 size, i64 store) {
    if (p >= (u64)(store ? data_start : image_start) && p + size <= (u64)data_end) return 0;
    // the stack that runs now: rt_stack_hi is the top of the main one or of a route's own (web.c)
    if (p >= (u64)__builtin_frame_address(0) && p + size <= (u64)(rt_stack_hi ? rt_stack_hi : (u8 *)stack_top)) return 0;
    if (rt_in_arena((void *)p)) { // the memory of a request (rt_arena_begin): the used part of an arena that is held
        u64 off = p - (u64)ar_base, i = off / AR_SIZE;
        return ar_held[i] && off % AR_SIZE + size <= ar_used[i] ? 0 : 6;
    }
    for (i64 k = 0; k < narenas; k++) {
        Arena *a = arenas[k];
        u64 off = p - (u64)a->base, pg = off / PAGE;
        if (off >= a->npages * PAGE) continue;
        if (a->npages != ARENA_PAGES) return pg >= HEAD_PAGES && off - HEAD_PAGES * PAGE + size <= a->lsize[HEAD_PAGES] ? 0 : 2;
        if (a->state[pg] == P_SMALL) {
            u64 cs = class_size[a->cls[pg]], i = off % PAGE / cs;
            u64 want = WANT(a) && (i + 1) * cs <= PAGE ? WANT(a)[pg * 1024 + i] : 0;
            return want && off % PAGE - i * cs + size <= want ? 0 : want ? 3 : 4;
        }
        if (a->state[pg] == P_CONT) pg -= a->back[pg];
        return a->state[pg] == P_LARGE && off - pg * PAGE + size <= a->lsize[pg] ? 0 : 5;
    }
    // the tables that several processes share: a route that only reads gets their rows themselves, and nobody writes to them here
    if (p - (u64)shared_base < shared_bytes) return !store && p - (u64)shared_base + size <= shared_bytes ? 0 : 10;
    return store_check(p, size);
}

void flushOut(void);
_Noreturn void rt_check_fail(const char *msg, i64 value) {
    flushOut();
    Str *s = rt_sprintf("llcheck: %c (value %d)\n", msg, value);
    sys_write(2, s->p, s->len);
    sys_exit(99);
}
//---

// The same for the memory of the tables: 0 if the size bytes at p lie in one block that is in use or waits (store.h), 1 if
// p points to none of its arenas. A block may be a few bytes larger than what was asked for.
i64 store_check(u64 p, u64 size) {
    for (i64 k = 0; k < store_narenas; k++) {
        SArena *s = (SArena *)store_arenas[k];
        Arena *a = &s->a;
        u64 off = p - (u64)s, pg = off / PAGE;
        if (off >= a->npages * PAGE) continue;
        if (a->npages != ARENA_PAGES) pg = pg < HEAD_PAGES ? 0 : HEAD_PAGES;
        else if (a->state[pg] == P_CONT) pg -= a->back[pg];
        if (a->state[pg] == P_LARGE) return a->mark[pg][0] & 1 && off - pg * PAGE + size <= a->lsize[pg] ? 0 : 7;
        if (a->state[pg] != P_SMALL) return 8;
        u64 cs = sizes[a->cls[pg]], i = off % PAGE / cs;
        return i < count[a->cls[pg]] && a->mark[pg][i >> 6] >> (i & 63) & 1 && off % PAGE - i * cs + size <= cs ? 0 : 9;
    }
    return 1;
}
