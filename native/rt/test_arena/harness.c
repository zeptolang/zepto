// The arenas of requests (gc.c) on their own: two requests that allocate in turn, the first given back
// while the second goes on, then a third that takes the freed arena. Nothing of the second may change.
#include <stdio.h>
#include <string.h>
#include "rt.h"

i64 rt_os = 0;
i64 rt_now(void) { return 0; }
_Noreturn void failc(const char *m) { fprintf(stderr, "%s\n", m); __builtin_trap(); }
Str *rt_sprintf(const char *f, ...) { (void)f; return 0; }
void rt_cat_forget(u8 *lo, u8 *hi) { (void)lo, (void)hi; }
_Noreturn void fail(Str *s) { (void)s; __builtin_trap(); }
// the limit for memory (limit.h): none here
u64 rt_limit = (u64)1 << 60, rt_limit_one = (u64)1 << 60, rt_limit_grow = (u64)1 << 60;
bool rt_in_route = false;
void rt_limit_init(void) {}
bool rt_limit_look(void) { return false; }
Str *rt_limit_text(void) { return 0; }
Str *rt_size_text(u64 bytes) { (void)bytes; return 0; }
void rt_cat_swap(u64 hold[]) { (void)hold; }
Str *str_new(const u8 *p, i64 n) { (void)p, (void)n; return 0; }

static int bad;
#define CHECK(c, ...) do { if (!(c)) { bad = 1; printf("FAILED: " __VA_ARGS__); printf("\n"); } } while (0)

// A limit is a number, also where it looks like the address of a block: a quarter of the limit is 0x120000000 where the
// machine has 24 GB, and there macOS puts the heap. It must not keep that block. The variable root must.
void rt_gc_init(u8 *globals, u8 *globals_end, u8 *rtdata, u8 *rtdata_end, void *top);
void rt_gc(void);
extern u64 rt_held;
static u64 root;
static __attribute__((noinline)) void point(u64 *to) { *to = (u64)rt_alloc(32 << 20, ATOMIC) + (1 << 20); }
static __attribute__((noinline)) void limits(void) {
    u64 *all[] = {&rt_limit, &rt_limit_one, &rt_limit_grow, &root};
    for (int i = 0; i < 4; i++) {
        rt_gc_init((u8 *)all[i], (u8 *)(all[i] + 1), 0, 0, __builtin_frame_address(0));
        rt_gc();
        u64 was = *all[i], held = rt_held;
        point(all[i]);
        rt_long_job(1 << 20); // no old address stays on the stack
        rt_gc();
        bool kept = rt_held >= held + (32 << 20);
        *all[i] = was;
        CHECK(kept == (all[i] == &root), "global %d: the block it points to is %s", i, kept ? "kept" : "gone");
    }
}

int main(void) {
    enum { N = 2000 };
    static u8 *a[N], *b[N], *c[N];
    static u64 sa[N], sb[N];
    rt_arena_on = true;
    i64 h1 = rt_arena_begin(), h2 = rt_arena_begin();
    CHECK(h1 >= 0 && h2 >= 0 && h1 != h2, "two arenas: %ld %ld", (long)h1, (long)h2);
    for (int i = 0; i < N; i++) { // in turn, as two routes that wait and resume
        rt_arena_cur = h1;
        sa[i] = 16 + (u64)(i * 7919) % 5000;
        a[i] = rt_alloc(sa[i], SCAN);
        for (u64 k = 0; k < sa[i]; k++) CHECK(a[i][k] == 0, "a block is not zero");
        memset(a[i], 0xA1, sa[i]);
        rt_arena_cur = h2;
        sb[i] = 16 + (u64)(i * 104729) % 3000;
        b[i] = rt_alloc(sb[i], SCAN);
        memset(b[i], (u8)i, sb[i]);
        CHECK(rt_in_arena(a[i]) && rt_in_arena(b[i]), "not in the arena");
    }
    rt_arena_end(h1); // the first request is answered: its memory goes, the second's stays
    for (int i = 0; i < N; i++)
        for (u64 k = 0; k < sa[i]; k++)
            if (a[i][k]) { CHECK(0, "the memory given back is not zero"); break; }
    i64 h3 = rt_arena_begin();
    CHECK(h3 == h1, "the freed arena is taken again: %ld", (long)h3);
    rt_arena_cur = h3;
    for (int i = 0; i < N; i++) {
        c[i] = rt_alloc(sa[i], SCAN);
        for (u64 k = 0; k < sa[i]; k++) CHECK(c[i][k] == 0, "a block of the reused arena is not zero");
        memset(c[i], 0xC3, sa[i]);
    }
    for (int i = 0; i < N; i++)
        for (u64 k = 0; k < sb[i]; k++)
            if (b[i][k] != (u8)i) { CHECK(0, "the second request's block %d changed", i); break; }
    rt_arena_end(h2), rt_arena_end(h3);
    int x;
    CHECK(!rt_in_arena(&x), "the stack is in the arena");
    i64 hs[64];
    for (int i = 0; i < 64; i++) hs[i] = rt_arena_begin();
    CHECK(hs[63] >= 0 && rt_arena_begin() == -1, "64 arenas, then none");
    limits();
    puts(bad ? "ARENA FAILED" : "ARENA OK");
    return bad;
}
