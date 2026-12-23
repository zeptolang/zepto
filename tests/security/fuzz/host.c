// The host of the fuzzers: it stands in for gc.c and for the kernel (sys.h). See host.h.
#include "host.h"
#include "sys.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

void __asan_handle_no_return(void);
void rt_cat_forget(u8 *lo, u8 *hi);
extern i64 rt_os;

_Noreturn void host_bug(const char *what) {
    fprintf(stderr, "FINDING: %s\n", what);
    abort();
}

// --- memory: every block is a malloc of its own; an arena is a list of blocks, freed at its end ---

enum { NARENAS = 64 };
typedef struct Blocks {
    void **p;
    u64 n, cap, bytes;
} Blocks;
static Blocks heap, arenas[NARENAS];
static bool held[NARENAS];
bool rt_arena_on;
i64 rt_arena_cur = -1;
u64 host_live, host_peak;

static void blocks_free(Blocks *b) {
    for (u64 i = 0; i < b->n; i++) free(b->p[i]);
    host_live -= b->bytes;
    b->n = b->bytes = 0;
}

void *rt_alloc(u64 size, int kind) {
    (void)kind;
    if (size > (u64)1 << 40) failc("out of memory");
    if (host_live + size > (u64)1 << 30) host_bug("more than 1 GB of memory");
    Blocks *b = rt_arena_on && rt_arena_cur >= 0 && size <= 1 << 20 ? &arenas[rt_arena_cur] : &heap;
    if (b->n == b->cap) b->cap = b->cap ? 2 * b->cap : 256, b->p = realloc(b->p, b->cap * sizeof *b->p);
    void *p = calloc(1, size ? size : 1);
    if (!p || !b->p) abort();
    b->p[b->n++] = p, b->bytes += size, host_live += size;
    if (host_live > host_peak) host_peak = host_live;
    return p;
}
// What the runtime gives back at once must not be read again: other bytes stand there from now on.
void rt_free_block(void *p, u64 size) { memset(p, 0xdb, size); }

bool rt_in_arena(const void *p) { // slow, but only asked by code that copies out of a request
    for (int a = 0; a < NARENAS; a++)
        for (u64 i = 0; held[a] && i < arenas[a].n; i++)
            if (arenas[a].p[i] == p) return true;
    return false;
}
i64 rt_arena_begin(void) {
    for (int i = 0; i < NARENAS; i++)
        if (!held[i]) return held[i] = true, rt_arena_cur = i;
    return rt_arena_cur = -1;
}
void rt_arena_end(i64 h) {
    if (h < 0 || !held[h]) return;
    rt_cat_forget(0, (u8 *)~(u64)0);
    blocks_free(&arenas[h]);
    held[h] = false;
    if (rt_arena_cur == h) rt_arena_cur = -1;
}
void rt_gc(void) {}
u64 rt_held; // the limit for memory: a fuzzer has its own (host_peak)
i64 rt_arena_changes;
void (*rt_gc_more)(void);
void rt_gc_owe(u64 bytes) { (void)bytes; }
void rt_gc_poll(void) {}
void rt_gc_try(void) {}
bool rt_reserve(bool on) { return on; }
u64 rt_made(void) { return 0; }
void rt_gc_scan(void *from, void *to) { (void)from, (void)to; }
bool rt_room(u64 bytes) { return (void)bytes, true; }
bool rt_room_to_grow(void) { return true; }
bool rt_plenty(u64 bytes) { return (void)bytes, true; }
_Noreturn void rt_no_memory(void) { host_bug("no memory for a table"); }
void rt_gc_stats(void) {}
void rt_gc_init(u8 *a, u8 *b, u8 *c, u8 *d, void *top) { (void)a, (void)b, (void)c, (void)d, (void)top; }
void rt_gc_set_stack(u8 *top) { (void)top; }
void rt_gc_stack_add(RtStack *s) { (void)s; }
void rt_gc_stack_del(RtStack *s) { (void)s; }

// --- running, with fail() caught ---

typedef struct TryFrame {
    struct TryFrame *prev;
    u64 sp, x[12];
    f64 d[8];
} TryFrame;
__attribute__((returns_twice)) Str *rt_try_enter(TryFrame *f);
void rt_try_leave(TryFrame *f);
extern TryFrame *rt_try_top, *rt_route_frame;
extern i64 rt_fail_status, rt_fail_has, rt_caught_status, rt_caught_has;

extern void *copy_cache; // table.c, made visible by build.sh
extern i64 ncopy_cache, capcopy_cache;

Str *host_run(void (*f)(void *), void *arg) {
    static Str said;
    static u8 text[4096];
    static u64 permanent;
    volatile bool failed = false;
    if (!permanent) permanent = 1, rt_os = 0;
    rt_stack_hi = __builtin_frame_address(0);
    rt_stack_lo = rt_stack_hi - (6 << 20);
    rt_stack_limit = (u64)(rt_stack_lo + (1 << 20));
    rt_arena_on = false, rt_arena_cur = -1, rt_try_top = rt_route_frame = 0;
    rt_fail_status = rt_fail_has = 0;
    host_live = host_peak = 0;
    TryFrame t;
    Str *msg = rt_try_enter(&t);
    if (!msg) f(arg), rt_try_leave(&t);
    else {
        failed = true;
        said.len = msg->len < (i64)sizeof text ? msg->len : (i64)sizeof text;
        memcpy(text, msg->p, said.len);
        said.p = text;
    }
    rt_arena_on = false;
    for (int i = 0; i < NARENAS; i++) rt_arena_end(i);
    rt_cat_forget(0, (u8 *)~(u64)0);
    blocks_free(&heap);
    copy_cache = 0, ncopy_cache = capcopy_cache = 0;
    return failed ? &said : 0;
}

// --- the simulated Linux ---

Client client;
i64 sim_ns = 1000000000;
i64 (*sim_poll)(void *events, i64 max, i64 ms);
u32 sim_interest;
u64 sim_tag;
static u64 rnd = 88172645463325252ull;

// Stacks of routes: kept, as mapping 4 MB for each request is slow under a fuzzer.
static void *kept[64];
static int nkept;
void *sim_mmap(u64 size) {
    if (size == 4 << 20 && nkept) return kept[--nkept];
    void *p = mmap(0, size, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
    return p == MAP_FAILED ? 0 : p;
}
void sim_munmap(void *p, u64 size) {
    if (size == 4 << 20 && nkept < 64) kept[nkept++] = p;
    else munmap(p, size);
}
_Noreturn void sim_exit(i64 code) {
    fprintf(stderr, "FINDING: the program ended with status %lld\n", (long long)code);
    abort();
}

static i64 send_(const u8 *p, i64 n) {
    Client *c = &client;
    if (c->closed) return -32;
    if (c->accepts) {
        if (!c->room) return -11;
        if (n > c->room) n = c->room;
        c->room -= n;
    }
    if (c->nout + n > c->capout) c->capout = 2 * (c->nout + n), c->out = realloc(c->out, c->capout);
    memcpy(c->out + c->nout, p, n);
    c->nout += n;
    return n;
}

i64 sim_call(i64 n, i64 a, i64 b, i64 c, i64 d, i64 e, i64 f) {
    (void)e, (void)f;
    static bool accepted;
    switch (n) {
    case 63: // read
        if (a == SIM_SIGNAL) return 128;
        if (a != SIM_CONN) return -9;
        if (client.closed) host_bug("read from a closed connection");
        if (client.arrived > client.taken) {
            i64 k = client.arrived - client.taken;
            if (k > c) k = c;
            memcpy((void *)b, client.data + client.taken, k);
            client.taken += k;
            return k;
        }
        return client.taken == client.n && client.ends ? 0 : -11;
    case 64: // write
        if (a == 1 || a == 2) return c; // the log
        return a == SIM_CONN ? send_((const u8 *)b, c) : -9;
    case 206: return a == SIM_CONN ? send_((const u8 *)b, c) : -9;
    case 57:
        if (a == SIM_CONN) {
            if (client.closed) host_bug("a connection was closed twice");
            client.closed = true;
        }
        if (a == SIM_LISTEN) accepted = false;
        return 0;
    case 242: // accept4
        if (accepted) return -11;
        accepted = true;
        return SIM_CONN;
    case 198: return SIM_LISTEN;
    case 20: return SIM_EPOLL;
    case 74: return SIM_SIGNAL;
    case 21: // epoll_ctl
        if (c == SIM_CONN) {
            sim_interest = b == 2 ? 0 : ((EpollEvent *)d)->events;
            if (b != 2) sim_tag = ((EpollEvent *)d)->data;
        }
        return 0;
    case 22: return sim_poll((void *)b, c, d);
    case 113: // clock_gettime
        ((i64 *)b)[0] = 1766000000 + sim_ns / 1000000000, ((i64 *)b)[1] = sim_ns % 1000000000;
        return 0;
    case 278: // getrandom: always the same numbers, so that a finding can be repeated
        for (i64 i = 0; i < b; i++) rnd ^= rnd << 13, rnd ^= rnd >> 7, rnd ^= rnd << 17, ((u8 *)a)[i] = (u8)rnd;
        return b;
    case 34: return 0; // mkdirat
    case 25: case 200: case 201: case 208: case 210: case 135: case 134: case 132: case 226: case 233: return 0;
    default: return -38;
    }
}
