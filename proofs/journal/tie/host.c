// The parts of core.c and gc.c that the tables need, for drive.c. Memory is malloc, so that every block has red zones: the
// memory of a request is freed after its answer, all the rest at the end of a run.
#include <stdio.h>
#include <stdlib.h>
#include "desc.h"
typedef struct TryFrame { struct TryFrame *prev; u64 w[21]; } TryFrame;
_Noreturn void sim_exit(i64 code);
Str *showInt(i64 v);
i64 rt_os = 0; // Linux
#ifdef __APPLE__
#define ASM_FN(s) ".globl _" s "\n.p2align 4\n_" s ":\n"
#else
#define ASM_FN(s) ".globl " s "\n.type " s ",%function\n" s ":\n"
#endif
#include "sys_arm64.h" // only for rt_try_enter and rt_unwind
__asm__(CPU_TRY_ASM);
_Noreturn void rt_unwind(TryFrame *f, Str *msg);
void rt_cat_forget(u8 *lo, u8 *hi);
void __asan_handle_no_return(void);

TryFrame *rt_try_top, *rt_fail_hook_frame, *rt_route_frame;
Str *rt_route_trace;
u64 *rt_trace_stop;
void (*rt_fail_hook)(Str *msg);
i64 rt_fail_status, rt_caught_status, rt_fail_has, rt_caught_has;
bool rt_arena_on, rt_in_route, rt_in_test;
bool rt_seen; // password.c, which is not linked here
Str *pw_token(i64 n) { return 0; }
void pw_keep_token(Str *t) {}

void rt_try_leave(TryFrame *f) { rt_try_top = f->prev; }
// what the runtime says on stderr, with TIE_SAY=1 in the environment
void rt_err_str(Str *s) { if (getenv("TIE_SAY")) fprintf(stderr, "%.*s", (int)s->len, s->p); }
_Noreturn void fail(Str *msg) {
    TryFrame *f = rt_try_top;
    if (rt_fail_hook && f == rt_fail_hook_frame && !rt_fail_has) rt_fail_hook(msg);
    rt_caught_status = rt_fail_status, rt_caught_has = rt_fail_has, rt_fail_status = rt_fail_has = 0;
    if (f) rt_try_top = f->prev, __asan_handle_no_return(), rt_unwind(f, msg);
    rt_err_str(S("runtime error: ")), rt_err_str(msg), rt_err_str(S("\n"));
    sim_exit(1);
}
_Noreturn void failStatus(i64 status, Str *msg) { rt_fail_status = status, rt_fail_has = 1; fail(msg); }
_Noreturn void failc(const char *m) { fail(str_c(m)); }
_Noreturn void overflow(void) { failc("integer overflow"); }
static Str *fmt(const char *f, va_list ap) {
    Buf b = {0};
    for (; *f; f++) {
        if (*f != '%') { buf_add(&b, (const u8 *)f, 1); continue; }
        f++;
        if (*f == 'd') buf_str(&b, showInt(va_arg(ap, i64)));
        else if (*f == 's') buf_str(&b, va_arg(ap, Str *));
        else if (*f == 'c') buf_c(&b, va_arg(ap, const char *));
        else buf_add(&b, (const u8 *)f, 1);
    }
    return buf_done(&b);
}
Str *rt_sprintf(const char *f, ...) { va_list ap; va_start(ap, f); Str *s = fmt(f, ap); va_end(ap); return s; }
_Noreturn void failf(const char *f, ...) { va_list ap; va_start(ap, f); Str *s = fmt(f, ap); va_end(ap); fail(s); }
Str *showInt(i64 v) { char b[32]; snprintf(b, sizeof b, "%lld", (long long)v); return str_c(b); }
_Noreturn void badIndex(i64 i, i64 n) { failf("index out of range [%d] with length %d", i, n); }
void flushOut(void) {}
i64 iadd(i64 a, i64 b) { return a + b; }
i64 idiv(i64 a, i64 b) { i64 q = a / b; return a % b && (a < 0) != (b < 0) ? q - 1 : q; }
i64 imod(i64 a, i64 b) { i64 m = a % b; return m && (m < 0) != (b < 0) ? m + b : m; }
void rt_gc(void) {}
Str *env_(Str *name) { (void)name; return 0; }
i64 valid_utf8_str(Str *s) { (void)s; __builtin_trap(); } // only for web.c

static struct Blocks { void **p; i64 n, cap; } request, others;
void *rt_alloc(u64 size, int kind) {
    (void)kind;
    struct Blocks *b = rt_arena_on ? &request : &others;
    if (b->n == b->cap) b->cap = b->cap ? b->cap * 2 : 1024, b->p = realloc(b->p, b->cap * sizeof *b->p);
    return b->p[b->n++] = calloc(1, size ? size : 1);
}
void rt_free_block(void *p, u64 size) { memset(p, 0xdb, size); } // nobody may still read it
// The memory of the tables, if the runtime has a store for them: plain blocks, freed at the end of a run at the latest.
static struct Blocks stored;
#ifdef STORE
typedef struct Kept { u64 size; i64 at; } Kept;
void *store_alloc(u64 size) {
    if (stored.n == stored.cap) stored.cap = stored.cap ? stored.cap * 2 : 1024, stored.p = realloc(stored.p, stored.cap * sizeof *stored.p);
    Kept *k = malloc(sizeof(Kept) + size);
    *k = (Kept){size, stored.n};
    memset(k + 1, 0xa5, size), stored.p[stored.n++] = k;
    return k + 1;
}
u64 store_size(u64 size) { return size; }
u64 store_room(void *p) { return ((Kept *)p - 1)->size; }
void store_free(void *p) {
    Kept *k = (Kept *)p - 1;
    stored.p[k->at] = stored.p[--stored.n], ((Kept *)stored.p[k->at])->at = k->at, free(k);
}
void store_retire(void *p) { (void)p; } // a variable may still have it
u64 rt_limit = (u64)1 << 60, rt_limit_grow = (u64)1 << 60, rt_held = 0;
bool rt_room_to_grow(void) { return true; }
u64 store_held(void) { return 0; }
Str *rt_size_text(u64 bytes) { return rt_sprintf("%d bytes", (i64)bytes); }
Str *rt_limit_text(void) { return S("none"); }
bool rt_limit_look(void) { return false; }
bool rt_limit_is_off(void) { return true; }
bool rt_is_no_memory(Str *msg) { return (void)msg, false; }
void rt_reserve(bool on) { (void)on; }
_Noreturn void rt_no_memory(void) { failc("out of memory"); }
void (*rt_gc_more)(void);
void rt_gc_scan(void *from, void *to) { (void)from, (void)to; }
void rt_gc_poll(void) {}
#endif
#ifdef JPROC // What only a service with several processes calls, and here is one: nobody comes here.
#define NOBODY { __builtin_trap(); }
bool rt_room(u64 bytes) { return (void)bytes, true; }
bool rt_room_to_serve(void) { return true; }
i64 worker_me;
#include "no_gc.h"
u64 rt_gives(u64 size) { return size; }
bool rt_plenty(u64 bytes) { return (void)bytes, true; }
Str *(*rt_full_because)(void);
i64 rt_now(void) NOBODY
void rt_clock_linux(i64 id, i64 *ts) NOBODY
void (*rt_data_open)(Str *dir), (*rt_data_close)(void), (*rt_tx_undo)(void), (*rt_tables_reset)(void), (*rt_journal_compact)(void);
i64 (*rt_tx_commit)(void), (*rt_data_sync)(void), (*rt_data_losses)(void), (*rt_tables_wait)(void);
bool (*rt_tx_changed)(void), (*rt_data_lost)(i64 no), (*rt_data_in_doubt)(void);
void (*rt_tables_go_on)(i64 held);
void (*rt_gc_dead)(void), (*rt_shrink)(void), (*rt_not_here)(bool room);
u64 store_took, store_shared, store_shared_free, st_most_held;
u64 store_used(void) { return 0; }
i64 (*rt_data_fd)(void);
bool (*rt_data_rest)(void);
void (*rt_data_news)(void), (*rt_data_settle)(void), (*rt_data_not_mine)(void);
void store_keep(void *p) NOBODY
bool store_dying(void *p) NOBODY
void *store_alloc_now(u64 size) NOBODY
void store_release(void) NOBODY
i64 net_send(i64 fd, const u8 *p, i64 n) NOBODY
void rt_make_room(void) NOBODY
i64 clock_latest(void) NOBODY
void clock_before(void) {}
void clock_told(i64 first, i64 last) { (void)first, (void)last; }
#endif
static void free_all(struct Blocks *b) { while (b->n) free(b->p[--b->n]); }
void request_over(void) { free_all(&request), rt_cat_forget(0, (u8 *)-1); }
void run_over(void) { request_over(), free_all(&stored), free_all(&others); }
void new_process(void) { // globals as at the start of a program
    rt_try_top = rt_fail_hook_frame = 0, rt_fail_hook = 0, rt_arena_on = false;
    rt_fail_status = rt_caught_status = rt_fail_has = rt_caught_has = 0;
}
