// table.c, journal.c and json.c on a simulated Linux, with sanitizers (run.sh). Memory is malloc, so every block has red zones;
// the memory of a request is really freed after its answer. The files live in shared memory and know what an fsync has
// made durable, so a child can be killed at any system call, the power can fail, and another child opens what is left.
//   sim script FILE [arena]            runs the transactions, one JSON line each: status, answer, all rows; [none]: there is never
//                                      room for an index, so all rows are looked through; [some]: there is at times
//   sim crash FILE STEP [arena]        crashes and failures at every STEP-th system call
//   sim alloc FILE [arena]             every allocation of every transaction fails once
//   sim damage DATA                    every bit of a data file turned, and every cut: opened, refused, never a crash
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <unistd.h>
#include "acc.h"
#include "desc.h"
#include "files.h"
#include "map.h"
Str *rule_range_int(i64 x, i64 haslo, i64 lo, i64 hashi, i64 hi);
void *map_new(Desc *kd, i64 kkind, i64 vkind);
void map_set(void *m, u64 k, u64 v);
i64 map_next(void *m, i64 i, i64 n);
u64 map_val(void *m, i64 i);
void __asan_handle_no_return(void);
_Noreturn void sim_exit(i64 code);

// --- what table.c sets for web.c, record.c and test_rt.c, which are not here ---
void (*rt_data_open)(Str *dir), (*rt_data_close)(void), (*rt_tx_undo)(void), (*rt_tables_reset)(void), (*rt_journal_compact)(void);
i64 (*rt_tx_commit)(void), (*rt_data_sync)(void), (*rt_data_losses)(void), (*rt_tables_wait)(void);
void (*rt_tables_go_on)(i64);
bool (*rt_tx_changed)(void), (*rt_data_lost)(i64 no), (*rt_data_in_doubt)(void);

// --- the parts of core.c and gc.c ---
TryFrame *rt_try_top, *rt_fail_hook_frame, *rt_route_frame;
Str *rt_route_trace;
u64 *rt_trace_stop;
void (*rt_fail_hook)(Str *msg);
i64 rt_fail_status, rt_caught_status, rt_fail_has, rt_caught_has, rt_os = 0;
bool rt_arena_on;
__asm__(".text\n.globl _rt_try_enter\n.p2align 2\n_rt_try_enter:\n"
        "  adrp x9, _rt_try_top@PAGE\n  add x9, x9, _rt_try_top@PAGEOFF\n"
        "  ldr x10, [x9]\n  str x10, [x0]\n  mov x10, sp\n  str x10, [x0, #8]\n"
        "  stp x19, x20, [x0, #16]\n  stp x21, x22, [x0, #32]\n  stp x23, x24, [x0, #48]\n  stp x25, x26, [x0, #64]\n"
        "  stp x27, x28, [x0, #80]\n  stp x29, x30, [x0, #96]\n  stp d8, d9, [x0, #112]\n  stp d10, d11, [x0, #128]\n"
        "  stp d12, d13, [x0, #144]\n  stp d14, d15, [x0, #160]\n  str x0, [x9]\n  mov x0, #0\n  ret\n"
        ".globl _rt_unwind\n.p2align 2\n_rt_unwind:\n"
        "  ldp x19, x20, [x0, #16]\n  ldp x21, x22, [x0, #32]\n  ldp x23, x24, [x0, #48]\n  ldp x25, x26, [x0, #64]\n"
        "  ldp x27, x28, [x0, #80]\n  ldp x29, x30, [x0, #96]\n  ldp d8, d9, [x0, #112]\n  ldp d10, d11, [x0, #128]\n"
        "  ldp d12, d13, [x0, #144]\n  ldp d14, d15, [x0, #160]\n  ldr x10, [x0, #8]\n  mov sp, x10\n  mov x0, x1\n  ret\n");
_Noreturn void rt_unwind(TryFrame *f, Str *msg);
void rt_try_leave(TryFrame *f) { rt_try_top = f->prev; }
// misc.c takes the time from wait.c, which is not part of this program: the tables never ask for it.
i64 rt_now(void) { fprintf(stderr, "sim: the clock was read\n"); abort(); }
void rt_clock_linux(i64 id, i64 *ts) { (void)id, (void)ts, rt_now(); }
static char errs[1 << 16];
static i64 nerrs;
void rt_err_str(Str *s) { if (nerrs + s->len < (i64)sizeof errs) memcpy(errs + nerrs, s->p, s->len), nerrs += s->len; }
_Noreturn void fail(Str *msg) {
    TryFrame *f = rt_try_top;
    if (rt_fail_hook && f == rt_fail_hook_frame && !rt_fail_has) rt_fail_hook(msg);
    rt_caught_status = rt_fail_status, rt_caught_has = rt_fail_has, rt_fail_status = rt_fail_has = 0;
    if (f) {
        rt_try_top = f->prev;
        __asan_handle_no_return();
        rt_unwind(f, msg);
    }
    rt_err_str(S("runtime error: ")), rt_err_str(msg), rt_err_str(S("\n"));
    sim_exit(1);
}
_Noreturn void failStatus(i64 status, Str *msg) { rt_fail_status = status, rt_fail_has = 1; fail(msg); }
_Noreturn void failc(const char *m) { fail(str_c(m)); }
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
_Noreturn void badIndex(i64 i, i64 n) { if (i < 0) failf("index out of range [%d]", i); failf("index out of range [%d] with length %d", i, n); }
void flushOut(void) {}
i64 iadd(i64 a, i64 b) { return a + b; }
i64 idiv(i64 a, i64 b) { i64 q = a / b; return a % b && (a < 0) != (b < 0) ? q - 1 : q; }
i64 imod(i64 a, i64 b) { i64 m = a % b; return m && (m < 0) != (b < 0) ? m + b : m; }
void rt_gc(void) {}
bool rt_in_test;
bool rt_in_route;
bool rt_seen; // password.c, which is not linked here
Str *pw_token(i64 n) { return (void)n, 0; }
void pw_keep_token(Str *t) { (void)t; }
_Noreturn void overflow(void) { failc("integer overflow (use big for larger values)"); }
Str *env_(Str *name) { (void)name; return 0; }
i64 valid_utf8_str(Str *s) { (void)s; abort(); }

static i64 allocs, alloc_fails_at = -1;
static bool alloc_fails_always, write_returns_zero;
static void **request;
static i64 nrequest, caprequest;
u64 rt_gives(u64 size) { return size; }
void *rt_alloc(u64 size, int kind) {
    (void)kind;
    if (alloc_fails_always) failc("out of memory");
    if (rt_try_top && ++allocs == alloc_fails_at) { alloc_fails_at = -1; failc("out of memory"); }
    void *p = calloc(1, size ? size : 1);
    if (rt_arena_on) {
        if (nrequest == caprequest) caprequest = caprequest ? caprequest * 2 : 1024, request = realloc(request, caprequest * sizeof *request);
        request[nrequest++] = p;
    }
    return p;
}
// Gone at once, so that the sanitizer sees who still reads it. What is no block of rt_alloc stays, as in gc.c: the data of a map
// or a list in a row lies in the block of the row.
int __sanitizer_get_ownership(const volatile void *p);
void rt_free_block(void *p, u64 size) {
    (void)size;
#if __has_feature(address_sanitizer)
    if (!__sanitizer_get_ownership(p)) return;
    for (i64 i = nrequest; i-- > 0;)
        if (request[i] == p) { request[i] = 0; break; }
    free(p);
#endif
}
#include "no_gc.h" // from ../test_map

bool rt_plenty(u64 bytes) { (void)bytes; return true; } // for the sort of list.c

// The memory of the tables (store.h). What is freed is gone at once, and what is retired is gone when the request is over, as
// if a collection ran there and found no pointer to it.
typedef struct Block { u64 size, retired, x[2]; } Block;
static void **waiting;
static i64 nwaiting, capwaiting, blocks;
void *store_alloc(u64 size) {
    if (alloc_fails_always) return 0;
    if (rt_try_top && ++allocs == alloc_fails_at) { alloc_fails_at = -1; return 0; }
    Block *b = malloc(sizeof(Block) + size);
    memset(b + 1, 0xa5, size);
    *b = (Block){size, 0};
    blocks++;
    return b + 1;
}
u64 store_size(u64 size) { return size; }
u64 store_room(void *p) { return ((Block *)p - 1)->size; }
void store_free(void *p) {
    Block *b = (Block *)p - 1;
    if (b->retired) { fprintf(stderr, "sim: a block that waits was freed\n"); abort(); }
    blocks--, free(b);
}
void store_retire(void *p) {
    Block *b = (Block *)p - 1;
    if (b->retired) { fprintf(stderr, "sim: a block was retired twice\n"); abort(); }
    b->retired = 1;
    if (nwaiting == capwaiting) capwaiting = capwaiting ? capwaiting * 2 : 1024, waiting = realloc(waiting, capwaiting * sizeof *waiting);
    waiting[nwaiting++] = b;
}

// The limit for memory: here every allocation can be made to fail, and so can the question whether a row may grow.
u64 rt_limit = (u64)1 << 60, rt_limit_grow = 0, rt_held = 1;
bool rt_room_to_grow(void) {
    void *p = store_alloc(8);
    if (p) store_free(p);
    return p != 0;
}
static enum { ALWAYS, NEVER, AT_TIMES } index_room;
bool rt_in_route = true;
bool rt_room(u64 bytes) { // table.c asks this for each index that it makes, for a part of the limit; and for a Named, which is small
    static u32 turn = 1;
    if (index_room == NEVER) return bytes && bytes < 1 << 20;
    if (index_room == AT_TIMES) turn = turn * 1664525 + 1013904223;
    return index_room == ALWAYS || (index_room == AT_TIMES && turn >> 28 != 0);
}
u64 store_held(void) { return 0; }
Str *rt_size_text(u64 bytes) { return rt_sprintf("%d bytes", (i64)bytes); }
Str *rt_limit_text(void) { return S("none"); }
bool rt_limit_look(void) { return false; }
bool rt_limit_is_off(void) { return true; }
bool rt_room_to_serve(void) { return true; }
bool rt_is_no_memory(Str *msg) { return str_startswith(msg, S("out of memory")); }
bool rt_reserve(bool on) { return on; }
_Noreturn void rt_no_memory(void) { failc("out of memory"); }

// table.c is compiled with this in the place of store_same: whenever it says that nothing has changed, all is compared.
bool store_same(Desc *d, u64 v, u64 clone);
static i64 sames, changes;
bool checked_same(Desc *d, u64 v, u64 clone) {
    bool same = store_same(d, v, clone);
    if (same) sames++;
    else changes++;
    if (!same) return false;
    i64 n = alloc_fails_at, k = allocs;
    bool always = alloc_fails_always;
    alloc_fails_at = -1, alloc_fails_always = false;
    Str *a = rt_show(d, v), *b = rt_show(d, clone);
    if (!strEq(a, b)) { fprintf(stderr, "sim: store_same is wrong:\n  %.300s\n  %.300s\n", cpath(a), cpath(b)); abort(); }
    alloc_fails_at = n, allocs = k, alloc_fails_always = always;
    return true;
}
void (*rt_gc_more)(void);
// Only with several processes (jproc.c, view.c), and here is one: nobody comes here.
void (*rt_gc_dead)(void);
Str *(*rt_full_because)(void);
i64 worker_me;
void store_keep(void *p) { (void)p; abort(); }
bool store_dying(void *p) { (void)p; abort(); }
i64 net_send(i64 fd, const u8 *p, i64 n) { (void)fd, (void)p, (void)n; abort(); }
void *store_alloc_now(u64 size) { (void)size; abort(); }
void store_release(void) { abort(); }
u64 store_used(void) { return 0; }
u64 store_took, store_shared, store_shared_free, st_most_held;
void (*rt_shrink)(void), (*rt_not_here)(bool room);
Str *(*rt_full_because)(void);
i64 worker_me;
i64 (*rt_data_fd)(void);
bool (*rt_data_rest)(void);
void (*rt_data_news)(void), (*rt_data_settle)(void), (*rt_data_not_mine)(void);
void rt_make_room(void) { abort(); }
i64 clock_latest(void) { abort(); }
void clock_before(void) {}
void clock_told(i64 first, i64 last) { (void)first, (void)last; }
void rt_gc_scan(void *from, void *to) { (void)from, (void)to; }
void rt_gc_poll(void) {}

static void request_over(void) { // use after this is an error that ASan reports
    while (nrequest) free(request[--nrequest]);
    while (nwaiting) free(waiting[--nwaiting]), blocks--;
}

// Every block that the tables took is given back once they are empty (three buffers of pack.c and one of parts.c may stay).
static bool blocks_left(const char *when) {
    tables_reset();
    request_over();
    if (blocks <= 4) return false;
    printf("FOUND: %lld blocks are left %s\n", (long long)blocks, when);
    return true;
}

// --- the simulated files ---
enum { CAP = 1 << 21, NFILES = 24, NPEND = 4096, NDIR = 64, NSTATES = 4096 };
typedef struct Pend { i64 kind, off, n, at; } Pend; // 'w' at off, n bytes kept in bytes[at]; 't' to length off; 'f': a 'w' that an fsync has failed on
typedef struct File { i64 used, len, dlen, forgot; // forgot: from here on lie bytes that the system believes to be stored, or -1
    u8 data[CAP], durable[CAP]; i64 npend; Pend pend[NPEND]; } File;
typedef struct Names { char name[6][40]; i64 file[6]; } Names; // the folder d: names -> files
typedef struct Disk {
    File f[NFILES];
    Names now, durable, steps[NDIR]; // steps: the folder after every change since its last fsync
    i64 nsteps;
    u8 bytes[CAP * 4]; i64 nbytes;
    i64 floor, lost, trying, calls, stores, last_call, nstates, confirmed, current; // what the server has seen: states[i] as offsets into text
    i64 state[NSTATES], refused[NSTATES]; // refused: an answer said that it did not happen (2: nobody could say, the client got no answer)
    char text[1 << 25]; i64 ntext;
    char report[4096];
    char opened[1 << 20]; i64 opened_ok;
    char said[4096];
} Disk;
static Disk *D;
static struct { i64 file, pos; bool open; } fds[64];
enum { F_NONE, F_KILL, F_KILL_AFTER, F_ERR, F_SHORT, F_EINTR, F_FULL, F_FSYNCS, F_ALL, F_FSYNC_TRUNC, F_FOUR };
static i64 fault, fault_at = -1, fault_errno;
static bool counting;

_Noreturn void sim_exit(i64 code) { if (!D || !D->nstates) fprintf(stderr, "%.*s", (int)nerrs, errs); if (D) snprintf(D->said, sizeof D->said, "%.*s", (int)nerrs, errs); fflush(stdout); _exit((int)code); }
static i64 lookup(const char *p) {
    const char *s = strrchr(p, '/');
    s = s ? s + 1 : p;
    for (i64 i = 0; i < 6; i++) if (D->now.name[i][0] && !strcmp(D->now.name[i], s)) return i;
    return -1;
}
static void dir_changed(void) { if (D->nsteps < NDIR) D->steps[D->nsteps++] = D->now; }
static void do_write(File *f, i64 off, const u8 *p, i64 n, bool log) {
    if (off + n > CAP) { fprintf(stderr, "sim: file too large\n"); abort(); }
    if (off > f->len) memset(f->data + f->len, 0, off - f->len);
    memcpy(f->data + off, p, n);
    if (off + n > f->len) f->len = off + n;
    if (!log) return;
    if (f->npend == NPEND || D->nbytes + n > (i64)sizeof D->bytes) { fprintf(stderr, "sim: log full\n"); abort(); }
    memcpy(D->bytes + D->nbytes, p, n);
    f->pend[f->npend++] = (Pend){'w', off, n, D->nbytes}, D->nbytes += n;
}
i64 sim_call(i64 n, i64 a, i64 b, i64 c, i64 d, i64 e, i64 f_) {
    (void)e, (void)f_;
    if (n == 134) return 0;
    if (n == 278) { for (i64 i = 0; i < b; i++) ((u8 *)a)[i] = (u8)(i * 37 + 11); return b; }
    i64 half = -1;
    bool after = false;
    bool stores = n == 64 || n == 46 || n == 82; // write, cut, fsync: from number fault_at on these fail as the bits of fault_errno say
    if (counting && stores) D->stores++;
    if (counting && stores && fault == F_FOUR && D->stores >= fault_at && D->stores < fault_at + 4 && fault_errno >> (D->stores - fault_at) & 1) {
        D->calls++, D->last_call = n;
        if (n == 64) do_write(&D->f[fds[a].file], fds[a].pos, (const u8 *)b, c / 3, true);
        // Linux says once that an fsync has failed. After that it takes what was not stored for stored.
        if (n == 82 && fds[a].file >= 0) {
            File *f = &D->f[fds[a].file];
            for (i64 i = 0; i < f->npend; i++)
                if (f->pend[i].kind == 'w') { f->pend[i].kind = 'f'; if (f->pend[i].off < f->len && (f->forgot < 0 || f->pend[i].off < f->forgot)) f->forgot = f->pend[i].off; }
        }
        return -5;
    }
    if (counting) {
        D->calls++;
        bool hit = D->calls == fault_at, on = fault_at > 0 && D->calls >= fault_at;
        if (hit) D->last_call = n;
        if (hit && fault == F_KILL) { if (n == 64) half = c / 2; else _exit(99); }
        if (hit && fault == F_KILL_AFTER) after = true;
        if (hit && fault == F_ERR) { if (n == 64) half = c / 3; else return -fault_errno; }
        if (hit && fault == F_SHORT && (n == 64 || n == 63) && c > 1) { if (n == 64) half = c / 2; c = c / 2; }
        if (hit && fault == F_EINTR && n != 57) return -4;
        if (on && fault == F_FULL && n == 64) { if (hit) half = c / 2; else return -28; }
        if (on && fault == F_FSYNCS && n == 82) return -5;
        if (on && fault == F_FSYNC_TRUNC && (n == 82 || n == 46) && D->calls < fault_at + 12) return -5;
        if (on && fault == F_ALL) return -5;
    }
    i64 r = -38;
    switch (n) {
    case 94: sim_exit(a);
    case 34: r = -17; break;                                         // mkdirat: it is there
    case 32: r = 0; break;                                           // flock
    case 79: {                                                       // newfstatat: the folder d, or a file
        const char *p = (const char *)b;
        u32 mode = !strrchr(p, '/') ? 0x4000 : lookup(p) >= 0 ? 0x8000 : 0;
        if (mode) memset((void *)c, 0, 128), *(u32 *)((u8 *)c + 16) = mode;
        r = mode ? 0 : -2;
        break;
    }
    case 56: {                                                       // openat
        const char *p = (const char *)b, *s = strrchr(p, '/');
        i64 fd = 3;
        while (fds[fd].open) fd++;
        if (!s) { fds[fd].open = true, fds[fd].file = -1, r = fd; break; }
        i64 at = lookup(p);
        if (at < 0) {
            if (!(c & 0x40)) { r = -2; break; }
            i64 k = 0, i = 0;
            while (D->f[k].used) k++;
            while (D->now.name[i][0]) i++;
            D->f[k].used = 1, D->f[k].len = D->f[k].dlen = D->f[k].npend = 0, D->f[k].forgot = -1;
            snprintf(D->now.name[i], 40, "%s", s + 1), D->now.file[i] = k, at = i;
            dir_changed();
        }
        File *f = &D->f[D->now.file[at]];
        if ((c & 0x200) && f->len) f->len = 0, f->forgot = -1, f->pend[f->npend++] = (Pend){'t', 0, 0, 0};
        fds[fd].open = true, fds[fd].file = D->now.file[at], fds[fd].pos = 0, r = fd;
        break;
    }
    case 57: fds[a].open = false, r = 0; break;
    case 62: { // lseek: from the start, from where it is, from the end
        i64 k = fds[a].file, from = c == 1 ? fds[a].pos : c == 2 && k >= 0 ? D->f[k].len : 0;
        r = fds[a].pos = from + b;
        break;
    }
    case 63: {
        File *f = &D->f[fds[a].file];
        i64 k = f->len - fds[a].pos;
        if (k > c) k = c;
        if (k > 0) memcpy((void *)b, f->data + fds[a].pos, k), fds[a].pos += k;
        r = k > 0 ? k : 0;
        break;
    }
    case 64: {
        if (write_returns_zero) { r = 0; break; }
        i64 k = half >= 0 ? half : c;
        do_write(&D->f[fds[a].file], fds[a].pos, (const u8 *)b, k, true), fds[a].pos += k, r = k;
        if (half >= 0 && fault == F_KILL) _exit(99);
        if (half >= 0 && fault == F_FULL) r = k ? k : -28;
        if (half >= 0 && fault == F_ERR) fault_at = k ? D->calls + 1 : -1, r = k ? k : -fault_errno; // some bytes, then the error, and only once
        break;
    }
    case 46: {
        File *f = &D->f[fds[a].file];
        if (b > f->len) memset(f->data + f->len, 0, b - f->len);
        if (b != f->len) f->pend[f->npend++] = (Pend){'t', b, 0, 0};
        f->len = b, r = 0;
        if (f->forgot >= b) f->forgot = -1;
        break;
    }
    case 82: {
        if (fds[a].file < 0) { D->durable = D->now, D->nsteps = 0, r = 0; break; }
        File *f = &D->f[fds[a].file];
        for (i64 i = 0; i < f->npend; i++) { // what was forgotten is not stored, only the length of the file is
            Pend p = f->pend[i];
            i64 end = p.kind == 't' ? p.off : p.off + p.n, from = p.kind == 'w' ? p.off : end;
            if (from > f->dlen) memset(f->durable + f->dlen, 0, from - f->dlen);
            if (p.kind == 'w') memcpy(f->durable + p.off, D->bytes + p.at, p.n);
            if (p.kind == 't' || end > f->dlen) f->dlen = end;
        }
        if (f->dlen != f->len) { fprintf(stderr, "sim: the disk has another length\n"); abort(); }
        f->npend = 0, r = 0;
        break;
    }
    case 35: {
        i64 at = (c & 0x200) ? -1 : lookup((const char *)b);
        if (at < 0) { r = -2; break; }
        D->now.name[at][0] = 0, dir_changed(), r = 0;
        break;
    }
    case 38: {
        i64 from = lookup((const char *)b), to = lookup((const char *)d);
        if (from < 0) { r = -2; break; }
        if (to < 0) snprintf(D->now.name[from], 40, "%s", strrchr((const char *)d, '/') + 1);
        else D->now.file[to] = D->now.file[from], D->now.name[from][0] = 0;
        dir_changed(), r = 0;
        break;
    }
    default: fprintf(stderr, "sim: system call %lld\n", (long long)n); abort();
    }
    if (after) _exit(99);
    return r;
}

// What is left after the server is gone. variant 1: everything (only the process died); 0: the power failed and nothing
// that no fsync covers is there; from 2 on: some of the changes, in order, the last write torn, for odd ones before zeros.
static i64 rnd(u64 *s, i64 n) { *s = *s * 6364136223846793005ull + 1442695040888963407ull; return (i64)(*s >> 33) % n; }
static void power_off(i64 variant, u64 *seed) {
    for (i64 k = 0; k < NFILES && variant != 1; k++) {
        File *f = &D->f[k];
        if (!f->used) continue;
        i64 n = f->npend, keep = variant == 0 ? 0 : rnd(seed, n + 1);
        memcpy(f->data, f->durable, f->dlen), f->len = f->dlen, f->npend = 0;
        for (i64 i = 0; i < keep; i++) {
            Pend p = f->pend[i];
            if (p.kind == 'f') { u8 *z = calloc(1, p.n + 1); do_write(f, p.off, z, p.n, false), free(z); continue; }
            if (p.kind == 'w') { do_write(f, p.off, D->bytes + p.at, p.n, false); continue; }
            if (p.off > f->len) memset(f->data + f->len, 0, p.off - f->len);
            f->len = p.off;
        }
        if (variant > 1 && keep < n && f->pend[keep].kind == 'w' && f->pend[keep].n > 0) {
            Pend p = f->pend[keep];
            i64 torn = rnd(seed, p.n);
            u8 z[64] = {0};
            do_write(f, p.off, D->bytes + p.at, torn, false);
            if (variant & 1) do_write(f, p.off + torn, z, rnd(seed, 64), false);
        }
    }
    if (variant != 1) {
        i64 s = variant == 0 ? 0 : rnd(seed, D->nsteps + 1);
        D->now = s ? D->steps[s - 1] : D->durable;
    }
    for (i64 k = 0; k < NFILES; k++) {
        bool named = false;
        for (i64 i = 0; i < 6; i++) named = named || (D->now.name[i][0] && D->now.file[i] == k);
        if (!named) D->f[k].used = 0;
        if (D->f[k].used) memcpy(D->f[k].durable, D->f[k].data, D->f[k].len), D->f[k].dlen = D->f[k].len, D->f[k].npend = 0, D->f[k].forgot = -1;
    }
    D->durable = D->now, D->nsteps = 0, D->nbytes = 0;
}

// --- running ---
static char **lines;
static i64 nlines;
static void read_script(const char *path) {
    FILE *f = fopen(path, "r");
    if (!f) { perror(path); exit(2); }
    char *l = 0;
    size_t cap = 0;
    ssize_t n;
    lines = malloc(sizeof(char *) * 1000000);
    while ((n = getline(&l, &cap, f)) > 0) { if (l[n - 1] == '\n') l[n - 1] = 0; lines[nlines++] = strdup(l); }
    fclose(f);
}
static i64 add_state(Str *s) {
    if (D->nstates == NSTATES || D->ntext + s->len + 1 > (i64)sizeof D->text) { fprintf(stderr, "sim: too many states\n"); abort(); }
    memcpy(D->text + D->ntext, s->p, s->len), D->text[D->ntext + s->len] = 0;
    D->state[D->nstates] = D->ntext, D->ntext += s->len + 1;
    return D->nstates++;
}
static void trying(void) { // a transaction that is about to be written: until it is, its state counts as refused
    bool was = rt_arena_on;
    rt_arena_on = false;
    i64 i = add_state(acc_dump());
    D->refused[i] = 1, D->trying = 1;
    rt_arena_on = was;
}
static const char *state_text(i64 i) { return D->text + D->state[i]; }
static _Noreturn void trouble(const char *what, const char *a, const char *b) {
    i64 k = 0;
    while (a[k] && a[k] == b[k]) k++;
    k = k > 60 ? k - 60 : 0;
    snprintf(D->report, sizeof D->report, "%s\n      %.400s\n      %.400s", what, a + k, b[0] ? b + k : "");
    _exit(77);
}
// The server: 1 to 3 transactions in a turn, then data_sync and the answers, as table.h says.
static bool forgotten(void) { // are there lines in the file that the disk does not have and never will?
    i64 at = lookup("d/tables.jsonl");
    return at >= 0 && D->f[D->now.file[at]].forgot >= 0;
}
static void serve(i64 from, i64 to, bool quick) {
    for (i64 i = from; i < to;) {
        i64 turn = 1 + (i * i + i / 3) % 4, n = 0, after[4]; // one to four transactions share an fsync
        Answer a[4];
        for (; n < turn && i < to; i++, n++) {
            i64 before = D->current;
            acc_route(str_c(lines[i]), &a[n]);
            request_over();
            D->trying = 0;
            i64 now = add_state(acc_dump());
            if (a[n].status != 200 && strcmp(state_text(before), state_text(now))) trouble("a transaction that failed left something", state_text(before), state_text(now));
            after[n] = D->current = now;
        }
        Str *ix = quick ? 0 : acc_check_indexes();
        if (ix) trouble("after a turn", (const char *)cpath(ix), "");
        rt_arena_on = acc_arena; // the contract does not say that the caller must switch it off
        i64 done = data_sync();
        rt_arena_on = false;
        request_over();
        if (forgotten() && !data_in_doubt()) trouble("the service relies on lines that the disk has forgotten", "", "");
        if (done >= 0) {
            for (i64 k = 0; k < n; k++) if (a[k].wait > done) trouble("data_sync does not reach an answer", "", "");
            D->confirmed = D->current;
            // what may be found after a crash begins here, unless nothing was written since a failed fsync: its cut is not durable yet
            if (!D->lost || strcmp(state_text(D->confirmed), state_text(D->lost))) D->floor = D->confirmed, D->lost = 0;
            continue;
        }
        i64 seen = D->confirmed; // answers that are not lost are sent: what they saw is confirmed
        for (i64 k = 0; k < n; k++)
            if (data_lost(a[k].wait)) D->refused[after[k]] = data_in_doubt() ? 2 : 1;
            else seen = after[k];
        i64 now = add_state(acc_dump());
        if (strcmp(state_text(seen), state_text(now))) trouble("after a failed fsync the tables are not what was confirmed", state_text(seen), state_text(now));
        D->current = D->confirmed = D->lost = now;
        // Does the cut last? Then nothing that was refused may come back. With one call that fails it has to last.
        if (D->f[D->now.file[lookup("d/tables.jsonl")]].npend == 0) D->floor = now, D->lost = 0;
        else if (fault == F_ERR || !data_in_doubt()) trouble("a transaction was refused, but only the cache of the system knows", "", "");
    }
}
static void reopen(void) { // opens the folder, says what it holds; then one more transaction must work and last
    acc_declare();
    data_open(S("d"));
    Str *s = acc_dump();
    memcpy(D->opened, s->p, s->len), D->opened[s->len] = 0, D->opened_ok = 1;
    Answer a;
    acc_route(S("[{\"k\": \"add\", \"t\": \"Team\", \"v\": {\"name\": \"after the crash\"}}]"), &a);
    if (a.status != 200 || data_sync() < a.wait) _exit(78);
    s = acc_dump();
    i64 k = strlen(D->opened) + 1;
    memcpy(D->opened + k, s->p, s->len), D->opened[k + s->len] = 0;
    _exit(0);
}
static void look(void) { // opens the folder and says what it holds, as a route would, and changes nothing
    acc_declare();
    data_open(S("d"));
    Str *s = acc_dump();
    memcpy(D->opened, s->p, s->len), D->opened[s->len] = 0;
    _exit(0);
}
static int run_child(void (*f)(void)) {
    fflush(stdout);
    memset(fds, 0, sizeof fds);
    pid_t p = fork();
    if (p == 0) { f(); _exit(0); }
    int st;
    waitpid(p, &st, 0);
    return WIFEXITED(st) ? WEXITSTATUS(st) : 1000 + WTERMSIG(st);
}
static i64 server_lines;
static void server(void) {
    acc_declare();
    counting = true;
    data_open(S("d"));
    D->confirmed = D->current = D->floor = add_state(acc_dump());
    acc_before_commit = trying;
    serve(0, server_lines, true);
}
static void reset_disk(void) {
    for (i64 k = 0; k < NFILES; k++) D->f[k].used = 0;
    memset(&D->now, 0, sizeof D->now), memset(&D->durable, 0, sizeof D->durable), memset(D->refused, 0, sizeof D->refused);
    D->nsteps = D->nbytes = D->calls = D->nstates = D->confirmed = D->current = D->ntext = D->opened_ok = D->stores = D->floor = D->lost = D->trying = 0, D->report[0] = D->said[0] = 0;
}
static i64 bad;
static struct { const char *name; i64 runs, opened, behind, known, flight; } tally[24];

static void crash_all(i64 step) { // every step-th call; SIM_FROM=0..step-1: which of them, for several processes side by side
    i64 first_call = getenv("SIM_FROM") ? atoi(getenv("SIM_FROM")) : 0;
    static const struct { const char *name; i64 kind, err; } faults[] = {
        {"killed before or in the middle of a call", F_KILL, 0}, {"killed after a call", F_KILL_AFTER, 0}, {"one call gives EIO", F_ERR, 5},
        {"one call gives ENOSPC", F_ERR, 28}, {"one short write or read", F_SHORT, 0}, {"one EINTR", F_EINTR, 0}, {"the disk is full from here on", F_FULL, 0},
        {"every fsync fails from here on", F_FSYNCS, 0}, {"every call fails from here on", F_ALL, 0}, {"fsync and truncate fail for 12 calls", F_FSYNC_TRUNC, 0},
        // counted from a write, cut or fsync, and only these: which of four in a row fail, on a disk that forgets as Linux does
        {"fails: 1", F_FOUR, 1}, {"fails: 1 2", F_FOUR, 3}, {"fails: 1 3", F_FOUR, 5}, {"fails: 1 4", F_FOUR, 9},
        {"fails: 1 2 3", F_FOUR, 7}, {"fails: 1 2 4", F_FOUR, 11}, {"fails: 1 3 4", F_FOUR, 13}, {"fails: 1 2 3 4", F_FOUR, 15}};
    reset_disk(), fault = F_NONE, fault_at = -1;
    int code = run_child(server);
    i64 calls = D->calls, stores = D->stores;
    printf("%lld transactions, %lld system calls, ended with %d %s\n", (long long)server_lines, (long long)calls, code, D->report);
    if (code) { bad++; return; }
    Disk *save = malloc(sizeof(Disk));
    u64 seed = 7;
    for (size_t k = 0; k < sizeof faults / sizeof faults[0]; k++) {
        tally[k].name = faults[k].name;
        bool pair = faults[k].kind == F_FOUR;
        for (i64 at = 1 + ((i64)k + first_call) % step; at <= (pair ? stores : calls) && bad < 12; at += step) {
            reset_disk(), fault = faults[k].kind, fault_errno = faults[k].err, fault_at = at;
            code = run_child(server);
            fault = F_NONE, fault_at = -1, tally[k].runs++;
            const char *problem = code == 0 || code == 99 || code == 1 ? 0 : D->report[0] ? D->report : "the server crashed";
            if (problem) printf("FOUND: %s, at call %lld (number %lld), code %d\n    %s\n    %s\n", faults[k].name, (long long)at, (long long)D->last_call, code, problem, D->said), bad++;
            if (problem) continue;
            memcpy(save, D, sizeof(Disk));
            // Only the process dies, the next one shows what it finds, then the power fails: what it has shown is still there.
            if (run_child(look) == 0) {
                static char shown[1 << 20];
                strcpy(shown, D->opened);
                bool cannot_know = forgotten();
                power_off(0, &seed);
                if (cannot_know) tally[k].known++; // the program ended after a failed fsync, before the cut: no start can know it
                else if (run_child(look) || strcmp(shown, D->opened))
                    printf("FOUND: %s, at call %lld (number %lld): the next start showed what was not on the disk\n      %.200s\n      %.200s\n", faults[k].name, (long long)at, (long long)D->last_call, shown, D->opened), bad++;
            }
            memcpy(D, save, sizeof(Disk));
            for (i64 v = 0; v < 6; v++) {
                if (v) memcpy(D, save, sizeof(Disk));
                power_off(v, &seed);
                int o = run_child(reopen);
                if (o != 0) { printf("FOUND: %s, at call %lld (number %lld), variant %lld: cannot be opened again: %d %s\n", faults[k].name, (long long)at, (long long)D->last_call, (long long)v, o, D->said), bad++; continue; }
                tally[k].opened++;
                i64 hit = -1, refused = -1;
                bool nobody_knows = false; // two changes may lead to the same rows, and a 503 for the second says nothing about the first
                for (i64 i = D->floor; i < D->nstates && hit < 0; i++)
                    if (!strcmp(state_text(i), D->opened)) { if (D->refused[i]) refused = i, nobody_knows |= D->refused[i] == 2; else hit = i; }
                if (D->nstates == 0) continue; // it ended before the folder was open
                if (hit < 0 && D->trying && refused == D->nstates - 1) hit = refused, tally[k].flight++; // the one that was being written
                if (hit < 0 && refused >= 0 && !nobody_knows) { // the client was told that it did not happen
                    printf("FOUND: %s, at call %lld (number %lld): a change that was refused is there\n", faults[k].name, (long long)at, (long long)D->last_call), bad++;
                    continue;
                }
                if (hit < 0 && refused < 0) {
                    i64 old = -1;
                    for (i64 i = 0; i < D->floor; i++) if (!strcmp(state_text(i), D->opened)) old = i;
                    printf("FOUND: %s, at call %lld (number %lld), variant %lld: %s (state %lld, confirmed %lld of %lld)\n      %.300s\n", faults[k].name, (long long)at, (long long)D->last_call,
                           (long long)v, old >= 0 ? "CONFIRMED CHANGES ARE LOST" : "rows that never were", (long long)old, (long long)D->confirmed, (long long)D->nstates, D->opened), bad++;
                    continue;
                }
                if (hit < 0) tally[k].behind++; // a change whose answer was 500 is there after all
                char second[1 << 20];
                strcpy(second, D->opened + strlen(D->opened) + 1);
                power_off(0, &seed);
                o = run_child(reopen);
                if (o != 78 || strcmp(second, D->opened)) // 78: the name is taken now
                    printf("FOUND: %s, at call %lld, variant %lld: what was added after the crash did not last (%d)\n", faults[k].name, (long long)at, (long long)v, o), bad++;
            }
        }
        printf("%-45s %6lld runs, %7lld openings, %lld with the change in flight, %lld with a change that nobody was told about, %lld ended before the cut\n", faults[k].name, (long long)tally[k].runs, (long long)tally[k].opened, (long long)tally[k].flight, (long long)tally[k].behind, (long long)tally[k].known), fflush(stdout);
    }
}

static void alloc_all(void) {
    acc_declare();
    data_open(S("d"));
    D->current = D->confirmed = add_state(acc_dump());
    i64 tried = 0, through = 0;
    for (i64 i = 0; i < nlines; i++) {
        D->nstates = D->ntext = 0;
        Str *before = acc_dump();
        for (i64 at = 1;; at++) {
            Answer a;
            allocs = 0, alloc_fails_at = at;
            acc_route(str_c(lines[i]), &a);
            bool hit = alloc_fails_at < 0;
            alloc_fails_at = -1;
            request_over();
            Str *now = acc_dump();
            Str *ix = acc_check_indexes();
            if (ix) { printf("FOUND: transaction %lld, allocation %lld fails: %s\n   %s\n", (long long)i, (long long)at, cpath(ix), lines[i]), bad++; return; }
            if (!hit) break;
            tried++;
            if (a.status == 200) { // it went through: an index was not made, or the file was not written anew. The same again, for the allocations after this one
                D->nstates = D->ntext = 0, before = now, through++;
                continue;
            }
            if (!strEq(before, now)) { printf("FOUND: transaction %lld, allocation %lld fails: something stays\n   %s\n%s\n%s\n", (long long)i, (long long)at, lines[i], cpath(before), cpath(now)), bad++; return; }
        }
        data_sync();
        power_off(1, &(u64){1}); // no history of writes
    }
    printf("%lld transactions, %lld allocations that failed, %lld of them did no harm\n", (long long)nlines, (long long)tried, (long long)through);
}

static void open_only(void) { acc_declare(); data_open(S("d")); Str *s = acc_dump(); memcpy(D->opened, s->p, s->len), D->opened[s->len] = 0; }
static void damage_all(const char *path) {
    static u8 whole[1 << 16], now[1 << 16];
    FILE *f = fopen(path, "r");
    i64 n = fread(whole, 1, sizeof whole, f), same = 0, other = 0, refused = 0, schema = 0;
    fclose(f);
    char *clean = 0;
    for (i64 k = -1; k < n * 8 + n; k++) {
        i64 len = k < n * 8 ? n : k - n * 8;
        memcpy(now, whole, n);
        if (k >= 0 && k < n * 8) now[k / 8] ^= 1 << k % 8;
        reset_disk();
        D->f[0].used = 1, memcpy(D->f[0].data, now, len), D->f[0].len = len, snprintf(D->now.name[0], 40, "tables.jsonl"), D->now.file[0] = 0;
        power_off(1, 0);
        int c = run_child(open_only);
        bool kept = D->f[0].len == len && !memcmp(D->f[0].data, now, len);
        if (k < 0) clean = strdup(D->opened);
        if (c == 0) { if (strcmp(clean, D->opened)) other++; else same++; }
        else if (c == 4) schema++;
        else if (c == 1 && kept) refused++;
        else printf("FOUND: case %lld: ended with %d, the file is %s: %.300s\n", (long long)k, c, kept ? "as it was" : "CHANGED", D->said), bad++;
        if (c != 0 && !kept) printf("FOUND: case %lld: refused, but the file has changed\n", (long long)k), bad++;
    }
    printf("%lld bytes: %lld opened with the same rows, %lld with other rows, %lld refused, %lld need a schema change\n", (long long)n, (long long)same, (long long)other, (long long)refused, (long long)schema);
}

// Regression checks for OOM-in-try atomicity, zero-alloc tx_undo, iterative deep rules_inside, mutable enum copies,
// arena-safe tables_init, write_file w==0 guard, and json_conv struct defaults.
static Str *reg_nonneg(u64 v) { return rule_range_int((i64)v, 1, 0, 0, 0); }
static Str *reg_zip(u64 v) { return rule_range_int((i64)v, 1, 0, 1, 99999); }
static List *reg_def_list;
static u64 reg_def_fn(void) { return (u64)reg_def_list; }

static Desc *reg_desc(i64 kind, i64 n, i64 words) {
    Desc *d = rt_alloc(16 + 8 * (words ? words : 1), SCAN);
    d->kind = kind, d->n = n;
    return d;
}

typedef struct DeepArg { TableDecl *td; i64 pairs; i64 bad_n; Str *err; } DeepArg;
static void *deep_rules_thread(void *arg) {
    DeepArg *da = (DeepArg *)arg;
    u64 a = 0;
    for (i64 i = 0; i < da->pairs; i++) {
        u64 *pb = rt_alloc(8, SCAN); pb[0] = a;
        u64 *pa = rt_alloc(16, SCAN); pa[0] = (u64)pb, pa[1] = (u64)(i == 0 ? da->bad_n : 1);
        a = (u64)pa;
    }
    TryFrame f;
    Str *e = rt_try_enter(&f);
    if (!e) {
        u64 row[2] = {0, a};
        table_add(da->td, row);
        rt_try_leave(&f);
    } else da->err = e;
    return 0;
}

// 7. A change inside of another one of the same row is refused, and there is no memory to take it back.
u64 map_pop(void *m, u64 k);
static Desc *fields(const char *name, i64 n, const char *const *names, Desc *const *types) {
    Desc *d = reg_desc(K_STRUCT, n, 1 + 4 * n);
    d->args[0] = (Desc *)str_c(name);
    for (i64 i = 0; i < n; i++) d->args[1 + 2 * i] = (Desc *)str_c(names[i]), d->args[2 + 2 * i] = types[i];
    return d;
}
static u64 *reg_box(Desc *d_int) {
    u64 *b = rt_alloc(32, SCAN);
    b[0] = 0, b[1] = (u64)list_new(0, 8, ATOMIC), b[2] = (u64)map_new(d_int, ATOMIC, SCAN), b[3] = (u64)map_new(d_int, ATOMIC, ATOMIC);
    for (i64 i = 0; i < 20; i++) {
        List *l = list_new(0, 8, ATOMIC);
        list_push(l, (u64)i), map_set((void *)b[2], (u64)i, (u64)l), map_set((void *)b[3], (u64)i, (u64)i);
    }
    return b;
}
static void reg_change(u64 *b, i64 by) { // of a Box: n, xs, lists: {int: [int]} and nums: {int: int}, both with entries removed
    b[0] += (u64)by, list_push((List *)b[1], (u64)by);
    for (i64 i = 0; (i = map_next((void *)b[2], i, map_len((void *)b[2]))) >= 0; i++) list_push((List *)map_val((void *)b[2], i), (u64)by);
    map_pop((void *)b[2], (u64)by), map_pop((void *)b[3], (u64)by + 1), map_set((void *)b[3], (u64)by + 100, 1);
}
static u64 reg_inside(Row r, i64 i) { // parts of the row, down to a list behind entries that were removed
    u64 *b = i < 3 ? (u64 *)r[2] : (u64 *)list_get((List *)r[3], 1);
    return i % 3 == 0 ? b[1] : i % 3 == 1 ? b[2] : map_val((void *)b[2], 19);
}
static Str *reg_text(TableDecl *td, Row r) { // outlives the request
    bool was = rt_arena_on;
    rt_arena_on = false;
    Str *s = rt_show(td->row, (u64)r);
    rt_arena_on = was;
    return s;
}
static i64 reg_said(const char *what, bool outside, bool free, int deep, Str *e, i64 at, Str *was, Str *stored, Str *now) {
    if (bad++ > 20) return 0;
    printf("FOUND: regress take back, caught %s, %s, %d deep, allocation %lld (%.60s): %s\n", outside ? "outside" : "inside", free ? "free" : "taken", deep, (long long)at, e ? cpath(e) : "no error", what);
    i64 a = 0, b = 0;
    while (a < now->len && a < was->len && now->p[a] == was->p[a]) a++;
    while (b < now->len && b < stored->len && now->p[b] == stored->p[b]) b++;
    printf("  not as before from  %.70s\n  not as stored from  %.70s\n", cpath(now) + (a > 20 ? a - 20 : 0), cpath(now) + (b > 20 ? b - 20 : 0));
    return 0;
}
// The row is as before the change that is refused, or it has all of what that one has stored, as after any other failure in
// the middle of a change; never some of both. free: the change is refused only because there is no memory.
static i64 reg_take_back(TableDecl *td, Desc *d_int, bool outside, int deep, bool free, i64 at) {
    tables_reset(), request_over();
    i64 had = blocks;
    u64 *b = reg_box(d_int), *b2 = reg_box(d_int), *b3 = reg_box(d_int), *b4 = reg_box(d_int);
    void *kept = map_new(td->row->args[4], SCAN, SCAN);
    map_set(kept, (u64)S("k"), (u64)b3);
    List *boxes = list_new(0, 8, SCAN);
    list_push(boxes, (u64)b2), list_push(boxes, (u64)b4);
    u64 fresh[6] = {0, (u64)S("a"), (u64)b, (u64)boxes, (u64)kept, (u64)S("note")}, other[6] = {0, (u64)S("b"), (u64)b, (u64)boxes, (u64)kept, (u64)S("note")};
    Row r = table_add(td, fresh);
    table_add(td, other);
    u64 cond[2] = {1, (u64)S("b")};
    table_find(td, 1, cond);
    tx_commit();
    // what the methods have in their variables
    table_before(td, r);
    u64 *box = (u64 *)r[2];
    reg_change(box, 1), reg_change((u64 *)list_get((List *)r[3], 1), 1);
    for (int i = 1; i < deep; i++) table_before(td, r), reg_change(box, 1 + i), table_after(td, r), table_before(td, r), reg_change(box, 5 + i);
    static Str *was, *stored, *now, *end;
    static bool hit, whole;
    was = stored = now = reg_text(td, r);
    i64 open = outside ? 0 : tables_changing();
    u64 in[6];
    for (i64 i = 0; i < 6; i++) in[i] = reg_inside(r, i);
    TryFrame f;
    Str *e = rt_try_enter(&f);
    if (!e) {
        table_before(td, r);
        reg_change(box, 10), reg_change((u64 *)list_get((List *)r[3], 1), 11), reg_change((u64 *)map_val((void *)r[4], 0), 12);
        r[5] = (u64)S("other"), r[1] = (u64)(free ? S("c") : S("b"));
        stored = reg_text(td, r);
        allocs = 0, alloc_fails_at = at;
        table_after(td, r);
        rt_try_leave(&f);
    }
    hit = alloc_fails_at < 0, alloc_fails_at = -1;
#define SAY(what) return reg_said(what, outside, free, deep, e, at, was, stored, now)
    if (e) {
        now = reg_text(td, r);
        if (hit ? !strEq(now, was) && !(rt_is_no_memory(e) && strEq(now, stored)) : !strEq(now, was) || rt_is_no_memory(e)) SAY("the row is torn, or not as before although there was memory");
        if (strEq(now, was)) // the same objects, at the same places
            for (i64 i = 0; i < 6; i++)
                if (reg_inside(r, i) != in[i]) SAY("a part of the row is another one");
        table_give_up(open);
        now = reg_text(td, r);
    } else now = reg_text(td, r);
    if (e ? free && !hit : !free) SAY("refused or not"); // (that what a change inside could go back to is not remembered is no failure)
    whole = strEq(now, stored);
    if (!whole && !strEq(now, was)) SAY("the row is torn at the end of the change");
    if (outside && e && !free && whole) SAY("a row that is wrong was kept");
    if (!outside || !e) { // the methods around it go on, with the same box
        if ((u64)box != r[2]) SAY("the box is another one");
        list_push((List *)box[1], 77);
        stored = reg_text(td, r);
        for (int i = deep; i > 0; i--) {
            Str *err = rt_try_enter(&f);
            if (!err) table_after(td, r), rt_try_leave(&f);
            else if (!whole || free) { e = err; SAY("the end of a change around it was refused"); }
            else table_give_up(i - 1);
        }
        now = reg_text(td, r);
        // Wrong, and refused by the ends of all: as the last change that was allowed has left it, and that is as before.
        if (!strEq(now, whole && !free ? was : stored)) SAY("the row at the end");
    }
    if (tables_changing()) SAY("a change is open");
    u64 names[2] = {1, r[1]};
    if (table_find(td, 1, names) != r) SAY("the row is not found by its name");
    end = now;
    tx_commit(), request_over();
    now = reg_text(td, r);
    if (!strEq(now, end)) SAY("the row after the transaction");
    tables_reset(), request_over();
    if (blocks > had && at > 0) SAY("blocks are left");
    return hit;
#undef SAY
}
static void reg_take_backs(void) {
    Desc *d_int = reg_desc(K_INT, 0, 0), *d_str = reg_desc(K_STR, 0, 0), *d_xs = reg_desc(K_LIST, 1, 1), *d_lists = reg_desc(K_MAP, 2, 2), *d_nums = reg_desc(K_MAP, 2, 2);
    d_xs->args[0] = d_int, d_lists->args[0] = d_int, d_lists->args[1] = d_xs, d_nums->args[0] = d_int, d_nums->args[1] = d_int;
    Desc *d_box = fields("Box", 4, (const char *[]){"n", "xs", "lists", "nums"}, (Desc *[]){d_int, d_xs, d_lists, d_nums});
    Desc *d_boxes = reg_desc(K_LIST, 1, 1), *d_kept = reg_desc(K_MAP, 2, 2);
    d_boxes->args[0] = d_box, d_kept->args[0] = d_str, d_kept->args[1] = d_box;
    TableDecl *td = rt_alloc(sizeof(TableDecl), SCAN);
    td->name = S("Nest"), td->at = S("t:1"), td->ncols = 6;
    td->cols = rt_alloc(6 * sizeof(ColumnDecl), SCAN);
    static const char *const names[] = {"id", "name", "box", "boxes", "kept", "note"}, *const types[] = {"int", "str", "Box", "[Box]", "{str: Box}", "str"};
    for (i64 i = 0; i < 6; i++) td->cols[i] = (ColumnDecl){.name = str_c(names[i]), .type = str_c(types[i]), .at = td->at, .flags = i < 2 ? COL_INDEX | (i ? COL_UNIQUE : 0) : 0};
    td->row = fields("Nest", 6, names, (Desc *[]){d_int, d_str, d_box, d_boxes, d_kept, d_str});
    ProgramDecl p = {.ntables = 1, .tables = &td};
    tables_init(&p);
    i64 tried = 0;
    reg_take_back(td, d_int, false, 1, true, -1); // some buffers stay
    for (int k = 0; k < 24; k++) // where the error is caught, how deep it is, why it is refused, and whether a request has its own memory
        for (i64 at = 1;; at++, tried++) {
            rt_arena_on = k >= 12;
            i64 hit = reg_take_back(td, d_int, k & 1, 1 + k / 4 % 3, k >> 1 & 1, at);
            rt_arena_on = false;
            if (!hit) break;
        }
    if (tried < 300) printf("FOUND: regress take back: only %lld allocations\n", (long long)tried), bad++;
}

// 8. A value that holds a NaN is found by nobody, not even by itself, with an index and without one.
static void reg_nan_search(void) {
    Desc *d_int = reg_desc(K_INT, 0, 0), *d_flt = reg_desc(K_FLOAT, 0, 0), *d_enum = reg_desc(K_ENUM, 1, 2);
    Variant *some = rt_alloc(sizeof(Variant) + 8, SCAN);
    some->name = S("Some"), some->n = 1, some->args[0] = d_flt;
    d_enum->args[0] = (Desc *)S("Maybe"), d_enum->args[1] = (Desc *)some;
    TableDecl *td = rt_alloc(sizeof(TableDecl), SCAN);
    static const char *const names[] = {"id", "n", "e"}, *const types[] = {"int", "int", "Maybe"};
    td->name = S("M"), td->at = S("t:1"), td->ncols = 3, td->cols = rt_alloc(3 * sizeof(ColumnDecl), SCAN);
    for (i64 i = 0; i < 3; i++) td->cols[i] = (ColumnDecl){.name = str_c(names[i]), .type = str_c(types[i]), .at = td->at, .flags = COL_INDEX};
    td->row = fields("M", 3, names, (Desc *[]){d_int, d_int, d_enum});
    ProgramDecl p = {.ntables = 1, .tables = &td};
    for (int k = 0; k < 2; k++) {
        index_room = k ? NEVER : ALWAYS;
        tables_init(&p);
        Row r[2];
        for (i64 i = 0; i < 2; i++) {
            u64 *e = rt_alloc(16, SCAN);
            e[0] = 0, e[1] = float_bits(i ? 1.5 : __builtin_nan(""));
            r[i] = table_add(td, (u64[]){0, 1, (u64)e});
        }
        for (i64 turn = 0; turn < 4; turn++) { // before the third turn the index of n is made as well
            i64 i = turn & 1;
            u64 conds[] = {2, r[i][2], 1, 1, 2, r[i][2]}; // e; e and n; n and e
            if (turn == 2 && table_count(td, 1, conds + 2) != 2) printf("FOUND: regress NaN search: n\n"), bad++;
            i64 got[] = {table_count(td, 1, conds), table_count(td, 2, conds), table_count(td, 2, conds + 2), table_all(td, 1, conds)->len, table_all(td, 2, conds + 2)->len, table_find(td, 1, conds) == r[i]};
            for (int c = 0; c < 6; c++)
                if (got[c] != i) printf("FOUND: regress NaN search %s an index, row %lld, question %d: %lld\n", k ? "without" : "with", (long long)i, c, (long long)got[c]), bad++;
        }
        tx_undo(), request_over();
    }
    // 9. A script or a migrate that finds no room for an index gets an error, and the next search does not have to pay for it.
    tables_serving(false), tables_init(&p);
    for (int k = 0; k < 2; k++) {
        u64 *e = rt_alloc(16, SCAN);
        e[0] = 0, e[1] = float_bits(1.5);
        if (k == 0) table_add(td, (u64[]){0, 1, (u64)e});
        i64 got = -1;
        allocs = 0, alloc_fails_at = k ? -1 : 1;
        TryFrame f;
        if (!rt_try_enter(&f)) got = table_count(td, 1, (u64[]){1, 1}), rt_try_leave(&f);
        if (got != (k ? 1 : -1)) printf("FOUND: regress a search before the service runs, %s: %lld\n", k ? "with room" : "without room", (long long)got), bad++;
    }
    // 10. Rows with equal values from before keep them (COL_DOUBLES): their other columns can change, but nobody gets such a value.
    td->ncols = 2, td->row = fields("M", 2, names, (Desc *[]){d_int, d_int});
    for (int k = 0; k < 2; k++) {
        tx_undo(), request_over(), td->cols[1].flags = COL_INDEX, tables_init(&p), index_room = k ? NEVER : ALWAYS, tables_serving(true);
        Row r[3];
        for (i64 i = 0; i < 3; i++) r[i] = table_add(td, (u64[]){0, 1 + i / 2});
        td->cols[1].flags |= COL_UNIQUE | COL_DOUBLES;
        for (int c = 0; c < 4; c++) { // the pair stays; its value is set again; the other one takes it; a new row has it
            bool ok = false;
            TryFrame f;
            if (!rt_try_enter(&f)) {
                if (c == 3) table_add(td, (u64[]){0, 1});
                else table_before(td, r[c]), r[c][1] = 1, table_after(td, r[c]);
                ok = true, rt_try_leave(&f);
            }
            if (ok != (c < 2) || r[2][1] != 2) printf("FOUND: regress equal values from before, %s an index, change %d: %s\n", k ? "without" : "with", c, ok ? "made" : "refused"), bad++;
        }
    }
    index_room = ALWAYS, tx_undo(), request_over();
}

// 11. A delete with all that goes with it: without indexes the same rows go, they are written to the file in the same order, and the
// same row keeps it from going.
static u64 reg_ref(u32 *turn, i64 n, bool opt) { // one of the rows 1 to n, or often none
    u32 x = *turn = *turn * 1664525 + 1013904223;
    if (!opt) return 1 + (x >> 8) % (u64)n;
    if (n == 0 || x >> 30) return 0;
    u64 *box = rt_alloc(8, ATOMIC);
    *box = 1 + (x >> 8) % (u64)n;
    return (u64)box;
}
static void reg_trees(void) {
    i64 kept = 0;
    static u8 first[CAP], now[CAP];
    for (u32 seed = 1; seed <= 300; seed++) {
        i64 len = 0, was = 0;
        for (int k = 0; k < 3; k++) {
            data_close(), reset_disk(), tables_reset(), memset(fds, 0, sizeof fds); // the folder stays open for its lock
            acc_declare_tree(), data_open(S("d"));
            index_room = k == 0 ? ALWAYS : k == 1 ? NEVER : AT_TIMES;
            u32 turn = seed;
            for (i64 i = 0; i < 4; i++) table_add(acc_table(0), (u64[]){0, (u64)i});
            for (i64 i = 0; i < 25; i++) table_add(acc_table(1), (u64[]){0, reg_ref(&turn, 4, false), reg_ref(&turn, i, true)});
            for (i64 i = 0; i < 50; i++) table_add(acc_table(2), (u64[]){0, reg_ref(&turn, i, true), reg_ref(&turn, 25, false), reg_ref(&turn, 4, true)});
            for (i64 i = 0; i < 6; i++) table_add(acc_table(3), (u64[]){0, reg_ref(&turn, 50, true), reg_ref(&turn, 25, true)});
            tx_commit(), data_sync(), request_over();
            len = 0;
            for (i64 i = 0; i < 12; i++) {
                TableDecl *td = acc_table(i % 3);
                Row r = table_get(td, (i64)reg_ref(&turn, i % 3 == 0 ? 4 : 25 * (i % 3), false));
                if (!r) continue;
                TryFrame f;
                Str *e = rt_try_enter(&f);
                if (!e) table_delete(td, r), rt_try_leave(&f);
                else tx_undo(), memcpy(now + len, e->p, e->len), len += e->len, kept++;
                tx_commit(), data_sync(), request_over();
            }
            File *f = &D->f[D->now.file[lookup("d/tables.jsonl")]];
            memcpy(now + len, f->data, f->len), len += f->len;
            if (k == 0) memcpy(first, now, len), was = len;
            else if (len != was || memcmp(first, now, len)) {
                i64 at = 0;
                while (at < len && at < was && first[at] == now[at]) at++;
                printf("FOUND: regress trees, seed %u, indexes %s: another file or answer\n  with     %.60s\n  without  %.60s\n", seed, k == 1 ? "never" : "at times", first + at, now + at), bad++;
            }
        }
    }
    if (kept < 300 || kept > 6000) printf("FOUND: regress trees: %lld deletes were refused\n", (long long)kept), bad++;
    index_room = ALWAYS, data_close(), reset_disk(), tables_reset();
}

static void regress_all(void) {
    // 1. OOM inside `try` on table_add, table_after (rule/unique/fk), and cascade table_delete.
    acc_declare();
    for (int mode = 0; mode < 5; mode++) {
        for (i64 at = 1; at <= 120; at++) {
            data_close();
            reset_disk();
            tables_reset();
            data_open(S("d"));
            Answer a;
            acc_route(S("[{\"k\":\"add\",\"t\":\"Team\",\"v\":{\"name\":\"t1\"}},{\"k\":\"add\",\"t\":\"Team\",\"v\":{\"name\":\"t2\"}},"
                        "{\"k\":\"add\",\"t\":\"Person\",\"v\":{\"email\":\"a@x\",\"team\":1,\"nick\":\"n1\",\"age\":10,\"score\":1.0,\"level\":\"Low\",\"tags\":[],\"by\":{},\"addr\":{\"city\":\"c\"},\"shape\":\"Dot\",\"js\":null,\"pos\":[1,\"a\"]}},"
                        "{\"k\":\"add\",\"t\":\"Person\",\"v\":{\"email\":\"b@x\",\"team\":1,\"nick\":\"n2\",\"age\":20,\"score\":2.0,\"level\":\"Low\",\"tags\":[],\"by\":{},\"addr\":{\"city\":\"c\"},\"shape\":\"Dot\",\"js\":null,\"pos\":[2,\"b\"]}},"
                        "{\"k\":\"add\",\"t\":\"Pair\",\"v\":{\"a\":1,\"b\":1}}]"), &a);
            if (a.status != 200) { printf("FOUND: regress setup failed (%lld): %s\n", (long long)a.status, cpath(a.text)); bad++; return; }
            TableDecl *team = acc_table(0), *person = acc_table(1);
            // Warm indexes before OOM sweep.
            u64 cond[2] = {1, (u64)S("t1")};
            table_find(team, 1, cond);
            u64 pcond[2] = {1, (u64)S("a@x")};
            Row p1 = table_find(person, 1, pcond);
            Row t1 = table_get(team, 1);
            i64 prev_teams = table_size(team), prev_persons = table_size(person), prev_pairs = table_size(acc_table(2));
            bool caught = false;
            TryFrame f;
            allocs = 0, alloc_fails_at = at;
            Str *err = rt_try_enter(&f);
            if (!err) {
                if (mode == 0) { // table_add
                    u64 fresh[3] = {0, (u64)S("t3"), 0};
                    table_add(team, fresh);
                } else if (mode == 1) { // table_after rule violation (age=999)
                    table_before(person, p1), p1[5] = 999, table_after(person, p1);
                } else if (mode == 2) { // table_after unique clash (email="b@x")
                    table_before(person, p1), p1[1] = (u64)S("b@x"), table_after(person, p1);
                } else if (mode == 3) { // table_after dangling FK (team=9999)
                    table_before(person, p1), p1[2] = 9999, table_after(person, p1);
                } else { // cascade table_delete of Team 1 (deletes Team 1 + 2 Persons + 1 Pair)
                    table_delete(team, t1);
                }
                rt_try_leave(&f);
            } else caught = true;
            bool hit = alloc_fails_at < 0;
            alloc_fails_at = -1;
            Str *ix = acc_check_indexes();
            if (ix) { printf("FOUND: regress mode %d at %lld: %s\n", mode, (long long)at, cpath(ix)); bad++; return; }
            if (mode >= 1 && mode <= 3 && !caught) { printf("FOUND: regress mode %d at %lld allowed invalid row\n", mode, (long long)at); bad++; return; }
            if (mode == 4) {
                i64 nt = table_size(team), np = table_size(person), nr = table_size(acc_table(2));
                bool all_gone = nt == prev_teams - 1 && np == 0 && nr == 0;
                bool none_gone = nt == prev_teams && np == prev_persons && nr == prev_pairs;
                if (!all_gone && !none_gone) { printf("FOUND: regress cascade partial delete at %lld: %lld/%lld/%lld\n", (long long)at, (long long)nt, (long long)np, (long long)nr); bad++; return; }
            }
            // Commit & reopen: disk must match memory and never brick!
            tx_commit();
            data_sync();
            Str *mem = acc_dump();
            power_off(1, &(u64){1});
            int rc = run_child(open_only);
            if (rc != 0) { printf("FOUND: regress mode %d at %lld bricked reopen (%d): %s\n", mode, (long long)at, rc, D->said); bad++; return; }
            if (strcmp(cpath(mem), D->opened)) { printf("FOUND: regress mode %d at %lld disk diverged from memory\n", mode, (long long)at); bad++; return; }
            if (!hit) break;
        }
    }

    // 2. Persistent OOM during tx_undo (zero allocations, including open row mid-change & lazy index).
    {
        data_close();
        reset_disk();
        tables_reset();
        data_open(S("d"));
        Answer a;
        acc_route(S("[{\"k\":\"add\",\"t\":\"Team\",\"v\":{\"name\":\"t1\"}},{\"k\":\"add\",\"t\":\"Team\",\"v\":{\"name\":\"t2\"}}]"), &a);
        Str *before = acc_dump();
        TableDecl *team = acc_table(0);
        Row t1 = table_get(team, 1), t2 = table_get(team, 2);
        u64 fresh[3] = {0, (u64)S("t3"), 0};
        table_add(team, fresh);
        table_before(team, t1), t1[1] = (u64)S("t1b"), table_after(team, t1);
        table_before(team, t1), t1[1] = (u64)S("t1c"); // open mid-change without table_after!
        u64 cond[2] = {1, (u64)S("t1b")};
        table_find(team, 1, cond); // build index mid-tx
        u64 both[4] = {1, (u64)S("t1b"), 2, 0}; // its name is t1c, though the index still has it under t1b
        if (table_count(team, 2, both) || table_find(team, 2, both) || table_all(team, 2, both)->len) { printf("FOUND: regress a row in the middle of a change is found by what it was\n"); bad++; return; }
        both[1] = (u64)S("t3");
        if (table_count(team, 2, both) != 1 || !table_find(team, 2, both) || table_all(team, 2, both)->len != 1) { printf("FOUND: regress another row is not found in the middle of a change\n"); bad++; return; }
        table_delete(team, t2);
        alloc_fails_always = true;
        tx_undo(); // must not call rt_alloc once!
        alloc_fails_always = false;
        if (tx_changed()) { printf("FOUND: regress tx_undo left tx_changed!=0\n"); bad++; return; }
        Str *after = acc_dump(), *ix = acc_check_indexes();
        if (!strEq(before, after)) { printf("FOUND: regress tx_undo state mismatch\n"); bad++; return; }
        if (ix) { printf("FOUND: regress tx_undo index mismatch: %s\n", cpath(ix)); bad++; return; }
        // The last rows of a leaf of ids are deleted, then a row is refused: their places must stay for undoing.
        for (i64 at = 1, hit = 1; hit; at++) {
            table_delete(team, table_get(team, 1)), table_delete(team, table_get(team, 2));
            TryFrame f;
            allocs = 0, alloc_fails_at = at;
            if (!rt_try_enter(&f)) table_add(team, fresh), rt_try_leave(&f);
            hit = alloc_fails_at < 0, alloc_fails_at = -1;
            tx_undo();
            if (!strEq(before, acc_dump())) { printf("FOUND: regress undoing after a refused row, allocation %lld\n", (long long)at); bad++; return; }
        }
        data_close();
    }

    // 3. Iterative rules_inside on 100,000-deep RecA<->RecB on a tiny 256 KB thread stack.
    {
        Desc *d_int = reg_desc(K_INT, 0, 0);
        Desc *ra = reg_desc(K_STRUCT, 2, 1 + 4 * 2), *rb = reg_desc(K_STRUCT, 1, 1 + 4 * 1);
        Desc *ora = reg_desc(K_OPT, 1, 1), *orb = reg_desc(K_OPT, 1, 1);
        ora->args[0] = ra, orb->args[0] = rb;
        ra->args[0] = (Desc *)S("RecA");
        ra->args[1] = (Desc *)S("b"), ra->args[2] = orb;
        ra->args[3] = (Desc *)S("n"), ra->args[4] = d_int;
        ra->args[1 + 3 * 2 + 1] = (Desc *)reg_nonneg;
        rb->args[0] = (Desc *)S("RecB");
        rb->args[1] = (Desc *)S("a"), rb->args[2] = ora;
        TableDecl *td = rt_alloc(sizeof(TableDecl), SCAN);
        td->name = S("TR"), td->at = S("t:1"), td->ncols = 2;
        td->cols = rt_alloc(2 * sizeof(ColumnDecl), SCAN);
        td->cols[0].name = S("id"), td->cols[1].name = S("ra");
        td->row = reg_desc(K_STRUCT, 2, 1 + 4 * 2);
        td->row->args[0] = (Desc *)S("TR");
        td->row->args[1] = (Desc *)S("id"), td->row->args[2] = d_int;
        td->row->args[3] = (Desc *)S("ra"), td->row->args[4] = ora;
        ProgramDecl p = {1, 0, 0, 0, &td, 0, 0, 0, 0};
        // Also verify tables_init with rt_arena_on=true (Remark 1).
        rt_arena_on = true;
        tables_init(&p);
        rt_arena_on = false;
        request_over(); // frees any leaked arena allocs -> ASan catches if tables_init used arena!
        pthread_attr_t attr;
        pthread_attr_init(&attr);
        pthread_attr_setstacksize(&attr, 256 * 1024);
        pthread_t th;
        DeepArg da1 = {td, 50000, 1, 0};
        pthread_create(&th, &attr, deep_rules_thread, &da1);
        pthread_join(th, 0);
        if (da1.err) { printf("FOUND: regress deep valid RecA failed: %s\n", cpath(da1.err)); bad++; return; }
        DeepArg da2 = {td, 500, -1, 0};
        pthread_create(&th, &attr, deep_rules_thread, &da2);
        pthread_join(th, 0);
        if (!da2.err || da2.err->len < 20 || memcmp(da2.err->p, "ra.b.a.b.a", 10) ||
            memcmp(da2.err->p + da2.err->len - 20, ".n must be at least 0" + 1, 20)) {
            printf("FOUND: regress deep broken RecA wrong error: %s\n", da2.err ? cpath(da2.err) : "(null)");
            bad++; return;
        }
        pthread_attr_destroy(&attr);
    }

    // 4. Mutable enum payload isolation (arena vs non-arena, 409 rollback, tx_undo).
    {
        Desc *d_int = reg_desc(K_INT, 0, 0), *d_str = reg_desc(K_STR, 0, 0);
        Desc *d_addr = reg_desc(K_STRUCT, 2, 1 + 4 * 2);
        d_addr->args[0] = (Desc *)S("Addr");
        d_addr->args[1] = (Desc *)S("city"), d_addr->args[2] = d_str;
        d_addr->args[3] = (Desc *)S("zip"), d_addr->args[4] = d_int;
        d_addr->args[1 + 3 * 2 + 1] = (Desc *)reg_zip;
        Desc *d_sh = reg_desc(K_ENUM, 2, 4);
        d_sh->args[0] = (Desc *)S("Sh"), d_sh->args[3] = 0;
        Variant *v0 = rt_alloc(16 + 8, SCAN); v0->n = 0, v0->name = S("Dot");
        u64 *s0 = rt_alloc(8, ATOMIC); *s0 = 0; v0->args[0] = (Desc *)s0;
        Variant *v1 = rt_alloc(16 + 24, SCAN); v1->n = 1, v1->name = S("At");
        v1->args[0] = d_addr, v1->args[1] = (Desc *)S("a");
        u64 *s1 = rt_alloc(8, ATOMIC); *s1 = 1; v1->args[2] = (Desc *)s1;
        d_sh->args[1] = (Desc *)v0, d_sh->args[2] = (Desc *)v1;
        TableDecl *td = rt_alloc(sizeof(TableDecl), SCAN);
        td->name = S("E"), td->at = S("t:1"), td->ncols = 2;
        td->cols = rt_alloc(2 * sizeof(ColumnDecl), SCAN);
        td->cols[0].name = S("id"), td->cols[1].name = S("sh");
        td->row = reg_desc(K_STRUCT, 2, 1 + 4 * 2);
        td->row->args[0] = (Desc *)S("E");
        td->row->args[1] = (Desc *)S("id"), td->row->args[2] = d_int;
        td->row->args[3] = (Desc *)S("sh"), td->row->args[4] = d_sh;
        ProgramDecl p = {1, 0, 0, 0, &td, 0, 0, 0, 0};
        tables_init(&p);
        for (int ar = 0; ar < 2; ar++) {
            tables_reset();
            rt_arena_on = ar != 0;
            u64 *a = rt_alloc(16, SCAN); a[0] = (u64)S("nyc"), a[1] = 100;
            u64 *e = rt_alloc(16, SCAN); e[0] = 1, e[1] = (u64)a;
            u64 row[2] = {0, (u64)e};
            Row r = table_add(td, row);
            a[1] = 999999;
            rt_arena_on = false;
            request_over();
            if ((i64)((u64 *)((u64 *)r[1])[1])[1] != 100) { printf("FOUND: regress enum add leak (arena=%d)\n", ar); bad++; return; }
            TryFrame f;
            if (!rt_try_enter(&f)) {
                table_before(td, r);
                ((u64 *)((u64 *)r[1])[1])[1] = 999999;
                table_after(td, r);
                rt_try_leave(&f);
                printf("FOUND: regress enum invalid rule accepted\n"); bad++; return;
            }
            if ((i64)((u64 *)((u64 *)r[1])[1])[1] != 100) { printf("FOUND: regress enum 409 rollback failed\n"); bad++; return; }
            tx_undo();
            if ((i64)((u64 *)((u64 *)r[1])[1])[1] != 100) { printf("FOUND: regress enum tx_undo failed\n"); bad++; return; }
        }
    }

    // 5. files.c write_to w==0 unexpected EOF guard & json.c struct default deep copy.
    {
        reset_disk();
        write_returns_zero = true;
        TryFrame f;
        Str *e = rt_try_enter(&f);
        if (!e) { write_file(S("d/z"), S("abc")); rt_try_leave(&f); }
        write_returns_zero = false;
        if (!e || !strstr(cpath(e), "unexpected EOF")) { printf("FOUND: regress write_file w==0: %s\n", e ? cpath(e) : "(none)"); bad++; return; }

        reg_def_list = list_new(0, 8, ATOMIC);
        list_push(reg_def_list, 7);
        Desc *d_int = reg_desc(K_INT, 0, 0), *d_li = reg_desc(K_LIST, 1, 1);
        d_li->args[0] = d_int;
        Desc *d_s = reg_desc(K_STRUCT, 1, 1 + 4 * 1);
        d_s->args[0] = (Desc *)S("DefS"), d_s->args[1] = (Desc *)S("xs"), d_s->args[2] = d_li;
        d_s->args[1 + 2 * 1 + 0] = (Desc *)reg_def_fn;
        Parser ps = {(const u8 *)"{}", 2, 0, 0};
        u64 *got = (u64 *)json_conv(json_value(&ps, S("")), d_s);
        list_push((List *)got[0], 99);
        if (reg_def_list->len != 1) { printf("FOUND: regress json_conv shared mutable struct default\n"); bad++; return; }
    }
    // 6. NaN index_room -> index_add OOM (table_add & table_after), table_give_up arena guard, {float:[int]} NaN value_copy.
    {
        Desc *d_int = reg_desc(K_INT, 0, 0), *d_str = reg_desc(K_STR, 0, 0), *d_flt = reg_desc(K_FLOAT, 0, 0);
        Desc *d_li = reg_desc(K_LIST, 1, 1); d_li->args[0] = d_int;
        u64 nan_bits = float_bits(__builtin_nan(""));
        TableDecl *td = rt_alloc(sizeof(TableDecl), SCAN);
        td->name = S("F"), td->at = S("t:1"), td->ncols = 3;
        td->cols = rt_alloc(3 * sizeof(ColumnDecl), SCAN);
        td->cols[0] = (ColumnDecl){S("id"), S("int"), 0, td->at, COL_INDEX, 0, 0};
        td->cols[1] = (ColumnDecl){S("name"), S("str"), 0, td->at, COL_INDEX | COL_UNIQUE, 0, 0};
        td->cols[2] = (ColumnDecl){S("score"), S("float"), 0, td->at, COL_INDEX | COL_UNIQUE, 0, 0};
        td->row = reg_desc(K_STRUCT, 3, 1 + 4 * 3);
        td->row->args[0] = (Desc *)S("F");
        td->row->args[1] = (Desc *)S("id"), td->row->args[2] = d_int;
        td->row->args[3] = (Desc *)S("name"), td->row->args[4] = d_str;
        td->row->args[5] = (Desc *)S("score"), td->row->args[6] = d_flt;
        ProgramDecl p = {1, 0, 0, 0, &td, 0, 0, 0, 0};
        // 6a: table_after r1.score = NaN & 6b: table_add(score = NaN) at used=7/size=16 under try + OOM + arena=true.
        for (int is_add = 0; is_add < 2; is_add++) {
            for (i64 at = 1; at <= 30; at++) {
                tables_init(&p);
                Row r1 = 0;
                for (i64 i = 1; i <= 7; i++) {
                    u64 rw[3] = {0, (u64)rt_sprintf("u%d", i), float_bits((f64)i)};
                    Row r = table_add(td, rw);
                    if (i == 1) r1 = r;
                }
                tx_commit();
                rt_arena_on = true;
                allocs = 0, alloc_fails_at = at;
                TryFrame f;
                i64 open = tables_changing();
                Str *e = rt_try_enter(&f);
                if (!e) {
                    if (is_add) {
                        u64 fresh[3] = {0, (u64)S("ghost"), nan_bits};
                        table_add(td, fresh);
                    } else {
                        table_before(td, r1), r1[2] = nan_bits, table_after(td, r1);
                    }
                    rt_try_leave(&f);
                } else {
                    alloc_fails_at = -1;
                    table_give_up(open);
                }
                bool hit = alloc_fails_at < 0;
                alloc_fails_at = -1;
                bool arena_ok = rt_arena_on;
                rt_arena_on = false;
                request_over();
                if (!arena_ok) { printf("FOUND: regress NaN is_add=%d at %lld leaked rt_arena_on\n", is_add, (long long)at); bad++; return; }
                if (!hit) { tx_undo(); break; }
                if (is_add && table_size(td) != 7) { printf("FOUND: regress NaN table_add left ghost row at %lld\n", (long long)at); bad++; return; }
                u64 c1[2] = {2, float_bits(1.0)};
                if (!is_add && table_find(td, 1, c1) != r1) { printf("FOUND: regress NaN table_after corrupted index at %lld\n", (long long)at); bad++; return; }
                tx_undo();
            }
        }
        // 6c: table_give_up OOM with rt_arena_on=true restores rt_arena_on.
        {
            tables_init(&p);
            u64 rw[3] = {0, (u64)S("a"), float_bits(1.0)};
            Row r1 = table_add(td, rw);
            tx_commit();
            rt_arena_on = true;
            i64 open = tables_changing();
            table_before(td, r1);
            r1[1] = (u64)S("b");
            allocs = 0, alloc_fails_at = 1;
            TryFrame f;
            if (!rt_try_enter(&f)) { table_give_up(open); rt_try_leave(&f); }
            alloc_fails_at = -1;
            bool arena_ok = rt_arena_on;
            rt_arena_on = false;
            tx_undo();
            request_over();
            if (!arena_ok) { printf("FOUND: regress table_give_up OOM leaked rt_arena_on\n"); bad++; return; }
        }
        // 6d: value_copy({float: [int]}) with NaN key keeps count==1 and isolates copied list.
        {
            Desc *d_mfi = reg_desc(K_MAP, 2, 2);
            d_mfi->args[0] = d_flt, d_mfi->args[1] = d_li;
            void *m = map_new(d_flt, ATOMIC, SCAN);
            List *orig = list_new(0, 8, ATOMIC); list_push(orig, 5);
            map_set(m, nan_bits, (u64)orig);
            void *mc = (void *)value_copy(d_mfi, (u64)m);
            if (map_len(mc) != 1) { printf("FOUND: regress NaN map value_copy count=%lld\n", (long long)map_len(mc)); bad++; return; }
            list_push(orig, 99);
            i64 j = map_next(mc, 0, map_len(mc));
            if (j < 0 || ((List *)map_val(mc, j))->len != 1) { printf("FOUND: regress NaN map value_copy aliased list\n"); bad++; return; }
        }
    }
    reg_take_backs();
    reg_nan_search();
    reg_trees();
    if (!bad) printf("regress: all 11 checks ok\n");
}

int main(int argc, char **argv) {
    D = mmap(0, sizeof(Disk), PROT_READ | PROT_WRITE, MAP_ANON | MAP_SHARED, -1, 0);
    if (!strcmp(argv[1], "regress")) { regress_all(); printf(bad ? "SIM FAILED: %lld\n" : "SIM OK\n", (long long)bad); return bad != 0; }
    if (!strcmp(argv[1], "damage")) { damage_all(argv[2]); printf(bad ? "SIM FAILED: %lld\n" : "SIM OK\n", (long long)bad); return bad != 0; }
    read_script(argv[2]);
    for (int i = 3; i < argc; i++) {
        if (!strcmp(argv[i], "arena")) acc_arena = true;
        if (!strcmp(argv[i], "none")) index_room = NEVER;
        if (!strcmp(argv[i], "some")) index_room = AT_TIMES;
    }
    if (!strcmp(argv[1], "script")) {
        acc_declare();
        data_open(S("d"));
        u64 sum = 14695981039346656037u;
        i64 len = 0;
        for (i64 i = 0; i < nlines; i++) {
            Answer a;
            acc_route(str_c(lines[i]), &a);
            request_over();
            Str *d = acc_dump(), *ix = acc_check_indexes();
            printf("%lld %.*s\n%.*s\n", (long long)a.status, (int)a.text->len, a.text->p, (int)d->len, d->p);
            if (ix) printf("FOUND: %.*s\n", (int)ix->len, ix->p);
            data_sync();
            File *f = &D->f[D->now.file[lookup("d/tables.jsonl")]]; // what this line has added to the file, or all of it if it was written anew
            for (i64 k = f->len >= len ? len : 0; k < f->len; k++) sum = (sum ^ f->data[k]) * 1099511628211u;
            len = f->len;
            D->nbytes = 0;
            for (i64 k = 0; k < NFILES; k++) D->f[k].npend = 0;
        }
        blocks_left("after the script");
        fprintf(stderr, "sim: written %016llx\n", (unsigned long long)sum);
        fprintf(stderr, "sim: store_same said yes %lld times, no %lld times\n", (long long)sames, (long long)changes);
        fflush(stdout);
        return 0;
    }
    if (!strcmp(argv[1], "crash")) server_lines = nlines, crash_all(atoi(argv[3]));
    if (!strcmp(argv[1], "alloc")) alloc_all();
    printf(bad ? "SIM FAILED: %lld\n" : "SIM OK\n", (long long)bad);
    return bad != 0;
}
