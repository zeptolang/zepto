// table.c, journal.c and json.c on a simulated Linux, with sanitizers (run.sh). Memory is malloc, so every block has red zones;
// the memory of a request is really freed after its answer. The files live in shared memory and know what an fsync has
// made durable, so a child can be killed at any system call, the power can fail, and another child opens what is left.
//   sim script FILE [arena]            runs the transactions, one JSON line each: status, answer, all rows
//   sim crash FILE STEP [arena]        crashes and failures at every STEP-th system call
//   sim alloc FILE [arena]             every allocation of every transaction fails once
//   sim damage DATA                    every bit of a data file turned, and every cut: opened, refused, never a crash
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <unistd.h>
#include "acc.h"
void __asan_handle_no_return(void);
_Noreturn void sim_exit(i64 code);

// --- the parts of core.c and gc.c ---
TryFrame *rt_try_top, *rt_fail_hook_frame;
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
Str *env_(Str *name) { (void)name; return 0; }
i64 valid_utf8_str(Str *s) { (void)s; abort(); }

static i64 allocs, alloc_fails_at = -1;
static void **request;
static i64 nrequest, caprequest;
void *rt_alloc(u64 size, int kind) {
    (void)kind;
    if (rt_try_top && ++allocs == alloc_fails_at) { alloc_fails_at = -1; failc("out of memory"); }
    void *p = calloc(1, size ? size : 1);
    if (rt_arena_on) {
        if (nrequest == caprequest) caprequest = caprequest ? caprequest * 2 : 1024, request = realloc(request, caprequest * sizeof *request);
        request[nrequest++] = p;
    }
    return p;
}
static void request_over(void) { while (nrequest) free(request[--nrequest]); } // use after this is an error that ASan reports

// --- the simulated files ---
enum { CAP = 1 << 21, NFILES = 24, NPEND = 4096, NDIR = 64, NSTATES = 4096 };
typedef struct Pend { i64 kind, off, n, at; } Pend; // 'w' at off, n bytes kept in bytes[at]; 't' to length off
typedef struct File { i64 used, len, dlen; u8 data[CAP], durable[CAP]; i64 npend; Pend pend[NPEND]; } File;
typedef struct Names { char name[6][40]; i64 file[6]; } Names; // the folder d: names -> files
typedef struct Disk {
    File f[NFILES];
    Names now, durable, steps[NDIR]; // steps: the folder after every change since its last fsync
    i64 nsteps;
    u8 bytes[CAP * 4]; i64 nbytes;
    i64 folder, floor, lost, trying, calls, last_call, nstates, confirmed, current; // what the server has seen: states[i] as offsets into text
    i64 state[NSTATES], refused[NSTATES]; // refused: an answer said that it did not happen
    char text[1 << 25]; i64 ntext;
    char report[4096];
    char opened[1 << 20]; i64 opened_ok;
    char said[4096];
} Disk;
static Disk *D;
static struct { i64 file, pos; bool open; } fds[64];
enum { F_NONE, F_KILL, F_KILL_AFTER, F_ERR, F_SHORT, F_EINTR, F_FULL, F_FSYNCS, F_ALL, F_FSYNC_TRUNC };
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
    if (counting) {
        D->calls++;
        bool hit = D->calls == fault_at, on = fault_at > 0 && D->calls >= fault_at;
        if (hit) D->last_call = n;
        // a failed open or fsync of the folder itself, which both builds ignore: a known weakness, counted on its own
        if (on && fault >= F_ERR && ((n == 82 && fds[a].file < 0) || (n == 56 && !strrchr((const char *)b, '/')))) D->folder = 1;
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
            D->f[k].used = 1, D->f[k].len = D->f[k].dlen = D->f[k].npend = 0;
            snprintf(D->now.name[i], 40, "%s", s + 1), D->now.file[i] = k, at = i;
            dir_changed();
        }
        File *f = &D->f[D->now.file[at]];
        if ((c & 0x200) && f->len) f->len = 0, f->pend[f->npend++] = (Pend){'t', 0, 0, 0};
        fds[fd].open = true, fds[fd].file = D->now.file[at], fds[fd].pos = 0, r = fd;
        break;
    }
    case 57: fds[a].open = false, r = 0; break;
    case 62: fds[a].pos = b, r = b; break;
    case 63: {
        File *f = &D->f[fds[a].file];
        i64 k = f->len - fds[a].pos;
        if (k > c) k = c;
        if (k > 0) memcpy((void *)b, f->data + fds[a].pos, k), fds[a].pos += k;
        r = k > 0 ? k : 0;
        break;
    }
    case 64: {
        i64 k = half >= 0 ? half : c;
        do_write(&D->f[fds[a].file], fds[a].pos, (const u8 *)b, k, true), fds[a].pos += k, r = k;
        if (half >= 0 && fault == F_KILL) _exit(99);
        if (half >= 0 && fault == F_FULL) r = k ? k : -28;
        if (half >= 0 && fault == F_ERR) fault_at = D->calls + 1, r = k ? k : -fault_errno; // some bytes, then the error
        break;
    }
    case 46: {
        File *f = &D->f[fds[a].file];
        if (b > f->len) memset(f->data + f->len, 0, b - f->len);
        if (b != f->len) f->pend[f->npend++] = (Pend){'t', b, 0, 0};
        f->len = b, r = 0;
        break;
    }
    case 82: {
        if (fds[a].file < 0) { D->durable = D->now, D->nsteps = 0, r = 0; break; }
        File *f = &D->f[fds[a].file];
        memcpy(f->durable, f->data, f->len), f->dlen = f->len, f->npend = 0, r = 0;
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
        if (D->f[k].used) memcpy(D->f[k].durable, D->f[k].data, D->f[k].len), D->f[k].dlen = D->f[k].len, D->f[k].npend = 0;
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
static void serve(i64 from, i64 to, bool quick) {
    for (i64 i = from; i < to;) {
        i64 turn = 1 + (i * 7 + 3) % 3, n = 0, after[3];
        Answer a[3];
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
        if (done >= 0) {
            for (i64 k = 0; k < n; k++) if (a[k].wait > done) trouble("data_sync does not reach an answer", "", "");
            D->confirmed = D->current;
            // what may be found after a crash begins here, unless nothing was written since a failed fsync: its cut is not durable yet
            if (!D->lost || strcmp(state_text(D->confirmed), state_text(D->lost))) D->floor = D->confirmed, D->lost = 0;
            continue;
        }
        i64 seen = D->confirmed; // answers that are not lost are sent: what they saw is confirmed
        for (i64 k = 0; k < n; k++)
            if (data_lost(a[k].wait)) D->refused[after[k]] = 1;
            else seen = after[k];
        i64 now = add_state(acc_dump());
        if (strcmp(state_text(seen), state_text(now))) trouble("after a failed fsync the tables are not what was confirmed", state_text(seen), state_text(now));
        D->current = D->confirmed = D->lost = now;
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
    D->nsteps = D->nbytes = D->calls = D->nstates = D->confirmed = D->current = D->ntext = D->opened_ok = D->folder = D->floor = D->lost = D->trying = 0, D->report[0] = D->said[0] = 0;
}
static i64 bad;
static struct { const char *name; i64 runs, opened, behind, known, flight; } tally[16];

static void crash_all(i64 step) {
    static const struct { const char *name; i64 kind, err; } faults[] = {
        {"killed before or in the middle of a call", F_KILL, 0}, {"killed after a call", F_KILL_AFTER, 0}, {"one call gives EIO", F_ERR, 5},
        {"one call gives ENOSPC", F_ERR, 28}, {"one short write or read", F_SHORT, 0}, {"one EINTR", F_EINTR, 0}, {"the disk is full from here on", F_FULL, 0},
        {"every fsync fails from here on", F_FSYNCS, 0}, {"every call fails from here on", F_ALL, 0}, {"fsync and truncate fail for 12 calls", F_FSYNC_TRUNC, 0}};
    reset_disk(), fault = F_NONE, fault_at = -1;
    int code = run_child(server);
    i64 calls = D->calls;
    printf("%lld transactions, %lld system calls, ended with %d %s\n", (long long)server_lines, (long long)calls, code, D->report);
    if (code) { bad++; return; }
    Disk *save = malloc(sizeof(Disk));
    u64 seed = 7;
    for (size_t k = 0; k < sizeof faults / sizeof faults[0]; k++) {
        tally[k].name = faults[k].name;
        for (i64 at = 1 + (i64)k % step; at <= calls && bad < 12; at += step) {
            reset_disk(), fault = faults[k].kind, fault_errno = faults[k].err, fault_at = at;
            code = run_child(server);
            fault = F_NONE, fault_at = -1, tally[k].runs++;
            const char *problem = code == 0 || code == 99 || code == 1 ? 0 : D->report[0] ? D->report : "the server crashed";
            if (problem) printf("FOUND: %s, at call %lld (number %lld), code %d\n    %s\n    %s\n", faults[k].name, (long long)at, (long long)D->last_call, code, problem, D->said), bad++;
            if (problem) continue;
            memcpy(save, D, sizeof(Disk));
            for (i64 v = 0; v < 6; v++) {
                if (v) memcpy(D, save, sizeof(Disk));
                power_off(v, &seed);
                int o = run_child(reopen);
                if (o != 0) { printf("FOUND: %s, at call %lld (number %lld), variant %lld: cannot be opened again: %d %s\n", faults[k].name, (long long)at, (long long)D->last_call, (long long)v, o, D->said), bad++; continue; }
                tally[k].opened++;
                i64 hit = -1, refused = -1;
                for (i64 i = D->floor; i < D->nstates && hit < 0; i++)
                    if (!strcmp(state_text(i), D->opened)) { if (D->refused[i]) refused = i; else hit = i; }
                if (D->nstates == 0) continue; // it ended before the folder was open
                if (hit < 0 && D->trying && refused == D->nstates - 1) hit = refused, tally[k].flight++; // the one that was being written
                bool cannot_cut = faults[k].kind == F_ALL || faults[k].kind == F_FSYNC_TRUNC || D->last_call == 46;
                if (hit < 0 && refused >= 0 && v == 1 && !cannot_cut) { // only the process died, and the file could be cut
                    printf("FOUND: %s, at call %lld (number %lld): a change that was refused is there\n", faults[k].name, (long long)at, (long long)D->last_call), bad++;
                    continue;
                }
                if (hit < 0 && refused < 0) {
                    if (D->folder) { tally[k].known++; continue; }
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
        printf("%-45s %6lld runs, %7lld openings, %lld with the change in flight, %lld with a change that was refused, %lld lost by the ignored fsync of the folder\n", faults[k].name, (long long)tally[k].runs, (long long)tally[k].opened, (long long)tally[k].flight, (long long)tally[k].behind, (long long)tally[k].known), fflush(stdout);
    }
}

static void alloc_all(void) {
    acc_declare();
    data_open(S("d"));
    D->current = D->confirmed = add_state(acc_dump());
    i64 tried = 0;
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
            if (hit) tried++;
            if (a.status == 200 || !hit) break; // it went through (the failure was caught where the file is written anew)
            if (!strEq(before, now)) { printf("FOUND: transaction %lld, allocation %lld fails: something stays\n   %s\n%s\n%s\n", (long long)i, (long long)at, lines[i], cpath(before), cpath(now)), bad++; return; }
        }
        data_sync();
        power_off(1, &(u64){1}); // no history of writes
    }
    printf("%lld transactions, %lld allocations that failed\n", (long long)nlines, (long long)tried);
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

int main(int argc, char **argv) {
    D = mmap(0, sizeof(Disk), PROT_READ | PROT_WRITE, MAP_ANON | MAP_SHARED, -1, 0);
    if (!strcmp(argv[1], "damage")) { damage_all(argv[2]); printf(bad ? "SIM FAILED: %lld\n" : "SIM OK\n", (long long)bad); return bad != 0; }
    read_script(argv[2]);
    for (int i = 3; i < argc; i++) if (!strcmp(argv[i], "arena")) acc_arena = true;
    if (!strcmp(argv[1], "script")) {
        acc_declare();
        data_open(S("d"));
        for (i64 i = 0; i < nlines; i++) {
            Answer a;
            acc_route(str_c(lines[i]), &a);
            request_over();
            Str *d = acc_dump(), *ix = acc_check_indexes();
            printf("%lld %.*s\n%.*s\n", (long long)a.status, (int)a.text->len, a.text->p, (int)d->len, d->p);
            if (ix) printf("FOUND: %.*s\n", (int)ix->len, ix->p);
            data_sync();
            D->nbytes = 0;
            for (i64 k = 0; k < NFILES; k++) D->f[k].npend = 0;
        }
        fflush(stdout);
        return 0;
    }
    if (!strcmp(argv[1], "crash")) server_lines = nlines, crash_all(atoi(argv[3]));
    if (!strcmp(argv[1], "alloc")) alloc_all();
    printf(bad ? "SIM FAILED: %lld\n" : "SIM OK\n", (long long)bad);
    return bad != 0;
}
