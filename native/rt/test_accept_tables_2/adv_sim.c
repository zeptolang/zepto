// Independent adversarial tests for native-tables (7e4be3d) on simulated Linux with ASan + UBSan.
// Attacks:
//   1. Iterative value_copy / value_keep (100k deep, wide/mixed, [bool], dead map/set entries, T??, arena poison+free)
//   2. Nested rules (all containers, T??, dead map entries, >64 DescSet spill, mutual rec, custom fail status, deep stack overflow)
//   3. Enum payload isolation (copies(K_ENUM) arena vs non-arena divergence + table_before/after rollback)
//   4. OOM rollback matrix (no-try, WITH try on add/after/delete, and persistent OOM during tx_undo)
//   5. Edge IDs (0, -5, INT64_MIN, INT64_MAX-1, INT64_MAX, negative-only add, FK/cascade on edge ids, rewrite after deleting INT64_MAX)
//   6. Journal syscalls (write==0 -> unexpected EOF, data_losses counter with arena wipe, list-shaped rows, MAX_RW)
#include <setjmp.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <unistd.h>
#include "desc.h"
#include "journal.h"
#include "json.h"
#include "strings.h"
#include "table.h"

// Runtime hooks needed without core.c / gc.c.
typedef struct TryFrame {
    struct TryFrame *prev;
    u64 sp;
    u64 x[12];
    f64 d[8];
} TryFrame;

// Use portable sigjmp_buf mapped inside TryFrame? No, table.c/journal.c declare TryFrame with 22 u64s (176 bytes).
// We can use arch-specific asm on arm64/x86_64 OR keep a parallel jmp_buf table keyed by TryFrame*!
// A parallel jmp_buf stack is 100% portable across macOS arm64 AND Linux arm64/x86_64 AND ASan-clean!
TryFrame *rt_try_top, *rt_fail_hook_frame;
void (*rt_fail_hook)(Str *msg);
i64 rt_fail_status, rt_caught_status, rt_fail_has, rt_caught_has, rt_os = 0;
bool rt_arena_on;

#if defined(__aarch64__) && defined(__APPLE__)
void __asan_handle_no_return(void);
__asm__(".text\n.globl _rt_try_enter\n.p2align 2\n_rt_try_enter:\n"
        "  adrp x9, _rt_try_top@PAGE\n  add x9, x9, _rt_try_top@PAGEOFF\n"
        "  ldr x10, [x9]\n  str x10, [x0]\n  mov x10, sp\n  str x10, [x0, #8]\n"
        "  stp x19, x20, [x0, #16]\n  stp x21, x22, [x0, #32]\n  stp x23, x24, [x0, #48]\n"
        "  stp x25, x26, [x0, #64]\n  stp x27, x28, [x0, #80]\n  stp x29, x30, [x0, #96]\n"
        "  stp d8, d9, [x0, #112]\n  stp d10, d11, [x0, #128]\n"
        "  stp d12, d13, [x0, #144]\n  stp d14, d15, [x0, #160]\n"
        "  str x0, [x9]\n  mov x0, #0\n  ret\n"
        ".globl _rt_unwind\n.p2align 2\n_rt_unwind:\n"
        "  ldp x19, x20, [x0, #16]\n  ldp x21, x22, [x0, #32]\n  ldp x23, x24, [x0, #48]\n"
        "  ldp x25, x26, [x0, #64]\n  ldp x27, x28, [x0, #80]\n  ldp x29, x30, [x0, #96]\n"
        "  ldp d8, d9, [x0, #112]\n  ldp d10, d11, [x0, #128]\n"
        "  ldp d12, d13, [x0, #144]\n  ldp d14, d15, [x0, #160]\n"
        "  ldr x10, [x0, #8]\n  mov sp, x10\n  mov x0, x1\n  ret\n");
#elif defined(__aarch64__) && defined(__linux__)
void __asan_handle_no_return(void) __attribute__((weak));
__asm__(".text\n.globl rt_try_enter\n.p2align 2\nrt_try_enter:\n"
        "  adrp x9, rt_try_top\n  add x9, x9, :lo12:rt_try_top\n"
        "  ldr x10, [x9]\n  str x10, [x0]\n  mov x10, sp\n  str x10, [x0, #8]\n"
        "  stp x19, x20, [x0, #16]\n  stp x21, x22, [x0, #32]\n  stp x23, x24, [x0, #48]\n"
        "  stp x25, x26, [x0, #64]\n  stp x27, x28, [x0, #80]\n  stp x29, x30, [x0, #96]\n"
        "  stp d8, d9, [x0, #112]\n  stp d10, d11, [x0, #128]\n"
        "  stp d12, d13, [x0, #144]\n  stp d14, d15, [x0, #160]\n"
        "  str x0, [x9]\n  mov x0, #0\n  ret\n"
        ".globl rt_unwind\n.p2align 2\nrt_unwind:\n"
        "  ldp x19, x20, [x0, #16]\n  ldp x21, x22, [x0, #32]\n  ldp x23, x24, [x0, #48]\n"
        "  ldp x25, x26, [x0, #64]\n  ldp x27, x28, [x0, #80]\n  ldp x29, x30, [x0, #96]\n"
        "  ldp d8, d9, [x0, #112]\n  ldp d10, d11, [x0, #128]\n"
        "  ldp d12, d13, [x0, #144]\n  ldp d14, d15, [x0, #160]\n"
        "  ldr x10, [x0, #8]\n  mov sp, x10\n  mov x0, x1\n  ret\n");
#endif
__attribute__((returns_twice)) Str *rt_try_enter(TryFrame *f);
_Noreturn void rt_unwind(TryFrame *f, Str *msg);
void rt_try_leave(TryFrame *f) { rt_try_top = f->prev; }

static char err_buf[1 << 16];
static i64 err_len;
static bool capture_exit;
static jmp_buf exit_jb;
static i64 exit_code;

void rt_err_str(Str *s) {
    if (err_len + s->len < (i64)sizeof err_buf) {
        memcpy(err_buf + err_len, s->p, s->len);
        err_len += s->len;
        err_buf[err_len] = 0;
    }
}
static void clear_errs(void) { err_len = 0, err_buf[0] = 0; }

_Noreturn void fail(Str *msg) {
    TryFrame *f = rt_try_top;
    if (rt_fail_hook && f == rt_fail_hook_frame && !rt_fail_has) rt_fail_hook(msg);
    rt_caught_status = rt_fail_status, rt_caught_has = rt_fail_has, rt_fail_status = rt_fail_has = 0;
    if (f) {
        rt_try_top = f->prev;
#if defined(__APPLE__)
        __asan_handle_no_return();
#else
        if (__asan_handle_no_return) __asan_handle_no_return();
#endif
        rt_unwind(f, msg);
    }
    rt_err_str(S("runtime error: ")), rt_err_str(msg), rt_err_str(S("\n"));
    if (capture_exit) { exit_code = 1; longjmp(exit_jb, 1); }
    fprintf(stderr, "UNCAUGHT: %.*s\n", (int)err_len, err_buf);
    _exit(1);
}
_Noreturn void failStatus(i64 status, Str *msg) { rt_fail_status = status, rt_fail_has = 1; fail(msg); }
_Noreturn void failc(const char *m) { fail(str_c(m)); }

Str *showInt(i64 v) { char b[32]; snprintf(b, sizeof b, "%lld", (long long)v); return str_c(b); }
static Str *vfmt(const char *f, va_list ap) {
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
Str *rt_sprintf(const char *f, ...) { va_list ap; va_start(ap, f); Str *s = vfmt(f, ap); va_end(ap); return s; }
_Noreturn void failf(const char *f, ...) { va_list ap; va_start(ap, f); Str *s = vfmt(f, ap); va_end(ap); fail(s); }
_Noreturn void badIndex(i64 i, i64 n) { if (i < 0) failf("index out of range [%d]", i); failf("index out of range [%d] with length %d", i, n); }
void flushOut(void) {}
i64 iadd(i64 a, i64 b) { return a + b; }
i64 idiv(i64 a, i64 b) { i64 q = a / b; return a % b && (a < 0) != (b < 0) ? q - 1 : q; }
i64 imod(i64 a, i64 b) { i64 m = a % b; return m && (m < 0) != (b < 0) ? m + b : m; }
void rt_gc(void) {}
Str *env_(Str *name) { (void)name; return 0; }
i64 valid_utf8_str(Str *s) { (void)s; return 1; }

// Runtime helpers used by tests
void *map_new(Desc *kd, i64 kkind, i64 vkind);
void map_set(void *m, u64 k, u64 v);
u64 map_pop(void *m, u64 k);
u64 *map_find(void *m, u64 k);
i64 strEq(Str *a, Str *b);
Str *rule_range_int(i64 x, i64 haslo, i64 lo, i64 hashi, i64 hi);
Str *rule_size(i64 n, i64 lo, i64 hi, Str *what);
i64 rt_runecount(Str *s);
Str *table_rule(struct Table *t, Row r);

// --- Allocator with arena poison+free AND single/persistent OOM fault injection ---
typedef struct ArenaBlk { void *p; size_t sz; } ArenaBlk;
static ArenaBlk *arena_blks;
static i64 narena_blks, cap_arena_blks;
static i64 oom_count, oom_fail_at = -1;
static bool oom_persistent; // if true, ALL allocations >= oom_fail_at fail until reset!
static bool oom_hit;
static bool oom_armed;      // even when rt_try_top is checked

void *rt_alloc(u64 size, int kind) {
    (void)kind;
    if (oom_armed && oom_fail_at > 0) {
        oom_count++;
        if (oom_count == oom_fail_at || (oom_persistent && oom_count >= oom_fail_at)) {
            oom_hit = true;
            if (!oom_persistent) oom_fail_at = -1;
            // Temporarily disarm so allocating the OOM message itself succeeds!
            bool saved = oom_armed;
            oom_armed = false;
            Str *msg = S("out of memory");
            oom_armed = saved;
            fail(msg);
        }
    }
    size_t sz = size ? (size_t)size : 1;
    void *p = calloc(1, sz);
    if (!p) abort();
    if (rt_arena_on) {
        if (narena_blks == cap_arena_blks) {
            cap_arena_blks = cap_arena_blks ? cap_arena_blks * 2 : 1024;
            arena_blks = realloc(arena_blks, (size_t)cap_arena_blks * sizeof(ArenaBlk));
        }
        arena_blks[narena_blks++] = (ArenaBlk){p, sz};
    }
    return p;
}

static void arena_wipe(void) {
    while (narena_blks > 0) {
        ArenaBlk b = arena_blks[--narena_blks];
        memset(b.p, 0xDE, b.sz);
        free(b.p);
    }
}

// --- Simulated in-memory filesystem for journal tests ---
enum { SIM_CAP = 1 << 20, SIM_NFILES = 16 };
typedef struct SimFile { bool used; i64 len; u8 data[SIM_CAP]; } SimFile;
static SimFile sim_files[SIM_NFILES];
static struct { char name[64]; i64 file; } sim_dir[SIM_NFILES];
static struct { bool open; i64 file; i64 pos; } sim_fds[64];
static bool sim_write_zero;   // return 0 from sys_write
static bool sim_fsync_fail;   // return -5 (EIO) from sys_fsync
static i64 sim_max_write_seen, sim_max_read_seen;

static void sim_fs_reset(void) {
    memset(sim_files, 0, sizeof sim_files);
    memset(sim_dir, 0, sizeof sim_dir);
    memset(sim_fds, 0, sizeof sim_fds);
    sim_write_zero = false;
    sim_fsync_fail = false;
    sim_max_write_seen = sim_max_read_seen = 0;
}

static i64 sim_lookup(const char *p) {
    const char *s = strrchr(p, '/');
    s = s ? s + 1 : p;
    for (i64 i = 0; i < SIM_NFILES; i++)
        if (sim_dir[i].name[0] && strcmp(sim_dir[i].name, s) == 0) return i;
    return -1;
}

static void sim_put_file(const char *name, const u8 *data, i64 len) {
    i64 at = sim_lookup(name);
    if (at < 0) {
        i64 k = 0, i = 0;
        while (sim_files[k].used) k++;
        while (sim_dir[i].name[0]) i++;
        sim_files[k].used = true;
        snprintf(sim_dir[i].name, sizeof sim_dir[i].name, "%s", name);
        sim_dir[i].file = k;
        at = i;
    }
    SimFile *f = &sim_files[sim_dir[at].file];
    memcpy(f->data, data, (size_t)len);
    f->len = len;
}

static SimFile *sim_get_file(const char *name) {
    i64 at = sim_lookup(name);
    return at < 0 ? 0 : &sim_files[sim_dir[at].file];
}

i64 sim_call(i64 n, i64 a, i64 b, i64 c, i64 d, i64 e, i64 f_) {
    (void)e, (void)f_;
    switch (n) {
    case 94:
        if (capture_exit) { exit_code = a; longjmp(exit_jb, 1); }
        _exit((int)a);
    case 134: return 0; // rt_sigaction
    case 278: for (i64 i = 0; i < b; i++) ((u8 *)a)[i] = (u8)(i * 19 + 7); return b; // getrandom
    case 34: return -17; // mkdirat EEXIST
    case 32: return 0;   // flock
    case 79: {           // newfstatat
        const char *p = (const char *)b;
        u32 mode = !strrchr(p, '/') ? 0x4000 : sim_lookup(p) >= 0 ? 0x8000 : 0;
        if (mode) memset((void *)c, 0, 128), *(u32 *)((u8 *)c + 16) = mode;
        return mode ? 0 : -2;
    }
    case 56: { // openat
        const char *p = (const char *)b, *s = strrchr(p, '/');
        i64 fd = 3;
        while (sim_fds[fd].open) fd++;
        if (!s) { sim_fds[fd].open = true, sim_fds[fd].file = -1; return fd; }
        i64 at = sim_lookup(p);
        if (at < 0) {
            if (!(c & 0x40)) return -2;
            i64 k = 0, i = 0;
            while (sim_files[k].used) k++;
            while (sim_dir[i].name[0]) i++;
            sim_files[k].used = true, sim_files[k].len = 0;
            snprintf(sim_dir[i].name, sizeof sim_dir[i].name, "%s", s + 1);
            sim_dir[i].file = k;
            at = i;
        }
        SimFile *sf = &sim_files[sim_dir[at].file];
        if (c & 0x200) sf->len = 0;
        sim_fds[fd].open = true, sim_fds[fd].file = sim_dir[at].file, sim_fds[fd].pos = 0;
        return fd;
    }
    case 57: sim_fds[a].open = false; return 0;
    case 62: sim_fds[a].pos = b; return b;
    case 63: {
        if (c > sim_max_read_seen) sim_max_read_seen = c;
        SimFile *sf = &sim_files[sim_fds[a].file];
        i64 k = sf->len - sim_fds[a].pos;
        if (k > c) k = c;
        if (k > 0) memcpy((void *)b, sf->data + sim_fds[a].pos, (size_t)k), sim_fds[a].pos += k;
        return k > 0 ? k : 0;
    }
    case 64: {
        if (c > sim_max_write_seen) sim_max_write_seen = c;
        if (sim_write_zero) return 0;
        SimFile *sf = &sim_files[sim_fds[a].file];
        if (sim_fds[a].pos + c > SIM_CAP) return -28;
        if (sim_fds[a].pos > sf->len) memset(sf->data + sf->len, 0, (size_t)(sim_fds[a].pos - sf->len));
        memcpy(sf->data + sim_fds[a].pos, (const u8 *)b, (size_t)c);
        sim_fds[a].pos += c;
        if (sim_fds[a].pos > sf->len) sf->len = sim_fds[a].pos;
        return c;
    }
    case 46: {
        SimFile *sf = &sim_files[sim_fds[a].file];
        if (b > sf->len) memset(sf->data + sf->len, 0, (size_t)(b - sf->len));
        sf->len = b;
        return 0;
    }
    case 82:
        if (sim_fds[a].file < 0) return 0; // folder
        return sim_fsync_fail ? -5 : 0;
    case 35: {
        i64 at = (c & 0x200) ? -1 : sim_lookup((const char *)b);
        if (at < 0) return -2;
        sim_dir[at].name[0] = 0;
        return 0;
    }
    case 38: {
        i64 from = sim_lookup((const char *)b), to = sim_lookup((const char *)d);
        if (from < 0) return -2;
        if (to < 0) snprintf(sim_dir[from].name, sizeof sim_dir[from].name, "%s", strrchr((const char *)d, '/') + 1);
        else sim_dir[to].file = sim_dir[from].file, sim_dir[from].name[0] = 0;
        return 0;
    }
    default:
        fprintf(stderr, "adv_sim: unhandled syscall %lld\n", (long long)n);
        abort();
    }
}

// --- Desc builders ---
static Desc *mk_desc(i64 kind, i64 n, i64 words) {
    Desc *d = rt_alloc(16 + 8 * (words ? words : 1), SCAN);
    d->kind = kind, d->n = n;
    return d;
}
static Desc *mk_prim(i64 kind) { return mk_desc(kind, 0, 1); }
static Desc *mk_un(i64 kind, Desc *a) { Desc *d = mk_desc(kind, 1, 1); d->args[0] = a; return d; }
static Desc *mk_bin(i64 kind, Desc *a, Desc *b) { Desc *d = mk_desc(kind, 2, 2); d->args[0] = a, d->args[1] = b; return d; }
static Desc *mk_tuple2(Desc *a, Desc *b) { return mk_bin(K_TUPLE, a, b); }

static Variant *mk_var(const char *name, i64 idx, i64 n, Desc **ts, const char **fnames) {
    Variant *v = rt_alloc(16 + 8 * (2 * n + 1), SCAN);
    v->n = n, v->name = str_c(name);
    for (i64 i = 0; i < n; i++) {
        v->args[i] = ts[i];
        v->args[n + i] = (Desc *)str_c(fnames ? fnames[i] : "");
    }
    u64 *single = rt_alloc(8, ATOMIC);
    *single = (u64)idx;
    v->args[2 * n] = (Desc *)single;
    return v;
}

static Desc *mk_json_desc(void) {
    Desc *d = mk_desc(K_ENUM, 7, 9);
    d->args[0] = (Desc *)S("Json");
    d->args[8] = (Desc *)1; // builtin
    Desc *d_bool = mk_prim(K_BOOL), *d_int = mk_prim(K_INT), *d_flt = mk_prim(K_FLOAT), *d_str = mk_prim(K_STR);
    Desc *d_list = mk_un(K_LIST, d), *d_map = mk_bin(K_MAP, d_str, d);
    d->args[1] = (Desc *)mk_var("JNull", 0, 0, 0, 0);
    d->args[2] = (Desc *)mk_var("JBool", 1, 1, &d_bool, (const char *[]){"value"});
    d->args[3] = (Desc *)mk_var("JInt", 2, 1, &d_int, (const char *[]){"value"});
    d->args[4] = (Desc *)mk_var("JFloat", 3, 1, &d_flt, (const char *[]){"value"});
    d->args[5] = (Desc *)mk_var("JStr", 4, 1, &d_str, (const char *[]){"value"});
    d->args[6] = (Desc *)mk_var("JList", 5, 1, &d_list, (const char *[]){"items"});
    d->args[7] = (Desc *)mk_var("JMap", 6, 1, &d_map, (const char *[]){"items"});
    return d;
}

static u64 json_null(Desc *jd) { return (u64)((Variant *)jd->args[1])->args[0]; }

static i64 failures = 0;
#define CHECK(cond, fmt, ...) do { \
    if (!(cond)) { \
        fprintf(stderr, "FAIL [%s:%d]: " fmt "\n", __FILE__, __LINE__, ##__VA_ARGS__); \
        failures++; \
    } \
} while (0)

// =========================================================================
// TEST 1: Iterative value_copy & value_keep under arena poison+free + ASan
// =========================================================================
static void test_deep_copy(void) {
    printf("--- TEST 1: iterative value_copy / value_keep + arena poison+free ---\n");
    Desc *d_int = mk_prim(K_INT), *d_flt = mk_prim(K_FLOAT), *d_bool = mk_prim(K_BOOL), *d_str = mk_prim(K_STR), *d_big = mk_prim(K_BIG);
    Desc *d_json = mk_json_desc();
    Desc *d_lbool = mk_un(K_LIST, d_bool);
    Desc *d_lint = mk_un(K_LIST, d_int);
    Desc *d_lstr = mk_un(K_LIST, d_str);
    Desc *d_opt_int = mk_un(K_OPT, d_int);
    Desc *d_opt_str = mk_un(K_OPT, d_str);
    Desc *d_opt_opt_str = mk_un(K_OPT, d_opt_str);
    Desc *d_opt_opt_lint = mk_un(K_OPT, mk_un(K_OPT, d_lint));
    Desc *d_loptint = mk_un(K_LIST, d_opt_int);
    Desc *d_tup = mk_tuple2(d_int, d_str);
    Desc *d_set_tup = mk_un(K_SET, d_tup);
    Desc *d_map_si = mk_bin(K_MAP, d_str, d_lint);
    Desc *d_empty_s = mk_desc(K_STRUCT, 0, 1);
    d_empty_s->args[0] = (Desc *)S("Empty");
    Desc *d_node = mk_desc(K_STRUCT, 2, 1 + 4 * 2);
    Desc *d_opt_node = mk_un(K_OPT, d_node);
    d_node->args[0] = (Desc *)S("Node");
    d_node->args[1] = (Desc *)S("n"); d_node->args[2] = d_int;
    d_node->args[3] = (Desc *)S("next"); d_node->args[4] = d_opt_node;

    // Enum with 0-arg, named, unnamed
    Desc *d_en = mk_desc(K_ENUM, 3, 5);
    d_en->args[0] = (Desc *)S("MyEnum");
    d_en->args[4] = (Desc *)0;
    d_en->args[1] = (Desc *)mk_var("Zero", 0, 0, 0, 0);
    d_en->args[2] = (Desc *)mk_var("Named", 1, 2, (Desc *[]){d_str, d_lint}, (const char *[]){"s", "xs"});
    d_en->args[3] = (Desc *)mk_var("Pos", 2, 1, (Desc *[]){d_tup}, 0);

    // Big composite struct
    Desc *cols[16] = {
        d_int, d_flt, d_bool, d_str, d_big,
        d_lbool, d_lstr, d_loptint, d_set_tup, d_map_si,
        d_tup, d_opt_opt_str, d_opt_opt_lint, d_empty_s, d_en, d_json
    };
    TableDecl *td = rt_alloc(sizeof(TableDecl), SCAN);
    td->name = S("Mix"), td->at = S("t:1"), td->ncols = 16;
    td->cols = rt_alloc(16 * sizeof(ColumnDecl), SCAN);
    td->row = mk_desc(K_STRUCT, 16, 1 + 4 * 16);
    td->row->args[0] = (Desc *)S("Mix");
    for (i64 i = 0; i < 16; i++) {
        Str *nm = i == 0 ? S("id") : rt_sprintf("c%d", i);
        td->cols[i].name = nm, td->cols[i].at = td->at;
        td->row->args[1 + 2 * i] = (Desc *)nm;
        td->row->args[2 + 2 * i] = cols[i];
    }
    ProgramDecl prog = {1, 0, 0, 0, &td, 0, 0, 0, 0};
    tables_init(&prog);

    // Construct EVERYTHING inside request arena!
    rt_arena_on = true;
    u64 fresh[16] = {0};
    fresh[1] = float_bits(-0.0);
    fresh[2] = 1;
    fresh[3] = (u64)S("hello\0world\xC3\xA9");
    fresh[4] = (u64)bigLit(S("-12345678901234567890123456789012345678901234567890"));
    // [bool] with esz=1
    List *lb = list_new(5, 1, ATOMIC);
    for (i64 i = 0; i < 5; i++) list_set(lb, i, (u64)(i % 2));
    fresh[5] = (u64)lb;
    // [str] with >16 elements to trigger CopyStack spill!
    List *ls = list_new(0, 8, SCAN);
    for (i64 i = 0; i < 40; i++) list_push(ls, (u64)rt_sprintf("s%d", i));
    fresh[6] = (u64)ls;
    // [int?]
    List *loi = list_new(0, 8, SCAN);
    list_push(loi, 0);
    list_push(loi, (u64)rt_box((u64)(i64)-42));
    list_push(loi, (u64)rt_box(0));
    fresh[7] = (u64)loi;
    // {(int, str)} with dead tombstones!
    void *st = map_new(d_tup, SCAN, ATOMIC);
    u64 *t1 = rt_alloc(16, SCAN); t1[0] = 1, t1[1] = (u64)S("a");
    u64 *t2 = rt_alloc(16, SCAN); t2[0] = 2, t2[1] = (u64)S("b");
    u64 *t3 = rt_alloc(16, SCAN); t3[0] = 3, t3[1] = (u64)S("c");
    map_set(st, (u64)t1, 0); map_set(st, (u64)t2, 0); map_set(st, (u64)t3, 0);
    map_pop(st, (u64)t2); // leave tombstone!
    fresh[8] = (u64)st;
    // {str: [int]} with dead tombstones and >16 entries!
    void *mp = map_new(d_str, SCAN, SCAN);
    for (i64 i = 0; i < 25; i++) {
        List *v = list_new(0, 8, ATOMIC);
        list_push(v, (u64)i);
        map_set(mp, (u64)rt_sprintf("k%d", i), (u64)v);
    }
    for (i64 i = 0; i < 10; i++) map_pop(mp, (u64)rt_sprintf("k%d", i * 2)); // tombstones!
    fresh[9] = (u64)mp;
    // (int, str)
    u64 *tp = rt_alloc(16, SCAN); tp[0] = 99, tp[1] = (u64)S("tup");
    fresh[10] = (u64)tp;
    // str?? = some(none) AND also test some(some("hi"))
    fresh[11] = (u64)rt_box(0); // some(none)
    // [int]?? = some(some([7, 8]))
    List *li2 = list_new(0, 8, ATOMIC); list_push(li2, 7); list_push(li2, 8);
    fresh[12] = (u64)rt_box((u64)li2);
    // Empty struct
    fresh[13] = (u64)rt_alloc(8, SCAN);
    // Enum Named
    u64 *ev = rt_alloc(24, SCAN);
    ev[0] = 1; ev[1] = (u64)S("en"); ev[2] = (u64)li2;
    fresh[14] = (u64)ev;
    // Json nested 20000 deep (mix of JList and JMap)
    u64 jv = json_null(d_json);
    for (i64 i = 0; i < 100000; i++) {
        u64 *e = rt_alloc(16, SCAN);
        if (i % 5 == 0) {
            void *jm = map_new(d_str, SCAN, SCAN);
            map_set(jm, (u64)S("k"), jv);
            e[0] = 6, e[1] = (u64)jm;
        } else {
            List *jl = list_new(0, 8, SCAN);
            list_push(jl, jv);
            e[0] = 5, e[1] = (u64)jl;
        }
        jv = (u64)e;
    }
    fresh[15] = jv;

    // Add row while rt_arena_on = true!
    Row r = table_add(td, fresh);
    // Also test value_copy directly on 100,000-deep Node struct (with rt_arena_on=false and true)
    u64 nd = 0;
    for (i64 i = 0; i < 100000; i++) {
        u64 *p = rt_alloc(16, SCAN);
        p[0] = (u64)i; p[1] = nd;
        nd = (u64)p;
    }
    rt_arena_on = false;
    u64 nd_copy = value_copy(d_node, nd);

    // POISON AND FREE EVERY SINGLE ARENA BLOCK! Any dangling arena pointer will crash ASan!
    arena_wipe();

    // Verify all fields of r survived arena_wipe intact!
    CHECK(bits_float(r[1]) == 0.0, "c1 float");
    CHECK(r[2] == 1, "c2 bool");
    CHECK(strEq((Str *)r[3], S("hello\0world\xC3\xA9")), "c3 str");
    CHECK(strEq(showBig((Big *)r[4]), S("-12345678901234567890123456789012345678901234567890")), "c4 big");
    List *rlb = (List *)r[5];
    CHECK(rlb->len == 5 && rlb->esz == 1 && list_get(rlb, 0) == 0 && list_get(rlb, 1) == 1 && list_get(rlb, 3) == 1, "c5 [bool]");
    List *rls = (List *)r[6];
    CHECK(rls->len == 40 && strEq((Str *)list_get(rls, 0), S("s0")) && strEq((Str *)list_get(rls, 39), S("s39")), "c6 [str] >16 spill");
    List *rloi = (List *)r[7];
    CHECK(rloi->len == 3 && list_get(rloi, 0) == 0 && *(i64 *)list_get(rloi, 1) == -42 && *(i64 *)list_get(rloi, 2) == 0, "c7 [int?]");
    // Verify set order: (1,'a'), (3,'c')
    Str *set_shown = rt_show(d_set_tup, r[8]);
    CHECK(strEq(set_shown, S("{(1, 'a'), (3, 'c')}")), "c8 set with tombstones: got %.*s", (int)set_shown->len, set_shown->p);
    // Verify map count and order after tombstones
    Str *map_shown = rt_show(d_map_si, r[9]);
    CHECK(str_startswith(map_shown, S("{'k1': [1], 'k3': [3], 'k5': [5]")), "c9 map order: got %.60s", map_shown->p);
    CHECK(str_endswith(map_shown, S("'k23': [23], 'k24': [24]}")), "c9 map tail: got %.*s", (int)map_shown->len, map_shown->p);
    CHECK(((u64 *)r[10])[0] == 99 && strEq((Str *)((u64 *)r[10])[1], S("tup")), "c10 tuple");
    CHECK(r[11] != 0 && *(u64 *)r[11] == 0, "c11 str?? some(none)");
    CHECK(r[12] != 0 && *(u64 *)r[12] != 0 && ((List *)*(u64 *)r[12])->len == 2, "c12 [int]??");
    CHECK(r[13] != 0, "c13 empty struct");
    CHECK(((u64 *)r[14])[0] == 1 && strEq((Str *)((u64 *)r[14])[1], S("en")) && ((List *)((u64 *)r[14])[2])->len == 2, "c14 enum");
    // Walk 100,000-deep Json iteratively to confirm every single node was promoted out of arena!
    u64 cur = r[15];
    for (i64 i = 99999; i >= 0; i--) {
        u64 *e = (u64 *)cur;
        if (i % 5 == 0) {
            CHECK(e[0] == 6, "deep json map tag at %lld", (long long)i);
            u64 *v = map_find((void *)e[1], (u64)S("k"));
            CHECK(v != 0, "deep json map key at %lld", (long long)i);
            cur = *v;
        } else {
            CHECK(e[0] == 5, "deep json list tag at %lld", (long long)i);
            List *jl = (List *)e[1];
            CHECK(jl->len == 1, "deep json list len at %lld", (long long)i);
            cur = list_get(jl, 0);
        }
    }
    CHECK(cur == json_null(d_json), "deep json bottom is JNull");
    // Walk 100,000-deep Node copy
    u64 nc = nd_copy;
    for (i64 i = 99999; i >= 0; i--) {
        CHECK(nc != 0 && (i64)((u64 *)nc)[0] == i, "deep node copy at %lld", (long long)i);
        nc = ((u64 *)nc)[1];
    }
    CHECK(nc == 0, "deep node end");
    printf("  TEST 1 done (failures so far: %lld)\n", (long long)failures);
}

// =========================================================================
// TEST 2: Nested rules adversarial (incl. >64 DescSet spill, T??, dead map, custom fail, deep stack overflow)
// =========================================================================
static Str *check_zip(u64 v) { return rule_range_int((i64)v, 1, 0, 1, 99999); }
static Str *check_0_5(u64 v) { return rule_range_int((i64)v, 1, 0, 1, 5); }
static Str *check_throw_422(u64 v) {
    if ((i64)v == 77) failStatus(422, S("custom 422 from rule"));
    if ((i64)v == 88) failc("plain crash from rule");
    return rule_range_int((i64)v, 1, 0, 1, 10);
}

static void test_nested_rules(void) {
    printf("--- TEST 2: nested rules adversarial ---\n");
    Desc *d_int = mk_prim(K_INT), *d_str = mk_prim(K_STR);
    // Addr { city: str, zip: int(0..99999) }
    Desc *d_addr = mk_desc(K_STRUCT, 2, 1 + 4 * 2);
    d_addr->args[0] = (Desc *)S("Addr");
    d_addr->args[1] = (Desc *)S("city"); d_addr->args[2] = d_str;
    d_addr->args[3] = (Desc *)S("zip"); d_addr->args[4] = d_int;
    d_addr->args[1 + 3 * 2 + 1] = (Desc *)check_zip;

    // Thrower { x: int (check_throw_422) }
    Desc *d_throw = mk_desc(K_STRUCT, 1, 1 + 4 * 1);
    d_throw->args[0] = (Desc *)S("Thrower");
    d_throw->args[1] = (Desc *)S("x"); d_throw->args[2] = d_int;
    d_throw->args[1 + 3 * 1 + 0] = (Desc *)check_throw_422;

    // Deep chain of 80 distinct structs (to overflow DescSet.init[64]!) ending in Addr
    Desc *chain = d_addr;
    for (i64 i = 0; i < 80; i++) {
        Desc *s = mk_desc(K_STRUCT, 1, 1 + 4 * 1);
        s->args[0] = (Desc *)rt_sprintf("S%d", i);
        s->args[1] = (Desc *)S("f");
        s->args[2] = chain;
        chain = s;
    }

    // Mutual recursion: StructS -> EnumE -> StructS (rule only on StructS.x)
    Desc *d_muts = mk_desc(K_STRUCT, 2, 1 + 4 * 2);
    Desc *d_mute = mk_desc(K_ENUM, 2, 4);
    Desc *d_opt_mute = mk_un(K_OPT, d_mute);
    d_muts->args[0] = (Desc *)S("MutS");
    d_muts->args[1] = (Desc *)S("e"); d_muts->args[2] = d_opt_mute;
    d_muts->args[3] = (Desc *)S("x"); d_muts->args[4] = d_int;
    d_muts->args[1 + 3 * 2 + 1] = (Desc *)check_0_5;
    d_mute->args[0] = (Desc *)S("MutE");
    d_mute->args[3] = (Desc *)0;
    d_mute->args[1] = (Desc *)mk_var("Nil", 0, 0, 0, 0);
    d_mute->args[2] = (Desc *)mk_var("Hold", 1, 2, (Desc *[]){d_int, d_muts}, 0); // 2nd field index 1!

    // Addr?? (nested optional!)
    Desc *d_opt_addr = mk_un(K_OPT, d_addr);
    Desc *d_opt_opt_addr = mk_un(K_OPT, d_opt_addr);
    // {str: Addr} and {int: Addr}
    Desc *d_map_sa = mk_bin(K_MAP, d_str, d_addr);
    Desc *d_map_ia = mk_bin(K_MAP, d_int, d_addr);

    // Table with all these columns (note: mute BEFORE muts so Enum-first mutual rec is tested!)
    Desc *cols[8] = {d_int, d_opt_opt_addr, d_map_sa, d_map_ia, d_mute, d_muts, chain, d_throw};
    const char *names[8] = {"id", "ooa", "msa", "mia", "me", "ms", "ch", "th"};
    TableDecl *td = rt_alloc(sizeof(TableDecl), SCAN);
    td->name = S("NR"), td->at = S("t:1"), td->ncols = 8;
    td->cols = rt_alloc(8 * sizeof(ColumnDecl), SCAN);
    td->row = mk_desc(K_STRUCT, 8, 1 + 4 * 8);
    td->row->args[0] = (Desc *)S("NR");
    for (i64 i = 0; i < 8; i++) {
        td->cols[i].name = str_c(names[i]), td->cols[i].at = td->at;
        td->row->args[1 + 2 * i] = (Desc *)td->cols[i].name;
        td->row->args[2 + 2 * i] = cols[i];
    }

    // Test calling rules_in / table_rule with rt_arena_on=true BEFORE tables_init?
    // (Wait: table_rule needs Table*, which tables_init creates, so let's call tables_init normally,
    //  then ALSO test a fresh uncached Desc under rt_arena_on=true + arena_wipe!)
    ProgramDecl prog = {1, 0, 0, 0, &td, 0, 0, 0, 0};
    tables_init(&prog);

    // Build valid baseline row
    u64 *ok_addr = rt_alloc(16, SCAN); ok_addr[0] = (u64)S("ok"), ok_addr[1] = 10;
    u64 *bad_addr = rt_alloc(16, SCAN); bad_addr[0] = (u64)S("bad"), bad_addr[1] = 100000;
    u64 ch_ok = (u64)ok_addr, ch_bad = (u64)bad_addr;
    for (i64 i = 0; i < 80; i++) {
        u64 *p1 = rt_alloc(8, SCAN); p1[0] = ch_ok; ch_ok = (u64)p1;
        u64 *p2 = rt_alloc(8, SCAN); p2[0] = ch_bad; ch_bad = (u64)p2;
    }
    u64 *ok_ms = rt_alloc(16, SCAN); ok_ms[0] = 0, ok_ms[1] = 3;
    u64 *ok_th = rt_alloc(8, SCAN); ok_th[0] = 5;
    u64 base[8] = {
        0,
        (u64)rt_box(0), // some(none)
        (u64)map_new(d_str, SCAN, SCAN),
        (u64)map_new(d_int, ATOMIC, SCAN),
        (u64)((Variant *)d_mute->args[1])->args[0], // Nil
        (u64)ok_ms,
        ch_ok,
        (u64)ok_th
    };
    Row r = table_add(td, base);
    CHECK(r != 0 && r[0] == 1, "NR base add");

    // Helper: set col c to val, expect failure with status & exact msg
    #define EXPECT_FAIL(col_idx, val_expr, want_has, want_status, want_msg) do { \
        TryFrame tf; \
        Str *e = rt_try_enter(&tf); \
        if (!e) { \
            table_before(td, r); \
            r[col_idx] = (u64)(val_expr); \
            table_after(td, r); \
            rt_try_leave(&tf); \
            CHECK(false, "expected fail for %s", want_msg); \
        } else { \
            CHECK(rt_caught_has == (want_has), "caught_has for %s: got %lld", want_msg, (long long)rt_caught_has); \
            if (want_has) CHECK(rt_caught_status == (want_status), "status for %s: got %lld", want_msg, (long long)rt_caught_status); \
            CHECK(strEq(e, S(want_msg)), "msg mismatch:\n  got : %.*s\n  want: %s", (int)e->len, e->p, want_msg); \
        } \
    } while (0)

    // 2a: Addr?? = some(some(bad_addr))
    EXPECT_FAIL(1, rt_box((u64)bad_addr), 1, 409, "ooa.zip must be from 0 to 99999");

    // 2b: {str: Addr} with dead entry before bad entry, and special keys "", "a]b", "é"
    void *m1 = map_new(d_str, SCAN, SCAN);
    map_set(m1, (u64)S("del"), (u64)bad_addr);
    map_set(m1, (u64)S("ok"), (u64)ok_addr);
    map_set(m1, (u64)S(""), (u64)bad_addr);
    map_pop(m1, (u64)S("del")); // deleted bad entry must be skipped!
    EXPECT_FAIL(2, m1, 1, 409, "msa[].zip must be from 0 to 99999");

    void *m2 = map_new(d_str, SCAN, SCAN);
    map_set(m2, (u64)S("a]\xC3\xA9"), (u64)bad_addr);
    EXPECT_FAIL(2, m2, 1, 409, "msa[a]\xC3\xA9].zip must be from 0 to 99999");

    // 2c: {int: Addr} with INT64_MIN key!
    void *m3 = map_new(d_int, ATOMIC, SCAN);
    map_set(m3, (u64)INT64_MIN, (u64)bad_addr);
    EXPECT_FAIL(3, m3, 1, 409, "mia[-9223372036854775808].zip must be from 0 to 99999");

    // 2d: Enum-first mutual recursion with 2nd field (.1)!
    u64 *bad_ms = rt_alloc(16, SCAN); bad_ms[0] = 0, bad_ms[1] = 9;
    u64 *hold = rt_alloc(24, SCAN); hold[0] = 1, hold[1] = 7, hold[2] = (u64)bad_ms;
    EXPECT_FAIL(4, hold, 1, 409, "me(Hold).1.x must be from 0 to 5");

    // 2e: 80-deep struct chain (spilled DescSet.init[64]!)
    {
        Buf want = {0};
        buf_c(&want, "ch");
        for (i64 i = 0; i < 80; i++) buf_c(&want, ".f");
        buf_c(&want, ".zip must be from 0 to 99999");
        Str *ws = buf_done(&want);
        TryFrame tf;
        Str *e = rt_try_enter(&tf);
        if (!e) {
            table_before(td, r); r[6] = ch_bad; table_after(td, r);
            rt_try_leave(&tf);
            CHECK(false, "expected 80-deep chain fail");
        } else {
            CHECK(rt_caught_has == 1 && rt_caught_status == 409 && strEq(e, ws), "80-deep chain mismatch: %.*s", (int)e->len, e->p);
        }
    }

    // 2f: Rule check throwing custom 422 AND plain fail (status = -1 -> rt_caught_has = 0)
    u64 *th422 = rt_alloc(8, SCAN); th422[0] = 77;
    EXPECT_FAIL(7, th422, 1, 422, "custom 422 from rule");
    u64 *th500 = rt_alloc(8, SCAN); th500[0] = 88;
    EXPECT_FAIL(7, th500, 0, 0, "plain crash from rule");
    // Verify r[7] was restored to 5!
    CHECK(*(i64 *)r[7] == 5, "row restored after custom-fail rule");

    // 2g: Uncached Desc queried in rules_in while rt_arena_on = true, then arena_wipe!
    {
        Desc *d_late = mk_desc(K_STRUCT, 1, 1 + 4 * 1);
        d_late->args[0] = (Desc *)S("Late");
        d_late->args[1] = (Desc *)S("a"); d_late->args[2] = d_addr;
        // Temporarily point td->row's col 7 to d_late (actually let's create a fresh TableDecl without calling tables_init)
        TableDecl *td2 = rt_alloc(sizeof(TableDecl), SCAN);
        td2->name = S("LateT"), td2->at = S("t:2"), td2->ncols = 2;
        td2->cols = rt_alloc(2 * sizeof(ColumnDecl), SCAN);
        td2->cols[0].name = S("id"); td2->cols[1].name = S("l");
        td2->row = mk_desc(K_STRUCT, 2, 1 + 4 * 2);
        td2->row->args[0] = (Desc *)S("LateT");
        td2->row->args[1] = (Desc *)S("id"); td2->row->args[2] = d_int;
        td2->row->args[3] = (Desc *)S("l"); td2->row->args[4] = d_late;
        // Note: make a small Table wrapper via tables_init? No, test uncached by swapping col 1's Desc AFTER tables_init!
        ProgramDecl p2 = {1, 0, 0, 0, &td2, 0, 0, 0, 0};
        tables_init(&p2);
        Desc *d_uncached = mk_desc(K_STRUCT, 1, 1 + 4 * 1);
        d_uncached->args[0] = (Desc *)S("Uncached");
        d_uncached->args[1] = (Desc *)S("a"); d_uncached->args[2] = d_addr;
        td2->row->args[4] = d_uncached;
        rt_arena_on = true;
        u64 *lv = rt_alloc(8, SCAN); lv[0] = (u64)bad_addr;
        u64 rw[2] = {1, (u64)lv};
        Str *m = table_rule(td2->table, rw);
        CHECK(m && strEq(m, S("l.a.zip must be from 0 to 99999")), "uncached rule in arena mode");
        rt_arena_on = false;
        arena_wipe();
        // Now call again — must hit rule_cache cleanly without UAF!
        u64 *lv2 = rt_alloc(8, SCAN); lv2[0] = (u64)bad_addr;
        u64 rw2[2] = {1, (u64)lv2};
        m = table_rule(td2->table, rw2);
        CHECK(m && strEq(m, S("l.a.zip must be from 0 to 99999")), "cached rule after arena wipe");
    }

    // 2h: ADVERSARIAL — deep recursive ruled struct (RecA <-> RecB) on standard 8MB stack!
    // Go 0.2.5 handles 100,000-deep RecA cleanly without crashing! Does table.c's recursive rules_inside SIGSEGV?!
    for (int round = 0; round < 2; round++) {
        i64 pairs = round == 0 ? 50000 : 250000; // 100,000 vs 500,000 nested structs
        fflush(stdout);
        pid_t pid = fork();
        if (pid == 0) {
            struct rlimit rl = {8 * 1024 * 1024, 8 * 1024 * 1024};
            setrlimit(RLIMIT_STACK, &rl);
            Desc *ra = mk_desc(K_STRUCT, 2, 1 + 4 * 2);
            Desc *rb = mk_desc(K_STRUCT, 1, 1 + 4 * 1);
            Desc *ora = mk_un(K_OPT, ra), *orb = mk_un(K_OPT, rb);
            ra->args[0] = (Desc *)S("RecA");
            ra->args[1] = (Desc *)S("b"); ra->args[2] = orb;
            ra->args[3] = (Desc *)S("x"); ra->args[4] = d_int;
            ra->args[1 + 3 * 2 + 1] = (Desc *)check_0_5;
            rb->args[0] = (Desc *)S("RecB");
            rb->args[1] = (Desc *)S("a"); rb->args[2] = ora;
            TableDecl *tr = rt_alloc(sizeof(TableDecl), SCAN);
            tr->name = S("TR"), tr->at = S("t:1"), tr->ncols = 2;
            tr->cols = rt_alloc(2 * sizeof(ColumnDecl), SCAN);
            tr->cols[0].name = S("id"); tr->cols[1].name = S("ra");
            tr->row = mk_desc(K_STRUCT, 2, 1 + 4 * 2);
            tr->row->args[0] = (Desc *)S("TR");
            tr->row->args[1] = (Desc *)S("id"); tr->row->args[2] = d_int;
            tr->row->args[3] = (Desc *)S("ra"); tr->row->args[4] = ora;
            ProgramDecl pr = {1, 0, 0, 0, &tr, 0, 0, 0, 0};
            tables_init(&pr);
            u64 a = 0;
            for (i64 i = 0; i < pairs; i++) {
                u64 *pb = rt_alloc(8, SCAN); pb[0] = a;
                u64 *pa = rt_alloc(16, SCAN); pa[0] = (u64)pb; pa[1] = 1;
                a = (u64)pa;
            }
            u64 rw[2] = {0, a};
            table_add(tr, rw);
            _exit(0);
        }
        int st = 0;
        waitpid(pid, &st, 0);
        if (WIFSIGNALED(st)) {
            printf("  [FINDING!] %lld-deep RecA<->RecB in rules_inside KILLED BY SIGNAL %d (stack overflow!)\n",
                   (long long)(pairs * 2), WTERMSIG(st));
        } else if (WIFEXITED(st) && WEXITSTATUS(st) != 0) {
            printf("  [FINDING!] %lld-deep RecA<->RecB in rules_inside EXITED %d (stack overflow!)\n",
                   (long long)(pairs * 2), WEXITSTATUS(st));
        } else {
            printf("  %lld-deep RecA<->RecB survived\n", (long long)(pairs * 2));
        }
    }
    #undef EXPECT_FAIL
    printf("  TEST 2 done (failures so far: %lld)\n", (long long)failures);
}

// =========================================================================
// TEST 3: Enum payload copy isolation (copies(K_ENUM) arena vs non-arena + rollback!)
// =========================================================================
static void test_enum_isolation(void) {
    printf("--- TEST 3: enum payload isolation (arena vs non-arena & rollback) ---\n");
    Desc *d_int = mk_prim(K_INT), *d_str = mk_prim(K_STR);
    Desc *d_addr = mk_desc(K_STRUCT, 2, 1 + 4 * 2);
    d_addr->args[0] = (Desc *)S("Addr");
    d_addr->args[1] = (Desc *)S("city"); d_addr->args[2] = d_str;
    d_addr->args[3] = (Desc *)S("zip"); d_addr->args[4] = d_int;
    d_addr->args[1 + 3 * 2 + 1] = (Desc *)check_zip;

    Desc *d_shape = mk_desc(K_ENUM, 2, 4);
    d_shape->args[0] = (Desc *)S("Shape");
    d_shape->args[3] = (Desc *)0;
    d_shape->args[1] = (Desc *)mk_var("Dot", 0, 0, 0, 0);
    d_shape->args[2] = (Desc *)mk_var("At", 1, 1, &d_addr, (const char *[]){"a"});

    TableDecl *td = rt_alloc(sizeof(TableDecl), SCAN);
    td->name = S("E"), td->at = S("t:1"), td->ncols = 2;
    td->cols = rt_alloc(2 * sizeof(ColumnDecl), SCAN);
    td->cols[0].name = S("id"); td->cols[1].name = S("sh");
    td->row = mk_desc(K_STRUCT, 2, 1 + 4 * 2);
    td->row->args[0] = (Desc *)S("E");
    td->row->args[1] = (Desc *)S("id"); td->row->args[2] = d_int;
    td->row->args[3] = (Desc *)S("sh"); td->row->args[4] = d_shape;
    ProgramDecl prog = {1, 0, 0, 0, &td, 0, 0, 0, 0};
    tables_init(&prog);

    // 3a: Compare arena=false vs arena=true when mutating local Addr after table_add
    i64 zip_after[2];
    for (int arena = 0; arena < 2; arena++) {
        tables_reset();
        rt_arena_on = arena != 0;
        u64 *a = rt_alloc(16, SCAN); a[0] = (u64)S("nyc"), a[1] = 100;
        u64 *e = rt_alloc(16, SCAN); e[0] = 1, e[1] = (u64)a;
        u64 fresh[2] = {0, (u64)e};
        Row r = table_add(td, fresh);
        a[1] = 999999; // mutate local struct AFTER table_add!
        rt_arena_on = false;
        zip_after[arena] = (i64)((u64 *)((u64 *)r[1])[1])[1];
        arena_wipe();
    }
    printf("  After local a.zip=999999 post-add: arena=false -> row zip=%lld, arena=true -> row zip=%lld\n",
           (long long)zip_after[0], (long long)zip_after[1]);
    if (zip_after[0] != zip_after[1]) {
        printf("  [FINDING!] Arena vs non-arena DIVERGE on K_ENUM mutable payload (non-arena corrupts stored row with zip=%lld)!\n",
               (long long)zip_after[0]);
    }

    // 3b: table_before -> mutate Addr inside Shape.At -> table_after rejects 409 -> check if row was restored!
    tables_reset();
    u64 *a = rt_alloc(16, SCAN); a[0] = (u64)S("nyc"), a[1] = 100;
    u64 *e = rt_alloc(16, SCAN); e[0] = 1, e[1] = (u64)a;
    u64 fresh[2] = {0, (u64)e};
    Row r = table_add(td, fresh);
    TryFrame tf;
    Str *err = rt_try_enter(&tf);
    if (!err) {
        table_before(td, r);
        ((u64 *)((u64 *)r[1])[1])[1] = 999999;
        table_after(td, r);
        rt_try_leave(&tf);
    }
    i64 zip_after_409 = (i64)((u64 *)((u64 *)r[1])[1])[1];
    tx_undo();
    i64 zip_after_undo = (i64)((u64 *)((u64 *)r[1])[1])[1];
    printf("  After 409 rollback on Shape.At.a.zip=999999: post-409 zip=%lld, post-tx_undo zip=%lld (expected 100)\n",
           (long long)zip_after_409, (long long)zip_after_undo);
    if (zip_after_409 != 100 || zip_after_undo != 100) {
        printf("  [FINDING!] table_after 409 AND tx_undo BOTH FAILED to roll back mutation inside K_ENUM!\n");
    }
}

// =========================================================================
// TEST 4: OOM Matrix (WITH try on add/after/delete, AND persistent OOM in tx_undo!)
// =========================================================================
static TableDecl *oom_t, *oom_child;
static Str *check_age(u64 v) { return rule_range_int((i64)v, 1, 0, 1, 150); }

static void setup_oom_tables(bool open_disk) {
    Desc *d_int = mk_prim(K_INT), *d_str = mk_prim(K_STR);
    oom_t = rt_alloc(sizeof(TableDecl), SCAN);
    oom_t->name = S("U"), oom_t->at = S("t:1"), oom_t->ncols = 4;
    oom_t->cols = rt_alloc(4 * sizeof(ColumnDecl), SCAN);
    oom_t->row = mk_desc(K_STRUCT, 4, 1 + 4 * 4);
    oom_t->row->args[0] = (Desc *)S("U");
    const char *ns[4] = {"id", "name", "tag", "age"};
    const char *ts[4] = {"int", "str", "str", "int"};
    Desc *ds[4] = {d_int, d_str, d_str, d_int};
    for (i64 i = 0; i < 4; i++) {
        oom_t->cols[i].name = str_c(ns[i]), oom_t->cols[i].type = str_c(ts[i]), oom_t->cols[i].at = oom_t->at;
        oom_t->cols[i].flags = COL_INDEX | (i == 1 ? COL_UNIQUE : 0);
        oom_t->row->args[1 + 2 * i] = (Desc *)oom_t->cols[i].name;
        oom_t->row->args[2 + 2 * i] = ds[i];
    }
    oom_t->cols[3].check = check_age;

    oom_child = rt_alloc(sizeof(TableDecl), SCAN);
    oom_child->name = S("C"), oom_child->at = S("t:2"), oom_child->ncols = 2;
    oom_child->cols = rt_alloc(2 * sizeof(ColumnDecl), SCAN);
    oom_child->row = mk_desc(K_STRUCT, 2, 1 + 4 * 2);
    oom_child->row->args[0] = (Desc *)S("C");
    oom_child->cols[0].name = S("id"), oom_child->cols[0].type = S("int"), oom_child->cols[0].at = oom_child->at, oom_child->cols[0].flags = COL_INDEX;
    oom_child->cols[1].name = S("u"), oom_child->cols[1].type = S("int"), oom_child->cols[1].at = oom_child->at, oom_child->cols[1].flags = COL_INDEX | COL_CASCADE;
    oom_child->cols[1].ref = oom_t;
    oom_child->row->args[1] = (Desc *)S("id"), oom_child->row->args[2] = d_int;
    oom_child->row->args[3] = (Desc *)S("u"), oom_child->row->args[4] = d_int;

    TableDecl **tabs = rt_alloc(16, SCAN);
    tabs[0] = oom_t, tabs[1] = oom_child;
    ProgramDecl *prog = rt_alloc(sizeof(ProgramDecl), SCAN);
    prog->ntables = 2, prog->tables = tabs, prog->serves = open_disk ? 1 : 0;
    tables_init(prog);
    if (open_disk) {
        sim_fs_reset();
        data_close();
        data_open(S("d"));
    }
}

static bool check_oom_indexes_ok(TableDecl *t) {
    List *l = table_list(t);
    for (i64 c = 0; c < t->ncols; c++) {
        Desc *d = t->row->args[2 + 2 * c];
        for (i64 i = 0; i < l->len; i++) {
            Row r = (Row)list_get(l, i);
            i64 want = 0;
            for (i64 j = 0; j < l->len; j++) want += rt_eq(d, ((Row)list_get(l, j))[c], r[c]) != 0;
            u64 cond[2] = {(u64)c, r[c]};
            List *got = table_all(t, 1, cond);
            bool found = false;
            for (i64 j = 0; j < got->len; j++) if (list_get(got, j) == (u64)r) found = true;
            if (!found || got->len != want) return false;
        }
    }
    return true;
}

static void test_oom_matrix(void) {
    printf("--- TEST 4: OOM rollback matrix (WITH try & persistent OOM in tx_undo) ---\n");

    // 4a: OOM inside try { table_add(...) } — check index corruption AND silent data loss on disk!
    {
        i64 idx_corrupt = 0, disk_loss = 0;
        for (i64 at = 1; at <= 40; at++) {
            setup_oom_tables(true);
            // Seed 4 rows so t->rows cap=4 is full, and create indexes on name(1) and tag(2)!
            for (i64 i = 0; i < 4; i++) {
                u64 rw[4] = {0, (u64)rt_sprintf("n%d", i), (u64)S("same"), (u64)(10 + i)};
                table_add(oom_t, rw);
            }
            // Build indexes on col 1 (name) and col 2 (tag, which now has cap=4 full!)
            u64 c1[2] = {1, (u64)S("n0")}, c2[2] = {2, (u64)S("same")};
            table_find(oom_t, 1, c1);
            table_find(oom_t, 1, c2);
            tx_commit();
            data_sync();

            // Now run a transaction with try { table_add(...) } catch { }
            // Also force tx.changes to need growth by touching nothing before!
            u64 fresh[4] = {0, (u64)S("n4"), (u64)S("same"), 20};
            oom_count = 0, oom_fail_at = at, oom_persistent = false, oom_hit = false, oom_armed = true;
            TryFrame tf;
            Str *e = rt_try_enter(&tf);
            if (!e) {
                table_add(oom_t, fresh);
                rt_try_leave(&tf);
            }
            oom_armed = false;
            bool hit = oom_hit;
            if (!hit) break;
            // Route caught OOM and commits!
            tx_commit();
            data_sync();
            i64 mem_n = table_size(oom_t);
            bool idx_ok = check_oom_indexes_ok(oom_t);
            if (!idx_ok) {
                if (idx_corrupt == 0)
                    printf("  [FINDING!] 4a: try { table_add } OOM at alloc #%lld left CORRUPT INDEXES (mem_n=%lld)!\n",
                           (long long)at, (long long)mem_n);
                idx_corrupt++;
            }
            // Reopen from simulated disk and check if mem_n == disk_n!
            data_close();
            tables_reset();
            data_open(S("d"));
            i64 disk_n = table_size(oom_t);
            if (mem_n != disk_n) {
                if (disk_loss == 0)
                    printf("  [FINDING!] 4a: try { table_add } OOM at alloc #%lld caused SILENT DATA LOSS (mem=%lld rows, disk=%lld rows)!\n",
                           (long long)at, (long long)mem_n, (long long)disk_n);
                disk_loss++;
            }
            data_close();
        }
        printf("  4a summary: idx_corrupt=%lld, disk_loss=%lld\n", (long long)idx_corrupt, (long long)disk_loss);
    }

    // 4b: OOM inside try { table_before; r.age = 999 (or r.name = "n1" or child.u = 999); table_after } -> bricks data file!
    {
        for (int kind = 0; kind < 3; kind++) { // 0: broken rule age=999, 1: unique clash name="n1", 2: dangling FK u=999
            i64 bricked = 0;
            for (i64 at = 1; at <= 40; at++) {
                setup_oom_tables(true);
                u64 r0[4] = {0, (u64)S("n0"), (u64)S("t0"), 10};
                u64 r1[4] = {0, (u64)S("n1"), (u64)S("t1"), 20};
                Row row0 = table_add(oom_t, r0);
                table_add(oom_t, r1);
                u64 ch0[2] = {0, 1};
                Row crow0 = table_add(oom_child, ch0);
                tx_commit();
                data_sync();

                oom_count = 0, oom_fail_at = at, oom_persistent = false, oom_hit = false, oom_armed = true;
                TryFrame tf;
                i64 open = tables_changing();
                Str *e = rt_try_enter(&tf);
                if (!e) {
                    if (kind == 2) {
                        table_before(oom_child, crow0);
                        crow0[1] = 999; // dangling FK!
                        table_after(oom_child, crow0);
                    } else {
                        table_before(oom_t, row0);
                        if (kind == 0) row0[3] = 999; // breaks age 0..150!
                        else row0[1] = (u64)S("n1");  // breaks unique name!
                        table_after(oom_t, row0);
                    }
                    rt_try_leave(&tf);
                } else {
                    oom_armed = false;
                    table_give_up(open);
                }
                oom_armed = false;
                bool hit = oom_hit;
                if (!hit) break;
                // Route caught OOM and commits!
                tx_commit();
                data_sync();
                data_close();
                // Try reopening the disk file!
                tables_reset();
                clear_errs();
                capture_exit = true;
                if (setjmp(exit_jb) != 0) {
                    capture_exit = false;
                    if (bricked == 0)
                        printf("  [FINDING!] 4b (%s): try { table_after } OOM at alloc #%lld COMMITTED INVALID ROW & BRICKED DATA FILE (exit=%lld): %.160s\n",
                               kind == 0 ? "rule" : kind == 1 ? "unique" : "fk", (long long)at, (long long)exit_code, err_buf);
                    bricked++;
                } else {
                    data_open(S("d"));
                    capture_exit = false;
                    data_close();
                }
            }
            printf("  4b (%s) summary: bricked_reopens=%lld\n", kind == 0 ? "rule" : kind == 1 ? "unique" : "fk", (long long)bricked);
        }
    }

    // 4d: OOM inside try { table_delete } with cascade (3 children) -> partial cascade delete!
    {
        i64 partial = 0;
        for (i64 at = 1; at <= 60; at++) {
            setup_oom_tables(true);
            u64 r0[4] = {0, (u64)S("n0"), (u64)S("t0"), 10};
            Row row0 = table_add(oom_t, r0);
            for (i64 i = 0; i < 9; i++) {
                u64 ch[2] = {0, 1};
                table_add(oom_child, ch);
            }
            tx_commit();
            data_sync();

            oom_count = 0, oom_fail_at = at, oom_persistent = false, oom_hit = false, oom_armed = true;
            TryFrame tf;
            Str *e = rt_try_enter(&tf);
            if (!e) {
                table_delete(oom_t, row0);
                rt_try_leave(&tf);
            }
            oom_armed = false;
            bool hit = oom_hit;
            if (!hit) break;
            // Caught OOM: parent should either be deleted with ALL 9 children, or STILL exist with ALL 9 children!
            i64 np = table_size(oom_t), nc = table_size(oom_child);
            if (!((np == 1 && nc == 9) || (np == 0 && nc == 0))) {
                if (partial == 0)
                    printf("  [FINDING!] 4d: try { table_delete cascade } OOM at alloc #%lld left PARTIAL CASCADE (parent=%lld, children=%lld)!\n",
                           (long long)at, (long long)np, (long long)nc);
                partial++;
            }
            data_close();
        }
        printf("  4d summary: partial_cascades=%lld\n", (long long)partial);
    }

    // 4c: Persistent OOM during tx_undo()!
    // Three sub-cases where tx_undo() MUST allocate in index_add:
    //   Case 1: row deleted before index lazily created in same tx
    //   Case 2: r2 modified twice (r2: c->z, r1: a->b, r2: z->a) so tx_undo puts r1 into "a" while r2 is still in "a"!
    for (int sc = 1; sc <= 2; sc++) {
        setup_oom_tables(false);
        u64 r1d[4] = {0, (u64)S("n1"), (u64)S("a"), 10};
        u64 r2d[4] = {0, (u64)S("n2"), (u64)S("c"), 20};
        Row r1 = table_add(oom_t, r1d);
        Row r2 = table_add(oom_t, r2d);
        tx_commit();
        if (sc == 2) {
            // Create index on col 2 (tag) beforehand: slot "a" has s->one=r1, s->rows=0
            u64 c2[2] = {2, (u64)S("a")};
            table_find(oom_t, 1, c2);
        }
        if (sc == 1) {
            // Delete r1 BEFORE col 2 (tag) is indexed, then search col 2 to lazily build index without r1!
            // Fill enough rows so index_find must allocate/rehash OR slot has 1 row and needs rows[4]
            for (i64 i = 0; i < 6; i++) {
                u64 rx[4] = {0, (u64)rt_sprintf("x%d", i), (u64)S("a"), 30};
                table_add(oom_t, rx);
            }
            tx_commit();
            table_delete(oom_t, r1);
            // Now lazily create col 2 index: "a" has 6 rows -> cap=8? Wait: use 4 rows (exact cap=4!)
            setup_oom_tables(false);
            r1 = table_add(oom_t, r1d);
            for (i64 i = 0; i < 4; i++) {
                u64 rx[4] = {0, (u64)rt_sprintf("x%d", i), (u64)S("a"), 30};
                table_add(oom_t, rx);
            }
            tx_commit();
            table_delete(oom_t, r1);
            // Lazily index col 2: "a" now has 4 rows, cap=4 (FULL!)
            u64 c2[2] = {2, (u64)S("a")};
            table_find(oom_t, 1, c2);
        } else {
            // Case 2: r2: c -> z; r1: a -> b; r2: z -> a (H_SAVED already set for r2!)
            table_before(oom_t, r2); r2[2] = (u64)S("z"); table_after(oom_t, r2);
            table_before(oom_t, r1); r1[2] = (u64)S("b"); table_after(oom_t, r1);
            table_before(oom_t, r2); r2[2] = (u64)S("a"); table_after(oom_t, r2);
        }
        // Now memory is exhausted (persistent OOM at alloc #1) and tx_undo() runs!
        oom_count = 0, oom_fail_at = 1, oom_persistent = true, oom_hit = false, oom_armed = true;
        TryFrame tf;
        Str *e = rt_try_enter(&tf);
        if (!e) {
            tx_undo();
            rt_try_leave(&tf);
            oom_armed = false;
            printf("  4c case %d: tx_undo succeeded without allocating\n", sc);
        } else {
            oom_armed = false;
            bool idx_ok = check_oom_indexes_ok(oom_t);
            printf("  [FINDING!] 4c case %d: tx_undo() FAILED WITH '%.*s' MID-ROLLBACK! tx_changed()=%d, indexes_ok=%d\n",
                   sc, (int)e->len, e->p, (int)tx_changed(), (int)idx_ok);
        }
    }
    printf("  TEST 4 done (failures so far: %lld)\n", (long long)failures);
}

// =========================================================================
// TEST 5: Edge IDs, negative-only table, INT64_MAX rollback, FK & cascade on edge IDs
// =========================================================================
static void test_edge_ids(void) {
    printf("--- TEST 5: edge IDs, negative-only add, INT64_MAX rollback, edge FK/cascade ---\n");
    Desc *d_int = mk_prim(K_INT), *d_str = mk_prim(K_STR), *d_opt_int = mk_un(K_OPT, d_int);
    TableDecl *tp = rt_alloc(sizeof(TableDecl), SCAN), *tc = rt_alloc(sizeof(TableDecl), SCAN);
    tp->name = S("P"), tp->at = S("t:1"), tp->ncols = 2;
    tp->cols = rt_alloc(2 * sizeof(ColumnDecl), SCAN);
    tp->row = mk_desc(K_STRUCT, 2, 1 + 4 * 2); tp->row->args[0] = (Desc *)S("P");
    tp->cols[0] = (ColumnDecl){S("id"), S("int"), 0, tp->at, COL_INDEX, 0, 0};
    tp->cols[1] = (ColumnDecl){S("name"), S("str"), 0, tp->at, COL_INDEX | COL_UNIQUE, 0, 0};
    tp->row->args[1] = (Desc *)S("id"); tp->row->args[2] = d_int;
    tp->row->args[3] = (Desc *)S("name"); tp->row->args[4] = d_str;

    tc->name = S("Ch"), tc->at = S("t:2"), tc->ncols = 3;
    tc->cols = rt_alloc(3 * sizeof(ColumnDecl), SCAN);
    tc->row = mk_desc(K_STRUCT, 3, 1 + 4 * 3); tc->row->args[0] = (Desc *)S("Ch");
    tc->cols[0] = (ColumnDecl){S("id"), S("int"), 0, tc->at, COL_INDEX, 0, 0};
    tc->cols[1] = (ColumnDecl){S("p"), S("int"), 0, tc->at, COL_INDEX | COL_CASCADE, tp, 0};
    tc->cols[2] = (ColumnDecl){S("op"), S("int?"), 0, tc->at, COL_INDEX | COL_CASCADE, tp, 0};
    tc->row->args[1] = (Desc *)S("id"); tc->row->args[2] = d_int;
    tc->row->args[3] = (Desc *)S("p"); tc->row->args[4] = d_int;
    tc->row->args[5] = (Desc *)S("op"); tc->row->args[6] = d_opt_int;

    TableDecl *tabs[2] = {tp, tc};
    ProgramDecl prog = {2, 0, 0, 0, tabs, 0, 0, 0, 1};
    tables_init(&prog);

    // 5a: Create initial empty file to grab header
    sim_fs_reset();
    data_close();
    data_open(S("d"));
    data_close();
    SimFile *sf = sim_get_file("tables.jsonl");
    Str *hdr = str_new(sf->data, sf->len);

    // 5b: Negative-only IDs (-9223372036854775808, -5, 0) + FK + cascade delete + add (must assign 1!)
    {
        Buf f = {0};
        buf_str(&f, hdr);
        buf_c(&f, "[[\"P\", {\"id\": -5, \"name\": \"neg5\"}]]\n");
        buf_c(&f, "[[\"P\", {\"id\": -9223372036854775808, \"name\": \"min\"}]]\n");
        buf_c(&f, "[[\"P\", {\"id\": 0, \"name\": \"zero\"}]]\n");
        buf_c(&f, "[[\"Ch\", {\"id\": -1, \"p\": -9223372036854775808, \"op\": 0}]]\n");
        buf_c(&f, "[[\"Ch\", {\"id\": 0, \"p\": -5, \"op\": -9223372036854775808}]]\n");
        Str *content = buf_done(&f);
        sim_fs_reset();
        sim_put_file("tables.jsonl", content->p, content->len);
        tables_reset();
        data_open(S("d"));

        // Verify sorted order: INT64_MIN, -5, 0
        List *l = table_list(tp);
        CHECK(l->len == 3, "3 negative/zero rows");
        CHECK((i64)((Row)list_get(l, 0))[0] == INT64_MIN, "first is INT64_MIN");
        CHECK((i64)((Row)list_get(l, 1))[0] == -5, "second is -5");
        CHECK((i64)((Row)list_get(l, 2))[0] == 0, "third is 0");
        CHECK(table_get(tp, INT64_MIN) != 0 && table_get(tp, -5) != 0 && table_get(tp, 0) != 0, "by_id edge ids");

        // table_add on negative/zero-only table -> must assign id 1!
        u64 np[2] = {0, (u64)S("one")};
        Row r1 = table_add(tp, np);
        CHECK((i64)r1[0] == 1, "add after negative/zero gets id 1, got %lld", (long long)(i64)r1[0]);

        // Cascade delete on id = INT64_MIN must delete Ch -1 (direct FK) AND Ch 0 (optional FK)!
        table_delete(tp, table_get(tp, INT64_MIN));
        CHECK(table_size(tc) == 0, "cascade deleted both Ch rows on INT64_MIN, left=%lld", (long long)table_size(tc));
        tx_commit();
        data_sync();
        data_close();
    }

    // 5c: INT64_MAX - 1 -> add gets INT64_MAX -> multi-op tx (modify row + add past max) rolls back cleanly!
    // Then delete INT64_MAX -> journal_rewrite -> reopen -> add STILL refuses!
    {
        Buf f = {0};
        buf_str(&f, hdr);
        buf_c(&f, "[[\"P\", {\"id\": 9223372036854775806, \"name\": \"penult\"}]]\n");
        Str *content = buf_done(&f);
        sim_fs_reset();
        sim_put_file("tables.jsonl", content->p, content->len);
        tables_reset();
        data_open(S("d"));

        u64 np[2] = {0, (u64)S("last")};
        Row rmax = table_add(tp, np);
        CHECK((i64)rmax[0] == INT64_MAX, "add got INT64_MAX");
        tx_commit();
        data_sync();

        // Multi-op transaction: mutate penult, then try to add past INT64_MAX -> must fail AND undo mutation!
        Row rpen = table_get(tp, INT64_MAX - 1);
        TryFrame tf;
        Str *e = rt_try_enter(&tf);
        if (!e) {
            table_before(tp, rpen); rpen[1] = (u64)S("mutated"); table_after(tp, rpen);
            u64 np2[2] = {0, (u64)S("overflow")};
            table_add(tp, np2);
            rt_try_leave(&tf);
            CHECK(false, "expected INT64_MAX refusal");
        } else {
            CHECK(strEq(e, S("`P` has used every id up to 9223372036854775807")), "exact msg: %.*s", (int)e->len, e->p);
            tx_undo();
        }
        CHECK(strEq((Str *)rpen[1], S("penult")), "mutation undone after INT64_MAX refusal");

        // Delete INT64_MAX, force journal_rewrite, reopen -> add must STILL refuse!
        table_delete(tp, rmax);
        tx_commit();
        data_sync();
        RanList empty_ran = {0, 0};
        journal_rewrite(S("d/tables.jsonl"), empty_ran, 0);
        data_close();
        tables_reset();
        data_open(S("d"));
        CHECK(table_size(tp) == 1 && table_last(tp) == INT64_MAX, "last preserved across rewrite after delete");
        TryFrame tf2;
        Str *e2 = rt_try_enter(&tf2);
        if (!e2) {
            u64 np3[2] = {0, (u64)S("overflow2")};
            table_add(tp, np3);
            rt_try_leave(&tf2);
            CHECK(false, "expected INT64_MAX refusal after rewrite");
        } else {
            CHECK(strEq(e2, S("`P` has used every id up to 9223372036854775807")), "exact msg after rewrite");
        }
        data_close();
    }
    printf("  TEST 5 done (failures so far: %lld)\n", (long long)failures);
}

// =========================================================================
// TEST 6: write==0 -> unexpected EOF, data_losses() + arena wipe, list rows
// =========================================================================
static void test_journal_syscalls(void) {
    printf("--- TEST 6: write==0 unexpected EOF, data_losses() + arena wipe, list-shaped rows ---\n");
    Desc *d_int = mk_prim(K_INT), *d_str = mk_prim(K_STR);
    TableDecl *tp = rt_alloc(sizeof(TableDecl), SCAN);
    tp->name = S("P"), tp->at = S("t:1"), tp->ncols = 2;
    tp->cols = rt_alloc(2 * sizeof(ColumnDecl), SCAN);
    tp->row = mk_desc(K_STRUCT, 2, 1 + 4 * 2); tp->row->args[0] = (Desc *)S("P");
    tp->cols[0] = (ColumnDecl){S("id"), S("int"), 0, tp->at, COL_INDEX, 0, 0};
    tp->cols[1] = (ColumnDecl){S("name"), S("str"), 0, tp->at, COL_INDEX | COL_UNIQUE, 0, 0};
    tp->row->args[1] = (Desc *)S("id"); tp->row->args[2] = d_int;
    tp->row->args[3] = (Desc *)S("name"); tp->row->args[4] = d_str;
    ProgramDecl prog = {1, 0, 0, 0, &tp, 0, 0, 0, 1};
    tables_init(&prog);

    sim_fs_reset();
    data_close();
    data_open(S("d"));
    CHECK(sim_max_write_seen <= (1 << 30) && sim_max_read_seen <= (1 << 30), "MAX_RW respected");

    // 6a: sys_write returning 0 on journal_write -> unexpected EOF, tx undone!
    sim_write_zero = true;
    TryFrame tf;
    Str *e = rt_try_enter(&tf);
    if (!e) {
        u64 np[2] = {0, (u64)S("zero_write")};
        table_add(tp, np);
        tx_commit();
        rt_try_leave(&tf);
        CHECK(false, "expected unexpected EOF on write==0");
    } else {
        CHECK(strEq(e, S("cannot store the data: write d/tables.jsonl: unexpected EOF")),
              "write==0 msg: got %.*s", (int)e->len, e->p);
    }
    sim_write_zero = false;
    CHECK(table_size(tp) == 0, "table undone after write==0");

    // 6b: sys_write returning 0 on journal_rewrite -> unexpected EOF!
    sim_write_zero = true;
    TryFrame tf2;
    Str *e2 = rt_try_enter(&tf2);
    if (!e2) {
        RanList empty_ran = {0, 0};
        journal_rewrite(S("d/tables.jsonl"), empty_ran, 0);
        rt_try_leave(&tf2);
        CHECK(false, "expected unexpected EOF on rewrite write==0");
    } else {
        CHECK(strEq(e2, S("d/tables.jsonl.new: unexpected EOF")),
              "rewrite write==0 msg: got %.*s", (int)e2->len, e2->p);
    }
    sim_write_zero = false;

    // 6c: data_losses() counter across 2 failed fsyncs + recovery + arena wipe!
    i64 l0 = data_losses();
    u64 np1[2] = {0, (u64)S("ok1")};
    table_add(tp, np1);
    tx_commit();
    CHECK(data_sync() >= 0 && data_losses() == l0, "losses unchanged on good sync");

    // 1st failed fsync with rt_arena_on = true!
    sim_fsync_fail = true;
    u64 np2[2] = {0, (u64)S("lost1")};
    table_add(tp, np2);
    i64 no_lost1 = tx_commit();
    rt_arena_on = true;
    i64 sync1 = data_sync();
    rt_arena_on = false;
    arena_wipe(); // Any reloaded table data mistakenly placed in arena will crash ASan below!
    CHECK(sync1 == -1 && data_lost(no_lost1) && data_losses() == l0 + 1, "1st loss increments data_losses");
    CHECK(table_size(tp) == 1 && strEq((Str *)table_get(tp, 1)[1], S("ok1")), "reloaded row survived arena_wipe");

    // Broken state: write fails with 503, data_losses does NOT increment!
    TryFrame tf3;
    Str *e3 = rt_try_enter(&tf3);
    if (!e3) {
        u64 np3[2] = {0, (u64)S("while_broken")};
        table_add(tp, np3);
        tx_commit();
        rt_try_leave(&tf3);
        CHECK(false, "expected 503 while broken");
    } else {
        CHECK(rt_caught_has == 1 && rt_caught_status == 503, "503 while broken");
    }
    CHECK(data_losses() == l0 + 1, "losses unchanged during 503");

    // Disk recovers!
    sim_fsync_fail = false;
    u64 np4[2] = {0, (u64)S("recovered")};
    table_add(tp, np4);
    tx_commit();
    CHECK(data_sync() >= 0 && data_losses() == l0 + 1, "losses unchanged on recovery");

    // 2nd failed fsync -> data_losses increments to l0 + 2!
    sim_fsync_fail = true;
    u64 np5[2] = {0, (u64)S("lost2")};
    table_add(tp, np5);
    tx_commit();
    rt_arena_on = true;
    CHECK(data_sync() == -1 && data_losses() == l0 + 2, "2nd loss increments data_losses");
    rt_arena_on = false;
    arena_wipe();
    CHECK(table_size(tp) == 2 && strEq((Str *)table_get(tp, 2)[1], S("recovered")), "2nd reload survived arena_wipe");
    sim_fsync_fail = false;
    data_close();

    // 6d: List-shaped rows refused cleanly (no SIGSEGV / ASan crash)
    SimFile *sf = sim_get_file("tables.jsonl");
    Str *hdr_only = str_new(sf->data, (i64)((u8 *)memchr(sf->data, '\n', (size_t)sf->len) - sf->data + 1));
    const char *bad_lines[] = {
        "[[\"P\", [1]]]\n",
        "[[\"P\", [{\"id\": 1}]]]\n",
        "[[\"P\", []]]\n",
        "[[\"P\", {\"id\": 1, \"id\": \"bad\", \"name\": \"x\"}]]\n"
    };
    for (int i = 0; i < 4; i++) {
        Buf b = {0}; buf_str(&b, hdr_only); buf_c(&b, bad_lines[i]);
        Str *raw = buf_done(&b);
        sim_fs_reset();
        sim_put_file("tables.jsonl", raw->p, raw->len);
        tables_reset();
        clear_errs();
        capture_exit = true;
        if (setjmp(exit_jb) != 0) {
            capture_exit = false;
            CHECK(exit_code == 1 && strstr(err_buf, "expected a row with an id, or an id") != 0,
                  "bad line %d msg: %.200s", i, err_buf);
        } else {
            data_open(S("d"));
            capture_exit = false;
            CHECK(false, "bad line %d should have been refused", i);
            data_close();
        }
    }
    printf("  TEST 6 done (failures so far: %lld)\n", (long long)failures);
}

int main(void) {
    test_deep_copy();
    test_nested_rules();
    test_enum_isolation();
    test_oom_matrix();
    test_edge_ids();
    test_journal_syscalls();
    printf("=== ADV_SIM FINISHED: %lld assertion failures ===\n", (long long)failures);
    return failures != 0;
}
