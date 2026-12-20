// Shared bootstrap and helpers for independent acceptance tests of schema.c / schema_types.c.
#ifndef ACCEPT_RT_BOOT_H
#define ACCEPT_RT_BOOT_H

#include "desc.h"
#include "files.h"
#include "journal.h"
#include "json.h"
#include "rt.h"
#include "schema.h"
#include "strings.h"
#include "sys.h"
#include "table.h"

#ifdef __APPLE__
#include <mach-o/getsect.h>
#include <mach-o/ldsyms.h>
#endif

typedef struct TryFrame {
    struct TryFrame *prev;
    u64 w[21];
} TryFrame;

__attribute__((returns_twice)) Str *rt_try_enter(TryFrame *f);
void rt_try_leave(TryFrame *f);
extern TryFrame *rt_try_top, *rt_route_frame, *rt_fail_hook_frame;
extern void (*rt_fail_hook)(Str *msg);
extern i64 rt_caught_status, rt_caught_has, rt_argc, rt_stack_overflows;
extern u64 rt_stack_limit;
extern char **rt_argv, **rt_envp;
extern bool rt_arena_on;
_Noreturn void failStatus(i64 status, Str *msg);
_Noreturn void rt_stack_overflow(void);
_Noreturn void exit_(i64 code);
void rt_gc(void);
void flushOut(void);
void rt_err_str(Str *s);
i64 strEq(Str *a, Str *b);
Str *showInt(i64 v);
List *list_dir(Str *path);
void *map_new(Desc *kd, i64 kkind, i64 vkind);
void map_set(void *m, u64 k, u64 v);
Str *rule_range_int(i64 x, i64 haslo, i64 lo, i64 hashi, i64 hi);
Str *rule_size(i64 n, i64 lo, i64 hi, Str *what);
Str *rule_range_float(u64 x, i64 haslo, u64 lo, i64 hashi, i64 hi);
i64 rt_runecount(Str *s);

typedef struct ProgInfo {
    void (*main)(void);
    void (*init)(void);
    u8 *globals, *globals_end;
    u8 *rtdata, *rtdata_end;
    i64 os;
    u8 *text;
    u8 *lines;
} ProgInfo;

_Noreturn void rt_start(i64 argc, char **argv, char **envp, ProgInfo *info);

static void accept_nop_init(void) {}
static void accept_main(void);

#ifdef __linux__
extern unsigned char __data_start[], _end[];
#endif

int main(int argc, char **argv, char **envp) {
    u8 *data_lo = 0, *data_hi = 0;
#ifdef __APPLE__
    unsigned long sz = 0;
    data_lo = (u8 *)getsegmentdata(&_mh_execute_header, "__DATA", &sz);
    data_hi = data_lo + sz;
    i64 os = 1;
#else
    data_lo = __data_start;
    data_hi = _end;
    i64 os = 0;
#endif
    ProgInfo info = {accept_main, accept_nop_init, 0, 0, data_lo, data_hi, os, 0, 0};
    rt_start(argc, argv, envp, &info);
}

// --- Desc builder from SType / TypeEnv ---

typedef struct DescCache {
    Str *name;
    Desc *d;
} DescCache;

typedef struct DescCtx {
    TypeEnv *env;
    DescCache cache[128];
    i64 ncache;
} DescCtx;

static Desc *ac_desc_new(i64 kind, i64 n, i64 words) {
    Desc *d = rt_alloc(16 + 8 * (words + 1), SCAN);
    d->kind = kind, d->n = n;
    return d;
}

static Desc *ac_desc_of(DescCtx *ctx, SType *t);

static Desc *ac_named_desc(DescCtx *ctx, Str *name) {
    for (i64 i = 0; i < ctx->ncache; i++)
        if (strEq(ctx->cache[i].name, name)) return ctx->cache[i].d;
    bool is_json = strEq(name, S("Json"));
    SDef *s = is_json
        ? read_def(S("enum{JNull, JBool(bool), JInt(int), JFloat(float), JStr(str), JList([Json]), JMap({str: Json})}"))
        : env_def(ctx->env, name);
    if (!s) failf("unknown named type %s", name);
    Desc *d = s->kind == 's'
        ? ac_desc_new(K_STRUCT, s->fields.n, 1 + 4 * s->fields.n)
        : ac_desc_new(K_ENUM, s->nvariants, 2 + s->nvariants);
    ctx->cache[ctx->ncache++] = (DescCache){name, d};
    d->args[0] = (Desc *)name;
    if (s->kind == 's') {
        for (i64 i = 0; i < s->fields.n; i++) {
            d->args[1 + 2 * i] = (Desc *)s->fields.f[i].name;
            d->args[2 + 2 * i] = ac_desc_of(ctx, s->fields.f[i].t);
        }
        return d;
    }
    d->args[1 + d->n] = (Desc *)(i64)is_json;
    for (i64 k = 0; k < s->nvariants; k++) {
        SFields *fs = &s->variants[k].fields;
        Variant *v = rt_alloc(16 + 8 * (2 * fs->n + 1), SCAN);
        v->n = fs->n, v->name = s->variants[k].name;
        for (i64 i = 0; i < fs->n; i++) {
            v->args[i] = ac_desc_of(ctx, fs->f[i].t);
            v->args[fs->n + i] = (Desc *)fs->f[i].name;
        }
        if (fs->n == 0) {
            u64 *single = rt_alloc(8, ATOMIC);
            single[0] = (u64)k;
            v->args[0] = (Desc *)single;
        }
        d->args[1 + k] = (Desc *)v;
    }
    return d;
}

static Desc *ac_desc_of(DescCtx *ctx, SType *t) {
    switch (t->k) {
    case 'i': return ac_desc_new(K_INT, 0, 0);
    case 'f': return ac_desc_new(K_FLOAT, 0, 0);
    case 'g': return ac_desc_new(K_BIG, 0, 0);
    case 'b': return ac_desc_new(K_BOOL, 0, 0);
    case 's': return ac_desc_new(K_STR, 0, 0);
    case '[': { Desc *d = ac_desc_new(K_LIST, 0, 1); d->args[0] = ac_desc_of(ctx, t->args[0]); return d; }
    case 'S': { Desc *d = ac_desc_new(K_SET, 0, 1); d->args[0] = ac_desc_of(ctx, t->args[0]); return d; }
    case '{': { Desc *d = ac_desc_new(K_MAP, 0, 2); d->args[0] = ac_desc_of(ctx, t->args[0]); d->args[1] = ac_desc_of(ctx, t->args[1]); return d; }
    case '?': { Desc *d = ac_desc_new(K_OPT, 0, 1); d->args[0] = ac_desc_of(ctx, t->args[0]); return d; }
    case '(': {
        Desc *d = ac_desc_new(K_TUPLE, t->n, t->n);
        for (i64 i = 0; i < t->n; i++) d->args[i] = ac_desc_of(ctx, t->args[i]);
        return d;
    }
    case 'N': return ac_named_desc(ctx, t->name);
    }
    failf("unsupported SType %d", t->k);
}

#endif
