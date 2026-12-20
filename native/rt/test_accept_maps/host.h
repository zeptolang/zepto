// Independent test host for native/rt/map.c acceptance tests.
// Supports both -DPLAIN_ALLOC (calloc for ASan/UBSan exact bounds) and real gc.c with forced GC.
#include <setjmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "../desc.h"

typedef struct Map Map;
Map *map_new(Desc *kd, i64 kkind, i64 vkind);
i64 map_has(Map *m, u64 k);
u64 *map_find(Map *m, u64 k);
u64 map_at(Map *m, u64 k);
void map_set(Map *m, u64 k, u64 v);
u64 map_getOr(Map *m, u64 k, u64 d);
u64 map_setdefault(Map *m, u64 k, u64 d);
u64 map_pop(Map *m, u64 k);
u64 map_popOr(Map *m, u64 k, u64 d);
void map_clear(Map *m);
i64 map_next(Map *m, i64 i, i64 n);
u64 map_key(Map *m, i64 i);
u64 map_val(Map *m, i64 i);
List *map_keys(Map *m);
List *map_values(Map *m);
List *mapItems(Map *m);
void map_update(Map *m, Map *o);
Map *map_copy(Map *m);
i64 eqMap(Map *a, Map *b, Desc *vd);
void set_add(Map *s, u64 x);
void set_remove(Map *s, u64 x);
void set_discard(Map *s, u64 x);
void set_update(Map *s, List *l);
Map *setFrom(List *l, Desc *kd, i64 kkind);
Map *set_copy(Map *s);
u64 set_pop(Map *s);
Map *set_union(Map *s, Map *o);
Map *set_intersection(Map *s, Map *o);
Map *set_difference(Map *s, Map *o);
Map *set_symmetric(Map *s, Map *o);
i64 set_issubset(Map *s, Map *o);
i64 set_issuperset(Map *s, Map *o);
i64 eqSet(Map *a, Map *b);
u64 rt_hash(Desc *d, u64 v);
Str *showInt(i64 v);

static inline i64 map_len(Map *m) { return *(i64 *)m; }

#ifdef __APPLE__
i64 rt_os = 1;
#else
i64 rt_os = 0;
#endif

static jmp_buf try_buf;
static char caught[4096];
static int trying;

_Noreturn void fail(Str *s) {
    snprintf(caught, sizeof caught, "%.*s", (int)s->len, (const char *)s->p);
    if (!trying) {
        fprintf(stderr, "UNCAUGHT runtime error: %s\n", caught);
        abort();
    }
    longjmp(try_buf, 1);
}

#define TRY(x) (trying = 1, setjmp(try_buf) == 0 ? ((void)(x), trying = 0, 0) : (trying = 0, 1))

_Noreturn void failc(const char *m) { fail(str_c(m)); }

Str *rt_vformat(const char *f, va_list ap) {
    static char b[65536];
    size_t n = 0;
    for (; *f; f++) {
        if (*f != '%') {
            b[n++] = *f;
            continue;
        }
        f++;
        if (*f == 'd') n += (size_t)snprintf(b + n, 32, "%lld", (long long)va_arg(ap, i64));
        else if (*f == 'c') n += (size_t)snprintf(b + n, 1000, "%s", va_arg(ap, const char *));
        else if (*f == 's') {
            Str *s = va_arg(ap, Str *);
            if (s->len > 0) memcpy(b + n, s->p, (size_t)s->len);
            n += (size_t)s->len;
        } else b[n++] = *f;
    }
    return str_new((u8 *)b, (i64)n);
}

_Noreturn void failf(const char *f, ...) {
    va_list ap;
    va_start(ap, f);
    fail(rt_vformat(f, ap));
}

Str *rt_sprintf(const char *f, ...) {
    va_list ap;
    va_start(ap, f);
    Str *s = rt_vformat(f, ap);
    va_end(ap);
    return s;
}

Str *showInt(i64 v) { return rt_sprintf("%d", v); }
_Noreturn void badIndex(i64 i, i64 n) { failf("index out of range [%d] with length %d", i, n); }
i64 iadd(i64 a, i64 b) { return a + b; }
i64 idiv(i64 a, i64 b) { return a / b; }
i64 imod(i64 a, i64 b) { return a % b; }

#ifdef PLAIN_ALLOC
static u64 host_scan, host_atomic;
void *rt_alloc(u64 size, int kind) {
    if (kind) host_atomic += size;
    else host_scan += size;
    return calloc(1, size ? size : 1);
}
void rt_gc(void) {}
u64 rt_live(void) { return 0; }
u64 rt_gc_count(void) { return 0; }
void rt_gc_set_freq(i64 every) { (void)every; }
static void host_init(void *top) { (void)top; }
#else
void rt_gc(void);
u64 rt_live(void);
u64 rt_gc_count(void);
void rt_gc_set_freq(i64 every);
void rt_gc_init(u8 *globals, u8 *globals_end, u8 *rtdata, u8 *rtdata_end, void *top);
u64 host_roots[64];
static void host_init(void *top) { rt_gc_init((u8 *)host_roots, (u8 *)(host_roots + 64), 0, 0, top); }
#ifdef __APPLE__
__asm__(".text\n.globl _rt_gc\n.p2align 2\n_rt_gc:\n"
        "  stp x29, x30, [sp, #-96]!\n  mov x29, sp\n"
        "  stp x19, x20, [sp, #16]\n  stp x21, x22, [sp, #32]\n  stp x23, x24, [sp, #48]\n"
        "  stp x25, x26, [sp, #64]\n  stp x27, x28, [sp, #80]\n"
        "  mov x0, sp\n  bl _rt_gc_from\n"
        "  ldp x29, x30, [sp], #96\n  ret\n");
#endif
#endif

static inline double now_sec(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (double)t.tv_sec + (double)t.tv_nsec * 1e-9;
}
