// Stand-ins for the parts of the runtime that need Linux object files (core.c), so that map.c, gc.c and the
// files they call run inside an ordinary program, on a Mac too. With -DPLAIN_ALLOC every block comes
// from calloc and none is freed: for the address sanitizer, which then sees the end of every block.
#include <setjmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <time.h>

#include "../map.h"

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
List *map_values(Map *m, i64 esz);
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
Str *showInt(i64 v);

#ifdef __APPLE__
i64 rt_os = 1;
#else
i64 rt_os = 0;
#endif

// --- the stack that runs (core.c sets the bounds in a program): in_frame and in_stack of escape.h ask for it ---
extern u8 *rt_stack_lo, *rt_stack_hi; // weak in escape.c
static inline void host_stack(void *top) { rt_stack_hi = (u8 *)top + 4096, rt_stack_lo = rt_stack_hi - (8 << 20); }

// --- errors: the message goes to caught, and back to the last try ---
static jmp_buf try_buf;
static char caught[4096];
static int trying;
_Noreturn void fail(Str *s) {
    snprintf(caught, sizeof caught, "%.*s", (int)s->len, (const char *)s->p);
    if (!trying) {
        fprintf(stderr, "runtime error: %s\n", caught);
        abort();
    }
    longjmp(try_buf, 1);
}
// TRY(x) runs x and is true if it failed; the message is in caught.
#define TRY(x) (trying = 1, setjmp(try_buf) == 0 ? ((void)(x), trying = 0, 0) : (trying = 0, 1))

_Noreturn void failc(const char *m) { fail(str_c(m)); }
_Noreturn void overflow(void) { failc("integer overflow"); }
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
            memcpy(b + n, s->p, (size_t)s->len), n += (size_t)s->len;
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

// --- memory ---
#ifdef PLAIN_ALLOC
bool rt_arena_on; // strings.c switches it off for a text that stays; there are no requests here
static u64 host_scan, host_atomic; // bytes asked for
static u64 host_most = ~0ull; // a larger block: "out of memory"
static i64 host_fail; // so many blocks from now, one is refused: "out of memory" too; 0: none is
void *rt_alloc(u64 size, int kind) {
    bool no = host_fail && --host_fail == 0;
    if (size > host_most || no) host_most = ~0ull, host_fail = 0, failc("out of memory"); // the message has room
    if (kind) host_atomic += size;
    else host_scan += size;
    return calloc(1, size ? size : 1);
}
u64 rt_gives(u64 size) { return size < 128 ? size : (size + 63) & ~63ull; }
void rt_free_block(void *p, u64 size) { (void)size, free(p); }
#include "no_gc.h"
bool rt_plenty(u64 bytes) { (void)bytes; return true; } // for the sort of list.c
void rt_gc(void) {}
static void host_init(void *top) { host_stack(top); }
#else
i64 rt_now(void) { return 0; } // the collector measures its pauses with it
// the limit for memory (limit.h): none here
u64 rt_limit = (u64)1 << 60, rt_limit_one = (u64)1 << 60, rt_limit_grow = (u64)1 << 60;
bool rt_in_route = false;
void rt_limit_init(void) {}
bool rt_limit_look(void) { return false; }
Str *rt_limit_text(void) { return str_c("none"); }
Str *rt_size_text(u64 bytes) { return rt_sprintf("%d bytes", (i64)bytes); }
void rt_gc(void);
void rt_gc_init(u8 *globals, u8 *globals_end, u8 *rtdata, u8 *rtdata_end, void *top);
u64 host_roots[64]; // what a test keeps alive beside its stack
static void host_init(void *top) { host_stack(top), rt_gc_init((u8 *)host_roots, (u8 *)(host_roots + 64), 0, 0, top); }
#if defined(__APPLE__) && defined(__x86_64__) // build.sh OUT test.c ../map.c -arch x86_64
__asm__(".text\n.globl _rt_gc\n.p2align 4\n_rt_gc:\n"
        "  pushq %rbp\n  movq %rsp, %rbp\n  pushq %rbx\n  pushq %r12\n  pushq %r13\n  pushq %r14\n  pushq %r15\n  subq $8, %rsp\n"
        "  movq %rsp, %rdi\n  callq _rt_gc_from\n"
        "  addq $8, %rsp\n  popq %r15\n  popq %r14\n  popq %r13\n  popq %r12\n  popq %rbx\n  popq %rbp\n  ret\n");
#elif defined(__APPLE__)
__asm__(".text\n.globl _rt_gc\n.p2align 2\n_rt_gc:\n"
        "  stp x29, x30, [sp, #-96]!\n  mov x29, sp\n"
        "  stp x19, x20, [sp, #16]\n  stp x21, x22, [sp, #32]\n  stp x23, x24, [sp, #48]\n"
        "  stp x25, x26, [sp, #64]\n  stp x27, x28, [sp, #80]\n"
        "  mov x0, sp\n  bl _rt_gc_from\n"
        "  ldp x29, x30, [sp], #96\n  ret\n");
#endif
#endif

static inline double now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (double)t.tv_sec + (double)t.tv_nsec * 1e-9;
}
static inline double cpu(void) {
    struct rusage u;
    getrusage(RUSAGE_SELF, &u);
    return (double)(u.ru_utime.tv_sec + u.ru_stime.tv_sec) + (double)(u.ru_utime.tv_usec + u.ru_stime.tv_usec) * 1e-6;
}
