// `zc run` and `zc test` on macOS start the program that they have just made in their own process, without a file. macOS looks at each
// new file before its first start, 140 to 260 ms; code that a program makes in memory, as Java, Node and browsers do, needs no
// file. The compiler alone has this function: it takes the place of make_executable when zc is built with ZEPTO_STARTS=1
// (compiler/ir/main.zepto).
//
// The image is the Mach-O file that `zc build` writes, only not signed (compiler/native/macho.zepto): the code goes into memory that is
// first written and then read and run, never both; the writable segments lie at their distance behind it, the addresses in the data are corrected as
// dyld does it, and then the program starts as dyld would start it, on the stack that the system gave, with a runtime of its own.
//
// Not MAP_JIT: there a process made by fork (ZEPTO_WORKERS) sometimes could not run a page of the code (SIGBUS, permission fault), in 11 of 300
// starts of a service with four processes; with mprotect in none of 400 (macOS 27.2, handoff/build-time.md).
#include "rt.h"
#include "sys.h"
#include "start.h"

#ifndef __x86_64__
extern i64 rt_argc;
void make_executable(Str *path);
extern char **rt_argv, **rt_envp;
extern void *rt_system_stack; // core.c
extern u8 *rt_stack_lo, *rt_stack_hi;
extern u64 *rt_system_calls; // {dlopen, dlsym, sys_icache_invalidate}, bound by dyld ($sys in macho.zepto)
void rt_call_on(void *stack_top, void (*f)(void));
void flushOut(void);
void rt_gc_leave(void); // gc.c

typedef void (*Entry)(i64 argc, char **argv, char **envp, char **apple);
typedef struct Segment {
    u64 at, size, off, bytes;
    u32 prot;
} Segment;
enum { SEGMENT = 0x19, FIXUPS = 0x80000034, MAIN = 0x80000028, MAX_SEGMENTS = 8, MAX_ENV = 4096 };

// What the program needs from here after its start; the data of the compiler stays where it is.
static struct {
    Entry entry;
    i64 argc;
    char **argv, **envp;
    u8 *m, *data; // the program; its writable segments as they were at the start
    int n;
    Segment seg[MAX_SEGMENTS];
    char *env[MAX_ENV], var[128];
    Again again;
} next;

static u32 get32(const u8 *p) { return *(const u32 *)p; }
static u64 get64(const u8 *p) { return *(const u64 *)p; }
static u32 get16(const u8 *p) { return *(const u16 *)p; }

static const u64 BASE = 0x100000000;

static void begin(void) { // on the stack of the system
    char **apple = rt_envp;
    while (*apple) apple++;
    next.entry(next.argc, next.argv, next.envp, apple + 1);
    sys_exit(2); // it does not come back
}

static void leave(void) { // nothing of the compiler's heap is needed any more
    rt_gc_leave();
    sys_munmap(rt_stack_lo, (u64)(rt_stack_hi - rt_stack_lo));
    begin();
}

static void usual_signals(void) { // as after an execve: until the program has set its own
    for (i64 sig = 10; sig < 15; sig++) {
        if (sig == 12 || sig == 13) continue;
        u64 act[3] = {0, 0, 0};
        sys_darwin(46, sig, (i64)act, 0, 0, 0, 0); // SIGBUS, SIGSEGV, SIGALRM
    }
}

static void begin_again(void) {
    const u8 *from = next.data;
    for (int i = 0; i < next.n; i++)
        if (next.seg[i].prot == 3) { // new pages, so what was zero is zero again
            u8 *p = next.m + next.seg[i].at;
            if (sys_darwin(197, (i64)p, (i64)next.seg[i].size, 3, 0x1012, -1, 0) != (i64)p) sys_exit(2);
            memcpy(p, from, next.seg[i].bytes);
            from += next.seg[i].bytes;
        }
    begin();
}

// The program (test_rt.c, after a test that did not end) wants to begin again, with these variables, as by an execve of its file; var is
// one of them that lies in its data. What its heap and its stack had it has given back or loses with this process.
__attribute__((used)) static _Noreturn void again(char **envp, const char *var) {
    i64 n = 0;
    for (; envp[n] && n < MAX_ENV - 1; n++) next.env[n] = envp[n] == var ? next.var : envp[n];
    next.env[n] = 0;
    for (n = 0; var[n] && n < (i64)sizeof next.var - 1; n++) next.var[n] = var[n];
    next.var[n] = 0;
    next.envp = next.env;
    usual_signals();
    rt_call_on(rt_system_stack, begin_again);
    __builtin_unreachable();
}

// This system gives no memory for code, as in a sandbox that forbids it: the command begins again and takes a file. The arguments are
// `zc run|test PATH ... --self ZEPTO -- ARGS`; `--` is number from.
static void by_file(i64 from, i64 error) {
    flushOut();
    i64 n = 0, k = 0;
    while (rt_envp[n]) n++;
    char **a = sys_mmap((u64)(rt_argc + 4 + n + 2) * 8), **env = a ? a + rt_argc + 4 : 0;
    if (a) {
        char *zepto = rt_argv[from - 1];
        a[k++] = zepto, a[k++] = rt_argv[1], a[k++] = rt_argv[2];
        for (i64 i = from + 1; i < rt_argc; i++) a[k++] = rt_argv[i];
        static char file[] = "ZEPTO_FILE=1";
        env[0] = file;
        for (i64 i = 0; i < n; i++) env[i + 1] = rt_envp[i];
        sys_darwin(59, (i64)zepto, (i64)a, (i64)env, 0, 0, 0); // execve
    }
    failf("this system gives no memory for the code of a program (error %d)", error);
}

// The text is "\0start N\0" and the image; the arguments of the program are those of the compiler from the Nth on, which stands for its name.
void start_or_make_executable(Str *s) {
    static const char mark[8] = "\0start ";
    if (s->len < 16 || memcmp(s->p, mark, 7) || !rt_system_calls) {
        make_executable(s);
        return;
    }
    const u8 *f = s->p + 7;
    i64 from = 0;
    for (; *f; f++) from = from * 10 + (*f - '0');
    f++;
    Segment *seg = next.seg;
    int n = 0;
    u64 entry = 0, fix = 0, top = 0;
    const u8 *c = f + 32;
    for (u32 i = get32(f + 16); i > 0; i--, c += get32(c + 4)) {
        u32 kind = get32(c);
        if (kind == MAIN) entry = get64(c + 8);
        if (kind == FIXUPS) fix = get32(c + 8);
        if (kind != SEGMENT || get32(c + 56) == 0 || get32(c + 56) == 1) continue; // __PAGEZERO, __LINKEDIT
        if (n == MAX_SEGMENTS) failc("internal error: too many segments");
        seg[n].at = get64(c + 24) - BASE, seg[n].size = get64(c + 32), seg[n].off = get64(c + 40), seg[n].bytes = get64(c + 48), seg[n].prot = get32(c + 56);
        top = seg[n].at + seg[n].size;
        n++;
    }
    // A sandbox that forbids code made while running (dynamic-code-generation) refuses MAP_JIT but not mprotect: ask with a page of MAP_JIT and
    // obey the answer.
    i64 r = sys_darwin(197, 0, 0x4000, 7, 0x1802, -1, 0); // MAP_PRIVATE | MAP_ANON | MAP_JIT
    if (r < 0 && r > -4096) by_file(from, -r);
    sys_darwin(73, r, 0x4000, 0, 0, 0, 0); // munmap
    r = sys_darwin(197, 0, (i64)top, 3, 0x1002, -1, 0); // MAP_PRIVATE | MAP_ANON
    if (r < 0 && r > -4096) by_file(from, -r);
    u8 *m = (u8 *)r;
    void (*fresh)(void *, size_t) = (void (*)(void *, size_t))rt_system_calls[2];
    for (int i = 0; i < n; i++) memcpy(m + seg[i].at, f + seg[i].off, seg[i].bytes);
    for (int i = 0; i < n; i++)
        if (seg[i].prot == 5) { // from here on read and run, never written again
            if ((r = sys_darwin(74, (i64)(m + seg[i].at), (i64)seg[i].size, 5, 0, 0, 0)) < 0) by_file(from, -r); // mprotect
            fresh(m + seg[i].at, seg[i].bytes);
        }
    // Chained fixups, DYLD_CHAINED_PTR_64: chained_fixups in macho.zepto. The only names that a program imports are dlopen and dlsym.
    const u8 *all = f + fix, *image = all + get32(all + 4);
    for (u32 i = 0; i < get32(image); i++) {
        u32 off = get32(image + 4 + 4 * i);
        if (!off) continue;
        const u8 *starts = image + off;
        u32 page = get16(starts + 4);
        u64 at = get64(starts + 8);
        for (u32 k = 0; k < get16(starts + 20); k++) {
            u32 first = get16(starts + 22 + 2 * k);
            if (first == 0xffff) continue;
            for (u8 *p = m + at + (u64)k * page + first;;) {
                u64 v = *(u64 *)p, step = v >> 51 & 4095;
                *(u64 *)p = v >> 63 ? rt_system_calls[v & 1] : (v & 0xfffffffff) - BASE + (u64)m;
                if (!step) break;
                p += step * 4;
            }
        }
    }
    // A copy of the data for `again`: only a program of tests can ask for it.
    u64 bytes = 0;
    for (int i = 0; i < n; i++)
        if (seg[i].prot == 3) bytes += seg[i].bytes;
    if (!memcmp(rt_argv[1], "test", 5) && (next.data = sys_mmap(bytes))) {
        u8 *to = next.data;
        for (int i = 0; i < n; i++)
            if (seg[i].prot == 3) memcpy(to, m + seg[i].at, seg[i].bytes), to += seg[i].bytes;
        memcpy(next.again.mark, AGAIN_MARK, sizeof next.again.mark);
        CPU_ADDR(next.again.begin, again);
        rt_argv[from] = (char *)&next.again; // the name of the program
    }
    flushOut();
    usual_signals();
    next.entry = (Entry)(m + entry), next.argc = rt_argc - from, next.argv = rt_argv + from, next.envp = rt_envp;
    next.m = m, next.n = n;
    rt_call_on(rt_system_stack, leave);
}
#else
void make_executable(Str *path);
void start_or_make_executable(Str *s) { make_executable(s); }
#endif
