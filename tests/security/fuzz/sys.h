// Takes the place of native/rt/sys.h in the fuzzers (build.sh): every system call goes to sim_call in host.c,
// which plays a Linux with a network of its own.
#ifndef ZEPTO_SYS_H
#define ZEPTO_SYS_H
#include "rt.h"
extern i64 rt_os;
#ifdef __APPLE__
#define ASM_NAME(s) "_" s
#define ASM_FN(s) ".globl _" s "\n.private_extern _" s "\n.p2align 4\n_" s ":\n"
#else
#define ASM_NAME(s) s
#define ASM_FN(s) ".globl " s "\n.hidden " s "\n.type " s ",%function\n" s ":\n"
#endif
#define sys_linux real_linux
#define sys_darwin real_darwin
#define sys_darwin_pair real_darwin_pair
#include "sys_arm64.h" // the assembly and the layouts
#undef sys_linux
#undef sys_darwin
#undef sys_darwin_pair
i64 sim_call(i64 n, i64 a, i64 b, i64 c, i64 d, i64 e, i64 f);
_Noreturn void sim_exit(i64 code);
void *sim_mmap(u64 size);
void sim_munmap(void *p, u64 size);
static inline i64 sys_linux(i64 n, i64 a, i64 b, i64 c, i64 d, i64 e, i64 f) { return sim_call(n, a, b, c, d, e, f); }
static inline i64 sys_darwin(i64 n, i64 a, i64 b, i64 c, i64 d, i64 e, i64 f) { (void)n, (void)a, (void)b, (void)c, (void)d, (void)e, (void)f; __builtin_trap(); }
static inline i64 sys_darwin_pair(i64 n, i64 a, i64 b, i64 c, i64 *second) { (void)n, (void)a, (void)b, (void)c, (void)second; __builtin_trap(); }
static inline i64 sys_call(i64 l, i64 m, i64 a, i64 b, i64 c, i64 d, i64 e, i64 f) { (void)m; return sim_call(l, a, b, c, d, e, f); }
static inline i64 sys_write(i64 fd, const u8 *p, i64 n) { return sim_call(64, fd, (i64)p, n, 0, 0, 0); }
static inline i64 sys_read(i64 fd, u8 *p, i64 n) { return sim_call(63, fd, (i64)p, n, 0, 0, 0); }
static inline _Noreturn void sys_exit(i64 code) { sim_exit(code); }
static inline void *sys_mmap(u64 size) { return sim_mmap(size); }
static inline void sys_munmap(void *p, u64 size) { sim_munmap(p, size); }
#endif
