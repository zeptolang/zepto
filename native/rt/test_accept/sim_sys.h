// Takes the place of sys.h when the runtime is built for sim.c: every system call goes to a simulated Linux.
#ifndef ZEPTO_SYS_H
#define ZEPTO_SYS_H
#include "rt.h"
extern i64 rt_os;
i64 sim_call(i64 n, i64 a, i64 b, i64 c, i64 d, i64 e, i64 f);
_Noreturn void sim_exit(i64 code);
static inline i64 sys_linux(i64 n, i64 a, i64 b, i64 c, i64 d, i64 e, i64 f) { return sim_call(n, a, b, c, d, e, f); }
static inline i64 sys_darwin(i64 n, i64 a, i64 b, i64 c, i64 d, i64 e, i64 f) { (void)n, (void)a, (void)b, (void)c, (void)d, (void)e, (void)f; __builtin_trap(); }
static inline i64 sys_darwin_pair(i64 n, i64 a, i64 b, i64 c, i64 *second) { (void)n, (void)a, (void)b, (void)c, (void)second; __builtin_trap(); }
static inline i64 sys_call(i64 l, i64 m, i64 a, i64 b, i64 c, i64 d, i64 e, i64 f) { (void)m; return sim_call(l, a, b, c, d, e, f); }
static inline i64 sys_write(i64 fd, const u8 *p, i64 n) { return sim_call(64, fd, (i64)p, n, 0, 0, 0); }
static inline i64 sys_read(i64 fd, u8 *p, i64 n) { return sim_call(63, fd, (i64)p, n, 0, 0, 0); }
static inline _Noreturn void sys_exit(i64 code) { sim_exit(code); }
#define STAT_MODE_LINUX 16 // sys_arm64.h
static inline void *sys_mmap(u64 size) { (void)size; __builtin_trap(); }
static inline void sys_munmap(void *p, u64 size) { (void)p, (void)size; __builtin_trap(); }
#endif
