// Simulated Linux syscalls for adv_sim.c (same interface as test_accept/sim_sys.h).
#ifndef ZEPTO_SYS_H
#define ZEPTO_SYS_H
#include "rt.h"

i64 sim_call(i64 n, i64 a, i64 b, i64 c, i64 d, i64 e, i64 f);
extern i64 rt_os;

static inline i64 sys_call(i64 l, i64 d, i64 a, i64 b, i64 c, i64 x, i64 y, i64 z) {
    (void)d;
    return sim_call(l, a, b, c, x, y, z);
}
static inline i64 sys_linux(i64 n, i64 a, i64 b, i64 c, i64 d, i64 e, i64 f) { return sim_call(n, a, b, c, d, e, f); }
static inline i64 sys_darwin(i64 n, i64 a, i64 b, i64 c, i64 d, i64 e, i64 f) { (void)n, (void)a, (void)b, (void)c, (void)d, (void)e, (void)f; return -38; }
static inline i64 sys_read(i64 fd, void *p, i64 n) { return sim_call(63, fd, (i64)p, n, 0, 0, 0); }
static inline i64 sys_write(i64 fd, const void *p, i64 n) { return sim_call(64, fd, (i64)p, n, 0, 0, 0); }
static inline _Noreturn void sys_exit(i64 c) { sim_call(94, c, 0, 0, 0, 0, 0); __builtin_unreachable(); }
#endif
