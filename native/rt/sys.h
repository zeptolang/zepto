// System calls without libc. One blob of arm64 code serves Linux and macOS: rt_os picks the numbers
// and the way errors come back. Every wrapper returns a negative errno on failure, as Linux does.
#ifndef ZEPTO_SYS_H
#define ZEPTO_SYS_H
#include "rt.h"

extern i64 rt_os;

static inline i64 sys_linux(i64 n, i64 a, i64 b, i64 c, i64 d, i64 e, i64 f) {
    register i64 x8 __asm__("x8") = n;
    register i64 x0 __asm__("x0") = a;
    register i64 x1 __asm__("x1") = b;
    register i64 x2 __asm__("x2") = c;
    register i64 x3 __asm__("x3") = d;
    register i64 x4 __asm__("x4") = e;
    register i64 x5 __asm__("x5") = f;
    __asm__ volatile("svc #0" : "+r"(x0) : "r"(x8), "r"(x1), "r"(x2), "r"(x3), "r"(x4), "r"(x5) : "memory", "cc");
    return x0;
}

// macOS: the number goes in x16, and the carry flag says that x0 is an errno.
static inline i64 sys_darwin(i64 n, i64 a, i64 b, i64 c, i64 d, i64 e, i64 f) {
    register i64 x16 __asm__("x16") = n;
    register i64 x0 __asm__("x0") = a;
    register i64 x1 __asm__("x1") = b;
    register i64 x2 __asm__("x2") = c;
    register i64 x3 __asm__("x3") = d;
    register i64 x4 __asm__("x4") = e;
    register i64 x5 __asm__("x5") = f;
    __asm__ volatile("svc #0x80\n\tcsneg x0, x0, x0, cc" : "+r"(x0), "+r"(x1) : "r"(x16), "r"(x2), "r"(x3), "r"(x4), "r"(x5) : "memory", "cc");
    return x0;
}

static inline i64 sys_call(i64 linux_n, i64 darwin_n, i64 a, i64 b, i64 c, i64 d, i64 e, i64 f) {
    return rt_os == 0 ? sys_linux(linux_n, a, b, c, d, e, f) : sys_darwin(darwin_n, a, b, c, d, e, f);
}

static inline i64 sys_write(i64 fd, const u8 *p, i64 n) { return sys_call(64, 4, fd, (i64)p, n, 0, 0, 0); }
static inline i64 sys_read(i64 fd, u8 *p, i64 n) { return sys_call(63, 3, fd, (i64)p, n, 0, 0, 0); }

static inline _Noreturn void sys_exit(i64 code) {
    for (;;) sys_call(94, 1, code, 0, 0, 0, 0, 0);
}

// Anonymous zero pages for reading and writing, or 0. MAP_PRIVATE|MAP_ANONYMOUS(|MAP_NORESERVE on Linux).
static inline void *sys_mmap(u64 size) {
    i64 r = rt_os == 0 ? sys_linux(222, 0, (i64)size, 3, 0x4022, -1, 0) : sys_darwin(197, 0, (i64)size, 3, 0x1002, -1, 0);
    return r < 0 && r > -4096 ? 0 : (void *)r;
}

static inline void sys_munmap(void *p, u64 size) { sys_call(215, 73, (i64)p, (i64)size, 0, 0, 0, 0); }

#endif
