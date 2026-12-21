// System calls without libc. The same code serves Linux and macOS: rt_os picks the numbers and the way
// errors come back. Every wrapper returns a negative errno on failure, as Linux does.
// The runtime writes the numbers of Linux arm64; what depends on the processor is in sys_arm64.h and
// sys_x86.h, which define the same names.
#ifndef ZEPTO_SYS_H
#define ZEPTO_SYS_H
#include "rt.h"

extern i64 rt_os;

// A function written in assembly in the text of a C file.
#ifdef __APPLE__
#define ASM_NAME(s) "_" s
#define ASM_FN(s) ".globl _" s "\n.private_extern _" s "\n.p2align 4\n_" s ":\n"
#else
#define ASM_NAME(s) s
#define ASM_FN(s) ".globl " s "\n.hidden " s "\n.type " s ",%function\n" s ":\n"
#endif

#ifdef __x86_64__
#include "sys_x86.h"
#else
#include "sys_arm64.h"
#endif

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
