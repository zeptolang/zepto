// Compiled, not run (abi.sh): what sys_arm64.h, sys_x86.h and the runtime say about Linux against Linux's own headers.
#define ZEPTO_RT_VISIBLE
#include <asm/unistd.h>
#include <linux/eventpoll.h>
#include <linux/fcntl.h>
#include <linux/mman.h>
#include <linux/time.h>
#include <asm/signal.h>
#include <asm/siginfo.h>
#include <asm/sigcontext.h>
#include <asm/stat.h>
#include <asm/ucontext.h>
#include <asm/errno.h>
#include "../rt/sys.h"
#ifndef KERNEL_SIGACTION
#define KERNEL_SIGACTION __kernel_sigaction // as the headers of the NDK call it; else -DKERNEL_SIGACTION=sigaction
#endif
#define SAME(a, b) _Static_assert((a) == (b), #a " is not " #b)

#ifdef __x86_64__
#define X(arm, x86, name) SAME(x86, __NR_##name);
SYS_X86_LIST(X)
enum { REGS = 40, RDI = 8, RSI = 9, RBP = 10, RSP = 15, RIP = 16 }; // as cpu_regs, cpu_fp, cpu_sp, cpu_pc and cpu_set_call2 say
SAME(__builtin_offsetof(struct ucontext, uc_mcontext), REGS);
SAME(__builtin_offsetof(struct sigcontext, rdi), 8 * RDI);
SAME(__builtin_offsetof(struct sigcontext, rsi), 8 * RSI);
SAME(__builtin_offsetof(struct sigcontext, rbp), 8 * RBP);
SAME(__builtin_offsetof(struct sigcontext, rsp), 8 * RSP);
SAME(__builtin_offsetof(struct sigcontext, rip), 8 * RIP);
#else
#undef __x86_64__
#define __NR_newfstatat __NR3264_fstatat
#define __NR_fstat __NR3264_fstat
#define X(arm, x86, name) SAME(arm, __NR_##name);
#include "list.h" // SYS_X86_LIST, cut out of sys_x86.h
SYS_X86_LIST(X)
SAME(__builtin_offsetof(struct ucontext, uc_mcontext) + __builtin_offsetof(struct sigcontext, regs), 184);
SAME(__builtin_offsetof(struct sigcontext, sp) - __builtin_offsetof(struct sigcontext, regs), 31 * 8);
SAME(__builtin_offsetof(struct sigcontext, pc) - __builtin_offsetof(struct sigcontext, regs), 32 * 8);
#endif
SAME(sizeof(EpollEvent), sizeof(struct epoll_event));
SAME(__builtin_offsetof(EpollEvent, data), __builtin_offsetof(struct epoll_event, data));
SAME(__builtin_offsetof(struct stat, st_mode), STAT_MODE_LINUX);
_Static_assert(sizeof(struct stat) <= 256, "stat");
SAME(__builtin_offsetof(siginfo_t, si_addr), 16);
SAME(__builtin_offsetof(struct sigaltstack, ss_sp), 0); // core.c: ss_sp, ss_flags, ss_size
SAME(__builtin_offsetof(struct sigaltstack, ss_flags), 8);
SAME(__builtin_offsetof(struct sigaltstack, ss_size), 16);
SAME(__builtin_offsetof(struct KERNEL_SIGACTION, sa_flags), 8); // core.c: handler, flags, restorer, mask
SAME(__builtin_offsetof(struct KERNEL_SIGACTION, sa_restorer), 16);
SAME(__builtin_offsetof(struct KERNEL_SIGACTION, sa_mask), 24);
SAME(sizeof(struct KERNEL_SIGACTION), 32);
SAME(SA_SIGINFO | SA_ONSTACK | SA_RESTORER, 4 | 0x08000000 | 0x04000000);
SAME(SIGSEGV, 11); SAME(SIGBUS, 7); SAME(SIGXFSZ, 25); SAME(SIGKILL, 9); SAME(SIGTERM, 15); SAME(SIGINT, 2);
SAME(MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, 0x4022); // sys.h
SAME(AT_FDCWD, -100); SAME(AT_SYMLINK_NOFOLLOW, 0x100); SAME(AT_REMOVEDIR, 0x200);
SAME(O_CREAT, 0x40); SAME(O_TRUNC, 0x200); SAME(O_APPEND, 0x400); SAME(O_CLOEXEC, 0x80000); SAME(O_NONBLOCK, 0x800);
SAME(EPOLL_CTL_ADD, 1); SAME(EPOLL_CTL_DEL, 2); SAME(EPOLL_CTL_MOD, 3);
SAME(EAGAIN, 11); SAME(EINTR, 4); SAME(EINVAL, 22); SAME(ENOTDIR, 20); SAME(ENOENT, 2);
