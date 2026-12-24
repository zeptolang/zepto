// What depends on the processor: x86-64. See sys.h; sys_arm64.h has the same names for ARM64.
#ifndef ZEPTO_SYS_X86_H
#define ZEPTO_SYS_X86_H
#include "rt.h"

// --- system calls ---

// The runtime writes the numbers of Linux arm64; here they become those of x86-64. The arguments are
// the same for all of these. A number that is missing answers ENOSYS: native/x86/abi.sh compares the list
// with the headers of Linux and with the calls in native/rt.
#define SYS_X86_LIST(X) \
    X(20, 291, epoll_create1) X(21, 233, epoll_ctl) X(22, 281, epoll_pwait) X(25, 72, fcntl) X(29, 16, ioctl) X(32, 73, flock) \
    X(34, 258, mkdirat) X(35, 263, unlinkat) X(37, 265, linkat) X(38, 264, renameat) X(46, 77, ftruncate) X(47, 285, fallocate) X(53, 268, fchmodat) X(56, 257, openat) \
    X(57, 3, close) X(59, 293, pipe2) X(61, 217, getdents64) X(62, 8, lseek) X(63, 0, read) X(64, 1, write) X(65, 19, readv) \
    X(66, 20, writev) X(67, 17, pread64) X(68, 18, pwrite64) X(73, 271, ppoll) X(74, 289, signalfd4) X(78, 267, readlinkat) X(79, 262, newfstatat) \
    X(80, 5, fstat) X(82, 74, fsync) X(83, 75, fdatasync) X(93, 60, exit) X(94, 231, exit_group) X(101, 35, nanosleep) \
    X(103, 38, setitimer) X(113, 228, clock_gettime) X(129, 62, kill) X(132, 131, sigaltstack) X(134, 13, rt_sigaction) X(135, 14, rt_sigprocmask) \
    X(139, 15, rt_sigreturn) X(163, 97, getrlimit) X(164, 160, setrlimit) X(167, 157, prctl) X(172, 39, getpid) X(174, 102, getuid) X(198, 41, socket) X(199, 53, socketpair) X(200, 49, bind) X(201, 50, listen) \
    X(203, 42, connect) X(204, 51, getsockname) X(205, 52, getpeername) X(206, 44, sendto) X(207, 45, recvfrom) X(208, 54, setsockopt) \
    X(209, 55, getsockopt) X(210, 48, shutdown) X(211, 46, sendmsg) X(212, 47, recvmsg) X(215, 11, munmap) X(216, 25, mremap) X(220, 56, clone) X(221, 59, execve) X(222, 9, mmap) X(226, 10, mprotect) X(233, 28, madvise) \
    X(242, 288, accept4) X(260, 61, wait4) X(261, 302, prlimit64) X(276, 316, renameat2) X(278, 318, getrandom)

static inline __attribute__((always_inline)) i64 sys_x86_number(i64 arm64) {
    switch (arm64) {
#define X(arm, x86, name) case arm: return x86;
        SYS_X86_LIST(X)
#undef X
    }
    return -1;
}

// The number goes in rax, the fourth argument in r10; the kernel overwrites rcx and r11.
static inline i64 sys_linux(i64 n, i64 a, i64 b, i64 c, i64 d, i64 e, i64 f) {
    i64 rax = sys_x86_number(n);
    register i64 r10 __asm__("r10") = d;
    register i64 r8 __asm__("r8") = e;
    register i64 r9 __asm__("r9") = f;
    __asm__ volatile("syscall" : "+a"(rax) : "D"(a), "S"(b), "d"(c), "r"(r10), "r"(r8), "r"(r9) : "rcx", "r11", "memory", "cc");
    return rax;
}

// macOS: the number has the class of Unix calls (2 << 24), the carry flag says that rax is an errno, and a
// second result comes in rdx.
static inline i64 sys_darwin6(i64 n, i64 a, i64 b, i64 c, i64 d, i64 e, i64 f, i64 *second) {
    i64 rax = n | 0x2000000, rdx = c;
    register i64 r10 __asm__("r10") = d;
    register i64 r8 __asm__("r8") = e;
    register i64 r9 __asm__("r9") = f;
    __asm__ volatile("syscall\n\tjnc 1f\n\tnegq %%rax\n1:" : "+a"(rax), "+d"(rdx), "+r"(r10), "+r"(r8), "+r"(r9) : "D"(a), "S"(b) : "rcx", "r11", "memory", "cc");
    *second = rdx;
    return rax;
}

static inline i64 sys_darwin(i64 n, i64 a, i64 b, i64 c, i64 d, i64 e, i64 f) {
    i64 second;
    return sys_darwin6(n, a, b, c, d, e, f, &second);
}

// A call of macOS that gives two results: the first is returned, the second stored.
static inline i64 sys_darwin_pair(i64 n, i64 a, i64 b, i64 c, i64 *second) { return sys_darwin6(n, a, b, c, 0, 0, 0, second); }

// --- layouts of Linux ---

enum { STAT_MODE_LINUX = 24 }; // the offset of st_mode in struct stat
typedef struct __attribute__((packed)) EpollEvent { // 12 bytes
    u32 events;
    u64 data;
} EpollEvent;

// --- places of calls: the table of lines counts code in units of CODE_UNIT bytes ---

enum { CODE_UNIT = 1 };

// --- the registers of code that a signal has interrupted; uc is its ucontext_t ---

// Linux: uc_mcontext at 40 is r8..r15, rdi, rsi, rbp, rbx, rdx, rax, rcx, rsp, rip. macOS: uc_mcontext points to
// 16 bytes about the fault, then rax, rbx, rcx, rdx, rdi, rsi, rbp, rsp, r8..r15, rip.
static inline u64 *cpu_regs(u8 *uc) { return rt_os == 0 ? (u64 *)(uc + 40) : (u64 *)(*(u8 **)(uc + 48) + 16); }
static inline u64 cpu_fp(u8 *uc) { return cpu_regs(uc)[rt_os == 0 ? 10 : 6]; }
static inline u64 cpu_sp(u8 *uc) { return cpu_regs(uc)[rt_os == 0 ? 15 : 7]; }
static inline u64 cpu_pc(u8 *uc) { return cpu_regs(uc)[16]; }
// A function stopped in its first "push %rbp" has no frame record yet: its return address, else 0.
static inline u64 cpu_lr(u8 *uc) { return *(u8 *)cpu_pc(uc) == 0x55 ? *(u64 *)cpu_sp(uc) : 0; }
static inline void cpu_set_call2(u8 *uc, u64 pc, u64 sp, u64 a0, u64 a1) {
    u64 *r = cpu_regs(uc);
    r[rt_os == 0 ? 8 : 4] = a0;
    r[rt_os == 0 ? 9 : 5] = a1;
    r[rt_os == 0 ? 15 : 7] = sp;
    r[16] = pc;
}

// The address of a function, unknown to the compiler: it must not make an initialized array of addresses.
#ifdef __APPLE__
#define CPU_ADDR(var, f) __asm__("leaq _" #f "(%%rip), %0" : "=r"(var))
#else
#define CPU_ADDR(var, f) __asm__("leaq " #f "(%%rip), %0" : "=r"(var))
#endif

// --- functions in assembly; core.c and gc.c put them into their text ---

// core.c: i64 rt_try_enter(TryFrame *f), void rt_unwind(TryFrame *f, Str *msg),
// void rt_call_on(void *stack_top, void (*f)(void)): runs f on another stack, f does not return.
// TryFrame (as large as on ARM64, so that programs need not know the processor): prev, the rsp after the
// return, rbx, rbp, r12..r15, the return address.
#define CPU_TRY_ASM \
    ".text\n" ASM_FN("rt_try_enter") \
    "  leaq " ASM_NAME("rt_try_top") "(%rip), %rcx\n  movq (%rcx), %rax\n  movq %rax, (%rdi)\n" \
    "  leaq 8(%rsp), %rax\n  movq %rax, 8(%rdi)\n" \
    "  movq %rbx, 16(%rdi)\n  movq %rbp, 24(%rdi)\n  movq %r12, 32(%rdi)\n  movq %r13, 40(%rdi)\n  movq %r14, 48(%rdi)\n  movq %r15, 56(%rdi)\n" \
    "  movq (%rsp), %rax\n  movq %rax, 64(%rdi)\n" \
    "  movq %rdi, (%rcx)\n  xorl %eax, %eax\n  ret\n" \
    ASM_FN("rt_unwind") \
    "  movq 16(%rdi), %rbx\n  movq 24(%rdi), %rbp\n  movq 32(%rdi), %r12\n  movq 40(%rdi), %r13\n  movq 48(%rdi), %r14\n  movq 56(%rdi), %r15\n" \
    "  movq 8(%rdi), %rsp\n  movq %rsi, %rax\n  jmpq *64(%rdi)\n" \
    ASM_FN("rt_call_on") \
    "  movq %rdi, %rsp\n  xorl %ebp, %ebp\n  pushq $0\n  jmpq *%rsi\n" /* as if called from address 0 */

// core.c: void rt_coro_switch(void **save_sp, void *to_sp), void rt_coro_entry(void).
// System V AMD64 callee-saved registers: rbx, rbp, r12..r15 (SSE registers are caller-saved).
#define CPU_CORO_ASM \
    ".text\n" ASM_FN("rt_coro_switch") \
    "  pushq %rbp\n  pushq %rbx\n  pushq %r12\n  pushq %r13\n  pushq %r14\n  pushq %r15\n" \
    "  movq %rsp, (%rdi)\n  movq %rsi, %rsp\n" \
    "  popq %r15\n  popq %r14\n  popq %r13\n  popq %r12\n  popq %rbx\n  popq %rbp\n  ret\n" \
    ASM_FN("rt_coro_entry") \
    "  movq %r13, %rdi\n  xorl %ebp, %ebp\n  jmpq *%r12\n"

static inline void *cpu_coro_prep(u8 *hi, void (*entry)(void *), void *arg, u64 tramp) {
    u64 *f = (u64 *)(hi - 64);
    for (int i = 0; i < 8; i++) f[i] = 0;
    f[2] = (u64)arg;   // r13
    f[3] = (u64)entry; // r12
    f[6] = tramp;      // return address popped by rt_coro_switch's ret -> rt_coro_entry
    return f;          // f[7] = 0 at hi - 8 acts as caller return address 0 (rsp % 16 == 8 on entry)
}

// core.c: returns from handlers: rt_sigreturn on Linux; on macOS the kernel calls the trampoline with
// (handler, style, sig, info, uc, token), and sigreturn(uc, style, token) goes back.
#define CPU_SIGNAL_ASM \
    ".text\n" \
    ASM_NAME("linux_restorer") ":\n  movl $15, %eax\n  syscall\n  ud2\n" \
    ASM_NAME("darwin_tramp") ":\n  andq $-16, %rsp\n  movl %esi, %r12d\n  movq %r8, %r13\n  movq %r9, %r14\n" \
    "  movq %rdi, %rax\n  movl %edx, %edi\n  movq %rcx, %rsi\n  movq %r8, %rdx\n" \
    "  callq *%rax\n  movq %r13, %rdi\n  movl %r12d, %esi\n  movq %r14, %rdx\n  movl $0x20000b8, %eax\n  syscall\n  ud2\n"

// gc.c: void rt_gc(void) stores the callee-saved registers and calls rt_gc_from with their place.
// (No register of SSE outlives a call, so a pointer in one is on the stack already.)
// The 0 only aligns the stack, but it is read like the rest: what an older call left there kept a dead block of 40 MB alive.
#define CPU_GC_ASM \
    ".text\n" ASM_FN("rt_gc") \
    "  pushq %rbp\n  movq %rsp, %rbp\n  pushq %rbx\n  pushq %r12\n  pushq %r13\n  pushq %r14\n  pushq %r15\n  pushq $0\n" \
    "  movq %rsp, %rdi\n  callq " ASM_NAME("rt_gc_from") "\n" \
    "  addq $8, %rsp\n  popq %r15\n  popq %r14\n  popq %r13\n  popq %r12\n  popq %rbx\n  popq %rbp\n  ret\n" \
    ASM_FN("rt_clean_below") \
    "  xorl %eax, %eax\n  movq $-64, %rcx\n1:\n  movq %rax, (%rsp,%rcx,8)\n  incq %rcx\n  jnz 1b\n  ret\n"

#endif
