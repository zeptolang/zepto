// What depends on the processor: ARM64. See sys.h; sys_x86.h has the same names for x86-64.
#ifndef ZEPTO_SYS_ARM64_H
#define ZEPTO_SYS_ARM64_H
#include "rt.h"

// --- system calls ---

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

// A call of macOS that gives two results: the first is returned, the second stored.
static inline i64 sys_darwin_pair(i64 n, i64 a, i64 b, i64 c, i64 *second) {
    register i64 x16 __asm__("x16") = n;
    register i64 x0 __asm__("x0") = a;
    register i64 x1 __asm__("x1") = b;
    register i64 x2 __asm__("x2") = c;
    __asm__ volatile("svc #0x80" : "+r"(x0), "+r"(x1) : "r"(x16), "r"(x2) : "memory", "cc");
    *second = x1;
    return x0;
}

// --- layouts of Linux ---

enum { STAT_MODE_LINUX = 16 }; // the offset of st_mode in struct stat
typedef struct EpollEvent {
    u32 events;
    u64 data;
} EpollEvent;

// --- places of calls: the table of lines counts code in units of CODE_UNIT bytes ---

enum { CODE_UNIT = 4 };

// --- the registers of code that a signal has interrupted; uc is its ucontext_t ---

static inline u64 *cpu_regs(u8 *uc) { return rt_os == 0 ? (u64 *)(uc + 184) : (u64 *)(*(u8 **)(uc + 48) + 16); } // x0..x30, sp, pc
static inline u64 cpu_fp(u8 *uc) { return cpu_regs(uc)[29]; }
static inline u64 cpu_sp(u8 *uc) { return cpu_regs(uc)[31]; }
static inline u64 cpu_pc(u8 *uc) { return cpu_regs(uc)[32]; }
// A function stopped in "stp x29, x30, [sp, #-n]!" has no frame record yet: its return address, else 0.
static inline u64 cpu_lr(u8 *uc) {
    u32 w = *(u32 *)cpu_pc(uc);
    return (w & 0xFFC07FFF) == 0xA9807BFD ? cpu_regs(uc)[30] : 0;
}
static inline void cpu_set_call2(u8 *uc, u64 pc, u64 sp, u64 a0, u64 a1) {
    u64 *r = cpu_regs(uc);
    r[0] = a0, r[1] = a1, r[31] = sp, r[32] = pc;
}

// The address of a function, unknown to the compiler: it must not make an initialized array of addresses.
#ifdef __APPLE__
#define CPU_ADDR(var, f) __asm__("adrp %0, _" #f "@PAGE\n\tadd %0, %0, _" #f "@PAGEOFF" : "=r"(var))
#define ARM_ADDR(reg, sym) "  adrp " reg ", _" sym "@PAGE\n  add " reg ", " reg ", _" sym "@PAGEOFF\n"
#else
#define CPU_ADDR(var, f) __asm__("adr %0, " #f : "=r"(var))
#define ARM_ADDR(reg, sym) "  adrp " reg ", " sym "\n  add " reg ", " reg ", :lo12:" sym "\n"
#endif

// --- functions in assembly; core.c and gc.c put them into their text ---

// mc-threads: with -DTHREAD_REG x28 is the state of the thread; no switch of stacks and no unwinding may change it.
#ifdef THREAD_REG
#define LOAD_X27_X28(from) "  ldr x27, " from "\n"
#else
#define LOAD_X27_X28(from) "  ldp x27, x28, " from "\n"
#endif

// core.c: i64 rt_try_enter(TryFrame *f), void rt_unwind(TryFrame *f, Str *msg),
// void rt_call_on(void *stack_top, void (*f)(void)): runs f on another stack, f does not return.
// TryFrame: prev, sp, x19..x30, d8..d15.
#define CPU_TRY_ASM \
    ".text\n" ASM_FN("rt_try_enter") \
    ARM_ADDR("x9", "rt_try_top") \
    "  ldr x10, [x9]\n  str x10, [x0]\n  mov x10, sp\n  str x10, [x0, #8]\n" \
    "  stp x19, x20, [x0, #16]\n  stp x21, x22, [x0, #32]\n  stp x23, x24, [x0, #48]\n" \
    "  stp x25, x26, [x0, #64]\n  stp x27, x28, [x0, #80]\n  stp x29, x30, [x0, #96]\n" \
    "  stp d8, d9, [x0, #112]\n  stp d10, d11, [x0, #128]\n  stp d12, d13, [x0, #144]\n  stp d14, d15, [x0, #160]\n" \
    "  str x0, [x9]\n  mov x0, #0\n  ret\n" \
    ASM_FN("rt_unwind") \
    "  ldp x19, x20, [x0, #16]\n  ldp x21, x22, [x0, #32]\n  ldp x23, x24, [x0, #48]\n" \
    "  ldp x25, x26, [x0, #64]\n" LOAD_X27_X28("[x0, #80]") "  ldp x29, x30, [x0, #96]\n" \
    "  ldp d8, d9, [x0, #112]\n  ldp d10, d11, [x0, #128]\n  ldp d12, d13, [x0, #144]\n  ldp d14, d15, [x0, #160]\n" \
    "  ldr x10, [x0, #8]\n  mov sp, x10\n  mov x0, x1\n  ret\n" \
    ASM_FN("rt_call_on") \
    "  mov sp, x0\n  mov x29, #0\n  mov x30, #0\n  br x1\n"

// core.c: void rt_coro_switch(void **save_sp, void *to_sp), void rt_coro_entry(void).
#define CPU_CORO_ASM \
    ".text\n" ASM_FN("rt_coro_switch") \
    "  sub sp, sp, #160\n" \
    "  stp x19, x20, [sp, #0]\n  stp x21, x22, [sp, #16]\n  stp x23, x24, [sp, #32]\n  stp x25, x26, [sp, #48]\n" \
    "  stp x27, x28, [sp, #64]\n  stp x29, x30, [sp, #80]\n" \
    "  stp d8, d9, [sp, #96]\n  stp d10, d11, [sp, #112]\n  stp d12, d13, [sp, #128]\n  stp d14, d15, [sp, #144]\n" \
    "  mov x9, sp\n  str x9, [x0]\n  mov sp, x1\n" \
    "  ldp x19, x20, [sp, #0]\n  ldp x21, x22, [sp, #16]\n  ldp x23, x24, [sp, #32]\n  ldp x25, x26, [sp, #48]\n" \
    LOAD_X27_X28("[sp, #64]") "  ldp x29, x30, [sp, #80]\n" \
    "  ldp d8, d9, [sp, #96]\n  ldp d10, d11, [sp, #112]\n  ldp d12, d13, [sp, #128]\n  ldp d14, d15, [sp, #144]\n" \
    "  add sp, sp, #160\n  ret\n" \
    ASM_FN("rt_coro_entry") \
    "  mov x0, x20\n  mov x29, #0\n  mov x30, #0\n  br x19\n"

static inline void *cpu_coro_prep(u8 *hi, void (*entry)(void *), void *arg, u64 tramp) {
    u64 *f = (u64 *)(hi - 160);
    for (int i = 0; i < 20; i++) f[i] = 0;
    f[0] = (u64)entry; // x19
    f[1] = (u64)arg;   // x20
    f[11] = tramp;     // x30
    return f;
}

// (mc-threads: x28 is the state of the thread; macOS starts a handler without it, so it is taken from the saved registers.)
// core.c: returns from handlers: rt_sigreturn on Linux; on macOS the kernel calls the trampoline with
// (handler, style, sig, info, uc, token), and sigreturn(uc, style, token) goes back.
#define CPU_SIGNAL_ASM \
    ".text\n.p2align 2\n" \
    ASM_NAME("linux_restorer") ":\n  mov x8, #139\n  svc #0\n  brk #1\n" \
    ".p2align 2\n" \
    ASM_NAME("darwin_tramp") ":\n  ldr x28, [x4, #48]\n  ldr x28, [x28, #240]\n  mov x19, x1\n  mov x20, x4\n  mov x21, x5\n  mov x9, x0\n  mov x0, x2\n  mov x1, x3\n  mov x2, x4\n" \
    "  blr x9\n  mov x0, x20\n  mov x1, x19\n  mov x2, x21\n  mov x16, #184\n  svc #0x80\n  brk #1\n"

// gc.c: void rt_gc(void) stores the callee-saved registers and calls rt_gc_from with their place.
#define CPU_GC_ASM \
    ".text\n" ASM_FN("rt_gc") \
    "  stp x29, x30, [sp, #-96]!\n  mov x29, sp\n" \
    "  stp x19, x20, [sp, #16]\n  stp x21, x22, [sp, #32]\n  stp x23, x24, [sp, #48]\n" \
    "  stp x25, x26, [sp, #64]\n  stp x27, x28, [sp, #80]\n" \
    "  mov x0, sp\n  bl " ASM_NAME("rt_gc_from") "\n" \
    "  ldp x29, x30, [sp], #96\n  ret\n"

#endif
