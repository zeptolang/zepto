// What the runtime does with registers, frames and signals, asked directly (core.sh). One argument: the case.
#define ZEPTO_RT_VISIBLE
#include "../rt/rt.h"
#include "../rt/sys.h"
typedef struct { void (*main)(void); void (*init)(void); u8 *globals, *globals_end, *rtdata, *rtdata_end; i64 os; u8 *text, *lines; void *calls; } ProgInfo;
typedef struct TryFrame { struct TryFrame *prev; u64 w[21]; } TryFrame; // 176 bytes on both processors
_Noreturn void rt_start(i64 argc, char **argv, char **envp, ProgInfo *info);
void rt_gc(void);
void rt_out_int(i64 v);
void rt_out_str(Str *s);
extern u64 rt_stack_limit;
_Noreturn void rt_stack_overflow(void);
extern char **rt_argv;
__attribute__((returns_twice)) Str *rt_try_enter(TryFrame *f);
static void say(const char *s) { rt_out_str(str_c(s)); }
static u64 bss[64];

// --- frames: a -> b -> leaf, first to write down the return addresses, then with an error in leaf ---
static struct { u64 n; u32 e[4 * 4]; char s[64]; } table;
static u64 at[3];
#define deep __attribute__((noinline, optnone))
deep void leaf(int real) { at[0] = (u64)__builtin_return_address(0); if (real) failc("from leaf"); }
deep void b(int real) { at[1] = (u64)__builtin_return_address(0); leaf(real); __asm__(""); }
deep void a(int real) { at[2] = (u64)__builtin_return_address(0); b(real); __asm__(""); }
static int real_;
deep void trace_main(void) { a(real_); __asm__(""); }
static u8 *text;

// --- registers ---
static u64 regs_try(void) {
    static TryFrame f;
    u64 bad = 0;
#ifdef __x86_64__
    __asm__ volatile(
        "pushq %%rbp\n pushq %%rbx\n movq $0x11, %%rbx\n movq $0x12, %%rbp\n movq $0x13, %%r12\n movq $0x14, %%r13\n movq $0x15, %%r14\n movq $0x16, %%r15\n"
        "movq %%rsp, 8(%[keep])\n movq %[keep], (%[keep])\n subq $8, %%rsp\n andq $-16, %%rsp\n pushq %[keep]\n pushq %[keep]\n"
        "callq " ASM_NAME("rt_try_enter") "\n testq %%rax, %%rax\n jnz 1f\n"
        "movq $0, %%rbx\n movq $0, %%rbp\n movq $0, %%r12\n movq $0, %%r13\n movq $0, %%r14\n movq $0, %%r15\n"
        "leaq %[f], %%rdi\n movq $0x99, %%rsi\n subq $1024, %%rsp\n callq " ASM_NAME("rt_unwind") "\n ud2\n"
        "1: xorq $0x99, %%rax\n xorq $0x11, %%rbx\n xorq $0x12, %%rbp\n xorq $0x13, %%r12\n xorq $0x14, %%r13\n xorq $0x15, %%r14\n xorq $0x16, %%r15\n"
        "orq %%rbx, %%rax\n orq %%rbp, %%rax\n orq %%r12, %%rax\n orq %%r13, %%rax\n orq %%r14, %%rax\n orq %%r15, %%rax\n"
        "popq %%rcx\n popq %%rcx\n movq 8(%%rcx), %%rsp\n popq %%rbx\n popq %%rbp\n"
        : "=a"(bad) : "D"(&f), [f] "m"(f), [keep] "c"(bss) : "rsi", "rdx", "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15", "memory", "cc");
#endif
    return bad;
}

// A block that only a callee-saved register points to survives a collection; one that nothing points to does not.
static u64 regs_gc(void) {
    u64 bad = 0;
#ifdef __x86_64__
#define ROUND(reg)                                                                                                                    \
    {                                                                                                                                 \
        u64 was = ~(u64)({ u64 *p = rt_alloc(48, ATOMIC); p[0] = 0x1234; p; }), got;                                                  \
        __asm__ volatile("movq %[was], %%" reg "\n notq %%" reg "\n pushq %%rbp\n movq %%rsp, %%rbp\n andq $-16, %%rsp\n callq " ASM_NAME("rt_gc") \
                         "\n movq %%rbp, %%rsp\n popq %%rbp\n movq %%" reg ", %%rax\n xorl %%" reg "d, %%" reg "d\n"                  \
                         : "=a"(got) : [was] "D"(was) : reg, "rcx", "rdx", "rsi", "r8", "r9", "r10", "r11", "memory", "cc");          \
        for (int i = 0; i < 1000; i++) ((u64 *)rt_alloc(48, ATOMIC))[0] = 7; /* would take its place */                               \
        bad |= ((u64 *)got)[0] != 0x1234;                                                                                             \
    }
    ROUND("r12") ROUND("r13") ROUND("r14") ROUND("r15")
#endif
    return bad;
}

static void deep_c(u64 n) {
    volatile u8 block[4000];
    block[n % 4000] = 1;
    if ((u64)__builtin_frame_address(0) < rt_stack_limit) rt_stack_overflow();
    deep_c(n + 1);
    block[0] = 2;
}

static void guard_c(u64 n) { // no check: runs into the guard, as the runtime's own recursion can
    volatile u8 block[4000];
    block[n % 4000] = 1;
    guard_c(n + 1);
    block[0] = 2;
}

static void program(void) {
    const char *c = rt_argv[1];
    if (c[0] == 't') real_ = 1, trace_main();
    if (c[0] == 'r') {
        say(regs_try() ? "registers after an error: WRONG\n" : "registers after an error: ok\n");
        say(regs_gc() ? "registers in a collection: WRONG\n" : "registers in a collection: ok\n");
    }
    if (c[0] == 's') say("before\n"), *(volatile int *)8 = 1;
    if (c[0] == 'o') say("before\n"), deep_c(0);
    if (c[0] == 'g') say("before\n"), guard_c(0);
}
static void init(void) {}

#ifdef __APPLE__
extern char from[] __asm__("segment$start$__DATA"), to[] __asm__("segment$end$__DATA");
#else
extern char __data_start[], _end[];
#define from __data_start
#define to _end
#endif

int main(int argc, char **argv, char **envp) {
    static ProgInfo info;
    trace_main();
    text = (u8 *)((at[0] < at[1] ? at[0] < at[2] ? at[0] : at[2] : at[1] < at[2] ? at[1] : at[2]) & ~(u64)15);
    info.main = program, info.init = init, info.globals = (u8 *)bss, info.globals_end = (u8 *)(bss + 64);
    info.rtdata = (u8 *)from, info.rtdata_end = (u8 *)to;
#ifdef __APPLE__
    info.os = 1;
#endif
    for (int i = 0; i < 3; i++) { // sorted by address
        u64 u = (at[i] - (u64)text) / CODE_UNIT;
        int k = (int)table.n++;
        for (; k > 0 && table.e[4 * (k - 1)] > u; k--) for (int j = 0; j < 4; j++) table.e[4 * k + j] = table.e[4 * (k - 1) + j];
        table.e[4 * k] = (u32)u, table.e[4 * k + 1] = 10 + (u32)i, table.e[4 * k + 2] = 0, table.e[4 * k + 3] = 8; // place, line, file, function
    }
    __builtin_memcpy(&table.e[4 * table.n], "x.zepto\0some_fn", 16); // the texts follow the entries
    info.text = text, info.lines = (u8 *)&table;
    rt_start(argc, argv, envp, &info);
}
