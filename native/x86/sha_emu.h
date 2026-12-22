// The three SHA-256 instructions of x86-64 in software, as Intel's manual defines them, for the tests of password.c on
// a processor without them (Rosetta has none). In front of password.c (clang -include), for the Mac:
//   -DSHA_MODEL   the intrinsics become the functions below: the C code, at the speed of plain code
//   without it    the instructions are compiled as always; the processor refuses each one (SIGILL), and the handler
//                 does its work on the saved registers: the machine code itself, but thousands of times slower
// Either way cpuid answers what emu_leaf says, at first a processor with SHA. The last line tells who did the work.
#pragma once
#include <immintrin.h>
#include <signal.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ucontext.h>
#include <unistd.h>

typedef union {
    uint32_t w[4]; // the lowest lane first
    __m128i v;
} EmuX;

static uint32_t emu_ror(uint32_t x, int n) { return x >> n | x << (32 - n); }

// Two rounds. cdgh is the first operand (and the result), abef the second, wk the lower half of xmm0.
static EmuX emu_rnds2(EmuX cdgh, EmuX abef, EmuX wk) {
    uint32_t a = abef.w[3], b = abef.w[2], e = abef.w[1], f = abef.w[0], c = cdgh.w[3], d = cdgh.w[2], g = cdgh.w[1], h = cdgh.w[0];
    for (int i = 0; i < 2; i++) {
        uint32_t t = ((e & f) ^ (~e & g)) + (emu_ror(e, 6) ^ emu_ror(e, 11) ^ emu_ror(e, 25)) + wk.w[i] + h;
        uint32_t u = t + ((a & b) ^ (a & c) ^ (b & c)) + (emu_ror(a, 2) ^ emu_ror(a, 13) ^ emu_ror(a, 22));
        h = g, g = f, f = e, e = t + d, d = c, c = b, b = a, a = u;
    }
    return (EmuX){{f, e, b, a}};
}

static EmuX emu_msg1(EmuX x, EmuX y) {
    uint32_t w[5] = {x.w[0], x.w[1], x.w[2], x.w[3], y.w[0]};
    for (int i = 0; i < 4; i++) x.w[i] = w[i] + (emu_ror(w[i + 1], 7) ^ emu_ror(w[i + 1], 18) ^ w[i + 1] >> 3);
    return x;
}

static EmuX emu_msg2(EmuX x, EmuX y) {
    uint32_t w[6] = {y.w[2], y.w[3]};
    for (int i = 0; i < 4; i++) w[i + 2] = x.w[i] + (emu_ror(w[i], 17) ^ emu_ror(w[i], 19) ^ w[i] >> 10);
    return (EmuX){{w[2], w[3], w[4], w[5]}};
}

static uint32_t emu_leaf[8][4] = {[0] = {7}, [1] = {0, 0, 1 << 9}, [7] = {0, 1 << 29}}; // eax, ebx, ecx, edx
static void emu_cpuid(uint32_t leaf, uint32_t *r) { memcpy(r, emu_leaf[leaf & 7], 16); }
#define CPUID(leaf, r) emu_cpuid(leaf, r)

#ifdef SHA_MODEL
#define _mm_sha256rnds2_epu32(a, b, k) (emu_rnds2((EmuX){.v = a}, (EmuX){.v = b}, (EmuX){.v = k}).v)
#define _mm_sha256msg1_epu32(a, b) (emu_msg1((EmuX){.v = a}, (EmuX){.v = b}).v)
#define _mm_sha256msg2_epu32(a, b) (emu_msg2((EmuX){.v = a}, (EmuX){.v = b}).v)
__attribute__((destructor)) static void emu_report(void) { fprintf(stderr, "   (the SHA instructions: C functions in their place)\n"); }
#else
static volatile long emu_count[3];

static void emu_stop(const char *what, const uint8_t *p) {
    fprintf(stderr, "sha_emu: %s at %p: %02x %02x %02x %02x %02x %02x\n", what, (const void *)p, p[0], p[1], p[2], p[3], p[4], p[5]);
    _exit(4);
}

// [REX] 0f 38 cb|cc|cd modrm [sib] [displacement]
static void emu_handler(int sig, siginfo_t *si, void *ctx) {
    (void)sig, (void)si;
    _STRUCT_MCONTEXT64 *m = (_STRUCT_MCONTEXT64 *)((ucontext_t *)ctx)->uc_mcontext;
    __typeof__(m->__ss) *g = &m->__ss;
    uint64_t gpr[16] = {g->__rax, g->__rcx, g->__rdx, g->__rbx, g->__rsp, g->__rbp, g->__rsi, g->__rdi, g->__r8, g->__r9, g->__r10, g->__r11, g->__r12, g->__r13, g->__r14, g->__r15};
    uint8_t *xmm = (uint8_t *)&m->__fs.__fpu_xmm0; // 16 registers of 16 bytes, one after the other
    const uint8_t *at = (const uint8_t *)g->__rip, *p = at;
    int rex = (*p & 0xf0) == 0x40 ? *p++ : 0;
    if (p[0] != 0x0f || p[1] != 0x38 || p[2] < 0xcb || p[2] > 0xcd) emu_stop("not a SHA-256 instruction", at);
    int op = p[2] - 0xcb, mod = p[3] >> 6, reg = (p[3] >> 3 & 7) | (rex & 4) << 1, rm = p[3] & 7;
    p += 4;
    EmuX x, y, k;
    if (mod == 3) {
        memcpy(&y, xmm + 16 * (rm | (rex & 1) << 3), 16);
    } else {
        uint64_t a = 0;
        bool rip = false;
        if (rm == 4) {
            int sib = *p++, base = sib & 7, index = (sib >> 3 & 7) | (rex & 2) << 2;
            if (index != 4) a += gpr[index] << (sib >> 6);
            if (base == 5 && mod == 0) a += (uint64_t)(int64_t) * (const int32_t *)p, p += 4;
            else a += gpr[base | (rex & 1) << 3];
        } else if (rm == 5 && mod == 0) rip = true;
        else a = gpr[rm | (rex & 1) << 3];
        if (mod == 1) a += (uint64_t)(int64_t) * (const int8_t *)p, p++;
        if (mod == 2 || rip) a += (uint64_t)(int64_t) * (const int32_t *)p, p += 4;
        if (rip) a += (uint64_t)p;
        if (a & 15) emu_stop("an operand in memory that is not at a multiple of 16", at); // a real processor stops here
        memcpy(&y, (const void *)a, 16);
    }
    memcpy(&x, xmm + 16 * reg, 16), memcpy(&k, xmm, 16);
    x = op == 0 ? emu_rnds2(x, y, k) : op == 1 ? emu_msg1(x, y) : emu_msg2(x, y);
    memcpy(xmm + 16 * reg, &x, 16);
    g->__rip = (uint64_t)p;
    emu_count[op]++;
}

__attribute__((constructor)) static void emu_start(void) {
    struct sigaction s = {.sa_sigaction = emu_handler, .sa_flags = SA_SIGINFO};
    sigaction(SIGILL, &s, 0);
    alarm(300); // Rosetta loses the flags of a comparison at an instruction that it refuses: a loop could go on for ever
}

__attribute__((destructor)) static void emu_report(void) {
    if (emu_count[0] + emu_count[1] + emu_count[2] == 0) fprintf(stderr, "   (the SHA instructions, if any: by the processor)\n");
    else fprintf(stderr, "   (the SHA instructions: refused by the processor, %ld rnds2, %ld msg1, %ld msg2 done by the test)\n", emu_count[0], emu_count[1], emu_count[2]);
}
#endif
