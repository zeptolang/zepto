// The functions of native/rt/x86.c against the instructions of ARM64: the same inputs on both processors, a hash of
// all results. Run by parts.sh: the same file built for arm64 (the instructions) and for x86-64 (x86.c).
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef uint64_t u64;
double fma(double, double, double), floor(double), ceil(double), trunc(double), round(double), roundeven(double);
#ifdef __aarch64__
#define F(name, ins) static double z_##name(double x) { double r; __asm__(ins " %d0, %d1" : "=w"(r) : "w"(x)); return r; }
F(floor, "frintm") F(ceil, "frintp") F(trunc, "frintz") F(round, "frinta") F(roundeven, "frintn")
static double z_fma(double a, double b, double c) { double r; __asm__("fmadd %d0, %d1, %d2, %d3" : "=w"(r) : "w"(a), "w"(b), "w"(c)); return r; }
#else
#define F(name, ins) static double z_##name(double x) { double (*volatile f)(double) = name; return f(x); }
F(floor, ) F(ceil, ) F(trunc, ) F(round, ) F(roundeven, )
static double z_fma(double a, double b, double c) { double (*volatile f)(double, double, double) = fma; return f(a, b, c); }
#endif
static u64 s;
static u64 next(void) { s ^= s << 13, s ^= s >> 7, s ^= s << 17; return s * 0x2545F4914F6CDD1Dull; }
static double d(u64 u) { double f; memcpy(&f, &u, 8); return f; }
static u64 b(double f) { u64 u; memcpy(&u, &f, 8); return f != f ? 0x7ff8000000000000ull : u; } // every nan is the same
static u64 special[] = {0, 1ull << 63, 1, 0x000fffffffffffff, 0x0010000000000000, 0x3ff0000000000000, 0xbff0000000000000, 0x7fefffffffffffff,
    0xffefffffffffffff, 0x7ff0000000000000, 0xfff0000000000000, 0x7ff8000000000001, 0x3fe0000000000000, 0x3fdfffffffffffff, 0x3ff8000000000000,
    0x4330000000000000, 0x4330000000000001, 0x4320000000000001, 0x432fffffffffffff, 0xc004000000000000, 0x3ca0000000000000, 0x0020000000000001};
static u64 any(void) {
    u64 r = next();
    switch (r >> 60) {
    case 0: case 1: return special[next() % (sizeof special / 8)];
    case 2: case 3: return next(); // any bits
    case 4: case 5: return (next() & 0x800fffffffffffffull) | (u64)(1 + next() % 120) << 52; // tiny
    case 6: return (next() & 0x800fffffffffffffull) | (u64)(1990 + next() % 57) << 52; // huge
    case 7: return (next() & 0xfff0000000000000ull) | (next() & 3) | (next() & 3) << 50; // few bits
    default: return (next() & 0x800fffffffffffffull) | (u64)(1023 - 60 + next() % 121) << 52;
    }
}
int main(int argc, char **argv) {
    u64 n = argc > 1 ? strtoull(argv[1], 0, 10) : 1000000, h = 0xcbf29ce484222325ull;
    s = argc > 2 ? strtoull(argv[2], 0, 10) : 1;
    FILE *dump = argc > 3 ? fopen(argv[3], "wb") : 0;
    for (u64 i = 0; i < n; i++) {
        u64 x = any(), y = any(), z = any();
        if (next() % 4 == 0) z = b(-(d(x) * d(y))) ^ (next() & 3); // cancellation
        if (next() % 8 == 0) z = b(d(x) * d(y) * 4503599627370496.0) ^ (next() & 1);
        u64 r[6] = {b(z_fma(d(x), d(y), d(z))), b(z_floor(d(x))), b(z_ceil(d(x))), b(z_trunc(d(x))), b(z_round(d(x))), b(z_roundeven(d(x)))};
        for (int k = 0; k < 6; k++) h = (h ^ r[k]) * 0x100000001b3ull, h ^= h >> 29;
        if (dump) fwrite((u64[]){x, y, z}, 8, 3, dump), fwrite(r, 8, 6, dump);
    }
    if (dump) fclose(dump);
    printf("%llu inputs, hash %016llx\n", (unsigned long long)n, (unsigned long long)h);
}
