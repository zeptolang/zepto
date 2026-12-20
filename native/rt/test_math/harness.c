// Hosted test harness for native/rt/math.c: reads the stream that gen.go writes (inputs and Go's
// results as bit patterns, see gen.go), recomputes every result with math.c and compares the bits.
// A result counts as a mismatch unless the bits are equal or both are NaN; NaNs whose sign or
// payload differ are counted separately (informational). Prints a table and MATH OK / MATH FAILED.
#include <stdio.h>
#include <string.h>
#include "../rt.h"

#define NF 20
static const char *names[NF] = {"Sqrt", "Abs", "Floor", "Ceil", "Trunc", "Round", "RoundToEven", "Pow", "Mod",
                                "Exp", "Log", "Sin", "Cos", "Tan", "Atan", "Atan2", "Asin", "Acos", "Log2", "Log10"};
enum { fSqrt, fAbs, fFloor, fCeil, fTrunc, fRound, fRoundToEven, fPow, fMod, fExp, fLog, fSin, fCos, fTan, fAtan,
       fAtan2, fAsin, fAcos, fLog2, fLog10 };

static u64 B(f64 f) { u64 u; memcpy(&u, &f, 8); return u; }
static f64 F(u64 u) { f64 f; memcpy(&f, &u, 8); return f; }
static int isnan_bits(u64 u) { return (u & 0x7ff0000000000000ull) == 0x7ff0000000000000ull && (u & 0x000fffffffffffffull); }

static f64 call(int id, f64 a, f64 b) {
    switch (id) {
    case fSqrt: return math_Sqrt(a);
    case fAbs: return math_Abs(a);
    case fFloor: return math_Floor(a);
    case fCeil: return math_Ceil(a);
    case fTrunc: return math_Trunc(a);
    case fRound: return math_Round(a);
    case fRoundToEven: return math_RoundToEven(a);
    case fPow: return math_Pow(a, b);
    case fMod: return math_Mod(a, b);
    case fExp: return math_Exp(a);
    case fLog: return math_Log(a);
    case fSin: return math_Sin(a);
    case fCos: return math_Cos(a);
    case fTan: return math_Tan(a);
    case fAtan: return math_Atan(a);
    case fAtan2: return math_Atan2(a, b);
    case fAsin: return math_Asin(a);
    case fAcos: return math_Acos(a);
    case fLog2: return math_Log2(a);
    case fLog10: return math_Log10(a);
    }
    return 0;
}

#define CHUNK 65536
#define EXAMPLES 3
static u64 buf[CHUNK * 3];

int main(void) {
    u64 total[NF] = {0}, bad[NF] = {0}, nanbits[NF] = {0}, seen[NF] = {0};
    u64 ex[NF][EXAMPLES][4], nex[NF][EXAMPLES][4];
    int nan_ex[NF] = {0};
    u64 hdr[2];
    while (fread(hdr, 8, 2, stdin) == 2) {
        if (hdr[0] >= NF) {
            fprintf(stderr, "harness: bad stream (function id %llu)\n", (unsigned long long)hdr[0]);
            return 2;
        }
        int id = (int)hdr[0];
        seen[id] = 1;
        u64 left = hdr[1];
        while (left > 0) {
            size_t k = left < CHUNK ? (size_t)left : CHUNK;
            if (fread(buf, 24, k, stdin) != k) {
                fprintf(stderr, "harness: truncated stream in %s\n", names[id]);
                return 2;
            }
            for (size_t i = 0; i < k; i++) {
                u64 a = buf[3 * i], b = buf[3 * i + 1], g = buf[3 * i + 2];
                u64 m = B(call(id, F(a), F(b)));
                total[id]++;
                if (m == g) continue;
                if (isnan_bits(m) && isnan_bits(g)) {
                    if (nan_ex[id] < EXAMPLES) {
                        u64 *e = nex[id][nan_ex[id]++];
                        e[0] = a, e[1] = b, e[2] = g, e[3] = m;
                    }
                    nanbits[id]++;
                    continue;
                }
                if (bad[id] < EXAMPLES) {
                    u64 *e = ex[id][bad[id]];
                    e[0] = a, e[1] = b, e[2] = g, e[3] = m;
                }
                bad[id]++;
            }
            left -= k;
        }
    }
    int ok = 1;
    printf("%-12s %10s %11s %16s\n", "function", "inputs", "mismatches", "NaN bits differ");
    for (int id = 0; id < NF; id++) {
        printf("%-12s %10llu %11llu %16llu\n", names[id], (unsigned long long)total[id], (unsigned long long)bad[id],
               (unsigned long long)nanbits[id]);
        if (!seen[id] || total[id] == 0 || bad[id] != 0) ok = 0;
    }
    for (int id = 0; id < NF; id++) {
        for (u64 i = 0; i < bad[id] && i < EXAMPLES; i++) {
            u64 *e = ex[id][i];
            printf("  %s(%a [%016llx], %a [%016llx]): go %a [%016llx], c %a [%016llx]\n", names[id], F(e[0]),
                   (unsigned long long)e[0], F(e[1]), (unsigned long long)e[1], F(e[2]), (unsigned long long)e[2],
                   F(e[3]), (unsigned long long)e[3]);
        }
        for (int i = 0; i < nan_ex[id]; i++) {
            u64 *e = nex[id][i];
            printf("  NaN bits %s([%016llx], [%016llx]): go [%016llx], c [%016llx]\n", names[id],
                   (unsigned long long)e[0], (unsigned long long)e[1], (unsigned long long)e[2],
                   (unsigned long long)e[3]);
        }
    }
    puts(ok ? "MATH OK" : "MATH FAILED");
    return ok ? 0 : 1;
}
