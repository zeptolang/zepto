// The "math" section of rt.h: bit for bit what Go's math package returns on linux/arm64.
//
// Every function follows the machine code that Go 1.27 produces for it on arm64 (go tool objdump of
// a program that calls them), not just the Go source: the Go compiler fuses x*y+z into one
// FMADD/FMSUB whenever the product feeds the add, also across statements (an SSA value), and so do
// we, with __builtin_fma at exactly those places and nowhere else. The file must be compiled with
// -ffp-contract=off so that GCC adds no fusions of its own. Constants are the doubles Go uses,
// written as hex floats (the bit pattern is in the comment).
//
// Which Go code is mirrored:
//   Sqrt, Abs, Floor, Ceil, Trunc, Round, RoundToEven: compiler intrinsics on arm64 (FSQRT, FABS,
//     FRINTM, FRINTP, FRINTZ, FRINTA, FRINTN); the builtins below expand to the same instructions.
//   Exp: the assembly in math/exp_arm64.s.
//   Everything else: the pure Go code of the package math (log, log10, log2, pow, mod, sin, cos,
//     tan, the reduction of large angles, atan, asin, acos, atan2, frexp, ldexp), as compiled.
//
// Freestanding: no libc, no libm, no data relocations (only tables of integers).
#include "rt.h"

// --- constants (bit patterns from the constant pool of a Go 1.27 linux/arm64 binary) ---
#define K_MAXF             0x1.fffffffffffffp+1023 // 0x7fefffffffffffff
#define K_SMALLEST_NORMAL  0x1.0000000000000p-1022 // 0x0010000000000000
#define K_TWO52            0x1.0000000000000p+52   // 0x4330000000000000
#define K_TWO53            0x1.0000000000000p+53   // 0x4340000000000000
#define K_TWO63            0x1.0000000000000p+63   // 0x43e0000000000000
#define K_TWOM52           0x1.0000000000000p-52   // 0x3cb0000000000000
#define K_TWOM53           0x1.0000000000000p-53   // 0x3ca0000000000000
#define K_SQRT2_2          0x1.6a09e667f3bcdp-1    // 0x3fe6a09e667f3bcd  Sqrt2/2
#define K_LN2HI            0x1.62e42fee00000p-1    // 0x3fe62e42fee00000
#define K_LN2LO            0x1.a39ef35793c76p-33   // 0x3dea39ef35793c76
#define K_INV_LN10         0x1.bcb7b1526e50ep-2    // 0x3fdbcb7b1526e50e  1/Ln10
#define K_LOG2E            0x1.71547652b82fep+0    // 0x3ff71547652b82fe  Log2e == 1/Ln2
// log
#define K_L1               0x1.5555555555593p-1    // 0x3fe5555555555593
#define K_L2               0x1.999999997fa04p-2    // 0x3fd999999997fa04
#define K_L3               0x1.2492494229359p-2    // 0x3fd2492494229359
#define K_L4               0x1.c71c51d8e78afp-3    // 0x3fcc71c51d8e78af
#define K_L5               0x1.7466496cb03dep-3    // 0x3fc7466496cb03de
#define K_L6               0x1.39a09d078c69fp-3    // 0x3fc39a09d078c69f
#define K_L7               0x1.2f112df3e5244p-3    // 0x3fc2f112df3e5244
// exp_arm64.s
#define K_EXP_OVERFLOW     0x1.62e42fefa39efp+9    // 0x40862e42fefa39ef
#define K_EXP_UNDERFLOW    -0x1.74910d52d3051p+9   // 0xc0874910d52d3051
#define K_EXP_NEARZERO     0x1.0000000000000p-28   // 0x3e30000000000000
#define K_P1               0x1.5555555555555p-3    // 0x3fc5555555555555
#define K_P2               -0x1.6c16c16bebd93p-9   // 0xbf66c16c16bebd93
#define K_P3               0x1.1566aaf25de2cp-14   // 0x3f11566aaf25de2c
#define K_P4               -0x1.bbd41c5d26bf1p-20  // 0xbebbbd41c5d26bf1
#define K_P5               0x1.6376972bea4d0p-25   // 0x3e66376972bea4d0
// sin, cos, tan and the reduction of large angles
#define K_PI4A             0x1.921fb40000000p-1    // 0x3fe921fb40000000
#define K_PI4B             0x1.4442d00000000p-25   // 0x3e64442d00000000
#define K_PI4C             0x1.8469898cc5170p-49   // 0x3ce8469898cc5170
#define K_FOUR_OVER_PI     0x1.45f306dc9c883p+0    // 0x3ff45f306dc9c883  4/Pi
#define K_REDUCE_THRESHOLD 0x1.0000000000000p+29   // 0x41c0000000000000  1<<29
#define K_TAN_EPS          0x1.6849b86a12b9bp-47   // 0x3d06849b86a12b9b  1e-14
#define K_SIN0             0x1.5d8fd1fd19ccdp-33   // 0x3de5d8fd1fd19ccd
#define K_SIN1             -0x1.ae5e5a9291f5dp-26  // 0xbe5ae5e5a9291f5d
#define K_SIN2             0x1.71de3567d48a1p-19   // 0x3ec71de3567d48a1
#define K_SIN3             -0x1.a01a019bfdf03p-13  // 0xbf2a01a019bfdf03
#define K_SIN4             0x1.111111110f7d0p-7    // 0x3f8111111110f7d0
#define K_SIN5             -0x1.5555555555548p-3   // 0xbfc5555555555548
#define K_COS0             -0x1.8fa49a0861a9bp-37  // 0xbda8fa49a0861a9b
#define K_COS1             0x1.1ee9d7b4e3f05p-29   // 0x3e21ee9d7b4e3f05
#define K_COS2             -0x1.27e4f7eac4bc6p-22  // 0xbe927e4f7eac4bc6
#define K_COS3             0x1.a01a019c844f5p-16   // 0x3efa01a019c844f5
#define K_COS4             -0x1.6c16c16c14f91p-10  // 0xbf56c16c16c14f91
#define K_COS5             0x1.555555555554bp-5    // 0x3fa555555555554b
#define K_TP0              -0x1.992d8d24f3f38p+13  // 0xc0c992d8d24f3f38
#define K_TP1              0x1.199eca5fc9dddp+20   // 0x413199eca5fc9ddd
#define K_TP2              -0x1.11fead3299176p+24  // 0xc1711fead3299176
#define K_TQ1              0x1.ab8a5eeb36572p+13   // 0x40cab8a5eeb36572
#define K_TQ2              -0x1.427bc582abc96p+20  // 0xc13427bc582abc96
#define K_TQ3              0x1.7d98fc2ead8efp+24   // 0x4177d98fc2ead8ef
#define K_TQ4              -0x1.9afe03cbe5a31p+25  // 0xc189afe03cbe5a31
// atan, asin, acos, atan2
#define K_PI               0x1.921fb54442d18p+1    // 0x400921fb54442d18
#define K_PI_2             0x1.921fb54442d18p+0    // 0x3ff921fb54442d18
#define K_PI_4             0x1.921fb54442d18p-1    // 0x3fe921fb54442d18
#define K_PI3_4            0x1.2d97c7f3321d2p+1    // 0x4002d97c7f3321d2  3*Pi/4
#define K_MOREBITS         0x1.1a62633145c07p-54   // 0x3c91a62633145c07
#define K_HALF_MOREBITS    0x1.1a62633145c07p-55   // 0x3c81a62633145c07  0.5*Morebits
#define K_TAN3PIO8         0x1.3504f333f9de6p+1    // 0x4003504f333f9de6
#define K_066              0x1.51eb851eb851fp-1    // 0x3fe51eb851eb851f  0.66
#define K_07               0x1.6666666666666p-1    // 0x3fe6666666666666  0.7
#define K_AP0              -0x1.c007fa1f72594p-1   // 0xbfec007fa1f72594
#define K_AP1              -0x1.028545b6b807ap+4   // 0xc03028545b6b807a
#define K_AP2              -0x1.2c08c36880273p+6   // 0xc052c08c36880273
#define K_AP3              -0x1.eb8bf2d05ba25p+6   // 0xc05eb8bf2d05ba25
#define K_AP4              -0x1.03669fd28ec8ep+6   // 0xc0503669fd28ec8e
#define K_AQ0              0x1.8dbc45b14603cp+4    // 0x4038dbc45b14603c
#define K_AQ1              0x1.4a0dd43b8fa25p+7    // 0x4064a0dd43b8fa25
#define K_AQ2              0x1.b0e18d2e2be3bp+8    // 0x407b0e18d2e2be3b
#define K_AQ3              0x1.e563f13b049eap+8    // 0x407e563f13b049ea
#define K_AQ4              0x1.8519efbbd62ecp+7    // 0x4068519efbbd62ec

#define SIGN_BIT 0x8000000000000000ull
#define GO_NAN   0x7ff8000000000001ull // math.NaN()
#define POS_INF  0x7ff0000000000000ull
#define NEG_INF  0xfff0000000000000ull

static inline u64 bits(f64 f) {
    union { f64 f; u64 u; } v = {.f = f};
    return v.u;
}
static inline f64 fbits(u64 u) {
    union { u64 u; f64 f; } v = {.u = u};
    return v.f;
}
static inline f64 fma_(f64 a, f64 b, f64 c) { return __builtin_fma(a, b, c); } // a*b + c, one rounding
static inline f64 fabs_(f64 x) { return __builtin_fabs(x); }
static inline f64 copysign_(f64 f, f64 sign) { return fbits((bits(f) & ~SIGN_BIT) | (bits(sign) & SIGN_BIT)); }
// Go's shifts: a count of 64 or more gives 0 (C would be undefined; AArch64 would take it mod 64).
static inline u64 shl(u64 x, u64 s) { return s < 64 ? x << s : 0; }
static inline u64 shr(u64 x, u64 s) { return s < 64 ? x >> s : 0; }

// --- intrinsics on arm64 ---
f64 math_Sqrt(f64 x) { return __builtin_sqrt(x); }             // FSQRTD
f64 math_Abs(f64 x) { return __builtin_fabs(x); }              // FABSD
f64 math_Floor(f64 x) { return __builtin_floor(x); }           // FRINTMD
f64 math_Ceil(f64 x) { return __builtin_ceil(x); }             // FRINTPD
f64 math_Trunc(f64 x) { return __builtin_trunc(x); }           // FRINTZD
f64 math_Round(f64 x) { return __builtin_round(x); }           // FRINTAD
f64 math_RoundToEven(f64 x) { return __builtin_roundeven(x); } // FRINTND

// --- frexp and ldexp, after Go's math package (neither is an intrinsic on arm64) ---
static f64 go_frexp(f64 f, i64 *e) {
    if (f == 0) {
        *e = 0;
        return f;
    }
    if (!(fabs_(f) <= K_MAXF)) { // IsInf(f, 0) || IsNaN(f)
        *e = 0;
        return f;
    }
    i64 exp = 0;
    if (fabs_(f) < K_SMALLEST_NORMAL) { // normalize
        f = f * K_TWO52;
        exp = -52;
    }
    u64 x = bits(f);
    exp += (i64)((x >> 52) & 0x7ff) - 1023 + 1;
    x &= ~(0x7ffull << 52);
    x |= (u64)(-1 + 1023) << 52;
    *e = exp;
    return fbits(x);
}

static f64 go_ldexp(f64 frac, i64 exp) {
    if (frac == 0) return frac;
    if (!(fabs_(frac) <= K_MAXF)) return frac; // IsInf(frac, 0) || IsNaN(frac)
    i64 e = 0;
    if (fabs_(frac) < K_SMALLEST_NORMAL) { // normalize
        frac = K_TWO52 * frac;
        e = -52;
    }
    exp += e;
    u64 x = bits(frac);
    exp += (i64)((x >> 52) & 0x7ff) - 1023;
    if (exp < -1075) return fbits(x & SIGN_BIT); // Copysign(0, frac)
    if (exp > 1023) return frac < 0 ? fbits(NEG_INF) : fbits(POS_INF);
    f64 m = 1;
    if (exp < -1022) { // denormal
        exp += 53;
        m = K_TWOM53;
    }
    x &= ~(0x7ffull << 52);
    x |= (u64)(exp + 1023) << 52;
    return m * fbits(x);
}

// --- mod, after Go's math package ---
f64 math_Mod(f64 x, f64 y) {
    if (y == 0 || !(fabs_(x) <= K_MAXF) || y != y) return fbits(GO_NAN);
    y = fabs_(y);
    i64 yexp;
    f64 yfr = go_frexp(y, &yexp);
    f64 r = x;
    if (x < 0) r = -x;
    while (r >= y) {
        i64 rexp;
        f64 rfr = go_frexp(r, &rexp);
        if (rfr < yfr) rexp = rexp - 1;
        r = r - go_ldexp(y, rexp - yexp);
    }
    if (x < 0) r = -r;
    return r;
}

// --- exp_arm64.s (archExp), instruction by instruction ---
f64 math_Exp(f64 x) {
    if (x != x) return x;
    if (x > K_EXP_OVERFLOW) return fbits(POS_INF);
    if (x < K_EXP_UNDERFLOW) return 0;
    f64 one = 1.0;
    if (fabs_(x) < K_EXP_NEARZERO) return x + one;
    f64 kp = fma_(K_LOG2E, x, 0.5);  // FMADD: Log2e*x + 0.5
    f64 km = fma_(K_LOG2E, x, -0.5); // FNMSUB: Log2e*x - 0.5
    f64 kf = x < 0 ? km : kp;        // FCSEL LT
    i64 k = (i64)kf;                 // FCVTZS
    kf = (f64)k;                     // SCVTF
    f64 hi = fma_(-K_LN2HI, kf, x);  // FMSUB: x - Ln2Hi*k
    f64 lo = K_LN2LO * kf;
    f64 r = hi - lo;
    f64 t = r * r;
    f64 c = fma_(K_P5, t, K_P4);
    c = fma_(c, t, K_P3);
    c = fma_(c, t, K_P2);
    c = fma_(c, t, K_P1);
    c = fma_(-c, t, r); // FMSUB: r - t*(...)
    f64 q = (c * r) / (2.0 - c);
    f64 y = one - ((lo - q) - hi);
    // inline Ldexp(y, k) without the checks
    u64 yb = bits(y);
    u64 frac = yb & 0x000fffffffffffffull;
    i64 e = (i64)(yb >> 52) + k;
    f64 m = one;
    if (e < 1) { // denormal
        e += 52;
        m = K_TWOM52;
    }
    return fbits(frac | ((u64)e << 52)) * m;
}

// --- log, after Go's math package ---
static f64 go_log(f64 x) {
    if (!(x <= K_MAXF)) return x; // IsNaN(x) || IsInf(x, 1)
    if (x < 0) return fbits(GO_NAN);
    if (x == 0) return fbits(NEG_INF);
    i64 ki;
    f64 f1 = go_frexp(x, &ki);
    if (f1 < K_SQRT2_2) {
        f1 = f1 + f1;
        ki--;
    }
    f64 f = f1 - 1;
    f64 k = (f64)ki;
    f64 s = f / (2.0 + f);
    f64 s2 = s * s;
    f64 s4 = s2 * s2;
    f64 a = fma_(s4, K_L7, K_L5);
    a = fma_(s4, a, K_L3);
    a = fma_(s4, a, K_L1);
    f64 b = fma_(s4, K_L6, K_L4);
    b = fma_(s4, b, K_L2);
    f64 t2 = b * s4;
    f64 R = fma_(s2, a, t2);   // t1 + t2, t1 = s2*(...) fused
    f64 hf = 0.5 * f;          // hfsq = (0.5*f)*f is fused wherever it is used
    f64 u = fma_(hf, f, R);    // hfsq + R
    u = fma_(s, u, K_LN2LO * k); // s*(hfsq+R) + k*Ln2Lo
    u = fma_(hf, f, -u);       // hfsq - (...)
    u = u - f;
    return fma_(k, K_LN2HI, -u); // k*Ln2Hi - (...)
}

f64 math_Log(f64 x) { return go_log(x); }

// --- log10 and log2, after Go's math package ---
f64 math_Log10(f64 x) { return go_log(x) * K_INV_LN10; }

f64 math_Log2(f64 x) {
    i64 e;
    f64 frac = go_frexp(x, &e);
    if (frac == 0.5) return (f64)(e - 1);
    f64 fe = (f64)e;
    return fma_(K_LOG2E, go_log(frac), fe); // Log(frac)*(1/Ln2) + float64(exp), fused
}

// --- pow, after Go's math package ---
static int is_odd_int(f64 x) {
    if (!(K_TWO53 > fabs_(x))) return 0; // Abs(x) >= 1<<53
    f64 xi = __builtin_trunc(x);
    f64 xf = copysign_(x - xi, x);
    return xf == 0 && ((i64)xi & 1) == 1;
}

static f64 go_pow(f64 x, f64 y) {
    if (y == 0 || x == 1) return 1;
    if (y == 1) return x;
    if (x != x || y != y) return fbits(GO_NAN);
    if (x == 0) {
        if (y < 0) {
            if ((bits(x) >> 63) && is_odd_int(y)) return fbits(NEG_INF);
            return fbits(POS_INF);
        }
        if (y > 0) {
            if ((bits(x) >> 63) && is_odd_int(y)) return x;
            return 0;
        }
    } else if (K_MAXF < fabs_(y)) { // IsInf(y, 0)
        if (x == -1) return 1;
        if ((fabs_(x) < 1) == (K_MAXF < y)) return 0;
        return fbits(POS_INF);
    } else if (K_MAXF < fabs_(x)) { // IsInf(x, 0)
        if (K_MAXF < -x) return go_pow(1 / x, -y); // IsInf(x, -1): Pow(-0, -y)
        if (y < 0) return 0;
        if (y > 0) return fbits(POS_INF);
    } else if (y == 0.5) {
        return __builtin_sqrt(x);
    } else if (y == -0.5) {
        return 1 / __builtin_sqrt(x);
    }

    f64 ay = fabs_(y);
    f64 yi = __builtin_trunc(ay); // Modf(Abs(y))
    f64 yf = copysign_(ay - yi, ay);
    if (yf != 0 && x < 0) return fbits(GO_NAN);
    if (K_TWO63 <= yi) {
        if (x == -1) return 1;
        if ((fabs_(x) < 1) == (y > 0)) return 0;
        return fbits(POS_INF);
    }

    f64 a1 = 1.0;
    i64 ae = 0;
    if (yf != 0) {
        if (yf > 0.5) {
            yf = yf - 1;
            yi = 1 + yi;
        }
        a1 = math_Exp(go_log(x) * yf);
    }

    i64 xe;
    f64 x1 = go_frexp(x, &xe);
    for (i64 i = (i64)yi; i != 0; i >>= 1) {
        if (xe < -(1 << 12) || (1 << 12) < xe) {
            ae += xe;
            break;
        }
        if (i & 1) {
            a1 = x1 * a1;
            ae += xe;
        }
        f64 sq = x1 * x1;
        xe = xe + xe;
        if (sq < 0.5) {
            sq = fma_(x1, x1, sq); // x1 += x1, where x1 is the product x1*x1: Go fuses it
            xe--;
        }
        x1 = sq;
    }

    if (y < 0) {
        a1 = 1 / a1;
        ae = -ae;
    }
    return go_ldexp(a1, ae);
}

f64 math_Pow(f64 x, f64 y) { return go_pow(x, y); }

// --- the reduction of large angles (Payne-Hanek), after Go's math package ---
// 4/pi in binary, 1216 bits (mPi4 in Go).
static const u64 mPi4[20] = {
    0x0000000000000001ull, 0x45f306dc9c882a53ull, 0xf84eafa3ea69bb81ull, 0xb6c52b3278872083ull,
    0xfca2c757bd778ac3ull, 0x6e48dc74849ba5c0ull, 0x0c925dd413a32439ull, 0xfc3bd63962534e7dull,
    0xd1046bea5d768909ull, 0xd338e04d68befc82ull, 0x7323ac7306a673e9ull, 0x3908bf177bf25076ull,
    0x3ff12fffbc0b301full, 0xde5e2316b414da3eull, 0xda6cfd9e4f96136eull, 0x9e8c7ecd3cbfd45aull,
    0xea4f758fd7cbe2f6ull, 0x7a0e73ef14a525d4ull, 0xd7f6bf623f1aba10ull, 0xac06608df8f6d757ull,
};

// Only called with K_REDUCE_THRESHOLD <= x <= MaxFloat64, so the table indices stay below 20.
static f64 trig_reduce(f64 x, u64 *jp) {
    if (x < K_PI_4) {
        *jp = 0;
        return x;
    }
    u64 ix = bits(x);
    i64 exp = (i64)((ix >> 52) & 0x7ff) - 1023 - 52;
    ix &= ~(0x7ffull << 52);
    ix |= 1ull << 52;
    u64 digit = (u64)(exp + 61) / 64, bitshift = (u64)(exp + 61) % 64;
    u64 z0 = shl(mPi4[digit], bitshift) | shr(mPi4[digit + 1], 64 - bitshift);
    u64 z1 = shl(mPi4[digit + 1], bitshift) | shr(mPi4[digit + 2], 64 - bitshift);
    u64 z2 = shl(mPi4[digit + 2], bitshift) | shr(mPi4[digit + 3], 64 - bitshift);
    u64 z2hi = (u64)(((u128)z2 * ix) >> 64);
    u128 p1 = (u128)z1 * ix;
    u64 z1hi = (u64)(p1 >> 64), z1lo = (u64)p1;
    u64 z0lo = z0 * ix;
    u64 lo = z1lo + z2hi;
    u64 c = lo < z1lo;
    u64 hi = z0lo + z1hi + c;
    u64 j = hi >> 61;
    hi = hi << 3 | lo >> 61;
    u64 lz = hi ? (u64)__builtin_clzll(hi) : 64;
    u64 e = (u64)(1023 - (lz + 1));
    hi = shl(hi, lz + 1) | shr(lo, 64 - (lz + 1));
    hi >>= 64 - 52;
    hi |= e << 52;
    f64 z = fbits(hi);
    if (j & 1) {
        j++;
        j &= 7;
        z = z - 1;
    }
    *jp = j;
    return z * K_PI_4;
}

// x >= 0 and finite. Returns z and the octant j (not reduced mod 8 for tan, as in Go).
static f64 trig_arg(f64 x, u64 *jp, int mask) {
    if (x >= K_REDUCE_THRESHOLD) return trig_reduce(x, jp);
    u64 j = (u64)(x * K_FOUR_OVER_PI);
    f64 y = (f64)j;
    if (j & 1) {
        j++;
        y = 1.0 + y;
    }
    if (mask) j &= 7;
    f64 z = fma_(-y, K_PI4A, x); // ((x - y*PI4A) - y*PI4B) - y*PI4C, each step one FMSUB
    z = fma_(-y, K_PI4B, z);
    z = fma_(-y, K_PI4C, z);
    *jp = j;
    return z;
}

static inline f64 sin_poly(f64 z, f64 zz) { // z + z*zz*(...)
    f64 zzz = z * zz;
    f64 p = fma_(zz, K_SIN0, K_SIN1);
    p = fma_(zz, p, K_SIN2);
    p = fma_(zz, p, K_SIN3);
    p = fma_(zz, p, K_SIN4);
    p = fma_(zz, p, K_SIN5);
    return fma_(zzz, p, z);
}

static inline f64 cos_poly(f64 zz) { // 1.0 - 0.5*zz + zz*zz*(...)
    f64 a = fma_(-zz, 0.5, 1.0);
    f64 zz2 = zz * zz;
    f64 p = fma_(zz, K_COS0, K_COS1);
    p = fma_(zz, p, K_COS2);
    p = fma_(zz, p, K_COS3);
    p = fma_(zz, p, K_COS4);
    p = fma_(zz, p, K_COS5);
    return fma_(zz2, p, a);
}

// --- sin and cos, after Go's math package ---
f64 math_Sin(f64 x) {
    if (x == 0 || x != x) return x;
    if (K_MAXF < fabs_(x)) return fbits(GO_NAN);
    int sign = x < 0;
    f64 ax = x;
    if (x < 0) ax = -x;
    u64 j;
    f64 z = trig_arg(ax, &j, 1);
    if (j > 3) {
        sign = !sign;
        j -= 4;
    }
    f64 zz = z * z;
    f64 y = (j == 1 || j == 2) ? cos_poly(zz) : sin_poly(z, zz);
    if (sign) y = -y;
    return y;
}

f64 math_Cos(f64 x) {
    x = fabs_(x);
    if (!(x <= K_MAXF)) return fbits(GO_NAN); // IsNaN(x) || IsInf(x, 0)
    u64 j;
    f64 z = trig_arg(x, &j, 1);
    int sign = 0;
    if (j > 3) {
        j -= 4;
        sign = !sign;
    }
    if (j > 1) sign = !sign;
    f64 zz = z * z;
    f64 y = (j == 1 || j == 2) ? sin_poly(z, zz) : cos_poly(zz);
    if (sign) y = -y;
    return y;
}

// --- tan, after Go's math package ---
f64 math_Tan(f64 x) {
    if (x == 0 || x != x) return x;
    if (K_MAXF < fabs_(x)) return fbits(GO_NAN);
    f64 ax = x;
    if (x < 0) ax = -x;
    u64 j;
    f64 z = trig_arg(ax, &j, 0);
    f64 zz = z * z;
    f64 y;
    if (zz > K_TAN_EPS) {
        f64 num = fma_(zz, K_TP0, K_TP1);
        num = fma_(zz, num, K_TP2);
        num = zz * num;
        f64 den = fma_(z, z, K_TQ1); // zz + _tanQ[1], with zz = z*z fused
        den = fma_(zz, den, K_TQ2);
        den = fma_(zz, den, K_TQ3);
        den = fma_(zz, den, K_TQ4);
        y = fma_(num / den, z, z);
    } else {
        y = z;
    }
    if (j & 2) y = -1.0 / y;
    if (x < 0) y = -y;
    return y;
}

// --- atan, after Go's math package ---
static f64 xatan(f64 x) {
    f64 z = x * x;
    f64 p = fma_(z, K_AP0, K_AP1);
    p = fma_(p, z, K_AP2);
    p = fma_(p, z, K_AP3);
    p = fma_(p, z, K_AP4);
    p = z * p;
    f64 q = fma_(x, x, K_AQ0); // z + Q0, with z = x*x fused
    q = fma_(z, q, K_AQ1);
    q = fma_(q, z, K_AQ2);
    q = fma_(q, z, K_AQ3);
    q = fma_(q, z, K_AQ4);
    return fma_(p / q, x, x); // x*z + x
}

static f64 satan(f64 x) {
    if (x <= K_066) return xatan(x);
    if (x > K_TAN3PIO8) return (K_PI_2 - xatan(1.0 / x)) + K_MOREBITS;
    return (K_PI_4 + xatan((x - 1.0) / (1.0 + x))) + K_HALF_MOREBITS;
}

f64 math_Atan(f64 x) {
    if (x == 0) return x;
    if (x > 0) return satan(x);
    return -satan(-x);
}

// --- asin and acos, after Go's math package ---
static f64 go_asin(f64 x) {
    if (x == 0) return x;
    int sign = 0;
    f64 ax = x;
    if (x < 0) {
        ax = -x;
        sign = 1;
    }
    if (1.0 < ax) return fbits(GO_NAN);
    f64 temp = __builtin_sqrt(fma_(-ax, ax, 1.0)); // Sqrt(1 - x*x), fused
    if (K_07 < ax) {
        temp = K_PI_2 - satan(temp / ax);
    } else {
        temp = satan(ax / temp);
    }
    if (sign) temp = -temp;
    return temp;
}

f64 math_Asin(f64 x) { return go_asin(x); }
f64 math_Acos(f64 x) { return K_PI_2 - go_asin(x); }

// --- atan2, after Go's math package ---
f64 math_Atan2(f64 y, f64 x) {
    if (y != y || x != x) return fbits(GO_NAN);
    if (y == 0) {
        if (x >= 0 && !(bits(x) >> 63)) return copysign_(0, y);
        return copysign_(K_PI, y);
    }
    if (x == 0) return copysign_(K_PI_2, y);
    if (K_MAXF < fabs_(x)) {
        if (K_MAXF < x) { // IsInf(x, 1)
            if (K_MAXF < fabs_(y)) return copysign_(K_PI_4, y);
            return copysign_(0, y);
        }
        if (K_MAXF < fabs_(y)) return copysign_(K_PI3_4, y);
        return copysign_(K_PI, y);
    }
    if (K_MAXF < fabs_(y)) return copysign_(K_PI_2, y);
    f64 q = math_Atan(y / x);
    if (x < 0) {
        if (q <= 0) return q + K_PI;
        return q - K_PI;
    }
    return q;
}
