// What a C compiler calls on x86-64 where ARM64 has an instruction. The first x86-64 processors have neither a
// fused multiply-add nor roundings of floats, so __builtin_fma, __builtin_floor and the others (math.c, and the
// programs themselves) become calls of the functions of C's math library. There is no libm here: these are they.
// All give the exact IEEE 754 result, the same bits as the instructions of ARM64.
#ifdef __x86_64__
#include "rt.h"

#define SIGN ((u64)1 << 63)
#define FRAC (((u64)1 << 52) - 1)
#define INF ((u64)0x7ff << 52)

double fma(double, double, double), floor(double), ceil(double), trunc(double), round(double), roundeven(double), rint(double), nearbyint(double);

static inline u64 bits(f64 f) {
    u64 u;
    __builtin_memcpy(&u, &f, 8);
    return u;
}

static inline f64 unbits(u64 u) {
    f64 f;
    __builtin_memcpy(&f, &u, 8);
    return f;
}

// --- a * b + c, rounded once ---

// A finite number other than 0 as m * 2^e with 2^52 <= m < 2^53.
static inline u64 split(u64 u, i64 *e) {
    u64 m = u & FRAC;
    i64 x = (i64)(u >> 52 & 0x7ff);
    if (x == 0) {
        int up = __builtin_clzll(m) - 11;
        *e = -1074 - up;
        return m << up;
    }
    *e = x - 1075;
    return m | (u64)1 << 52;
}

// x >> n; a bit that falls off is kept as the last bit of the result.
static inline u128 shift_sticky(u128 x, i64 n) {
    if (n <= 0) return x;
    if (n > 127) return x != 0;
    return x >> n | ((x & (((u128)1 << n) - 1)) != 0);
}

static f64 fma_soft(f64 a, f64 b, f64 c) {
    u64 ua = bits(a) & ~SIGN, ub = bits(b) & ~SIGN, uc = bits(c) & ~SIGN;
    if (ua >= INF || ub >= INF || uc >= INF || !ua || !ub) { // inf, nan, or a product of 0: nothing is rounded twice
        if (uc >= INF && ua < INF && ub < INF) return c + c; // a * b could overflow to the opposite infinity
        return a * b + c;
    }
    i64 ea, eb, ec = 0;
    u64 sp = (bits(a) ^ bits(b)) & SIGN, sc = bits(c) & SIGN;
    u128 p = (u128)split(ua, &ea) * split(ub, &eb) << 20, q = 0; // 2^124 <= p < 2^126
    i64 e = ea + eb - 20;
    if (uc) {
        q = (u128)split(uc, &ec) << 72; // 2^124 <= q < 2^125
        ec -= 72;
        if (ec > e) p = shift_sticky(p, ec - e), e = ec;
        else q = shift_sticky(q, e - ec);
    }
    u64 sign = sp;
    if (sp == sc) p += q;
    else if (p >= q) p -= q;
    else p = q - p, sign = sc;
    if (p == 0) return 0;
    u64 hi = (u64)(p >> 64);
    i64 top = hi ? 127 - __builtin_clzll(hi) : 63 - __builtin_clzll((u64)p); // p < 2^(top + 1)
    i64 drop = top - 52;
    if (drop < -1074 - e) drop = -1074 - e; // a subnormal result has fewer bits
    u64 m;
    if (drop <= 0) {
        m = (u64)p << -drop;
    } else {
        p = shift_sticky(p, drop - 2); // the last two bits: the half, and whether anything is below it
        if (drop == 1) p <<= 1;
        m = (u64)(p >> 2);
        u64 rest = (u64)p & 3;
        m += rest == 3 || (rest == 2 && (m & 1));
    }
    i64 x = e + drop + 1074;
    if (x >= 2046) return unbits(sign | INF);
    u64 r = ((u64)x << 52) + m; // m of 2^53 carries into the exponent
    return unbits(sign | (r >= INF ? INF : r));
}

static int has_fma; // 0 not asked yet, 1 yes, -1 no

static int ask_fma(void) {
    u32 a = 1, b, c = 0, d;
    __asm__("cpuid" : "+a"(a), "=b"(b), "+c"(c), "=d"(d));
    int yes = 0;
    if ((c >> 12 & 1) && (c >> 27 & 1) && (c >> 28 & 1)) { // FMA, OSXSAVE, AVX; then: the system keeps the registers of AVX
        u32 lo, hi;
        __asm__("xgetbv" : "=a"(lo), "=d"(hi) : "c"(0));
        yes = (lo & 6) == 6;
    }
    return has_fma = yes ? 1 : -1;
}

double fma(double a, double b, double c) {
    if (__builtin_expect(has_fma > 0, 1) || (has_fma == 0 && ask_fma() > 0)) {
        __asm__("vfmadd213sd %2, %1, %0" : "+x"(a) : "x"(b), "x"(c));
        return a;
    }
    return fma_soft(a, b, c);
}

// --- roundings ---

double trunc(double x) {
    i64 e = (i64)(bits(x) >> 52 & 0x7ff) - 1023;
    if (e >= 52) return e == 1024 ? x + x : x;
    return unbits(bits(x) & (e < 0 ? SIGN : ~(FRAC >> e)));
}

double floor(double x) {
    f64 t = trunc(x);
    return t > x ? t - 1 : t;
}

double ceil(double x) {
    f64 t = trunc(x);
    return unbits(bits(t < x ? t + 1 : t) | (bits(x) & SIGN)); // -0.5 gives -0.0
}

double round(double x) { // half away from zero
    f64 t = trunc(x);
    return __builtin_fabs(x - t) >= 0.5 ? t + __builtin_copysign(1, x) : t;
}

double roundeven(double x) {
    f64 a = __builtin_fabs(x), two52 = 4503599627370496.0;
    if (!(a < two52)) return x + 0;
    return __builtin_copysign(a + two52 - two52, x);
}

double rint(double x) { return roundeven(x); }
double nearbyint(double x) { return roundeven(x); }
#endif
