// Floats and text: strconv.FormatFloat and strconv.ParseFloat of Go 1.27 for float64, ported from
// Go's internal/strconv so that the digits and the accepted syntax are exactly Go's; plus showFloat,
// the text of a float in a program, and roundTo, round(f, n).
// Shortest and short fixed formats use fast unrounded scaling (https://research.swtch.com/fp);
// long fixed formats and hard parses use Go's exact multiprecision decimal.
#include "rt.h"

Str *showFloat(f64 f);
f64 roundTo(f64 f, i64 n);

#define POW10MIN (-348)
static const u64 pow10tab[696][2]; // defined at the end of the file

// leftcheats of Go's strconv: digits added by a left shift of k bits, minus one if the number is below 5^k.
static const u8 cheatdelta[61] = {0,  1,  1,  1,  2,  2,  2,  3,  3,  3,  4,  4,  4,  4,  5,  5,  5,  6,  6,  6,  7,
                                  7,  7,  7,  8,  8,  8,  9,  9,  9,  10, 10, 10, 10, 11, 11, 11, 12, 12, 12, 13,
                                  13, 13, 13, 14, 14, 14, 15, 15, 15, 16, 16, 16, 16, 17, 17, 17, 18, 18, 18, 19};
static const uint16_t cheatoff[62] = {0,   0,   1,   3,   6,   9,   13,  18,  23,  29,  36,  43,  51,  60,  70,  80,
                                 91,  103, 115, 128, 142, 156, 171, 187, 204, 221, 239, 258, 277, 297, 318, 339,
                                 361, 384, 408, 432, 457, 483, 509, 536, 564, 592, 621, 651, 682, 713, 745, 778,
                                 811, 845, 880, 915, 951, 988, 1026, 1064, 1103, 1143, 1183, 1224, 1266, 1308};
static const char cheatdigits[] =
    "525125625312515625781253906251953125976562548828125244140625122070312561035156253051757812515258789062576293945312"
    "538146972656251907348632812595367431640625476837158203125238418579101562511920928955078125596046447753906252980232"
    "238769531251490116119384765625745058059692382812537252902984619140625186264514923095703125931322574615478515625465"
    "661287307739257812523283064365386962890625116415321826934814453125582076609134674072265625291038304567337036132812"
    "514551915228366851806640625727595761418342590332031253637978807091712951660156251818989403545856475830078125909494"
    "701772928237915039062545474735088646411895751953125227373675443232059478759765625113686837721616029739379882812556"
    "843418860808014869689941406252842170943040400743484497070312514210854715202003717422485351562571054273576010018587"
    "112426757812535527136788005009293556213378906251776356839400250464677810668945312588817841970012523233890533447265"
    "625444089209850062616169452667236328125222044604925031308084726333618164062511102230246251565404236316680908203125"
    "555111512312578270211815834045410156252775557561562891351059079170227050781251387778780781445675529539585113525390"
    "625693889390390722837764769792556762695312534694469519536141888238489627838134765625173472347597680709441192448139"
    "190673828125867361737988403547205962240695953369140625";

static const u64 uint64pow10[20] = {1ULL,
                                    10ULL,
                                    100ULL,
                                    1000ULL,
                                    10000ULL,
                                    100000ULL,
                                    1000000ULL,
                                    10000000ULL,
                                    100000000ULL,
                                    1000000000ULL,
                                    10000000000ULL,
                                    100000000000ULL,
                                    1000000000000ULL,
                                    10000000000000ULL,
                                    100000000000000ULL,
                                    1000000000000000ULL,
                                    10000000000000000ULL,
                                    100000000000000000ULL,
                                    1000000000000000000ULL,
                                    10000000000000000000ULL};

static const f64 float64pow10[23] = {1e0,  1e1,  1e2,  1e3,  1e4,  1e5,  1e6,  1e7,  1e8,  1e9,  1e10, 1e11,
                                     1e12, 1e13, 1e14, 1e15, 1e16, 1e17, 1e18, 1e19, 1e20, 1e21, 1e22};

typedef union {
    f64 f;
    u64 u;
} Bits;

static inline u64 f2b(f64 f) {
    Bits b;
    b.f = f;
    return b.u;
}

static inline f64 b2f(u64 u) {
    Bits b;
    b.u = u;
    return b.f;
}

static const char dec200[] =
    "0001020304050607080910111213141516171819"
    "2021222324252627282930313233343536373839"
    "4041424344454647484950515253545556575859"
    "6061626364656667686970717273747576777879"
    "8081828384858687888990919293949596979899";

static inline void copy_bytes(u8 *dst, const u8 *src, i64 n) {
    if (n <= 8) {
        if (n >= 4) {
            u32 a, b;
            __builtin_memcpy(&a, src, 4);
            __builtin_memcpy(&b, src + n - 4, 4);
            __builtin_memcpy(dst, &a, 4);
            __builtin_memcpy(dst + n - 4, &b, 4);
            return;
        }
        if (n >= 2) {
            u16 a;
            __builtin_memcpy(&a, src, 2);
            __builtin_memcpy(dst, &a, 2);
            dst[n - 1] = src[n - 1];
            return;
        }
        if (n == 1) dst[0] = src[0];
        return;
    }
    if (n <= 16) {
        u64 a, b;
        __builtin_memcpy(&a, src, 8);
        __builtin_memcpy(&b, src + n - 8, 8);
        __builtin_memcpy(dst, &a, 8);
        __builtin_memcpy(dst + n - 8, &b, 8);
        return;
    }
    if (n <= 32) {
        u64 a, b, c, d;
        __builtin_memcpy(&a, src, 8);
        __builtin_memcpy(&b, src + 8, 8);
        __builtin_memcpy(&c, src + n - 16, 8);
        __builtin_memcpy(&d, src + n - 8, 8);
        __builtin_memcpy(dst, &a, 8);
        __builtin_memcpy(dst + 8, &b, 8);
        __builtin_memcpy(dst + n - 16, &c, 8);
        __builtin_memcpy(dst + n - 8, &d, 8);
        return;
    }
    memcpy(dst, src, (size_t)n);
}

static inline void fill_zero(u8 *dst, i64 n) {
    if (n <= 16) {
        if (n <= 0) return;
        if (n >= 8) {
            u64 w = 0x3030303030303030ULL;
            __builtin_memcpy(dst, &w, 8);
            __builtin_memcpy(dst + n - 8, &w, 8);
            return;
        }
        if (n >= 4) {
            u32 w = 0x30303030U;
            __builtin_memcpy(dst, &w, 4);
            __builtin_memcpy(dst + n - 4, &w, 4);
            return;
        }
        for (i64 i = 0; i < n; i++) dst[i] = '0';
        return;
    }
    memset(dst, '0', (size_t)n);
}

static inline i64 imax(i64 a, i64 b) { return a > b ? a : b; }
static inline i64 imin(i64 a, i64 b) { return a < b ? a : b; }
static inline u8 lower(u8 c) { return c | ('x' - 'X'); }

// --- unrounded scaling, after Go's strconv ---

// An unrounded value: the integer part times 4, plus a half bit and a sticky bit.
typedef u64 unrounded;

static inline u64 unfloor(unrounded u) { return u >> 2; }
static inline u64 unround(unrounded u) { return (u + 1 + ((u >> 2) & 1)) >> 2; }
static inline u64 unceil(unrounded u) { return (u + 3) >> 2; }
static inline unrounded undiv(unrounded u, u64 d) {
    u64 q = u / d;
    u64 r = u - q * d;
    return q | (u & 1) | (r != 0);
}
static inline unrounded unmin(u64 x) { return (x << 2) - 2; }

// Signed right shifts are arithmetic in GCC, as in Go.
static inline i64 log10Pow2(i64 x) { return (x * 78913) >> 18; }
static inline i64 log2Pow10(i64 x) { return (x * 108853) >> 15; }
static inline i64 skewed(i64 e) { return (e * 631305 - 261663) >> 21; }

typedef struct {
    u64 hi, lo;
    i64 s;
} Scaler;

static inline void prescale(Scaler *c, i64 e, i64 p, i64 lp) {
    c->hi = pow10tab[p - POW10MIN][0];
    c->lo = pow10tab[p - POW10MIN][1];
    c->s = -(e + lp + 3);
}

// unround(x * 2^e * 10^p) for x with its top bit set.
static inline unrounded uscale(u64 x, const Scaler *c) {
    u64 hi = (u64)(((u128)x * c->hi) >> 64);
    int s = (int)(c->s & 63);
    if ((hi >> s) << s != hi) return (hi >> s) | 1;
    u64 mid = x * c->hi;
    u64 mid2 = (u64)(((u128)x * c->lo) >> 64);
    hi -= mid < mid2;
    return (hi >> s) | (mid - mid2 > 1);
}

// The n-digit decimal form of m * 2^e as d * 10^(*pout); n <= 18 (for %e and %g).
static inline u64 fixedWidthFloat(u64 m, i64 e, i64 n, i64 *pout) {
    i64 p = n - 1 - log10Pow2(e + 63);
    Scaler pre;
    prescale(&pre, e, p, log2Pow10(p));
    unrounded u = uscale(m, &pre);
    if (u >= unmin(uint64pow10[n])) {
        u = undiv(u, 10);
        p--;
    }
    *pout = -p;
    return unround(u);
}

// round_to_even(m * 2^e * 10^prec) directly for %f when digits <= 18 (1 <= s always).
static inline u64 fixedPrecF(u64 m, i64 e, i64 prec) {
    i64 lp = log2Pow10(prec);
    i64 s = -(e + lp + 3);
    if (s >= 63) return 0;
    Scaler pre;
    pre.hi = pow10tab[prec - POW10MIN][0];
    pre.lo = pow10tab[prec - POW10MIN][1];
    pre.s = s;
    return unround(uscale(m, &pre));
}

static inline u64 pack64(u64 m, i64 e, int *range) {
    if ((m & ((u64)1 << 52)) == 0) return m;
    if (e >= 0x7FF - 1075) {
        *range = 1;
        return (m & ((u64)1 << 63)) | (u64)0x7ff << 52;
    }
    return (m & ~((u64)1 << 52)) | (u64)(1075 + e) << 52;
}

// d * 10^p rounded to the nearest float64, as bits with the given sign; d has at most 19 digits.
static inline u64 parseFloat64(u64 d, i64 p, u64 sign, int *range) {
    i64 lz = __builtin_clzll(d);
    i64 b = 64 - lz;
    i64 lp = log2Pow10(p);
    i64 e = imin(1074, 53 - b - lp);
    Scaler pre;
    prescale(&pre, e - lz, p, lp);
    if (pre.s >= 64) return sign;
    unrounded u = uscale(d << lz, &pre);
    i64 s = u >= unmin((u64)1 << 53);
    u = (u >> s) | (u & 1);
    e -= s;
    return pack64(sign | unround(u), -e, range);
}

// The shortest decimal d * 10^(*pout) that reads back as m * 2^e (m has its top bit set).
static inline u64 shortFloat(u64 m, i64 e, i64 *pout) {
    const i64 mantBits = 52, minExp = -1085;
    u64 min, max, d;
    i64 odd, p;
    i64 z = 63 - mantBits;
    if (m == (u64)1 << 63 && e > minExp) {
        p = -skewed(e + z);
        min = m - ((u64)1 << (z - 2));
        max = m + ((u64)1 << (z - 1));
        odd = (i64)(m >> z) & 1;
    } else if (e >= minExp) {
        p = -log10Pow2(e + z);
        min = m - ((u64)1 << (z - 1));
        max = m + ((u64)1 << (z - 1));
        odd = (i64)(m >> z) & 1;
    } else {
        z = z + (minExp - e);
        p = -log10Pow2(e + z);
        min = m - ((u64)1 << (z - 1));
        max = m + ((u64)1 << (z - 1));
        odd = (i64)(m >> z) & 1;
    }
    Scaler pre;
    prescale(&pre, e, p, log2Pow10(p));
    u64 dmin = unceil(uscale(min, &pre) + (u64)odd);
    u64 dmax = unfloor(uscale(max, &pre) - (u64)odd);
    if ((d = dmax / 10) * 10 >= dmin) {
        *pout = -(p - 1);
        return d;
    }
    if ((d = dmin) < dmax) d = unround(uscale(m, &pre));
    *pout = -p;
    return d;
}

// Writes u32 v < 10^8 backwards into q, returning start pointer.
static inline u8 *write_u32_back(u8 *q, u32 v) {
    while (v >= 100) {
        u32 t = v / 100U;
        u32 r = (v - t * 100U) * 2U;
        v = t;
        q -= 2;
        q[0] = (u8)dec200[r];
        q[1] = (u8)dec200[r + 1];
    }
    if (v >= 10) {
        u32 r = v * 2U;
        q -= 2;
        q[0] = (u8)dec200[r];
        q[1] = (u8)dec200[r + 1];
    } else {
        *--q = (u8)('0' + v);
    }
    return q;
}

// Writes exactly 8 decimal digits of v < 10^8 into dst[0..7] using parallel 4->2 splitting.
static inline void write_8dig(u8 *dst, u32 v) {
    u32 b0 = v / 10000U;
    u32 b1 = v - b0 * 10000U;
    u32 c0 = b0 / 100U, c1 = b0 - c0 * 100U;
    u32 c2 = b1 / 100U, c3 = b1 - c2 * 100U;
    dst[0] = (u8)dec200[c0 * 2];
    dst[1] = (u8)dec200[c0 * 2 + 1];
    dst[2] = (u8)dec200[c1 * 2];
    dst[3] = (u8)dec200[c1 * 2 + 1];
    dst[4] = (u8)dec200[c2 * 2];
    dst[5] = (u8)dec200[c2 * 2 + 1];
    dst[6] = (u8)dec200[c3 * 2];
    dst[7] = (u8)dec200[c3 * 2 + 1];
}

// Writes u64 v backwards from end (at least 20 bytes available), returning start pointer.
static inline __attribute__((always_inline)) u8 *write_u64_back(u8 *end, u64 v) {
    if (v < 100000000ULL) return write_u32_back(end, (u32)v);
    u64 hi = v / 100000000ULL;
    u32 lo = (u32)(v - hi * 100000000ULL);
    u8 *q = end - 8;
    write_8dig(q, lo);
    if (hi < 100000000ULL) return write_u32_back(q, (u32)hi);
    u64 hi2 = hi / 100000000ULL;
    u32 mid = (u32)(hi - hi2 * 100000000ULL);
    q -= 8;
    write_8dig(q, mid);
    return write_u32_back(q, (u32)hi2);
}

// Converts positive d * 10^p into trimmed decimal digits in buf[..20]; sets *dpout and *ndout.
static inline u8 *u64_digits_trimmed(u8 *buf, u64 d, i64 p, i64 *dpout, i64 *ndout) {
    u8 *end = buf + 20;
    u64 hi = d / 100000000ULL;
    u32 lo = (u32)(d - hi * 100000000ULL);
    if (lo == 0) {
        p += 8;
        if (hi < 1000000000ULL) {
            u32 v = (u32)hi;
            u32 q4 = v / 10000U;
            if (v == q4 * 10000U) {
                v = q4;
                p += 4;
            }
            u32 q2 = v / 100U;
            if (v == q2 * 100U) {
                v = q2;
                p += 2;
            }
            u32 q1 = v / 10U;
            if (v == q1 * 10U) {
                v = q1;
                p += 1;
            }
            u8 *q = write_u32_back(end, v);
            i64 nd = end - q;
            *dpout = nd + p;
            while (nd > 0 && q[nd - 1] == '0') nd--;
            *ndout = nd;
            return q;
        }
        d = hi;
        u64 q4 = d / 10000ULL;
        if (d == q4 * 10000ULL) {
            d = q4;
            p += 4;
        }
        u64 q2 = d / 100ULL;
        if (d == q2 * 100ULL) {
            d = q2;
            p += 2;
        }
        u64 q1 = d / 10ULL;
        if (d == q1 * 10ULL) {
            d = q1;
            p += 1;
        }
        u8 *q = write_u64_back(end, d);
        i64 nd = end - q;
        *dpout = nd + p;
        while (nd > 0 && q[nd - 1] == '0') nd--;
        *ndout = nd;
        return q;
    }
    u8 *q;
    if (hi == 0) {
        q = write_u32_back(end, lo);
    } else {
        q = end - 8;
        write_8dig(q, lo);
        if (hi < 100000000ULL) {
            q = write_u32_back(q, (u32)hi);
        } else {
            u64 hi2 = hi / 100000000ULL;
            u32 mid = (u32)(hi - hi2 * 100000000ULL);
            q -= 8;
            write_8dig(q, mid);
            q = write_u32_back(q, (u32)hi2);
        }
    }
    i64 nd = end - q;
    *dpout = nd + p;
    while (nd > 0 && q[nd - 1] == '0') nd--;
    *ndout = nd;
    return q;
}

// --- the multiprecision decimal, after Go's strconv ---

#define DECN 800
#define MAXSHIFT 60

typedef struct {
    u8 d[DECN]; // digits, most significant first
    i64 nd;     // digits used
    i64 dp;     // decimal point
    bool neg;
    bool trunc; // nonzero digits were dropped beyond d[:nd]
} Decimal;

static void dtrim(Decimal *a) {
    while (a->nd > 0 && a->d[a->nd - 1] == '0') a->nd--;
    if (a->nd == 0) a->dp = 0;
}

static void dassign(Decimal *a, u64 v) {
    u8 buf[24];
    i64 n = 0;
    while (v > 0) {
        u64 v1 = v / 10;
        buf[n++] = (u8)(v - 10 * v1 + '0');
        v = v1;
    }
    a->nd = 0;
    for (n--; n >= 0; n--) a->d[a->nd++] = buf[n];
    a->dp = a->nd;
    dtrim(a);
}

static void rightShift(Decimal *a, u64 k) {
    i64 r = 0, w = 0;
    u64 n = 0;
    for (; (n >> k) == 0; r++) {
        if (r >= a->nd) {
            if (n == 0) {
                a->nd = 0;
                return;
            }
            while ((n >> k) == 0) {
                n = n * 10;
                r++;
            }
            break;
        }
        u64 c = a->d[r];
        n = n * 10 + c - '0';
    }
    a->dp -= r - 1;
    u64 mask = ((u64)1 << k) - 1;
    for (; r < a->nd; r++) {
        u64 c = a->d[r];
        u64 dig = n >> k;
        n &= mask;
        a->d[w++] = (u8)(dig + '0');
        n = n * 10 + c - '0';
    }
    while (n > 0) {
        u64 dig = n >> k;
        n &= mask;
        if (w < DECN)
            a->d[w++] = (u8)(dig + '0');
        else if (dig > 0)
            a->trunc = true;
        n = n * 10;
    }
    a->nd = w;
    dtrim(a);
}

static bool prefixIsLessThan(const u8 *b, i64 bn, const char *s, i64 sn) {
    for (i64 i = 0; i < sn; i++) {
        if (i >= bn) return true;
        if (b[i] != (u8)s[i]) return b[i] < (u8)s[i];
    }
    return false;
}

static void leftShift(Decimal *a, u64 k) {
    i64 delta = cheatdelta[k];
    if (prefixIsLessThan(a->d, a->nd, cheatdigits + cheatoff[k], cheatoff[k + 1] - cheatoff[k])) delta--;
    i64 r = a->nd, w = a->nd + delta;
    u64 n = 0;
    for (r--; r >= 0; r--) {
        n += ((u64)a->d[r] - '0') << k;
        u64 quo = n / 10, rem = n - 10 * quo;
        w--;
        if (w < DECN)
            a->d[w] = (u8)(rem + '0');
        else if (rem != 0)
            a->trunc = true;
        n = quo;
    }
    while (n > 0) {
        u64 quo = n / 10, rem = n - 10 * quo;
        w--;
        if (w < DECN)
            a->d[w] = (u8)(rem + '0');
        else if (rem != 0)
            a->trunc = true;
        n = quo;
    }
    a->nd += delta;
    if (a->nd >= DECN) a->nd = DECN;
    a->dp += delta;
    dtrim(a);
}

static void dshift(Decimal *a, i64 k) {
    if (a->nd == 0) return;
    if (k > 0) {
        while (k > MAXSHIFT) {
            leftShift(a, MAXSHIFT);
            k -= MAXSHIFT;
        }
        leftShift(a, (u64)k);
    } else if (k < 0) {
        while (k < -MAXSHIFT) {
            rightShift(a, MAXSHIFT);
            k += MAXSHIFT;
        }
        rightShift(a, (u64)-k);
    }
}

static bool shouldRoundUp(Decimal *a, i64 nd) {
    if (nd < 0 || nd >= a->nd) return false;
    if (a->d[nd] == '5' && nd + 1 == a->nd) { // exactly halfway: round to even
        if (a->trunc) return true;
        return nd > 0 && (a->d[nd - 1] - '0') % 2 != 0;
    }
    return a->d[nd] >= '5';
}

static void droundup(Decimal *a, i64 nd) {
    if (nd < 0 || nd >= a->nd) return;
    for (i64 i = nd - 1; i >= 0; i--) {
        if (a->d[i] < '9') {
            a->d[i]++;
            a->nd = i + 1;
            return;
        }
    }
    a->d[0] = '1';
    a->nd = 1;
    a->dp++;
}

static void drounddown(Decimal *a, i64 nd) {
    if (nd < 0 || nd >= a->nd) return;
    a->nd = nd;
    dtrim(a);
}

static void dround(Decimal *a, i64 nd) {
    if (nd < 0 || nd >= a->nd) return;
    if (shouldRoundUp(a, nd))
        droundup(a, nd);
    else
        drounddown(a, nd);
}

static u64 droundedInteger(Decimal *a) {
    if (a->dp > 20) return ~(u64)0;
    i64 i;
    u64 n = 0;
    for (i = 0; i < a->dp && i < a->nd; i++) n = n * 10 + (u64)(a->d[i] - '0');
    for (; i < a->dp; i++) n *= 10;
    if (shouldRoundUp(a, a->dp)) n++;
    return n;
}

// --- floats to text, after Go's strconv ---

static inline Str *fmtEFG_str(bool neg, const u8 *s, i64 dp, i64 nd, i64 prec, int fmt, bool shortest) {
    if (fmt == 'g' || fmt == 'G') {
        i64 eprec = prec;
        if (eprec > nd && nd >= dp) eprec = nd;
        if (shortest) eprec = 6;
        i64 exp = dp - 1;
        if (exp < -4 || exp >= eprec) {
            if (prec > nd) prec = nd;
            prec--;
            fmt = fmt + 'e' - 'g';
        } else {
            if (prec > dp) prec = nd;
            prec = imax(prec - dp, 0);
            fmt = 'f';
        }
    }
    if (fmt == 'e' || fmt == 'E') {
        i64 exp = nd == 0 ? 0 : dp - 1;
        bool eneg = exp < 0;
        if (eneg) exp = -exp;
        i64 elen = exp >= 100 ? 3 : 2;
        i64 len = neg + 1 + (prec > 0 ? 1 + prec : 0) + 2 + elen;
        u8 *out_p;
        Str *res = str_buf(len, &out_p);
        u8 *out = out_p;
        if (neg) *out++ = '-';
        *out++ = nd != 0 ? s[0] : '0';
        if (prec > 0) {
            *out++ = '.';
            i64 c = nd > 1 ? imin(nd - 1, prec) : 0;
            if (c > 0) {
                copy_bytes(out, s + 1, c);
                out += c;
            }
            i64 tz = prec - c;
            if (tz > 0) {
                fill_zero(out, tz);
                out += tz;
            }
        }
        *out++ = (u8)fmt;
        *out++ = eneg ? '-' : '+';
        if (exp >= 100) {
            i64 h = exp / 100;
            *out++ = (u8)('0' + h);
            exp -= h * 100;
        }
        out[0] = (u8)dec200[exp * 2];
        out[1] = (u8)dec200[exp * 2 + 1];
        return res;
    }
    // fmt == 'f'
    i64 intlen = dp > 0 ? dp : 1;
    i64 len = neg + intlen + (prec > 0 ? 1 + prec : 0);
    u8 *out_p;
    Str *res = str_buf(len, &out_p);
    u8 *out = out_p;
    if (neg) *out++ = '-';
    if (dp > 0) {
        i64 m = imin(nd, dp);
        if (m > 0) {
            copy_bytes(out, s, m);
            out += m;
        }
        if (dp > m) {
            fill_zero(out, dp - m);
            out += dp - m;
        }
    } else {
        *out++ = '0';
    }
    if (prec > 0) {
        *out++ = '.';
        i64 lz = imin(prec, imax(0, -dp));
        i64 off = dp + lz;
        i64 m = imin(prec - lz, imax(0, nd - off));
        i64 tz = prec - lz - m;
        if (lz > 0) {
            fill_zero(out, lz);
            out += lz;
        }
        if (m > 0) {
            copy_bytes(out, s + off, m);
            out += m;
        }
        if (tz > 0) fill_zero(out, tz);
    }
    return res;
}

// Output that counts every byte and stores those that fit (used for %b and %x).
typedef struct {
    u8 *p;
    i64 n, cap;
} Out;

static inline void put(Out *o, i64 c) {
    if (o->n < o->cap) o->p[o->n] = (u8)c;
    o->n++;
}

static void putuint(Out *o, u64 v) {
    u8 b[20];
    int n = 0;
    do {
        b[n++] = (u8)('0' + v % 10);
        v /= 10;
    } while (v);
    while (n) put(o, b[--n]);
}

// %b: -ddddp±ddd
static void fmtB(Out *o, bool neg, u64 mant, i64 exp) {
    if (neg) put(o, '-');
    putuint(o, mant);
    put(o, 'p');
    if (exp >= 0) {
        put(o, '+');
        putuint(o, (u64)exp);
    } else {
        put(o, '-');
        putuint(o, (u64)-exp);
    }
}

// %x: -0x1.yyyyp±ddd or -0x0p+0
static void fmtX(Out *o, i64 prec, int fmt, bool neg, u64 mant, i64 exp) {
    const int mantBits = 52;
    if (mant == 0) exp = 0;
    mant <<= 60 - mantBits;
    while (mant != 0 && (mant & ((u64)1 << 60)) == 0) {
        mant <<= 1;
        exp--;
    }
    if (prec >= 0 && prec < 15) {
        u64 shift = (u64)prec * 4;
        u64 extra = (mant << shift) & (((u64)1 << 60) - 1);
        mant >>= 60 - shift;
        if ((extra | (mant & 1)) > (u64)1 << 59) mant++;
        mant <<= 60 - shift;
        if (mant & ((u64)1 << 61)) {
            mant >>= 1;
            exp++;
        }
    }
    const char *hex = fmt == 'X' ? "0123456789ABCDEF" : "0123456789abcdef";
    if (neg) put(o, '-');
    put(o, '0');
    put(o, fmt);
    put(o, '0' + ((mant >> 60) & 1));
    mant <<= 4;
    if (prec < 0 && mant != 0) {
        put(o, '.');
        while (mant != 0) {
            put(o, hex[(mant >> 60) & 15]);
            mant <<= 4;
        }
    } else if (prec > 0) {
        put(o, '.');
        for (i64 i = 0; i < prec; i++) {
            put(o, hex[(mant >> 60) & 15]);
            mant <<= 4;
        }
    }
    put(o, fmt == lower((u8)fmt) ? 'p' : 'P');
    if (exp < 0) {
        put(o, '-');
        exp = -exp;
    } else {
        put(o, '+');
    }
    if (exp < 100) {
        put(o, '0' + exp / 10);
        put(o, '0' + exp % 10);
    } else if (exp < 1000) {
        put(o, '0' + exp / 100);
        put(o, '0' + (exp / 10) % 10);
        put(o, '0' + exp % 10);
    } else {
        put(o, '0' + exp / 1000);
        put(o, '0' + (exp / 100) % 10);
        put(o, '0' + (exp / 10) % 10);
        put(o, '0' + exp % 10);
    }
}

static __attribute__((noinline)) Str *formatFloatBX(bool neg, u64 mant, i64 exp, int fmt, i64 prec) {
    u8 buf[128];
    Out o = {buf, 0, sizeof buf};
    if (fmt == 'b') fmtB(&o, neg, mant, exp - 52);
    else fmtX(&o, prec, fmt, neg, mant, exp);
    if (o.n <= o.cap) return str_new(buf, o.n);
    u8 *p;
    Str *s = str_buf(o.n, &p);
    Out o2 = {p, 0, o.n};
    if (fmt == 'b') fmtB(&o2, neg, mant, exp - 52);
    else fmtX(&o2, prec, fmt, neg, mant, exp);
    return s;
}

static __attribute__((noinline)) Str *formatFloatSlow(bool neg, u64 mant, i64 exp, int fmt, i64 prec) {
    Decimal d;
    d.nd = d.dp = 0;
    d.neg = d.trunc = false;
    dassign(&d, mant);
    dshift(&d, exp - 52);
    switch (fmt) {
    case 'e':
    case 'E': dround(&d, prec + 1); break;
    case 'f': dround(&d, d.dp + prec); break;
    case 'g':
    case 'G':
        if (prec == 0) prec = 1;
        dround(&d, prec);
        break;
    }
    return fmtEFG_str(neg, d.d, d.dp, d.nd, prec, fmt, false);
}

static __attribute__((noinline)) Str *formatFloatShortest(bool neg, u64 mant, i64 exp, i64 sh, int fmt) {
    i64 p, dp, nd;
    u64 d = shortFloat(mant << sh, exp - sh - 52, &p);
    u8 buf[20];
    u8 *s = u64_digits_trimmed(buf, d, p, &dp, &nd);
    i64 sprec;
    if (fmt == 'f') sprec = imax(nd - dp, 0);
    else if (fmt == 'e' || fmt == 'E') sprec = imax(nd - 1, 0);
    else sprec = nd;
    return fmtEFG_str(neg, s, dp, nd, sprec, fmt, true);
}

static __attribute__((noinline)) Str *formatFloatEG(bool neg, u64 mant, i64 exp, i64 sh, int fmt, i64 prec) {
    i64 digits;
    if (fmt == 'e' || fmt == 'E') {
        digits = prec + 1;
    } else {
        if (prec == 0) prec = 1;
        digits = prec;
    }
    if (digits > 18) return formatFloatSlow(neg, mant, exp, fmt, prec);
    i64 p, dp = 0, nd = 0;
    u64 d = fixedWidthFloat(mant << sh, exp - sh - 52, digits, &p);
    u8 buf[20];
    u8 *s = buf;
    if (d != 0) s = u64_digits_trimmed(buf, d, p, &dp, &nd);
    return fmtEFG_str(neg, s, dp, nd, prec, fmt, false);
}

Str *formatFloat(f64 f, i64 fmt_in, i64 prec) {
    if (prec > ((i64)1 << 40)) failc("out of memory");
    int fmt = (u8)fmt_in;
    u64 bits = f2b(f);
    bool neg = bits >> 63;
    i64 exp = (i64)(bits >> 52) & 0x7ff;
    u64 mant = bits & (((u64)1 << 52) - 1);
    if (exp == 0x7ff) {
        if (mant) return S("NaN");
        return neg ? S("-Inf") : S("+Inf");
    }
    i64 sh;
    if (exp != 0) {
        mant |= (u64)1 << 52;
        exp -= 1023;
        sh = 11;
    } else {
        exp = -1022;
        if (mant == 0) {
            if (fmt == 'b' || fmt == 'x' || fmt == 'X') return formatFloatBX(neg, 0, exp, fmt, prec);
            if (fmt != 'f' && fmt != 'e' && fmt != 'E' && fmt != 'g' && fmt != 'G') {
                u8 b[2] = {'%', (u8)fmt};
                return str_new(b, 2);
            }
            return fmtEFG_str(neg, NULL, 0, 0, prec < 0 ? 0 : prec, fmt, prec < 0);
        }
        sh = __builtin_clzll(mant);
    }
    if (fmt == 'f' && prec >= 0) {
        i64 digits = exp >= 0 ? 1 + log10Pow2(1 + exp) + prec : 1 + prec - log10Pow2(-exp);
        if (digits > 18) return formatFloatSlow(neg, mant, exp, 'f', prec);
        u64 d = digits > 0 ? fixedPrecF(mant << sh, exp - sh - 52, prec) : 0;
        u8 tmp[24];
        u8 *end = tmp + 24;
        u8 *q = write_u64_back(end, d);
        i64 nd = end - q;
        if (nd > prec) {
            i64 intlen = nd - prec;
            i64 len = neg + nd + (prec > 0);
            u8 *out_p;
            Str *res = str_buf(len, &out_p);
            u8 *out = out_p;
            if (neg) *out++ = '-';
            copy_bytes(out, q, intlen);
            out += intlen;
            if (prec > 0) {
                *out++ = '.';
                copy_bytes(out, q + intlen, prec);
            }
            return res;
        }
        i64 len = neg + 2 + prec;
        u8 *out_p;
        Str *res = str_buf(len, &out_p);
        u8 *out = out_p;
        if (neg) *out++ = '-';
        *out++ = '0';
        *out++ = '.';
        i64 lz = prec - nd;
        if (lz > 0) {
            fill_zero(out, lz);
            out += lz;
        }
        copy_bytes(out, q, nd);
        return res;
    }
    if (fmt == 'b' || fmt == 'x' || fmt == 'X') return formatFloatBX(neg, mant, exp, fmt, prec);
    if (fmt != 'f' && fmt != 'e' && fmt != 'E' && fmt != 'g' && fmt != 'G') {
        u8 b[2] = {'%', (u8)fmt};
        return str_new(b, 2);
    }
    if (prec < 0) return formatFloatShortest(neg, mant, exp, sh, fmt);
    return formatFloatEG(neg, mant, exp, sh, fmt, prec);
}

// --- text to floats, after Go's strconv ---

static i64 commonPrefixLenIgnoreCase(const u8 *s, i64 sn, const char *prefix, i64 pn) {
    i64 n = imin(pn, sn);
    for (i64 i = 0; i < n; i++) {
        u8 c = s[i];
        if ('A' <= c && c <= 'Z') c += 'a' - 'A';
        if (c != (u8)prefix[i]) return i;
    }
    return n;
}

// inf, infinity (with an optional sign) and nan, in any case, as a prefix of s.
static bool special(const u8 *s, i64 n, u64 *bits, i64 *used) {
    if (n == 0) return false;
    int sign = 1;
    i64 nsign = 0;
    const u8 *t = s;
    i64 tn = n;
    switch (s[0]) {
    case '+':
    case '-':
        if (s[0] == '-') sign = -1;
        nsign = 1;
        t++;
        tn--;
        __attribute__((fallthrough));
    case 'i':
    case 'I': {
        i64 k = commonPrefixLenIgnoreCase(t, tn, "infinity", 8);
        if (3 < k && k < 8) k = 3; // anything longer than "inf" is ok, but only "infinity" is consumed whole
        if (k == 3 || k == 8) {
            *bits = sign > 0 ? 0x7FF0000000000000ULL : 0xFFF0000000000000ULL;
            *used = nsign + k;
            return true;
        }
        break;
    }
    case 'n':
    case 'N':
        if (commonPrefixLenIgnoreCase(s, n, "nan", 3) == 3) {
            *bits = 0x7FF8000000000001ULL;
            *used = 3;
            return true;
        }
        break;
    }
    return false;
}

// underscoreOK of Go's strconv: underscores only between digits (or after a base prefix).
static bool underscoreOK(const u8 *s, i64 n) {
    char saw = '^';
    i64 i = 0;
    if (n >= 1 && (s[0] == '-' || s[0] == '+')) {
        s++;
        n--;
    }
    bool hex = false;
    if (n >= 2 && s[0] == '0' && (lower(s[1]) == 'b' || lower(s[1]) == 'o' || lower(s[1]) == 'x')) {
        i = 2;
        saw = '0';
        hex = lower(s[1]) == 'x';
    }
    for (; i < n; i++) {
        if (('0' <= s[i] && s[i] <= '9') || (hex && 'a' <= lower(s[i]) && lower(s[i]) <= 'f')) {
            saw = '0';
            continue;
        }
        if (s[i] == '_') {
            if (saw != '0') return false;
            saw = '_';
            continue;
        }
        if (saw == '_') return false;
        saw = '!';
    }
    return saw != '_';
}

typedef struct {
    u64 mant;
    i64 exp, n;
    bool neg, trunc, hex, ok;
} ReadF;

// A decimal or hexadecimal mantissa and exponent at the start of s; r->n bytes are used.
static void readFloat(const u8 *s, i64 len, ReadF *r) {
    i64 i = 0;
    bool underscores = false;
    u64 mantissa = 0;
    r->exp = 0;
    r->neg = r->trunc = r->hex = r->ok = false;
    if (i >= len) goto done;
    if (s[i] == '+') {
        i++;
    } else if (s[i] == '-') {
        i++;
        r->neg = true;
    }
    u64 base = 10;
    i64 maxMantDigits = 19;
    u8 expChar = 'e';
    if (i + 2 < len && s[i] == '0' && lower(s[i + 1]) == 'x') {
        base = 16;
        maxMantDigits = 16;
        i += 2;
        expChar = 'p';
        r->hex = true;
    }
    bool sawdot = false, sawdigits = false;
    i64 nd = 0, ndMant = 0, dp = 0;
    for (; i < len; i++) {
        u8 c = s[i];
        if (c == '_') {
            underscores = true;
            continue;
        }
        if (c == '.') {
            if (sawdot) break;
            sawdot = true;
            dp = nd;
            continue;
        }
        if ('0' <= c && c <= '9') {
            sawdigits = true;
            if (c == '0' && nd == 0) { // ignore leading zeros
                dp--;
                continue;
            }
            nd++;
            if (ndMant < maxMantDigits) {
                mantissa = mantissa * base + (u64)(c - '0');
                ndMant++;
            } else if (c != '0') {
                r->trunc = true;
            }
            continue;
        }
        if (base == 16 && 'a' <= lower(c) && lower(c) <= 'f') {
            sawdigits = true;
            nd++;
            if (ndMant < maxMantDigits) {
                mantissa = mantissa * 16 + (u64)(lower(c) - 'a' + 10);
                ndMant++;
            } else {
                r->trunc = true;
            }
            continue;
        }
        break;
    }
    if (!sawdigits) goto done;
    if (!sawdot) dp = nd;
    if (base == 16) {
        dp *= 4;
        ndMant *= 4;
    }
    if (i < len && lower(s[i]) == expChar) {
        i++;
        if (i >= len) goto done;
        i64 esign = 1;
        if (s[i] == '+') {
            i++;
        } else if (s[i] == '-') {
            i++;
            esign = -1;
        }
        if (i >= len || s[i] < '0' || s[i] > '9') goto done;
        i64 e = 0;
        for (; i < len && (('0' <= s[i] && s[i] <= '9') || s[i] == '_'); i++) {
            if (s[i] == '_') {
                underscores = true;
                continue;
            }
            if (e < 10000) e = e * 10 + s[i] - '0';
        }
        dp += e * esign;
    } else if (base == 16) {
        goto done; // a hexadecimal mantissa needs an exponent
    }
    if (mantissa != 0) r->exp = dp - ndMant;
    if (underscores && !underscoreOK(s, i)) goto done;
    r->ok = true;
done:
    r->mant = mantissa;
    r->n = i;
}

static bool dset(Decimal *b, const u8 *s, i64 n) {
    i64 i = 0;
    b->neg = false;
    b->trunc = false;
    if (i >= n) return false;
    if (s[i] == '+') {
        i++;
    } else if (s[i] == '-') {
        i++;
        b->neg = true;
    }
    bool sawdot = false, sawdigits = false;
    for (; i < n; i++) {
        u8 c = s[i];
        if (c == '_') continue; // readFloat already checked underscores
        if (c == '.') {
            if (sawdot) return false;
            sawdot = true;
            b->dp = b->nd;
            continue;
        }
        if ('0' <= c && c <= '9') {
            sawdigits = true;
            if (c == '0' && b->nd == 0) {
                b->dp--;
                continue;
            }
            if (b->nd < DECN)
                b->d[b->nd++] = c;
            else if (c != '0')
                b->trunc = true;
            continue;
        }
        break;
    }
    if (!sawdigits) return false;
    if (!sawdot) b->dp = b->nd;
    if (i < n && lower(s[i]) == 'e') {
        i++;
        if (i >= n) return false;
        i64 esign = 1;
        if (s[i] == '+') {
            i++;
        } else if (s[i] == '-') {
            i++;
            esign = -1;
        }
        if (i >= n || s[i] < '0' || s[i] > '9') return false;
        i64 e = 0;
        for (; i < n && (('0' <= s[i] && s[i] <= '9') || s[i] == '_'); i++) {
            if (s[i] == '_') continue;
            if (e < 10000) e = e * 10 + s[i] - '0';
        }
        b->dp += e * esign;
    }
    return i == n;
}

static const u8 powtab[9] = {1, 3, 6, 9, 13, 16, 19, 23, 26};

// The float64 nearest to d, as bits; *overflow is set for +-inf.
static u64 dfloatBits(Decimal *d, int *overflow) {
    const i64 mantbits = 52, expbits = 11, bias = -1023;
    i64 exp = 0;
    u64 mant = 0;
    if (d->nd == 0) {
        exp = bias;
        goto out;
    }
    if (d->dp > 310) goto ovf;
    if (d->dp < -330) {
        exp = bias;
        goto out;
    }
    while (d->dp > 0) {
        i64 n = d->dp >= 9 ? 27 : powtab[d->dp];
        dshift(d, -n);
        exp += n;
    }
    while (d->dp < 0 || (d->dp == 0 && d->d[0] < '5')) {
        i64 n = -d->dp >= 9 ? 27 : powtab[-d->dp];
        dshift(d, n);
        exp -= n;
    }
    exp--; // our range is [0.5,1) but floating point range is [1,2)
    if (exp < bias + 1) {
        i64 n = bias + 1 - exp;
        dshift(d, -n);
        exp += n;
    }
    if (exp - bias >= (1 << expbits) - 1) goto ovf;
    dshift(d, 1 + mantbits);
    mant = droundedInteger(d);
    if (mant == (u64)2 << mantbits) {
        mant >>= 1;
        exp++;
        if (exp - bias >= (1 << expbits) - 1) goto ovf;
    }
    if ((mant & ((u64)1 << mantbits)) == 0) exp = bias;
    goto out;
ovf:
    mant = 0;
    exp = (1 << expbits) - 1 + bias;
    *overflow = 1;
out:;
    u64 bits = mant & (((u64)1 << mantbits) - 1);
    bits |= (u64)((exp - bias) & ((1 << expbits) - 1)) << mantbits;
    if (d->neg) bits |= (u64)1 << 63;
    return bits;
}

// mantissa * 10^exp exactly in floating point when that is possible.
static inline bool atof64exact(u64 mantissa, i64 exp, bool neg, f64 *out) {
    if (mantissa >> 53 != 0) return false;
    f64 f = (f64)mantissa;
    if (neg) f = -f;
    if (exp == 0) {
        *out = f;
        return true;
    }
    if (exp < 0 && exp >= -22) {
        *out = f / float64pow10[-exp];
        return true;
    }
    if (exp > 0 && exp <= 22) {
        *out = f * float64pow10[exp];
        return true;
    }
    if (mantissa >> 52 == 0 && exp > 22 && exp <= 15 + 22) {
        f *= float64pow10[exp - 22];
        if (f > 1e15 || f < -1e15) return false;
        *out = f * float64pow10[22];
        return true;
    }
    return false;
}

// A hexadecimal mantissa and binary exponent rounded to float64 bits.
static u64 atofHex(u64 mantissa, i64 exp, bool neg, bool trunc, int *range) {
    const i64 mantbits = 52, expbits = 11, bias = -1023;
    const i64 maxExp = (1 << expbits) + bias - 2, minExp = bias + 1;
    exp += mantbits;
    while (mantissa != 0 && (mantissa >> (mantbits + 2)) == 0) {
        mantissa <<= 1;
        exp--;
    }
    if (trunc) mantissa |= 1;
    while ((mantissa >> (1 + mantbits + 2)) != 0) {
        mantissa = (mantissa >> 1) | (mantissa & 1);
        exp++;
    }
    while (mantissa > 1 && exp < minExp - 2) {
        mantissa = (mantissa >> 1) | (mantissa & 1);
        exp++;
    }
    u64 round = mantissa & 3;
    mantissa >>= 2;
    round |= mantissa & 1; // round to even
    exp += 2;
    if (round == 3) {
        mantissa++;
        if (mantissa == (u64)1 << (1 + mantbits)) {
            mantissa >>= 1;
            exp++;
        }
    }
    if ((mantissa >> mantbits) == 0) exp = bias; // denormal or zero
    if (exp > maxExp) {
        mantissa = (u64)1 << mantbits;
        exp = maxExp + 1;
        *range = 1;
    }
    u64 bits = mantissa & (((u64)1 << mantbits) - 1);
    bits |= (u64)((exp - bias) & ((1 << expbits) - 1)) << mantbits;
    if (neg) bits |= (u64)1 << 63;
    return bits;
}

// Full fallback for hex floats, underscores, >19-digit decimals, and special words.
static __attribute__((noinline)) i64 atof64_slow(const u8 *s, i64 n, f64 *out) {
    i64 used;
    u64 bits = 0;
    if (special(s, n, &bits, &used)) {
        if (used == n) {
            *out = b2f(bits);
            return 0;
        }
        *out = 0.0;
        return 2;
    }
    ReadF r;
    readFloat(s, n, &r);
    if (!r.ok || r.n != n) {
        *out = 0.0;
        return 2;
    }
    int range = 0;
    if (r.hex) {
        *out = b2f(atofHex(r.mant, r.exp, r.neg, r.trunc, &range));
        return range;
    }
    u64 sign = (u64)r.neg << 63, d = r.mant;
    i64 p = r.exp;
    if (d == 0) {
        *out = b2f(sign);
        return 0;
    }
    if (p > 310) {
        *out = b2f(sign | (u64)0x7ff << 52);
        return 1;
    }
    if (p < -345) {
        *out = b2f(sign);
        return 0;
    }
    if (!r.trunc) {
        if (atof64exact(d, p, r.neg, out)) return 0;
    }
    u64 f = parseFloat64(d, p, sign, &range);
    if (!r.trunc) {
        *out = b2f(f);
        return range;
    }
    // Digits were dropped from d, but if d+1 gives the same float they do not matter.
    int range1 = 0;
    u64 f1 = parseFloat64(d + 1, p, sign, &range1);
    if (b2f(f) == b2f(f1)) {
        *out = b2f(f);
        return range;
    }
    Decimal dec;
    dec.nd = dec.dp = 0;
    if (!dset(&dec, s, n)) {
        *out = 0.0;
        return 2;
    }
    int ovf = 0;
    *out = b2f(dfloatBits(&dec, &ovf));
    return ovf;
}

#if defined(__BYTE_ORDER__) && __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
static inline bool is_8digits(u64 v) {
    u64 a = v + 0x4646464646464646ULL;
    u64 b = v - 0x3030303030303030ULL;
    return ((a | b) & 0x8080808080808080ULL) == 0;
}

static inline u64 parse_8digits(u64 v) {
    v -= 0x3030303030303030ULL;
    v = (v * 10 + (v >> 8)) & 0x00ff00ff00ff00ffULL;
    v = (v * 100 + (v >> 16)) & 0x0000ffff0000ffffULL;
    return (v * 10000 + (v >> 32)) & 0x00000000ffffffffULL;
}
#endif

// Most numbers that are read: a minus or none, up to 15 digits, a point or none. The digits and the power of ten are
// exact in a double, so one division rounds correctly. False: it is something else, or no number.
bool rt_short_float(const u8 *p, i64 n, f64 *out) {
    i64 neg = n > 0 && p[0] == '-', dot = n - 1, digits = n - neg;
    u64 d = 0;
    if (digits > 16) return false;
    for (i64 i = neg; i < n; i++) {
        u8 c = (u8)(p[i] - '0');
        if (c <= 9) d = d * 10 + c;
        else if (p[i] == '.' && digits == n - neg) dot = i, digits--;
        else return false;
    }
    if (digits < 1 || digits > 15) return false;
    f64 f = (f64)(i64)d;
    if (neg) f = -f;
    *out = dot == n - 1 ? f : f / float64pow10[n - 1 - dot];
    return true;
}

// strconv.ParseFloat(s, 64): 0 ok, 1 out of range, 2 bad syntax (*out = 0).
i64 rt_parse_float(const u8 *s, i64 n, f64 *out) {
    if (n <= 0) {
        *out = 0.0;
        return 2;
    }
    i64 i = 0;
    bool neg = false;
    if (s[0] == '-') {
        neg = true;
        i = 1;
    } else if (s[0] == '+') {
        i = 1;
    }
    if (i >= n) {
        *out = 0.0;
        return 2;
    }
    u8 c = s[i];
    if ((u8)(c - '0') > 9 && c != '.') return atof64_slow(s, n, out);
    if (c == '0' && i + 2 < n && lower(s[i + 1]) == 'x') return atof64_slow(s, n, out);

    bool sawdigits = false;
    u64 d = 0;
    i64 nd = 0;
    // Leading zeros before decimal point.
    while (i < n && s[i] == '0') {
        sawdigits = true;
        i++;
    }
    // Significant integer digits.
#if defined(__BYTE_ORDER__) && __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
    while (i + 8 <= n && nd <= 11) {
        u64 chunk;
        __builtin_memcpy(&chunk, s + i, 8);
        if (!is_8digits(chunk)) break;
        d = d * 100000000ULL + parse_8digits(chunk);
        sawdigits = true;
        nd += 8;
        i += 8;
    }
#endif
    while (i < n) {
        u8 dig = (u8)(s[i] - '0');
        if (dig > 9) break;
        if (nd == 19) return atof64_slow(s, n, out);
        sawdigits = true;
        d = d * 10 + dig;
        nd++;
        i++;
    }
    i64 dp = nd;
    // Fractional part.
    if (i < n && s[i] == '.') {
        i++;
        if (nd == 0) {
            while (i < n && s[i] == '0') {
                sawdigits = true;
                dp--;
                i++;
            }
        }
#if defined(__BYTE_ORDER__) && __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
        while (i + 8 <= n && nd <= 11) {
            u64 chunk;
            __builtin_memcpy(&chunk, s + i, 8);
            if (!is_8digits(chunk)) break;
            d = d * 100000000ULL + parse_8digits(chunk);
            sawdigits = true;
            nd += 8;
            i += 8;
        }
#endif
        while (i < n) {
            u8 dig = (u8)(s[i] - '0');
            if (dig > 9) break;
            if (nd == 19) return atof64_slow(s, n, out);
            sawdigits = true;
            d = d * 10 + dig;
            nd++;
            i++;
        }
    }
    if (!sawdigits) {
        if (i < n && s[i] == '_') return atof64_slow(s, n, out);
        *out = 0.0;
        return 2;
    }
    // Optional decimal exponent.
    if (i < n && (s[i] == 'e' || s[i] == 'E')) {
        i++;
        if (i >= n) {
            *out = 0.0;
            return 2;
        }
        i64 esign = 1;
        if (s[i] == '+') {
            i++;
        } else if (s[i] == '-') {
            i++;
            esign = -1;
        }
        if (i >= n || (u8)(s[i] - '0') > 9) {
            if (i < n && s[i] == '_') return atof64_slow(s, n, out);
            *out = 0.0;
            return 2;
        }
        i64 e = 0;
        while (i < n) {
            u8 dig = (u8)(s[i] - '0');
            if (dig > 9) break;
            if (e < 10000) e = e * 10 + dig;
            i++;
        }
        dp += e * esign;
    }
    if (i != n) {
        if (s[i] == '_') return atof64_slow(s, n, out);
        *out = 0.0;
        return 2;
    }
    u64 sign = (u64)neg << 63;
    if (d == 0) {
        *out = b2f(sign);
        return 0;
    }
    i64 p = dp - nd;
    if (atof64exact(d, p, neg, out)) return 0;
    if (p > 310) {
        *out = b2f(sign | ((u64)0x7ff << 52));
        return 1;
    }
    if (p < -345) {
        *out = b2f(sign);
        return 0;
    }
    int range = 0;
    *out = b2f(parseFloat64(d, p, sign, &range));
    return range;
}

// --- showFloat and roundTo ---

Str *showFloat(f64 f) {
    u64 b = f2b(f);
    bool neg = b >> 63;
    u64 au = b & 0x7fffffffffffffffULL;
    if (au >= 0x7ff0000000000000ULL) {
        if (b << 12) return S("nan");
        return neg ? S("-inf") : S("inf");
    }
    if (au == 0) return neg ? S("-0.0") : S("0.0");

    i64 exp = (i64)(au >> 52);
    u64 mant = au & (((u64)1 << 52) - 1);

    // Exact integer fast path for 1 <= |f| < 2^53: shortest fixed form is always [-]digits.0.
    if (exp >= 1023 && exp <= 1075) {
        int frac = 1075 - exp;
        if (frac == 0 || (mant & (((u64)1 << frac) - 1)) == 0) {
            u64 iv = (mant | ((u64)1 << 52)) >> frac;
            u8 tmp[24];
            u8 *end = tmp + 24;
            u8 *q = write_u64_back(end, iv);
            i64 nd = end - q;
            u8 *out_p;
            Str *res = str_buf(neg + nd + 2, &out_p);
            u8 *out = out_p;
            if (neg) *out++ = '-';
            copy_bytes(out, q, nd);
            out[nd] = '.';
            out[nd + 1] = '0';
            return res;
        }
    }

    i64 sh;
    if (exp != 0) {
        mant |= (u64)1 << 52;
        exp -= 1023;
        sh = 11;
    } else {
        exp = -1022;
        sh = __builtin_clzll(mant);
    }

    i64 p, dp, nd;
    u64 d = shortFloat(mant << sh, exp - sh - 52, &p);
    u8 buf[20];
    u8 *s = u64_digits_trimmed(buf, d, p, &dp, &nd);

    // Positive IEEE-754 bits preserve order: 1e-4 = 0x3f1a36e2eb1c432d, 1e16 = 0x4341c37937e08000.
    if (au < 0x3f1a36e2eb1c432dULL || au >= 0x4341c37937e08000ULL) {
        i64 exp10 = dp - 1;
        bool eneg = exp10 < 0;
        if (eneg) exp10 = -exp10;
        i64 elen = exp10 >= 100 ? 3 : 2;
        i64 len = neg + 1 + (nd > 1 ? nd : 0) + 2 + elen;
        u8 *out_p;
        Str *res = str_buf(len, &out_p);
        u8 *out = out_p;
        if (neg) *out++ = '-';
        *out++ = s[0];
        if (nd > 1) {
            *out++ = '.';
            copy_bytes(out, s + 1, nd - 1);
            out += nd - 1;
        }
        *out++ = 'e';
        *out++ = eneg ? '-' : '+';
        if (exp10 >= 100) {
            i64 h = exp10 / 100;
            *out++ = (u8)('0' + h);
            exp10 -= h * 100;
        }
        out[0] = (u8)dec200[exp10 * 2];
        out[1] = (u8)dec200[exp10 * 2 + 1];
        return res;
    }

    if (dp <= 0) {
        i64 lz = -dp;
        u8 *out_p;
        Str *res = str_buf(neg + 2 + lz + nd, &out_p);
        u8 *out = out_p;
        if (neg) *out++ = '-';
        *out++ = '0';
        *out++ = '.';
        if (lz > 0) {
            fill_zero(out, lz);
            out += lz;
        }
        copy_bytes(out, s, nd);
        return res;
    }
    if (dp < nd) {
        u8 *out_p;
        Str *res = str_buf(neg + nd + 1, &out_p);
        u8 *out = out_p;
        if (neg) *out++ = '-';
        copy_bytes(out, s, dp);
        out[dp] = '.';
        copy_bytes(out + dp + 1, s + dp, nd - dp);
        return res;
    }
    // dp >= nd: integer value with trailing zeros, append ".0"
    u8 *out_p;
    Str *res = str_buf(neg + dp + 2, &out_p);
    u8 *out = out_p;
    if (neg) *out++ = '-';
    copy_bytes(out, s, nd);
    if (dp > nd) fill_zero(out + nd, dp - nd);
    out[dp] = '.';
    out[dp + 1] = '0';
    return res;
}

static __attribute__((noinline)) f64 roundToSlow(bool neg, u64 mant, i64 exp, i64 n) {
    Decimal d;
    d.nd = d.dp = 0;
    d.neg = d.trunc = false;
    dassign(&d, mant);
    dshift(&d, exp - 52);
    dround(&d, d.dp + n);
    // Exact ParseFloat(FormatFloat(f, 'f', n)): formatted text has no truncated digits beyond d.nd.
    d.trunc = false;
    d.neg = neg;
    int ovf = 0;
    return b2f(dfloatBits(&d, &ovf));
}

f64 roundTo(f64 f, i64 n) {
    u64 b = f2b(f);
    u64 au = b & 0x7fffffffffffffffULL;
    if (au >= 0x7ff0000000000000ULL || n > 300) return f;
    if (n < 0) {
        f64 p = math_Pow(10, (f64)(i64)(0 - (u64)n)); // float64(-n), wrapping like Go
        return math_RoundToEven(f / p) * p;
    }
    if (au == 0) return f;
    bool neg = b >> 63;
    i64 exp = (i64)(au >> 52);
    u64 mant = au & (((u64)1 << 52) - 1);
    i64 sh;
    if (exp != 0) {
        mant |= (u64)1 << 52;
        exp -= 1023;
        sh = 11;
    } else {
        exp = -1022;
        sh = __builtin_clzll(mant);
    }
    i64 digits = exp >= 0 ? 1 + log10Pow2(1 + exp) + n : 1 + n - log10Pow2(-exp);
    if (digits > 18) return roundToSlow(neg, mant, exp, n);
    u64 sign = b & ((u64)1 << 63);
    if (digits <= 0) return b2f(sign);
    u64 d = fixedPrecF(mant << sh, exp - sh - 52, n);
    if (d == 0) return b2f(sign);
    f64 out;
    if (atof64exact(d, -n, neg, &out)) return out;
    int range = 0;
    return b2f(parseFloat64(d, -n, sign, &range));
}

// pow10tab[i] is 10^(i-348) as a 128-bit mantissa {hi, lo} (the table of Go's internal/strconv).
static const u64 pow10tab[696][2] = {
    {0xfa8fd5a0081c0289ULL, 0xe8cd3796329f1bacULL},
    {0x9c99e58405118196ULL, 0xf18042bddfa3714bULL},
    {0xc3c05ee50655e1fbULL, 0xade0536d578c4d9eULL},
    {0xf4b0769e47eb5a79ULL, 0x19586848ad6f6106ULL},
    {0x98ee4a22ecf3188cULL, 0x6fd7412d6c659ca3ULL},
    {0xbf29dcaba82fdeafULL, 0x8bcd1178c77f03ccULL},
    {0xeef453d6923bd65bULL, 0xeec055d6f95ec4c0ULL},
    {0x9558b4661b6565f9ULL, 0xb53835a65bdb3af8ULL},
    {0xbaaee17fa23ebf77ULL, 0xa286430ff2d209b6ULL},
    {0xe95a99df8ace6f54ULL, 0x0b27d3d3ef868c23ULL},
    {0x91d8a02bb6c10595ULL, 0x86f8e46475b41796ULL},
    {0xb64ec836a47146faULL, 0x68b71d7d93211d7bULL},
    {0xe3e27a444d8d98b8ULL, 0x02e4e4dcf7e964daULL},
    {0x8e6d8c6ab0787f73ULL, 0x01cf0f0a1af1df08ULL},
    {0xb208ef855c969f50ULL, 0x4242d2cca1ae56caULL},
    {0xde8b2b66b3bc4724ULL, 0x52d3877fca19ec7dULL},
    {0x8b16fb203055ac77ULL, 0xb3c434afde5033ceULL},
    {0xaddcb9e83c6b1794ULL, 0x20b541dbd5e440c2ULL},
    {0xd953e8624b85dd79ULL, 0x28e29252cb5d50f2ULL},
    {0x87d4713d6f33aa6cULL, 0x798d9b73bf1a5297ULL},
    {0xa9c98d8ccb009507ULL, 0x97f10250aee0e73dULL},
    {0xd43bf0effdc0ba49ULL, 0xfded42e4da99210dULL},
    {0x84a57695fe98746eULL, 0xfeb449cf089fb4a8ULL},
    {0xa5ced43b7e3e9189ULL, 0xbe615c42cac7a1d2ULL},
    {0xcf42894a5dce35ebULL, 0xadf9b3537d798a46ULL},
    {0x818995ce7aa0e1b3ULL, 0x8cbc10142e6bf66cULL},
    {0xa1ebfb4219491a20ULL, 0xefeb14193a06f407ULL},
    {0xca66fa129f9b60a7ULL, 0x2be5d91f8888b109ULL},
    {0xfd00b897478238d1ULL, 0x76df4f676aaadd4bULL},
    {0x9e20735e8cb16383ULL, 0xaa4b91a0a2aaca4fULL},
    {0xc5a890362fddbc63ULL, 0x14de7608cb557ce2ULL},
    {0xf712b443bbd52b7cULL, 0x5a16138afe2adc1bULL},
    {0x9a6bb0aa55653b2eULL, 0xb84dcc36dedac991ULL},
    {0xc1069cd4eabe89f9ULL, 0x66613f4496917bf5ULL},
    {0xf148440a256e2c77ULL, 0x3ff98f15bc35daf2ULL},
    {0x96cd2a865764dbcbULL, 0xc7fbf96d95a1a8d7ULL},
    {0xbc807527ed3e12bdULL, 0x39faf7c8fb0a130dULL},
    {0xeba09271e88d976cULL, 0x0879b5bb39cc97d1ULL},
    {0x93445b8731587ea4ULL, 0x854c1195041fdee2ULL},
    {0xb8157268fdae9e4dULL, 0xa69f15fa4527d69bULL},
    {0xe61acf033d1a45e0ULL, 0x9046db78d671cc42ULL},
    {0x8fd0c16206306bacULL, 0x5a2c492b86071fa9ULL},
    {0xb3c4f1ba87bc8697ULL, 0x70b75b766788e793ULL},
    {0xe0b62e2929aba83dULL, 0xcce53254016b2178ULL},
    {0x8c71dcd9ba0b4926ULL, 0x600f3f7480e2f4ebULL},
    {0xaf8e5410288e1b70ULL, 0xf8130f51a11bb226ULL},
    {0xdb71e91432b1a24bULL, 0x3617d32609629eafULL},
    {0x892731ac9faf056fULL, 0x41cee3f7c5dda32dULL},
    {0xab70fe17c79ac6cbULL, 0x92429cf5b7550bf9ULL},
    {0xd64d3d9db981787eULL, 0xf6d34433252a4ef7ULL},
    {0x85f0468293f0eb4fULL, 0xda440a9ff73a715aULL},
    {0xa76c582338ed2622ULL, 0x50d50d47f5090db1ULL},
    {0xd1476e2c07286fabULL, 0xe50a5099f24b511eULL},
    {0x82cca4db847945cbULL, 0xaf267260376f12b2ULL},
    {0xa37fce126597973dULL, 0x1af00ef8454ad75fULL},
    {0xcc5fc196fefd7d0dULL, 0xe1ac12b6569d8d37ULL},
    {0xff77b1fcbebcdc50ULL, 0xda171763ec44f085ULL},
    {0x9faacf3df73609b2ULL, 0x884e6e9e73ab1653ULL},
    {0xc795830d75038c1eULL, 0x2a620a461095dbe8ULL},
    {0xf97ae3d0d2446f26ULL, 0xb4fa8cd794bb52e2ULL},
    {0x9becce62836ac578ULL, 0xb11c9806bcf513cdULL},
    {0xc2e801fb244576d6ULL, 0xdd63be086c3258c0ULL},
    {0xf3a20279ed56d48bULL, 0x94bcad8a873eeef0ULL},
    {0x9845418c345644d7ULL, 0x7cf5ec7694875556ULL},
    {0xbe5691ef416bd60dULL, 0xdc33679439a92aacULL},
    {0xedec366b11c6cb90ULL, 0xd340417948137557ULL},
    {0x94b3a202eb1c3f3aULL, 0x840828ebcd0c2956ULL},
    {0xb9e08a83a5e34f08ULL, 0x250a3326c04f33acULL},
    {0xe858ad248f5c22caULL, 0x2e4cbff070630097ULL},
    {0x91376c36d99995bfULL, 0xdceff7f6463de05eULL},
    {0xb58547448ffffb2eULL, 0x542bf5f3d7cd5875ULL},
    {0xe2e69915b3fff9faULL, 0xe936f370cdc0ae93ULL},
    {0x8dd01fad907ffc3cULL, 0x51c2582680986d1cULL},
    {0xb1442798f49ffb4bULL, 0x6632ee3020be8863ULL},
    {0xdd95317f31c7fa1eULL, 0xbfbfa9bc28ee2a7cULL},
    {0x8a7d3eef7f1cfc53ULL, 0xb7d7ca159994da8dULL},
    {0xad1c8eab5ee43b67ULL, 0x25cdbc9afffa1130ULL},
    {0xd863b256369d4a41ULL, 0x6f412bc1bff8957dULL},
    {0x873e4f75e2224e69ULL, 0xa588bb5917fb5d6eULL},
    {0xa90de3535aaae203ULL, 0x8eeaea2f5dfa34c9ULL},
    {0xd3515c2831559a84ULL, 0xf2a5a4bb3578c1fcULL},
    {0x8412d9991ed58092ULL, 0x17a786f5016b793dULL},
    {0xa5178fff668ae0b7ULL, 0x9d9168b241c6578dULL},
    {0xce5d73ff402d98e4ULL, 0x04f5c2ded237ed70ULL},
    {0x80fa687f881c7f8fULL, 0x831999cb4362f466ULL},
    {0xa139029f6a239f73ULL, 0xe3e0003e143bb17fULL},
    {0xc987434744ac874fULL, 0x5cd8004d994a9ddfULL},
    {0xfbe9141915d7a923ULL, 0xb40e0060ff9d4557ULL},
    {0x9d71ac8fada6c9b6ULL, 0x9088c03c9fc24b56ULL},
    {0xc4ce17b399107c23ULL, 0x34aaf04bc7b2de2cULL},
    {0xf6019da07f549b2cULL, 0x81d5ac5eb99f95b7ULL},
    {0x99c102844f94e0fcULL, 0xd1258bbb3403bd92ULL},
    {0xc0314325637a193aULL, 0x056eeeaa0104acf7ULL},
    {0xf03d93eebc589f89ULL, 0x86caaa548145d835ULL},
    {0x96267c7535b763b6ULL, 0xb43eaa74d0cba721ULL},
    {0xbbb01b9283253ca3ULL, 0x614e551204fe90e9ULL},
    {0xea9c227723ee8bccULL, 0xb9a1ea56863e3523ULL},
    {0x92a1958a76751760ULL, 0xf405327613e6e136ULL},
    {0xb749faed14125d37ULL, 0x31067f1398e09984ULL},
    {0xe51c79a85916f485ULL, 0x7d481ed87f18bfe5ULL},
    {0x8f31cc0937ae58d3ULL, 0x2e4d13474f6f77efULL},
    {0xb2fe3f0b8599ef08ULL, 0x79e05819234b55eaULL},
    {0xdfbdcece67006acaULL, 0x98586e1f6c1e2b65ULL},
    {0x8bd6a141006042beULL, 0x1f3744d3a392db1fULL},
    {0xaecc49914078536eULL, 0xa70516088c7791e7ULL},
    {0xda7f5bf590966849ULL, 0x50c65b8aaf957661ULL},
    {0x888f99797a5e012eULL, 0x927bf936adbd69fcULL},
    {0xaab37fd7d8f58179ULL, 0x371af784592cc47cULL},
    {0xd5605fcdcf32e1d7ULL, 0x04e1b5656f77f59bULL},
    {0x855c3be0a17fcd27ULL, 0xa30d115f65aaf980ULL},
    {0xa6b34ad8c9dfc070ULL, 0x0bd055b73f15b7e1ULL},
    {0xd0601d8efc57b08cULL, 0x0ec46b250edb25d9ULL},
    {0x823c12795db6ce58ULL, 0x893ac2f72948f7a7ULL},
    {0xa2cb1717b52481eeULL, 0xab8973b4f39b3591ULL},
    {0xcb7ddcdda26da269ULL, 0x566bd0a2308202f6ULL},
    {0xfe5d54150b090b03ULL, 0x2c06c4cabca283b3ULL},
    {0x9efa548d26e5a6e2ULL, 0x3b843afeb5e59250ULL},
    {0xc6b8e9b0709f109bULL, 0xca6549be635ef6e4ULL},
    {0xf867241c8cc6d4c1ULL, 0x3cfe9c2dfc36b49dULL},
    {0x9b407691d7fc44f9ULL, 0x861f219cbda230e2ULL},
    {0xc21094364dfb5637ULL, 0x67a6ea03ed0abd1bULL},
    {0xf294b943e17a2bc5ULL, 0xc190a484e84d6c62ULL},
    {0x979cf3ca6cec5b5bULL, 0x58fa66d3113063bdULL},
    {0xbd8430bd08277232ULL, 0xaf390087d57c7cacULL},
    {0xece53cec4a314ebeULL, 0x5b0740a9cadb9bd7ULL},
    {0x940f4613ae5ed137ULL, 0x78e4886a1ec94166ULL},
    {0xb913179899f68585ULL, 0xd71daa84a67b91c0ULL},
    {0xe757dd7ec07426e6ULL, 0xcce51525d01a7630ULL},
    {0x9096ea6f38489850ULL, 0xc00f2d37a21089deULL},
    {0xb4bca50b065abe64ULL, 0xf012f8858a94ac56ULL},
    {0xe1ebce4dc7f16dfcULL, 0x2c17b6a6ed39d76bULL},
    {0x8d3360f09cf6e4beULL, 0x9b8ed228544426a3ULL},
    {0xb080392cc4349dedULL, 0x427286b26955304cULL},
    {0xdca04777f541c568ULL, 0x130f285f03aa7c5fULL},
    {0x89e42caaf9491b61ULL, 0x0be9793b624a8dbbULL},
    {0xac5d37d5b79b623aULL, 0xcee3d78a3add312aULL},
    {0xd77485cb25823ac8ULL, 0x829ccd6cc9947d74ULL},
    {0x86a8d39ef77164bdULL, 0x51a20063fdfcce68ULL},
    {0xa8530886b54dbdecULL, 0x260a807cfd7c0203ULL},
    {0xd267caa862a12d67ULL, 0x2f8d209c3cdb0284ULL},
    {0x8380dea93da4bc61ULL, 0xbdb83461a608e192ULL},
    {0xa46116538d0deb79ULL, 0xad26417a0f8b19f7ULL},
    {0xcd795be870516657ULL, 0x986fd1d8936de074ULL},
    {0x806bd9714632dff7ULL, 0xff45e3275c24ac49ULL},
    {0xa086cfcd97bf97f4ULL, 0x7f175bf1332dd75bULL},
    {0xc8a883c0fdaf7df1ULL, 0x9edd32ed7ff94d32ULL},
    {0xfad2a4b13d1b5d6dULL, 0x86947fa8dff7a07eULL},
    {0x9cc3a6eec6311a64ULL, 0x341ccfc98bfac44fULL},
    {0xc3f490aa77bd60fdULL, 0x412403bbeef97563ULL},
    {0xf4f1b4d515acb93cULL, 0x116d04aaeab7d2bbULL},
    {0x991711052d8bf3c6ULL, 0x8ae422ead2b2e3b5ULL},
    {0xbf5cd54678eef0b7ULL, 0x2d9d2ba5875f9ca2ULL},
    {0xef340a98172aace5ULL, 0x7904768ee93783cbULL},
    {0x9580869f0e7aac0fULL, 0x2ba2ca1951c2b25fULL},
    {0xbae0a846d2195713ULL, 0x768b7c9fa6335ef6ULL},
    {0xe998d258869facd8ULL, 0xd42e5bc78fc036b4ULL},
    {0x91ff83775423cc07ULL, 0x849cf95cb9d82230ULL},
    {0xb67f6455292cbf09ULL, 0xe5c437b3e84e2abdULL},
    {0xe41f3d6a7377eecbULL, 0xdf3545a0e261b56cULL},
    {0x8e938662882af53fULL, 0xab814b848d7d1163ULL},
    {0xb23867fb2a35b28eULL, 0x16619e65b0dc55bcULL},
    {0xdec681f9f4c31f32ULL, 0x9bfa05ff1d136b2bULL},
    {0x8b3c113c38f9f37fULL, 0x217c43bf722c22fbULL},
    {0xae0b158b4738705fULL, 0x69db54af4eb72bbaULL},
    {0xd98ddaee19068c77ULL, 0xc45229db2264f6a8ULL},
    {0x87f8a8d4cfa417caULL, 0x1ab35a28f57f1a29ULL},
    {0xa9f6d30a038d1dbdULL, 0xa16030b332dee0b3ULL},
    {0xd47487cc8470652cULL, 0x89b83cdfff9698e0ULL},
    {0x84c8d4dfd2c63f3cULL, 0xd613260bffbe1f8cULL},
    {0xa5fb0a17c777cf0aULL, 0x0b97ef8effada76fULL},
    {0xcf79cc9db955c2cdULL, 0x8e7deb72bf99114bULL},
    {0x81ac1fe293d599c0ULL, 0x390eb327b7bfaacfULL},
    {0xa21727db38cb0030ULL, 0x47525ff1a5af9583ULL},
    {0xca9cf1d206fdc03cULL, 0x5926f7ee0f1b7ae3ULL},
    {0xfd442e4688bd304bULL, 0x6f70b5e992e2599cULL},
    {0x9e4a9cec15763e2fULL, 0x65a671b1fbcd7801ULL},
    {0xc5dd44271ad3cdbbULL, 0xbf100e1e7ac0d602ULL},
    {0xf7549530e188c129ULL, 0x2ed411a619710b83ULL},
    {0x9a94dd3e8cf578baULL, 0x7d448b07cfe6a731ULL},
    {0xc13a148e3032d6e8ULL, 0x1c95adc9c3e050feULL},
    {0xf18899b1bc3f8ca2ULL, 0x23bb193c34d8653eULL},
    {0x96f5600f15a7b7e6ULL, 0xd654efc5a1073f46ULL},
    {0xbcb2b812db11a5dfULL, 0x8bea2bb709490f18ULL},
    {0xebdf661791d60f57ULL, 0xeee4b6a4cb9b52deULL},
    {0x936b9fcebb25c996ULL, 0x354ef226ff4113cbULL},
    {0xb84687c269ef3bfcULL, 0xc2a2aeb0bf1158bdULL},
    {0xe65829b3046b0afbULL, 0xf34b5a5ceed5aeedULL},
    {0x8ff71a0fe2c2e6ddULL, 0xb80f187a15458d54ULL},
    {0xb3f4e093db73a094ULL, 0xa612de989a96f0a9ULL},
    {0xe0f218b8d25088b9ULL, 0xcf97963ec13cacd3ULL},
    {0x8c974f7383725574ULL, 0xe1bebde738c5ec04ULL},
    {0xafbd2350644eead0ULL, 0x1a2e6d6106f76705ULL},
    {0xdbac6c247d62a584ULL, 0x20ba08b948b540c6ULL},
    {0x894bc396ce5da773ULL, 0x94744573cd71487cULL},
    {0xab9eb47c81f51150ULL, 0xf99156d0c0cd9a9bULL},
    {0xd686619ba27255a3ULL, 0x37f5ac84f1010142ULL},
    {0x8613fd0145877586ULL, 0x42f98bd316a0a0c9ULL},
    {0xa798fc4196e952e8ULL, 0xd3b7eec7dc48c8fbULL},
    {0xd17f3b51fca3a7a1ULL, 0x08a5ea79d35afb3aULL},
    {0x82ef85133de648c5ULL, 0x6567b28c2418dd04ULL},
    {0xa3ab66580d5fdaf6ULL, 0x3ec19f2f2d1f1445ULL},
    {0xcc963fee10b7d1b4ULL, 0xce7206faf866d957ULL},
    {0xffbbcfe994e5c620ULL, 0x020e88b9b6808fadULL},
    {0x9fd561f1fd0f9bd4ULL, 0x01491574121059ccULL},
    {0xc7caba6e7c5382c9ULL, 0x019b5ad11694703fULL},
    {0xf9bd690a1b68637cULL, 0xc20231855c398c4fULL},
    {0x9c1661a651213e2eULL, 0xf9415ef359a3f7b1ULL},
    {0xc31bfa0fe5698db9ULL, 0xb791b6b0300cf59dULL},
    {0xf3e2f893dec3f127ULL, 0xa576245c3c103305ULL},
    {0x986ddb5c6b3a76b8ULL, 0x0769d6b9a58a1fe3ULL},
    {0xbe89523386091466ULL, 0x09444c680eeca7dcULL},
    {0xee2ba6c0678b5980ULL, 0x8b955f8212a7d1d3ULL},
    {0x94db483840b717f0ULL, 0x573d5bb14ba8e323ULL},
    {0xba121a4650e4ddecULL, 0x6d0cb29d9e931becULL},
    {0xe896a0d7e51e1567ULL, 0x884fdf450637e2e8ULL},
    {0x915e2486ef32cd61ULL, 0xf531eb8b23e2edd1ULL},
    {0xb5b5ada8aaff80b9ULL, 0xf27e666decdba945ULL},
    {0xe3231912d5bf60e7ULL, 0xef1e000968129396ULL},
    {0x8df5efabc5979c90ULL, 0x3572c005e10b9c3eULL},
    {0xb1736b96b6fd83b4ULL, 0x42cf7007594e834dULL},
    {0xddd0467c64bce4a1ULL, 0x53834c092fa22421ULL},
    {0x8aa22c0dbef60ee5ULL, 0x94320f85bdc55694ULL},
    {0xad4ab7112eb3929eULL, 0x793e93672d36ac39ULL},
    {0xd89d64d57a607745ULL, 0x178e3840f8845748ULL},
    {0x87625f056c7c4a8cULL, 0xeeb8e3289b52b68dULL},
    {0xa93af6c6c79b5d2eULL, 0x2a671bf2c2276430ULL},
    {0xd389b4787982347aULL, 0xb500e2ef72b13d3cULL},
    {0x843610cb4bf160ccULL, 0x31208dd5a7aec645ULL},
    {0xa54394fe1eedb8ffULL, 0x3d68b14b119a77d7ULL},
    {0xce947a3da6a9273fULL, 0x8cc2dd9dd60115cdULL},
    {0x811ccc668829b888ULL, 0xf7f9ca82a5c0ada0ULL},
    {0xa163ff802a3426a9ULL, 0x35f83d234f30d908ULL},
    {0xc9bcff6034c13053ULL, 0x03764c6c22fd0f4aULL},
    {0xfc2c3f3841f17c68ULL, 0x4453df872bbc531dULL},
    {0x9d9ba7832936edc1ULL, 0x2ab46bb47b55b3f2ULL},
    {0xc5029163f384a932ULL, 0xf56186a19a2b20eeULL},
    {0xf64335bcf065d37eULL, 0xb2b9e84a00b5e92aULL},
    {0x99ea0196163fa42fULL, 0xafb4312e4071b1baULL},
    {0xc06481fb9bcf8d3aULL, 0x1ba13d79d08e1e29ULL},
    {0xf07da27a82c37089ULL, 0xa2898cd844b1a5b3ULL},
    {0x964e858c91ba2656ULL, 0xc595f8072aef0790ULL},
    {0xbbe226efb628afebULL, 0x76fb7608f5aac974ULL},
    {0xeadab0aba3b2dbe6ULL, 0xd4ba538b33157bd1ULL},
    {0x92c8ae6b464fc970ULL, 0xc4f47436ffed6d62ULL},
    {0xb77ada0617e3bbccULL, 0xf6319144bfe8c8bbULL},
    {0xe55990879ddcaabeULL, 0x33bdf595efe2faeaULL},
    {0x8f57fa54c2a9eab7ULL, 0x6056b97db5eddcd2ULL},
    {0xb32df8e9f3546565ULL, 0xb86c67dd23695406ULL},
    {0xdff9772470297ebeULL, 0xa68781d46c43a908ULL},
    {0x8bfbea76c619ef37ULL, 0xa814b124c3aa49a5ULL},
    {0xaefae51477a06b04ULL, 0x1219dd6df494dc0eULL},
    {0xdab99e59958885c5ULL, 0x16a054c971ba1312ULL},
    {0x88b402f7fd75539cULL, 0xee2434fde7144bebULL},
    {0xaae103b5fcd2a882ULL, 0x29ad423d60d95ee6ULL},
    {0xd59944a37c0752a3ULL, 0xb41892ccb90fb6a0ULL},
    {0x857fcae62d8493a6ULL, 0x908f5bbff3a9d224ULL},
    {0xa6dfbd9fb8e5b88fULL, 0x34b332aff09446adULL},
    {0xd097ad07a71f26b3ULL, 0x81dfff5becb95858ULL},
    {0x825ecc24c8737830ULL, 0x712bff9973f3d737ULL},
    {0xa2f67f2dfa90563cULL, 0x8d76ff7fd0f0cd05ULL},
    {0xcbb41ef979346bcbULL, 0xb0d4bf5fc52d0046ULL},
    {0xfea126b7d78186bdULL, 0x1d09ef37b6784057ULL},
    {0x9f24b832e6b0f437ULL, 0xf2263582d20b2836ULL},
    {0xc6ede63fa05d3144ULL, 0x6eafc2e3868df244ULL},
    {0xf8a95fcf88747d95ULL, 0x8a5bb39c68316ed5ULL},
    {0x9b69dbe1b548ce7dULL, 0x36795041c11ee545ULL},
    {0xc24452da229b021cULL, 0x0417a45231669e97ULL},
    {0xf2d56790ab41c2a3ULL, 0x051d8d66bdc0463cULL},
    {0x97c560ba6b0919a6ULL, 0x2332786036982be5ULL},
    {0xbdb6b8e905cb6010ULL, 0xabff1678443e36dfULL},
    {0xed246723473e3814ULL, 0xd6fedc16554dc497ULL},
    {0x9436c0760c86e30cULL, 0x065f498df5509adeULL},
    {0xb94470938fa89bcfULL, 0x07f71bf172a4c196ULL},
    {0xe7958cb87392c2c3ULL, 0x49f4e2edcf4df1fbULL},
    {0x90bd77f3483bb9baULL, 0x4e390dd4a190b73dULL},
    {0xb4ecd5f01a4aa829ULL, 0xe1c75149c9f4e50cULL},
    {0xe2280b6c20dd5233ULL, 0xda39259c3c721e4fULL},
    {0x8d590723948a5360ULL, 0xa863b781a5c752f1ULL},
    {0xb0af48ec79ace838ULL, 0xd27ca5620f3927aeULL},
    {0xdcdb1b2798182245ULL, 0x071bceba9307719aULL},
    {0x8a08f0f8bf0f156cULL, 0xe47161349be4a700ULL},
    {0xac8b2d36eed2dac6ULL, 0x1d8db981c2ddd0c0ULL},
    {0xd7adf884aa879178ULL, 0xa4f127e2339544f0ULL},
    {0x86ccbb52ea94baebULL, 0x6716b8ed603d4b16ULL},
    {0xa87fea27a539e9a6ULL, 0xc0dc6728b84c9ddbULL},
    {0xd29fe4b18e88640fULL, 0x711380f2e65fc552ULL},
    {0x83a3eeeef9153e8aULL, 0xe6ac3097cffbdb53ULL},
    {0xa48ceaaab75a8e2cULL, 0xa0573cbdc3fad228ULL},
    {0xcdb02555653131b7ULL, 0xc86d0bed34f986b2ULL},
    {0x808e17555f3ebf12ULL, 0x1d442774411bf42fULL},
    {0xa0b19d2ab70e6ed7ULL, 0xa49531515162f13bULL},
    {0xc8de047564d20a8cULL, 0x0dba7da5a5bbad8aULL},
    {0xfb158592be068d2fULL, 0x11291d0f0f2a98edULL},
    {0x9ced737bb6c4183eULL, 0xaab9b229697a9f94ULL},
    {0xc428d05aa4751e4dULL, 0x55681eb3c3d94779ULL},
    {0xf53304714d9265e0ULL, 0x2ac22660b4cf9957ULL},
    {0x993fe2c6d07b7facULL, 0x1ab957fc7101bfd6ULL},
    {0xbf8fdb78849a5f97ULL, 0x2167adfb8d422fccULL},
    {0xef73d256a5c0f77dULL, 0x69c1997a7092bbbfULL},
    {0x95a8637627989aaeULL, 0x2218ffec865bb557ULL},
    {0xbb127c53b17ec15aULL, 0xaa9f3fe7a7f2a2adULL},
    {0xe9d71b689dde71b0ULL, 0x55470fe191ef4b59ULL},
    {0x9226712162ab070eULL, 0x354c69ecfb358f17ULL},
    {0xb6b00d69bb55c8d2ULL, 0xc29f84683a02f2ddULL},
    {0xe45c10c42a2b3b06ULL, 0x734765824883af95ULL},
    {0x8eb98a7a9a5b04e4ULL, 0x880c9f716d524dbdULL},
    {0xb267ed1940f1c61dULL, 0xaa0fc74dc8a6e12cULL},
    {0xdf01e85f912e37a4ULL, 0x9493b9213ad09977ULL},
    {0x8b61313bbabce2c7ULL, 0xdcdc53b4c4c25feaULL},
    {0xae397d8aa96c1b78ULL, 0x541368a1f5f2f7e5ULL},
    {0xd9c7dced53c72256ULL, 0x691842ca736fb5deULL},
    {0x881cea14545c7576ULL, 0x81af29be8825d1abULL},
    {0xaa242499697392d3ULL, 0x221af42e2a2f4616ULL},
    {0xd4ad2dbfc3d07788ULL, 0x6aa1b139b4bb179bULL},
    {0x84ec3c97da624ab5ULL, 0x42a50ec410f4eec1ULL},
    {0xa6274bbdd0fadd62ULL, 0x134e527515322a71ULL},
    {0xcfb11ead453994bbULL, 0x9821e7125a7eb50dULL},
    {0x81ceb32c4b43fcf5ULL, 0x7f15306b788f3128ULL},
    {0xa2425ff75e14fc32ULL, 0x5eda7c8656b2fd72ULL},
    {0xcad2f7f5359a3b3fULL, 0xf6911ba7ec5fbccfULL},
    {0xfd87b5f28300ca0eULL, 0x74356291e777ac03ULL},
    {0x9e74d1b791e07e49ULL, 0x88a15d9b30aacb82ULL},
    {0xc612062576589ddbULL, 0x6ac9b501fcd57e62ULL},
    {0xf79687aed3eec552ULL, 0xc57c22427c0addfbULL},
    {0x9abe14cd44753b53ULL, 0x3b6d95698d86cabdULL},
    {0xc16d9a0095928a28ULL, 0x8a48fac3f0e87d6cULL},
    {0xf1c90080baf72cb2ULL, 0xacdb3974ed229cc7ULL},
    {0x971da05074da7befULL, 0x2c0903e91435a1fcULL},
    {0xbce5086492111aebULL, 0x770b44e359430a7bULL},
    {0xec1e4a7db69561a6ULL, 0xd4ce161c2f93cd1aULL},
    {0x9392ee8e921d5d08ULL, 0xc500cdd19dbc6030ULL},
    {0xb877aa3236a4b44aULL, 0xf6410146052b783dULL},
    {0xe69594bec44de15cULL, 0xb3d141978676564cULL},
    {0x901d7cf73ab0acdaULL, 0xf062c8feb409f5efULL},
    {0xb424dc35095cd810ULL, 0xac7b7b3e610c736bULL},
    {0xe12e13424bb40e14ULL, 0xd79a5a0df94f9046ULL},
    {0x8cbccc096f5088ccULL, 0x06c07848bbd1ba2cULL},
    {0xafebff0bcb24aaffULL, 0x0870965aeac628b7ULL},
    {0xdbe6fecebdedd5bfULL, 0x4a8cbbf1a577b2e4ULL},
    {0x89705f4136b4a598ULL, 0xce97f577076acfcfULL},
    {0xabcc77118461cefdULL, 0x023df2d4c94583c2ULL},
    {0xd6bf94d5e57a42bdULL, 0xc2cd6f89fb96e4b3ULL},
    {0x8637bd05af6c69b6ULL, 0x59c065b63d3e4ef0ULL},
    {0xa7c5ac471b478424ULL, 0xf0307f23cc8de2acULL},
    {0xd1b71758e219652cULL, 0x2c3c9eecbfb15b57ULL},
    {0x83126e978d4fdf3cULL, 0x9ba5e353f7ced916ULL},
    {0xa3d70a3d70a3d70bULL, 0xc28f5c28f5c28f5cULL},
    {0xcccccccccccccccdULL, 0x3333333333333333ULL},
    {0x8000000000000000ULL, 0x0000000000000000ULL},
    {0xa000000000000000ULL, 0x0000000000000000ULL},
    {0xc800000000000000ULL, 0x0000000000000000ULL},
    {0xfa00000000000000ULL, 0x0000000000000000ULL},
    {0x9c40000000000000ULL, 0x0000000000000000ULL},
    {0xc350000000000000ULL, 0x0000000000000000ULL},
    {0xf424000000000000ULL, 0x0000000000000000ULL},
    {0x9896800000000000ULL, 0x0000000000000000ULL},
    {0xbebc200000000000ULL, 0x0000000000000000ULL},
    {0xee6b280000000000ULL, 0x0000000000000000ULL},
    {0x9502f90000000000ULL, 0x0000000000000000ULL},
    {0xba43b74000000000ULL, 0x0000000000000000ULL},
    {0xe8d4a51000000000ULL, 0x0000000000000000ULL},
    {0x9184e72a00000000ULL, 0x0000000000000000ULL},
    {0xb5e620f480000000ULL, 0x0000000000000000ULL},
    {0xe35fa931a0000000ULL, 0x0000000000000000ULL},
    {0x8e1bc9bf04000000ULL, 0x0000000000000000ULL},
    {0xb1a2bc2ec5000000ULL, 0x0000000000000000ULL},
    {0xde0b6b3a76400000ULL, 0x0000000000000000ULL},
    {0x8ac7230489e80000ULL, 0x0000000000000000ULL},
    {0xad78ebc5ac620000ULL, 0x0000000000000000ULL},
    {0xd8d726b7177a8000ULL, 0x0000000000000000ULL},
    {0x878678326eac9000ULL, 0x0000000000000000ULL},
    {0xa968163f0a57b400ULL, 0x0000000000000000ULL},
    {0xd3c21bcecceda100ULL, 0x0000000000000000ULL},
    {0x84595161401484a0ULL, 0x0000000000000000ULL},
    {0xa56fa5b99019a5c8ULL, 0x0000000000000000ULL},
    {0xcecb8f27f4200f3aULL, 0x0000000000000000ULL},
    {0x813f3978f8940985ULL, 0xc000000000000000ULL},
    {0xa18f07d736b90be6ULL, 0xb000000000000000ULL},
    {0xc9f2c9cd04674edfULL, 0x5c00000000000000ULL},
    {0xfc6f7c4045812297ULL, 0xb300000000000000ULL},
    {0x9dc5ada82b70b59eULL, 0x0fe0000000000000ULL},
    {0xc5371912364ce306ULL, 0x93d8000000000000ULL},
    {0xf684df56c3e01bc7ULL, 0x38ce000000000000ULL},
    {0x9a130b963a6c115dULL, 0xc380c00000000000ULL},
    {0xc097ce7bc90715b4ULL, 0xb460f00000000000ULL},
    {0xf0bdc21abb48db21ULL, 0xe1792c0000000000ULL},
    {0x96769950b50d88f5ULL, 0xecebbb8000000000ULL},
    {0xbc143fa4e250eb32ULL, 0xe826aa6000000000ULL},
    {0xeb194f8e1ae525feULL, 0xa23054f800000000ULL},
    {0x92efd1b8d0cf37bfULL, 0xa55e351b00000000ULL},
    {0xb7abc627050305aeULL, 0x0eb5c261c0000000ULL},
    {0xe596b7b0c643c71aULL, 0x926332fa30000000ULL},
    {0x8f7e32ce7bea5c70ULL, 0x1b7dffdc5e000000ULL},
    {0xb35dbf821ae4f38cULL, 0x225d7fd375800000ULL},
    {0xe0352f62a19e306fULL, 0x2af4dfc852e00000ULL},
    {0x8c213d9da502de46ULL, 0xbad90bdd33cc0000ULL},
    {0xaf298d050e4395d7ULL, 0x698f4ed480bf0000ULL},
    {0xdaf3f04651d47b4dULL, 0xc3f32289a0eec000ULL},
    {0x88d8762bf324cd10ULL, 0x5a77f59604953800ULL},
    {0xab0e93b6efee0054ULL, 0x7115f2fb85ba8600ULL},
    {0xd5d238a4abe98069ULL, 0x8d5b6fba67292780ULL},
    {0x85a36366eb71f042ULL, 0xb85925d48079b8b0ULL},
    {0xa70c3c40a64e6c52ULL, 0x666f6f49a09826dcULL},
    {0xd0cf4b50cfe20766ULL, 0x000b4b1c08be3093ULL},
    {0x82818f1281ed44a0ULL, 0x40070ef18576de5bULL},
    {0xa321f2d7226895c8ULL, 0x5008d2ade6d495f2ULL},
    {0xcbea6f8ceb02bb3aULL, 0x640b07596089bb6fULL},
    {0xfee50b7025c36a09ULL, 0xfd0dc92fb8ac2a4bULL},
    {0x9f4f2726179a2246ULL, 0xfe289dbdd36b9a6fULL},
    {0xc722f0ef9d80aad7ULL, 0xbdb2c52d4846810aULL},
    {0xf8ebad2b84e0d58cULL, 0x2d1f76789a58214dULL},
    {0x9b934c3b330c8578ULL, 0x9c33aa0b607714d0ULL},
    {0xc2781f49ffcfa6d6ULL, 0xc340948e3894da04ULL},
    {0xf316271c7fc3908bULL, 0x7410b9b1c6ba1085ULL},
    {0x97edd871cfda3a57ULL, 0x688a740f1c344a53ULL},
    {0xbde94e8e43d0c8edULL, 0xc2ad1112e3415ce8ULL},
    {0xed63a231d4c4fb28ULL, 0xb35855579c11b422ULL},
    {0x945e455f24fb1cf9ULL, 0x70173556c18b1095ULL},
    {0xb975d6b6ee39e437ULL, 0x4c1d02ac71edd4bbULL},
    {0xe7d34c64a9c85d45ULL, 0x9f2443578e6949e9ULL},
    {0x90e40fbeea1d3a4bULL, 0x4376aa16b901ce32ULL},
    {0xb51d13aea4a488deULL, 0x9454549c674241beULL},
    {0xe264589a4dcdab15ULL, 0x396969c38112d22eULL},
    {0x8d7eb76070a08aedULL, 0x03e1e21a30abc35dULL},
    {0xb0de65388cc8ada9ULL, 0xc4da5aa0bcd6b434ULL},
    {0xdd15fe86affad913ULL, 0xb610f148ec0c6141ULL},
    {0x8a2dbf142dfcc7acULL, 0x91ca96cd9387bcc8ULL},
    {0xacb92ed9397bf997ULL, 0xb63d3c80f869abfbULL},
    {0xd7e77a8f87daf7fcULL, 0x23cc8ba1368416f9ULL},
    {0x86f0ac99b4e8dafeULL, 0x965fd744c2128e5cULL},
    {0xa8acd7c0222311bdULL, 0x3bf7cd15f29731f3ULL},
    {0xd2d80db02aabd62cULL, 0x0af5c05b6f3cfe6fULL},
    {0x83c7088e1aab65dcULL, 0x86d9983925861f05ULL},
    {0xa4b8cab1a1563f53ULL, 0xa88ffe476ee7a6c7ULL},
    {0xcde6fd5e09abcf27ULL, 0x12b3fdd94aa19079ULL},
    {0x80b05e5ac60b6179ULL, 0xabb07ea7cea4fa4bULL},
    {0xa0dc75f1778e39d7ULL, 0x969c9e51c24e38deULL},
    {0xc913936dd571c84dULL, 0xfc43c5e632e1c716ULL},
    {0xfb5878494ace3a60ULL, 0xfb54b75fbf9a38dcULL},
    {0x9d174b2dcec0e47cULL, 0x9d14f29bd7c06389ULL},
    {0xc45d1df942711d9bULL, 0xc45a2f42cdb07c6bULL},
    {0xf5746577930d6501ULL, 0x3570bb13811c9b86ULL},
    {0x9968bf6abbe85f21ULL, 0x816674ec30b1e134ULL},
    {0xbfc2ef456ae276e9ULL, 0x61c012273cde5981ULL},
    {0xefb3ab16c59b14a3ULL, 0x3a3016b10c15efe1ULL},
    {0x95d04aee3b80ece6ULL, 0x445e0e2ea78db5edULL},
    {0xbb445da9ca612820ULL, 0xd57591ba51712368ULL},
    {0xea1575143cf97227ULL, 0x0ad2f628e5cd6c42ULL},
    {0x924d692ca61be759ULL, 0xa6c3d9d98fa063a9ULL},
    {0xb6e0c377cfa2e12fULL, 0x9074d04ff3887c93ULL},
    {0xe498f455c38b997bULL, 0xf4920463f06a9bb8ULL},
    {0x8edf98b59a373fedULL, 0xb8db42be7642a153ULL},
    {0xb2977ee300c50fe8ULL, 0xa712136e13d349a8ULL},
    {0xdf3d5e9bc0f653e2ULL, 0xd0d6984998c81c12ULL},
    {0x8b865b215899f46dULL, 0x42861f2dff7d118bULL},
    {0xae67f1e9aec07188ULL, 0x1327a6f97f5c55eeULL},
    {0xda01ee641a708deaULL, 0x17f190b7df336b6aULL},
    {0x884134fe908658b3ULL, 0xcef6fa72eb802322ULL},
    {0xaa51823e34a7eedfULL, 0x42b4b90fa6602beaULL},
    {0xd4e5e2cdc1d1ea97ULL, 0x9361e7538ff836e5ULL},
    {0x850fadc09923329fULL, 0xfc1d309439fb224fULL},
    {0xa6539930bf6bff46ULL, 0x7b247cb94879eae3ULL},
    {0xcfe87f7cef46ff17ULL, 0x19ed9be79a98659cULL},
    {0x81f14fae158c5f6fULL, 0xb0348170c09f3f81ULL},
    {0xa26da3999aef774aULL, 0x1c41a1ccf0c70f62ULL},
    {0xcb090c8001ab551dULL, 0xa3520a402cf8d33aULL},
    {0xfdcb4fa002162a64ULL, 0x8c268cd038370809ULL},
    {0x9e9f11c4014dda7fULL, 0xd798180223226505ULL},
    {0xc646d63501a1511eULL, 0x4d7e1e02abeafe47ULL},
    {0xf7d88bc24209a566ULL, 0xe0dda58356e5bdd9ULL},
    {0x9ae7575969460760ULL, 0xcc8a8772164f96a7ULL},
    {0xc1a12d2fc3978938ULL, 0xffad294e9be37c51ULL},
    {0xf209787bb47d6b85ULL, 0x3f9873a242dc5b65ULL},
    {0x9745eb4d50ce6333ULL, 0x07bf484569c9b91fULL},
    {0xbd176620a501fc00ULL, 0x49af1a56c43c2767ULL},
    {0xec5d3fa8ce427b00ULL, 0x5c1ae0ec754b3141ULL},
    {0x93ba47c980e98ce0ULL, 0x3990cc93c94efec8ULL},
    {0xb8a8d9bbe123f018ULL, 0x47f4ffb8bba2be7bULL},
    {0xe6d3102ad96cec1eULL, 0x59f23fa6ea8b6e1aULL},
    {0x9043ea1ac7e41393ULL, 0x783767c8529724d0ULL},
    {0xb454e4a179dd1878ULL, 0xd64541ba673cee04ULL},
    {0xe16a1dc9d8545e95ULL, 0x0bd69229010c2985ULL},
    {0x8ce2529e2734bb1eULL, 0xe7661b59a0a799f3ULL},
    {0xb01ae745b101e9e5ULL, 0xa13fa23008d18070ULL},
    {0xdc21a1171d42645eULL, 0x898f8abc0b05e08cULL},
    {0x899504ae72497ebbULL, 0x95f9b6b586e3ac57ULL},
    {0xabfa45da0edbde6aULL, 0xfb782462e89c976dULL},
    {0xd6f8d7509292d604ULL, 0xba562d7ba2c3bd49ULL},
    {0x865b86925b9bc5c3ULL, 0xf475dc6d45ba564dULL},
    {0xa7f26836f282b733ULL, 0x719353889728ebe1ULL},
    {0xd1ef0244af236500ULL, 0xcdf8286abcf326d9ULL},
    {0x8335616aed761f20ULL, 0x80bb1942b617f847ULL},
    {0xa402b9c5a8d3a6e8ULL, 0xa0e9df93639df659ULL},
    {0xcd036837130890a2ULL, 0xc92457783c8573f0ULL},
    {0x802221226be55a65ULL, 0x3db6b6ab25d36876ULL},
    {0xa02aa96b06deb0feULL, 0x0d246455ef484293ULL},
    {0xc83553c5c8965d3eULL, 0x906d7d6b6b1a5338ULL},
    {0xfa42a8b73abbf48dULL, 0x3488dcc645e0e806ULL},
    {0x9c69a97284b578d8ULL, 0x00d589fbebac9104ULL},
    {0xc38413cf25e2d70eULL, 0x010aec7ae697b545ULL},
    {0xf46518c2ef5b8cd2ULL, 0x814da799a03da296ULL},
    {0x98bf2f79d5993803ULL, 0x10d088c00426859eULL},
    {0xbeeefb584aff8604ULL, 0x5504aaf005302705ULL},
    {0xeeaaba2e5dbf6785ULL, 0x6a45d5ac067c30c7ULL},
    {0x952ab45cfa97a0b3ULL, 0x226ba58b840d9e7cULL},
    {0xba756174393d88e0ULL, 0x6b068eee6511061bULL},
    {0xe912b9d1478ceb18ULL, 0x85c832a9fe5547a2ULL},
    {0x91abb422ccb812efULL, 0x539d1faa3ef54cc5ULL},
    {0xb616a12b7fe617abULL, 0xa8846794ceb29ff6ULL},
    {0xe39c49765fdf9d95ULL, 0x12a5817a025f47f4ULL},
    {0x8e41ade9fbebc27eULL, 0xeba770ec417b8cf8ULL},
    {0xb1d219647ae6b31dULL, 0xa6914d2751da7037ULL},
    {0xde469fbd99a05fe4ULL, 0x9035a07126510c44ULL},
    {0x8aec23d680043befULL, 0xda218446b7f2a7abULL},
    {0xada72ccc20054aeaULL, 0x50a9e55865ef5195ULL},
    {0xd910f7ff28069da5ULL, 0xe4d45eae7f6b25fbULL},
    {0x87aa9aff79042287ULL, 0x6f04bb2d0fa2f7bdULL},
    {0xa99541bf57452b29ULL, 0xcac5e9f8538bb5acULL},
    {0xd3fa922f2d1675f3ULL, 0xbd776476686ea317ULL},
    {0x847c9b5d7c2e09b8ULL, 0x966a9eca014525eeULL},
    {0xa59bc234db398c26ULL, 0xbc05467c81966f6aULL},
    {0xcf02b2c21207ef2fULL, 0x6b06981ba1fc0b44ULL},
    {0x8161afb94b44f57eULL, 0xe2e41f11453d870aULL},
    {0xa1ba1ba79e1632ddULL, 0x9b9d26d5968ce8cdULL},
    {0xca28a291859bbf94ULL, 0x8284708afc302301ULL},
    {0xfcb2cb35e702af79ULL, 0xa3258cadbb3c2bc1ULL},
    {0x9defbf01b061adacULL, 0xc5f777ec95059b58ULL},
    {0xc56baec21c7a1917ULL, 0xf77555e7ba47022fULL},
    {0xf6c69a72a3989f5cULL, 0x7552ab61a8d8c2baULL},
    {0x9a3c2087a63f639aULL, 0xc953ab1d098779b4ULL},
    {0xc0cb28a98fcf3c80ULL, 0x7ba895e44be95822ULL},
    {0xf0fdf2d3f3c30ba0ULL, 0x9a92bb5d5ee3ae2aULL},
    {0x969eb7c47859e744ULL, 0x609bb51a5b4e4cdaULL},
    {0xbc4665b596706115ULL, 0x78c2a260f221e011ULL},
    {0xeb57ff22fc0c795aULL, 0x56f34af92eaa5815ULL},
    {0x9316ff75dd87cbd9ULL, 0xf6580edbbd2a770dULL},
    {0xb7dcbf5354e9becfULL, 0xf3ee1292ac7514d0ULL},
    {0xe5d3ef282a242e82ULL, 0x70e9973757925a05ULL},
    {0x8fa475791a569d11ULL, 0x0691fe8296bb7843ULL},
    {0xb38d92d760ec4456ULL, 0xc8367e233c6a5653ULL},
    {0xe070f78d3927556bULL, 0x7a441dac0b84ebe8ULL},
    {0x8c469ab843b89563ULL, 0x6c6a928b87331371ULL},
    {0xaf58416654a6babcULL, 0xc785372e68ffd84dULL},
    {0xdb2e51bfe9d0696bULL, 0xf96684fa033fce61ULL},
    {0x88fcf317f22241e3ULL, 0xbbe0131c4207e0fcULL},
    {0xab3c2fddeeaad25bULL, 0x2ad817e35289d93cULL},
    {0xd60b3bd56a5586f2ULL, 0x758e1ddc272c4f8bULL},
    {0x85c7056562757457ULL, 0x0978d2a9987bb1b6ULL},
    {0xa738c6bebb12d16dULL, 0x4bd70753fe9a9e24ULL},
    {0xd106f86e69d785c8ULL, 0x1eccc928fe4145adULL},
    {0x82a45b450226b39dULL, 0x133ffdb99ee8cb8cULL},
    {0xa34d721642b06085ULL, 0xd80ffd2806a2fe6fULL},
    {0xcc20ce9bd35c78a6ULL, 0xce13fc72084bbe0bULL},
    {0xff290242c83396cfULL, 0x8198fb8e8a5ead8eULL},
    {0x9f79a169bd203e42ULL, 0xf0ff9d39167b2c79ULL},
    {0xc75809c42c684dd2ULL, 0xad3f84875c19f797ULL},
    {0xf92e0c3537826146ULL, 0x588f65a93320757dULL},
    {0x9bbcc7a142b17cccULL, 0x77599f89bff4496eULL},
    {0xc2abf989935ddbffULL, 0x9530076c2ff15bcaULL},
    {0xf356f7ebf83552ffULL, 0xfa7c09473bedb2bcULL},
    {0x98165af37b2153dfULL, 0x3c8d85cc85748fb5ULL},
    {0xbe1bf1b059e9a8d7ULL, 0x8bb0e73fa6d1b3a3ULL},
    {0xeda2ee1c7064130dULL, 0xee9d210f9086208cULL},
    {0x9485d4d1c63e8be8ULL, 0x752234a9ba53d457ULL},
    {0xb9a74a0637ce2ee2ULL, 0x926ac1d428e8c96dULL},
    {0xe8111c87c5c1ba9aULL, 0x370572493322fbc8ULL},
    {0x910ab1d4db9914a1ULL, 0xe263676dbff5dd5dULL},
    {0xb54d5e4a127f59c9ULL, 0xdafc41492ff354b4ULL},
    {0xe2a0b5dc971f303bULL, 0xd1bb519b7bf029e2ULL},
    {0x8da471a9de737e25ULL, 0xa31513012d761a2dULL},
    {0xb10d8e1456105daeULL, 0x8bda57c178d3a0b8ULL},
    {0xdd50f1996b947519ULL, 0x2ed0edb1d70888e6ULL},
    {0x8a5296ffe33cc930ULL, 0x7d42948f26655590ULL},
    {0xace73cbfdc0bfb7cULL, 0x9c9339b2effeaaf4ULL},
    {0xd8210befd30efa5bULL, 0xc3b8081fabfe55b1ULL},
    {0x8714a775e3e95c79ULL, 0x9a530513cb7ef58eULL},
    {0xa8d9d1535ce3b397ULL, 0x80e7c658be5eb2f2ULL},
    {0xd31045a8341ca07dULL, 0xe121b7eeedf65fafULL},
    {0x83ea2b892091e44eULL, 0x6cb512f554b9fbcdULL},
    {0xa4e4b66b68b65d61ULL, 0x07e257b2a9e87ac0ULL},
    {0xce1de40642e3f4baULL, 0xc9daed9f54629971ULL},
    {0x80d2ae83e9ce78f4ULL, 0x3e28d48394bd9fe6ULL},
    {0xa1075a24e4421731ULL, 0x4db309a479ed07e0ULL},
    {0xc94930ae1d529cfdULL, 0x211fcc0d986849d8ULL},
    {0xfb9b7cd9a4a7443dULL, 0xe967bf10fe825c4eULL},
    {0x9d412e0806e88aa6ULL, 0x71e0d76a9f1179b1ULL},
    {0xc491798a08a2ad4fULL, 0x0e590d4546d5d81dULL},
    {0xf5b5d7ec8acb58a3ULL, 0x51ef5096988b4e24ULL},
    {0x9991a6f3d6bf1766ULL, 0x5335925e1f5710d6ULL},
    {0xbff610b0cc6edd40ULL, 0xe802f6f5a72cd50cULL},
    {0xeff394dcff8a948fULL, 0x2203b4b310f80a4fULL},
    {0x95f83d0a1fb69cdaULL, 0xb54250efea9b0671ULL},
    {0xbb764c4ca7a44410ULL, 0x6292e52be541c80eULL},
    {0xea53df5fd18d5514ULL, 0x7b379e76de923a12ULL},
    {0x92746b9be2f8552dULL, 0xcd02c30a4b1b644bULL},
    {0xb7118682dbb66a78ULL, 0xc04373ccdde23d5eULL},
    {0xe4d5e82392a40516ULL, 0xf05450c0155accb5ULL},
    {0x8f05b1163ba6832eULL, 0xd634b2780d58bff1ULL},
    {0xb2c71d5bca9023f9ULL, 0x8bc1df1610aeefedULL},
    {0xdf78e4b2bd342cf7ULL, 0x6eb256db94daabe9ULL},
    {0x8bab8eefb6409c1bULL, 0xe52f76493d08ab71ULL},
    {0xae9672aba3d0c321ULL, 0x5e7b53db8c4ad64eULL},
    {0xda3c0f568cc4f3e9ULL, 0x361a28d26f5d8be1ULL},
    {0x8865899617fb1872ULL, 0x81d05983859a776dULL},
    {0xaa7eebfb9df9de8eULL, 0x22446fe467011548ULL},
    {0xd51ea6fa85785632ULL, 0xaad58bdd80c15a9aULL},
    {0x8533285c936b35dfULL, 0x2ac5776a7078d8a0ULL},
    {0xa67ff273b8460357ULL, 0x7576d5450c970ec8ULL},
    {0xd01fef10a657842dULL, 0xd2d48a964fbcd27aULL},
    {0x8213f56a67f6b29cULL, 0x63c4d69df1d6038cULL},
    {0xa298f2c501f45f43ULL, 0x7cb60c456e4b8470ULL},
    {0xcb3f2f7642717714ULL, 0xdbe38f56c9de658cULL},
    {0xfe0efb53d30dd4d8ULL, 0x12dc732c7c55feefULL},
    {0x9ec95d1463e8a507ULL, 0x0bc9c7fbcdb5bf55ULL},
    {0xc67bb4597ce2ce49ULL, 0x4ebc39fac1232f2aULL},
    {0xf81aa16fdc1b81dbULL, 0x226b4879716bfaf5ULL},
    {0x9b10a4e5e9913129ULL, 0x35830d4be6e37cd9ULL},
    {0xc1d4ce1f63f57d73ULL, 0x02e3d09ee09c5c0fULL},
    {0xf24a01a73cf2dcd0ULL, 0x439cc4c698c37313ULL},
    {0x976e41088617ca02ULL, 0x2a41fafc1f7a27ecULL},
    {0xbd49d14aa79dbc83ULL, 0xb4d279bb2758b1e7ULL},
    {0xec9c459d51852ba3ULL, 0x22071829f12ede61ULL},
    {0x93e1ab8252f33b46ULL, 0x35446f1a36bd4afcULL},
    {0xb8da1662e7b00a18ULL, 0xc2958ae0c46c9dbcULL},
    {0xe7109bfba19c0c9eULL, 0xf33aed98f587c52bULL},
    {0x906a617d450187e3ULL, 0xd804d47f9974db3aULL},
    {0xb484f9dc9641e9dbULL, 0x4e06099f7fd21209ULL},
    {0xe1a63853bbd26452ULL, 0xa1878c075fc6968cULL},
    {0x8d07e33455637eb3ULL, 0x24f4b7849bdc1e17ULL},
    {0xb049dc016abc5e60ULL, 0x6e31e565c2d3259dULL},
    {0xdc5c5301c56b75f8ULL, 0x89be5ebf3387ef04ULL},
    {0x89b9b3e11b6329bbULL, 0x5616fb378034f562ULL},
    {0xac2820d9623bf42aULL, 0xab9cba05604232bbULL},
    {0xd732290fbacaf134ULL, 0x5683e886b852bf6aULL},
    {0x867f59a9d4bed6c1ULL, 0xb61271543333b7a2ULL},
    {0xa81f301449ee8c71ULL, 0xa3970da94000a58bULL},
    {0xd226fc195c6a2f8dULL, 0x8c7cd1139000ceeeULL},
    {0x83585d8fd9c25db8ULL, 0x37ce02ac3a008154ULL},
    {0xa42e74f3d032f526ULL, 0x45c183574880a1aaULL},
    {0xcd3a1230c43fb270ULL, 0xd731e42d1aa0ca14ULL},
    {0x80444b5e7aa7cf86ULL, 0x867f2e9c30a47e4cULL},
    {0xa0555e361951c367ULL, 0x281efa433ccd9de0ULL},
    {0xc86ab5c39fa63441ULL, 0x7226b8d40c010558ULL},
    {0xfa856334878fc151ULL, 0x4eb067090f0146aeULL},
    {0x9c935e00d4b9d8d3ULL, 0x912e4065a960cc2cULL},
    {0xc3b8358109e84f08ULL, 0xf579d07f13b8ff37ULL},
    {0xf4a642e14c6262c9ULL, 0x32d8449ed8a73f05ULL},
    {0x98e7e9cccfbd7dbeULL, 0x7fc72ae347688763ULL},
    {0xbf21e44003acdd2dULL, 0x1fb8f59c1942a93cULL},
    {0xeeea5d5004981479ULL, 0xe7a733031f93538bULL},
    {0x95527a5202df0cccULL, 0xf0c87fe1f3bc1437ULL},
    {0xbaa718e68396cffeULL, 0x2cfa9fda70ab1945ULL},
    {0xe950df20247c83feULL, 0xb83947d10cd5df96ULL},
    {0x91d28b7416cdd27fULL, 0xb323cce2a805abbeULL},
    {0xb6472e511c81471eULL, 0x1fecc01b520716adULL},
    {0xe3d8f9e563a198e6ULL, 0xa7e7f0222688dc59ULL},
    {0x8e679c2f5e44ff90ULL, 0xa8f0f615581589b7ULL},
    {0xb201833b35d63f74ULL, 0xd32d339aae1aec25ULL},
    {0xde81e40a034bcf50ULL, 0x07f8808159a1a72eULL},
    {0x8b112e86420f6192ULL, 0x04fb5050d805087dULL},
    {0xadd57a27d29339f7ULL, 0x863a24650e064a9cULL},
    {0xd94ad8b1c7380875ULL, 0xe7c8ad7e5187dd43ULL},
    {0x87cec76f1c830549ULL, 0x70dd6c6ef2f4ea4aULL},
    {0xa9c2794ae3a3c69bULL, 0x4d14c78aafb224ddULL},
    {0xd433179d9c8cb842ULL, 0xa059f96d5b9eae14ULL},
    {0x849feec281d7f329ULL, 0x24383be459432cccULL},
    {0xa5c7ea73224deff4ULL, 0xed464add6f93f7ffULL},
    {0xcf39e50feae16bf0ULL, 0x2897dd94cb78f5ffULL},
    {0x81842f29f2cce376ULL, 0x195eea7cff2b99bfULL},
    {0xa1e53af46f801c54ULL, 0x9fb6a51c3ef6802fULL},
    {0xca5e89b18b602369ULL, 0xc7a44e634eb4203bULL},
    {0xfcf62c1dee382c43ULL, 0xb98d61fc2261284aULL},
    {0x9e19db92b4e31baaULL, 0x93f85d3d957cb92eULL},
    {0xc5a05277621be294ULL, 0x38f6748cfadbe77aULL},
    {0xf70867153aa2db39ULL, 0x473411b03992e158ULL},
    {0x9a65406d44a5c904ULL, 0x8c808b0e23fbccd7ULL},
    {0xc0fe908895cf3b45ULL, 0xafa0add1acfac00dULL},
    {0xf13e34aabb430a16ULL, 0x9b88d94618397010ULL},
    {0x96c6e0eab509e64eULL, 0xa13587cbcf23e60aULL},
    {0xbc789925624c5fe1ULL, 0x4982e9bec2ecdf8dULL},
    {0xeb96bf6ebadf77d9ULL, 0x1be3a42e73a81770ULL},
    {0x933e37a534cbaae8ULL, 0x716e469d08490ea6ULL},
    {0xb80dc58e81fe95a2ULL, 0x8dc9d8444a5b524fULL},
    {0xe61136f2227e3b0aULL, 0x313c4e555cf226e3ULL},
    {0x8fcac257558ee4e7ULL, 0xdec5b0f55a17584eULL},
    {0xb3bd72ed2af29e20ULL, 0x56771d32b09d2e62ULL},
    {0xe0accfa875af45a8ULL, 0x6c14e47f5cc479faULL},
    {0x8c6c01c9498d8b89ULL, 0x438d0ecf99facc3cULL},
    {0xaf87023b9bf0ee6bULL, 0x1470528380797f4bULL},
    {0xdb68c2ca82ed2a06ULL, 0x598c67246097df1eULL},
    {0x892179be91d43a44ULL, 0x77f7c076bc5eeb73ULL},
    {0xab69d82e364948d5ULL, 0x95f5b0946b76a64fULL},
    {0xd6444e39c3db9b0aULL, 0x7b731cb986544fe3ULL},
    {0x85eab0e41a6940e6ULL, 0x0d27f1f3f3f4b1eeULL},
    {0xa7655d1d21039120ULL, 0x9071ee70f0f1de6aULL},
    {0xd13eb46469447568ULL, 0xb48e6a0d2d2e5604ULL},
};
