// Big integers: what runtime/rt.go does with math/big, for natively compiled programs.
//
// A Big is sign and magnitude with 64-bit limbs, least significant first, no leading zero limbs,
// and zero is never negative (see rt.h). Every function returns a new block and never changes its
// arguments. Scratch space comes from rt_alloc too: the collector takes it back.
// The bitwise operations treat negative numbers as infinite two's complement, like math/big.
#include "rt.h"
#include "uni.h"

u64 bigHash(Big *a);

// Anything that would need more limbs than this is refused instead of asking rt_alloc for it.
#define MAXLIMBS ((i64)1 << 32)

static _Noreturn void toobig(void) { failc("out of memory"); }

static u64 *scratch(i64 n) {
    if (n < 0 || n > MAXLIMBS) toobig();
    return rt_alloc((u64)(n > 0 ? n : 1) * 8, ATOMIC);
}

static Big *bnew(i64 n) {
    if (n < 0 || n > MAXLIMBS) toobig();
    Big *z = rt_alloc(sizeof(Big) + (u64)n * 8, ATOMIC);
    z->n = n;
    return z;
}

static inline int clz64(u64 x) { return __builtin_clzll(x); } // x != 0
static inline int ctz64(u64 x) { return __builtin_ctzll(x); } // x != 0

// --- magnitudes: little-endian limb arrays with an explicit length ---

static i64 nlen(const u64 *a, i64 n) {
    while (n > 0 && a[n - 1] == 0) n--;
    return n;
}

static i64 nbits(const u64 *a, i64 n) { return n == 0 ? 0 : n * 64 - clz64(a[n - 1]); } // n trimmed

static int ncmp(const u64 *a, i64 an, const u64 *b, i64 bn) {
    if (an != bn) return an < bn ? -1 : 1;
    for (i64 i = an - 1; i >= 0; i--)
        if (a[i] != b[i]) return a[i] < b[i] ? -1 : 1;
    return 0;
}

static void ncopy(u64 *z, const u64 *a, i64 n) {
    if (n > 0) memcpy(z, a, (size_t)n * 8);
}

static void nzero(u64 *z, i64 n) {
    if (n > 0) memset(z, 0, (size_t)n * 8);
}

// z[0..an] = a + b for an >= bn; z may be a.
static void nadd(u64 *z, const u64 *a, i64 an, const u64 *b, i64 bn) {
    u64 c = 0;
    i64 i = 0;
    for (; i < bn; i++) {
        u128 t = (u128)a[i] + b[i] + c;
        z[i] = (u64)t;
        c = (u64)(t >> 64);
    }
    for (; i < an; i++) {
        u64 t = a[i] + c;
        c = t < c;
        z[i] = t;
    }
    z[an] = c;
}

// z[0..an) += b[0..bn) for an >= bn; the carry out of z[an-1] is dropped (callers know it is 0).
static void naddto(u64 *z, i64 an, const u64 *b, i64 bn) {
    u64 c = 0;
    i64 i = 0;
    for (; i < bn; i++) {
        u128 t = (u128)z[i] + b[i] + c;
        z[i] = (u64)t;
        c = (u64)(t >> 64);
    }
    for (; c && i < an; i++) {
        z[i] += 1;
        c = z[i] == 0;
    }
}

// z[0..an) = a - b for a >= b, an >= bn; z may be a.
static void nsub(u64 *z, const u64 *a, i64 an, const u64 *b, i64 bn) {
    u64 br = 0;
    i64 i = 0;
    for (; i < bn; i++) {
        u64 x = a[i], y = b[i];
        z[i] = x - y - br;
        br = (x < y) | ((x == y) & br);
    }
    for (; i < an; i++) {
        u64 x = a[i];
        z[i] = x - br;
        br = x < br;
    }
}

// z[0..n) = a + 1 with the carry stored in z[n].
static void nadd1(u64 *z, const u64 *a, i64 n) {
    u64 one = 1;
    if (n == 0) {
        z[0] = 1;
        return;
    }
    nadd(z, a, n, &one, 1);
}

// z[0..n) = a - 1 for a >= 1.
static void nsub1(u64 *z, const u64 *a, i64 n) {
    u64 one = 1;
    nsub(z, a, n, &one, 1);
}

// z[0..n) = a * m + c, returns the carry limb.
static u64 nmul1(u64 *z, const u64 *a, i64 n, u64 m, u64 c) {
    for (i64 i = 0; i < n; i++) {
        u128 t = (u128)a[i] * m + c;
        z[i] = (u64)t;
        c = (u64)(t >> 64);
    }
    return c;
}

// Schoolbook product: z[0..an+bn) = a * b; z must not overlap a or b.
static void nmulbase(u64 *z, const u64 *a, i64 an, const u64 *b, i64 bn) {
    nzero(z, an + bn);
    for (i64 i = 0; i < an; i++) {
        u64 x = a[i], c = 0;
        if (x == 0) continue;
        u64 *zi = z + i;
        for (i64 j = 0; j < bn; j++) {
            u128 t = (u128)x * b[j] + zi[j] + c;
            zi[j] = (u64)t;
            c = (u64)(t >> 64);
        }
        zi[bn] = c;
    }
}

#define KARATSUBA 40 // limbs

static void nmul(u64 *z, const u64 *a, i64 an, const u64 *b, i64 bn);

// Karatsuba for an >= bn >= KARATSUBA: writes all of z[0..an+bn).
static void nkara(u64 *z, const u64 *a, i64 an, const u64 *b, i64 bn) {
    i64 h = (an + 1) / 2;
    if (bn <= h) {
        // b is short: z = a0*b + a1*b * B^h
        i64 a1n = an - h;
        u64 *t = scratch(a1n + bn);
        nmul(z, a, h, b, bn);
        nzero(z + h + bn, an - h);
        nmul(t, a + h, a1n, b, bn);
        naddto(z + h, an + bn - h, t, nlen(t, a1n + bn));
        return;
    }
    i64 a1n = an - h, b1n = bn - h;
    nmul(z, a, h, b, h);                    // z[0..2h) = a0*b0
    nmul(z + 2 * h, a + h, a1n, b + h, b1n); // z[2h..) = a1*b1
    u64 *sa = scratch(h + 1), *sb = scratch(h + 1), *m = scratch(2 * h + 2);
    nadd(sa, a, h, a + h, a1n);
    nadd(sb, b, h, b + h, b1n);
    nmul(m, sa, h + 1, sb, h + 1);
    nsub(m, m, 2 * h + 2, z, nlen(z, 2 * h));
    nsub(m, m, 2 * h + 2, z + 2 * h, nlen(z + 2 * h, a1n + b1n));
    naddto(z + h, an + bn - h, m, nlen(m, 2 * h + 2));
}

// z[0..an+bn) = a * b for any lengths; z must not overlap a or b.
static void nmul(u64 *z, const u64 *a, i64 an, const u64 *b, i64 bn) {
    i64 zn = an + bn;
    an = nlen(a, an);
    bn = nlen(b, bn);
    if (an < bn) {
        const u64 *t = a;
        a = b;
        b = t;
        i64 tn = an;
        an = bn;
        bn = tn;
    }
    if (bn == 0) {
        nzero(z, zn);
        return;
    }
    if (bn < KARATSUBA)
        nmulbase(z, a, an, b, bn);
    else
        nkara(z, a, an, b, bn);
    nzero(z + an + bn, zn - an - bn);
}

// z = a << s (s < 64) into n limbs, returns the bits shifted out at the top. z may be a.
static u64 nshlbits(u64 *z, const u64 *a, i64 n, int s) {
    if (s == 0) {
        if (z != a) ncopy(z, a, n);
        return 0;
    }
    u64 c = 0;
    for (i64 i = 0; i < n; i++) {
        u64 x = a[i];
        z[i] = (x << s) | c;
        c = x >> (64 - s);
    }
    return c;
}

// z[0..n) = a[0..n) >> s (s < 64), with hi shifted in at the top. z may be a.
static void nshrbits(u64 *z, const u64 *a, i64 n, int s, u64 hi) {
    if (s == 0) {
        if (z != a) ncopy(z, a, n);
        return;
    }
    for (i64 i = 0; i < n; i++) {
        u64 next = i + 1 < n ? a[i + 1] : hi;
        z[i] = (a[i] >> s) | (next << (64 - s));
    }
}

// --- dividing ---

// (hi:lo) / d for hi < d, as Go's bits.Div64: only 64-bit divisions.
static u64 div128(u64 hi, u64 lo, u64 d, u64 *rem) {
    if (hi == 0) {
        *rem = lo % d;
        return lo / d;
    }
    int s = clz64(d);
    d <<= s;
    const u64 two32 = (u64)1 << 32, mask32 = two32 - 1;
    u64 yn1 = d >> 32, yn0 = d & mask32;
    u64 un32 = s ? (hi << s) | (lo >> (64 - s)) : hi;
    u64 un10 = lo << s;
    u64 un1 = un10 >> 32, un0 = un10 & mask32;
    u64 q1 = un32 / yn1;
    u64 rhat = un32 - q1 * yn1;
    while (q1 >= two32 || q1 * yn0 > two32 * rhat + un1) {
        q1--;
        rhat += yn1;
        if (rhat >= two32) break;
    }
    u64 un21 = un32 * two32 + un1 - q1 * d;
    u64 q0 = un21 / yn1;
    rhat = un21 - q0 * yn1;
    while (q0 >= two32 || q0 * yn0 > two32 * rhat + un0) {
        q0--;
        rhat += yn1;
        if (rhat >= two32) break;
    }
    *rem = (un21 * two32 + un0 - q0 * d) >> s;
    return q1 * two32 + q0;
}

// The reciprocal of a normalized d (top bit set): floor((2^128 - 1) / d) - 2^64.
static u64 recip(u64 d) {
    u64 r;
    return div128(~d, ~(u64)0, d, &r);
}

// (u1:u0) / d for normalized d and u1 < d, with v = recip(d) (Möller and Granlund, 2011).
static inline u64 divpi(u64 u1, u64 u0, u64 d, u64 v, u64 *rem) {
    u128 q = (u128)v * u1;
    q += ((u128)(u1 + 1) << 64) | u0;
    u64 q1 = (u64)(q >> 64), q0 = (u64)q;
    u64 r = u0 - q1 * d;
    if (r > q0) {
        q1--;
        r += d;
    }
    if (__builtin_expect(r >= d, 0)) {
        q1++;
        r -= d;
    }
    *rem = r;
    return q1;
}

// A divisor of one limb prepared for repeated use.
typedef struct {
    u64 d, dn, v; // d, d << s, recip(dn)
    int s;
} Div1;

static void div1prep(Div1 *p, u64 d) {
    p->d = d;
    p->s = clz64(d);
    p->dn = d << p->s;
    p->v = recip(p->dn);
}

static inline __attribute__((always_inline)) u64 ndiv1_(u64 *q, const u64 *a, i64 n, const Div1 *p) {
    if (n == 0) return 0;
    const int s = p->s;
    const u64 dn = p->dn, v = p->v; // q could lie over them, for all that the compiler knows
    u64 r, qq;
    if (s == 0) {
        r = 0;
        for (i64 i = n - 1; i >= 0; i--) {
            qq = divpi(r, a[i], dn, v, &r);
            if (q) q[i] = qq;
        }
        return r;
    }
    u64 hi = a[n - 1];
    r = hi >> (64 - s);
    for (i64 i = n - 1; i >= 0; i--) {
        u64 lo = i > 0 ? a[i - 1] : 0;
        qq = divpi(r, hi << s | lo >> (64 - s), dn, v, &r);
        if (q) q[i] = qq;
        hi = lo;
    }
    return r >> s;
}

// q[0..n) = a / d, returns a % d. q may be a or NULL.
static u64 ndiv1(u64 *q, const u64 *a, i64 n, const Div1 *p) {
    return q ? ndiv1_(q, a, n, p) : ndiv1_(NULL, a, n, p);
}

// Knuth's algorithm D on normalized operands: u has un+1 limbs (u[un] < v[vn-1] after
// normalization), v has vn >= 2 limbs with its top bit set. Leaves the remainder in u[0..vn)
// and the quotient in q[0..un-vn+1) unless q is NULL.
static void ndivknuth(u64 *q, u64 *u, i64 un, const u64 *v, i64 vn, u64 rcp) {
    u64 d1 = v[vn - 1], d0 = v[vn - 2];
    for (i64 j = un - vn; j >= 0; j--) {
        u64 u2 = u[j + vn], u1 = u[j + vn - 1], u0 = u[j + vn - 2];
        u64 qhat, rhat;
        if (u2 >= d1) {
            qhat = ~(u64)0; // u2 == d1: the true digit is M or M-1
        } else {
            qhat = divpi(u2, u1, d1, rcp, &rhat);
            for (;;) {
                u128 p = (u128)qhat * d0;
                u64 ph = (u64)(p >> 64), pl = (u64)p;
                if (ph < rhat || (ph == rhat && pl <= u0)) break;
                qhat--;
                u64 prev = rhat;
                rhat += d1;
                if (rhat < prev) break;
            }
        }
        // u[j..j+vn] -= qhat * v
        u64 c = 0;
        u64 *uj = u + j;
        for (i64 i = 0; i < vn; i++) {
            u128 p = (u128)qhat * v[i] + c;
            u64 pl = (u64)p;
            c = (u64)(p >> 64);
            u64 x = uj[i];
            uj[i] = x - pl;
            c += x < pl;
        }
        u64 top = uj[vn];
        uj[vn] = top - c;
        if (top < c) {
            // qhat was one too large: add v back
            qhat--;
            u64 cc = 0;
            for (i64 i = 0; i < vn; i++) {
                u128 t = (u128)uj[i] + v[i] + cc;
                uj[i] = (u64)t;
                cc = (u64)(t >> 64);
            }
            uj[vn] += cc;
        }
        if (q) q[j] = qhat;
    }
}

// r[0..bn) = a mod b for trimmed a and b with an >= bn >= 2, using work space u (an+1 limbs)
// and v (bn limbs). r must not overlap a or b.
static void nmodw(u64 *r, const u64 *a, i64 an, const u64 *b, i64 bn, u64 *u, u64 *v) {
    int s = clz64(b[bn - 1]);
    nshlbits(v, b, bn, s);
    u[an] = nshlbits(u, a, an, s);
    ndivknuth(NULL, u, an, v, bn, recip(v[bn - 1]));
    nshrbits(r, u, bn, s, 0);
}

// q = a / b and r = a % b on magnitudes, b != 0, both trimmed, an >= bn. q needs an - bn + 1
// limbs and r needs bn limbs; either may be NULL. Neither may overlap a or b.
static void ndiv(u64 *q, u64 *r, const u64 *a, i64 an, const u64 *b, i64 bn) {
    if (bn == 1) {
        Div1 p;
        div1prep(&p, b[0]);
        u64 rem = ndiv1(q, a, an, &p);
        if (r) r[0] = rem;
        return;
    }
    int s = clz64(b[bn - 1]);
    u64 *v = scratch(bn), *u = scratch(an + 1);
    nshlbits(v, b, bn, s);
    u[an] = nshlbits(u, a, an, s);
    ndivknuth(q, u, an, v, bn, recip(v[bn - 1]));
    if (r) nshrbits(r, u, bn, s, 0);
}

// --- Big helpers ---

static Big *bnorm(Big *z) {
    z->n = nlen(z->d, z->n);
    if (z->n == 0) z->neg = 0;
    return z;
}

static Big *fromnat(const u64 *d, i64 n, i64 neg) {
    n = nlen(d, n);
    Big *z = bnew(n);
    ncopy(z->d, d, n);
    z->neg = n > 0 ? neg : 0;
    return z;
}

// A result of at most two limbs. Most big integers of a program fit into one or two, so the operations below look for
// operands of one limb first.
static Big *small(u64 lo, u64 hi, i64 neg) {
    i64 n = hi != 0 ? 2 : lo != 0;
    Big *z = rt_alloc(sizeof(Big) + (u64)n * 8, ATOMIC);
    z->n = n;
    if (n == 0) return z;
    z->neg = neg;
    z->d[0] = lo;
    if (n == 2) z->d[1] = hi;
    return z;
}
static inline u64 limb0(const u64 *d, i64 n) { return n == 0 ? 0 : d[0]; } // for n <= 1

static Big *fromu64(u64 x, i64 neg) { return small(x, 0, neg); }

Big *bigOf(i64 a) {
    if (a < 0) return fromu64(0 - (u64)a, 1);
    return fromu64((u64)a, 0);
}

static bool isone(Big *a) { return a->n == 1 && a->d[0] == 1; }

// a + b with explicit signs.
static Big *addsigned(const u64 *a, i64 an, i64 aneg, const u64 *b, i64 bn, i64 bneg) {
    if (an <= 1 && bn <= 1) {
        u64 x = limb0(a, an), y = limb0(b, bn), t = x + y;
        if (aneg == bneg) return small(t, t < x, aneg);
        return x >= y ? small(x - y, 0, aneg) : small(y - x, 0, bneg);
    }
    if (aneg == bneg) {
        if (an < bn) {
            const u64 *t = a;
            a = b;
            b = t;
            i64 tn = an;
            an = bn;
            bn = tn;
        }
        Big *z = bnew(an + 1);
        nadd(z->d, a, an, b, bn);
        z->neg = aneg;
        return bnorm(z);
    }
    int c = ncmp(a, an, b, bn);
    if (c == 0) return bnew(0);
    if (c < 0) {
        const u64 *t = a;
        a = b;
        b = t;
        i64 tn = an;
        an = bn;
        bn = tn;
        aneg = bneg;
    }
    Big *z = bnew(an);
    nsub(z->d, a, an, b, bn);
    z->neg = aneg;
    return bnorm(z);
}

Big *bigAdd(Big *a, Big *b) { return addsigned(a->d, a->n, a->neg, b->d, b->n, b->neg); }
Big *bigSub(Big *a, Big *b) { return addsigned(a->d, a->n, a->neg, b->d, b->n, !b->neg); }

Big *bigMul(Big *a, Big *b) {
    if (a->n <= 1 && b->n <= 1) {
        u128 t = (u128)limb0(a->d, a->n) * limb0(b->d, b->n);
        return small((u64)t, (u64)(t >> 64), a->neg ^ b->neg);
    }
    if (a->n == 0 || b->n == 0) return bnew(0);
    Big *z = bnew(a->n + b->n);
    nmul(z->d, a->d, a->n, b->d, b->n);
    z->neg = a->neg ^ b->neg;
    return bnorm(z);
}

Big *bigNeg(Big *a) { return fromnat(a->d, a->n, !a->neg); }
Big *bigAbs(Big *a) { return fromnat(a->d, a->n, 0); }

// Truncated division: q = a / b toward zero, r = a - q*b (sign of a). Either may be NULL.
static void quorem(Big *a, Big *b, Big **q, Big **r) {
    if (b->n == 0) failc("division by zero");
    Big *qq = NULL, *rr = NULL;
    if (a->n <= 1 && b->n == 1) {
        u64 x = limb0(a->d, a->n), y = b->d[0];
        if (q) qq = small(x / y, 0, a->neg ^ b->neg);
        if (r) rr = small(x % y, 0, a->neg);
    } else if (a->n < b->n) {
        if (q) qq = bnew(0);
        if (r) rr = fromnat(a->d, a->n, a->neg);
    } else {
        if (q) qq = bnew(a->n - b->n + 1);
        if (r) rr = bnew(b->n);
        ndiv(q ? qq->d : NULL, r ? rr->d : NULL, a->d, a->n, b->d, b->n);
        if (q) {
            qq->neg = a->neg ^ b->neg;
            bnorm(qq);
        }
        if (r) {
            rr->neg = a->neg;
            bnorm(rr);
        }
    }
    if (q) *q = qq;
    if (r) *r = rr;
}

// Floor division as bigDivMod in rt.go: the remainder takes the sign of b.
static void divmod(Big *a, Big *b, Big **q, Big **m) {
    Big *qq, *rr;
    if (a->n <= 1 && b->n == 1) {
        u64 x = limb0(a->d, a->n), y = b->d[0], d = x / y, r = x % y;
        bool up = r != 0 && a->neg != b->neg; // rounded toward zero: one more away from it
        if (q) *q = small(d + up, 0, a->neg ^ b->neg);
        if (m) *m = small(up ? y - r : r, 0, b->neg);
        return;
    }
    quorem(a, b, &qq, &rr);
    if (rr->n != 0 && rr->neg != b->neg) {
        u64 one = 1;
        if (q) qq = addsigned(qq->d, qq->n, qq->neg, &one, 1, 1); // q - 1
        if (m) rr = bigAdd(rr, b);
    }
    if (q) *q = qq;
    if (m) *m = rr;
}

Big *bigDiv(Big *a, Big *b) {
    Big *q;
    divmod(a, b, &q, NULL);
    return q;
}

Big *bigMod(Big *a, Big *b) {
    Big *m;
    divmod(a, b, NULL, &m);
    return m;
}

Big *bigQuo(Big *a, Big *b) {
    Big *q;
    quorem(a, b, &q, NULL);
    return q;
}

Big *bigRem(Big *a, Big *b) {
    Big *r;
    quorem(a, b, NULL, &r);
    return r;
}

// --- powers ---

Big *bigPow(Big *a, Big *b) {
    if (b->neg) failc("negative exponent for an integer power");
    if (b->n == 0) return bigOf(1);
    if (a->n == 0) return bnew(0);
    i64 neg = a->neg && (b->d[0] & 1);
    if (isone(a)) return fromu64(1, neg);
    // |a| >= 2, so the result has at least b bits.
    if (b->n > 1) toobig();
    u64 e = b->d[0];
    i64 abits = nbits(a->d, a->n);
    if (e > (u64)(MAXLIMBS * 64) / (u64)abits) toobig();
    i64 tz = 0;
    while (a->d[tz] == 0) tz++;
    if (a->n == tz + 1 && (a->d[tz] & (a->d[tz] - 1)) == 0) {
        // a power of two: one shift
        u64 k = (u64)(abits - 1) * e;
        Big *z = bnew((i64)(k / 64) + 1);
        z->d[k / 64] = (u64)1 << (k % 64);
        z->neg = neg;
        return z;
    }
    i64 cap = (i64)(((u64)abits * e) / 64) + 2;
    u64 *r = scratch(cap), *t = scratch(cap);
    i64 rn = a->n;
    ncopy(r, a->d, rn);
    for (int i = 62 - clz64(e); i >= 0; i--) {
        nmul(t, r, rn, r, rn);
        rn = nlen(t, 2 * rn);
        u64 *x = r;
        r = t;
        t = x;
        if ((e >> i) & 1) {
            nmul(t, r, rn, a->d, a->n);
            rn = nlen(t, rn + a->n);
            x = r;
            r = t;
            t = x;
        }
    }
    return fromnat(r, rn, neg);
}

// x mod m for a prepared modulus.
typedef struct {
    i64 n;       // limbs of m
    const u64 *m; // the modulus
    u64 *v;      // m << s (n >= 2)
    u64 *u;      // dividend work space: 2n + 1 limbs
    u64 rcp;
    int s;
    Div1 p1; // n == 1
} Mod;

static void modprep(Mod *c, const u64 *m, i64 n) {
    c->n = n;
    c->m = m;
    if (n == 1) {
        div1prep(&c->p1, m[0]);
        return;
    }
    c->s = clz64(m[n - 1]);
    c->v = scratch(n);
    nshlbits(c->v, m, n, c->s);
    c->rcp = recip(c->v[n - 1]);
    c->u = scratch(2 * n + 1);
}

// z[0..n) = x mod m for x of xn <= 2n limbs. z may be x.
static void modred(Mod *c, u64 *z, const u64 *x, i64 xn) {
    i64 n = c->n;
    xn = nlen(x, xn);
    if (n == 1) {
        z[0] = ndiv1(NULL, x, xn, &c->p1);
        return;
    }
    if (xn < n) {
        if (z != x) ncopy(z, x, xn);
        nzero(z + xn, n - xn);
        return;
    }
    u64 *u = c->u;
    u[xn] = nshlbits(u, x, xn, c->s);
    ndivknuth(NULL, u, xn, c->v, n, c->rcp);
    nshrbits(z, u, n, c->s, 0);
}

static Big *bigPowModPos(Big *a, Big *b, Big *m);

Big *bigPowMod(Big *a, Big *b, Big *m) {
    if (b->neg || m->n == 0) failc("pow(a, b, m) needs b >= 0 and m != 0");
    if (!m->neg) return bigPowModPos(a, b, m);
    Big *r = bigPowModPos(a, b, bigAbs(m)); // the result has the sign of m, as in Python
    return r->n != 0 ? bigAdd(r, m) : r;
}

static Big *bigPowModPos(Big *a, Big *b, Big *m) {
    if (isone(m)) return bnew(0);
    if (b->n == 0) return bigOf(1);
    if (a->n == 0) return bnew(0);
    i64 n = m->n;
    Mod c;
    modprep(&c, m->d, n);
    u64 *x = scratch(n), *r = scratch(2 * n), *t = scratch(2 * n);
    if (a->n <= 2 * n) {
        modred(&c, x, a->d, a->n);
    } else {
        Big *rem;
        quorem(bigAbs(a), m, NULL, &rem);
        ncopy(x, rem->d, rem->n);
    }
    ncopy(r, x, n);
    i64 top = b->n - 1;
    for (i64 w = top; w >= 0; w--) {
        u64 e = b->d[w];
        int i = w == top ? 62 - clz64(e) : 63;
        for (; i >= 0; i--) {
            nmul(t, r, n, r, n);
            modred(&c, r, t, 2 * n);
            if ((e >> i) & 1) {
                nmul(t, r, n, x, n);
                modred(&c, r, t, 2 * n);
            }
        }
    }
    i64 rn = nlen(r, n);
    if (rn != 0 && a->neg && (b->d[0] & 1)) {
        // -(|a|^b) mod m = m - (|a|^b mod m)
        Big *z = bnew(n);
        nsub(z->d, m->d, n, r, rn);
        return bnorm(z);
    }
    return fromnat(r, rn, 0);
}

// --- bits ---

// Bitwise operation codes.
enum { OP_AND, OP_OR, OP_XOR, OP_ANDNOT };

// z = a op b on magnitudes zero-extended to n limbs.
static void nbitop(u64 *z, i64 n, const u64 *a, i64 an, const u64 *b, i64 bn, int op) {
    for (i64 i = 0; i < n; i++) {
        u64 x = i < an ? a[i] : 0, y = i < bn ? b[i] : 0;
        switch (op) {
        case OP_AND: z[i] = x & y; break;
        case OP_OR: z[i] = x | y; break;
        case OP_XOR: z[i] = x ^ y; break;
        default: z[i] = x & ~y; break;
        }
    }
}

// The magnitude minus one of a negative number: ^x in two's complement.
static u64 *minus1(Big *a, i64 *n) {
    u64 *t = scratch(a->n);
    nsub1(t, a->d, a->n);
    *n = nlen(t, a->n);
    return t;
}

// -(t + 1) for a magnitude t of tn limbs.
static Big *negplus1(const u64 *t, i64 tn) {
    Big *z = bnew(tn + 1);
    nadd1(z->d, t, tn);
    z->neg = 1;
    return bnorm(z);
}

static i64 max64(i64 a, i64 b) { return a > b ? a : b; }
static i64 min64(i64 a, i64 b) { return a < b ? a : b; }

Big *bigAnd(Big *a, Big *b) {
    if (a->neg == b->neg) {
        if (a->neg) {
            // (-x) & (-y) == ^(x-1) & ^(y-1) == ^((x-1) | (y-1)) == -(((x-1) | (y-1)) + 1)
            i64 xn, yn;
            u64 *x1 = minus1(a, &xn), *y1 = minus1(b, &yn);
            i64 n = max64(xn, yn);
            u64 *t = scratch(n);
            nbitop(t, n, x1, xn, y1, yn, OP_OR);
            return negplus1(t, nlen(t, n));
        }
        i64 n = min64(a->n, b->n);
        Big *z = bnew(n);
        nbitop(z->d, n, a->d, a->n, b->d, b->n, OP_AND);
        return bnorm(z);
    }
    if (a->neg) {
        Big *t = a;
        a = b;
        b = t;
    }
    // x & (-y) == x & ^(y-1) == x &^ (y-1)
    i64 yn;
    u64 *y1 = minus1(b, &yn);
    Big *z = bnew(a->n);
    nbitop(z->d, a->n, a->d, a->n, y1, yn, OP_ANDNOT);
    return bnorm(z);
}

Big *bigOr(Big *a, Big *b) {
    if (a->neg == b->neg) {
        if (a->neg) {
            // (-x) | (-y) == ^(x-1) | ^(y-1) == ^((x-1) & (y-1)) == -(((x-1) & (y-1)) + 1)
            i64 xn, yn;
            u64 *x1 = minus1(a, &xn), *y1 = minus1(b, &yn);
            i64 n = min64(xn, yn);
            u64 *t = scratch(n);
            nbitop(t, n, x1, xn, y1, yn, OP_AND);
            return negplus1(t, nlen(t, n));
        }
        i64 n = max64(a->n, b->n);
        Big *z = bnew(n);
        nbitop(z->d, n, a->d, a->n, b->d, b->n, OP_OR);
        return bnorm(z);
    }
    if (a->neg) {
        Big *t = a;
        a = b;
        b = t;
    }
    // x | (-y) == x | ^(y-1) == ^((y-1) &^ x) == -(^((y-1) &^ x) + 1)
    i64 yn;
    u64 *y1 = minus1(b, &yn);
    u64 *t = scratch(yn);
    nbitop(t, yn, y1, yn, a->d, a->n, OP_ANDNOT);
    return negplus1(t, nlen(t, yn));
}

Big *bigXor(Big *a, Big *b) {
    if (a->neg == b->neg) {
        if (a->neg) {
            // (-x) ^ (-y) == ^(x-1) ^ ^(y-1) == (x-1) ^ (y-1)
            i64 xn, yn;
            u64 *x1 = minus1(a, &xn), *y1 = minus1(b, &yn);
            i64 n = max64(xn, yn);
            Big *z = bnew(n);
            nbitop(z->d, n, x1, xn, y1, yn, OP_XOR);
            return bnorm(z);
        }
        i64 n = max64(a->n, b->n);
        Big *z = bnew(n);
        nbitop(z->d, n, a->d, a->n, b->d, b->n, OP_XOR);
        return bnorm(z);
    }
    if (a->neg) {
        Big *t = a;
        a = b;
        b = t;
    }
    // x ^ (-y) == x ^ ^(y-1) == ^(x ^ (y-1)) == -((x ^ (y-1)) + 1)
    i64 yn;
    u64 *y1 = minus1(b, &yn);
    i64 n = max64(a->n, yn);
    u64 *t = scratch(n);
    nbitop(t, n, a->d, a->n, y1, yn, OP_XOR);
    return negplus1(t, nlen(t, n));
}

Big *bigNot(Big *a) {
    if (a->neg) {
        // ^(-x) == ^(^(x-1)) == x-1
        i64 n;
        u64 *t = minus1(a, &n);
        return fromnat(t, n, 0);
    }
    // ^x == -x-1 == -(x+1)
    return negplus1(a->d, a->n);
}

Big *bigShl(Big *a, i64 n) {
    if (n < 0) failc("negative shift count");
    if (a->n == 0) return bnew(0);
    u64 w = (u64)n / 64;
    // math/big asks for make(nat, len, len+4) with len = a->n + w + 1 words; Go refuses more than
    // 2^48 bytes before allocating anything, so the same shifts fail with the same messages here.
    u64 len = (u64)a->n + w + 1;
    if (len > (u64)1 << 45) failc("makeslice: len out of range");
    if (len + 4 > (u64)1 << 45) failc("makeslice: cap out of range");
    if (w > (u64)MAXLIMBS) toobig();
    Big *z = bnew(a->n + (i64)w + 1);
    z->d[a->n + (i64)w] = nshlbits(z->d + w, a->d, a->n, (int)(n % 64));
    z->neg = a->neg;
    return bnorm(z);
}

// z[0..zn) = t >> n for a magnitude t of tn limbs, into a new Big with one spare limb on top.
static Big *nshrbig(const u64 *t, i64 tn, i64 n) {
    u64 w = (u64)n / 64;
    i64 zn = w >= (u64)tn ? 0 : tn - (i64)w;
    Big *z = bnew(zn + 1);
    if (zn > 0) nshrbits(z->d, t + w, zn, (int)(n % 64), 0);
    z->n = zn;
    return z;
}

Big *bigShr(Big *a, i64 n) {
    if (n < 0) failc("negative shift count");
    if (!a->neg) return bnorm(nshrbig(a->d, a->n, n));
    // (-x) >> s == ^(x-1) >> s == ^((x-1) >> s) == -(((x-1) >> s) + 1)
    i64 tn;
    u64 *t = minus1(a, &tn);
    Big *z = nshrbig(t, tn, n);
    i64 zn = nlen(z->d, z->n);
    nadd1(z->d, z->d, zn);
    z->n = zn + 1;
    z->neg = 1;
    return bnorm(z);
}

// --- gcd, lcm, sqrt ---

static u64 gcd64(u64 a, u64 b) {
    while (b != 0) {
        u64 t = a % b;
        a = b;
        b = t;
    }
    return a;
}

Big *bigGCD(Big *a, Big *b) {
    i64 n = max64(a->n, b->n);
    u64 *x = scratch(n), *y = scratch(n), *r = scratch(n), *u = scratch(n + 1), *v = scratch(n);
    i64 xn = a->n, yn = b->n;
    ncopy(x, a->d, xn);
    ncopy(y, b->d, yn);
    if (ncmp(x, xn, y, yn) < 0) {
        u64 *t = x;
        x = y;
        y = t;
        i64 tn = xn;
        xn = yn;
        yn = tn;
    }
    // Euclid: x >= y
    while (yn > 0) {
        if (xn == 1) {
            x[0] = gcd64(x[0], y[0]);
            break;
        }
        if (yn == 1) {
            Div1 p;
            div1prep(&p, y[0]);
            x[0] = gcd64(y[0], ndiv1(NULL, x, xn, &p));
            xn = 1;
            break;
        }
        nmodw(r, x, xn, y, yn, u, v);
        i64 rn = nlen(r, yn);
        u64 *t = x;
        x = y;
        xn = yn;
        y = r;
        yn = rn;
        r = t;
    }
    return fromnat(x, xn, 0);
}

Big *bigLCM(Big *a, Big *b) {
    if (a->n == 0 || b->n == 0) return bnew(0);
    Big *q = bigQuo(a, bigGCD(a, b));
    Big *z = bigMul(q, b);
    z->neg = 0;
    return z;
}

Big *bigSqrt(Big *a) {
    if (a->neg) failc("isqrt of a negative number");
    if (a->n == 0 || isone(a)) return fromnat(a->d, a->n, 0);
    // Newton, as math/big: start above the root, repeat z = (z + x/z) / 2 until it stops shrinking.
    i64 n = a->n;
    i64 k = (nbits(a->d, n) + 1) / 2;
    u64 *z1 = scratch(n + 1), *z2 = scratch(n + 2), *q = scratch(n + 1);
    z1[k / 64] = (u64)1 << (k % 64);
    i64 z1n = k / 64 + 1;
    for (;;) {
        // z1 has at most n limbs: it starts near the square root and only shrinks
        ndiv(q, NULL, a->d, n, z1, z1n);
        i64 qn = nlen(q, n - z1n + 1);
        // z2 = (q + z1) >> 1
        if (qn >= z1n)
            nadd(z2, q, qn, z1, z1n);
        else
            nadd(z2, z1, z1n, q, qn);
        i64 z2n = max64(qn, z1n) + 1;
        nshrbits(z2, z2, z2n, 1, 0);
        z2n = nlen(z2, z2n);
        if (ncmp(z2, z2n, z1, z1n) >= 0) return fromnat(z1, z1n, 0);
        u64 *t = z1;
        z1 = z2;
        z2 = t;
        z1n = z2n;
    }
}

// --- conversions ---

i64 bigToInt(Big *a) {
    if (a->n == 0) return 0;
    if (a->n == 1) {
        u64 x = a->d[0];
        if (!a->neg && x <= (u64)INT64_MAX) return (i64)x;
        if (a->neg && x <= (u64)1 << 63) return (i64)(0 - x);
    }
    failc("the value does not fit in an int");
}

i64 wrap64(Big *a) {
    if (a->n == 0) return 0;
    return (i64)(a->neg ? 0 - a->d[0] : a->d[0]);
}

i64 cmpBig(Big *a, Big *b) {
    if (a->neg != b->neg) return a->neg ? -1 : 1;
    int c = ncmp(a->d, a->n, b->d, b->n);
    return a->neg ? -c : c;
}

i64 bigSign(Big *a) { return a->n == 0 ? 0 : a->neg ? -1 : 1; }

// bigRoundTo is rt.go's: round(a, n) for n < 0 rounds to tens, hundreds, ...; halves go to the even side.
Big *bigRoundTo(Big *a, i64 n) {
    if (n >= 0) return a;
    i64 bits = a->n == 0 ? 0 : (a->n - 1) * 64 + (64 - __builtin_clzll(a->d[a->n - 1]));
    if (n < -bits / 3 - 2) return bigOf(0); // more digits than a has
    Big *p = bigPow(bigOf(10), bigOf(-n));
    Big *q = bigDiv(a, p), *r = bigMod(a, p); // floor division: 0 <= r < p, as big.Int's DivMod for p > 0
    i64 c = cmpBig(bigShl(r, 1), p);
    if (c > 0 || (c == 0 && q->n > 0 && (q->d[0] & 1))) q = bigAdd(q, bigOf(1));
    return bigMul(q, p);
}

i64 roundIntTo(i64 a, i64 n) {
    if (n >= 0) return a;
    Big *r = bigRoundTo(bigOf(a), n);
    if (r->n > 1 || (r->n == 1 && r->d[0] > (r->neg ? (u64)1 << 63 : (u64)INT64_MAX))) overflow();
    return wrap64(r);
}

static u64 mix64(u64 x) {
    x ^= x >> 30;
    x *= 0xbf58476d1ce4e5b9ULL;
    x ^= x >> 27;
    x *= 0x94d049bb133111ebULL;
    x ^= x >> 31;
    return x;
}

// A hash for maps and sets: equal numbers give equal hashes.
u64 bigHash(Big *a) {
    u64 h = mix64((u64)a->n ^ ((u64)a->neg << 63) ^ 0x9e3779b97f4a7c15ULL);
    for (i64 i = 0; i < a->n; i++) h = mix64(h ^ a->d[i]) + (u64)i;
    return mix64(h);
}

typedef union {
    f64 f;
    u64 u;
} F64Bits;

// Rounds to the nearest float64, ties to even, like big.Float's Float64 (overflow gives +-inf).
f64 bigToFloat(Big *a) {
    if (a->n == 0) return 0.0;
    i64 L = nbits(a->d, a->n);
    F64Bits r;
    if (L <= 64) {
        r.f = (f64)a->d[0];
    } else if (L > 1024) {
        r.u = 0x7ff0000000000000ULL;
    } else {
        // The top 64 bits with any lower one bits folded into the lowest: the conversion to
        // double then rounds exactly like the whole number would, and scaling is exact.
        i64 sh = L - 64;
        i64 w = sh / 64;
        int b = (int)(sh % 64);
        u64 top = b ? (a->d[w] >> b) | (a->d[w + 1] << (64 - b)) : a->d[w];
        bool sticky = b ? (a->d[w] << (64 - b)) != 0 : false;
        for (i64 i = 0; i < w && !sticky; i++) sticky = a->d[i] != 0;
        F64Bits scale;
        scale.u = (u64)(1023 + sh) << 52;
        r.f = (f64)(top | sticky) * scale.f;
    }
    if (a->neg) r.u ^= (u64)1 << 63;
    return r.f;
}

// Truncates toward zero.
Big *floatToBig(f64 f) {
    F64Bits x;
    x.f = f;
    int exp = (int)((x.u >> 52) & 0x7ff);
    if (exp == 0x7ff) {
        if (x.u << 12) failc("cannot convert nan to an integer");
        if (x.u >> 63) failc("cannot convert -inf to an integer");
        failc("cannot convert inf to an integer");
    }
    i64 neg = (i64)(x.u >> 63);
    if (exp == 0) return bnew(0); // |f| < 1
    u64 mant = (x.u & (((u64)1 << 52) - 1)) | (u64)1 << 52;
    int e = exp - 1075; // f = mant * 2^e
    if (e <= -53) return bnew(0);
    if (e <= 0) return fromu64(mant >> -e, neg);
    Big *z = bnew(e / 64 + 2);
    z->d[e / 64 + 1] = nshlbits(z->d + e / 64, &mant, 1, e % 64);
    z->neg = neg;
    return bnorm(z);
}

// --- text ---

static const char digitchars[] = "0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ";

// The largest power of base that fits in a limb, and its number of digits.
static u64 maxpow(u64 base, int *k) {
    u64 p = base;
    int n = 1;
    while (p <= ~(u64)0 / base) {
        p *= base;
        n++;
    }
    *k = n;
    return p;
}

// Digits of the magnitude a in base (2..62), with a leading '-' if neg. In line, so that showBig divides by a constant.
static inline __attribute__((always_inline)) Str *ntext(const u64 *a, i64 an, i64 base, bool neg) {
    if (base < 2 || base > 62) failc("invalid base");
    an = nlen(a, an);
    u8 *p;
    if (an == 0) {
        Str *s = str_buf(1, &p);
        p[0] = '0';
        return s;
    }
    i64 sign = neg ? 1 : 0;
    if ((base & (base - 1)) == 0) {
        int shift = ctz64((u64)base);
        u64 mask = ((u64)1 << shift) - 1;
        i64 L = nbits(a, an);
        i64 nd = (L + shift - 1) / shift;
        Str *s = str_buf(nd + sign, &p);
        if (neg) p[0] = '-';
        for (i64 k = 0; k < nd; k++) {
            i64 bit = k * shift, w = bit / 64;
            int b = (int)(bit % 64);
            u64 v = a[w] >> b;
            if (b + shift > 64 && w + 1 < an) v |= a[w + 1] << (64 - b);
            p[sign + nd - 1 - k] = (u8)digitchars[v & mask];
        }
        return s;
    }
    int k;
    u64 bb = maxpow((u64)base, &k);
    Div1 dv;
    div1prep(&dv, bb);
    // chunks of k digits, least significant first
    i64 maxchunks = an * 64 / (63 - clz64(bb)) + 2;
    u64 *chunks = scratch(maxchunks), *t = scratch(an);
    ncopy(t, a, an);
    i64 nc = 0, tn = an;
    while (tn > 0) {
        chunks[nc++] = ndiv1(t, t, tn, &dv);
        tn = nlen(t, tn);
    }
    i64 first = 0;
    for (u64 x = chunks[nc - 1]; x > 0; x /= (u64)base) first++;
    i64 nd = first + (nc - 1) * k;
    Str *s = str_buf(nd + sign, &p);
    if (neg) p[0] = '-';
    u8 *end = p + sign + nd;
    for (i64 c = 0; c < nc; c++) {
        u64 x = chunks[c];
        i64 m = c == nc - 1 ? first : k;
        for (i64 j = 0; j < m; j++) {
            *--end = (u8)digitchars[x % (u64)base];
            x /= (u64)base;
        }
    }
    return s;
}

Str *bigText(Big *a, i64 base) { return ntext(a->d, a->n, base, false); }
Str *showBig(Big *a) { return ntext(a->d, a->n, 10, a->neg); }

static int digitval(u8 c, int base) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'z') return c - 'a' + 10;
    if (c >= 'A' && c <= 'Z') return base <= 36 ? c - 'A' + 10 : c - 'A' + 36;
    return 99;
}

// The number of digits t[0..n) in base (all valid), as a new Big.
static Big *parsedigits(const u8 *t, i64 n, int base, i64 neg) {
    int k;
    u64 bb = maxpow((u64)base, &k);
    int bits = 64 - clz64((u64)base - 1); // >= log2(base)
    if (n > MAXLIMBS) toobig();
    i64 cap = n * bits / 64 + 2;
    u64 *z = scratch(cap);
    i64 zn = 0;
    i64 i = 0;
    while (i < n) {
        i64 m = n - i < k ? n - i : k;
        u64 v = 0, mul = 1;
        for (i64 j = 0; j < m; j++) {
            v = v * (u64)base + (u64)digitval(t[i + j], base);
            mul *= (u64)base;
        }
        if (m == k) mul = bb;
        u64 c = nmul1(z, z, zn, mul, v);
        if (c) z[zn++] = c;
        i += m;
    }
    return fromnat(z, zn, neg);
}

Big *bigLit(Str *s) {
    const u8 *p = s->p;
    i64 n = s->len, neg = 0;
    if (n > 0 && p[0] == '-') {
        neg = 1;
        p++;
        n--;
    }
    return parsedigits(p, n, 10, neg);
}

// Go's utf8.DecodeRune: the rune at p[0..n) (n >= 1) and its length; U+FFFD and 1 if invalid.
static i64 decoderune(const u8 *p, i64 n, i32 *r) {
    u8 c = p[0];
    if (c < 0x80) {
        *r = c;
        return 1;
    }
    i64 need;
    u8 lo = 0x80, hi = 0xBF;
    i32 v;
    if (c < 0xC2) {
        goto bad;
    } else if (c < 0xE0) {
        need = 2;
        v = c & 0x1F;
    } else if (c < 0xF0) {
        need = 3;
        v = c & 0x0F;
        if (c == 0xE0) lo = 0xA0;
        if (c == 0xED) hi = 0x9F;
    } else if (c < 0xF5) {
        need = 4;
        v = c & 0x07;
        if (c == 0xF0) lo = 0x90;
        if (c == 0xF4) hi = 0x8F;
    } else {
        goto bad;
    }
    if (n < need || p[1] < lo || p[1] > hi) goto bad;
    v = v << 6 | (p[1] & 0x3F);
    for (i64 j = 2; j < need; j++) {
        if (p[j] < 0x80 || p[j] > 0xBF) goto bad;
        v = v << 6 | (p[j] & 0x3F);
    }
    *r = v;
    return need;
bad:
    *r = 0xFFFD;
    return 1;
}

// Go's utf8.DecodeLastRune for n >= 1.
static i64 decodelastrune(const u8 *p, i64 n, i32 *r) {
    i64 start = n - 1;
    if (p[start] < 0x80) {
        *r = p[start];
        return 1;
    }
    i64 lim = n - 4 < 0 ? 0 : n - 4;
    for (start--; start >= lim; start--)
        if ((p[start] & 0xC0) != 0x80) break;
    if (start < 0) start = 0;
    i64 size = decoderune(p + start, n - start, r);
    if (start + size != n) {
        *r = 0xFFFD;
        return 1;
    }
    return size;
}

// unicode.IsSpace
static bool isspacerune(i32 r) {
    if (r <= 0xFF)
        return r == '\t' || r == '\n' || r == '\v' || r == '\f' || r == '\r' || r == ' ' || r == 0x85 || r == 0xA0;
    return r == 0x1680 || (r >= 0x2000 && r <= 0x200a) || r == 0x2028 || r == 0x2029 || r == 0x202f || r == 0x205f ||
           r == 0x3000;
}

// rt.go's quote: the text in quotes with escapes, for error messages.
static Str *numquote(Str *s) {
    const u8 *p = s->p;
    i64 n = s->len;
    bool sq = false, dq = false;
    for (i64 i = 0; i < n; i++) {
        if (p[i] == '\'') sq = true;
        if (p[i] == '"') dq = true;
    }
    u8 q = sq && !dq ? '"' : '\'';
    u8 *out = NULL;
    Str *res = NULL;
    for (int pass = 0; pass < 2; pass++) {
        i64 w = 0;
#define PUT(c)                       \
    do {                             \
        if (out) out[w] = (u8)(c); \
        w++;                         \
    } while (0)
        PUT(q);
        for (i64 i = 0; i < n;) {
            i32 r;
            i64 k = decoderune(p + i, n - i, &r);
            if (r == q || r == '\\') {
                PUT('\\');
                PUT(r);
            } else if (r == '\n') {
                PUT('\\');
                PUT('n');
            } else if (r == '\t') {
                PUT('\\');
                PUT('t');
            } else if (r == '\r') {
                PUT('\\');
                PUT('r');
            } else if (r < 32 || r == 127 || (r == 0xFFFD && k == 1)) {
                PUT('\\');
                PUT('x');
                PUT("0123456789abcdef"[p[i] >> 4]);
                PUT("0123456789abcdef"[p[i] & 15]);
            } else if (!rune_isprint(r)) { // a separator or an invisible character is written out
                u8 e[10];
                i64 en = rune_escape(r, e);
                for (i64 j = 0; j < en; j++) PUT(e[j]);
            } else {
                for (i64 j = 0; j < k; j++) PUT(p[i + j]);
            }
            i += k;
        }
        PUT(q);
#undef PUT
        if (pass == 0) res = str_buf(w, &out);
    }
    return res;
}

// rt.go's bigBase: strings.TrimSpace, then what new(big.Int).SetString(t, base) accepts, but no underscores.
Big *bigBase(Str *orig, i64 base) {
    Str *s = uni_plain_digits(orig);
    const u8 *p = s->p;
    i64 lo = 0, hi = s->len;
    while (lo < hi) {
        i32 r;
        i64 k = decoderune(p + lo, hi - lo, &r);
        if (!isspacerune(r)) break;
        lo += k;
    }
    while (hi > lo) {
        i32 r;
        i64 k = decodelastrune(p + lo, hi - lo, &r);
        if (!isspacerune(r)) break;
        hi -= k;
    }
    if (lo == hi) goto bad; // SetString fails on "" before it looks at the base
    i64 i = lo, neg = 0;
    if (p[i] == '-') {
        neg = 1;
        i++;
    } else if (p[i] == '+') {
        i++;
    }
    if (!(base == 0 || (base >= 2 && base <= 62))) failf("invalid number base %d", base);
    for (i64 j = lo; j < hi; j++)
        if (p[j] == '_') goto bad;
    int b = (int)base;
    if (base == 0) {
        b = 10;
        if (i + 1 < hi && p[i] == '0') {
            u8 c = p[i + 1];
            if (c == 'b' || c == 'B') {
                b = 2;
                i += 2;
            } else if (c == 'o' || c == 'O') {
                b = 8;
                i += 2;
            } else if (c == 'x' || c == 'X') {
                b = 16;
                i += 2;
            } else {
                b = 8; // a leading 0 alone means octal
                i += 1;
            }
        }
    }
    if (i == hi) goto bad;
    for (i64 j = i; j < hi; j++)
        if (digitval(p[j], b) >= b) goto bad;
    return parsedigits(p + i, hi - i, b, neg);
bad:
    failf("invalid number for big: %s", numquote(orig));
}

Big *strToBig(Str *s) { return bigBase(s, 10); }
