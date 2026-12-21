// f-string formats: the "--- f-string formats ---" part of runtime/rt.go (spec.number, padFill,
// fmtInt, fmtBig, fmtFloat, general, fmtStr), with the spec passed as fill, flags, width and prec.
#include "rt.h"
#include "strings.h"

typedef struct {
    Str *fill;
    i64 align, sign, typ, comma, alt, zero, width, prec;
} Spec;

static inline Spec spec(Str *fill, i64 flags, i64 width, i64 prec) {
    Spec f;
    f.fill = fill;
    f.align = flags & 0xff;
    f.sign = (flags >> 8) & 0xff;
    f.typ = (flags >> 16) & 0xff;
    f.comma = (flags >> 24) & 0xff;
    f.alt = (flags >> 32) & 1;
    f.zero = (flags >> 33) & 1;
    f.width = width;
    f.prec = prec;
    return f;
}

static const char dec200[] =
    "0001020304050607080910111213141516171819"
    "2021222324252627282930313233343536373839"
    "4041424344454647484950515253545556575859"
    "6061626364656667686970717273747576777879"
    "8081828384858687888990919293949596979899";

static const char hex_lo[] = "0123456789abcdef";
static const char hex_hi[] = "0123456789ABCDEF";
static const u8 zero_ch[1] = {'0'};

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

static inline void fill_byte(u8 *dst, u8 c, i64 n) {
    if (n <= 16) {
        if (n <= 0) return;
        if (n >= 8) {
            u64 w = (u64)c * 0x0101010101010101ULL;
            __builtin_memcpy(dst, &w, 8);
            __builtin_memcpy(dst + n - 8, &w, 8);
            return;
        }
        if (n >= 4) {
            u32 w = (u32)c * 0x01010101U;
            __builtin_memcpy(dst, &w, 4);
            __builtin_memcpy(dst + n - 4, &w, 4);
            return;
        }
        for (i64 i = 0; i < n; i++) dst[i] = c;
        return;
    }
    memset(dst, c, (size_t)n);
}

static inline u8 *put_fill(u8 *q, const u8 *fp, i64 flen, i64 count) {
    if (count <= 0 || flen == 0) return q;
    if (flen == 1) {
        fill_byte(q, fp[0], count);
        return q + count;
    }
    for (i64 i = 0; i < count; i++, q += flen) copy_bytes(q, fp, flen);
    return q;
}

// Same checks as strings.c repeat_len / strings.Repeat.
static inline i64 fmt_repeat_len(i64 flen, i64 count) {
    if (count <= 0 || flen == 0) return 0;
    if (flen == 1) {
        if ((u64)count > ((u64)1 << 48)) failc("makeslice: len out of range");
        return count;
    }
    u64 r;
    if (__builtin_mul_overflow((u64)flen, (u64)count, &r) || r > (u64)0x7fffffffffffffffLL)
        failc("strings: Repeat output length overflow");
    if (r > ((u64)1 << 48)) failc("makeslice: len out of range");
    return (i64)r;
}

static inline int is_alnum(u8 c) {
    return (c >= '0' && c <= '9') || (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z');
}

static inline i64 group_end_bytes(const Spec *f, const u8 *d, i64 dlen, i64 *step) {
    if (f->typ == 'x' || f->typ == 'X' || f->typ == 'b' || f->typ == 'o') {
        *step = 4;
        return dlen;
    }
    i64 end = 0;
    while (end < dlen && is_alnum(d[end]) && d[end] != 'e' && d[end] != 'E') end++;
    *step = 3;
    return end;
}

static inline i64 commas(i64 len, i64 step) { return len > 0 ? (len - 1) / step : 0; }

static inline u8 *write_grouped(u8 *q, const u8 *d, i64 dlen, i64 end, i64 k, i64 step, u8 comma) {
    i64 end_k = end + k;
    i64 nc = commas(end_k, step);
    i64 rem = end_k - nc * step;
    for (i64 i = 0; i < end_k; i++) {
        if (rem == 0) {
            *q++ = comma;
            rem = step;
        }
        *q++ = i < k ? '0' : d[i - k];
        rem--;
    }
    if (dlen > end) {
        copy_bytes(q, d + end, dlen - end);
        q += dlen - end;
    }
    return q;
}

static inline u8 *put_sp(u8 *q, const u8 *sp, i64 sl) {
    for (i64 i = 0; i < sl; i++) *q++ = sp[i];
    return q;
}

// Single-allocation layout for sign, prefix, grouping, and padding of pure-ASCII digits.
// If orig != NULL and no modification is needed, returns orig directly.
static Str *number_bytes(const Spec *f, int neg, const char *prefix, i64 plen, const u8 *d, i64 dlen, Str *orig) {
    u8 sp[4];
    i64 sl = 0;
    if (neg) sp[sl++] = '-';
    else if (f->sign == '+' || f->sign == ' ') sp[sl++] = (u8)f->sign;
    for (i64 i = 0; i < plen; i++) sp[sl++] = (u8)prefix[i];

    // Fast path: no grouping (comma == 0).
    if (f->comma == 0) {
        i64 tot = sl + dlen;
        i64 pad_n = (i64)((u64)f->width - (u64)tot);
        if (pad_n <= 0) {
            if (sl == 0 && orig != NULL) return orig;
            u8 *q;
            Str *r = str_buf(tot, &q);
            q = put_sp(q, sp, sl);
            copy_bytes(q, d, dlen);
            return r;
        }
        const u8 *fp = f->fill->p;
        i64 flen = f->fill->len;
        if (f->zero && flen == 1 && fp[0] == ' ') fp = zero_ch;
        if ((f->zero && f->align == 0) || f->align == '=') {
            i64 pbytes = fmt_repeat_len(flen, pad_n);
            if (pbytes == 0 && sl == 0 && orig != NULL) return orig;
            u8 *q;
            Str *r = str_buf(sl + pbytes + dlen, &q);
            q = put_sp(q, sp, sl);
            q = put_fill(q, fp, flen, pad_n);
            copy_bytes(q, d, dlen);
            return r;
        }
        i64 align = f->align ? f->align : '>';
        i64 left = align == '<' ? 0 : align == '^' ? pad_n / 2 : pad_n;
        i64 right = pad_n - left;
        i64 la = fmt_repeat_len(flen, left);
        i64 rb = fmt_repeat_len(flen, right);
        if (la == 0 && rb == 0 && sl == 0 && orig != NULL) return orig;
        u8 *q;
        Str *r = str_buf(la + tot + rb, &q);
        q = put_fill(q, fp, flen, left);
        q = put_sp(q, sp, sl);
        copy_bytes(q, d, dlen);
        put_fill(q + dlen, fp, flen, right);
        return r;
    }

    // Grouping path (comma != 0).
    i64 step;
    i64 end = group_end_bytes(f, d, dlen, &step);
    const u8 *fp = f->fill->p;
    i64 flen = f->fill->len;
    if (f->zero && flen == 1 && fp[0] == ' ') fp = zero_ch;

    if ((f->zero && f->align == 0) || f->align == '=') {
        i64 k = 0;
        if (flen == 1 && fp[0] == '0') {
            i64 base_len = sl + dlen + commas(end, step);
            if (base_len < f->width) {
                // Smallest m = end + k >= 1 with m + (m - 1) / step >= T.
                u64 T = (u64)f->width - (u64)sl - (u64)(dlen - end);
                u64 s1 = (u64)(step + 1);
                u64 Q = (T - 1) / s1;
                u64 R = (T - 1) - Q * s1;
                u64 m = R < (u64)step ? Q * (u64)step + R + 1 : (Q + 1) * (u64)step + 1;
                k = (i64)(m - (u64)end);
            }
        }
        i64 nc = commas(end + k, step);
        if ((u64)k + (u64)dlen + (u64)nc > ((u64)1 << 48)) failc("makeslice: len out of range");
        i64 blen = k + dlen + nc;
        i64 pad_n = (i64)((u64)f->width - (u64)sl - (u64)blen);
        i64 pbytes = pad_n > 0 ? fmt_repeat_len(flen, pad_n) : 0;
        u8 *q;
        Str *r = str_buf(sl + pbytes + blen, &q);
        q = put_sp(q, sp, sl);
        if (pad_n > 0) q = put_fill(q, fp, flen, pad_n);
        write_grouped(q, d, dlen, end, k, step, (u8)f->comma);
        return r;
    }

    i64 nc = commas(end, step);
    i64 blen = dlen + nc;
    i64 tot = sl + blen;
    i64 pad_n = (i64)((u64)f->width - (u64)tot);
    i64 align = f->align ? f->align : '>';
    i64 left = pad_n <= 0 ? 0 : align == '<' ? 0 : align == '^' ? pad_n / 2 : pad_n;
    i64 right = pad_n <= 0 ? 0 : pad_n - left;
    i64 la = fmt_repeat_len(flen, left);
    i64 rb = fmt_repeat_len(flen, right);
    u8 *q;
    Str *r = str_buf(la + tot + rb, &q);
    q = put_fill(q, fp, flen, left);
    q = put_sp(q, sp, sl);
    q = write_grouped(q, d, dlen, end, 0, step, (u8)f->comma);
    put_fill(q, fp, flen, right);
    return r;
}

// Formats u64 magnitude into buf+72 backwards according to f->typ, then lays out via number_bytes.
static Str *fmt_u64(u64 mag, int neg, const Spec *f) {
    u8 buf[72];
    u8 *end = buf + 72, *p = end;
    char prefix[2] = {'0', (char)f->typ};
    i64 plen = 0;

    if (f->typ == 'x' || f->typ == 'X') {
        const char *hex = f->typ == 'X' ? hex_hi : hex_lo;
        do {
            *--p = (u8)hex[mag & 15];
            mag >>= 4;
        } while (mag);
        if (f->alt) plen = 2;
    } else if (f->typ == 'b') {
        do {
            *--p = (u8)('0' + (mag & 1));
            mag >>= 1;
        } while (mag);
        if (f->alt) plen = 2;
    } else if (f->typ == 'o') {
        do {
            *--p = (u8)('0' + (mag & 7));
            mag >>= 3;
        } while (mag);
        if (f->alt) plen = 2;
    } else {
        while (mag >= 100) {
            u64 q = mag / 100;
            u64 r = (mag - q * 100) * 2;
            mag = q;
            p -= 2;
            p[0] = (u8)dec200[r];
            p[1] = (u8)dec200[r + 1];
        }
        if (mag >= 10) {
            u64 r = mag * 2;
            p -= 2;
            p[0] = (u8)dec200[r];
            p[1] = (u8)dec200[r + 1];
        } else {
            *--p = (u8)('0' + mag);
        }
    }
    return number_bytes(f, neg, prefix, plen, p, end - p, NULL);
}

// Slow path for fmtInt when sign, comma, alt, align, huge width, or 'c' is used.
static __attribute__((noinline)) Str *fmtIntSlow(i64 n, Str *fill, i64 flags, i64 width, i64 prec) {
    Spec f = spec(fill, flags, width, prec);
    if (f.typ == 'c') {
        if (f.align == 0) f.align = '<';
        Str *c = chr(n);
        if (f.width == 0) return c;
        return rt_pad(c, f.fill, f.align, f.width);
    }
    int neg = n < 0;
    u64 mag = neg ? (u64)0 - (u64)n : (u64)n;
    return fmt_u64(mag, neg, &f);
}

Str *fmtInt(i64 n, Str *fill, i64 flags, i64 width, i64 prec) {
    // Fast path: align == 0, sign == 0, comma == 0, alt == 0 (covers :d, :x, :X, :o, :b, :03d, :08x, :10d, etc.).
    if ((flags & ~(((i64)0xff << 16) | ((i64)1 << 33))) == 0) {
        i64 typ = (flags >> 16) & 0xff;
        if (typ != 'c') {
            int neg = n < 0;
            u64 mag = neg ? (u64)0 - (u64)n : (u64)n;
            u8 buf[64];
            u8 *end = buf + 64, *p = end;
            if (typ != 'x' && typ != 'X' && typ != 'b' && typ != 'o') {
                if (mag < 100000000ULL) {
                    u32 v = (u32)mag;
                    while (v >= 100U) {
                        u32 q = v / 100U;
                        u32 r = (v - q * 100U) * 2U;
                        v = q;
                        p -= 2;
                        p[0] = (u8)dec200[r];
                        p[1] = (u8)dec200[r + 1];
                    }
                    if (v >= 10U) {
                        u32 r = v * 2U;
                        p -= 2;
                        p[0] = (u8)dec200[r];
                        p[1] = (u8)dec200[r + 1];
                    } else {
                        *--p = (u8)('0' + v);
                    }
                } else {
                    while (mag >= 100) {
                        u64 q = mag / 100;
                        u64 r = (mag - q * 100) * 2;
                        mag = q;
                        p -= 2;
                        p[0] = (u8)dec200[r];
                        p[1] = (u8)dec200[r + 1];
                    }
                    if (mag >= 10) {
                        u64 r = mag * 2;
                        p -= 2;
                        p[0] = (u8)dec200[r];
                        p[1] = (u8)dec200[r + 1];
                    } else {
                        *--p = (u8)('0' + mag);
                    }
                }
            } else if (typ == 'x' || typ == 'X') {
                const char *hex = typ == 'X' ? hex_hi : hex_lo;
                do {
                    *--p = (u8)hex[mag & 15];
                    mag >>= 4;
                } while (mag);
            } else if (typ == 'b') {
                do {
                    *--p = (u8)('0' + (mag & 1));
                    mag >>= 1;
                } while (mag);
            } else {
                do {
                    *--p = (u8)('0' + (mag & 7));
                    mag >>= 3;
                } while (mag);
            }
            i64 dlen = end - p;
            i64 tot = neg + dlen;
            i64 pad_n = (i64)((u64)width - (u64)tot);
            if (pad_n <= 0) {
                u8 *qp;
                Str *r = str_buf(tot, &qp);
                u8 *q = qp;
                if (neg) *q++ = '-';
                copy_bytes(q, p, dlen);
                return r;
            }
            if ((u64)pad_n <= 1024 && fill->len == 1) {
                i64 zero = (flags >> 33) & 1;
                u8 fc = fill->p[0];
                if (zero) {
                    if (fc == ' ') fc = '0';
                    u8 *qp;
                    Str *r = str_buf(width, &qp);
                    u8 *q = qp;
                    if (neg) *q++ = '-';
                    fill_byte(q, fc, pad_n);
                    copy_bytes(q + pad_n, p, dlen);
                    return r;
                }
                u8 *qp;
                Str *r = str_buf(width, &qp);
                u8 *q = qp;
                fill_byte(q, fc, pad_n);
                q += pad_n;
                if (neg) *q++ = '-';
                copy_bytes(q, p, dlen);
                return r;
            }
        }
    }
    return fmtIntSlow(n, fill, flags, width, prec);
}

Str *fmtBig(Big *n, Str *fill, i64 flags, i64 width, i64 prec) {
    Spec f = spec(fill, flags, width, prec);
    if (f.typ == 'c') {
        if (f.align == 0) f.align = '<';
        Str *c = chr(bigToInt(n));
        if (f.width == 0) return c;
        return rt_pad(c, f.fill, f.align, f.width);
    }
    if (n->n <= 1) {
        u64 mag = n->n ? n->d[0] : 0;
        return fmt_u64(mag, n->neg != 0, &f);
    }
    i64 base = f.typ == 'x' || f.typ == 'X' ? 16 : f.typ == 'b' ? 2 : f.typ == 'o' ? 8 : 10;
    char prefix[2] = {'0', (char)f.typ};
    i64 plen = base != 10 && f.alt ? 2 : 0;
    Str *d = bigText(n, base);
    if (f.typ == 'X') d = str_upper(d);
    return number_bytes(&f, bigSign(n) < 0, prefix, plen, d->p, d->len, d);
}

static inline i64 index_byte_raw(const u8 *p, i64 len, u8 c) {
    for (i64 i = 0; i < len; i++)
        if (p[i] == c) return i;
    return -1;
}

static inline i64 trimmed_len(const u8 *p, i64 len) {
    if (index_byte_raw(p, len, '.') < 0) return len;
    while (len > 0 && p[len - 1] == '0') len--;
    while (len > 0 && p[len - 1] == '.') len--;
    return len;
}

// general is the format g; all keeps the zeros at the end (the flag #).
static Str *general_layout(const Spec *f, int neg, f64 a, i64 prec, int point, int all, int upper) {
    Str *s = formatFloat(a, 'e', prec - 1);
    i64 e = index_byte_raw(s->p, s->len, 'e');
    // strconv.Atoi of the exponent: a sign and at least two digits
    i64 exp = 0;
    for (i64 i = e + 2; i < s->len; i++) exp = exp * 10 + (s->p[i] - '0');
    if (s->p[e + 1] == '-') exp = -exp;
    i64 limit = point ? prec - 1 : prec;

    u8 stack[128];
    if (exp < -4 || exp >= limit) {
        i64 mlen = all ? e : trimmed_len(s->p, e);
        i64 elen = s->len - e;
        int need_dot = f->alt && index_byte_raw(s->p, mlen, '.') < 0;
        i64 dlen = mlen + need_dot + elen;
        if (dlen <= (i64)sizeof stack) {
            copy_bytes(stack, s->p, mlen);
            i64 pos = mlen;
            if (need_dot) stack[pos++] = '.';
            copy_bytes(stack + pos, s->p + e, elen);
            if (upper) stack[pos] = 'E';
            return number_bytes(f, neg, "", 0, stack, dlen, NULL);
        }
        u8 *q;
        Str *d = str_buf(dlen, &q);
        copy_bytes(q, s->p, mlen);
        i64 pos = mlen;
        if (need_dot) q[pos++] = '.';
        copy_bytes(q + pos, s->p + e, elen);
        if (upper) q[pos] = 'E';
        return number_bytes(f, neg, "", 0, d->p, d->len, d);
    }

    i64 p = prec - 1 - exp;
    Str *d = formatFloat(a, 'f', p > 0 ? p : 0);
    i64 dlen = all ? d->len : trimmed_len(d->p, d->len);
    int has_dot = index_byte_raw(d->p, dlen, '.') >= 0;
    int add_p0 = point && !has_dot;
    int add_dot = !add_p0 && f->alt && !has_dot;
    if (!add_p0 && !add_dot) {
        return number_bytes(f, neg, "", 0, d->p, dlen, dlen == d->len ? d : NULL);
    }
    i64 extra = add_p0 ? 2 : 1;
    i64 nlen = dlen + extra;
    if (nlen <= (i64)sizeof stack) {
        copy_bytes(stack, d->p, dlen);
        stack[dlen] = '.';
        if (add_p0) stack[dlen + 1] = '0';
        return number_bytes(f, neg, "", 0, stack, nlen, NULL);
    }
    u8 *q;
    Str *r = str_buf(nlen, &q);
    copy_bytes(q, d->p, dlen);
    q[dlen] = '.';
    if (add_p0) q[dlen + 1] = '0';
    return number_bytes(f, neg, "", 0, r->p, r->len, r);
}

static Str *finish_float_str(const Spec *f, int neg, Str *d, int add_pct) {
    i64 dlen = d->len;
    int need_dot = f->alt && index_byte_raw(d->p, dlen, '.') < 0;
    if (!need_dot && !add_pct) {
        return number_bytes(f, neg, "", 0, d->p, dlen, d);
    }
    i64 dot_pos = dlen;
    if (need_dot) {
        i64 i = 0;
        while (i < dlen && d->p[i] != 'e' && d->p[i] != 'E') i++;
        dot_pos = i;
    }
    i64 nlen = dlen + need_dot + add_pct;
    u8 stack[128];
    if (nlen <= (i64)sizeof stack) {
        if (need_dot) {
            copy_bytes(stack, d->p, dot_pos);
            stack[dot_pos] = '.';
            copy_bytes(stack + dot_pos + 1, d->p + dot_pos, dlen - dot_pos);
        } else {
            copy_bytes(stack, d->p, dlen);
        }
        if (add_pct) stack[dlen + need_dot] = '%';
        return number_bytes(f, neg, "", 0, stack, nlen, NULL);
    }
    u8 *q;
    Str *r = str_buf(nlen, &q);
    if (need_dot) {
        copy_bytes(q, d->p, dot_pos);
        q[dot_pos] = '.';
        copy_bytes(q + dot_pos + 1, d->p + dot_pos, dlen - dot_pos);
    } else {
        copy_bytes(q, d->p, dlen);
    }
    if (add_pct) q[dlen + need_dot] = '%';
    return number_bytes(f, neg, "", 0, r->p, r->len, r);
}

static __attribute__((noinline)) Str *fmtFloatSlow(f64 x, Str *fill, i64 flags, i64 width, i64 prec) {
    Spec f = spec(fill, flags, width, prec);
    union {
        f64 f;
        u64 u;
    } bx;
    bx.f = x;
    u64 u = bx.u;
    u64 au = u & 0x7fffffffffffffffULL;
    if (au >= 0x7ff0000000000000ULL) {
        int nan = au > 0x7ff0000000000000ULL;
        int neg = (u >> 63) && !nan;
        f.comma = 0;
        const char *txt;
        i64 len = 3;
        if (f.typ == 'E' || f.typ == 'F' || f.typ == 'G') {
            txt = nan ? "NAN" : "INF";
        } else if (f.typ == '%') {
            txt = nan ? "nan%" : "inf%";
            len = 4;
        } else {
            txt = nan ? "nan" : "inf";
        }
        return number_bytes(&f, neg, "", 0, (const u8 *)txt, len, NULL);
    }
    int neg = (int)(u >> 63);
    i64 p = f.prec < 0 ? 6 : f.prec;

    union {
        u64 u;
        f64 f;
    } ba;
    ba.u = au;
    f64 a = ba.f;

    switch (f.typ) {
    case 'f':
    case 'F':
        return finish_float_str(&f, neg, formatFloat(a, 'f', p), 0);
    case 'e':
    case 'E':
        return finish_float_str(&f, neg, formatFloat(a, f.typ, p), 0);
    case '%': {
        f64 pc = a * 100.0;
        union {
            f64 f;
            u64 u;
        } bp;
        bp.f = pc;
        if (bp.u == 0x7ff0000000000000ULL) {
            f.comma = 0;
            return number_bytes(&f, neg, "", 0, (const u8 *)"inf%", 4, NULL);
        }
        return finish_float_str(&f, neg, formatFloat(pc, 'f', p), 1);
    }
    case 'g':
    case 'G':
        return general_layout(&f, neg, a, p > 1 ? p : 1, 0, (int)f.alt, f.typ == 'G');
    default:
        if (f.prec < 0) return finish_float_str(&f, neg, showFloat(a), 0);
        return general_layout(&f, neg, a, p > 1 ? p : 1, 1, (int)f.alt, 0);
    }
}

Str *fmtFloat(f64 x, Str *fill, i64 flags, i64 width, i64 prec) {
    // Leaf tail-call fast path when align/sign/comma/alt/zero/width are all absent and x is finite.
    if ((flags & ~((i64)0xff << 16)) == 0 && width == 0) {
        union {
            f64 f;
            u64 u;
        } bx;
        bx.f = x;
        if ((bx.u & 0x7fffffffffffffffULL) < 0x7ff0000000000000ULL) {
            i64 typ = (flags >> 16) & 0xff;
            if (typ == 'f' || typ == 'F') return formatFloat(x, 'f', prec < 0 ? 6 : prec);
            if (typ == 'e' || typ == 'E') return formatFloat(x, typ, prec < 0 ? 6 : prec);
            if (typ == 0 && prec < 0) return showFloat(x);
        }
    }
    return fmtFloatSlow(x, fill, flags, width, prec);
}

Str *fmtStr(Str *s, Str *fill, i64 flags, i64 width, i64 prec) {
    Spec f = spec(fill, flags, width, prec);
    if (f.prec >= 0) {
        i64 i = 0;
        const u8 *p = s->p;
        i64 len = s->len;
        for (i64 j = 0; j < len;) {
            if (i == f.prec) {
                s = strSub(s, 0, j);
                break;
            }
            j += p[j] < 0x80 ? 1 : strRuneLen(s, j);
            i++;
        }
    }
    if (f.width == 0) return s;
    if (f.align == 0) f.align = '<';
    u8 zc = '0';
    Str zfill = {1, &zc};
    Str *pf = (f.zero && f.fill->len == 1 && f.fill->p[0] == ' ') ? &zfill : f.fill;
    return rt_pad(s, pf, f.align, f.width);
}
