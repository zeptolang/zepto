// f-string formats: the "--- f-string formats ---" part of runtime/rt.go (spec.number, padFill,
// fmtInt, fmtBig, fmtFloat, general, fmtStr), with the spec passed as fill, flags, width and prec.
#include "rt.h"
#include "strings.h"

typedef struct {
    Str *fill;
    i64 align, sign, typ, comma, alt, zero, width, prec;
} Spec;

static Spec spec(Str *fill, i64 flags, i64 width, i64 prec) {
    Spec f;
    f.fill = fill;
    f.align = flags & 0xff;
    f.sign = flags >> 8 & 0xff;
    f.typ = flags >> 16 & 0xff;
    f.comma = flags >> 24 & 0xff;
    f.alt = flags >> 32 & 1;
    f.zero = flags >> 33 & 1;
    f.width = width;
    f.prec = prec;
    return f;
}

static Str *lit(const char *p, i64 n) { return str_new((const u8 *)p, n); }

static int is_alnum(u8 c) { return (c >= '0' && c <= '9') || (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z'); }

// The digits end where grouping stops, and the group size.
static i64 group_end(Spec *f, Str *d, i64 *step) {
    i64 end = 0;
    while (end < d->len && is_alnum(d->p[end]) && d->p[end] != 'e' && d->p[end] != 'E') end++;
    *step = 3;
    if (f->typ == 'x' || f->typ == 'X' || f->typ == 'b' || f->typ == 'o') {
        *step = 4;
        end = d->len;
    }
    return end;
}

static i64 commas(i64 len, i64 step) { return len > 0 ? (len - 1) / step : 0; }

// group in spec.number, with k zeros put in front of d first
static Str *group(Spec *f, Str *d, i64 k) {
    if (f->comma == 0 && k == 0) return d;
    i64 step = 3, end = 0;
    if (f->comma) end = group_end(f, d, &step) + k;
    i64 nc = f->comma ? commas(end, step) : 0;
    u8 *q;
    Str *r = str_buf(k + d->len + nc, &q);
    i64 first = f->comma ? end - nc * step : end; // digits before the first comma
    i64 j = 0;
    for (i64 i = 0; i < end; i++) {
        if (f->comma && i > 0 && (i - first) % step == 0) q[j++] = (u8)f->comma;
        q[j++] = i < k ? '0' : d->p[i - k];
    }
    memcpy(q + j, d->p + (end - k), d->len - (end - k));
    return r;
}

// the length of group(d with k zeros in front)
static i64 group_len(Spec *f, Str *d, i64 k) {
    i64 step;
    i64 end = group_end(f, d, &step) + k;
    return k + d->len + commas(end, step);
}

static Str *pad_fill(Spec *f) {
    if (f->zero && f->fill->len == 1 && f->fill->p[0] == ' ') return lit("0", 1);
    return f->fill;
}

// spec.number lays out a sign, an optional prefix and digits.
static Str *number(Spec *f, int neg, const char *prefix, i64 plen, Str *digits) {
    char sb[4];
    i64 sl = 0;
    if (neg) sb[sl++] = '-';
    else if (f->sign == '+' || f->sign == ' ') sb[sl++] = (char)f->sign;
    for (i64 i = 0; i < plen; i++) sb[sl++] = prefix[i];
    Str *sign = lit(sb, sl);
    if ((f->zero && f->align == 0) || f->align == '=') {
        Str *fill = pad_fill(f), *body;
        if (fill->len == 1 && fill->p[0] == '0') { // also {x:0=10} and {x:=010}
            i64 k = 0;
            while (f->comma != 0 && sl + group_len(f, digits, k) < f->width) k++;
            body = group(f, digits, k);
        } else {
            body = group(f, digits, 0);
        }
        return rt_cat(sign, rt_pad(body, fill, '>', (i64)((u64)f->width - (u64)sl)));
    }
    i64 align = f->align ? f->align : '>';
    return rt_pad(rt_cat(sign, group(f, digits, 0)), pad_fill(f), align, f->width);
}

Str *fmtBig(Big *n, Str *fill, i64 flags, i64 width, i64 prec) {
    Spec f = spec(fill, flags, width, prec);
    if (f.typ == 'c') {
        if (f.align == 0) f.align = '<';
        return rt_pad(chr(bigToInt(n)), f.fill, f.align, f.width);
    }
    i64 base = f.typ == 'x' || f.typ == 'X' ? 16 : f.typ == 'b' ? 2 : f.typ == 'o' ? 8 : 10;
    char prefix[2] = {'0', (char)f.typ};
    i64 plen = base != 10 && f.alt ? 2 : 0;
    Str *d = bigText(n, base);
    if (f.typ == 'X') d = str_upper(d);
    return number(&f, bigSign(n) < 0, prefix, plen, d);
}

Str *fmtInt(i64 n, Str *fill, i64 flags, i64 width, i64 prec) { return fmtBig(bigOf(n), fill, flags, width, prec); }

static i64 index_byte(Str *s, u8 c) {
    for (i64 i = 0; i < s->len; i++)
        if (s->p[i] == c) return i;
    return -1;
}

// TrimRight(TrimRight(m, "0"), ".") when m has a point
static Str *trim_zeros(Str *m) {
    if (index_byte(m, '.') < 0) return m;
    i64 n = m->len;
    while (n > 0 && m->p[n - 1] == '0') n--;
    while (n > 0 && m->p[n - 1] == '.') n--;
    return str_new(m->p, n);
}

// general is the format g; all keeps the zeros at the end (the flag #).
static Str *general(f64 a, i64 prec, int point, int all) {
    Str *s = formatFloat(a, 'e', prec - 1);
    i64 e = index_byte(s, 'e');
    // strconv.Atoi of the exponent: a sign and at least two digits
    i64 exp = 0;
    for (i64 i = e + 2; i < s->len; i++) exp = exp * 10 + (s->p[i] - '0');
    if (s->p[e + 1] == '-') exp = -exp;
    i64 limit = point ? prec - 1 : prec;
    if (exp < -4 || exp >= limit) {
        Str *m = str_new(s->p, e);
        return rt_cat(all ? m : trim_zeros(m), str_new(s->p + e, s->len - e));
    }
    i64 p = prec - 1 - exp;
    Str *d = formatFloat(a, 'f', p > 0 ? p : 0);
    if (!all) d = trim_zeros(d);
    if (point && index_byte(d, '.') < 0) d = rt_cat(d, lit(".0", 2));
    return d;
}

Str *fmtFloat(f64 x, Str *fill, i64 flags, i64 width, i64 prec) {
    Spec f = spec(fill, flags, width, prec);
    u64 u;
    memcpy(&u, &x, 8);
    int nan = (u & 0x7fffffffffffffff) > 0x7ff0000000000000;
    int inf = (u & 0x7fffffffffffffff) == 0x7ff0000000000000;
    int neg = (u >> 63) && !nan;
    u &= 0x7fffffffffffffff;
    f64 a;
    memcpy(&a, &u, 8);
    if (nan || inf) {
        f.comma = 0;
        Str *d = showFloat(a);
        if (f.typ == 'E' || f.typ == 'F' || f.typ == 'G') d = str_upper(d);
        else if (f.typ == '%') d = rt_cat(d, lit("%", 1));
        return number(&f, neg, "", 0, d);
    }
    f64 pc = a * 100;
    u64 pu;
    memcpy(&pu, &pc, 8);
    if (f.typ == '%' && pu == 0x7ff0000000000000) { // a * 100 is too large
        f.comma = 0;
        return number(&f, neg, "", 0, lit("inf%", 4));
    }
    i64 p = f.prec < 0 ? 6 : f.prec;
    Str *d;
    switch (f.typ) {
    case 'f':
    case 'F':
        d = formatFloat(a, 'f', p);
        break;
    case 'e':
    case 'E':
        d = formatFloat(a, f.typ, p);
        break;
    case '%':
        d = rt_cat(formatFloat(a * 100, 'f', p), lit("%", 1));
        break;
    case 'g':
    case 'G':
        d = general(a, p > 1 ? p : 1, 0, (int)f.alt);
        if (f.typ == 'G') d = str_upper(d);
        break;
    default:
        d = f.prec < 0 ? showFloat(a) : general(a, p > 1 ? p : 1, 1, (int)f.alt);
    }
    if (f.alt && index_byte(d, '.') < 0) { // the flag # keeps the point even if no digit follows it
        i64 i = 0;
        while (i < d->len && d->p[i] != 'e' && d->p[i] != 'E' && d->p[i] != '%') i++;
        d = rt_cat(rt_cat(str_new(d->p, i), lit(".", 1)), str_new(d->p + i, d->len - i));
    }
    return number(&f, neg, "", 0, d);
}

Str *fmtStr(Str *s, Str *fill, i64 flags, i64 width, i64 prec) {
    Spec f = spec(fill, flags, width, prec);
    if (f.prec >= 0) {
        i64 i = 0;
        for (i64 j = 0; j < s->len; j += strRuneLen(s, j)) {
            if (i == f.prec) {
                s = strSub(s, 0, j);
                break;
            }
            i++;
        }
    }
    if (f.align == 0) f.align = '<';
    return rt_pad(s, pad_fill(&f), f.align, f.width);
}
