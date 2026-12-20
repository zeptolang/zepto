// Strings.
#include "rt.h"

Str *str_buf(i64 len, u8 **p) {
    Str *s = rt_alloc(sizeof(Str) + len, ATOMIC);
    s->len = len;
    s->p = (u8 *)(s + 1);
    *p = (u8 *)(s + 1);
    return s;
}

Str *str_new(const u8 *p, i64 len) {
    u8 *b;
    Str *s = str_buf(len, &b);
    memcpy(b, p, len);
    return s;
}

Str *str_c(const char *c) {
    i64 n = 0;
    while (c[n]) n++;
    return str_new((const u8 *)c, n);
}

i64 strEq(Str *a, Str *b) { return a->len == b->len && memcmp(a->p, b->p, a->len) == 0; }

i64 strCmp(Str *a, Str *b) {
    i64 n = a->len < b->len ? a->len : b->len;
    int c = memcmp(a->p, b->p, n);
    if (c != 0) return c;
    return a->len < b->len ? -1 : a->len > b->len;
}
