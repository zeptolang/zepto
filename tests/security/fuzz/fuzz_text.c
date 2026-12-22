// Fuzzer of the text functions that services give the words of strangers to: html, links, csv, dates, numbers, urls,
// and the string functions with their sizes. The first byte picks the function.
#include "desc.h"
#include "host.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

Str *address(i64 list, Str *s);
Str *escapeHTML(Str *s);
List *csv_rows_(Str *s);
Str *csv_text_(List *rows);
Str *quote_url_(Str *s);
i64 rt_is_time(Str *s, i64 datetime);
i64 unix_time_(Str *s);
Str *add_days_(Str *s, i64 n);
i64 days_between_(Str *a, Str *b);
i64 strEq(Str *a, Str *b);
void *parse_int(Str *s);
void *parse_float(Str *s);
Str *str_replace_(Str *s, Str *old, Str *new, i64 n);
List *str_split_(Str *s, Str *sep);
List *str_split(Str *s);
List *str_splitlines(Str *s);
List *strChars(Str *s);
Str *str_strip_(Str *s, Str *c);
Str *str_capitalize(Str *s);
Str *str_upper(Str *s);
Str *str_lower(Str *s);
i64 str_find_(Str *s, Str *x, i64 from);
i64 str_count(Str *s, Str *x);
Str *str_join(Str *sep, List *l);
Str *str_center_(Str *s, i64 w, Str *f);
Str *str_zfill(Str *s, i64 n);
Str *strSlice(Str *s, i64 a, i64 ka, i64 b, i64 kb, i64 step);
Str *quote(Str *s);

typedef struct In {
    const u8 *p;
    i64 n;
    int kind;
} In;

// What a browser runs: it leaves out tabs and line ends, and what stands in front up to a space.
static bool runs(Str *s) {
    char t[16];
    i64 n = 0, i = 0;
    while (i < s->len && s->p[i] <= ' ') i++;
    for (; i < s->len && n < 11; i++)
        if (s->p[i] != '\t' && s->p[i] != '\n' && s->p[i] != '\r') t[n++] = (char)(s->p[i] | (s->p[i] >= 'A' && s->p[i] <= 'Z' ? 32 : 0));
    return (n >= 11 && !memcmp(t, "javascript:", 11)) || (n >= 9 && !memcmp(t, "vbscript:", 9)) || (n >= 5 && !memcmp(t, "data:", 5));
}

static void go(void *arg) {
    In *in = arg;
    Str *s = str_new(in->p, in->n);
    i64 half = in->n / 2;
    Str *a = str_new(in->p, half), *b = str_new(in->p + half, in->n - half);
    switch (in->kind) {
    case 0: {
        Str *l = address(0, s);
        if (runs(l)) host_bug("a link that a browser runs");
        address(1, s);
        break;
    }
    case 1: {
        Str *e = escapeHTML(s);
        for (i64 i = 0; i < e->len; i++)
            if (e->p[i] == '<' || e->p[i] == '>' || e->p[i] == '"' || e->p[i] == '\'') host_bug("a character that must be escaped");
        break;
    }
    case 2: {
        List *rows = csv_rows_(s);
        List *again = csv_rows_(csv_text_(rows));
        (void)again;
        break;
    }
    case 3: {
        Str *q = quote_url_(s);
        for (i64 i = 0; i < q->len; i++)
            if (q->p[i] <= ' ' || q->p[i] >= 0x7f || strchr("\"<>&?#/'", q->p[i])) host_bug("a character that must be quoted in a url");
        break;
    }
    case 4:
        rt_is_time(s, 0), rt_is_time(s, 1);
        if (rt_is_time(a, 0) && rt_is_time(b, 0)) days_between_(a, b), add_days_(a, unix_time_(b));
        else unix_time_(s);
        break;
    case 5: parse_int(s), parse_float(s); break;
    case 6: str_replace_(a, b->len ? str_new(b->p, 1 + b->len % 3 > b->len ? b->len : 1 + b->len % 3) : b, b, -1), str_split_(a, b), str_find_(a, b, 0), str_count(a, b), str_strip_(a, b); break;
    case 7: str_split(s), str_splitlines(s), strChars(s), str_capitalize(s), str_upper(s), str_lower(s), quote(s); break;
    default: {
        if (in->n < 24) return;
        i64 x[3];
        memcpy(x, in->p, 24);
        s = str_new(in->p + 24, in->n - 24);
        strSlice(s, x[0], x[2] & 1, x[1], x[2] >> 1 & 1, x[2] >> 2);
        str_center_(s, x[0] % 5000, s), str_zfill(s, x[1] % 5000);
    }
    }
}

int LLVMFuzzerTestOneInput(const u8 *data, size_t size) {
    if (size < 1) return 0;
    u8 *copy = malloc(size);
    memcpy(copy, data + 1, size - 1);
    In in = {copy, (i64)size - 1, data[0] % 9};
    host_run(go, &in);
    free(copy);
    return 0;
}
