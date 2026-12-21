// JSON as runtime/json.go: the same parser (same errors at the same line and column), the same
// conversion into the type that is asked for, by its type description, and the same writer.
// Where json.go generates a function per type (json.go of the compiler), this walks the description.
#include "desc.h"
#include "json.h"
#include "rt.h"
#include "strings.h"

List *list_new(i64 len, i64 esz, int kind);
void *map_new(Desc *kd, i64 kkind, i64 vkind);
void map_set(void *m, u64 k, u64 v);
void *setFrom(List *l, Desc *kd, i64 kkind);
i64 map_next(void *m, i64 i, i64 n);
u64 map_key(void *m, i64 j);
u64 map_val(void *m, i64 j);
Str *showInt(i64 v);
i64 strEq(Str *a, Str *b);
u64 value_copy(Desc *d, u64 v);

enum { DEPTH = 10000 }; // how deep JSON may be nested, in requests and in the data file

// --- the tree ---

static _Noreturn void pfail(Parser *p, const char *what, Str *more) {
    i64 line = 1, last = -1;
    for (i64 k = 0; k < p->i; k++)
        if (p->s[k] == '\n') line++, last = k;
    if (more) failf("JSON: line %d, column %d: %c%s", line, p->i - last, what, more);
    failf("JSON: line %d, column %d: %c", line, p->i - last, what);
}

static void space(Parser *p) {
    while (p->i < p->n && (p->s[p->i] == ' ' || p->s[p->i] == '\t' || p->s[p->i] == '\r' || p->s[p->i] == '\n')) p->i++;
}

static u8 peek(Parser *p) {
    space(p);
    if (p->i < p->n) return p->s[p->i];
    pfail(p, "the text ends too early", 0);
}

static Str *sub(Parser *p, i64 a, i64 b) { return str_new(p->s + a, b - a); }

static void push(JNode *n, JNode *c, Str *key) {
    if (n->n == n->cap) {
        i64 cap = n->cap ? n->cap * 2 : 4;
        JNode **l = rt_alloc(cap * 8, SCAN);
        Str **k = rt_alloc(cap * 8, SCAN);
        if (n->n) {
            memcpy(l, n->list, n->n * 8);
            memcpy(k, n->keys, n->n * 8);
        }
        n->list = l, n->keys = k, n->cap = cap;
    }
    n->list[n->n] = c;
    n->keys[n->n] = key;
    n->n++;
}

// The grammar of a JSON number, as json.Valid checks it: -?(0|[1-9]\d*)(\.\d+)?([eE][+-]?\d+)?
static bool valid_number(const u8 *s, i64 n) {
    i64 i = 0;
#define DIG(k) ((k) < n && s[k] >= '0' && s[k] <= '9')
    if (i < n && s[i] == '-') i++;
    if (!DIG(i)) return false;
    if (s[i] == '0') i++;
    else
        while (DIG(i)) i++;
    if (i < n && s[i] == '.') {
        i++;
        if (!DIG(i)) return false;
        while (DIG(i)) i++;
    }
    if (i < n && (s[i] == 'e' || s[i] == 'E')) {
        i++;
        if (i < n && (s[i] == '+' || s[i] == '-')) i++;
        if (!DIG(i)) return false;
        while (DIG(i)) i++;
    }
#undef DIG
    return i == n;
}

static i64 hexval(u8 c) {
    if (c >= '0' && c <= '9') return c - '0';
    if ((c | 0x20) >= 'a' && (c | 0x20) <= 'f') return (c | 0x20) - 'a' + 10;
    return -1;
}

static i32 hex4(Parser *p) {
    if (p->i + 4 <= p->n) {
        i32 v = 0;
        bool ok = true;
        for (i64 k = 0; k < 4; k++) {
            i64 h = hexval(p->s[p->i + k]);
            if (h < 0) ok = false;
            v = v * 16 + (i32)h;
        }
        if (ok) {
            p->i += 4;
            return v;
        }
    }
    pfail(p, "bad \\u escape", 0);
}

static bool surrogate(i32 r) { return r >= 0xD800 && r < 0xE000; }

static i64 put_rune(u8 *b, i32 r) { // utf8.AppendRune for a valid rune
    if (r < 0x80) return b[0] = (u8)r, 1;
    if (r < 0x800) return b[0] = (u8)(0xC0 | r >> 6), b[1] = (u8)(0x80 | (r & 0x3F)), 2;
    if (r < 0x10000) return b[0] = (u8)(0xE0 | r >> 12), b[1] = (u8)(0x80 | (r >> 6 & 0x3F)), b[2] = (u8)(0x80 | (r & 0x3F)), 3;
    b[0] = (u8)(0xF0 | r >> 18), b[1] = (u8)(0x80 | (r >> 12 & 0x3F)), b[2] = (u8)(0x80 | (r >> 6 & 0x3F)), b[3] = (u8)(0x80 | (r & 0x3F));
    return 4;
}

static Str *pstr(Parser *p) {
    p->i++;
    i64 start = p->i;
    while (p->i < p->n && p->s[p->i] != '"' && p->s[p->i] != '\\' && p->s[p->i] >= ' ') p->i++;
    if (p->i < p->n && p->s[p->i] == '"') {
        p->i++;
        return sub(p, start, p->i - 1);
    }
    Buf b = {0};
    buf_add(&b, p->s + start, p->i - start);
    for (;;) {
        if (p->i >= p->n) pfail(p, "a string is not closed", 0);
        u8 c = p->s[p->i];
        if (c < ' ') pfail(p, "a control character in a string must be escaped", 0);
        p->i++;
        if (c == '"') return buf_done(&b);
        if (c != '\\') {
            buf_add(&b, &c, 1);
            continue;
        }
        if (p->i >= p->n) pfail(p, "a string is not closed", 0);
        c = p->s[p->i++];
        const char *from = "\"\\/bfnrt", *to = "\"\\/\b\f\n\r\t";
        i64 j = 0;
        while (from[j] && from[j] != c) j++;
        if (from[j]) {
            buf_add(&b, (const u8 *)to + j, 1);
        } else if (c == 'u') {
            i32 r = hex4(p);
            if (surrogate(r)) {
                if (p->i + 2 <= p->n && p->s[p->i] == '\\' && p->s[p->i + 1] == 'u') {
                    p->i += 2;
                    i32 r2 = hex4(p);
                    // utf16.DecodeRune: U+FFFD unless r is the first half and r2 the second
                    if (r >= 0xD800 && r < 0xDC00 && r2 >= 0xDC00 && r2 < 0xE000) r = ((r - 0xD800) << 10 | (r2 - 0xDC00)) + 0x10000;
                    else r = 0xFFFD;
                }
                if (surrogate(r) || r == 0xFFFD) pfail(p, "half a character in a \\u escape", 0);
            }
            u8 e[4];
            buf_add(&b, e, put_rune(e, r));
        } else {
            p->i--;
            pfail(p, "unknown escape in a string", 0);
        }
    }
}

static i64 rune_width(const u8 *s, i64 n) { // the width of the first rune, as utf8.DecodeRuneInString
    u8 c = s[0];
    if (c < 0x80) return 1;
    i64 need = c < 0xC2 ? 0 : c < 0xE0 ? 2 : c < 0xF0 ? 3 : c < 0xF5 ? 4 : 0;
    if (need == 0 || n < need) return 1;
    u8 lo = c == 0xE0 ? 0xA0 : c == 0xF0 ? 0x90 : 0x80, hi = c == 0xED ? 0x9F : c == 0xF4 ? 0x8F : 0xBF;
    if (s[1] < lo || s[1] > hi) return 1;
    for (i64 k = 2; k < need; k++)
        if (s[k] < 0x80 || s[k] > 0xBF) return 1;
    return need;
}

static JNode *pvalue(Parser *p, JNode *parent, Str *at) {
    JNode *n = rt_alloc(sizeof(JNode), SCAN);
    n->parent = parent, n->at = at;
    u8 c = peek(p);
    if (++p->depth > DEPTH) pfail(p, "nested too deeply", 0);
    if (c == '{' || c == '[') {
        n->kind = c;
        p->i++;
        u8 end = c + 2;
        if (peek(p) == end) {
            p->i++;
            p->depth--;
            return n;
        }
        for (;;) {
            Str *a = rt_sprintf("[%d]", n->n), *k = 0;
            if (c == '{') {
                if (peek(p) != '"') pfail(p, "expected a key in double quotes", 0);
                k = pstr(p);
                if (peek(p) != ':') pfail(p, "expected `:`", 0);
                p->i++;
                a = rt_cat(S("."), k);
            }
            push(n, pvalue(p, n, a), k);
            u8 d = peek(p);
            if (d != ',' && d != end) pfail(p, end == '}' ? "expected `,` or `}`" : "expected `,` or `]`", 0);
            p->i++;
            if (d == end) {
                p->depth--;
                return n;
            }
        }
    } else if (c == '"') {
        n->kind = '"';
        n->text = pstr(p);
    } else if (c == '-' || (c >= '0' && c <= '9')) {
        i64 start = p->i;
        bool f = false;
        while (p->i < p->n) {
            u8 d = p->s[p->i];
            if (!(d == '+' || d == '-' || d == '.' || d == 'e' || d == 'E' || (d >= '0' && d <= '9'))) break;
            f = f || d == '.' || d == 'e' || d == 'E';
            p->i++;
        }
        n->kind = f ? 'f' : 'i';
        n->text = sub(p, start, p->i);
        if (!valid_number(p->s + start, p->i - start)) {
            p->i = start;
            pfail(p, "bad number ", n->text);
        }
    } else {
        static const char words[3][6] = {"true", "false", "null"};
        for (int w = 0; w < 3; w++) {
            i64 len = w == 1 ? 5 : 4;
            if (p->n - p->i >= len && memcmp(p->s + p->i, words[w], len) == 0) {
                p->i += len;
                n->kind = w == 2 ? 'n' : 'b';
                n->text = str_c(words[w]);
                p->depth--;
                return n;
            }
        }
        pfail(p, "unexpected ", quote(sub(p, p->i, p->i + rune_width(p->s + p->i, p->n - p->i))));
    }
    p->depth--;
    return n;
}

// --- conversion into the type that is asked for ---

static Str *path(JNode *n) {
    Str *s = S("");
    for (JNode *m = n; m; m = m->parent) s = rt_cat(m->at, s);
    return s;
}

static bool from_request(JNode *n) {
    while (n->parent) n = n->parent;
    return n->request;
}

static _Noreturn void bad(JNode *n, Str *want) {
    Str *p = path(n);
    if (p->len == 0) p = S("the value");
    if (n->form) failf("JSON: %s should be %s, but it is %s", p, want, quote(n->text));
    const char *have = "";
    switch (n->kind) {
    case 'n': have = "null"; break;
    case 'b': have = "a bool"; break;
    case 'i': have = "an int"; break;
    case 'f': have = "a float"; break;
    case '"': have = "a string"; break;
    case '[': have = "a list"; break;
    case '{': have = "an object"; break;
    }
    failf("JSON: %s should be %s, but it is %c", p, want, have);
}

static int atoi_(Str *s, i64 *out);
static bool rt_float_text(Str *t, f64 *f);

// retype turns the text of a form field into the kind of value that is asked for, where it can.
static void retype(JNode *n, i64 kind) {
    if (!n->form || n->kind != '"') return;
    Str *t = n->text;
    i64 v;
    f64 f;
    switch (kind) {
    case 'i':
        if (atoi_(t, &v) && !(t->len && t->p[0] == '+')) n->kind = 'i';
        break;
    case 'f':
        if (rt_float_text(t, &f) && str_strip(t)->len == t->len && f == f && f - f == f - f) n->kind = 'f', n->text = formatFloat(f, 'g', -1);
        break;
    case 'b':
        if ((t->len == 2 && memcmp(t->p, "on", 2) == 0) || (t->len == 4 && memcmp(t->p, "true", 4) == 0)) n->kind = 'b', n->text = S("true");
        else if (t->len == 5 && memcmp(t->p, "false", 5) == 0) n->kind = 'b';
        break;
    case '[': {
        JNode *one = rt_alloc(sizeof(JNode), SCAN);
        *one = *n;
        one->parent = n, one->at = S("[0]");
        n->kind = '[', n->text = S(""), n->form = false, n->n = 0, n->cap = 0;
        push(n, one, 0);
        break;
    }
    }
}

static void want(JNode *n, i64 kind, const char *what) {
    retype(n, kind);
    if (n->kind != kind) bad(n, str_c(what));
}

static JNode *field(JNode *n, Str *name) {
    for (i64 i = n->n - 1; i >= 0; i--)
        if (strEq(n->keys[i], name)) return n->list[i];
    return 0;
}

static _Noreturn void missing(JNode *n, Str *name) { failf("JSON: %s.%s is missing", path(n), name); }

static void tuple(JNode *n, i64 k) {
    if (n->kind != '[' || n->n != k) bad(n, rt_sprintf("a list of %d values", k));
}

// strconv.Atoi for the text of a JSON int or a key: 1 and *out, or 0 if it does not fit or is no number
static int atoi_(Str *s, i64 *out) {
    i64 i = 0;
    bool neg = false;
    if (s->len > 0 && (s->p[0] == '+' || s->p[0] == '-')) neg = s->p[0] == '-', i = 1;
    if (i == s->len) return 0;
    u64 v = 0;
    for (; i < s->len; i++) {
        u8 c = s->p[i];
        if (c < '0' || c > '9') return 0;
        if (v > ((u64)1 << 63) / 10) return 0;
        v = v * 10 + (c - '0');
        if (v > ((u64)1 << 63)) return 0;
    }
    if (!neg && v == ((u64)1 << 63)) return 0;
    *out = neg ? (i64)(0 - v) : (i64)v;
    return 1;
}

static bool scalar(Desc *d) { return d->kind == K_INT || d->kind == K_FLOAT || d->kind == K_BOOL; }
static bool boxed(Desc *d) { return scalar(d) || d->kind == K_OPT; }

// The variant descriptions of desc.h, with what the compiler adds after the types for JSON: the
// names of the fields ("" when they have none) and the single object of a variant without values.
static Str *variant_field(Variant *v, i64 i) { return (Str *)v->args[v->n + i]; }
static u64 variant_single(Variant *v) { return (u64)v->args[2 * v->n]; }
static bool enum_builtin(Desc *d) { return (i64)d->args[1 + d->n] == 1; }

// A struct: {K_STRUCT, n, name, (field name, field description) * n, default * n}: a default is a
// function of the program that returns the default value of the field (as a word), or 0.
typedef u64 (*Default)(void);
static Default struct_default(Desc *d, i64 i) { return (Default)d->args[1 + 2 * d->n + i]; }
// ... check * n: 0, or a function of the program that returns the message of the first rule of the
// field that its value breaks, or 0.
typedef Str *(*Check)(u64);
static Check struct_check(Desc *d, i64 i) { return (Check)d->args[1 + 3 * d->n + i]; }

// json.go's broken: a value that does not follow a rule such as str(1..200)
static _Noreturn void broken(JNode *n, Str *m) { failf("JSON: %s %s", path(n), m); }

static u64 conv(JNode *n, Desc *d) {
    switch (d->kind) {
    case K_INT: {
        retype(n, 'i');
        if (n->kind != 'i') bad(n, S("an int")); // also 5.0 and 1e3: as in Python, they are floats
        i64 v;
        if (!atoi_(n->text, &v)) bad(n, S("an int of at most 64 bits"));
        if (from_request(n) && (v > ((i64)1 << 53) - 1 || v < -(((i64)1 << 53) - 1))) {
            Str *p = path(n);
            failf("JSON: %s is too large: whole numbers in requests must be between -2^53 and 2^53", p->len ? p : S("the value"));
        }
        return (u64)v;
    }
    case K_BIG:
        want(n, 'i', "an int");
        return (u64)bigLit(n->text);
    case K_FLOAT: {
        retype(n, 'f');
        if (n->kind != 'i' && n->kind != 'f') bad(n, S("a number"));
        f64 f;
        if (rt_parse_float(n->text->p, n->text->len, &f) != 0) {
            Str *p = path(n);
            failf("JSON: %s is too large for a float", p->len ? p : S("the value"));
        }
        return float_bits(f);
    }
    case K_BOOL:
        want(n, 'b', "a bool");
        return n->text->len == 4;
    case K_STR:
        want(n, '"', "a string");
        return (u64)n->text;
    case K_LIST:
    case K_SET: {
        want(n, '[', "a list");
        Desc *e = d->args[0];
        List *l = list_new(n->n, e->kind == K_BOOL ? 1 : 8, scalar(e) ? ATOMIC : SCAN);
        for (i64 i = 0; i < n->n; i++) list_set(l, i, conv(n->list[i], e));
        if (d->kind == K_SET) return (u64)setFrom(l, e, scalar(e) ? ATOMIC : SCAN);
        return (u64)l;
    }
    case K_OPT: {
        if (n->kind == 'n' || (n->form && n->kind == '"' && n->text->len == 0)) return 0; // an empty field of a form
        u64 v = conv(n, d->args[0]);
        return boxed(d->args[0]) ? (u64)rt_box(v) : v;
    }
    case K_MAP: {
        want(n, '{', "an object");
        Desc *kd = d->args[0], *vd = d->args[1];
        void *m = map_new(kd, scalar(kd) ? ATOMIC : SCAN, scalar(vd) ? ATOMIC : SCAN);
        for (i64 i = 0; i < n->n; i++) {
            u64 k = (u64)n->keys[i];
            if (kd->kind == K_INT) {
                i64 v;
                if (!atoi_(n->keys[i], &v)) failf("JSON: the key %s should be an int", quote(n->keys[i]));
                k = (u64)v;
            }
            map_set(m, k, conv(n->list[i], vd));
        }
        return (u64)m;
    }
    case K_TUPLE: {
        tuple(n, d->n);
        bool all = true;
        for (i64 i = 0; i < d->n; i++) all = all && scalar(d->args[i]);
        u64 *t = rt_alloc(8 * d->n, all ? ATOMIC : SCAN);
        for (i64 i = 0; i < d->n; i++) t[i] = conv(n->list[i], d->args[i]);
        return (u64)t;
    }
    case K_STRUCT: {
        want(n, '{', "an object");
        bool all = true;
        for (i64 i = 0; i < d->n; i++) all = all && scalar(d->args[2 + 2 * i]);
        u64 *x = rt_alloc(8 * (d->n > 0 ? d->n : 1), all ? ATOMIC : SCAN);
        for (i64 i = 0; i < d->n; i++) {
            Str *name = (Str *)d->args[1 + 2 * i];
            JNode *c = field(n, name);
            if (c) {
                x[i] = conv(c, d->args[2 + 2 * i]);
                Str *m = struct_check(d, i) ? struct_check(d, i)(x[i]) : 0;
                if (m) broken(c, m);
            } else if (struct_default(d, i)) x[i] = value_copy(d->args[2 + 2 * i], struct_default(d, i)()); // a value of its own (0.2.4)
            else missing(n, name);
        }
        return (u64)x;
    }
    case K_ENUM: {
        if (enum_builtin(d)) { // Json: JNull, JBool, JInt, JFloat, JStr, JList, JMap
            static const char kinds[] = "nbif\"[{";
            i64 k = 0;
            while (kinds[k] != n->kind) k++;
            Variant *v = (Variant *)d->args[1 + k];
            if (v->n == 0) return variant_single(v);
            u64 *x = rt_alloc(16, SCAN);
            x[0] = (u64)k;
            x[1] = conv(n, v->args[0]);
            return (u64)x;
        }
        Str *tag = S("");
        JNode *c = 0;
        if (n->kind == '"') tag = n->text;
        else if (n->kind == '{' && n->n == 1) tag = n->keys[0], c = n->list[0];
        for (i64 k = 0; k < d->n; k++) {
            Variant *v = (Variant *)d->args[1 + k];
            if (!strEq(v->name, tag)) continue;
            if (v->n == 0) return variant_single(v);
            if (!c) break;
            bool named = variant_field(v, 0)->len > 0;
            if (named) want(c, '{', "an object");
            else tuple(c, v->n);
            u64 *x = rt_alloc(8 * (1 + v->n), SCAN);
            x[0] = (u64)k;
            for (i64 i = 0; i < v->n; i++) {
                if (named) {
                    JNode *f = field(c, variant_field(v, i));
                    if (!f) missing(c, variant_field(v, i));
                    x[1 + i] = conv(f, v->args[i]);
                } else {
                    x[1 + i] = conv(c->list[i], v->args[i]);
                }
            }
            return (u64)x;
        }
        Buf b = {0};
        buf_c(&b, "one of ");
        for (i64 k = 0; k < d->n; k++) {
            if (k > 0) buf_c(&b, ", ");
            buf_str(&b, ((Variant *)d->args[1 + k])->name);
        }
        bad(n, buf_done(&b));
    }
    }
    failc("JSON: a value of this type has no JSON form");
}

// rt.go's parseFloat: TrimSpace, ParseFloat (inf counts), no _ x X p P
static bool rt_float_text(Str *s, f64 *f) {
    Str *t = str_strip(s);
    if (rt_parse_float(t->p, t->len, f) == 2) return false;
    for (i64 i = 0; i < t->len; i++)
        if (t->p[i] == '_' || t->p[i] == 'x' || t->p[i] == 'X' || t->p[i] == 'p' || t->p[i] == 'P') return false;
    return true;
}

// --- the body of a request (runtime/web.go's q.json) ---

// json_request: the JSON body as a tree, an object without fields for no body (body 0), or the
// fields of a form: keys in order, values a list of the values of each.
void *json_request(Str *body, bool form, List *keys, List *values) {
    JNode *root = rt_alloc(sizeof(JNode), SCAN);
    root->kind = '{', root->request = true, root->at = S("");
    if (form) {
        for (i64 i = 0; i < keys->len; i++) {
            Str *k = ((Str **)keys->data)[i];
            List *vs = ((List **)values->data)[i];
            if (vs->len == 0) continue;
            JNode *n = rt_alloc(sizeof(JNode), SCAN);
            n->parent = root, n->at = rt_cat(S("."), k);
            if (vs->len == 1) {
                n->kind = '"', n->text = ((Str **)vs->data)[0], n->form = true;
            } else {
                n->kind = '[';
                for (i64 j = 0; j < vs->len; j++) {
                    JNode *c = rt_alloc(sizeof(JNode), SCAN);
                    c->kind = '"', c->text = ((Str **)vs->data)[j], c->form = true, c->parent = n, c->at = rt_sprintf("[%d]", j);
                    push(n, c, 0);
                }
            }
            push(root, n, k);
        }
        return root;
    }
    if (!body) return root;
    Parser p = {body->p, body->len, 0, 0};
    JNode *n = pvalue(&p, 0, S(""));
    space(&p);
    if (p.i < p.n) pfail(&p, "unexpected text after the value", 0);
    n->request = true;
    return n;
}

void *json_object(JNode *n) {
    want(n, '{', "an object");
    return n;
}

void *json_field(JNode *n, Str *name) { return field(n, name); }
_Noreturn void json_missing(JNode *n, Str *name) { missing(n, name); }
_Noreturn void json_broken(JNode *n, Str *m) { broken(n, m); }
u64 json_conv(JNode *n, Desc *d) { return conv(n, d); }

// parse_json(text) as the type d describes: the value as a word.
u64 json_parse(Str *text, Desc *d) {
    Parser p = {text->p, text->len, 0, 0};
    JNode *n = pvalue(&p, 0, S(""));
    space(&p);
    if (p.i < p.n) pfail(&p, "unexpected text after the value", 0);
    return conv(n, d);
}

// --- writing ---

typedef struct {
    Buf b;
    i64 indent, level;
    bool empty;
    bool stored; // for the data file, which keeps text only
} Writer;

_Noreturn void failStatus(i64 status, Str *msg);

static void line(Writer *w) {
    if (w->indent <= 0) return;
    buf_c(&w->b, "\n");
    for (i64 i = 0; i < w->indent * w->level; i++) buf_c(&w->b, " ");
}

static void wopen(Writer *w, const char *c) {
    buf_c(&w->b, c);
    if (++w->level >= DEPTH - 1 && w->stored) failf("a value nested more than %d deep cannot be stored", (i64)DEPTH - 10); // it could not be read back
    w->empty = true;
}

static void item(Writer *w) {
    if (!w->empty) {
        buf_c(&w->b, ",");
        if (w->indent == 0) buf_c(&w->b, " ");
    }
    w->empty = false;
    line(w);
}

static void wclose(Writer *w, const char *c) {
    w->level--;
    if (!w->empty) line(w);
    w->empty = false;
    buf_c(&w->b, c);
}

// encoding/json's string, with SetEscapeHTML(false)
static void wstr(Writer *w, Str *s) {
    static const char hx[] = "0123456789abcdef";
    Buf *b = &w->b;
    buf_c(b, "\"");
    i64 start = 0;
    for (i64 i = 0; i < s->len;) {
        u8 c = s->p[i];
        if (c < 0x80) {
            if (c >= 0x20 && c != '"' && c != '\\') {
                i++;
                continue;
            }
            buf_add(b, s->p + start, i - start);
            u8 e[6] = {'\\', c, 0, 0, 0, 0};
            i64 len = 2;
            switch (c) {
            case '\\': case '"': break;
            case '\b': e[1] = 'b'; break;
            case '\f': e[1] = 'f'; break;
            case '\n': e[1] = 'n'; break;
            case '\r': e[1] = 'r'; break;
            case '\t': e[1] = 't'; break;
            default:
                e[1] = 'u', e[2] = '0', e[3] = '0', e[4] = (u8)hx[c >> 4], e[5] = (u8)hx[c & 15];
                len = 6;
            }
            buf_add(b, e, len);
            start = ++i;
            continue;
        }
        i64 k = rune_width(s->p + i, s->len - i);
        if (k == 1) { // not UTF-8: Go 1.27 writes U+FFFD in its place
            if (w->stored) failStatus(400, S("a table keeps only text, and this str is not UTF-8: save bytes with `write_file`"));
            buf_add(b, s->p + start, i - start);
            buf_c(b, "\xEF\xBF\xBD");
            start = ++i;
            continue;
        }
        if (k == 3 && c == 0xE2 && s->p[i + 1] == 0x80 && (s->p[i + 2] == 0xA8 || s->p[i + 2] == 0xA9)) { // U+2028, U+2029
            buf_add(b, s->p + start, i - start);
            buf_c(b, s->p[i + 2] == 0xA8 ? "\\u2028" : "\\u2029");
            i += 3;
            start = i;
            continue;
        }
        i += k;
    }
    buf_add(b, s->p + start, s->len - start);
    buf_c(b, "\"");
}

static void wkey(Writer *w, Str *k) {
    item(w);
    wstr(w, k);
    buf_c(&w->b, ": ");
}

static void wvalue(Writer *w, Desc *d, u64 v) {
    for (;;) switch (d->kind) {
    case K_INT:
        buf_str(&w->b, showInt((i64)v));
        return;
    case K_BIG:
        buf_str(&w->b, showBig((Big *)v));
        return;
    case K_BOOL:
        buf_c(&w->b, v ? "true" : "false");
        return;
    case K_FLOAT: {
        f64 f = bits_float(v);
        if (f != f || f - f != f - f) failf("JSON has no %s", showFloat(f));
        buf_str(&w->b, showFloat(f));
        return;
    }
    case K_STR:
        wstr(w, (Str *)v);
        return;
    case K_LIST: {
        List *l = (List *)v;
        wopen(w, "[");
        for (i64 i = 0; i < l->len; i++) {
            item(w);
            wvalue(w, d->args[0], list_get(l, i));
        }
        wclose(w, "]");
        return;
    }
    case K_SET:
    case K_MAP: {
        void *m = (void *)v;
        i64 n = *(i64 *)m;
        wopen(w, d->kind == K_SET ? "[" : "{");
        for (i64 i = 0, j; (j = map_next(m, i, n)) >= 0; i = j + 1) {
            u64 k = map_key(m, j);
            if (d->kind == K_SET) {
                item(w);
                wvalue(w, d->args[0], k);
                continue;
            }
            wkey(w, d->args[0]->kind == K_STR ? (Str *)k : showInt((i64)k));
            wvalue(w, d->args[1], map_val(m, j));
        }
        wclose(w, d->kind == K_SET ? "]" : "}");
        return;
    }
    case K_OPT:
        if (v == 0) {
            buf_c(&w->b, "null");
            return;
        }
        v = boxed(d->args[0]) ? *(u64 *)v : v, d = d->args[0];
        continue;
    case K_TUPLE:
        wopen(w, "[");
        for (i64 i = 0; i < d->n; i++) {
            item(w);
            wvalue(w, d->args[i], ((u64 *)v)[i]);
        }
        wclose(w, "]");
        return;
    case K_STRUCT:
        wopen(w, "{");
        for (i64 i = 0; i < d->n; i++) {
            wkey(w, (Str *)d->args[1 + 2 * i]);
            wvalue(w, d->args[2 + 2 * i], ((u64 *)v)[i]);
        }
        wclose(w, "}");
        return;
    case K_ENUM: {
        u64 *x = (u64 *)v;
        Variant *vd = (Variant *)d->args[1 + x[0]];
        if (enum_builtin(d)) {
            if (vd->n == 0) {
                buf_c(&w->b, "null");
                return;
            }
            d = vd->args[0], v = x[1];
            continue;
        }
        if (vd->n == 0) {
            wstr(w, vd->name);
            return;
        }
        bool named = variant_field(vd, 0)->len > 0;
        wopen(w, "{");
        wkey(w, vd->name);
        wopen(w, named ? "{" : "[");
        for (i64 i = 0; i < vd->n; i++) {
            if (named) wkey(w, variant_field(vd, i));
            else item(w);
            wvalue(w, vd->args[i], x[1 + i]);
        }
        wclose(w, named ? "}" : "]");
        wclose(w, "}");
        return;
    }
    default:
        failc("JSON: a value of this type has no JSON form");
    }
}

// to_json(v, indent) for a value of the type d describes.
Str *json_write(Desc *d, u64 v, i64 indent) {
    Writer w = {{0}, indent, 0, false, false};
    wvalue(&w, d, v);
    return buf_done(&w.b);
}

// --- for the data file (json.h) ---

u8 json_peek(Parser *p) { return peek(p); }
void json_space(Parser *p) { space(p); }
_Noreturn void json_fail(Parser *p, const char *what) { pfail(p, what, 0); }
JNode *json_value(Parser *p, Str *at) { return pvalue(p, 0, at); }

i64 json_int(JNode *n) {
    static const Desc d = {K_INT, 0};
    return (i64)conv(n, (Desc *)&d);
}

Str *json_str(JNode *n) {
    want(n, '"', "a string");
    return n->text;
}

void json_add(Buf *b, Desc *d, u64 v, bool stored) { json_add_at(b, d, v, stored ? 0 : -1); }

void json_add_at(Buf *b, Desc *d, u64 v, i64 level) {
    Writer w = {*b, 0, level < 0 ? 0 : level, false, level >= 0};
    wvalue(&w, d, v);
    *b = w.b;
}

void json_add_str(Buf *b, Str *s) {
    Writer w = {*b, 0, 0, false, false};
    wstr(&w, s);
    *b = w.b;
}

// --- the rules of fields (runtime/web.go): a message, or 0 when the value follows the rule ---

static Str *plural(i64 n, Str *what) { return n == 1 ? rt_sprintf("1 %s", what) : rt_sprintf("%d %ss", n, what); }

Str *rule_size(i64 n, i64 lo, i64 hi, Str *what) {
    if (n >= lo && (hi < 0 || n <= hi)) return 0;
    if (hi < 0) return rt_sprintf("must have at least %s", plural(lo, what));
    if (lo == 0) return rt_sprintf("must have at most %s", plural(hi, what));
    return rt_sprintf("must have %d to %s", lo, plural(hi, what));
}

static Str *range_msg(bool haslo, Str *lo, bool hashi, Str *hi) {
    if (!hashi) return rt_sprintf("must be at least %s", lo);
    if (!haslo) return rt_sprintf("must be at most %s", hi);
    return rt_sprintf("must be from %s to %s", lo, hi);
}

Str *rule_range_int(i64 x, i64 haslo, i64 lo, i64 hashi, i64 hi) {
    if ((!haslo || x >= lo) && (!hashi || x <= hi)) return 0;
    return range_msg(haslo, showInt(lo), hashi, showInt(hi));
}

Str *rule_range_float(u64 xw, i64 haslo, u64 low, i64 hashi, u64 hiw) {
    f64 x = bits_float(xw), lo = bits_float(low), hi = bits_float(hiw);
    if ((!haslo || x >= lo) && (!hashi || x <= hi)) return 0;
    return range_msg(haslo, formatFloat(lo, 'g', -1), hashi, formatFloat(hi, 'g', -1)); // %v
}

Str *rule_big(Big *x, Big *lo, Big *hi) {
    if ((lo && cmpBig(x, lo) < 0) || (hi && cmpBig(x, hi) > 0)) return S("is out of range");
    return 0;
}

Str *rule_one_of(Str *s, List *vs) {
    for (i64 i = 0; i < vs->len; i++)
        if (strEq(s, ((Str **)vs->data)[i])) return 0;
    Buf b = {0};
    buf_c(&b, "must be one of: ");
    for (i64 i = 0; i < vs->len; i++) {
        if (i > 0) buf_c(&b, ", ");
        buf_str(&b, ((Str **)vs->data)[i]);
    }
    return buf_done(&b);
}

Str *at_index(i64 i, Str *m) { return rt_sprintf("[%d] %s", i, m); }
Str *rule_at(i64 i, Str *m) { return rt_sprintf("[%d]%s", i, m); }
Str *rule_key(Str *k, Str *m) { return rt_sprintf("[%s]%s", k, m); }

i64 rt_is_time(Str *s, i64 datetime); // misc.c

Str *rule_time(Str *s, i64 datetime, Str *msg) { return rt_is_time(s, datetime) ? 0 : msg; }
