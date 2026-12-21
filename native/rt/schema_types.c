// Types of stored values: what carries over into another type, and what a file without types holds (runtime/schema.go).
#include "schema.h"
#include "strings.h"

void *map_new(Desc *kd, i64 kkind, i64 vkind);
i64 strEq(Str *a, Str *b);

enum { MAX_DEPTH = 100, MAX_FITS = 1000 };

// The definition of a name, or 0. Json counts as a name without one: a file does not say what it is.
static SDef *def_of(TypeEnv *e, Str *name) {
    SDef *d = env_def(e, name);
    return d && d->kind != 'j' ? d : 0;
}

bool st_json(SType *t, TypeEnv *e) {
    SDef *d = t->k == 'N' ? env_def(e, t->name) : 0;
    return d && d->kind == 'j';
}

static SField *field_of(SFields *fs, Str *name) {
    for (i64 i = 0; i < fs->n; i++)
        if (strEq(fs->f[i].name, name)) return &fs->f[i];
    return 0;
}

static i64 variant_of(SDef *d, Str *name) {
    for (i64 i = 0; i < d->nvariants; i++)
        if (strEq(d->variants[i].name, name)) return i;
    return -1;
}

// --- a wider type ---

typedef struct Pair { // names that are being compared
    Str *a, *b;
    struct Pair *next;
} Pair;

static bool carries(SType *a, SType *b, TypeEnv *ea, TypeEnv *eb, Pair **seen);

static bool carry_fields(SFields *fa, SFields *fb, bool extra, TypeEnv *ea, TypeEnv *eb, Pair **seen) {
    for (i64 i = 0; i < fa->n; i++) {
        SField *f = &fa->f[i], *g = 0;
        if (f->name->len) g = field_of(fb, f->name);
        else if (i < fb->n && fb->f[i].name->len == 0) g = &fb->f[i];
        if (!g || !carries(f->t, g->t, ea, eb, seen)) return false;
    }
    for (i64 i = 0; i < fb->n; i++) {
        SField *g = &fb->f[i];
        if (g->name->len == 0 ? fa->n != fb->n : !field_of(fa, g->name) && !(extra && g->def)) return false;
    }
    return true;
}

static bool carry_def(SDef *a, SDef *b, TypeEnv *ea, TypeEnv *eb, Pair **seen) {
    if (a->kind != b->kind) return false;
    if (a->kind == 's') return carry_fields(&a->fields, &b->fields, true, ea, eb, seen);
    for (i64 i = 0; i < a->nvariants; i++) {
        i64 k = variant_of(b, a->variants[i].name);
        if (k < 0 || !carry_fields(&a->variants[i].fields, &b->variants[k].fields, false, ea, eb, seen)) return false;
    }
    return true;
}

static bool carries(SType *a, SType *b, TypeEnv *ea, TypeEnv *eb, Pair **seen) {
    while (b->k == '?') {
        if (a->k == '?') a = a->args[0];
        b = b->args[0];
    }
    if (a->k == 'i' && (b->k == 'f' || b->k == 'g')) return true;
    if (a->k != b->k || a->n != b->n) return false;
    if (a->k == 'o') return strEq(a->name, b->name);
    if (a->k == 'N') {
        SDef *da = def_of(ea, a->name), *db = def_of(eb, b->name);
        if (!da || !db) return !da && !db && strEq(a->name, b->name);
        for (Pair *p = *seen; p; p = p->next)
            if (strEq(p->a, a->name) && strEq(p->b, b->name)) return true;
        Pair *p = rt_alloc(sizeof(Pair), SCAN);
        *p = (Pair){a->name, b->name, *seen}, *seen = p;
        return carry_def(da, db, ea, eb, seen);
    }
    if (a->k == '{') { // two keys must not become one
        Pair *back = 0;
        if (!carries(b->args[0], a->args[0], eb, ea, &back)) return false;
    }
    for (i64 i = 0; i < a->n; i++)
        if (!carries(a->args[i], b->args[i], ea, eb, seen)) return false;
    return true;
}

bool st_carries(SType *a, SType *b, TypeEnv *ea, TypeEnv *eb) {
    Pair *seen = 0;
    return carries(a, b, ea, eb, &seen);
}

// --- numbers ---

static bool whole(Str *s, i64 *out) { // strconv.Atoi
    i64 i = s->len > 0 && (s->p[0] == '-' || s->p[0] == '+');
    bool neg = i && s->p[0] == '-';
    if (i == s->len) return false;
    i64 v = 0; // counted downwards: there is one more negative number
    for (; i < s->len; i++) {
        u8 c = s->p[i];
        if (c < '0' || c > '9' || __builtin_mul_overflow(v, 10, &v) || __builtin_sub_overflow(v, c - '0', &v)) return false;
    }
    if (!neg && v == INT64_MIN) return false;
    *out = neg ? v : -v;
    return true;
}

static bool exact_float(Str *text) { // the number as it is written is the same number as a float
    i64 v;
    if (!whole(text, &v)) return false;
    f64 f = (f64)v;
    return (v <= (i64)1 << 53 && v >= -((i64)1 << 53)) || (f < 9.2e18 && f > -9.2e18 && (i64)f == v);
}

// The name of the variant, and what stands in it or 0.
static Str *variant_name(JNode *n, JNode **inner) {
    *inner = 0;
    if (n->kind == '"') return n->text;
    if (n->kind != '{' || n->n != 1) return S("");
    *inner = n->list[0];
    return n->keys[0];
}

static Str *inexact(JNode *n, SType *a, SType *b, TypeEnv *ea, TypeEnv *eb, i64 depth, Str **number);

static Str *inexact_child(JNode *p, i64 i, SType *a, SType *b, TypeEnv *ea, TypeEnv *eb, i64 depth, Str **number) {
    Str *bad = inexact(p->list[i], a, b, ea, eb, depth + 1, number);
    if (!bad) return 0;
    return p->kind == '{' ? rt_sprintf(".%s%s", p->keys[i], bad) : rt_sprintf("[%d]%s", i, bad);
}

static SType *type_at(JNode *c, i64 i, SFields *fs) {
    if (c->kind == '[' && i < fs->n) return fs->f[i].t;
    SField *f = c->kind == '{' ? field_of(fs, c->keys[i]) : 0;
    return f ? f->t : 0;
}

static Str *inexact(JNode *n, SType *a, SType *b, TypeEnv *ea, TypeEnv *eb, i64 depth, Str **number) {
    if (b->k == '?') {
        if (a->k == '?') a = a->args[0];
        b = b->args[0];
    }
    if (n->kind == 'n' || depth > MAX_DEPTH) return 0;
    Str *bad = 0;
    if (a->k == 'i' && b->k == 'f') {
        if (n->kind != 'i' || exact_float(n->text)) return 0;
        *number = n->text;
        return S("");
    }
    if (a->k != b->k) return 0;
    switch (a->k) {
    case '[': case 'S':
        for (i64 i = 0; i < n->n && !bad; i++) bad = inexact_child(n, i, a->args[0], b->args[0], ea, eb, depth, number);
        return bad;
    case '{':
        for (i64 i = 0; i < n->n && !bad; i++) bad = inexact_child(n, i, a->args[1], b->args[1], ea, eb, depth, number);
        return bad;
    case '(':
        for (i64 i = 0; i < n->n && i < a->n && i < b->n && !bad; i++) bad = inexact_child(n, i, a->args[i], b->args[i], ea, eb, depth, number);
        return bad;
    case 'N': {
        SDef *da = def_of(ea, a->name), *db = def_of(eb, b->name);
        if (!da || !db || da->kind != db->kind) return 0;
        SFields *fa = &da->fields, *fb = &db->fields;
        JNode *c = n;
        Str *name = 0;
        if (da->kind == 'e') {
            name = variant_name(n, &c);
            i64 i = variant_of(da, name), j = variant_of(db, name);
            if (i < 0 || j < 0 || !c) return 0;
            fa = &da->variants[i].fields, fb = &db->variants[j].fields;
        }
        for (i64 i = 0; i < c->n && !bad; i++) {
            SType *x = type_at(c, i, fa), *y = type_at(c, i, fb);
            if (x && y) bad = inexact_child(c, i, x, y, ea, eb, depth, number);
        }
        return bad && name ? rt_sprintf(".%s%s", name, bad) : bad;
    }
    }
    return 0;
}

Str *st_inexact(JNode *n, SType *a, SType *b, TypeEnv *ea, TypeEnv *eb, Str **number) { return inexact(n, a, b, ea, eb, 0, number); }

// --- values whose types are not recorded ---

static bool fits(JNode *n, SType *t, TypeEnv *e, i64 depth);

static bool fits_fields(JNode *c, SFields *fs, TypeEnv *e, i64 depth) {
    if (fs->n > 0 && fs->f[0].name->len == 0) {
        if (c->kind != '[' || c->n != fs->n) return false;
        for (i64 i = 0; i < fs->n; i++)
            if (!fits(c->list[i], fs->f[i].t, e, depth + 1)) return false;
        return true;
    }
    if (c->kind != '{') return false;
    for (i64 i = 0; i < fs->n; i++) {
        JNode *v = json_field(c, fs->f[i].name);
        if (v ? !fits(v, fs->f[i].t, e, depth + 1) : !fs->f[i].def) return false;
    }
    for (i64 i = 0; i < c->n; i++)
        if (!field_of(fs, c->keys[i])) return false; // a stored value that the program has no place for
    return true;
}

static bool fits(JNode *n, SType *t, TypeEnv *e, i64 depth) {
    if (depth > MAX_FITS) return false;
    i64 v;
    switch (t->k) {
    case 'i': {
        if (n->kind == 'i') return whole(n->text, &v);
        f64 f;
        return n->kind == 'f' && rt_parse_float(n->text->p, n->text->len, &f) == 0 && f < 0x1p53 && f > -0x1p53 && f == (f64)(i64)f;
    }
    case 'f': return n->kind == 'f' || (n->kind == 'i' && exact_float(n->text));
    case 'g': return n->kind == 'i';
    case 'b': return n->kind == 'b';
    case 's': return n->kind == '"';
    case '[': case 'S':
        if (n->kind != '[') return false;
        for (i64 i = 0; i < n->n; i++)
            if (!fits(n->list[i], t->args[0], e, depth + 1)) return false;
        return true;
    case '{':
        if (n->kind != '{') return false;
        for (i64 i = 0; i < n->n; i++)
            if ((t->args[0]->k == 'i' && !whole(n->keys[i], &v)) || !fits(n->list[i], t->args[1], e, depth + 1)) return false;
        return true;
    case '(':
        if (n->kind != '[' || n->n != t->n) return false;
        for (i64 i = 0; i < t->n; i++)
            if (!fits(n->list[i], t->args[i], e, depth + 1)) return false;
        return true;
    case '?': return n->kind == 'n' || fits(n, t->args[0], e, depth);
    case 'N': {
        SDef *d = def_of(e, t->name);
        if (!d) return true;
        if (d->kind == 's') return fits_fields(n, &d->fields, e, depth);
        JNode *inner;
        i64 i = variant_of(d, variant_name(n, &inner));
        return i >= 0 && (d->variants[i].fields.n == 0 || (inner && fits_fields(inner, &d->variants[i].fields, e, depth)));
    }
    }
    return true;
}

bool st_fits(JNode *n, SType *t, TypeEnv *e) { return fits(n, t, e, 0); }

static SType *made(i64 k, Str *name, SType *a, SType *b) {
    SType *t = rt_alloc(sizeof(SType), SCAN);
    t->k = k, t->name = name, t->n = (a != 0) + (b != 0);
    if (a) t->args = rt_alloc(16, SCAN), t->args[0] = a, t->args[1] = b;
    return t;
}

static SType *json_type(void) { return made('N', S("Json"), 0, 0); }
SType *st_unseen(void) { return made('u', S(""), 0, 0); }

SType *st_infer(JNode *n) {
    i64 v;
    switch (n->kind) {
    case 'n': return made('?', 0, st_unseen(), 0);
    case 'b': return made('b', S("bool"), 0, 0);
    case 'i': return whole(n->text, &v) ? made('i', S("int"), 0, 0) : made('g', S("big"), 0, 0);
    case 'f': return made('f', S("float"), 0, 0);
    case '"': return made('s', S("str"), 0, 0);
    }
    SType *el = st_unseen();
    for (i64 i = 0; i < n->n; i++) el = st_unify(el, st_infer(n->list[i]));
    return n->kind == '[' ? made('[', 0, el, 0) : made('{', 0, made('s', S("str"), 0, 0), el);
}

SType *st_unify(SType *a, SType *b) {
    if (a->k == 'u') return b;
    if (b->k == 'u') return a;
    if (a->k == '?' || b->k == '?') return made('?', 0, st_unify(a->k == '?' ? a->args[0] : a, b->k == '?' ? b->args[0] : b), 0);
    if (a->k == 'i' && (b->k == 'f' || b->k == 'g')) return b;
    if (b->k == 'i' && (a->k == 'f' || a->k == 'g')) return a;
    if (a->k != b->k) return json_type();
    if (a->k == '[') return made('[', 0, st_unify(a->args[0], b->args[0]), 0);
    if (a->k == '{') return made('{', 0, a->args[0], st_unify(a->args[1], b->args[1]));
    return a;
}

SType *st_known(SType *t) {
    if (t->k == 'u') return json_type();
    for (i64 i = 0; i < t->n; i++) t->args[i] = st_known(t->args[i]);
    return t;
}

// --- types as text ---

static void add_text(Buf *b, SType *t) {
    switch (t->k) {
    case '[': buf_c(b, "["), add_text(b, t->args[0]), buf_c(b, "]"); break;
    case 'S': buf_c(b, "{"), add_text(b, t->args[0]), buf_c(b, "}"); break;
    case '{': buf_c(b, "{"), add_text(b, t->args[0]), buf_c(b, ": "), add_text(b, t->args[1]), buf_c(b, "}"); break;
    case '?': add_text(b, t->args[0]), buf_c(b, "?"); break;
    case '(':
        for (i64 i = 0; i < t->n; i++) buf_c(b, i ? ", " : "("), add_text(b, t->args[i]);
        buf_c(b, ")");
        break;
    default: buf_str(b, t->name);
    }
}

Str *st_text(SType *t) {
    Buf b = {0};
    add_text(&b, t);
    return buf_done(&b);
}

bool st_named(SType *t) {
    for (i64 i = 0; i < t->n; i++)
        if (st_named(t->args[i])) return true;
    return t->k == 'N';
}

Str *st_spell(Str *type, TypeEnv *e) {
    i64 n = type->len;
    while (n > 0 && type->p[n - 1] == '?') n--;
    Str *name = str_new(type->p, n);
    for (i64 i = 0; i < e->n; i++)
        if (strEq(e->t[i].name, name)) return rt_sprintf("%s = %s", type, e->t[i].text);
    return type;
}

// --- empty values ---

typedef struct Within { // the enums and structs around a value
    Desc *d;
    struct Within *up;
} Within;

static bool word_only(Desc *d) { return d->kind == K_INT || d->kind == K_FLOAT || d->kind == K_BOOL; }

// An enum gets its first variant whose values do not need a value of the same enum. The rules of fields are not looked
// at: nobody stores the value, a migrate puts another one in its place. (The Go build refuses to start instead.)
static bool empty(Desc *d, Within *up, u64 *out) {
    *out = 0;
    for (Within *w = up; w; w = w->up)
        if (w->d == d) return false;
    Within here = {d, up};
    switch (d->kind) {
    case K_BIG: *out = (u64)bigOf(0); break;
    case K_STR: *out = (u64)S(""); break;
    case K_LIST: *out = (u64)list_new(0, d->args[0]->kind == K_BOOL ? 1 : 8, word_only(d->args[0]) ? ATOMIC : SCAN); break;
    case K_SET: *out = (u64)map_new(d->args[0], word_only(d->args[0]) ? ATOMIC : SCAN, ATOMIC); break;
    case K_MAP: *out = (u64)map_new(d->args[0], word_only(d->args[0]) ? ATOMIC : SCAN, word_only(d->args[1]) ? ATOMIC : SCAN); break;
    case K_TUPLE: {
        u64 *t = rt_alloc(8 * d->n, SCAN);
        for (i64 i = 0; i < d->n; i++)
            if (!empty(d->args[i], &here, &t[i])) return false;
        *out = (u64)t;
        break;
    }
    case K_STRUCT: {
        u64 *s = rt_alloc(8 * (d->n ? d->n : 1), SCAN);
        for (i64 i = 0; i < d->n; i++) {
            u64 (*def)(void) = (u64 (*)(void))d->args[1 + 2 * d->n + i];
            if (def) s[i] = def();
            else if (!empty(d->args[2 + 2 * i], &here, &s[i])) return false;
        }
        *out = (u64)s;
        break;
    }
    case K_ENUM:
        for (i64 k = 0; k < d->n; k++) {
            Variant *v = (Variant *)d->args[1 + k];
            if (v->n == 0) {
                *out = (u64)v->args[0]; // its single object
                return true;
            }
            u64 *x = rt_alloc(8 * (1 + v->n), SCAN);
            x[0] = (u64)k;
            bool all = true;
            for (i64 i = 0; i < v->n && all; i++) all = empty(v->args[i], &here, &x[1 + i]);
            if (all) {
                *out = (u64)x;
                return true;
            }
        }
        return false;
    }
    return true;
}

u64 st_empty(Desc *d) {
    u64 v;
    if (!empty(d, 0, &v)) failc("a value of this type cannot be made");
    return v;
}
