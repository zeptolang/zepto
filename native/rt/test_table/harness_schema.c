// Opens a data folder with the tables that a Zepto program declares, for test_schema.py:
//   harness_schema DECL.json DIR        data_open(DIR), then "opened" on stdout and exit status 0
// DECL.json comes from schema_decl.py. The compiler would write all this as data and machine code; here the descriptions
// are built from the texts of the types, and the bodies of migrates, defaults and rules are trees that are walked. A value
// is a JNode: JSON, or a row or a table of the program.
#include "../json.h"
#include "../journal.h"
#include "../strings.h"
#include "../sys.h"

typedef struct TryFrame { struct TryFrame *prev; u64 w[21]; } TryFrame;
__attribute__((returns_twice)) Str *rt_try_enter(TryFrame *f);
void rt_try_leave(TryFrame *f);
typedef struct ProgInfo { void (*main)(void), (*init)(void); u8 *globals, *globals_end, *rtdata, *rtdata_end; i64 os; u8 *text, *lines; void *calls; } ProgInfo;
_Noreturn void rt_start(i64 argc, char **argv, char **envp, ProgInfo *info);
extern i64 rt_argc;
extern char **rt_argv;
_Noreturn void failStatus(i64 status, Str *msg);
_Noreturn void exit_(i64 code);
_Noreturn void badIndex(i64 i, i64 n);
_Noreturn void rt_none(void);
Str *rule_range_int(i64 x, i64 haslo, i64 lo, i64 hashi, i64 hi);
Str *rule_size(i64 n, i64 lo, i64 hi, Str *what);
Str *rule_range_float(u64 x, i64 haslo, u64 lo, i64 hashi, u64 hi);
Str *showInt(i64 v);
Str *showFloat(f64 f);
Str *read_file(Str *path);
i64 strEq(Str *a, Str *b);
i64 strCmp(Str *a, Str *b);
i64 iadd(i64 a, i64 b), isub(i64 a, i64 b), imul(i64 a, i64 b), idiv(i64 a, i64 b), imod(i64 a, i64 b), ineg(i64 a);
f64 fdiv(f64 a, f64 b);
i64 roundInt(f64 f), floatToInt(f64 f);
void rt_out_str(Str *s);

#define IS(s, lit) strEq(s, S(lit))

static JNode *decl;
static ProgramDecl *prog;
static TypeEnv env;

static JNode *part(JNode *n, const char *name) { // 0 for null too
    JNode *x = json_field(n, str_c(name));
    return x && x->kind != 'n' ? x : 0;
}
static Str *text(JNode *n, const char *name) { JNode *x = part(n, name); return x ? x->text : 0; }
static bool yes(JNode *n, const char *name) { JNode *x = part(n, name); return x && x->text->len == 4; }

// --- descriptions, as in harness_journal.c ---

static struct { Str *name; Desc *d; } named[64];
static i64 nnamed;

static u64 eval_default(i64 k);
static Str *eval_rule(i64 k, u64 v);
static struct { JNode *x; Desc *d; } defs[64];
static struct { JNode *rule; Desc *d; } rules[32];
static i64 ndefs, nrules, nruns;
static void run_migrate(i64 k, Row row, u64 old);

// The program would have a function for each; here they are numbered.
#define D(k) static u64 def_##k(void) { return eval_default(k - 10); }
#define R(k) static Str *rule_##k(u64 v) { return eval_rule(k - 10, v); }
#define M(k) static void run_##k(Row row, u64 old) { run_migrate(k - 10, row, old); }
#define TEN(X, t) X(t##0) X(t##1) X(t##2) X(t##3) X(t##4) X(t##5) X(t##6) X(t##7) X(t##8) X(t##9)
TEN(D, 1) TEN(D, 2) TEN(D, 3) TEN(D, 4) TEN(D, 5) TEN(R, 1) TEN(R, 2) TEN(R, 3) TEN(M, 1) TEN(M, 2)
#define CASE(k) case k: return (void *)NAME(k);
static void *def_fn(i64 k) {
#define NAME(k) def_##k
    switch (k + 10) { TEN(CASE, 1) TEN(CASE, 2) TEN(CASE, 3) TEN(CASE, 4) TEN(CASE, 5) }
    failc("harness: too many defaults");
#undef NAME
}
static void *rule_fn(i64 k) {
#define NAME(k) rule_##k
    switch (k + 10) { TEN(CASE, 1) TEN(CASE, 2) TEN(CASE, 3) }
    failc("harness: too many rules");
#undef NAME
}
static void *run_fn(i64 k) {
#define NAME(k) run_##k
    switch (k + 10) { TEN(CASE, 1) TEN(CASE, 2) }
    failc("harness: too many migrates");
#undef NAME
}

static Desc *desc_new(i64 kind, i64 n, i64 words) {
    Desc *d = rt_alloc(16 + 8 * (words + 1), SCAN);
    d->kind = kind, d->n = n;
    return d;
}

static Desc *desc_of(SType *t);

static u64 none(void) { return 0; }

static void *default_of(JNode *col, SType *t, Desc *d, bool def) {
    JNode *x = col ? part(col, "default") : 0;
    if (!x) return def || t->k == '?' ? (void *)none : 0; // T? is none by default
    defs[ndefs].x = x, defs[ndefs].d = d;
    return def_fn(ndefs++);
}

static void *rule_of(JNode *col, Desc *d) {
    JNode *r = col ? part(col, "rule") : 0;
    if (!r) return 0;
    rules[nrules].rule = r, rules[nrules].d = d;
    return rule_fn(nrules++);
}

static Desc *named_desc(Str *name) {
    for (i64 i = 0; i < nnamed; i++)
        if (strEq(named[i].name, name)) return named[i].d;
    static const char json[] = "enum{JNull, JBool(bool), JInt(int), JFloat(float), JStr(str), JList([Json]), JMap({str: Json})}";
    bool builtin = strEq(name, S("Json"));
    SDef *s = builtin ? read_def(S(json)) : env_def(&env, name);
    Desc *d = s->kind == 's' ? desc_new(K_STRUCT, s->fields.n, 1 + 4 * s->fields.n) : desc_new(K_ENUM, s->nvariants, 2 + s->nvariants);
    named[nnamed].name = name, named[nnamed++].d = d;
    d->args[0] = (Desc *)name;
    if (s->kind == 's') {
        JNode *src = json_field(part(decl, "structs"), name);
        for (i64 i = 0; i < d->n; i++) {
            SField *f = &s->fields.f[i];
            JNode *col = src ? json_field(src, f->name) : 0;
            Desc *t = desc_of(f->t);
            d->args[1 + 2 * i] = (Desc *)f->name, d->args[2 + 2 * i] = t;
            d->args[1 + 2 * d->n + i] = default_of(col, f->t, t, false), d->args[1 + 3 * d->n + i] = rule_of(col, t);
        }
        return d;
    }
    d->args[1 + d->n] = (Desc *)(i64)builtin;
    for (i64 k = 0; k < s->nvariants; k++) {
        SFields *fs = &s->variants[k].fields;
        Variant *v = rt_alloc(16 + 8 * (2 * fs->n + 1), SCAN);
        v->n = fs->n, v->name = s->variants[k].name;
        for (i64 i = 0; i < fs->n; i++) v->args[i] = desc_of(fs->f[i].t), v->args[fs->n + i] = (Desc *)fs->f[i].name;
        v->args[2 * fs->n] = (Desc *)rt_box((u64)k);
        d->args[1 + k] = (Desc *)v;
    }
    return d;
}

static Desc *desc_of(SType *t) {
    if (t->k == 'N') return named_desc(t->name);
    static const char ks[] = "ifbsg[S{(?"; // in the order of the K_ constants
    i64 k = 0;
    while (ks[k] != t->k) k++;
    Desc *d = desc_new(k + K_INT, t->n, t->n);
    for (i64 i = 0; i < t->n; i++) d->args[i] = desc_of(t->args[i]);
    return d;
}

static Str **names_of(JNode *l, i64 *n) {
    Str **s = rt_alloc(8 * (l->n + 1), SCAN);
    for (*n = 0; *n < l->n; ++*n) s[*n] = l->list[*n]->text;
    return s;
}

static TableDecl *table_called(Str *name) {
    for (i64 i = 0; name && i < prog->ntables; i++)
        if (strEq(prog->tables[i]->name, name)) return prog->tables[i];
    return 0;
}

// The columns, and the struct that describes a row of them.
static Desc *columns(Str *name, JNode *cols, JNode *src, ColumnDecl **out) {
    i64 n = cols->n;
    Desc *d = desc_new(K_STRUCT, n, 1 + 4 * n);
    ColumnDecl *cs = *out = rt_alloc((n + 1) * sizeof(ColumnDecl), SCAN);
    d->args[0] = (Desc *)name;
    for (i64 i = 0; i < n; i++) {
        JNode *c = cols->list[i], *more = src ? json_field(src, text(c, "name")) : c;
        SType *t = read_type(text(c, "type"));
        Desc *x = desc_of(t);
        cs[i] = (ColumnDecl){text(c, "name"), text(c, "type"), text(c, "was"), text(c, "at"), COL_INDEX, table_called(text(c, "ref")), 0};
        if (yes(c, "def")) cs[i].flags |= COL_DEFAULT;
        if (yes(c, "unique")) cs[i].flags |= COL_UNIQUE;
        if (yes(c, "cascade")) cs[i].flags |= COL_CASCADE;
        cs[i].check = rule_of(more, x);
        d->args[1 + 2 * i] = (Desc *)cs[i].name, d->args[2 + 2 * i] = x;
        d->args[1 + 2 * n + i] = default_of(more, t, x, false), d->args[1 + 3 * n + i] = (Desc *)(u64)cs[i].check;
    }
    return d;
}

static void declare(void) {
    ProgramDecl *p = prog = rt_alloc(sizeof *p, SCAN);
    JNode *ts = part(decl, "tables"), *ms = part(decl, "migrates"), *ds = part(decl, "drops"), *ys = part(decl, "types");
    p->serves = 1;
    p->types = rt_alloc((ys->n + 1) * sizeof(TypeDecl), SCAN);
    for (; p->ntypes < ys->n; p->ntypes++) {
        JNode *y = ys->list[p->ntypes];
        p->types[p->ntypes] = (TypeDecl){text(y, "name"), text(y, "text")};
        env_add(&env, text(y, "name"), text(y, "text"));
    }
    p->tables = rt_alloc(8 * (ts->n + 1), SCAN);
    for (; p->ntables < ts->n; p->ntables++) {
        TableDecl *t = p->tables[p->ntables] = rt_alloc(sizeof *t, SCAN);
        JNode *x = ts->list[p->ntables];
        t->name = text(x, "name"), t->was = text(x, "was"), t->at = text(x, "at");
    }
    for (i64 i = 0; i < p->ntables; i++) {
        TableDecl *t = p->tables[i];
        JNode *x = ts->list[i], *sets = part(x, "sets");
        t->ncols = part(x, "cols")->n, t->row = columns(t->name, part(x, "cols"), 0, &t->cols);
        i64 *w = t->sets = rt_alloc(8 * 64, ATOMIC);
        for (; t->nsets < sets->n; t->nsets++) {
            JNode *u = sets->list[t->nsets];
            *w++ = u->n;
            for (i64 k = 0; k < u->n; k++) *w++ = json_int(u->list[k]);
        }
    }
    p->migrates = rt_alloc(8 * (ms->n + 1), SCAN);
    for (; p->nmigrates < ms->n; p->nmigrates++) {
        MigrateDecl *m = p->migrates[p->nmigrates] = rt_alloc(sizeof *m, SCAN);
        JNode *x = ms->list[p->nmigrates], *cols = part(x, "oldcols");
        m->name = text(x, "name"), m->table = table_called(text(x, "table")), m->hash = text(x, "hash"), m->at = text(x, "at");
        m->sets = names_of(part(x, "sets"), &m->nsets), m->names = names_of(part(x, "names"), &m->nnames);
        m->changes = names_of(part(x, "changes"), &m->nchanges), m->noldcols = cols->n;
        if (text(x, "old")) m->old = columns(text(x, "old"), cols, json_field(part(decl, "structs"), text(x, "old")), &m->oldcols);
        m->run = run_fn(nruns++);
    }
    p->drops = rt_alloc((ds->n + 1) * sizeof(DropDecl), SCAN);
    for (; p->ndrops < ds->n; p->ndrops++) {
        JNode *x = ds->list[p->ndrops];
        p->drops[p->ndrops] = (DropDecl){text(x, "table"), text(x, "col"), text(x, "at")};
    }
    tables_init(p);
}

// --- values: n b i f " [ { as in JSON, R a row, T a table ---

static JNode *node(i64 kind, Str *t) {
    JNode *n = rt_alloc(sizeof(JNode), SCAN);
    n->kind = kind, n->text = t, n->at = S("");
    return n;
}

static JNode *push(JNode *l, JNode *x, Str *key) {
    JNode **list = rt_alloc(8 * (l->n + 1), SCAN);
    Str **keys = rt_alloc(8 * (l->n + 1), SCAN);
    if (l->n) memcpy(list, l->list, 8 * l->n), memcpy(keys, l->keys, 8 * l->n);
    list[l->n] = x, keys[l->n++] = key;
    l->list = list, l->keys = keys;
    return l;
}

static JNode *of_int(i64 v) { return node('i', showInt(v)); }
static JNode *of_bool(bool v) { return node('b', v ? S("true") : S("false")); }
static JNode *of_str(Str *s) { return node('"', s); }
static JNode *of_float(f64 f) { Str *s = showFloat(f); return node('f', s); }
static JNode *of_row(TableDecl *t, Row r) { if (!r) return node('n', S("null")); JNode *n = node('R', t->name); n->list = (JNode **)r, n->parent = (JNode *)t; return n; }

static JNode *of_word(Desc *d, u64 v) {
    Buf b = {0};
    json_add(&b, d, v, false);
    Parser p = {b.p, b.n, 0, 0};
    return json_value(&p, S(""));
}

static u64 to_word(Desc *d, JNode *v) { return json_conv(v, d); }
static i64 num(JNode *v) { return json_int(v); }
static f64 real(JNode *v) { f64 f; rt_parse_float(v->text->p, v->text->len, &f); return f; }
static bool truth(JNode *v) { return v->text->len == 4; }

static JNode *rows_of(TableDecl *t, List *l) {
    JNode *out = node('[', 0);
    for (i64 i = 0; i < l->len; i++) push(out, of_row(t, (Row)list_get(l, i)), 0);
    return out;
}

static Str *show(JNode *v) {
    switch (v->kind) {
    case 'n': return S("none");
    case 'f': return showFloat(real(v));
    case 'i': case 'b': case '"': return v->text;
    }
    Buf b = {0};
    buf_c(&b, "[");
    for (i64 i = 0; i < v->n; i++) buf_c(&b, i ? ", " : ""), buf_str(&b, v->list[i]->kind == '"' ? quote(v->list[i]->text) : show(v->list[i]));
    buf_c(&b, "]");
    return buf_done(&b);
}

static bool equal(JNode *a, JNode *b) {
    if (a->kind == 'R' && b->kind == 'R') return a->list == b->list;
    if ((a->kind == 'f' || a->kind == 'i') && (b->kind == 'f' || b->kind == 'i') && a->kind != b->kind) return real(a) == real(b);
    if (a->kind != b->kind || a->n != b->n) return false;
    if (a->kind == 'f') return real(a) == real(b);
    for (i64 i = 0; i < a->n; i++)
        if (!equal(a->list[i], b->list[i])) return false;
    return a->text == b->text || (a->text && b->text && strEq(a->text, b->text));
}

static i64 order(JNode *a, JNode *b) {
    if (a->kind == 'f' || b->kind == 'f') return real(a) < real(b) ? -1 : real(a) > real(b);
    if (a->kind == 'i') return num(a) < num(b) ? -1 : num(a) > num(b);
    return strCmp(a->text, b->text);
}

static i64 position(JNode *l, JNode *x) {
    for (i64 i = 0; i < l->n; i++)
        if (l->kind == '{' ? strEq(l->keys[i], show(x)) : equal(l->list[i], x)) return i;
    return -1;
}

// --- running trees ---

typedef struct Var { Str *name; JNode *v; struct Var *next; } Var;
typedef struct Frame { Var *vars; bool returned; JNode *result; } Frame;

static struct { u64 n; u32 at, line, file, fn; char strs[256]; } place; // the table of lines for rt_start: one call, whose line changes

static JNode *eval(Frame *f, JNode *x);
static u8 *base; // of the addresses in place

__attribute__((noinline)) static JNode *step_in(Frame *f, JNode *x) {
    if (!place.at) place.at = (u32)(((u8 *)__builtin_return_address(0) - base) / 4);
    return eval(f, x);
}

static JNode *volatile last;
__attribute__((noinline)) static JNode *step(Frame *f, JNode *st) { // ["st", line, x]
    u32 was = place.line;
    place.line = (u32)num(st->list[1]);
    last = step_in(f, st->list[2]);
    place.line = was;
    return last;
}

static Var *var(Frame *f, Str *name) {
    for (Var *v = f->vars; v; v = v->next)
        if (strEq(v->name, name)) return v;
    return 0;
}

static void let(Frame *f, Str *name, JNode *x) {
    Var *v = rt_alloc(sizeof(Var), SCAN);
    v->name = name, v->v = x, v->next = f->vars, f->vars = v;
}

static i64 col_of(TableDecl *t, Str *name) {
    for (i64 c = 0; c < t->ncols; c++)
        if (strEq(t->cols[c].name, name)) return c;
    failf("harness: no column %s", name);
}
static Desc *desc_at(TableDecl *t, i64 c) { return t->row->args[2 + 2 * c]; }

static JNode *bind(JNode *vs, JNode *item, Frame *f) {
    if (vs->n == 1) let(f, vs->list[0]->text, item);
    else for (i64 i = 0; i < vs->n; i++) let(f, vs->list[i]->text, item->list[i]);
    return item;
}

static JNode *items(JNode *v) {
    if (v->kind == 'T') { TableDecl *t = (TableDecl *)v->parent; return rows_of(t, table_list(t)); }
    if (v->kind != '{') return v;
    JNode *keys = node('[', 0);
    for (i64 i = 0; i < v->n; i++) push(keys, of_str(v->keys[i]), 0);
    return keys;
}

static JNode *binary(Str *op, JNode *a, JNode *b) {
    if (IS(op, "==")) return of_bool(equal(a, b));
    if (IS(op, "!=")) return of_bool(!equal(a, b));
    if (IS(op, "in")) return of_bool(position(items(b), a) >= 0);
    if (IS(op, "??")) return a->kind == 'n' ? b : a;
    if (IS(op, "<")) return of_bool(order(a, b) < 0);
    if (IS(op, ">")) return of_bool(order(a, b) > 0);
    if (IS(op, "<=")) return of_bool(order(a, b) <= 0);
    if (IS(op, ">=")) return of_bool(order(a, b) >= 0);
    u8 c = op->p[0];
    if (a->kind == '"') return of_str(strCat(a->text, b->text));
    if (a->kind == '[') { JNode *l = node('[', 0); for (i64 i = 0; i < a->n; i++) push(l, a->list[i], 0); for (i64 i = 0; i < b->n; i++) push(l, b->list[i], 0); return l; }
    if (op->len == 1 && (c == '/' || a->kind == 'f' || b->kind == 'f')) {
        f64 x = real(a), y = real(b);
        return of_float(c == '/' ? fdiv(x, y) : c == '+' ? x + y : c == '-' ? x - y : x * y);
    }
    i64 x = num(a), y = num(b);
    return of_int(c == '+' ? iadd(x, y) : c == '-' ? isub(x, y) : c == '*' ? imul(x, y) : c == '/' ? idiv(x, y) : imod(x, y));
}

static JNode *store(Frame *f, JNode *target, JNode *v) {
    Str *op = target->list[0]->text;
    if (IS(op, "name")) {
        Var *x = var(f, target->list[1]->text);
        x->v = v;
    } else if (IS(op, "get")) {
        JNode *r = eval(f, target->list[1]);
        if (r->kind == 'R') {
            TableDecl *t = (TableDecl *)r->parent;
            i64 c = col_of(t, target->list[2]->text);
            u64 w = to_word(desc_at(t, c), v);
            Row row = (Row)r->list;
            table_before(t, row), row[c] = w, table_after(t, row);
        } else { // a struct in a row: row.where.city = ...
            for (i64 i = 0; i < r->n; i++) if (strEq(r->keys[i], target->list[2]->text)) r->list[i] = v;
            store(f, target->list[1], r);
        }
    } else { // x[i] = v
        JNode *l = eval(f, target->list[1]), *i = eval(f, target->list[2]);
        i64 at = l->kind == '{' ? position(l, i) : num(i);
        if (l->kind == '{' && at < 0) push(l, v, show(i));
        else if (at >= l->n || at < 0) badIndex(at, l->n);
        else l->list[at] = v;
        store(f, target->list[1], l);
    }
    return v;
}

static JNode *sorted(JNode *l) {
    JNode *out = node('[', 0);
    for (i64 i = 0; i < l->n; i++) {
        push(out, l->list[i], 0);
        for (i64 k = i; k > 0 && order(out->list[k - 1], out->list[k]) > 0; k--) { JNode *t = out->list[k]; out->list[k] = out->list[k - 1], out->list[k - 1] = t; }
    }
    return out;
}

static JNode *made(SFields *fs, JNode *args, JNode *kw, Frame *f, JNode *defaults) { // the fields of a struct or a variant
    bool bare = fs->n > 0 && fs->f[0].name->len == 0;
    JNode *out = node(bare ? '[' : '{', 0);
    for (i64 i = 0; i < fs->n; i++) {
        JNode *x = i < args->n ? args->list[i] : json_field(kw, fs->f[i].name), *d = defaults ? json_field(defaults, fs->f[i].name) : 0;
        if (!x && d) x = part(d, "default");
        push(out, x ? eval(f, x) : node('n', S("null")), fs->f[i].name);
    }
    return out;
}

static JNode *variant(Str *type, Str *name, JNode *args, JNode *kw, Frame *f) {
    if (IS(type, "Json")) return IS(name, "JNull") ? node('n', S("null")) : eval(f, args->list[0]);
    SDef *d = env_def(&env, type);
    for (i64 i = 0; i < d->nvariants; i++)
        if (strEq(d->variants[i].name, name)) return args ? push(node('{', 0), made(&d->variants[i].fields, args, kw, f, 0), name) : of_str(name);
    failf("harness: no variant %s", name);
}

static JNode *call(Frame *f, Str *name, JNode *args, JNode *kw) {
    JNode *fn = json_field(part(decl, "fns"), name), *st = json_field(part(decl, "structs"), name);
    if (fn) {
        Frame g = {0};
        for (i64 i = 0; i < args->n; i++) let(&g, part(fn, "params")->list[i]->text, eval(f, args->list[i]));
        JNode *r = eval(&g, part(fn, "body"));
        return g.returned ? g.result : r;
    }
    if (st) return made(&env_def(&env, name)->fields, args, kw, f, st);
    JNode *a = args->n > 0 ? eval(f, args->list[0]) : 0, *b = args->n > 1 ? eval(f, args->list[1]) : 0;
    if (IS(name, "fail")) { if (b) failStatus(num(a), b->text); fail(a->text); }
    if (IS(name, "exit")) exit_(a ? num(a) : 0);
    if (IS(name, "print")) {
        for (i64 i = 0; i < args->n; i++) rt_out_str(i ? S(" ") : S("")), rt_out_str(show(i == 0 ? a : i == 1 ? b : eval(f, args->list[i])));
        rt_out_str(S("\n"));
        return node('n', S("null"));
    }
    if (IS(name, "len")) return of_int(a->kind == 'T' ? table_count((TableDecl *)a->parent, 0, 0) : a->kind == '"' ? a->text->len : a->n);
    if (IS(name, "str")) return of_str(show(a));
    if (IS(name, "int")) return a->kind == 'i' ? a : of_int(a->kind == '"' ? strToInt(a->text) : floatToInt(real(a)));
    if (IS(name, "float")) return of_float(a->kind == '"' ? strToFloat(a->text) : real(a));
    if (IS(name, "big")) return a;
    if (IS(name, "round")) return a->kind == 'i' ? a : of_int(roundInt(real(a)));
    if (IS(name, "sum")) { JNode *s = of_int(0); for (i64 i = 0; i < a->n; i++) s = binary(S("+"), s, a->list[i]); return s; }
    if (IS(name, "sorted")) return sorted(items(a));
    if (IS(name, "set")) return node('[', 0);
    if (IS(name, "enumerate")) {
        JNode *l = items(a), *out = node('[', 0);
        for (i64 i = 0; i < l->n; i++) push(out, push(push(node('[', 0), of_int(i), 0), l->list[i], 0), 0);
        return out;
    }
    failf("harness: no function %s", name);
}

static JNode *method(Frame *f, JNode *on, Str *name, JNode *args, JNode *kw) {
    if (IS(on->list[0]->text, "name") && !var(f, on->list[1]->text) && env_def(&env, on->list[1]->text)) return variant(on->list[1]->text, name, args, kw, f);
    if (IS(on->list[0]->text, "name") && IS(on->list[1]->text, "Json")) return variant(S("Json"), name, args, kw, f);
    JNode *x = eval(f, on), *a = args->n > 0 ? eval(f, args->list[0]) : 0;
    if (x->kind == 'n') rt_none();
    if (x->kind == 'T') {
        TableDecl *t = (TableDecl *)x->parent;
        if (IS(name, "get")) return of_row(t, table_get(t, num(a)));
        if (IS(name, "add")) {
            u64 r[64] = {0};
            for (i64 c = 1; c < t->ncols; c++) {
                JNode *v = json_field(kw, t->cols[c].name);
                u64 (*def)(void) = (u64 (*)(void))t->row->args[1 + 2 * t->ncols + c];
                r[c] = v ? to_word(desc_at(t, c), eval(f, v)) : def ? def() : 0;
            }
            return of_row(t, table_add(t, r));
        }
        u64 conds[32];
        for (i64 i = 0; i < kw->n; i++) { i64 c = col_of(t, kw->keys[i]); conds[2 * i] = (u64)c, conds[2 * i + 1] = to_word(desc_at(t, c), eval(f, kw->list[i])); }
        if (IS(name, "find")) return of_row(t, table_find(t, kw->n, conds));
        if (IS(name, "count")) return of_int(table_count(t, kw->n, conds));
        return rows_of(t, table_all(t, kw->n, conds));
    }
    if (x->kind == 'R') { table_delete((TableDecl *)x->parent, (Row)x->list); return node('n', S("null")); }
    if (x->kind == '"') {
        Str *s = x->text;
        if (IS(name, "lower")) return of_str(str_lower(s));
        if (IS(name, "upper")) return of_str(str_upper(s));
        if (IS(name, "strip")) return of_str(str_strip(s));
        if (IS(name, "replace")) return of_str(str_replace(s, a->text, eval(f, args->list[1])->text));
        if (IS(name, "startswith")) return of_bool(str_startswith(s, a->text));
        if (IS(name, "split")) { List *l = str_split_(s, a->text); JNode *out = node('[', 0); for (i64 i = 0; i < l->len; i++) push(out, of_str((Str *)list_get(l, i)), 0); return out; }
    }
    if (IS(name, "append") || IS(name, "add")) {
        if (IS(name, "append") || position(x, a) < 0) push(x, a, 0);
        if (!IS(on->list[0]->text, "name")) store(f, on, x);
        return node('n', S("null"));
    }
    if (IS(name, "values")) { JNode *out = node('[', 0); for (i64 i = 0; i < x->n; i++) push(out, x->list[i], 0); return out; }
    if (IS(name, "keys")) return items(x);
    failf("harness: no method %s", name);
}

static JNode *caught(Frame *f, JNode *x) { // ["try", block, name, block]
    TryFrame t;
    i64 open = tables_changing();
    u32 line = place.line;
    Str *e = rt_try_enter(&t);
    if (!e) {
        JNode *r = eval(f, x->list[1]);
        rt_try_leave(&t);
        return r;
    }
    table_give_up(open);
    place.line = line;
    let(f, x->list[2]->text, of_str(e));
    return eval(f, x->list[3]);
}

static JNode *eval(Frame *f, JNode *x) {
    Str *op = x->list[0]->text;
    JNode *a = x->n > 1 ? x->list[1] : 0, *b = x->n > 2 ? x->list[2] : 0, *c = x->n > 3 ? x->list[3] : 0, *none = node('n', S("null"));
    if (IS(op, "st")) return step(f, x);
    if (IS(op, "serve")) { data_open(str_c(rt_argv[2])); return x; }
    if (IS(op, "lit")) return a;
    if (IS(op, "float")) { f64 v; rt_parse_float(a->text->p, a->text->len, &v); return of_float(v); }
    if (IS(op, "do")) {
        JNode *r = none;
        Var *vars = f->vars;
        for (i64 i = 1; i < x->n && !f->returned; i++) r = step(f, x->list[i]);
        f->vars = vars;
        return r;
    }
    if (IS(op, "name")) {
        Var *v = var(f, a->text);
        if (v) return v->v;
        TableDecl *t = table_called(a->text);
        if (!t) failf("harness: no name %s", a->text);
        JNode *n = node('T', a->text);
        n->parent = (JNode *)t;
        return n;
    }
    if (IS(op, "get")) {
        if (IS(a->list[0]->text, "name") && !var(f, a->list[1]->text) && !table_called(a->list[1]->text)) return variant(a->list[1]->text, b->text, 0, 0, f);
        JNode *v = eval(f, a);
        if (v->kind == 'n') rt_none();
        if (v->kind != 'R') return json_field(v, b->text);
        TableDecl *t = (TableDecl *)v->parent;
        i64 col = col_of(t, b->text);
        return of_word(desc_at(t, col), ((Row)v->list)[col]);
    }
    if (IS(op, "if")) return eval(f, truth(eval(f, a)) ? b : c);
    if (IS(op, "bin")) {
        JNode *l = eval(f, b);
        return IS(a->text, "??") && l->kind != 'n' ? l : binary(a->text, l, eval(f, c));
    }
    if (IS(op, "and")) return truth(eval(f, a)) ? eval(f, b) : of_bool(false);
    if (IS(op, "or")) return truth(eval(f, a)) ? of_bool(true) : eval(f, b);
    if (IS(op, "not")) return of_bool(!truth(eval(f, a)));
    if (IS(op, "neg")) { JNode *v = eval(f, a); return v->kind == 'f' ? of_float(-real(v)) : of_int(ineg(num(v))); }
    if (IS(op, "bang")) { JNode *v = eval(f, a); if (v->kind == 'n') rt_none(); return v; }
    if (IS(op, "let")) { let(f, a->text, eval(f, b)); return none; }
    if (IS(op, "assign")) { JNode *v = eval(f, c); store(f, a, b->text->len ? binary(b->text, eval(f, a), v) : v); return none; }
    if (IS(op, "call")) return call(f, a->text, b, c);
    if (IS(op, "method")) return method(f, a, b->text, c, x->list[4]);
    if (IS(op, "index")) {
        JNode *l = eval(f, a), *i = eval(f, b);
        i64 at = l->kind == '{' ? position(l, i) : num(i);
        if (at < 0 || at >= l->n) badIndex(num(i), l->n);
        return l->list[at];
    }
    if (IS(op, "text")) { Str *s = S(""); for (i64 i = 1; i < x->n; i++) s = strCat(s, show(eval(f, x->list[i]))); return of_str(s); }
    if (IS(op, "list")) { JNode *l = node('[', 0); for (i64 i = 1; i < x->n; i++) push(l, eval(f, x->list[i]), 0); return l; }
    if (IS(op, "set")) { JNode *l = node('[', 0); for (i64 i = 1; i < x->n; i++) { JNode *v = eval(f, x->list[i]); if (position(l, v) < 0) push(l, v, 0); } return l; }
    if (IS(op, "map")) { JNode *m = node('{', 0); for (i64 i = 1; i < x->n; i++) push(m, eval(f, x->list[i]->list[1]), show(eval(f, x->list[i]->list[0]))); return m; }
    if (IS(op, "for")) {
        JNode *l = items(eval(f, b));
        for (i64 i = 0; i < l->n && !f->returned; i++) bind(a, l->list[i], f), eval(f, c);
        return none;
    }
    if (IS(op, "comp")) { // kind, item, names, list, condition
        JNode *l = items(eval(f, x->list[4])), *out = node('[', 0);
        for (i64 i = 0; i < l->n; i++) {
            bind(c, l->list[i], f);
            if (!truth(eval(f, x->list[5]))) continue;
            JNode *v = eval(f, b);
            if (a->text->p[0] == '[' || position(out, v) < 0) push(out, v, 0);
        }
        return out;
    }
    if (IS(op, "while")) { while (!f->returned && truth(eval(f, a))) eval(f, b); return none; }
    if (IS(op, "return")) { f->result = eval(f, a), f->returned = true; return f->result; }
    if (IS(op, "try")) return caught(f, x);
    failf("harness: %s", op);
}

static u64 eval_default(i64 k) {
    Frame f = {0};
    return to_word(defs[k].d, eval(&f, defs[k].x));
}

static Str *eval_rule(i64 k, u64 v) { // [lowest, highest]
    JNode *lo = rules[k].rule->list[0], *hi = rules[k].rule->list[1];
    Desc *d = rules[k].d;
    bool has_lo = lo->kind != 'n', has_hi = hi->kind != 'n';
    if (d->kind == K_OPT) {
        if (!v) return 0;
        d = d->args[0];
        if (d->kind <= K_BOOL) v = *(u64 *)v;
    }
    if (d->kind == K_INT) return rule_range_int((i64)v, has_lo, has_lo ? strToInt(lo->text) : 0, has_hi, has_hi ? strToInt(hi->text) : 0);
    if (d->kind == K_FLOAT) return rule_range_float(v, has_lo, float_bits(has_lo ? strToFloat(lo->text) : 0), has_hi, float_bits(has_hi ? strToFloat(hi->text) : 0));
    return rule_size(d->kind == K_STR ? rt_runecount((Str *)v) : ((List *)v)->len, has_lo ? strToInt(lo->text) : 0, has_hi ? strToInt(hi->text) : -1, d->kind == K_STR ? S("character") : S("element"));
}

static void run_migrate(i64 k, Row row, u64 old) {
    MigrateDecl *m = prog->migrates[k];
    JNode *x = part(decl, "migrates")->list[k], *ps = part(x, "params");
    Frame f = {0};
    if (row) let(&f, ps->list[0]->text, of_row(m->table, row));
    if (m->old) {
        JNode *o = node('{', 0);
        for (i64 i = 0; i < m->old->n; i++) push(o, of_word(m->old->args[2 + 2 * i], ((u64 *)old)[i]), (Str *)m->old->args[1 + 2 * i]);
        let(&f, ps->list[1]->text, o);
    }
    eval(&f, part(x, "body"));
}

static void start(void) {}

static void open_folder(void) {
    if (rt_argc != 3) failc("usage: harness_schema DECL.json DIR");
    Str *s = read_file(str_c(rt_argv[1]));
    Parser p = {s->p, s->len, 0, 0};
    decl = json_value(&p, S(""));
    Str *file = text(decl, "file");
    memcpy(place.strs, file->p, file->len);
    declare();
    place.line = (u32)num(part(decl, "serve")); // the line of main that opens the data
    step_in(0, push(node('[', 0), of_str(S("serve")), 0));
    if (tx_changed()) failc("the first route would store what the migrates did");
    rt_out_str(S("opened\n"));
    data_close();
}

#ifdef __APPLE__
extern u8 data_from[] __asm("segment$start$__DATA"), data_to[] __asm("segment$end$__DATA");
enum { OS = 1 };
#else
extern u8 data_from[] __asm("__data_start"), data_to[] __asm("_end");
enum { OS = 0 };
#endif

int main(int argc, char **argv, char **envp) {
    base = (u8 *)(((u64)main & ~(u64)3) - (1 << 28));
    place.n = 1;
    ProgInfo info = {open_folder, start, data_from, data_to, 0, 0, OS, base, (u8 *)&place};
    rt_start(argc, argv, envp, &info);
}
