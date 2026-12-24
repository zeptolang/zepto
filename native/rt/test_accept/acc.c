#include "acc.h"
#include "desc.h"
Str *rule_range_int(i64 x, i64 haslo, i64 lo, i64 hashi, i64 hi);
void *map_new(Desc *kd, i64 kkind, i64 vkind);
void map_set(void *m, u64 k, u64 v);
u64 *map_find(void *m, u64 k);

static TypeEnv types;
static struct { Str *name; Desc *d; } known[16];
static i64 nknown;
static ProgramDecl prog;
static TableDecl *T[4];
bool acc_arena;
void (*acc_before_commit)(void);

static Desc *mk(i64 kind, i64 n, i64 words) { Desc *d = rt_alloc(16 + 8 * (words ? words : 1), SCAN); d->kind = kind, d->n = n; return d; }
static Desc *desc(SType *t);
static void struct_into(Desc *d, Str *name, SFields *f) {
    d->args[0] = (Desc *)name;
    for (i64 i = 0; i < f->n; i++) d->args[1 + 2 * i] = (Desc *)f->f[i].name, d->args[2 + 2 * i] = desc(f->f[i].t);
}
static Desc *by_name(Str *name) {
    for (i64 i = 0; i < nknown; i++) if (strEq(known[i].name, name)) return known[i].d;
    bool js = strEq(name, S("Json"));
    SDef *s = js ? read_def(S("enum{JNull, JBool(bool), JInt(int), JFloat(float), JStr(str), JList([Json]), JMap({str: Json})}")) : env_def(&types, name);
    if (s->kind == 's') {
        Desc *d = mk(K_STRUCT, s->fields.n, 1 + 4 * s->fields.n);
        known[nknown].name = name, known[nknown++].d = d;
        struct_into(d, name, &s->fields);
        return d;
    }
    Desc *d = mk(K_ENUM, s->nvariants, 2 + s->nvariants);
    known[nknown].name = name, known[nknown++].d = d;
    d->args[0] = (Desc *)name, d->args[1 + d->n] = (Desc *)(i64)js;
    for (i64 k = 0; k < d->n; k++) {
        SFields *f = &s->variants[k].fields;
        Variant *v = rt_alloc(16 + 8 * (2 * f->n + 1), SCAN);
        v->n = f->n, v->name = s->variants[k].name;
        for (i64 i = 0; i < f->n; i++) v->args[i] = desc(f->f[i].t), v->args[f->n + i] = (Desc *)f->f[i].name;
        u64 *one = rt_alloc(8, ATOMIC);
        *one = k, v->args[2 * f->n] = (Desc *)one;
        d->args[1 + k] = (Desc *)v;
    }
    return d;
}
static Desc *desc(SType *t) {
    i64 kind = 0;
    switch (t->k) {
    case 'N': return by_name(t->name);
    case 'i': kind = K_INT; break; case 'f': kind = K_FLOAT; break; case 'g': kind = K_BIG; break;
    case 'b': kind = K_BOOL; break; case 's': kind = K_STR; break; case '[': kind = K_LIST; break;
    case 'S': kind = K_SET; break; case '{': kind = K_MAP; break; case '(': kind = K_TUPLE; break; case '?': kind = K_OPT; break;
    }
    Desc *d = mk(kind, t->n, t->n);
    for (i64 i = 0; i < t->n; i++) d->args[i] = desc(t->args[i]);
    return d;
}

typedef struct Col { const char *name, *type; i64 flags; i64 ref; } Col; // ref: number of the table + 1
static u64 none(void) { return 0; }
static u64 no_zips(void) { return (u64)list_new(0, 8, ATOMIC); }
static Str *age(u64 v) { return rule_range_int((i64)v, 1, 0, 1, 150); }
static Str *floor50(u64 v) { return rule_range_int((i64)v, 1, 0, 1, 50); }

static void table(i64 at, const char *name, i64 line, bool multi, const Col *cs, i64 n, const i64 *sets, i64 nsets) {
    TableDecl *t = T[at];
    t->name = str_c(name), t->at = rt_sprintf("main.zepto:%d", line), t->ncols = n + 1;
    t->cols = rt_alloc((n + 1) * sizeof(ColumnDecl), SCAN);
    t->row = mk(K_STRUCT, n + 1, 1 + 4 * (n + 1));
    t->row->args[0] = (Desc *)t->name;
    for (i64 c = 0; c <= n; c++) {
        Col k = c ? cs[c - 1] : (Col){"id", "int", COL_INDEX, 0};
        t->cols[c].name = str_c(k.name), t->cols[c].type = str_c(k.type), t->cols[c].flags = k.flags;
        t->cols[c].at = multi && c ? rt_sprintf("main.zepto:%d", line + c) : t->at;
        if (k.ref) t->cols[c].ref = T[k.ref - 1];
        t->row->args[1 + 2 * c] = (Desc *)t->cols[c].name, t->row->args[2 + 2 * c] = desc(read_type(t->cols[c].type));
        if (t->row->args[2 + 2 * c]->kind == K_OPT) t->row->args[1 + 2 * (n + 1) + c] = (Desc *)none, t->cols[c].flags |= COL_DEFAULT;
    }
    t->nsets = nsets;
    i64 words = 0;
    for (i64 i = 0; i < nsets; i++) words += 1 + sets[words];
    t->sets = rt_alloc(8 * (words + 1), ATOMIC);
    for (i64 i = 0; i < words; i++) t->sets[i] = sets[i];
}

void acc_declare(void) {
    static TypeDecl ty[4];
    ty[0] = (TypeDecl){S("Level"), S("enum{Low, Mid, High}")};
    ty[1] = (TypeDecl){S("Shape"), S("enum{Dot, Circle(r: float), Many([int]), Tree(kids: [Shape])}")};
    ty[2] = (TypeDecl){S("Address"), S("struct{city: str, zips: [int] =, floor: int =}")};
    ty[3] = (TypeDecl){S("Json"), S("json")};
    for (i64 i = 0; i < 4; i++) env_add(&types, ty[i].name, ty[i].text);
    for (i64 i = 0; i < 4; i++) T[i] = rt_alloc(sizeof(TableDecl), SCAN);
    static const Col team[] = {{"name", "str", COL_UNIQUE | COL_INDEX, 0}, {"note", "str?", COL_INDEX, 0}};
    static const Col person[] = {{"email", "str", COL_UNIQUE | COL_INDEX, 0}, {"team", "int", COL_INDEX | COL_CASCADE, 1}, {"boss", "int?", COL_INDEX, 2},
        {"nick", "str?", COL_INDEX, 0}, {"age", "int", COL_INDEX, 0}, {"score", "float", COL_INDEX, 0}, {"level", "Level", COL_INDEX, 0}, {"tags", "[str]", 0, 0},
        {"by", "{str: [int]}", 0, 0}, {"addr", "Address", 0, 0}, {"shape", "Shape", 0, 0}, {"js", "Json", 0, 0}, {"pos", "(int, str)", COL_INDEX, 0}};
    static const Col pair[] = {{"a", "int", COL_INDEX, 1}, {"b", "int?", COL_INDEX | COL_CASCADE, 2}};
    static const Col wide[] = {{"f", "float", COL_UNIQUE | COL_INDEX, 0}, {"g", "big", 0, 0}, {"b", "bool", COL_INDEX, 0}, {"lb", "[bool]", 0, 0}, {"si", "{int}", 0, 0},
        {"of", "float?", COL_INDEX, 0}, {"tt", "(float, bool)?", COL_INDEX, 0}, {"mi", "{int: str}", 0, 0}, {"oo", "[int?]", 0, 0}, {"os", "{str}?", 0, 0},
        {"ls", "[[str]]", 0, 0}, {"mj", "{str: Json}", 0, 0}};
    static const i64 psets[] = {2, 2, 4, 3, 7, 5, 13}, pairsets[] = {2, 1, 2};
    table(0, "Team", 8, false, team, 2, 0, 0), table(1, "Person", 10, true, person, 13, psets, 2), table(2, "Pair", 28, false, pair, 2, pairsets, 1), table(3, "Wide", 30, true, wide, 12, 0, 0);
    T[1]->cols[5].check = age;
    Desc *a = by_name(S("Address"));
    a->args[1 + 2 * 3 + 1] = (Desc *)no_zips, a->args[1 + 2 * 3 + 2] = (Desc *)none, a->args[1 + 3 * 3 + 2] = (Desc *)floor50;
    prog.ntables = 4, prog.tables = T, prog.ntypes = 4, prog.types = ty, prog.serves = 1;
    tables_init(&prog);
}

void acc_declare_tree(void) {
    for (i64 i = 0; i < 4; i++) T[i] = rt_alloc(sizeof(TableDecl), SCAN);
    enum { GOES = COL_INDEX | COL_CASCADE };
    static const Col a[] = {{"n", "int", 0, 0}}, b[] = {{"a", "int", GOES, 1}, {"up", "int?", GOES, 2}};
    static const Col c[] = {{"next", "int?", GOES, 3}, {"b", "int", GOES, 2}, {"a", "int?", GOES, 1}}, d[] = {{"c", "int?", COL_INDEX, 3}, {"b", "int?", COL_INDEX, 2}};
    table(0, "A", 1, false, a, 1, 0, 0), table(1, "B", 2, false, b, 2, 0, 0), table(2, "C", 3, false, c, 3, 0, 0), table(3, "D", 4, false, d, 2, 0, 0);
    prog = (ProgramDecl){.ntables = 4, .tables = T, .serves = 1};
    tables_init(&prog);
}

TableDecl *acc_table(i64 i) { return T[i]; }

Str *acc_dump(void) {
    Buf b = {0};
    for (i64 i = 0; i < 4; i++) {
        i64 pos = 0;
        buf_c(&b, i ? ",[" : "[[");
        buf_str(&b, showInt(table_last(T[i])));
        for (Row r; (r = table_next(T[i], &pos));) buf_c(&b, ","), json_add(&b, T[i]->row, (u64)r, false);
        buf_c(&b, "]");
    }
    buf_c(&b, "]");
    return buf_done(&b);
}

// Every searched column: all(value) must be exactly the rows with that value, for the values that rows have.
Str *acc_check_indexes(void) {
    for (i64 i = 0; i < 4; i++) {
        List *l = table_list(T[i]);
        for (i64 c = 0; c < T[i]->ncols; c++) {
            if (!(T[i]->cols[c].flags & COL_INDEX)) continue;
            Desc *d = T[i]->row->args[2 + 2 * c];
            i64 sum = 0;
            for (i64 k = 0; k < l->len; k++) {
                Row r = (Row)list_get(l, k);
                i64 want = 0;
                for (i64 m = 0; m < l->len; m++) want += rt_eq(d, ((Row)list_get(l, m))[c], r[c]);
                u64 cond[2] = {(u64)c, r[c]};
                List *got = table_all(T[i], 1, cond);
                bool in = !rt_eq(d, r[c], r[c]);
                for (i64 m = 0; m < got->len; m++) in = in || list_get(got, m) == (u64)r;
                for (i64 m = 1; m < got->len; m++) if (((Row)list_get(got, m - 1))[0] >= ((Row)list_get(got, m))[0]) in = false;
                for (i64 m = 0; m < got->len; m++) if (!rt_eq(d, ((Row)list_get(got, m))[c], r[c])) in = false;
                if (!in || got->len != want || table_count(T[i], 1, cond) != want)
                    return rt_sprintf("index of %s.%s: row %d: %d rows found, %d expected", T[i]->name, T[i]->cols[c].name, (i64)r[0], got->len, want);
                sum++;
            }
        }
    }
    return 0;
}

// --- operations ---

static JNode *get(JNode *o, const char *k) { return json_field(o, str_c(k)); }
static i64 num(JNode *o, const char *k) { return get(o, k) ? json_int(get(o, k)) : 0; }
static bool is(JNode *o, const char *k, const char *v) { return get(o, k) && strEq(json_str(get(o, k)), str_c(v)); }
static TableDecl *tab(JNode *o) {
    for (i64 i = 0; i < 4; i++) if (strEq(T[i]->name, json_str(get(o, "t")))) return T[i];
    failc("no table");
}
static i64 colno(TableDecl *t, Str *n) {
    for (i64 c = 0; c < t->ncols; c++) if (strEq(t->cols[c].name, n)) return c;
    failf("no column %s", n);
}
static Desc *cold(TableDecl *t, i64 c) { return t->row->args[2 + 2 * c]; }
static u64 val(JNode *n, Desc *d) { // "nan", "inf", "-inf" stand for what JSON cannot say
    if (d->kind == K_FLOAT && n->kind == '"') {
        f64 f = 0;
        rt_parse_float(n->text->p, n->text->len, &f);
        return float_bits(f);
    }
    if (d->kind == K_OPT && d->args[0]->kind == K_FLOAT && n->kind == '"') return (u64)rt_box(val(n, d->args[0]));
    return json_conv(n, d);
}
static Row row_of(JNode *o) {
    Row r = table_get(tab(o), num(o, "id"));
    if (!r) failc("the value is none");
    return r;
}
static void nest(TableDecl *t, Row r, JNode *o) { // changes deep inside a row
    Desc *ss = cold(T[1], 8);
    JNode *x = get(o, "x");
    if (t != T[1]) failc("nest: only Person");
    if (is(o, "f", "tags")) list_push((List *)r[8], json_conv(x, ss->args[0]));
    else if (is(o, "f", "tag0")) {
        List *l = (List *)r[8];
        if (l->len == 0) failc("index out of range [0] with length 0");
        list_set(l, 0, json_conv(x, ss->args[0]));
    } else if (is(o, "f", "by")) { // row.by.setdefault(key, []).append(1)
        u64 k = json_conv(x, ss->args[0]), *v = map_find((void *)r[9], k);
        if (!v) map_set((void *)r[9], k, (u64)list_new(0, 8, ATOMIC)), v = map_find((void *)r[9], k);
        list_push((List *)*v, 1);
    } else if (is(o, "f", "city")) ((u64 *)r[10])[0] = json_conv(x, ss->args[0]);
    else if (is(o, "f", "zips")) list_push((List *)((u64 *)r[10])[1], (u64)json_int(x));
    else if (is(o, "f", "floor")) ((u64 *)r[10])[2] = (u64)json_int(x); // row.addr.floor = x: the end of the change checks the rule
    else failc("nest: what?");
}
static Str *rows_text(List *l) {
    Buf b = {0};
    for (i64 i = 0; i < l->len; i++) buf_c(&b, i ? " " : ""), buf_str(&b, showInt((i64)((Row)list_get(l, i))[0]));
    return buf_done(&b);
}
static Str *tried(JNode *o);
static Str *op(JNode *o) {
    if (is(o, "k", "add")) {
        TableDecl *t = tab(o);
        u64 *r = rt_alloc(8 * t->ncols, SCAN);
        for (i64 c = 1; c < t->ncols; c++) {
            JNode *v = json_field(get(o, "v"), t->cols[c].name);
            if (v) r[c] = val(v, cold(t, c));
            else if (cold(t, c)->kind != K_OPT) failf("no value for %s", t->cols[c].name);
        }
        return showInt((i64)table_add(t, r)[0]);
    }
    if (is(o, "k", "set")) {
        TableDecl *t = tab(o);
        Row r = row_of(o);
        i64 c = colno(t, json_str(get(o, "c")));
        u64 v = val(get(o, "v"), cold(t, c));
        table_before(t, r), r[c] = v, table_after(t, r);
        return S("ok");
    }
    if (is(o, "k", "multi") || is(o, "k", "halfset")) { // body.apply(row): several columns in one change; halfset fails before its end
        TableDecl *t = tab(o);
        Row r = row_of(o);
        JNode *vs = get(o, "v");
        u64 w[16];
        for (i64 i = 0; i < vs->n; i++) w[i] = val(vs->list[i], cold(t, colno(t, vs->keys[i])));
        table_before(t, r);
        for (i64 i = 0; i < vs->n; i++) r[colno(t, vs->keys[i])] = w[i];
        if (is(o, "k", "halfset")) failc("half");
        table_after(t, r);
        return S("ok");
    }
    if (is(o, "k", "nest") || is(o, "k", "half")) {
        TableDecl *t = tab(o);
        Row r = row_of(o);
        table_before(t, r), nest(t, r, o);
        if (is(o, "k", "half")) failc("half");
        table_after(t, r);
        return S("ok");
    }
    if (is(o, "k", "inside")) { // a method of row.addr: it changes its own part, does anything else, also with its row, and goes on with its part
        Row r = row_of(o);
        u64 *self = (u64 *)r[10];
        JNode *in = get(o, "in");
        Buf b = {0};
        table_before(T[1], r);
        self[0] = json_conv(get(o, "x"), cold(T[0], 1));
        if (get(o, "floor")) self[2] = (u64)num(o, "floor");
        for (i64 i = 0; i < in->n; i++) buf_c(&b, i ? " & " : ""), buf_str(&b, get(in->list[i], "try") ? tried(in->list[i]) : op(in->list[i]));
        if (get(o, "age")) r[5] = (u64)num(o, "age"); // nothing but a text of its part is changed, and the row is refused for another column
        else list_push((List *)self[1], 77), self[2]++;
        table_after(T[1], r);
        return rt_sprintf("ok (%s)", buf_done(&b));
    }
    if (is(o, "k", "share")) { // two rows get the same list, which then changes: r1.tags = xs, r2.tags = xs, xs.append(x); and one inside of a map
        Row r = row_of(o), q = table_get(T[1], num(o, "id2"));
        if (!q) failc("the value is none");
        List *xs = list_new(0, 8, SCAN);
        list_push(xs, json_conv(get(o, "x"), cold(T[0], 1)));
        table_before(T[1], r), r[8] = (u64)xs, table_after(T[1], r);
        table_before(T[1], q), q[8] = (u64)xs, table_after(T[1], q);
        list_push(xs, json_conv(get(o, "x"), cold(T[0], 1)));
        List *ys = list_new(0, 8, ATOMIC); // r1.by[x] = ys, ys.append(8)
        list_push(ys, 7);
        table_before(T[1], r), map_set((void *)r[9], json_conv(get(o, "x"), cold(T[0], 1)), (u64)ys), table_after(T[1], r);
        list_push(ys, 8);
        return S("ok");
    }
    if (is(o, "k", "del")) { table_delete(tab(o), row_of(o)); return S("ok"); }
    if (is(o, "k", "stale")) { // a row that was deleted is changed
        Row r = row_of(o);
        table_delete(tab(o), r);
        table_before(tab(o), r);
        return S("not reached");
    }
    if (is(o, "k", "all") || is(o, "k", "find") || is(o, "k", "count")) {
        TableDecl *t = tab(o);
        JNode *vs = get(o, "v");
        u64 cond[16];
        for (i64 i = 0; i < vs->n; i++) cond[2 * i] = colno(t, vs->keys[i]), cond[2 * i + 1] = val(vs->list[i], cold(t, cond[2 * i]));
        if (is(o, "k", "all")) return rows_text(table_all(t, vs->n, cond));
        if (is(o, "k", "count")) return showInt(table_count(t, vs->n, cond));
        Row r = table_find(t, vs->n, cond);
        return r ? showInt((i64)r[0]) : S("none");
    }
    if (is(o, "k", "deep")) { // js = [[[...]]], n deep
        Row r = row_of(o);
        Desc *js = cold(T[1], 12);
        u64 v = (u64)((Variant *)js->args[1])->args[0];
        for (i64 i = 0; i < num(o, "n"); i++) {
            List *l = list_new(0, 8, SCAN);
            if (i) list_push(l, v);
            u64 *e = rt_alloc(16, SCAN);
            e[0] = 5, e[1] = (u64)l, v = (u64)e;
        }
        table_before(T[1], r), r[12] = v, table_after(T[1], r);
        return S("ok");
    }
    if (is(o, "k", "fail")) failStatus(418, S("undone"));
    if (is(o, "k", "boom")) failc("boom");
    failc("unknown operation");
}
static Str *tried(JNode *o) {
    TryFrame f;
    i64 open = tables_changing();
    Str *e = rt_try_enter(&f);
    if (e) {
        table_give_up(open);
        return rt_sprintf("caught %s", e);
    }
    Str *r = op(o);
    rt_try_leave(&f);
    return r;
}
static Str *script(Str *line) {
    Parser p = {line->p, line->len, 0, 0};
    JNode *l = json_value(&p, S(""));
    Buf b = {0};
    for (i64 i = 0; i < l->n; i++) buf_c(&b, i ? " | " : ""), buf_str(&b, get(l->list[i], "try") ? tried(l->list[i]) : op(l->list[i]));
    return buf_done(&b);
}

void acc_route(Str *line, Answer *a) {
    TryFrame f;
    Str *e = rt_try_enter(&f);
    if (e) { // table.h: the server calls tx_undo for every failure, and the answer waits for journal_last()
        a->status = rt_caught_has ? rt_caught_status : 500;
        rt_arena_on = acc_arena;
        tx_undo(); // the contract does not ask the caller to switch the memory of the request off
        a->wait = journal_last();
        rt_arena_on = false;
        a->text = str_new(e->p, e->len);
        return;
    }
    a->status = 200;
    rt_arena_on = acc_arena;
    Str *r = script(line);
    if (acc_before_commit && tx_changed()) acc_before_commit();
    a->wait = tx_commit();
    rt_arena_on = false;
    rt_try_leave(&f);
    a->text = str_new(r->p, r->len);
}
