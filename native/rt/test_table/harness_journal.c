// ref_journal.zepto on table.c and journal.c, for test_journal.py:
//   harness_journal DIR [arena]        opens the folder and reads lines from stdin:
//     [{"k": "key", ...}, ...]         a transaction; after it one data_sync, and all answers that wait are written
//     ~[...]                           the same without the data_sync: its answer waits, as others of one turn of the server
//     @dump  @close  @jail 82          all rows; the end of serve; from here on the system call 82 fails with EIO (Linux)
//   harness_journal jail 82 COMMAND... runs a command in which that system call fails
// An answer is "STATUS LENGTH\n" and so many bytes. It uses nothing of libc but the start of the program.
#include "../journal.h"
#include "../strings.h"
#include "../sys.h"

#ifdef __linux__
extern unsigned char __data_start[], _end[];
#endif
void rt_gc_init(u8 *, u8 *, u8 *, u8 *, void *);
void rt_gc(void);
typedef struct TryFrame { struct TryFrame *prev; u64 w[21]; } TryFrame;
__attribute__((returns_twice)) Str *rt_try_enter(TryFrame *f);
void rt_try_leave(TryFrame *f);
extern i64 rt_caught_status, rt_caught_has, rt_argc;
extern char **rt_argv, **rt_envp;
extern bool rt_arena_on;
_Noreturn void failStatus(i64 status, Str *msg);
_Noreturn void exit_(i64 code);
void *map_new(Desc *kd, i64 kkind, i64 vkind);
void map_set(void *m, u64 k, u64 v);
Str *rule_range_int(i64 x, i64 haslo, i64 lo, i64 hashi, i64 hi);
Str *rule_size(i64 n, i64 lo, i64 hi, Str *what);
Str *rule_range_float(u64 x, i64 haslo, u64 lo, i64 hashi, u64 hi);
i64 rt_runecount(Str *s);
Str *showInt(i64 v);
i64 strEq(Str *a, Str *b);
Str *env_(Str *name);
void rt_out(const u8 *p, i64 n);
void rt_out_str(Str *s);
void flushOut(void);
void rt_err_str(Str *s);

// --- the declarations of ref_journal.zepto, as the compiler would write them ---

static const char all_cols[] = "id: int, i: int, f: float, g: big, b: bool, s: str, li: [int], ls: [str], lb: [bool], lf: [float], "
    "si: {int}, ss: {str}, ms: {str: float}, mi: {int: [str]}, tu: (int, str), to: (float, bool)?, oi: int?, os: str?, ol: [big]?, "
    "ad: Addr, oa: Addr?, la: [Addr], sh: Shape, oh: Shape?, side: Side, j: Json, mj: {str: Json}, "
    "ta: (int, Addr), ma: {str: Addr}, mia: {int: Addr}, ra: RecA?, rb: RecB?";
static const char key_cols[] = "id: int, name: str, n: int, x: str, f: float", ref_cols[] = "id: int, key: int, up: int?, note: str";

static struct { Str *name; Desc *d; } named[16]; // the types that have a name
static i64 nnamed;
static TypeEnv env;
static TableDecl *All, *Key, *Ref;
static Desc *Text, *Opts;

static Desc *desc_new(i64 kind, i64 n, i64 words) {
    Desc *d = rt_alloc(16 + 8 * (words + 1), SCAN);
    d->kind = kind, d->n = n;
    return d;
}

static Desc *desc_of(SType *t);

static Desc *struct_desc(Str *name, SFields *fs, Desc *d) {
    d->args[0] = (Desc *)name;
    for (i64 i = 0; i < fs->n; i++) d->args[1 + 2 * i] = (Desc *)fs->f[i].name, d->args[2 + 2 * i] = desc_of(fs->f[i].t);
    return d;
}

static Desc *named_desc(Str *name) {
    for (i64 i = 0; i < nnamed; i++)
        if (strEq(named[i].name, name)) return named[i].d;
    static const char json[] = "enum{JNull, JBool(bool), JInt(int), JFloat(float), JStr(str), JList([Json]), JMap({str: Json})}";
    bool builtin = strEq(name, S("Json"));
    SDef *s = builtin ? read_def(S(json)) : env_def(&env, name);
    Desc *d = s->kind == 's' ? desc_new(K_STRUCT, s->fields.n, 1 + 4 * s->fields.n) : desc_new(K_ENUM, s->nvariants, 2 + s->nvariants);
    named[nnamed].name = name, named[nnamed++].d = d;
    if (s->kind == 's') return struct_desc(name, &s->fields, d);
    d->args[0] = (Desc *)name, d->args[1 + d->n] = (Desc *)(i64)builtin;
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

static Str *check_zip(u64 v) { return rule_range_int((i64)v, 1, 0, 1, 99999); }
static Str *check_reca_x(u64 v) { return rule_range_int((i64)v, 1, 0, 1, 5); }
static Str *check_n(u64 v) { return rule_range_int((i64)v, 1, 0, 1, 9); }
static Str *check_x(u64 v) { return rule_size(rt_runecount((Str *)v), 1, 3, S("character")); }
static u64 def_0(void) { return 0; }
static u64 def_7(void) { return 7; }
static u64 def_half(void) { return float_bits(0.5); }
static u64 def_text(void) { return (u64)S(""); }
static u64 def_dflt(void) { return (u64)S("dflt"); }
static u64 def_list(void) { return (u64)list_new(0, 8, SCAN); }
static u64 def_ints(void) { // one object that a global holds
    static List *l;
    if (!l) l = list_new(2, 8, ATOMIC), list_set(l, 0, 1), list_set(l, 1, 2);
    return (u64)l;
}

static TableDecl *table(const char *name, const char *at, const char *cols) {
    TableDecl *t = rt_alloc(sizeof *t, SCAN);
    t->name = str_c(name), t->at = str_c(at);
    Str *text = rt_sprintf("struct{%c}", cols);
    SFields *fs = &read_def(text)->fields;
    t->ncols = fs->n, t->cols = rt_alloc(fs->n * sizeof(ColumnDecl), SCAN);
    t->row = struct_desc(t->name, fs, desc_new(K_STRUCT, fs->n, 1 + 4 * fs->n));
    List *ws = str_split_(str_c(cols), S(", "));
    for (i64 c = 0, w = 0; c < fs->n; c++) { // the text of the type: what stands between its name and the next one
        Str *one = (Str *)list_get(ws, w++);
        while (w < ws->len && !(c + 1 < fs->n && str_startswith((Str *)list_get(ws, w), rt_sprintf("%s: ", fs->f[c + 1].name))))
            one = rt_sprintf("%s, %s", one, (Str *)list_get(ws, w++));
        t->cols[c].name = fs->f[c].name, t->cols[c].flags = COL_INDEX, t->cols[c].at = t->at;
        t->cols[c].type = str_removeprefix(one, rt_sprintf("%s: ", fs->f[c].name));
        if (fs->f[c].t->k == '?') t->row->args[1 + 2 * fs->n + c] = (Desc *)def_0, t->cols[c].flags |= COL_DEFAULT; // T? is none by default
    }
    return t;
}

static i64 col(TableDecl *t, Str *name) {
    for (i64 c = 0; c < t->ncols; c++)
        if (strEq(t->cols[c].name, name)) return c;
    failf("no column %s", name);
}

static void dflt(Desc *d, i64 i, u64 (*f)(void)) { d->args[1 + 2 * d->n + i] = (Desc *)f; }
static void cdflt(TableDecl *t, i64 c, u64 (*f)(void)) { dflt(t->row, c, f), t->cols[c].flags |= COL_DEFAULT; }

static void all_n(u64 n) { // for r in Key { r.n = n }
    List *l = table_list(Key);
    for (i64 i = 0; i < l->len; i++) {
        Row r = (Row)list_get(l, i);
        table_before(Key, r), r[2] = n, table_after(Key, r);
    }
}
static void all_one(Row row, u64 old) { (void)row, (void)old, all_n(1); }
static void all_two(Row row, u64 old) { (void)row, (void)old, all_n(2); }

static void declare(void) {
    static TypeDecl types[5];
    types[0] = (TypeDecl){S("Side"), S("enum{Left, Right}")};
    types[1] = (TypeDecl){S("Shape"), S("enum{Dot, Circle(r: float), Pair(int, int), At(a: Addr, note: str?), Wrap(Addr)}")};
    types[2] = (TypeDecl){S("Addr"), S("struct{city: str, zip: int =, tags: [str] =}")};
    types[3] = (TypeDecl){S("RecA"), S("struct{b: RecB? =, x: int =}")};
    types[4] = (TypeDecl){S("RecB"), S("struct{a: RecA? =}")};
    ProgramDecl *p = rt_alloc(sizeof *p, SCAN);
    p->types = rt_alloc(6 * sizeof(TypeDecl), SCAN), p->ntypes = 6, p->serves = 1;
    for (i64 i = 0; i < 5; i++) p->types[i] = types[i], env_add(&env, types[i].name, types[i].text);
    p->types[5] = (TypeDecl){S("Json"), S("json")};
    All = table("All", AT_ALL, all_cols), Key = table("Key", AT_KEY, key_cols), Ref = table("Ref", AT_REF, ref_cols);
    Desc *addr = named_desc(S("Addr")), *reca = named_desc(S("RecA")), *recb = named_desc(S("RecB"));
    dflt(addr, 1, def_0), dflt(addr, 2, def_list), addr->args[1 + 3 * 3 + 1] = (Desc *)check_zip;
    dflt(reca, 0, def_0), dflt(reca, 1, def_0), reca->args[1 + 3 * 2 + 1] = (Desc *)check_reca_x;
    dflt(recb, 0, def_0);
    i64 colon = str_find(All->at, S(":"));
    i64 line0 = strToInt(str_new(All->at->p + colon + 1, All->at->len - colon - 1));
    for (i64 c = 1; c < All->ncols; c++) All->cols[c].at = rt_sprintf("main.zepto:%d", line0 + c);
    cdflt(All, 1, def_7), cdflt(All, 5, def_dflt), cdflt(All, 6, def_ints);
    Key->cols[1].flags |= COL_UNIQUE, Key->cols[2].check = check_n, Key->cols[3].check = check_x, cdflt(Key, 4, def_half);
    Key->nsets = 1, Key->sets = rt_alloc(24, ATOMIC), Key->sets[0] = 2, Key->sets[1] = 2, Key->sets[2] = 3;
    Ref->cols[1].flags |= COL_CASCADE, Ref->cols[1].ref = Key, Ref->cols[2].ref = Ref, cdflt(Ref, 3, def_text);
    p->ntables = 3, p->tables = rt_alloc(24, SCAN), p->tables[0] = All, p->tables[1] = Key, p->tables[2] = Ref;
    Text = desc_new(K_STR, 0, 0), Opts = Ref->row->args[2 + 2 * 2];
    if (env_(S("VOTES"))) { // one more table, only here: unique columns that are no numbers or texts
        static TableDecl *v;
        v = table("Vote", "main.zepto:3", "id: int, user: int, side: Side, to: int?, name: str?, w: float");
        v->cols[4].flags |= COL_UNIQUE, v->cols[5].flags |= COL_UNIQUE;
        v->nsets = 2, v->sets = rt_alloc(48, ATOMIC);
        v->sets[0] = v->sets[3] = 2, v->sets[1] = v->sets[4] = 1, v->sets[2] = 2, v->sets[5] = 3;
        TableDecl **ts = rt_alloc(32, SCAN);
        memcpy(ts, p->tables, 24), ts[3] = v, p->tables = ts, p->ntables = 4;
    }
    Str *hashes = env_(S("MIGRATES")); // the program with the two migrates of run_journal.sh: "hash hash"
    if (hashes) {
        static MigrateDecl ms[2];
        List *h = str_split(hashes);
        ms[0].name = S("first \"one\""), ms[0].at = S("main.zepto:1"), ms[1].name = S("second"), ms[1].at = S("main.zepto:2");
        p->nmigrates = 2, p->migrates = rt_alloc(16, SCAN);
        for (i64 i = 0; i < 2; i++) {
            ms[i].hash = (Str *)list_get(h, i), p->migrates[i] = &ms[i];
            ms[i].nsets = ms[i].nnames = ms[i].nchanges = 1;
            ms[i].sets = rt_alloc(8, SCAN), ms[i].names = rt_alloc(8, SCAN), ms[i].changes = ms[i].sets;
            ms[i].sets[0] = S("Key.n"), ms[i].names[0] = S("Key"), ms[i].run = i == 0 ? all_one : all_two;
        }
    }
    tables_init(p);
}

// --- the operations ---

static u64 zero(Desc *d) { // the defaults of the struct V
    switch (d->kind) {
    case K_BIG: return (u64)bigOf(0);
    case K_STR: return (u64)S("");
    case K_LIST: return (u64)list_new(0, d->args[0]->kind == K_BOOL ? 1 : 8, d->args[0]->kind <= K_BOOL ? ATOMIC : SCAN);
    case K_SET: return (u64)map_new(d->args[0], d->args[0]->kind <= K_BOOL ? ATOMIC : SCAN, ATOMIC);
    case K_MAP: return (u64)map_new(d->args[0], d->args[0]->kind <= K_BOOL ? ATOMIC : SCAN, d->args[1]->kind <= K_BOOL ? ATOMIC : SCAN);
    case K_ENUM: return (u64)((Variant *)d->args[1])->args[0];
    case K_TUPLE: case K_STRUCT: {
        u64 *x = rt_alloc(8 * d->n, SCAN);
        for (i64 i = 0; i < d->n; i++) x[i] = zero(d->kind == K_TUPLE ? d->args[i] : d->args[2 + 2 * i]);
        return (u64)x;
    }
    }
    return 0;
}

static u64 value(JNode *o, TableDecl *t, i64 c) { // the field of "v" with the name of the column
    JNode *v = json_field(o, S("v")), *x = v ? json_field(v, t->cols[c].name) : 0;
    Desc *d = t->row->args[2 + 2 * c];
    return x ? json_conv(x, d) : zero(d);
}

static i64 num(JNode *o, const char *name) { JNode *x = json_field(o, str_c(name)); return x ? json_int(x) : 0; }
static Str *str(JNode *o, const char *name) { JNode *x = json_field(o, str_c(name)); return x ? json_str(x) : S(""); }

static Row need(TableDecl *t, JNode *o) {
    Row r = table_get(t, num(o, "id"));
    if (!r) failc("the value is none");
    return r;
}

static void set(TableDecl *t, JNode *o, i64 c, u64 v) {
    Row r = need(t, o);
    table_before(t, r), r[c] = v, table_after(t, r);
}

static void dump_table(Buf *b, TableDecl *t) {
    i64 pos = 0;
    buf_c(b, "[");
    for (Row r; (r = table_next(t, &pos));) buf_c(b, pos > 1 ? ", " : ""), json_add(b, t->row, (u64)r, false);
    buf_c(b, "]");
}

static Str *dump(void) {
    Buf b = {0};
    dump_table(&b, All), dump_table(&b, Key), dump_table(&b, Ref);
    return buf_done(&b);
}

static Str *op(JNode *o) {
    Str *k = str(o, "k");
    JNode *up = json_field(o, S("up"));
#define IS(t) strEq(k, S(t))
    if (IS("all")) {
        u64 r[64] = {0};
        for (i64 c = 1; c < All->ncols; c++) r[c] = value(o, All, c);
        return showInt((i64)table_add(All, r)[0]);
    }
    if (IS("set")) { i64 c = col(All, str(o, "t")); Row r = need(All, o); u64 v = value(o, All, c); table_before(All, r), r[c] = v, table_after(All, r); }
    else if (IS("app")) { Row r = need(All, o); table_before(All, r), list_push((List *)r[7], (u64)str(o, "s")), table_after(All, r); }
    else if (IS("appi")) { Row r = need(All, o); table_before(All, r), list_push((List *)r[6], (u64)num(o, "n")), table_after(All, r); }
    else if (IS("put")) {
        Row r = need(All, o);
        List *l = list_new(0, 8, SCAN);
        list_push(l, (u64)str(o, "s"));
        table_before(All, r), map_set((void *)r[13], (u64)num(o, "n"), (u64)l), table_after(All, r);
    }
    else if (IS("city")) { Row r = need(All, o); table_before(All, r), *(u64 *)r[19] = (u64)str(o, "s"), table_after(All, r); }
    else if (IS("nest")) {
        Str *t = str(o, "t");
        u64 *a = rt_alloc(24, SCAN);
        a[0] = (u64)str(o, "s"), a[1] = (u64)num(o, "n"), a[2] = (u64)list_new(0, 8, SCAN);
        if (strEq(t, S("add"))) {
            u64 r[64] = {0};
            for (i64 c = 1; c < All->ncols; c++) r[c] = value(o, All, c);
            r[19] = (u64)a;
            return showInt((i64)table_add(All, r)[0]);
        }
        Row r = need(All, o);
        if (strEq(t, S("ad"))) { table_before(All, r), ((u64 *)r[19])[1] = (u64)num(o, "n"), table_after(All, r); }
        else if (strEq(t, S("oa"))) { table_before(All, r), r[20] = (u64)a, table_after(All, r); }
        else if (strEq(t, S("la"))) {
            u64 *ok = rt_alloc(24, SCAN);
            ok[0] = (u64)S("ok"), ok[1] = 1, ok[2] = (u64)list_new(0, 8, SCAN);
            List *l = list_new(0, 8, SCAN);
            list_push(l, (u64)ok), list_push(l, (u64)a);
            table_before(All, r), r[21] = (u64)l, table_after(All, r);
        }
        else if (strEq(t, S("sh_at"))) {
            u64 *e = rt_alloc(24, SCAN);
            e[0] = 3, e[1] = (u64)a, e[2] = 0;
            table_before(All, r), r[22] = (u64)e, table_after(All, r);
        }
        else if (strEq(t, S("sh_wrap")) || strEq(t, S("oh"))) {
            u64 *e = rt_alloc(16, SCAN);
            e[0] = 4, e[1] = (u64)a;
            table_before(All, r), r[strEq(t, S("oh")) ? 23 : 22] = (u64)e, table_after(All, r);
        }
        else if (strEq(t, S("ta"))) {
            u64 *tu = rt_alloc(16, SCAN);
            tu[0] = 7, tu[1] = (u64)a;
            table_before(All, r), r[27] = (u64)tu, table_after(All, r);
        }
        else if (strEq(t, S("ma"))) {
            void *m = map_new(Text, SCAN, SCAN);
            map_set(m, (u64)str(o, "x"), (u64)a);
            table_before(All, r), r[28] = (u64)m, table_after(All, r);
        }
        else if (strEq(t, S("mia"))) {
            void *m = map_new(All->row->args[2], ATOMIC, SCAN);
            map_set(m, (u64)(i64)-5, (u64)a);
            table_before(All, r), r[29] = (u64)m, table_after(All, r);
        }
        else if (strEq(t, S("rb"))) {
            u64 *ra = rt_alloc(16, SCAN), *rb = rt_alloc(8, SCAN);
            ra[0] = 0, ra[1] = (u64)num(o, "n"), rb[0] = (u64)ra;
            table_before(All, r), r[31] = (u64)rb, table_after(All, r);
        }
    }
    else if (IS("deep")) {
        Row r = need(All, o);
        if (strEq(str(o, "t"), S("rec"))) {
            u64 a = 0;
            for (i64 i = 0; i < num(o, "n"); i++) {
                u64 *pb = rt_alloc(8, SCAN); pb[0] = a;
                u64 *pa = rt_alloc(16, SCAN); pa[0] = (u64)pb, pa[1] = 1;
                a = (u64)pa;
            }
            table_before(All, r), r[30] = a, table_after(All, r);
        } else {
            Desc *js = All->row->args[2 + 2 * 25];
            u64 j = (u64)((Variant *)js->args[1])->args[0];
            bool is_map = strEq(str(o, "t"), S("map"));
            i64 n = num(o, "n");
            for (i64 i = 0; i < n; i++) {
                u64 *e = rt_alloc(16, SCAN);
                if (is_map) {
                    void *m = map_new(Text, SCAN, SCAN);
                    if (i > 0) map_set(m, (u64)S("a"), j);
                    e[0] = 6, e[1] = (u64)m;
                } else {
                    List *l = list_new(0, 8, SCAN);
                    if (i > 0) list_push(l, j);
                    e[0] = 5, e[1] = (u64)l;
                }
                j = (u64)e;
            }
            table_before(All, r), r[25] = j, table_after(All, r);
        }
    }
    else if (IS("key")) { u64 r[5] = {0, (u64)str(o, "s"), (u64)num(o, "n"), (u64)str(o, "x"), def_half()}; return showInt((i64)table_add(Key, r)[0]); }
    else if (IS("name")) set(Key, o, 1, (u64)str(o, "s"));
    else if (IS("n")) set(Key, o, 2, (u64)num(o, "n"));
    else if (IS("f")) set(Key, o, 4, value(o, Key, 4));
    else if (IS("nan")) set(Key, o, 4, float_bits(__builtin_nan("")));
    else if (IS("ref")) { u64 r[4] = {0, (u64)num(o, "id"), up ? json_conv(up, Opts) : 0, (u64)str(o, "s")}; return showInt((i64)table_add(Ref, r)[0]); }
    else if (IS("up")) set(Ref, o, 2, up ? json_conv(up, Opts) : 0);
    else if (IS("note")) set(Ref, o, 3, (u64)str(o, "s"));
    else if (IS("del")) {
        TableDecl *t = strEq(str(o, "t"), S("All")) ? All : strEq(str(o, "t"), S("Key")) ? Key : Ref;
        table_delete(t, need(t, o));
    }
    else if (IS("dump")) return dump();
    else if (IS("fail")) failStatus(418, S("undone"));
    else failf("unknown %s", k);
    return S("ok");
}

static Str *careful(JNode *o) {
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

static Str *route(Str *line) {
    Parser p = {line->p, line->len, 0, 0};
    JNode *ops = json_value(&p, S(""));
    Buf out = {0};
    for (i64 i = 0; i < ops->n; i++) {
        if (i > 0) buf_c(&out, " | ");
        buf_str(&out, json_field(ops->list[i], S("try_")) ? careful(ops->list[i]) : op(ops->list[i]));
    }
    return buf_done(&out);
}

// --- the server ---

typedef struct Answer { i64 status, wait; Str *text; } Answer;
static Answer waiting[64];
static i64 nwaiting;
static bool arena_mode;
static i64 wiped;

// The memory of requests (gc.c) is cut from chunks of 1 MB, one block after the other. What the requests of one turn have
// used is wiped when the answers are out, if it lies in one chunk: between two chunks there is memory of others.
static u8 *chunk, *from;

static u8 *request_memory(void) {
    rt_arena_on = true;
    u8 *p = rt_alloc(8, SCAN);
    rt_arena_on = false;
    return p;
}

static void turn_begins(void) {
    from = request_memory();
    while (!chunk || from < chunk || from >= chunk + (1 << 20)) { // the next chunk: the first block that does not follow the last one
        u8 *last = from;
        from = request_memory();
        if (from != last + 16) chunk = from;
    }
}

static void turn_ends(void) {
    u8 *to = request_memory();
    if (to > from && to < chunk + (1 << 20)) memset(from, 0xEE, to - from), wiped++;
}

static void run(Str *line) {
    if (arena_mode && nwaiting == 0) turn_begins();
    Answer *a = &waiting[nwaiting++];
    TryFrame f;
    Str *e = rt_try_enter(&f);
    a->status = 200;
    if (e) {
        rt_arena_on = false;
        a->status = rt_caught_has ? rt_caught_status : 500;
        if (!rt_caught_has) rt_err_str(rt_sprintf("POST /run: %s\n", e)), e = S("internal error");
        tx_undo();
        a->wait = journal_last();
    } else {
        rt_arena_on = arena_mode;
        e = route(line);
        rt_arena_on = false;
        a->wait = tx_commit();
        rt_try_leave(&f);
    }
    a->text = str_new(e->p, e->len);
}

static void answer(i64 status, Str *text) {
    rt_out_str(rt_sprintf("%d %d\n", status, text->len));
    rt_out_str(text);
}

static void turn(void) { // what the server does at the end of a turn of its loop
    rt_arena_on = arena_mode; // journal.c must not rely on the caller here
    i64 n = data_sync();
    rt_arena_on = false;
    for (i64 i = 0; i < nwaiting; i++) {
        Answer *a = &waiting[i];
        if (n >= 0 ? a->wait > n : data_lost(a->wait)) answer(500, n >= 0 ? S("data_sync did not reach the line") : S("internal error"));
        else answer(a->status, a->text);
        a->text = 0;
    }
    nwaiting = 0;
    flushOut();
    if (arena_mode) turn_ends();
}

static void jail(i64 call) {
    struct { u16 code; u8 jt, jf; u32 k; } f[4] = {{0x20, 0, 0, 0}, {0x15, 0, 1, (u32)call}, {0x06, 0, 0, 0x00050000 | 5}, {0x06, 0, 0, 0x7fff0000}};
    struct { u16 len; void *filter; } prog = {4, f};
    sys_linux(167, 38, 1, 0, 0, 0, 0);                  // prctl: no new privileges
    if (sys_linux(167, 22, 2, (i64)&prog, 0, 0, 0)) failc("no seccomp here"); // the filter: EIO for this call
}

static Str *argument(i64 i) { return str_c(rt_argv[i]); }

void serve_lines(void) {
    arena_mode = rt_argc > 2;
    declare();
    data_open(argument(1));
    answer(0, S("ready")), flushOut();
    static u8 *in;
    i64 cap = 1 << 20, n = 0, lines = 0;
    in = rt_alloc(cap, ATOMIC);
    for (;;) {
        i64 at = 0;
        for (i64 i = 0; i < n; i++) {
            if (in[i] != '\n') continue;
            Str *line = str_new(in + at, i - at);
            at = i + 1;
            bool later = line->p[0] == '~';
            if (line->p[0] == '@') {
                if (strEq(line, S("@close"))) data_close(), rt_err_str(rt_sprintf("wiped %d\n", wiped)), exit_(0);
                if (strEq(line, S("@dump"))) answer(200, dump()), flushOut();
                if (strEq(line, S("@losses"))) answer(200, showInt(data_losses())), flushOut();
                if (str_startswith(line, S("@jail "))) jail(strToInt(str_removeprefix(line, S("@jail "))));
                continue;
            }
            run(later ? str_new(line->p + 1, line->len - 1) : line);
            if (!later) turn();
            if (lines++ % 64 == 0) rt_gc(); // often, to find what the collector cannot see
        }
        memmove(in, in + at, n - at), n -= at;
        if (n == cap) failc("a line is too long");
        i64 r = sys_read(0, in + n, cap - n);
        if (r <= 0) exit_(0);
        n += r;
    }
}

#ifdef __linux__
int main(int argc, char **argv, char **envp) {
    rt_gc_init(0, 0, __data_start, _end, __builtin_frame_address(0));
    rt_argc = argc, rt_argv = argv, rt_envp = envp;
    if (argc > 3 && strEq(argument(1), S("jail"))) {
        jail(strToInt(argument(2)));
        sys_linux(221, (i64)argv[3], (i64)(argv + 3), (i64)envp, 0, 0, 0); // execve
        failc("cannot run the command");
    }
    serve_lines();
}
#endif
