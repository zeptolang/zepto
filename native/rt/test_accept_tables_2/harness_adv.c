// Native runtime harness matching ref_adv.zepto, linked against real gc.c/core.c/table.c/journal.c/json.c.
// Usage: harness_adv DIR [arena]
// Commands on stdin:
//   [...]     JSON list of ops -> prints "STATUS LEN\n<body...>"
//   @close    data_close() and exit 0
//   @gc_stress  runs forced-GC copy_val / value_keep stress in-process and prints OK
#include "desc.h"
#include "journal.h"
#include "json.h"
#include "strings.h"
#include "sys.h"
#include "table.h"

extern unsigned char __data_start[], _end[];
void rt_gc_init(u8 *, u8 *, u8 *, u8 *, void *);
void rt_gc(void);
typedef struct TryFrame { struct TryFrame *prev; u64 w[21]; } TryFrame;
__attribute__((returns_twice)) Str *rt_try_enter(TryFrame *f);
void rt_try_leave(TryFrame *f);
extern i64 rt_caught_status, rt_caught_has, rt_argc;
extern char **rt_argv, **rt_envp;
extern bool rt_arena_on;
extern i64 acc_stress; // injected into gc.c by build script
_Noreturn void failStatus(i64 status, Str *msg);
_Noreturn void exit_(i64 code);
void *map_new(Desc *kd, i64 kkind, i64 vkind);
void map_set(void *m, u64 k, u64 v);
u64 map_pop(void *m, u64 k);
u64 *map_find(void *m, u64 k);
Str *rule_range_int(i64 x, i64 haslo, i64 lo, i64 hashi, i64 hi);
Str *showInt(i64 v);
i64 strEq(Str *a, Str *b);
Str *env_(Str *name);
void rt_out_str(Str *s);
void flushOut(void);
void rt_err_str(Str *s);

static struct { Str *name; Desc *d; } named[32];
static i64 nnamed;
static TypeEnv env;
static TableDecl *Adv, *IdTab, *IdChild, *UniTab;
static Desc *D_Str, *D_Int, *D_Json, *D_Node, *D_Chain, *D_RecA, *D_RecB, *D_Addr, *D_Mid, *D_Dia, *D_Shape;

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
    for (i64 i = 0; i < nnamed; i++) if (strEq(named[i].name, name)) return named[i].d;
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
    static const char ks[] = "ifbsg[S{(?";
    i64 k = 0;
    while (ks[k] != t->k) k++;
    Desc *d = desc_new(k + K_INT, t->n, t->n);
    for (i64 i = 0; i < t->n; i++) d->args[i] = desc_of(t->args[i]);
    return d;
}

static Str *check_zip(u64 v) { return rule_range_int((i64)v, 1, 0, 1, 99999); }
static Str *check_0_5(u64 v) { return rule_range_int((i64)v, 1, 0, 1, 5); }
static Str *check_0_9(u64 v) { return rule_range_int((i64)v, 1, 0, 1, 9); }
static u64 def_0(void) { return 0; }
static u64 def_empty(void) { return (u64)S(""); }
static u64 def_list(void) { return (u64)list_new(0, 8, SCAN); }
static u64 def_jnull(void) { return (u64)((Variant *)D_Json->args[1])->args[0]; }
static u64 def_chain_end(void) { return (u64)((Variant *)D_Chain->args[1])->args[0]; }
static u64 def_shape_dot(void) { return (u64)((Variant *)D_Shape->args[1])->args[0]; }
static u64 def_map_sa(void) { return (u64)map_new(D_Str, SCAN, SCAN); }
static u64 def_map_ia(void) { return (u64)map_new(D_Int, ATOMIC, SCAN); }
static void dflt(Desc *d, i64 i, u64 (*f)(void)) { d->args[1 + 2 * d->n + i] = (Desc *)f; }

static TableDecl *make_table(const char *name, const char *at, const char *cols) {
    TableDecl *t = rt_alloc(sizeof *t, SCAN);
    t->name = str_c(name), t->at = str_c(at);
    SFields *fs = &read_def(rt_sprintf("struct{%c}", cols))->fields;
    t->ncols = fs->n, t->cols = rt_alloc(fs->n * sizeof(ColumnDecl), SCAN);
    t->row = struct_desc(t->name, fs, desc_new(K_STRUCT, fs->n, 1 + 4 * fs->n));
    List *ws = str_split_(str_c(cols), S(", "));
    for (i64 c = 0, w = 0; c < fs->n; c++) {
        Str *one = (Str *)list_get(ws, w++);
        while (w < ws->len && !(c + 1 < fs->n && str_startswith((Str *)list_get(ws, w), rt_sprintf("%s: ", fs->f[c + 1].name))))
            one = rt_sprintf("%s, %s", one, (Str *)list_get(ws, w++));
        t->cols[c].name = fs->f[c].name, t->cols[c].flags = COL_INDEX, t->cols[c].at = t->at;
        t->cols[c].type = str_removeprefix(one, rt_sprintf("%s: ", fs->f[c].name));
        if (fs->f[c].t->k == '?') dflt(t->row, c, def_0);
    }
    return t;
}

static void declare(void) {
    static TypeDecl ts[10];
    ts[0] = (TypeDecl){S("Addr"), S("struct{city: str, zip: int =}")};
    ts[1] = (TypeDecl){S("Node"), S("struct{next: Node? =}")};
    ts[2] = (TypeDecl){S("RecA"), S("struct{b: RecB? =, x: int =}")};
    ts[3] = (TypeDecl){S("RecB"), S("struct{a: RecA? =}")};
    ts[4] = (TypeDecl){S("Mid"), S("struct{a: Addr}")};
    ts[5] = (TypeDecl){S("Dia"), S("struct{left: Mid, right: Mid}")};
    ts[6] = (TypeDecl){S("Side"), S("enum{Left, Right}")};
    ts[7] = (TypeDecl){S("Chain"), S("enum{End, Next(Chain)}")};
    ts[8] = (TypeDecl){S("Shape"), S("enum{Dot, At2(note: str?, a: Addr), Wrap2(int, Addr)}")};
    ts[9] = (TypeDecl){S("Json"), S("json")};
    for (i64 i = 0; i < 9; i++) env_add(&env, ts[i].name, ts[i].text);
    D_Json = named_desc(S("Json"));
    D_Addr = named_desc(S("Addr"));
    D_Node = named_desc(S("Node"));
    D_RecA = named_desc(S("RecA"));
    D_RecB = named_desc(S("RecB"));
    D_Mid = named_desc(S("Mid"));
    D_Dia = named_desc(S("Dia"));
    D_Chain = named_desc(S("Chain"));
    D_Shape = named_desc(S("Shape"));
    dflt(D_Addr, 1, def_0), D_Addr->args[1 + 3 * 2 + 1] = (Desc *)check_zip;
    dflt(D_Node, 0, def_0);
    dflt(D_RecA, 0, def_0), dflt(D_RecA, 1, def_0), D_RecA->args[1 + 3 * 2 + 1] = (Desc *)check_0_5;
    dflt(D_RecB, 0, def_0);

    Adv = make_table("Adv", AT_ADV,
        "id: int, js: Json, nd: Node?, ch: Chain, rb: RecB?, ra: RecA?, dia: Dia?, sh: Shape, la: [[Addr]], ta: (int, Addr)?, msa: {str: Addr}, mia: {int: Addr}, name: str");
    IdTab = make_table("IdTab", AT_IDTAB, "id: int, name: str, n: int");
    IdChild = make_table("IdChild", AT_IDCHILD, "id: int, p: int, op: int?");
    UniTab = make_table("UniTab", AT_UNITAB,
        "id: int, a: int, b: float, c: bool, d: str, e: Side, f: int?, g: float?, h: str?, i: Side?, j: (int, str), k: (float, bool)?");

    D_Int = IdTab->row->args[2], D_Str = IdTab->row->args[4];
    dflt(Adv->row, 1, def_jnull), dflt(Adv->row, 3, def_chain_end), dflt(Adv->row, 7, def_shape_dot);
    dflt(Adv->row, 8, def_list), dflt(Adv->row, 10, def_map_sa), dflt(Adv->row, 11, def_map_ia), dflt(Adv->row, 12, def_empty);
    IdTab->cols[1].flags |= COL_UNIQUE;
    IdTab->cols[2].check = check_0_9;
    dflt(IdTab->row, 2, def_0);
    IdChild->cols[1].ref = IdTab, IdChild->cols[1].flags |= COL_CASCADE;
    IdChild->cols[2].ref = IdTab;
    for (i64 c = 1; c < UniTab->ncols; c++) UniTab->cols[c].flags |= COL_UNIQUE;

    ProgramDecl *p = rt_alloc(sizeof *p, SCAN);
    p->ntypes = 10, p->types = ts, p->serves = 1;
    p->ntables = 4, p->tables = rt_alloc(32, SCAN);
    p->tables[0] = Adv, p->tables[1] = IdTab, p->tables[2] = IdChild, p->tables[3] = UniTab;
    tables_init(p);
}

static i64 jnum(JNode *o, const char *k) { JNode *x = json_field(o, str_c(k)); return x ? json_int(x) : 0; }
static Str *jstr(JNode *o, const char *k) { JNode *x = json_field(o, str_c(k)); return x ? json_str(x) : S(""); }
static bool jbool(JNode *o, const char *k) { JNode *x = json_field(o, str_c(k)); return x && x->kind == 'b' && x->text->len == 4; }
static Row need(TableDecl *t, i64 id) { Row r = table_get(t, id); if (!r) failc("the value is none"); return r; }

static u64 *mk_addr(Str *city, i64 zip) {
    u64 *a = rt_alloc(16, SCAN);
    a[0] = (u64)city, a[1] = (u64)zip;
    return a;
}

static u64 build_json(Str *kind, i64 depth, bool leaf) {
    u64 j = def_jnull();
    if (leaf) { u64 *e = rt_alloc(16, SCAN); e[0] = 2, e[1] = 0; j = (u64)e; }
    bool is_map = strEq(kind, S("map"));
    for (i64 i = 0; i < depth; i++) {
        u64 *e = rt_alloc(16, SCAN);
        if (is_map) {
            void *m = map_new(D_Str, SCAN, SCAN);
            if (i > 0 || leaf) map_set(m, (u64)S("a"), j);
            e[0] = 6, e[1] = (u64)m;
        } else {
            List *l = list_new(0, 8, SCAN);
            if (i > 0 || leaf) list_push(l, j);
            e[0] = 5, e[1] = (u64)l;
        }
        j = (u64)e;
    }
    return j;
}

static void dump_tab(Buf *b, TableDecl *t) {
    i64 pos = 0;
    buf_c(b, "[");
    for (Row r; (r = table_next(t, &pos));) buf_c(b, pos > 1 ? ", " : ""), json_add(b, t->row, (u64)r, false);
    buf_c(b, "]");
}

static Str *dump_all(void) {
    Buf b = {0};
    dump_tab(&b, Adv), buf_c(&b, "\n"), dump_tab(&b, IdTab), buf_c(&b, "\n"), dump_tab(&b, IdChild);
    return buf_done(&b);
}

static Str *run_op(JNode *o) {
    Str *k = jstr(o, "k");
#define IS(x) strEq(k, S(x))
    if (IS("init")) {
        u64 rw[13] = {0, def_jnull(), 0, def_chain_end(), 0, 0, 0, def_shape_dot(), def_list(), 0, def_map_sa(), def_map_ia(), def_empty()};
        return showInt((i64)table_add(Adv, rw)[0]);
    }
    if (IS("deep_json")) {
        Row r = need(Adv, jnum(o, "id"));
        u64 j = build_json(jstr(o, "t"), jnum(o, "n"), jbool(o, "leaf"));
        table_before(Adv, r), r[1] = j, table_after(Adv, r);
    } else if (IS("deep_node")) {
        Row r = need(Adv, jnum(o, "id"));
        u64 cur = 0;
        for (i64 i = 0; i < jnum(o, "n"); i++) { u64 *p = rt_alloc(8, SCAN); p[0] = cur; cur = (u64)p; }
        table_before(Adv, r), r[2] = cur, table_after(Adv, r);
    } else if (IS("deep_chain")) {
        Row r = need(Adv, jnum(o, "id"));
        u64 cur = def_chain_end();
        for (i64 i = 0; i < jnum(o, "n"); i++) { u64 *e = rt_alloc(16, SCAN); e[0] = 1, e[1] = cur; cur = (u64)e; }
        table_before(Adv, r), r[3] = cur, table_after(Adv, r);
    } else if (IS("deep_reca")) {
        Row r = need(Adv, jnum(o, "id"));
        u64 cur = 0;
        if (jbool(o, "leaf")) {
            u64 *lf = rt_alloc(16, SCAN); lf[0] = 0, lf[1] = 99;
            cur = (u64)lf;
        }
        for (i64 i = 0; i < jnum(o, "n"); i++) {
            u64 *pb = rt_alloc(8, SCAN); pb[0] = cur;
            u64 *pa = rt_alloc(16, SCAN); pa[0] = (u64)pb, pa[1] = 1;
            cur = (u64)pa;
        }
        table_before(Adv, r), r[5] = cur, table_after(Adv, r);
    } else if (IS("deep_mixed")) {
        Row r = need(Adv, jnum(o, "id"));
        bool leaf = jbool(o, "leaf");
        u64 j = def_jnull();
        if (leaf) { u64 *e = rt_alloc(16, SCAN); e[0] = 2, e[1] = 0; j = (u64)e; }
        for (i64 i = 0; i < jnum(o, "n"); i++) {
            u64 *e = rt_alloc(16, SCAN);
            if (i % 2 == 0) {
                void *m = map_new(D_Str, SCAN, SCAN);
                if (i > 0 || leaf) map_set(m, (u64)S("x"), j);
                e[0] = 6, e[1] = (u64)m;
            } else {
                List *l = list_new(0, 8, SCAN);
                if (i > 0 || leaf) list_push(l, j);
                e[0] = 5, e[1] = (u64)l;
            }
            j = (u64)e;
        }
        table_before(Adv, r), r[1] = j, table_after(Adv, r);
    } else if (IS("touch")) {
        Row r = need(Adv, jnum(o, "id"));
        table_before(Adv, r), r[12] = (u64)jstr(o, "s"), table_after(Adv, r);
    } else if (IS("nr_at2")) {
        Row r = need(Adv, jnum(o, "id"));
        u64 *e = rt_alloc(24, SCAN); e[0] = 1, e[1] = 0, e[2] = (u64)mk_addr(jstr(o, "s"), jnum(o, "n"));
        table_before(Adv, r), r[7] = (u64)e, table_after(Adv, r);
    } else if (IS("nr_wrap2")) {
        Row r = need(Adv, jnum(o, "id"));
        u64 *e = rt_alloc(24, SCAN); e[0] = 2, e[1] = 7, e[2] = (u64)mk_addr(jstr(o, "s"), jnum(o, "n"));
        table_before(Adv, r), r[7] = (u64)e, table_after(Adv, r);
    } else if (IS("nr_la")) {
        Row r = need(Adv, jnum(o, "id"));
        List *l0 = list_new(0, 8, SCAN); list_push(l0, (u64)mk_addr(S("ok"), 1));
        List *l1 = list_new(0, 8, SCAN); list_push(l1, (u64)mk_addr(S("ok"), 2)); list_push(l1, (u64)mk_addr(jstr(o, "s"), jnum(o, "n")));
        List *la = list_new(0, 8, SCAN); list_push(la, (u64)l0); list_push(la, (u64)l1);
        table_before(Adv, r), r[8] = (u64)la, table_after(Adv, r);
    } else if (IS("nr_ta")) {
        Row r = need(Adv, jnum(o, "id"));
        u64 *tu = rt_alloc(16, SCAN); tu[0] = 5, tu[1] = (u64)mk_addr(jstr(o, "s"), jnum(o, "n"));
        table_before(Adv, r), r[9] = (u64)tu, table_after(Adv, r);
    } else if (IS("nr_msa_dead")) {
        Row r = need(Adv, jnum(o, "id"));
        void *m = map_new(D_Str, SCAN, SCAN);
        map_set(m, (u64)S("del"), (u64)mk_addr(S("bad"), 999999));
        map_set(m, (u64)S("ok"), (u64)mk_addr(S("ok"), 1));
        map_pop(m, (u64)S("del"));
        map_set(m, (u64)jstr(o, "s"), (u64)mk_addr(S("bad2"), jnum(o, "n")));
        table_before(Adv, r), r[10] = (u64)m, table_after(Adv, r);
    } else if (IS("nr_mia")) {
        Row r = need(Adv, jnum(o, "id"));
        void *m = map_new(D_Int, ATOMIC, SCAN);
        map_set(m, 0, (u64)mk_addr(S("ok"), 1));
        map_set(m, (u64)jnum(o, "x"), (u64)mk_addr(jstr(o, "s"), jnum(o, "n")));
        table_before(Adv, r), r[11] = (u64)m, table_after(Adv, r);
    } else if (IS("nr_rb")) {
        Row r = need(Adv, jnum(o, "id"));
        u64 *pa = rt_alloc(16, SCAN); pa[0] = 0, pa[1] = (u64)jnum(o, "n");
        u64 *pb = rt_alloc(8, SCAN); pb[0] = (u64)pa;
        table_before(Adv, r), r[4] = (u64)pb, table_after(Adv, r);
    } else if (IS("nr_dia")) {
        Row r = need(Adv, jnum(o, "id"));
        u64 *ml = rt_alloc(8, SCAN); ml[0] = (u64)mk_addr(S("l"), jnum(o, "x"));
        u64 *mr = rt_alloc(8, SCAN); mr[0] = (u64)mk_addr(S("r"), jnum(o, "n"));
        u64 *di = rt_alloc(16, SCAN); di[0] = (u64)ml, di[1] = (u64)mr;
        table_before(Adv, r), r[6] = (u64)di, table_after(Adv, r);
    } else if (IS("id_add")) {
        u64 rw[3] = {0, (u64)jstr(o, "s"), (u64)jnum(o, "n")};
        return showInt((i64)table_add(IdTab, rw)[0]);
    } else if (IS("id_set")) {
        Row r = need(IdTab, jnum(o, "id"));
        table_before(IdTab, r), r[1] = (u64)jstr(o, "s"), table_after(IdTab, r);
    } else if (IS("id_del")) {
        table_delete(IdTab, need(IdTab, jnum(o, "id")));
    } else if (IS("ch_add")) {
        i64 xv = jnum(o, "x");
        bool is_none = xv == 0 && strEq(jstr(o, "t"), S("none"));
        u64 rw[3] = {0, (u64)jnum(o, "id"), is_none ? 0 : (u64)rt_box((u64)xv)};
        return showInt((i64)table_add(IdChild, rw)[0]);
    } else if (IS("dump")) {
        return dump_all();
    } else if (IS("struct_add_mut")) {
        u64 *a = mk_addr(jstr(o, "s"), jnum(o, "x"));
        List *inner = list_new(0, 8, SCAN); list_push(inner, (u64)a);
        List *la = list_new(0, 8, SCAN); list_push(la, (u64)inner);
        u64 rw[13] = {0, def_jnull(), 0, def_chain_end(), 0, 0, 0, def_shape_dot(), (u64)la, 0, def_map_sa(), def_map_ia(), def_empty()};
        Row r = table_add(Adv, rw);
        a[1] = (u64)jnum(o, "n");
        return showInt((i64)r[0]);
    } else if (IS("enum_add_mut")) {
        u64 *a = mk_addr(jstr(o, "s"), jnum(o, "x"));
        u64 *sh = rt_alloc(24, SCAN); sh[0] = 2, sh[1] = 7, sh[2] = (u64)a;
        u64 rw[13] = {0, def_jnull(), 0, def_chain_end(), 0, 0, 0, (u64)sh, def_list(), 0, def_map_sa(), def_map_ia(), def_empty()};
        Row r = table_add(Adv, rw);
        a[1] = (u64)jnum(o, "n");
        return showInt((i64)r[0]);
    } else if (IS("enum_set_mut")) {
        Row r = need(Adv, jnum(o, "id"));
        u64 *a = mk_addr(jstr(o, "s"), jnum(o, "x"));
        u64 *sh = rt_alloc(24, SCAN); sh[0] = 2, sh[1] = 7, sh[2] = (u64)a;
        table_before(Adv, r), r[7] = (u64)sh, table_after(Adv, r);
        a[1] = (u64)jnum(o, "n");
    } else if (IS("enum_rollback_mut")) {
        Row r = need(Adv, jnum(o, "id"));
        table_before(Adv, r), r[12] = (u64)jstr(o, "s"), table_after(Adv, r);
        u64 *sh = (u64 *)value_copy(D_Shape, r[7]);
        if (sh[0] == 1 || sh[0] == 2) ((u64 *)sh[2])[1] = (u64)jnum(o, "n");
        failStatus(418, S("undone"));
    } else if (IS("fail")) {
        failStatus(418, S("undone"));
    } else {
        failf("unknown %s", k);
    }
    return S("ok");
#undef IS
}

static Str *careful(JNode *o) {
    TryFrame f;
    i64 open = tables_changing();
    Str *e = rt_try_enter(&f);
    if (e) { table_give_up(open); return rt_sprintf("caught %s", e); }
    Str *r = run_op(o);
    rt_try_leave(&f);
    return r;
}

static Str *route(Str *line) {
    Parser p = {line->p, line->len, 0, 0};
    JNode *ops = json_value(&p, S(""));
    Buf out = {0};
    for (i64 i = 0; i < ops->n; i++) {
        if (i > 0) buf_c(&out, " | ");
        buf_str(&out, jbool(ops->list[i], "try_") ? careful(ops->list[i]) : run_op(ops->list[i]));
    }
    return buf_done(&out);
}

static void answer(i64 status, Str *text) {
    rt_out_str(rt_sprintf("%d %d\n", status, text->len));
    rt_out_str(text);
    flushOut();
}

static void gc_stress_copy(bool arena) {
    // Test deep + wide mixed copy under real gc.c with ACC_STRESS=1 (GC on EVERY allocation!)
    acc_stress = 1;
    rt_arena_on = arena;
    // Build a 1000-deep mixed Json (lists + maps + strings) and a 50-entry map with tombstones
    u64 j = def_jnull();
    for (i64 i = 0; i < 600; i++) {
        u64 *e = rt_alloc(16, SCAN);
        if (i % 3 == 0) {
            void *m = map_new(D_Str, SCAN, SCAN);
            map_set(m, (u64)rt_sprintf("k%d", i), j);
            map_set(m, (u64)S("del"), def_jnull());
            map_pop(m, (u64)S("del"));
            e[0] = 6, e[1] = (u64)m;
        } else {
            List *l = list_new(0, 8, SCAN);
            list_push(l, j);
            e[0] = 5, e[1] = (u64)l;
        }
        j = (u64)e;
    }
    u64 rw[13] = {0, j, 0, def_chain_end(), 0, 0, 0, def_shape_dot(), def_list(), 0, def_map_sa(), def_map_ia(), (u64)S("gc_ok")};
    Row r = table_add(Adv, rw);
    rt_arena_on = false;
    rt_gc();
    rt_gc();
    // Verify entire 600-deep structure survived aggressive GC!
    u64 cur = r[1];
    for (i64 i = 599; i >= 0; i--) {
        u64 *e = (u64 *)cur;
        if (i % 3 == 0) {
            if (e[0] != 6) failf("gc_stress map tag corrupt at %d", i);
            u64 *v = map_find((void *)e[1], (u64)rt_sprintf("k%d", i));
            if (!v) failf("gc_stress map key missing at %d", i);
            cur = *v;
        } else {
            if (e[0] != 5) failf("gc_stress list tag corrupt at %d", i);
            List *l = (List *)e[1];
            if (l->len != 1) failf("gc_stress list len corrupt at %d", i);
            cur = list_get(l, 0);
        }
    }
    if (cur != def_jnull()) failc("gc_stress bottom corrupt");
    // Also exercise iterative rules_inside() RuleFrame stack spill (>32 depth) under ACC_STRESS=1 GC!
    u64 ra = 0;
    {
        u64 *lf = rt_alloc(16, SCAN); lf[0] = 0, lf[1] = 99;
        ra = (u64)lf;
    }
    for (i64 i = 0; i < 60; i++) {
        u64 *pb = rt_alloc(8, SCAN); pb[0] = ra;
        u64 *pa = rt_alloc(16, SCAN); pa[0] = (u64)pb, pa[1] = 1;
        ra = (u64)pa;
    }
    rt_arena_on = arena;
    TryFrame tf;
    Str *re = rt_try_enter(&tf);
    if (!re) {
        table_before(Adv, r), r[5] = ra, table_after(Adv, r);
        rt_try_leave(&tf);
        failc("gc_stress expected 409 from 120-deep RecA rule");
    }
    if (rt_caught_status != 409 || !str_endswith(re, S(".b.a.x must be from 0 to 5")))
        failf("gc_stress unexpected deep rule err: %s", re);
    // Also exercise K_ENUM Shape.At2 copy isolation & tx_undo snapshot isolation under ACC_STRESS=1 GC!
    u64 *ad = mk_addr(S("c"), 10);
    u64 *sh = rt_alloc(24, SCAN); sh[0] = 1, sh[1] = 0, sh[2] = (u64)ad;
    table_before(Adv, r), r[7] = (u64)sh, table_after(Adv, r);
    ad[1] = 999999; // mutate local after table_after
    rt_arena_on = false;
    rt_gc();
    if (((u64 *)((u64 *)r[7])[2])[1] != 10) failc("gc_stress enum payload not isolated");
    // Direct tx_undo rollback isolation on K_ENUM mutable payload:
    tx_commit();
    table_before(Adv, r);
    ((u64 *)((u64 *)r[7])[2])[1] = 555555;
    tx_undo();
    if (((u64 *)((u64 *)r[7])[2])[1] != 10) failc("gc_stress enum payload rollback corrupted");
    acc_stress = 0;
    table_delete(Adv, r);
    tx_commit();
}

static __attribute__((noinline)) void run_main(void) {
    bool arena = rt_argc > 2 && strEq(str_c(rt_argv[2]), S("arena"));
    declare();
    if (rt_argc > 1 && strEq(str_c(rt_argv[1]), S("--gc-stress"))) {
        tables_opened();
        gc_stress_copy(false);
        gc_stress_copy(true);
        rt_out_str(S("GC_STRESS_OK\n")), flushOut(), exit_(0);
    }
    data_open(str_c(rt_argv[1]));
    answer(0, S("ready"));
    static u8 *in;
    i64 cap = 1 << 20, n = 0;
    in = rt_alloc(cap, ATOMIC);
    for (;;) {
        i64 at = 0;
        for (i64 i = 0; i < n; i++) {
            if (in[i] != '\n') continue;
            Str *line = str_new(in + at, i - at);
            at = i + 1;
            if (strEq(line, S("@close"))) data_close(), exit_(0);
            if (strEq(line, S("@compact"))) {
                RanList empty = {0, 0};
                journal_rewrite(strCat(str_c(rt_argv[1]), S("/tables.jsonl")), empty, 0);
                answer(200, S("compacted"));
                continue;
            }
            TryFrame f;
            Str *e = rt_try_enter(&f);
            if (e) {
                rt_arena_on = false;
                i64 st = rt_caught_has ? rt_caught_status : 500;
                if (!rt_caught_has) rt_err_str(rt_sprintf("POST /run: %s\n", e)), e = S("internal error");
                tx_undo();
                answer(st, e);
            } else {
                rt_arena_on = arena;
                Str *res = route(line);
                rt_arena_on = false;
                i64 no = tx_commit();
                rt_try_leave(&f);
                if (data_sync() < no) answer(500, S("internal error"));
                else answer(200, res);
            }
        }
        memmove(in, in + at, n - at), n -= at;
        if (n == cap) failc("line too long");
        i64 r = sys_read(0, in + n, cap - n);
        if (r <= 0) exit_(0);
        n += r;
    }
}

int main(int argc, char **argv, char **envp) {
    rt_gc_init(0, 0, __data_start, _end, __builtin_frame_address(0));
    rt_argc = argc, rt_argv = argv, rt_envp = envp;
    run_main();
}
