// Independent data-driven C acceptance runner for schema.c / schema_types.c.
// Usage: runner SPEC.json DATA_DIR [arena]
// Reads table/type/drop/migrate declarations and migrate ops from SPEC.json, calls
// tables_init + data_open + optional post-open mutations + data_close.
#include "rt_boot.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

i64 iQuo(i64 a, i64 b);
i64 strToInt(Str *s);
i64 roundInt(f64 f);
Str *json_write(Desc *d, u64 v, i64 indent);
u64 json_parse(Str *text, Desc *d);
Str *read_file(Str *path);
i64 map_next(void *m, i64 i, i64 n);
u64 map_key(void *m, i64 j);
u64 map_val(void *m, i64 j);

// --- Static thunk tables for defaults (64), rules (64), and migrates (32) ---

enum { MAX_DEFS = 64, MAX_RULES = 64, MAX_MIGS = 32 };

static struct { Desc *d; Str *json; } g_defs[MAX_DEFS];
static i64 g_ndefs;

static u64 run_def(i64 idx) { return json_parse(g_defs[idx].json, g_defs[idx].d); }

#define DEF_THUNK(N) static u64 def_t_##N(void) { return run_def(N); }
#define DEF_8(B) DEF_THUNK(B##0) DEF_THUNK(B##1) DEF_THUNK(B##2) DEF_THUNK(B##3) DEF_THUNK(B##4) DEF_THUNK(B##5) DEF_THUNK(B##6) DEF_THUNK(B##7)
DEF_8()
static u64 def_t_8(void) { return run_def(8); }
static u64 def_t_9(void) { return run_def(9); }
static u64 def_t_10(void) { return run_def(10); }
static u64 def_t_11(void) { return run_def(11); }
static u64 def_t_12(void) { return run_def(12); }
static u64 def_t_13(void) { return run_def(13); }
static u64 def_t_14(void) { return run_def(14); }
static u64 def_t_15(void) { return run_def(15); }
static u64 def_t_16(void) { return run_def(16); }
static u64 def_t_17(void) { return run_def(17); }
static u64 def_t_18(void) { return run_def(18); }
static u64 def_t_19(void) { return run_def(19); }
static u64 def_t_20(void) { return run_def(20); }
static u64 def_t_21(void) { return run_def(21); }
static u64 def_t_22(void) { return run_def(22); }
static u64 def_t_23(void) { return run_def(23); }
static u64 def_t_24(void) { return run_def(24); }
static u64 def_t_25(void) { return run_def(25); }
static u64 def_t_26(void) { return run_def(26); }
static u64 def_t_27(void) { return run_def(27); }
static u64 def_t_28(void) { return run_def(28); }
static u64 def_t_29(void) { return run_def(29); }
static u64 def_t_30(void) { return run_def(30); }
static u64 def_t_31(void) { return run_def(31); }

static u64 (*def_fn(i64 i))(void) {
    u64 (*fns[32])(void) = {
        def_t_0, def_t_1, def_t_2, def_t_3, def_t_4, def_t_5, def_t_6, def_t_7,
        def_t_8, def_t_9, def_t_10, def_t_11, def_t_12, def_t_13, def_t_14, def_t_15,
        def_t_16, def_t_17, def_t_18, def_t_19, def_t_20, def_t_21, def_t_22, def_t_23,
        def_t_24, def_t_25, def_t_26, def_t_27, def_t_28, def_t_29, def_t_30, def_t_31,
    };
    if (i < 0 || i >= 32) failc("too many defaults");
    return fns[i];
}

typedef struct RuleSpec {
    i64 kind; // 1=int_range, 2=str_len, 3=list_len
    i64 haslo, lo, hashi, hi;
} RuleSpec;
static RuleSpec g_rules[MAX_RULES];
static i64 g_nrules;

static Str *run_rule(i64 idx, u64 w) {
    RuleSpec *r = &g_rules[idx];
    if (r->kind == 1) return rule_range_int((i64)w, r->haslo, r->lo, r->hashi, r->hi);
    if (r->kind == 2) return rule_size(rt_runecount((Str *)w), r->lo, r->hi, S("character"));
    if (r->kind == 3) return rule_size(((List *)w)->len, r->lo, r->hi, S("item"));
    return 0;
}

#define RULE_THUNK(N) static Str *rule_t_##N(u64 w) { return run_rule(N, w); }
RULE_THUNK(0) RULE_THUNK(1) RULE_THUNK(2) RULE_THUNK(3) RULE_THUNK(4) RULE_THUNK(5) RULE_THUNK(6) RULE_THUNK(7)
RULE_THUNK(8) RULE_THUNK(9) RULE_THUNK(10) RULE_THUNK(11) RULE_THUNK(12) RULE_THUNK(13) RULE_THUNK(14) RULE_THUNK(15)

static Str *(*rule_fn(i64 i))(u64) {
    Str *(*fns[16])(u64) = {
        rule_t_0, rule_t_1, rule_t_2, rule_t_3, rule_t_4, rule_t_5, rule_t_6, rule_t_7,
        rule_t_8, rule_t_9, rule_t_10, rule_t_11, rule_t_12, rule_t_13, rule_t_14, rule_t_15,
    };
    if (i < 0 || i >= 16) failc("too many rules");
    return fns[i];
}

static ProgramDecl g_prog;
static JNode *g_mig_ops[MAX_MIGS];
static MigrateDecl *g_migs[MAX_MIGS];

static TableDecl *find_table(Str *name) {
    for (i64 i = 0; i < g_prog.ntables; i++)
        if (strEq(g_prog.tables[i]->name, name)) return g_prog.tables[i];
    failf("no table %s", name);
}

static i64 find_col(TableDecl *t, Str *name) {
    for (i64 i = 0; i < t->ncols; i++)
        if (strEq(t->cols[i].name, name)) return i;
    failf("no col %s.%s", t->name, name);
}

static Str *jstr(JNode *obj, const char *k, const char *def) {
    JNode *v = json_field(obj, str_c(k));
    return v && v->kind == '"' ? v->text : (def ? str_c(def) : 0);
}

static i64 jint(JNode *obj, const char *k, i64 def) {
    JNode *v = json_field(obj, str_c(k));
    return v && v->kind == 'i' ? json_int(v) : def;
}

static bool jbool(JNode *obj, const char *k) {
    JNode *v = json_field(obj, str_c(k));
    return v && v->kind == 'b' && v->text->len == 4;
}

static void recurse_ovf(int d) {
    if (d < 0) return;
    volatile char buf[4096];
    buf[0] = (char)d;
    if ((u64)&buf[0] < rt_stack_limit) rt_stack_overflow();
    recurse_ovf(d + 1);
    (void)buf[0];
}

static Row make_row_from_json(TableDecl *t, Str *js) {
    // Parse JSON object as row struct (with id=0 if omitted)
    Parser p = {js->p, js->len, 0, 0};
    JNode *obj = json_value(&p, S(""));
    Row fresh = rt_alloc(8 * t->ncols, SCAN);
    for (i64 c = 0; c < t->ncols; c++) {
        Desc *d = t->row->args[2 + 2 * c];
        u64 (*df)(void) = (u64 (*)(void))t->row->args[1 + 2 * t->ncols + c];
        JNode *v = json_field(obj, t->cols[c].name);
        if (c == 0) fresh[0] = v ? (u64)json_int(v) : 0;
        else if (v) fresh[c] = json_conv(v, d);
        else if (df) fresh[c] = df();
        else fresh[c] = st_empty(d);
    }
    return fresh;
}

static void exec_op(JNode *op, TableDecl *cur_tbl, Row row, u64 old) {
    Str *kind = jstr(op, "op", "");
    if (strEq(kind, S("nop"))) return;
    if (strEq(kind, S("set_json"))) {
        i64 c = find_col(cur_tbl, jstr(op, "col", ""));
        Desc *d = cur_tbl->row->args[2 + 2 * c];
        u64 v = json_parse(jstr(op, "val", "0"), d);
        table_before(cur_tbl, row);
        row[c] = v;
        table_after(cur_tbl, row);
    } else if (strEq(kind, S("set_nested_str"))) {
        // Mutate a struct field (or struct inside list[0] or map[key]) directly without json_parse rules,
        // mirroring `row.a.zip = "bad"` / `row.xs[0].zip = "bad"` / `row.m["k"].zip = "bad"` in a migrate.
        i64 c = find_col(cur_tbl, jstr(op, "col", ""));
        i64 fidx = jint(op, "field_idx", 0);
        Str *val = jstr(op, "val", "");
        Str *key = jstr(op, "map_key", 0);
        i64 lidx = jint(op, "list_idx", -1);
        table_before(cur_tbl, row);
        u64 *s = (u64 *)row[c];
        if (lidx >= 0) {
            s = (u64 *)list_get((List *)row[c], lidx);
        } else if (key) {
            void *m = (void *)row[c];
            i64 n = *(i64 *)m;
            s = 0;
            for (i64 i = 0, j; (j = map_next(m, i, n)) >= 0; i = j + 1)
                if (strEq((Str *)map_key(m, j), key)) { s = (u64 *)map_val(m, j); break; }
            if (!s) failc("map_key not found");
        }
        s[fidx] = (u64)val;
        table_after(cur_tbl, row);
    } else if (strEq(kind, S("set_id_mul"))) {
        i64 c = find_col(cur_tbl, jstr(op, "col", ""));
        i64 mul = jint(op, "mul", 1), add = jint(op, "add", 0);
        i64 v = (i64)row[0] * mul + add;
        table_before(cur_tbl, row);
        row[c] = (u64)v;
        table_after(cur_tbl, row);
    } else if (strEq(kind, S("set_id_str"))) {
        i64 c = find_col(cur_tbl, jstr(op, "col", ""));
        Str *pref = jstr(op, "prefix", "");
        Str *v = rt_sprintf("%s%d", pref, (i64)row[0]);
        table_before(cur_tbl, row);
        row[c] = (u64)v;
        table_after(cur_tbl, row);
    } else if (strEq(kind, S("set_col_arith"))) {
        i64 c = find_col(cur_tbl, jstr(op, "col", ""));
        i64 fc = find_col(cur_tbl, jstr(op, "from", ""));
        i64 mul = jint(op, "mul", 1), add = jint(op, "add", 0);
        table_before(cur_tbl, row);
        row[c] = (u64)((i64)row[fc] * mul + add);
        table_after(cur_tbl, row);
    } else if (strEq(kind, S("copy_old"))) {
        i64 c = find_col(cur_tbl, jstr(op, "col", ""));
        i64 oi = jint(op, "old_idx", 0);
        Str *conv = jstr(op, "conv", "raw");
        u64 ov = ((u64 *)old)[oi];
        u64 nv = ov;
        if (strEq(conv, S("int_to_str"))) nv = (u64)showInt((i64)ov);
        else if (strEq(conv, S("str_to_int"))) nv = (u64)strToInt((Str *)ov);
        else if (strEq(conv, S("float_mul_round"))) nv = (u64)roundInt(bits_float(ov) * (f64)jint(op, "mul", 1));
        else if (strEq(conv, S("str_prefix"))) nv = (u64)rt_sprintf("%s%s", jstr(op, "prefix", ""), (Str *)ov);
        else if (strEq(conv, S("int_mul"))) nv = (u64)((i64)ov * jint(op, "mul", 1) + jint(op, "add", 0));
        else if (strEq(conv, S("opt_int_or"))) nv = ov ? *(u64 *)ov : (u64)jint(op, "default", 0);
        else if (strEq(conv, S("opt_str_or"))) nv = ov ? ov : (u64)jstr(op, "default", "");
        else if (strEq(conv, S("json_str"))) {
            // Serialize old Json field as JSON text
            Desc *od = g_migs[jint(op, "mig_idx", 0)]->old->args[2 + 2 * oi];
            nv = (u64)json_write(od, ov, 0);
        }
        table_before(cur_tbl, row);
        row[c] = nv;
        table_after(cur_tbl, row);
    } else if (strEq(kind, S("del_if_id"))) {
        if ((i64)row[0] == jint(op, "id", -1)) table_delete(cur_tbl, row);
    } else if (strEq(kind, S("fix_ref"))) {
        i64 c = find_col(cur_tbl, jstr(op, "col", ""));
        TableDecl *ref = find_table(jstr(op, "ref", ""));
        Desc *d = cur_tbl->row->args[2 + 2 * c];
        if (d->kind == K_OPT) {
            if (row[c] && !table_get(ref, *(i64 *)row[c])) {
                table_before(cur_tbl, row);
                row[c] = 0;
                table_after(cur_tbl, row);
            }
        } else {
            if (!table_get(ref, (i64)row[c])) table_delete(cur_tbl, row);
        }
    } else if (strEq(kind, S("add_row"))) {
        TableDecl *t = find_table(jstr(op, "table", ""));
        Row fresh = make_row_from_json(t, jstr(op, "json", "{}"));
        table_add(t, fresh);
    } else if (strEq(kind, S("once_number"))) {
        TableDecl *t = find_table(jstr(op, "table", ""));
        i64 c = find_col(t, jstr(op, "col", ""));
        i64 num = jint(op, "start", 1);
        List *rows = table_list(t);
        for (i64 i = 0; i < rows->len; i++) {
            Row r = (Row)list_get(rows, i);
            table_before(t, r);
            r[c] = (u64)(num + i);
            table_after(t, r);
        }
    } else if (strEq(kind, S("once_set_all"))) {
        TableDecl *t = find_table(jstr(op, "table", ""));
        i64 c = find_col(t, jstr(op, "col", ""));
        Desc *d = t->row->args[2 + 2 * c];
        Str *val = jstr(op, "val", "0");
        List *rows = table_list(t);
        for (i64 i = 0; i < rows->len; i++) {
            Row r = (Row)list_get(rows, i);
            u64 v = json_parse(val, d);
            table_before(t, r);
            r[c] = v;
            table_after(t, r);
        }
    } else if (strEq(kind, S("once_del_id"))) {
        TableDecl *t = find_table(jstr(op, "table", ""));
        Row r = table_get(t, jint(op, "id", 0));
        if (r) table_delete(t, r);
    } else if (strEq(kind, S("once_copy"))) {
        TableDecl *from = find_table(jstr(op, "from", ""));
        TableDecl *to = find_table(jstr(op, "to", ""));
        bool del = jbool(op, "del_from");
        i64 fc = find_col(from, jstr(op, "from_col", ""));
        i64 tc = find_col(to, jstr(op, "to_col", ""));
        List *rows = table_list(from);
        for (i64 i = 0; i < rows->len; i++) {
            Row r = (Row)list_get(rows, i);
            Row fresh = make_row_from_json(to, jstr(op, "base_json", "{}"));
            fresh[tc] = r[fc];
            table_add(to, fresh);
            if (del) table_delete(from, r);
        }
    } else if (strEq(kind, S("fail"))) {
        i64 if_id = jint(op, "if_id", 0);
        if (if_id == 0 || (row && (i64)row[0] == if_id)) {
            i64 st = jint(op, "status", 0);
            Str *msg = jstr(op, "msg", "failed");
            if (st > 0) failStatus(st, msg);
            fail(msg);
        }
    } else if (strEq(kind, S("div_zero"))) {
        i64 if_id = jint(op, "if_id", 0);
        if (if_id == 0 || (row && (i64)row[0] == if_id)) (void)iQuo(1, 0);
    } else if (strEq(kind, S("overflow"))) {
        i64 if_id = jint(op, "if_id", 0);
        if (if_id == 0 || (row && (i64)row[0] == if_id)) recurse_ovf(0);
    } else {
        failf("unknown op %s", kind);
    }
}

static void run_mig(i64 idx, Row row, u64 old) {
    JNode *ops = g_mig_ops[idx];
    if (!ops) return;
    TableDecl *tbl = g_migs[idx]->table;
    for (i64 i = 0; i < ops->n; i++) exec_op(ops->list[i], tbl, row, old);
}

#define MIG_THUNK(N) static void mig_t_##N(Row r, u64 o) { run_mig(N, r, o); }
MIG_THUNK(0) MIG_THUNK(1) MIG_THUNK(2) MIG_THUNK(3) MIG_THUNK(4) MIG_THUNK(5) MIG_THUNK(6) MIG_THUNK(7)
MIG_THUNK(8) MIG_THUNK(9) MIG_THUNK(10) MIG_THUNK(11) MIG_THUNK(12) MIG_THUNK(13) MIG_THUNK(14) MIG_THUNK(15)

static void (*mig_fn(i64 i))(Row, u64) {
    void (*fns[16])(Row, u64) = {
        mig_t_0, mig_t_1, mig_t_2, mig_t_3, mig_t_4, mig_t_5, mig_t_6, mig_t_7,
        mig_t_8, mig_t_9, mig_t_10, mig_t_11, mig_t_12, mig_t_13, mig_t_14, mig_t_15,
    };
    if (i < 0 || i >= 16) failc("too many migrates");
    return fns[i];
}

static Str **str_array(JNode *arr, i64 *out_n) {
    if (!arr || arr->kind != '[' || arr->n == 0) {
        *out_n = 0;
        return 0;
    }
    Str **r = rt_alloc(8 * arr->n, SCAN);
    for (i64 i = 0; i < arr->n; i++) r[i] = arr->list[i]->text;
    *out_n = arr->n;
    return r;
}

static u64 (*reg_default(Desc *d, Str *js))(void) {
    i64 i = g_ndefs++;
    g_defs[i].d = d, g_defs[i].json = js;
    return def_fn(i);
}

static Str *(*reg_rule(JNode *rn))(u64) {
    i64 i = g_nrules++;
    Str *k = jstr(rn, "kind", "");
    RuleSpec *r = &g_rules[i];
    if (strEq(k, S("int_range"))) r->kind = 1;
    else if (strEq(k, S("str_len"))) r->kind = 2;
    else if (strEq(k, S("list_len"))) r->kind = 3;
    r->haslo = jint(rn, "haslo", 1), r->lo = jint(rn, "lo", 0);
    r->hashi = jint(rn, "hashi", 1), r->hi = jint(rn, "hi", -1);
    return rule_fn(i);
}

static void accept_main(void) {
    if (rt_argc < 3) {
        fprintf(stderr, "usage: runner SPEC.json DATA_DIR [arena]\n");
        _exit(2);
    }
    Str *spec_txt = read_file(str_c(rt_argv[1]));
    Parser p = {spec_txt->p, spec_txt->len, 0, 0};
    JNode *spec = json_value(&p, S("spec"));

    TypeEnv env = {0};
    DescCtx ctx = {&env, {{0}}, 0};
    JNode *jtypes = json_field(spec, S("types"));
    if (jtypes && jtypes->kind == '{') {
        g_prog.ntypes = jtypes->n;
        g_prog.types = rt_alloc((jtypes->n + 1) * sizeof(TypeDecl), SCAN);
        for (i64 i = 0; i < jtypes->n; i++) {
            g_prog.types[i] = (TypeDecl){jtypes->keys[i], jtypes->list[i]->text};
            env_add(&env, jtypes->keys[i], jtypes->list[i]->text);
        }
    }

    // Struct field defaults/rules (optional: {"TypeName": {"field": {"def": "...", "rule": {...}}}})
    JNode *jtype_meta = json_field(spec, S("type_meta"));

    // Tables
    JNode *jtables = json_field(spec, S("tables"));
    if (jtables && jtables->kind == '[') {
        g_prog.ntables = jtables->n;
        g_prog.tables = rt_alloc((jtables->n + 1) * 8, SCAN);
        for (i64 i = 0; i < jtables->n; i++) {
            JNode *jt = jtables->list[i];
            TableDecl *t = rt_alloc(sizeof(TableDecl), SCAN);
            t->name = jstr(jt, "name", "");
            t->was = jstr(jt, "was", 0);
            if (t->was && t->was->len == 0) t->was = 0;
            t->at = jstr(jt, "at", "main.zepto:1");
            JNode *jcols = json_field(jt, S("cols"));
            t->ncols = jcols->n;
            t->cols = rt_alloc((t->ncols + 1) * sizeof(ColumnDecl), SCAN);
            t->row = ac_desc_new(K_STRUCT, t->ncols, 1 + 4 * t->ncols);
            t->row->args[0] = (Desc *)t->name;
            for (i64 c = 0; c < t->ncols; c++) {
                JNode *jc = jcols->list[c];
                ColumnDecl *cd = &t->cols[c];
                cd->name = jstr(jc, "name", "");
                cd->type = jstr(jc, "type", "int");
                cd->was = jstr(jc, "was", 0);
                if (cd->was && cd->was->len == 0) cd->was = 0;
                cd->at = jstr(jc, "at", 0);
                if (!cd->at) cd->at = t->at;
                if (jbool(jc, "def")) cd->flags |= COL_DEFAULT;
                if (jbool(jc, "unique")) cd->flags |= COL_UNIQUE;
                if (jbool(jc, "cascade")) cd->flags |= COL_CASCADE;
                Desc *cdesc = ac_desc_of(&ctx, read_type(cd->type));
                t->row->args[1 + 2 * c] = (Desc *)cd->name;
                t->row->args[2 + 2 * c] = cdesc;
                Str *def_js = jstr(jc, "def_json", 0);
                if (def_js) t->row->args[1 + 2 * t->ncols + c] = (Desc *)(u64)reg_default(cdesc, def_js);
                JNode *rn = json_field(jc, S("rule"));
                if (rn && rn->kind == '{') cd->check = reg_rule(rn);
            }
            // Composite unique sets: [[col_idx, ...], ...] or [["col_name", ...], ...]
            JNode *jsets = json_field(jt, S("uniques"));
            if (jsets && jsets->kind == '[' && jsets->n > 0) {
                i64 total = 0;
                for (i64 k = 0; k < jsets->n; k++) total += 1 + jsets->list[k]->n;
                t->nsets = jsets->n;
                t->sets = rt_alloc(total * 8, ATOMIC);
                i64 pos = 0;
                for (i64 k = 0; k < jsets->n; k++) {
                    JNode *s = jsets->list[k];
                    t->sets[pos++] = s->n;
                    for (i64 j = 0; j < s->n; j++) {
                        t->sets[pos++] = s->list[j]->kind == '"' ? find_col(t, s->list[j]->text) : json_int(s->list[j]);
                    }
                }
            }
            g_prog.tables[i] = t;
        }
        // Resolve column refs in second pass
        for (i64 i = 0; i < jtables->n; i++) {
            JNode *jcols = json_field(jtables->list[i], S("cols"));
            for (i64 c = 0; c < jcols->n; c++) {
                Str *ref = jstr(jcols->list[c], "ref", 0);
                if (ref && ref->len > 0) g_prog.tables[i]->cols[c].ref = find_table(ref);
            }
        }
    }

    // Apply struct type_meta defaults & rules to cached named Descs
    if (jtype_meta && jtype_meta->kind == '{') {
        for (i64 i = 0; i < jtype_meta->n; i++) {
            Str *tname = jtype_meta->keys[i];
            Desc *sd = ac_named_desc(&ctx, tname);
            JNode *fmap = jtype_meta->list[i];
            for (i64 f = 0; f < sd->n; f++) {
                Str *fname = (Str *)sd->args[1 + 2 * f];
                JNode *fm = json_field(fmap, fname);
                if (!fm || fm->kind != '{') continue;
                Str *djs = jstr(fm, "def_json", 0);
                if (djs) sd->args[1 + 2 * sd->n + f] = (Desc *)(u64)reg_default(sd->args[2 + 2 * f], djs);
                JNode *rn = json_field(fm, S("rule"));
                if (rn && rn->kind == '{') sd->args[1 + 3 * sd->n + f] = (Desc *)(u64)reg_rule(rn);
            }
        }
    }

    // Drops
    JNode *jdrops = json_field(spec, S("drops"));
    if (jdrops && jdrops->kind == '[' && jdrops->n > 0) {
        g_prog.ndrops = jdrops->n;
        g_prog.drops = rt_alloc(jdrops->n * sizeof(DropDecl), SCAN);
        for (i64 i = 0; i < jdrops->n; i++) {
            JNode *jd = jdrops->list[i];
            Str *col = jstr(jd, "col", 0);
            if (col && col->len == 0) col = 0;
            g_prog.drops[i] = (DropDecl){jstr(jd, "table", ""), col, jstr(jd, "at", "main.zepto:1")};
        }
    }

    // Migrates
    JNode *jmigs = json_field(spec, S("migrates"));
    if (jmigs && jmigs->kind == '[' && jmigs->n > 0) {
        g_prog.nmigrates = jmigs->n;
        g_prog.migrates = rt_alloc(jmigs->n * 8, SCAN);
        for (i64 i = 0; i < jmigs->n; i++) {
            JNode *jm = jmigs->list[i];
            MigrateDecl *m = rt_alloc(sizeof(MigrateDecl), SCAN);
            m->name = jstr(jm, "name", "");
            Str *tname = jstr(jm, "table", 0);
            if (tname && tname->len > 0) m->table = find_table(tname);
            m->hash = jstr(jm, "hash", "0000000000000000");
            m->at = jstr(jm, "at", "main.zepto:1");
            m->sets = str_array(json_field(jm, S("sets")), &m->nsets);
            m->names = str_array(json_field(jm, S("names")), &m->nnames);
            m->changes = str_array(json_field(jm, S("changes")), &m->nchanges);

            Str *old_name = jstr(jm, "old", 0);
            if (old_name && old_name->len > 0) {
                JNode *joc = json_field(jm, S("old_cols"));
                i64 noc = joc ? joc->n : 0;
                m->noldcols = noc;
                m->oldcols = rt_alloc((noc + 1) * sizeof(ColumnDecl), SCAN);
                Desc *od = ac_desc_new(K_STRUCT, noc, 1 + 4 * noc);
                od->args[0] = (Desc *)old_name;
                for (i64 k = 0; k < noc; k++) {
                    JNode *jc = joc->list[k];
                    ColumnDecl *cd = &m->oldcols[k];
                    cd->name = jstr(jc, "name", "");
                    cd->type = jstr(jc, "type", "int");
                    cd->at = jstr(jc, "at", 0);
                    if (!cd->at) cd->at = m->at;
                    if (jbool(jc, "def")) cd->flags |= COL_DEFAULT;
                    Desc *cdesc = ac_desc_of(&ctx, read_type(cd->type));
                    od->args[1 + 2 * k] = (Desc *)cd->name;
                    od->args[2 + 2 * k] = cdesc;
                    Str *def_js = jstr(jc, "def_json", 0);
                    if (def_js) od->args[1 + 2 * noc + k] = (Desc *)(u64)reg_default(cdesc, def_js);
                    JNode *rn = json_field(jc, S("rule"));
                    if (rn && rn->kind == '{') od->args[1 + 3 * noc + k] = (Desc *)(u64)reg_rule(rn);
                }
                m->old = od;
            }
            m->run = mig_fn(i);
            g_mig_ops[i] = json_field(jm, S("ops"));
            g_migs[i] = m;
            g_prog.migrates[i] = m;
        }
    }

    g_prog.serves = 1;
    tables_init(&g_prog);
    bool arena = rt_argc > 3 && strcmp(rt_argv[3], "arena") == 0;
    if (arena) rt_arena_on = true;
    data_open(str_c(rt_argv[2]));

    // Optional post-open mutations (committed to disk via tx_commit + data_sync)
    JNode *after = json_field(spec, S("after"));
    if (after && after->kind == '[') {
        for (i64 i = 0; i < after->n; i++) {
            JNode *a = after->list[i];
            Str *op = jstr(a, "op", "");
            TableDecl *t = find_table(jstr(a, "table", ""));
            if (strEq(op, S("add"))) {
                table_add(t, make_row_from_json(t, jstr(a, "json", "{}")));
            } else if (strEq(op, S("delete"))) {
                Row r = table_get(t, jint(a, "id", 0));
                if (r) table_delete(t, r);
            } else if (strEq(op, S("set"))) {
                Row r = table_get(t, jint(a, "id", 0));
                i64 c = find_col(t, jstr(a, "col", ""));
                u64 v = json_parse(jstr(a, "val", "0"), t->row->args[2 + 2 * c]);
                table_before(t, r);
                r[c] = v;
                table_after(t, r);
            }
            tx_commit();
            data_sync();
        }
    }

    // Dump all live rows as deterministic JSON to stdout for comparison
    Buf out = {0};
    buf_c(&out, "{");
    for (i64 i = 0; i < g_prog.ntables; i++) {
        TableDecl *t = g_prog.tables[i];
        if (i > 0) buf_c(&out, ", ");
        json_add_str(&out, t->name), buf_c(&out, ": {\"last\": "), buf_str(&out, showInt(table_last(t))), buf_c(&out, ", \"rows\": [");
        i64 pos = 0, first = 1;
        for (Row r; (r = table_next(t, &pos));) {
            if (!first) buf_c(&out, ", ");
            first = 0;
            json_add(&out, t->row, (u64)r, true);
        }
        buf_c(&out, "]}");
    }
    buf_c(&out, "}\n");
    Str *res = buf_done(&out);
    fwrite(res->p, 1, (size_t)res->len, stdout);
    fflush(stdout);
    data_close();
    exit_(0);
}
