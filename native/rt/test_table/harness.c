// Runs the scripts of gen.py on table.c, as ref.zepto runs them on the Go build:  harness script.txt
// The whole runtime is linked into an ordinary program; only its start is replaced.
// before rt.h, which hides everything declared after it
int printf(const char *, ...);
int fflush(void *);
void exit(int);
extern unsigned char __data_start[], _end[];
#include "../table.h"
#include "../journal.h"
#include "../strings.h"

void rt_gc_init(u8 *, u8 *, u8 *, u8 *, void *);
void rt_gc(void);
typedef struct TryFrame { struct TryFrame *prev; u64 w[21]; } TryFrame;
__attribute__((returns_twice)) Str *rt_try_enter(TryFrame *f);
void rt_try_leave(TryFrame *f);
extern i64 rt_caught_status, rt_caught_has;
_Noreturn void failStatus(i64 status, Str *msg);
Str *read_file(Str *path);
void *map_new(Desc *kd, i64 kkind, i64 vkind);
void map_set(void *m, u64 k, u64 v);
Str *rule_range_int(i64 x, i64 haslo, i64 lo, i64 hashi, i64 hi);
Str *rule_size(i64 n, i64 lo, i64 hi, Str *what);
i64 rt_runecount(Str *s);
Str *showInt(i64 v);

#ifdef NO_JOURNAL // until journal.c is there
bool journal_open(void) { return false; }
i64 journal_last(void) { return 0; }
void journal_row(JournalLine *l, TableDecl *t, i64 id, Row r) { (void)l, (void)t, (void)id, (void)r; }
i64 journal_write(JournalLine *l) { (void)l; return 0; }
Str *journal_why(void) { return 0; }
#endif

// --- the declarations of ref.zepto, as the compiler would write them ---

static Desc *scalar(i64 kind) { Desc *d = rt_alloc(16, SCAN); d->kind = kind; return d; }
static Desc *of(i64 kind, Desc *a, Desc *b) {
    Desc *d = rt_alloc(32, SCAN);
    d->kind = kind, d->n = b ? 2 : 1, d->args[0] = a, d->args[1] = b;
    return d;
}
static Str *check_n(u64 v) { return rule_range_int((i64)v, 1, 0, 1, 9); }
static Str *check_k(u64 v) { return rule_size(rt_runecount((Str *)v), 1, 3, S("character")); }

typedef struct { const char *name; Desc *d; i64 flags; TableDecl *ref; Str *(*check)(u64); } Col;
static void table(TableDecl *t, const char *name, Col *cs, i64 n) {
    t->name = str_c(name), t->ncols = n, t->cols = rt_alloc(n * sizeof(ColumnDecl), SCAN);
    t->row = rt_alloc(16 + 8 * (1 + 4 * n), SCAN);
    t->row->kind = K_STRUCT, t->row->n = n, t->row->args[0] = (Desc *)t->name;
    for (i64 i = 0; i < n; i++) {
        t->cols[i].name = str_c(cs[i].name), t->cols[i].flags = cs[i].flags | COL_INDEX, t->cols[i].ref = cs[i].ref, t->cols[i].check = cs[i].check;
        t->row->args[1 + 2 * i] = (Desc *)t->cols[i].name, t->row->args[2 + 2 * i] = cs[i].d;
    }
}

static TableDecl *A, *B, *C;
static Desc *P;
static Desc *Int, *Text, *Float, *Ints, *OptInt, *ByText;

static void declare(void) {
    Int = scalar(K_INT), Text = scalar(K_STR), Float = scalar(K_FLOAT), Ints = of(K_LIST, Int, 0), OptInt = of(K_OPT, Int, 0), ByText = of(K_MAP, Text, Ints);
    P = rt_alloc(16 + 8 * (1 + 4 * 2), SCAN);
    P->kind = K_STRUCT, P->n = 2, P->args[0] = (Desc *)S("P"), P->args[1] = (Desc *)S("k"), P->args[2] = Text, P->args[3] = (Desc *)S("xs"), P->args[4] = Ints;
    A = rt_alloc(sizeof *A, SCAN), B = rt_alloc(sizeof *B, SCAN), C = rt_alloc(sizeof *C, SCAN);
    Col a[] = {{"id", Int, 0, 0, 0}, {"name", Text, COL_UNIQUE, 0, 0}, {"n", Int, 0, 0, check_n}, {"tags", Ints, 0, 0, 0}, {"opt", OptInt, 0, 0, 0}};
    Col b[] = {{"id", Int, 0, 0, 0}, {"a", Int, COL_CASCADE, A, 0}, {"b", OptInt, COL_CASCADE, B, 0}, {"k", Text, 0, 0, check_k}, {"f", Float, 0, 0, 0}};
    Col c[] = {{"id", Int, 0, 0, 0}, {"b", Int, 0, B, 0}, {"s", ByText, 0, 0, 0}, {"p", P, 0, 0, 0}};
    table(A, "A", a, 5), table(B, "B", b, 5), table(C, "C", c, 4);
    static i64 sets[] = {2, 1, 3};
    B->nsets = 1, B->sets = sets;
    ProgramDecl *p = rt_alloc(sizeof *p, SCAN);
    p->ntables = 3, p->tables = rt_alloc(24, SCAN), p->tables[0] = A, p->tables[1] = B, p->tables[2] = C;
    tables_init(p);
}

// --- the operations ---

typedef struct { Str *w[12]; i64 n; } Words;
static bool is(Str *s, const char *c) { i64 i = 0; for (; c[i]; i++) if (i >= s->len || s->p[i] != c[i]) return false; return i == s->len; }
static i64 num(Str *s) { i64 v = 0, neg = s->p[0] == '-'; for (i64 i = neg; i < s->len; i++) v = v * 10 + s->p[i] - '0'; return neg ? -v : v; }
static u64 flt(Str *s) {
    f64 f = is(s, "nan") ? 0.0 : is(s, "0.0") ? 0.0 : is(s, "-0.0") ? -0.0 : is(s, "1.5") ? 1.5 : 2.0;
    if (is(s, "nan")) f = __builtin_nan("");
    return float_bits(f);
}
static u64 opt(Str *s) { return is(s, "-") ? 0 : (u64)rt_box((u64)num(s)); }
static Row need(TableDecl *t, Str *id) { Row r = table_get(t, num(id)); if (!r) failc("the value is none"); return r; }
static Str *ids(List *l) { List *x = list_new(0, 8, ATOMIC); for (i64 i = 0; i < l->len; i++) list_push(x, ((Row *)l->data)[i][0]); return rt_show(Ints, (u64)x); }

static void set(TableDecl *t, Str *id, i64 col, u64 v) { Row r = need(t, id); table_before(t, r); r[col] = v; table_after(t, r); }
static List *some(Words *w, i64 from) { List *l = list_new(0, 8, ATOMIC); for (i64 i = from; i < w->n; i++) list_push(l, (u64)num(w->w[i])); return l; }

static void show_rows(Buf *b, TableDecl *t) {
    i64 pos = 0;
    buf_c(b, "[");
    for (Row r; (r = table_next(t, &pos));) {
        buf_c(b, pos > 1 ? ", (" : "(");
        for (i64 c = 0; c < t->ncols; c++) {
            if (c) buf_c(b, ", ");
            if (t->row->args[2 + 2 * c] == P) buf_str(b, rt_show(Text, *(u64 *)r[c]));
            else buf_str(b, rt_show(t->row->args[2 + 2 * c], r[c]));
        }
        buf_c(b, ")");
    }
    buf_c(b, "]");
}

static Str *op(Words *w) {
    Str *k = w->w[0], **a = w->w;
    if (is(k, "a")) { u64 r[5] = {0, (u64)a[1], (u64)num(a[2]), (u64)list_new(0, 8, ATOMIC), 0}; return showInt((i64)table_add(A, r)[0]); }
    if (is(k, "b")) { u64 r[5] = {0, (u64)num(a[1]), opt(a[2]), (u64)a[3], flt(a[4])}; return showInt((i64)table_add(B, r)[0]); }
    if (is(k, "c")) { u64 p[2] = {(u64)S(""), (u64)list_new(0, 8, ATOMIC)}, r[4] = {0, (u64)num(a[1]), (u64)map_new(Text, SCAN, SCAN), (u64)p}; return showInt((i64)table_add(C, r)[0]); }
    if (is(k, "dela")) table_delete(A, need(A, a[1]));
    else if (is(k, "delb")) table_delete(B, need(B, a[1]));
    else if (is(k, "delc")) table_delete(C, need(C, a[1]));
    else if (is(k, "name")) set(A, a[1], 1, (u64)a[2]);
    else if (is(k, "n")) set(A, a[1], 2, (u64)num(a[2]));
    else if (is(k, "tag")) { Row r = need(A, a[1]); i64 v = num(a[2]); table_before(A, r); list_push((List *)r[3], (u64)v); table_after(A, r); }
    else if (is(k, "tags")) set(A, a[1], 3, (u64)some(w, 2));
    else if (is(k, "half")) {
        Row r = need(C, a[1]);
        table_before(C, r);
        ((u64 *)r[3])[0] = (u64)rt_sprintf("%s%s", a[2], a[2]);
        failf("index out of range [%d] with length 0", num(a[3]));
    }
    else if (is(k, "share")) {
        List *xs = some(w, 2);
        Row r = need(A, a[1]);
        table_before(A, r), r[3] = (u64)xs, table_after(A, r);
        list_push(xs, 77);
        table_before(A, r), list_push((List *)r[3], 88), table_after(A, r);
        return rt_show(Ints, (u64)xs);
    }
    else if (is(k, "opt")) set(A, a[1], 4, opt(a[2]));
    else if (is(k, "move")) set(B, a[1], 1, (u64)num(a[2]));
    else if (is(k, "up")) set(B, a[1], 2, opt(a[2]));
    else if (is(k, "key")) set(B, a[1], 3, (u64)a[2]);
    else if (is(k, "put")) { Row r = need(C, a[1]); table_before(C, r); map_set((void *)r[2], (u64)a[2], (u64)some(w, 3)); table_after(C, r); }
    else if (is(k, "byname")) return ids(table_all(A, 1, (u64[]){1, (u64)a[1]}));
    else if (is(k, "byn")) { u64 q[] = {2, (u64)num(a[1])}; return rt_sprintf("%s%d", ids(table_all(A, 1, q)), table_count(A, 1, q)); }
    else if (is(k, "byopt")) return ids(table_all(A, 1, (u64[]){4, opt(a[1])}));
    else if (is(k, "bya")) return ids(table_all(B, 1, (u64[]){1, (u64)num(a[1])}));
    else if (is(k, "byak")) { u64 q[] = {1, (u64)num(a[1]), 3, (u64)a[2]}; return rt_sprintf("%s%d", ids(table_all(B, 2, q)), (i64)(table_find(B, 2, q) != 0)); }
    else if (is(k, "byf")) return ids(table_all(B, 1, (u64[]){4, flt(a[1])}));
    else if (is(k, "all")) { Buf b = {0}; show_rows(&b, A), buf_c(&b, " "), show_rows(&b, B), buf_c(&b, " "), show_rows(&b, C); return buf_done(&b); }
    return S("ok");
}

static Str *careful(Words *w) { // try { op() } catch e { ... }
    TryFrame f;
    i64 open = tables_changing();
    Str *e = rt_try_enter(&f);
    if (e) {
        table_give_up(open);
        return rt_sprintf("caught %s", e);
    }
    Str *r = op(w);
    rt_try_leave(&f);
    return r;
}

static Str *route(const u8 *p, i64 n) {
    Buf out = {0};
    bool bad = n > 0 && p[n - 1] == '!', first = true;
    while (n > 0 && p[n - 1] == '!') n--;
    for (i64 i = 0; i < n;) {
        Words w = {.n = 0};
        for (; i < n && p[i] != ';';) {
            i64 j = i;
            while (j < n && p[j] != ';' && p[j] != ' ') j++;
            if (j > i) w.w[w.n++] = str_new(p + i, j - i);
            i = j < n && p[j] == ' ' ? j + 1 : j;
        }
        i++;
        if (w.n == 0) continue;
        Str *r;
        if (is(w.w[0], "try")) {
            for (i64 k = 1; k < w.n; k++) w.w[k - 1] = w.w[k];
            w.n--;
            r = careful(&w);
        } else r = op(&w);
        if (!first) buf_c(&out, " | ");
        first = false;
        buf_str(&out, r);
    }
    if (bad) failStatus(418, buf_done(&out));
    return buf_done(&out);
}

extern bool rt_arena_on;
static bool arena_mode; // routes run in the memory of a request
static i64 wiped;
static void line(const u8 *p, i64 n) {
    static u8 *from;
    if (arena_mode) rt_arena_on = true, from = rt_alloc(8, SCAN), rt_arena_on = false;
    TryFrame f;
    Str *e = rt_try_enter(&f);
    i64 status = 200;
    if (e) {
        rt_arena_on = false;
        status = rt_caught_has ? rt_caught_status : 500;
        if (!rt_caught_has) e = S("internal error");
        tx_undo();
    } else {
        rt_arena_on = arena_mode;
        e = route(p, n);
        rt_arena_on = false;
        tx_commit();
        rt_try_leave(&f);
    }
    printf("    > %ld %.*s\n", (long)status, (int)e->len, (const char *)e->p);
    if (arena_mode) { // the memory of the request is gone after the answer
        rt_arena_on = true;
        u8 *to = rt_alloc(8, SCAN);
        rt_arena_on = false;
        // more than this may reach into another chunk, and what lies between two chunks is not ours
        if (to > from && to - from < 1 << 15) memset(from, 0xEE, to - from), wiped++;
    }
}

int main(int argc, char **argv) {
    arena_mode = argc > 2;
    rt_gc_init(0, 0, __data_start, _end, __builtin_frame_address(0));
    declare();
    Str *s = read_file(str_c(argv[1]));
    for (i64 i = 0, j, k = 0; i < s->len; i = j + 1, k++) {
        for (j = i; j < s->len && s->p[j] != '\n';) j++;
        line(s->p + i, j - i);
        if (k % 64 == 0) rt_gc(); // often, to find what the collector cannot see
    }
    if (arena_mode && wiped < 100) printf("the memory of only %ld requests was wiped\n", (long)wiped);
    fflush(0);
    exit(0);
}
