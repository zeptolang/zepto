// Changing stored data to fit a program with other tables.
//
// data_open calls schema_change when the stored rows may not be what the program declares. The file is read to learn
// which rows are alive; the plan says for every column where its values come from, and for every stored value where it
// goes or that the author has to say so; the rows are read into the tables; the migrates run; a new file takes the place
// of the old one, which is kept. Whatever is wrong ends the program before the old file was touched.
#include "schema.h"
#include "files.h"
#include "strings.h"

struct TryFrame;
typedef struct TryFrame {
    struct TryFrame *prev;
    u64 w[21];
} TryFrame;
__attribute__((returns_twice)) Str *rt_try_enter(TryFrame *f);
void rt_try_leave(TryFrame *f);
extern TryFrame *rt_route_frame;
extern Str *rt_route_trace;
extern u64 *rt_trace_stop;
extern i64 rt_fail_status, rt_caught_status, rt_fail_has, rt_caught_has;
void rt_err_str(Str *s);

static _Noreturn void rethrow(Str *e) {
    if (rt_caught_has) rt_fail_status = rt_caught_status, rt_fail_has = 1;
    fail(e);
}
i64 strEq(Str *a, Str *b);
i64 now_(void);
List *list_dir(Str *path);
void sortList(List *l, Desc *d, i64 rev);

// --- where the rows stand ---

typedef struct Place {
    i64 off, len; // off is 0 if the id was never seen, and GONE if its row was deleted
} Place;
enum { GONE = -1 };

typedef struct Sparse {
    i64 id;
    Place at;
} Sparse;

// A place for every id: in an array while the ids are dense, as they are unless somebody edited the file.
typedef struct Places {
    Place *dense;
    i64 ndense;
    Sparse *sparse; // open addressing
    i64 nsparse, size;
} Places;

static Sparse *sparse_slot(Sparse *s, i64 size, i64 id) {
    u64 h = (u64)id * 0x9E3779B97F4A7C15;
    for (i64 i = (i64)(h >> 32) & (size - 1);; i = (i + 1) & (size - 1))
        if (s[i].at.off == 0 || s[i].id == id) return &s[i];
}

static Place place_get(Places *p, i64 id) {
    if (id >= 0 && id < p->ndense) return p->dense[id];
    return p->size ? sparse_slot(p->sparse, p->size, id)->at : (Place){0, 0};
}

static void sparse_rebuild(Places *p, i64 size) { // without the ids that the array holds now
    Sparse *old = p->sparse, *s = rt_alloc(size * (i64)sizeof(Sparse), ATOMIC);
    i64 n = p->size;
    p->sparse = s, p->size = size, p->nsparse = 0;
    for (i64 i = 0; i < n; i++) {
        if (old[i].at.off == 0) continue;
        if (old[i].id >= 0 && old[i].id < p->ndense) p->dense[old[i].id] = old[i].at;
        else *sparse_slot(s, size, old[i].id) = old[i], p->nsparse++;
    }
}

static void place_set(Places *p, i64 id, Place at) {
    if (id >= p->ndense && id <= 2 * p->ndense + (1 << 16)) {
        i64 n = 2 * p->ndense > id ? 2 * p->ndense : id + 1;
        Place *d = rt_alloc(n * (i64)sizeof(Place), ATOMIC);
        if (p->ndense) memcpy(d, p->dense, p->ndense * sizeof(Place));
        p->dense = d, p->ndense = n;
        if (p->size) sparse_rebuild(p, p->size);
    }
    if (id >= 0 && id < p->ndense) {
        p->dense[id] = at;
        return;
    }
    if (2 * (p->nsparse + 1) > p->size) sparse_rebuild(p, p->size ? 2 * p->size : 64);
    Sparse *s = sparse_slot(p->sparse, p->size, id);
    if (s->at.off == 0) p->nsparse++;
    *s = (Sparse){id, at};
}

static List *live_ids(Places *p) { // in ascending order
    List *l = list_new(0, 8, ATOMIC), *far = list_new(0, 8, ATOMIC);
    static const Desc number = {K_INT, 0};
    for (i64 i = 0; i < p->size; i++)
        if (p->sparse[i].at.off > 0) list_push(far, (u64)p->sparse[i].id);
    sortList(far, (Desc *)&number, 0);
    i64 i = 0;
    for (; i < far->len && (i64)list_get(far, i) < 0; i++) list_push(l, list_get(far, i));
    for (i64 id = 0; id < p->ndense; id++)
        if (p->dense[id].off > 0) list_push(l, (u64)id);
    for (; i < far->len; i++) list_push(l, list_get(far, i));
    return l;
}

// --- the stored tables ---

typedef struct Col {
    Str *name, *type;
    SType *t;
    bool unique;
    i64 have;     // rows that have a value: all of them, except in files of Zepto 0.1
    SType *guess; // while a file of Zepto 0.1 is looked through
    ColumnDecl *to; // the column of the program with this name, and its type
    SType *want;
    i64 misfits;  // values that do not read as that
} Col;

typedef struct Plan Plan;

typedef struct From { // a stored table
    Str *name;
    i64 ncols, cap;
    Col **cols;
    i64 rows; // that are alive at the end of the file
    i64 max;  // the highest id that was ever used
    Places at;
    TableDecl *to; // the table of the program that gets the rows
    Plan *plan;
} From;

typedef struct Job { // one change of the tables
    SchemaChange *c;
    ProgramDecl *p;
    TypeEnv *stored, env; // the named types of the file and of the program
    i64 nfrom, cap;
    From **from;
    Buf problems; // what the author has to answer before the program may start
    Buf notes;    // what the author should know about a start that went well
} Job;

static void *grown(void *p, i64 n, i64 *cap) { // room for one more word
    if (n < *cap) return p;
    *cap = *cap ? *cap * 2 : 8;
    void *b = rt_alloc(*cap * 8, SCAN);
    if (n) memcpy(b, p, n * 8);
    return b;
}

static Col *col_new(From *f, Str *name, Str *type) {
    Col *c = rt_alloc(sizeof(Col), SCAN);
    c->name = name, c->type = type;
    f->cols = grown(f->cols, f->ncols, &f->cap);
    f->cols[f->ncols++] = c;
    return c;
}

static From *from_new(Job *j, Str *name) {
    From *f = rt_alloc(sizeof(From), SCAN);
    f->name = name;
    j->from = grown(j->from, j->nfrom, &j->cap);
    j->from[j->nfrom++] = f;
    return f;
}

static From *from_named(Job *j, Str *name) {
    for (i64 i = 0; i < j->nfrom; i++)
        if (strEq(j->from[i]->name, name)) return j->from[i];
    return 0;
}

static Col *col_named(From *f, Str *name) {
    for (i64 i = 0; i < f->ncols; i++)
        if (strEq(f->cols[i]->name, name)) return f->cols[i];
    return 0;
}

static bool same(Str *a, Str *b) { return a && b && strEq(a, b); }

// The table of the program that holds the rows stored under a name.
static TableDecl *table_for(ProgramDecl *p, Str *stored) {
    for (i64 i = 0; i < p->ntables; i++)
        if (strEq(p->tables[i]->name, stored)) return p->tables[i];
    for (i64 i = 0; i < p->ntables; i++)
        if (same(p->tables[i]->was, stored)) return p->tables[i];
    return 0;
}

// The column that holds the values stored under a name.
static ColumnDecl *column_for(TableDecl *d, Str *stored) {
    for (i64 i = 0; i < d->ncols; i++)
        if (strEq(d->cols[i].name, stored)) return &d->cols[i];
    for (i64 i = 0; i < d->ncols; i++)
        if (same(d->cols[i].was, stored)) return &d->cols[i];
    return 0;
}

// The column of the program that gets the values stored under a name. In `old: int? was number, number: str = ""` it is
// `old`, until the stored table has a column `old` itself.
static ColumnDecl *column_gets(TableDecl *d, From *f, Str *stored) {
    for (i64 i = 0; i < d->ncols; i++)
        if (same(d->cols[i].was, stored) && !col_named(f, d->cols[i].name)) return &d->cols[i];
    return column_for(d, stored);
}

// --- reading the file ---

static void scan_line(void *with, i64 line, JournalRec *recs, i64 n) { // which rows are alive, and where they stand
    (void)line;
    Job *j = with;
    for (i64 i = 0; i < n; i++) {
        JournalRec *r = &recs[i];
        From *f = from_named(j, r->table);
        if (!f) f = from_new(j, r->table); // only in files without a header
        bool was = place_get(&f->at, r->id).off > 0;
        place_set(&f->at, r->id, r->row ? (Place){r->off, r->n} : (Place){GONE, 0});
        f->rows += (r->row != 0) - was;
        if (r->id > f->max) f->max = r->id;
    }
}

static void look_line(void *with, i64 line, JournalRec *recs, i64 n) { // what the columns are, in a file of Zepto 0.1
    (void)line;
    Job *j = with;
    for (i64 i = 0; i < n; i++) {
        JNode *row = recs[i].row;
        From *f = from_named(j, recs[i].table);
        if (!row || place_get(&f->at, recs[i].id).off != recs[i].off) continue;
        for (i64 k = 0; k < row->n; k++) {
            Str *name = row->keys[k];
            JNode *v = row->list[k];
            if (json_field(row, name) != v) continue; // the same key twice: the last one counts
            Col *c = col_named(f, name);
            if (!c) {
                TableDecl *d = table_for(j->p, f->name);
                c = col_new(f, name, 0), c->guess = st_unseen(), c->to = d ? column_for(d, name) : 0;
                if (c->to) c->want = read_type(c->to->type);
            }
            c->have++;
            if (c == f->cols[0]) continue; // the id
            c->guess = st_unify(c->guess, st_infer(v));
            if (c->want && !st_fits(v, c->want, &j->env)) c->misfits++;
        }
    }
}

static void read_stored(Job *j) {
    StoredSchema *s = j->c->stored;
    i64 whole;
    for (i64 i = 0; i < s->ntables; i++) {
        From *f = from_new(j, s->tables[i].name);
        for (i64 k = 0; k < s->tables[i].ncols; k++) {
            StoredCol *c = &s->tables[i].cols[k];
            col_new(f, c->name, c->type)->unique = c->unique;
        }
    }
    Str *e = journal_read(j->c->path, -1, scan_line, j, &whole);
    if (e) journal_refuse_damaged(j->c->path, j->c->dir, e);
    if (s->version == 0) {
        j->stored = &j->env;
        for (i64 i = 0; i < j->nfrom; i++) col_new(j->from[i], S("id"), S("int"));
        e = journal_read(j->c->path, -1, look_line, j, &whole);
        if (e) journal_refuse_damaged(j->c->path, j->c->dir, e);
    }
    for (i64 i = 0; i < j->nfrom; i++) {
        From *f = j->from[i];
        for (i64 k = 0; k < f->ncols; k++) {
            Col *c = f->cols[k];
            if (s->version != 0) c->have = f->rows; // a file with a header holds whole rows only
            if (!c->type) c->type = c->to && c->misfits == 0 ? c->to->type : st_text(st_known(c->guess));
            c->t = read_type(c->type);
        }
    }
}

// --- the plan: what happens to the stored rows ---

typedef struct ColPlan {
    ColumnDecl *to;
    SType *t;
    Col *from;  // the stored column whose values it takes, or 0
    bool wider; // it gets a wider type, in which a number could change
    bool empty; // it has no default: until a migrate assigns it, a row without a value holds an empty one
    Str *at;    // ".name", for messages about a value
} ColPlan;

struct Plan { // for the rows of one stored table
    ColPlan *cols;
    bool changed; // stored rows change or go
    i64 nmigrates;
    MigrateDecl **migrates; // that run for every stored row, in the order of the source
    Buf diffs;              // how the stored table differs from the declared one, if it has rows
};

static bool has(Str **list, i64 n, Str *s) {
    for (i64 i = 0; i < n; i++)
        if (strEq(list[i], s)) return true;
    return false;
}

static bool works_on(MigrateDecl *m, TableDecl *d) { return m->table ? m->table == d : has(m->names, m->nnames, d->name); }

static bool assigns(MigrateDecl *m, TableDecl *d, Str *col, bool every) { // on every way through it, or only on some
    Str *to = m->table ? col : rt_sprintf("%s.%s", d->name, col); // "Task.title" if it runs one time
    return has(m->sets, m->nsets, every ? to : strCat(S("?"), to));
}

static bool is_pending(SchemaChange *c, MigrateDecl *m) {
    for (i64 i = 0; i < c->npending; i++)
        if (c->pending[i] == m) return true;
    return false;
}

static bool dropped(ProgramDecl *p, Str *table, Str *col) {
    for (i64 i = 0; i < p->ndrops; i++) {
        DropDecl *d = &p->drops[i];
        if (strEq(d->table, table) && (col ? same(d->col, col) : !d->col)) return true;
    }
    return false;
}

static Str *quoted(Str *s) {
    Buf b = {0};
    json_add_str(&b, s);
    return buf_done(&b);
}

static Str *count_of(i64 n, const char *one, const char *many) { return rt_sprintf("%d %c", n, n == 1 ? one : many); }
static Str *rows_of(i64 n, Str *table) { return rt_sprintf("%s of `%s`", count_of(n, "stored row", "stored rows"), table); }
static const char *have(i64 n) { return n == 1 ? "has" : "have"; }

#define PROBLEM(...) (buf_str(&j->problems, rt_sprintf("%s: ", j->c->path)), buf_str(&j->problems, rt_sprintf(__VA_ARGS__)))

static void diff(From *f, Str *text) {
    if (f->rows == 0) return;
    if (f->plan->diffs.n) buf_c(&f->plan->diffs, ", ");
    buf_str(&f->plan->diffs, text);
}

// The declaration of a column with a default added, as a suggestion.
static Str *with_default(ColumnDecl *c) {
    const char *v = 0;
    switch (read_type(c->type)->k) {
    case 'i': case 'g': v = "0"; break;
    case 'f': v = "0.0"; break;
    case 'b': v = "false"; break;
    case 's': v = "\"\""; break;
    case '[': v = "[]"; break;
    case 'S': case '{': v = "{}"; break;
    }
    if (!v) return rt_sprintf("%s: %s?       (or a default of your choice)", c->name, c->type);
    return rt_sprintf("%s: %s = %c", c->name, c->type, v);
}

// What is the same for all messages about one table.
typedef struct Mine {
    i64 n;
    MigrateDecl **ms; // the migrates of the table that will run now
    Str *list;        // their names and places
    Str *hint;        // about one that has run, if none will
} Mine;

static Mine migrates_for(Job *j, TableDecl *d) {
    Mine mine = {0, rt_alloc(8 * (j->p->nmigrates + 1), SCAN), 0, S("")};
    MigrateDecl *stale = 0;
    Buf list = {0};
    for (i64 i = 0; i < j->p->nmigrates; i++) {
        MigrateDecl *m = j->p->migrates[i];
        if (!works_on(m, d)) continue;
        if (!is_pending(j->c, m)) {
            stale = m;
            continue;
        }
        if (mine.n) buf_c(&list, ", ");
        buf_str(&list, rt_sprintf("%s (%s)", quoted(m->name), m->at));
        mine.ms[mine.n++] = m;
    }
    mine.list = buf_done(&list);
    if (stale && mine.n == 0)
        mine.hint = rt_sprintf("    the migrate %s (%s) has run on this data and will not run again: write a new one, with another name\n", quoted(stale->name), stale->at);
    return mine;
}

static MigrateDecl *any_assigns(Mine *mine, TableDecl *d, Str *col, bool every) { // or 0
    for (i64 i = 0; i < mine->n; i++)
        if (assigns(mine->ms[i], d, col, every)) return mine->ms[i];
    return 0;
}

static bool any_reads(Mine *mine, Str *col) {
    for (i64 i = 0; i < mine->n; i++)
        for (i64 k = 0; k < mine->ms[i]->noldcols; k++)
            if (strEq(mine->ms[i]->oldcols[k].name, col)) return true;
    return false;
}

static bool fit(Job *j, SType *stored, SType *to) { return st_carries(stored, to, j->stored, &j->env); }

// Which table of the program gets the rows of which stored one. Returns how many tables of the program have no stored
// rows, and the first of them. Nothing else is worth saying if two tables would become one.
static i64 claim_tables(Job *j, TableDecl **fresh) {
    i64 nfresh = 0;
    for (i64 i = 0; i < j->p->ntables; i++) {
        TableDecl *d = j->p->tables[i];
        From *a = from_named(j, d->name), *b = d->was ? from_named(j, d->was) : 0;
        if (a && b && a->rows > 0 && b->rows > 0) {
            PROBLEM("there are %s and %s, so `table %s was %s` cannot move one onto the other (%s).\n"
                    "    if the rows of `%s` may be deleted, write `drop %s` in place of `was %s`\n",
                    rows_of(a->rows, a->name), rows_of(b->rows, b->name), d->name, d->was, d->at, b->name, b->name, b->name);
            a->to = b->to = d;
        } else if (b && (!a || a->rows == 0)) b->to = d;
        else if (a) a->to = d;
        if ((!a || a->rows == 0) && (!b || b->rows == 0) && nfresh++ == 0) *fresh = d;
    }
    return nfresh;
}

static void plan_gone(Job *j, From *f, TableDecl *instead) { // a table that the program does not have
    f->plan->changed = f->rows > 0;
    if (f->rows == 0 || dropped(j->p, f->name, 0)) return;
    Str *offer = instead ? rt_sprintf("table %s was %s { ... }       (%s)", instead->name, f->name, instead->at)
                         : rt_sprintf("table NEW_NAME was %s { ... }", f->name);
    PROBLEM("there %c %s, a table that the program no longer has.\n"
            "    if it was renamed, write:        %s\n    if the rows may be deleted:      drop %s\n",
            f->rows == 1 ? "is" : "are", rows_of(f->rows, f->name), offer, f->name);
}

// Where each column of the program gets its values from. taken: stored columns that are carried over; unfilled: columns
// of the program that a stored row has no value for.
static void plan_columns(Job *j, From *f, Mine *mine, bool *taken, bool *unfilled) {
    TableDecl *d = f->to;
    Plan *p = f->plan;
    bool same_table = strEq(f->name, d->name) && f->ncols == d->ncols;
    if (!strEq(f->name, d->name)) diff(f, rt_sprintf("%s -> %s", f->name, d->name));
    for (i64 i = 0; i < d->ncols; i++) {
        ColumnDecl *to = &d->cols[i];
        ColPlan *cp = &p->cols[i];
        bool def = (to->flags & COL_DEFAULT) != 0, unique = (to->flags & COL_UNIQUE) != 0;
        cp->to = to, cp->t = read_type(to->type), cp->at = rt_sprintf(".%s", to->name);
        Col *from = col_named(f, to->name);
        if (from && column_gets(d, f, to->name) != to) from = 0; // a new column under the name of one that is renamed now
        if (!from && to->was) from = col_named(f, to->was);
        if (!from || !fit(j, from->t, cp->t)) {
            same_table = false;
            diff(f, rt_sprintf("new %s", to->name));
            cp->empty = unfilled[i] = !def;
            continue;
        }
        cp->from = from;
        table_may_double(d, i, from->unique || j->c->stored->version == 0);
        for (i64 k = 0; k < f->ncols; k++) taken[k] = taken[k] || f->cols[k] == from;
        // The same name may stand for another struct or enum now, at any depth: wherever a type has a name, the stored
        // values are looked through for an int that becomes a float.
        cp->wider = !strEq(from->type, to->type) || st_named(from->t);
        same_table = same_table && strEq(from->name, to->name) && strEq(from->type, to->type);
        if (!strEq(from->name, to->name)) diff(f, rt_sprintf("%s -> %s", from->name, to->name));
        else if (!strEq(from->type, to->type)) diff(f, rt_sprintf("%s: %s -> %s", to->name, from->type, to->type));
        else if (from->unique != unique) diff(f, rt_sprintf("%s: unique", to->name));
        if (from->unique && !unique && f->rows > 0) {
            buf_str(&j->notes, rt_sprintf("%s: `%s.%s` is no longer `unique` (%s)\n", j->c->path, d->name, to->name, to->at));
            same_table = false;
        }
        if (from->have < f->rows && !def && i > 0) { // a file of Zepto 0.1: some rows lack it
            cp->empty = true;
            if (!any_assigns(mine, d, to->name, true) && !any_assigns(mine, d, to->name, false)) // it may ask which rows lack it
                PROBLEM("%d of %s have no value for the column `%s` (%s).\n    give it a default:               %s\n"
                        "    or compute it for every row:     migrate \"fill %s\" (row: %s) { row.%s = ... }\n%s",
                        f->rows - from->have, rows_of(f->rows, f->name), to->name, to->at, with_default(to), to->name, d->name, to->name, mine->hint);
        }
    }
    p->changed = f->rows > 0 && (!same_table || mine->n > 0);
}

static Str *move_lines(TableDecl *d, Col *c) {
    return rt_sprintf("        struct Old%s { %s: %s }\n        migrate \"move %s\" (row: %s, old: Old%s) { ... old.%s ... }\n",
                      d->name, c->name, c->type, c->name, d->name, d->name, c->name);
}

// A stored column that the program no longer has.
static void plan_lost(Job *j, From *f, Col *c, Mine *mine, bool *offered) {
    TableDecl *d = f->to;
    i64 n = 0, one = 0; // new columns that could be this one
    for (i64 i = 0; i < d->ncols; i++)
        if (!d->cols[i].was && !col_named(f, d->cols[i].name) && fit(j, c->t, f->plan->cols[i].t) && n++ == 0) one = i;
    // A renamed column has the type it had; anything else that still needs the values is a migrate.
    Str *offer = rt_sprintf("    if the values are needed, write:\n%s", move_lines(d, c));
    if (n == 1) {
        ColumnDecl *to = &d->cols[one];
        offered[one] = true;
        offer = rt_sprintf("    if it was renamed, write:        %s: %s%c was %s       (%s, in table %s)\n", to->name, to->type,
                           c->unique ? " unique" : "", c->name, to->at, d->name); // the line to write keeps what the column was
    } else if (n > 1)
        offer = rt_sprintf("    if it was renamed, write `was %s` after the type of the column that it is now\n%s", c->name, offer);
    PROBLEM("%s %c a column `%s` that the program no longer has.\n%s"
            "    if the values may be deleted:    drop %s.%s\n%s", rows_of(c->have, f->name), have(c->have), c->name, offer, d->name, c->name, mine->hint);
}

// The stored columns: every value is carried, or the author let it go.
static void plan_values(Job *j, From *f, Mine *mine, bool *taken, bool *offered) {
    TableDecl *d = f->to;
    for (i64 k = 0; k < f->ncols; k++) {
        Col *c = f->cols[k];
        if (taken[k]) continue;
        ColumnDecl *to = column_gets(d, f, c->name);
        if (!to) diff(f, rt_sprintf("no %s", c->name));
        if (any_reads(mine, c->name) || (!to && dropped(j->p, d->name, c->name))) continue; // whether its type fits is checked below
        if (!to) {
            plan_lost(j, f, c, mine, offered);
        } else if (!strEq(to->name, c->name) && col_named(f, to->name)) { // `was` points at a column whose place is taken
            PROBLEM("%s %c both `%s` and `%s`, so `%s: %s was %s` cannot move one onto the other (%s).\n"
                    "    if the values of `%s` are needed, write:\n%s"
                    "    if they may be deleted:          drop %s.%s       (in place of `was %s`)\n%s",
                    rows_of(c->have, f->name), have(c->have), to->name, c->name, to->name, to->type, c->name, to->at,
                    c->name, move_lines(d, c), d->name, c->name, c->name, mine->hint);
        } else {
            offered[to - d->cols] = true;
            PROBLEM("%s %c `%s` as %s, but the program declares it as %s (%s).\n    to convert the values, write:\n"
                    "        struct Old%s { %s: %s }\n        migrate \"convert %s\" (row: %s, old: Old%s) { row.%s = ... }\n",
                    rows_of(c->have, f->name), have(c->have), c->name, st_spell(c->type, j->stored), st_spell(to->type, &j->env), to->at,
                    d->name, c->name, c->type, c->name, d->name, d->name, to->name);
            if (mine->n > 0)
                buf_str(&j->problems, rt_sprintf("    no migrate that runs now reads `%s` from the stored row (assigning `row.%s` does not say where the stored values go): %s\n",
                                                 c->name, to->name, mine->list));
            buf_str(&j->problems, mine->hint);
        }
    }
}

// New columns that nothing is said about yet.
static void plan_unfilled(Job *j, From *f, Mine *mine, bool *unfilled, bool *offered) {
    TableDecl *d = f->to;
    for (i64 i = 0; i < d->ncols; i++) {
        ColumnDecl *to = &d->cols[i];
        if (!unfilled[i] || offered[i] || any_assigns(mine, d, to->name, true)) continue;
        // Said already: the stored column it was has another type, or its place is taken. Not if a migrate reads the stored
        // values and does not assign the column: the Go build starts then, and the column holds empty values.
        if (to->was && col_named(f, to->was) && !any_reads(mine, to->was)) continue;
        PROBLEM("%s %c no value for the new column `%s` (%s).\n    give it a default:               %s\n"
                "    or compute it for every row:     migrate \"fill %s\" (row: %s) { row.%s = ... }\n",
                rows_of(f->rows, f->name), have(f->rows), to->name, to->at, with_default(to), to->name, d->name, to->name);
        MigrateDecl *some = any_assigns(mine, d, to->name, false);
        if (some)
            buf_str(&j->problems, rt_sprintf("    the migrate %s (%s) assigns `%s`, but not on every way that the compiler can see: add an `else`, or first give every row a value\n",
                                             quoted(some->name), some->at, to->name));
        else if (mine->n > 0)
            buf_str(&j->problems, rt_sprintf("    no migrate that runs now assigns the whole column (`row.%s = ...`): %s\n", to->name, mine->list));
        buf_str(&j->problems, mine->hint);
    }
}

// The struct that a migrate reads stored rows as: every field is a column that is stored now. A field that is not would
// silently read as its default, and the code would store that.
static void plan_old(Job *j, From *f, Mine *mine) {
    Buf b = {0};
    for (i64 k = 0; k < f->ncols; k++) buf_str(&b, rt_sprintf(k ? ", %s: %s" : "%s: %s", f->cols[k]->name, f->cols[k]->type));
    Str *cols = buf_done(&b);
    for (i64 i = 0; i < mine->n; i++) {
        MigrateDecl *m = mine->ms[i];
        Str *old = m->old ? (Str *)m->old->args[0] : 0;
        for (i64 k = 0; k < m->noldcols; k++) {
            ColumnDecl *field = &m->oldcols[k];
            Col *c = col_named(f, field->name);
            if (!c)
                PROBLEM("the migrate %s (%s) reads the stored rows of `%s` as `%s`, but `%s.%s` is not a stored column of `%s`.\n"
                        "    stored columns: %s\n    remove `%s` from `%s`: a migrate reads what is stored now\n",
                        quoted(m->name), m->at, f->name, old, old, field->name, f->name, cols, field->name, old);
            else if (!st_json(read_type(field->type), &j->env) && !fit(j, c->t, read_type(field->type)))
                PROBLEM("the migrate %s (%s) reads the stored rows of `%s` as `%s`, but `%s` is stored as %s, not as %s.\n"
                        "    stored columns: %s\n    give `%s.%s` the stored type\n",
                        quoted(m->name), m->at, f->name, old, field->name, c->type, field->type, cols, old, field->name);
        }
    }
}

// Compares the schema of the file with the tables of the program. Every stored value is either carried into the new
// schema, or the author wrote a line that says it may go; where neither holds, a problem says which line to write.
static void plan_schema(Job *j) {
    TableDecl *fresh = 0;
    i64 nfresh = claim_tables(j, &fresh), orphans = 0;
    if (j->problems.n) return;
    for (i64 i = 0; i < j->nfrom; i++) orphans += !j->from[i]->to && j->from[i]->rows > 0 && !dropped(j->p, j->from[i]->name, 0);
    bool renamed = nfresh == 1 && !fresh->was && orphans == 1; // surely that one
    for (i64 i = 0; i < j->nfrom; i++) {
        From *f = j->from[i];
        Plan *p = f->plan = rt_alloc(sizeof(Plan), SCAN);
        if (!f->to) {
            plan_gone(j, f, renamed ? fresh : 0);
            continue;
        }
        p->cols = rt_alloc((f->to->ncols + 1) * (i64)sizeof(ColPlan), SCAN);
        Mine mine = migrates_for(j, f->to);
        bool *taken = rt_alloc(f->ncols + 1, ATOMIC), *unfilled = rt_alloc(f->to->ncols + 1, ATOMIC), *offered = rt_alloc(f->to->ncols + 1, ATOMIC);
        plan_columns(j, f, &mine, taken, unfilled);
        if (f->rows == 0) continue; // a table without stored rows may change freely
        p->nmigrates = mine.n, p->migrates = mine.ms;
        plan_values(j, f, &mine, taken, offered);
        plan_unfilled(j, f, &mine, unfilled, offered);
        plan_old(j, f, &mine);
    }
}

// --- migrates that have run and were edited ---

static bool stays(Plan *p, i64 i, From *f) { // the column is stored under the same name with the same type
    ColumnDecl *to = p->cols[i].to;
    Col *c = col_named(f, to->name);
    if (!c || !strEq(column_gets(f->to, f, to->name)->name, to->name) || !strEq(c->type, to->type)) return false;
    return !st_named(p->cols[i].t) && str_find(to->type, S("(")) < 0; // a struct or an enum may have changed inside
}

static bool others_change(SchemaChange *c, Str *what) { // a migrate that runs now sees to it
    for (i64 i = 0; i < c->npending; i++)
        if (has(c->pending[i]->changes, c->pending[i]->nchanges, what)) return true;
    return false;
}

// Whether the new code of a migrate that has run may be what the change of a table needs now. It is not if it leaves the
// columns that change alone, or if a new migrate sees to them: then it was only edited to keep it compiling.
static bool meant_for(Job *j, MigrateDecl *m, From *f) {
    if (has(m->changes, m->nchanges, rt_sprintf("%s.*", f->to->name))) return true;
    for (i64 i = 0; i < f->to->ncols; i++) {
        Str *what = rt_sprintf("%s.%s", f->to->name, f->to->cols[i].name);
        if (has(m->changes, m->nchanges, what) && !stays(f->plan, i, f) && !others_change(j->c, what)) return true;
    }
    for (i64 i = 0; i < j->p->ntables; i++) { // rows for a table that is new in this start
        TableDecl *d = j->p->tables[i];
        Str *what = rt_sprintf("+%s", d->name);
        if (has(m->changes, m->nchanges, what) && !from_named(j, d->name) && !(d->was && from_named(j, d->was)) && !others_change(j->c, what)) return true;
    }
    return false;
}

// The code of a migrate that has run was changed, and a table it works on changes in this start: the new code may be
// what this change needs (a conversion merged into an old migrate), and it will not run.
static void check_edited(Job *j) {
    for (i64 k = 0; k < j->c->nedited; k++) {
        MigrateDecl *m = j->c->edited[k];
        for (i64 i = 0; i < j->nfrom; i++) {
            From *f = j->from[i];
            if (!f->to || !f->plan || f->plan->diffs.n == 0) continue;
            if (!works_on(m, f->to) && !has(m->names, m->nnames, f->to->name)) continue;
            if (!meant_for(j, m, f)) continue;
            Str *diffs = str_new(f->plan->diffs.p, f->plan->diffs.n);
            PROBLEM("the migrate %s (%s) has already run on this data, but its code has changed, and table `%s` is changing now (%s).\n"
                    "    if the new code must run for this change:    give the migrate a new name\n"
                    "    if it was only edited to keep it compiling:  undo the edit, or delete it (it has run on this data)\n",
                    quoted(m->name), m->at, f->to->name, diffs);
        }
    }
}

// --- carrying the rows over ---

// A column without a value and without a default gets an empty one: while the rows are read, such columns have this
// function as their default. table_load asks for them in the order of the columns, which is the order in types.
static struct {
    Desc **types;
    Desc **rows; // keeps row_filling Descs reachable for GC while TableDecl.row points to them
    i64 n, next;
} filling;

static u64 fill_next(void) { return st_empty(filling.types[filling.next++]); }

// The description of the rows with that default where it is needed.
static Desc *row_filling(From *f) {
    Desc *d = f->to->row;
    i64 words = 1 + 4 * d->n;
    Desc *x = rt_alloc(16 + 8 * words, SCAN);
    memcpy(x, d, 16 + 8 * (1 + 3 * d->n));
    for (i64 i = 0; i < d->n; i++)
        if (f->plan->cols[i].empty) x->args[1 + 2 * d->n + i] = (Desc *)(u64)fill_next;
    return x;
}

static void refuse_inexact(Job *j, JournalRec *r, ColPlan *c, Str *where, Str *number) {
    journal_refuse(rt_sprintf("%s: row %d of `%s` holds %s in `%s`, which a float cannot hold exactly; `%s%s` changes from int to float (%s).\n"
                              "    keep the type, or convert the values in a migrate that reads the stored column\n",
                              j->c->path, r->id, r->table, number, c->from->name, c->to->name, where, c->to->at));
}

static void carry_line(void *with, i64 line, JournalRec *recs, i64 n) {
    (void)line;
    Job *j = with;
    for (i64 k = 0; k < n; k++) {
        JournalRec *r = &recs[k];
        From *f = r->row ? from_named(j, r->table) : 0;
        if (!f || !f->to || place_get(&f->at, r->id).off != r->off) continue;
        TableDecl *d = f->to;
        JNode *out = rt_alloc(sizeof(JNode), SCAN);
        out->kind = '{', out->at = r->row->at, out->cap = d->ncols;
        out->keys = rt_alloc(8 * d->ncols, SCAN), out->list = rt_alloc(8 * d->ncols, SCAN);
        filling.n = filling.next = 0;
        for (i64 i = 0; i < d->ncols; i++) {
            ColPlan *c = &f->plan->cols[i];
            JNode *v = c->from ? json_field(r->row, c->from->name) : 0;
            if (!v) {
                if (c->empty) filling.types[filling.n++] = d->row->args[2 + 2 * i];
                continue;
            }
            Str *number, *where = c->wider ? st_inexact(v, c->from->t, c->t, j->stored, &j->env, &number) : 0;
            if (where) refuse_inexact(j, r, c, where, number);
            v->parent = out, v->at = c->at;
            out->keys[out->n] = c->to->name, out->list[out->n++] = v;
        }
        table_load(d, out);
    }
}

static void carry_rows(Job *j) {
    Desc **was = rt_alloc(8 * (j->nfrom + 1), SCAN);
    i64 widest = 0;
    for (i64 i = 0; i < j->nfrom; i++) {
        From *f = j->from[i];
        if (!f->to) continue;
        was[i] = f->to->row;
        if (f->to->ncols > widest) widest = f->to->ncols;
    }
    Desc **types = rt_alloc(8 * (widest + 1), SCAN);
    TryFrame tf;
    Str *err = rt_try_enter(&tf);
    if (err) {
        filling.types = 0, filling.rows = 0, filling.n = filling.next = 0;
        for (i64 i = 0; i < j->nfrom; i++)
            if (j->from[i]->to) j->from[i]->to->row = was[i];
        rethrow(err);
    }
    Desc **filled = rt_alloc(8 * (j->nfrom + 1), SCAN);
    filling.rows = filled;
    for (i64 i = 0; i < j->nfrom; i++)
        if (j->from[i]->to) j->from[i]->to->row = filled[i] = row_filling(j->from[i]);
    filling.types = types;
    i64 whole;
    Str *e = journal_read(j->c->path, -1, carry_line, j, &whole);
    rt_try_leave(&tf);
    filling.types = 0, filling.rows = 0, filling.n = filling.next = 0;
    for (i64 i = 0; i < j->nfrom; i++)
        if (j->from[i]->to) j->from[i]->to->row = was[i], table_set_last(j->from[i]->to, j->from[i]->max);
    if (e) journal_refuse_damaged(j->c->path, j->c->dir, e);
}

// --- the migrates ---

static Str *first_line(Str *trace) { // where it failed: the rest of the trace is the runtime calling it
    i64 n = 0;
    while (n < trace->len && trace->p[n] != '\n') n++;
    return str_new(trace->p, n < trace->len ? n + 1 : n);
}

// Runs the code of the program: 0 or the message of a failure that it did not catch, and where it happened.
static Str *run_one(MigrateDecl *m, Row row, Str *stored, Str **place) {
    TryFrame f;
    rt_route_trace = 0, rt_trace_stop = 0; // as for a route: fail writes down where it happened, and a stack overflow comes back too
    Str *e = rt_try_enter(&f);
    if (e) {
        rt_route_frame = 0;
        *place = rt_route_trace ? first_line(rt_route_trace) : S("");
        return e;
    }
    rt_route_frame = &f;
    u64 old = 0;
    if (stored) {
        Parser p = {stored->p, stored->len, 0, 0};
        old = json_conv(json_value(&p, S("the stored row")), m->old);
    }
    m->run(row, old);
    rt_route_frame = 0;
    rt_try_leave(&f);
    tx_commit(); // nothing is written while the data is being opened: this only forgets how to undo it
    journal_kill("migrating");
    return 0;
}

static Str *read_at(i64 fd, Str *path, Place at) {
    u8 *b;
    Str *s = str_buf(at.len, &b);
    for (i64 n = 0; n < at.len;) {
        i64 r = sys_call(67, 153, fd, (i64)(b + n), at.len - n, at.off + n, 0, 0); // pread
        if (r == -E_INTR) continue;
        if (r <= 0) failf("%s: %s", path, r < 0 ? rt_errno_text(-r) : S("EOF"));
        n += r;
    }
    return s;
}

// `unique` holds for the rows as a migrate leaves them, not after every assignment.
static void check_unique(Job *j, MigrateDecl *m, TableDecl *d) {
    Clash cs[MAX_CLASHES], *c = cs;
    if (table_collisions(d, cs, false) == 0) return;
    Str *rule = str_find(c->col, S(", ")) >= 0 ? rt_sprintf("the table says `unique(%s)`", c->col) : S("the column is `unique`");
    journal_refuse(rt_sprintf("%s: the migrate %s (%s) leaves rows %d and %d of `%s` with the same `%s` (%s), and %s.\n",
                              j->c->path, quoted(m->name), m->at, c->a, c->b, d->name, c->col, c->value, rule));
}

static void run_once(Job *j, MigrateDecl *m) {
    rt_err_str(rt_sprintf("%s: the migrate %s (%s) is new for this data and runs now\n", j->c->path, quoted(m->name), m->at));
    Str *place, *e = run_one(m, 0, 0, &place);
    if (e) journal_refuse(rt_sprintf("%s: the migrate %s (%s) failed: %s\n%s", j->c->path, quoted(m->name), m->at, e, place));
    for (i64 i = 0; i < j->p->ntables; i++) check_unique(j, m, j->p->tables[i]);
}

static void run_for_rows(Job *j, MigrateDecl *m, From *f, i64 fd) {
    rt_err_str(rt_sprintf("%s: the migrate %s (%s) is new for this data and runs now, for the %s\n",
                          j->c->path, quoted(m->name), m->at, rows_of(f->rows, f->name)));
    List *ids = live_ids(&f->at);
    for (i64 i = 0; i < ids->len; i++) {
        i64 id = (i64)list_get(ids, i);
        Row row = table_row(m->table, id);
        if (!row) continue; // deleted by a migrate that ran before
        Str *stored = m->old ? read_at(fd, j->c->path, place_get(&f->at, id)) : 0;
        Str *place, *e = run_one(m, row, stored, &place);
        if (e)
            journal_refuse(rt_sprintf("%s: the migrate %s (%s) failed for row %d of `%s`: %s\n%s",
                                      j->c->path, quoted(m->name), m->at, id, m->table->name, e, place));
    }
    check_unique(j, m, m->table);
}

// Runs every migrate that this data has not seen, for the rows that were stored: first all tables were carried over, now
// the code of the author changes them, in the order of the source.
static void run_migrates(Job *j) {
    volatile i64 fd = -1;
    TryFrame tf;
    Str *err = rt_try_enter(&tf);
    if (err) {
        tables_migrating = false;
        if (fd >= 0) sys_close(fd);
        rethrow(err);
    }
    SchemaChange *c = j->c;
    i64 stored = 0;
    for (i64 i = 0; i < j->nfrom; i++) stored += j->from[i]->rows;
    tables_migrating = true;
    for (i64 k = 0; k < c->npending; k++) {
        MigrateDecl *m = c->pending[k];
        if (!m->table) {
            if (stored > 0) run_once(j, m); // otherwise there is nothing to change
            continue;
        }
        for (i64 i = 0; i < j->nfrom; i++) {
            From *f = j->from[i];
            if (f->to != m->table || f->rows == 0) continue;
            if (m->old && fd < 0) {
                i64 opened = open_file(c->path, oflags(L_CLOEXEC, D_CLOEXEC));
                if (opened < 0) failf("%s: %s", c->path, rt_errno_text(-opened));
                fd = opened;
            }
            run_for_rows(j, m, f, fd);
        }
    }
    rt_try_leave(&tf);
    tables_migrating = false;
    if (fd >= 0) sys_close(fd);
}

// --- keeping the old file ---

static i64 read_some(i64 fd, u8 *b, i64 n) { // as much as there is, up to n
    i64 got = 0;
    while (got < n) {
        i64 r = sys_read(fd, b + got, n - got);
        if (r == -E_INTR) continue;
        if (r < 0) return r;
        if (r == 0) break;
        got += r;
    }
    return got;
}

enum { PIECE = 1 << 16, E_SHORT = -1000 };

static i64 fd_size(i64 fd) {
    i64 n = sys_call(62, 199, fd, 0, 2, 0, 0, 0); // lseek(fd, 0, SEEK_END)
    if (n < 0 || sys_call(62, 199, fd, 0, 0, 0, 0, 0) < 0) return -1;
    return n;
}

static bool same_content(Str *a, Str *b) {
    i64 fb = open_file(b, oflags(L_CLOEXEC, D_CLOEXEC));
    if (fb < 0) return false;
    i64 fa = open_file(a, oflags(L_CLOEXEC, D_CLOEXEC));
    if (fa < 0) {
        sys_close(fb);
        return false;
    }
    i64 sa = fd_size(fa), sb = fd_size(fb);
    if (sa < 0 || sb != sa) {
        sys_close(fa), sys_close(fb);
        return false;
    }
    TryFrame tf;
    Str *err = rt_try_enter(&tf);
    if (err) {
        sys_close(fa), sys_close(fb);
        rethrow(err);
    }
    bool same = true;
    u8 *x = rt_alloc(PIECE, ATOMIC), *y = rt_alloc(PIECE, ATOMIC);
    for (i64 n = PIECE; same && n == PIECE;) {
        n = read_some(fa, x, PIECE);
        same = n >= 0 && read_some(fb, y, PIECE) == n && memcmp(x, y, n) == 0;
    }
    rt_try_leave(&tf);
    sys_close(fa), sys_close(fb);
    return same;
}

static void copy_file(Str *from, Str *to) {
    volatile i64 in = -1, out = -1;
    TryFrame tf;
    Str *err = rt_try_enter(&tf);
    if (err) {
        if (out >= 0) sys_close(out);
        if (in >= 0) sys_close(in);
        rethrow(err);
    }
    i64 f = open_file(from, oflags(L_CLOEXEC, D_CLOEXEC));
    if (f < 0) failf("%s: %s", from, rt_errno_text(-f));
    in = f;
    f = open_file(to, oflags(L_CREAT | L_TRUNC | L_WRONLY | L_CLOEXEC, D_CREAT | D_TRUNC | D_WRONLY | D_CLOEXEC));
    if (f < 0) failf("%s: %s", to, rt_errno_text(-f));
    out = f;
    u8 *b = rt_alloc(PIECE, ATOMIC);
    for (i64 n = PIECE; n == PIECE;) {
        n = read_some(in, b, PIECE);
        if (n < 0) failf("%s: %s", from, rt_errno_text(-n));
        i64 r = write_fully(out, b, n);
        if (r < 0) failf("%s: %s", to, r == E_SHORT ? S("unexpected EOF") : rt_errno_text(-r));
    }
    i64 r = sys_fsync(out);
    if (r < 0) failf("%s: %s", to, rt_errno_text(-r));
    rt_try_leave(&tf);
    sys_close(in), sys_close(out);
}

// Copies the file, so that it stays when a new one takes its place. It is a copy and not a second name of the same file:
// nothing must be able to append to what is kept.
static void keep_old(Str *path) {
    Str *dir = folder_of(path);
    i64 base = path->len;
    while (base > 0 && path->p[base - 1] != '/') base--;
    Str *prefix = str_new(path->p, base), *name = 0, *start = rt_sprintf("%s.before-", str_new(path->p + base, path->len - base));
    List *names = list_dir(dir);
    for (i64 i = 0; i < names->len && !name; i++) { // a start that was killed may have got this far
        Str *o = (Str *)list_get(names, i);
        if (str_startswith(o, start) && same_content(path, strCat(prefix, o))) name = o;
    }
    if (!name) {
        i64 now = now_();
        name = rt_sprintf("%s%d", start, now);
        for (i64 i = 2; has((Str **)names->data, names->len, name); i++) name = rt_sprintf("%s%d-%d", start, now, i);
        // under its name there is only ever a complete copy, also if the program is killed here
        Str *tmp = strCat(path, S(".keep")), *to = strCat(prefix, name);
        copy_file(path, tmp);
        i64 r = sys_rename(cpath(tmp), cpath(to));
        if (r < 0) failf("rename %s %s: %s", tmp, to, rt_errno_text(-r));
    }
    rt_err_str(rt_sprintf("%s: the stored rows were changed to fit the program; the file as it was is kept as %s\n", path, name));
}

// --- all of it ---

i64 schema_change(SchemaChange *c) {
    Job *j = rt_alloc(sizeof(Job), SCAN);
    j->c = c, j->p = c->program, j->stored = &c->stored->types;
    for (i64 i = 0; i < j->p->ntypes; i++) env_add(&j->env, j->p->types[i].name, j->p->types[i].text);
    read_stored(j);
    plan_schema(j);
    check_edited(j);
    if (j->problems.n) journal_refuse(buf_done(&j->problems));
    journal_warn_edited(c);
    journal_kill("planned");
    carry_rows(j);
    for (i64 i = 0; i < j->p->ntables; i++) table_doubles(j->p->tables[i], c->npending > 0);
    run_migrates(j);
    data_check(c->path);
    for (i64 i = 0; i < j->p->ntables; i++) table_doubles_done(j->p->tables[i]);
    bool keep = false;
    for (i64 i = 0; i < j->nfrom; i++) {
        From *f = j->from[i];
        keep = keep || f->plan->changed || (c->stored->version == 0 && f->rows > 0);
        f->at = (Places){0}; // the memory is needed for the new file
    }
    data_fits();
    RanList ran = {0, rt_alloc((c->stored->migrated.n + c->npending + 1) * (i64)sizeof(Ran), SCAN)};
    for (i64 i = 0; i < c->stored->migrated.n; i++) ran.m[ran.n++] = c->stored->migrated.m[i];
    for (i64 i = 0; i < c->npending; i++) ran.m[ran.n++] = (Ran){c->pending[i]->name, c->pending[i]->hash};
    i64 size = journal_rewrite(c->path, ran, keep ? keep_old : 0);
    rt_err_str(buf_done(&j->notes));
    return size;
}
