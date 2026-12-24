// Where the rows of a table are found: by id, and by the value of a column. All of it lies in the memory of the tables
// (store.h). Nothing here is ever rebuilt or moved as a whole while the table changes: every change touches a few KB, so
// it takes as long in a table of millions of rows as in a small one.
#ifndef ZEPTO_INDEX_H
#define ZEPTO_INDEX_H
#include "desc.h"
#include "rt.h"
#include "table.h"
#include "trees.h"

// What the transaction that goes on knows about a row it has touched (table.c). A row has one word in front of its
// columns: this, or 0.
typedef struct Rec {
    struct Rec *next; // in the order in which they were first touched
    struct Table *t;
    Row r;
    i64 id;
    u64 *filed; // the values under which the indexes have the row: r, or was
    i64 open;     // how many changes of it go on: between table_before and table_after, one inside another
    bool saved;   // old holds the values before the transaction
    bool added, deleted;
    bool loose;   // deleted while it was open: r may point to the heap, was holds the values that belong to it
    bool doomed, fresh; // while table_delete collects what goes; fresh: it is not in the transaction yet
    struct Rec *also;
    union {
        struct Below *below; // who refers to it and goes too (in_order)
        u64 no;              // its place among those that go
    };
    u64 *was, *old; // the values before the change that goes on; before the first change of the transaction
    u64 *spare;
    struct Parts *parts; // while a change goes on inside of another one: the parts of the row when was was made, or 0
    u64 *gave; // while it is open: the values that the program got to change, of which was has clones; or 0
} Rec;

// --- the parts of a row that is open (parts.c) ---

typedef struct Parts Parts;
Parts *parts_of(Desc *row, i64 ncols, const u64 *r); // or 0 if there is no memory
Parts *parts_keep(Parts *x);
void parts_drop(Parts *x);
Parts *parts_share(Parts *x, Parts *around); // x, or around if that is the same: many levels need only one
void parts_roots(Parts *x); // for the collector
// What has been put into the row r since x was made becomes a copy, in the columns whose packed values before and now
// differ; now is 0 for all.
void parts_apart(Parts *x, Desc *row, i64 ncols, u64 *r, const u64 *before, const u64 *now);
// Gives the parts of a column back what was in them. v is a copy of the value that the column had when x was made; the
// result is the value for the row. parts_ready comes first: it does all that needs memory, and changes nothing but v.
void parts_ready(Parts *x, i64 col, u64 v);
u64 parts_back(Parts *x, i64 col, u64 v);
bool value_changes(Desc *d); // table.c: whether anything in such a value can be changed
u64 value_copy(Desc *d, u64 v);

#define ROW_HEAD 1
#define REC(r) (((Rec **)(r))[-1])
static inline u64 filed(Row r, i64 col) { return REC(r) ? REC(r)->filed[col] : r[col]; }

// --- by id ---
// A tree of three levels: ranges of 32,768 ids, sorted; in each a list of 512 leaves; in each leaf the rows of 64 ids.
// The tables in the shared memory have trees of another kind, which keep old versions (trees.h): there view_on is true.

extern bool view_on; // view.h
#define UNLIKELY(x) __builtin_expect(x, 0)

typedef struct Span {
    i64 at; // the ids at * 32768 ...
    Row **leaves;
} Span;

typedef union Ids {
    struct {
        Span *spans;
        i64 n, cap;
    };
    ById tree;
} Ids;

Row flat_get(Ids *x, i64 id);
static inline Row ids_get(Ids *x, i64 id) { return UNLIKELY(view_on) ? (Row)byid_get(&x->tree, id) : flat_get(x, id); } // or 0
bool ids_room(Ids *x, i64 id);        // so that ids_set needs no memory; false if there is none
bool ids_place(Ids *x, i64 id);       // whether there is room already
void ids_set(Ids *x, i64 id, Row r);  // r is 0 to take it out: the place stays, for undoing, until ids_trim
void ids_trim(Ids *x, i64 id);
Row ids_after(Ids *x, i64 id, bool first); // the row with the next higher id, or with the lowest
void ids_all(Ids *x, i64 n, const void **out); // all n rows, in the order of their ids
void ids_free(Ids *x);

// --- by value ---

typedef struct Slot {
    u64 h;
    u64 rows; // see Rows; 0: empty
} Slot;

typedef struct Seg { // the values whose hashes end with the same bits
    u32 n, size, bits, pad;
    Slot s[];
} Seg;

typedef struct Index {
    Desc *d;
    i64 col;
    union {
        struct { // extendible hashing: a segment that is full is split in two
            i64 bits; // dir has 2^bits entries
            Seg **dir;
            i64 n; // values
        };
        struct { // in the shared memory
            ById *rows; // of the table
            ByVal ids;
            bool mixed; // two different values had the same hash
        };
    };
} Index;

// What a column holds: a word; something that cannot change, which the program and the row share; or something that can,
// of which the program always gets a copy.
enum { WORD, SHARED, OWN };

// A loop over the rows of a table where the tables are shared (table_part). The table knows it until it is over, but does not keep it alive:
// a loop can end in many ways.
typedef struct Loop {
    u64 also; // ~address of another one over the same table, or 0
    i64 *at;  // the word of the frame that holds this address
    List *ids;
    i64 next;  // the place in ids of the first row that has not come yet
    Row *gone; // the rows that were deleted before they came, at their places in ids; or 0
} Loop;

typedef struct Table {
    TableDecl *d;
    Ids rows;
    i64 n;
    i64 last; // the highest id ever used
    i64 tx_no, tx_last; // the last transaction that has added rows, and `last` before it
    Index **index; // per column, 0 until it is first searched
    u8 *wait;      // per column: so many searches go through all rows before the index that found no room is tried again
    u8 *how;       // per column
    bool ruled;    // a column, or a struct in one, has a rule
    struct Named **named; // per column, mostly 0
    bool naming;   // a column has had one
    i64 npointers; // columns of any table that refer to this one
    struct Pointer { struct Table *from; i64 col; bool cascade; u64 looked; Rec *kept; Row by; } *pointers; // the last three: table_delete
    struct Held *held; // per column, while migrates run: the equal values from before (table_doubles); or 0
    struct { // view.c
        i64 no;           // its place in a version
        const void *part; // the table there, as the view began
        bool touched;     // the view has changed it
        ById own;         // the rows of this worker
        u64 loops;        // ~address of the first Loop, or 0
    } v;
} Table;

// The rows with one value, in the order of ids.
typedef struct Rows {
    i64 n;
    union {
        u64 ref; // a row; or, with a tag in the lowest bits, a Few or a Many of index.c
        Row first; // in the shared memory, and there also
    };
    Index *x;
    const void *list; // 0: there is only the first
    u64 v;
} Rows;

typedef struct Walk {
    Rows rows;
    union {
        struct {
            i64 part, at;
        };
        struct {
            u32 k, n;
            ListScan c;
            const void *next[LIST_RUN];
        };
    };
} Walk;

Index *index_new(Desc *d, i64 col, Ids *rows); // or 0
void index_free(Index *x);
bool index_add(Index *x, u64 v, Row r); // false, and nothing has changed, if there is no memory
void index_cut(Index *x, u64 v, Row r); // needs no memory
void index_rows(Index *x, u64 v, Rows *out);
bool rows_hold(const Rows *rows, Row r);
bool reflexive(Desc *d, u64 v);         // v == v; what holds a NaN is not
bool index_single(Index *x, i64 rows); // surely no value stands in two of so many rows
u64 hash_of(Desc *d, u64 v);

void vwalk(Walk *w);
static inline void rows_put(Rows *to, const Rows *rows) {
    to->n = rows->n, to->ref = rows->ref;
    if (UNLIKELY(view_on)) *to = *rows; // nothing else is set in one process
}
static inline void walk(Walk *w, const Rows *rows) { // nobody may change the table while it goes on
    rows_put(&w->rows, rows), w->part = w->at = 0;
    if (UNLIKELY(view_on)) vwalk(w);
}
Row walk_next(Walk *w); // or 0
void rows_copy(const Rows *rows, u64 *out);

// --- vindex.c: the same for tables in the shared memory ---

#define VIEW ((u64)1 << 63)
Space *space_here(void); // every node is changed in place
Space *space_view(void); // only those that were made with it: they have the time VIEW
bool vids_room(ById *x, i64 id);
void vids_set(ById *x, i64 id, Row r);
Row vids_after(ById *x, i64 id); // the row with this id or the next higher one
Index *vindex_new(Desc *d, i64 col, ById *rows);
void vindex_free(Index *x);
void vindex_cut(Index *x, u64 v, Row r);
void vindex_rows(Index *x, u64 v, Rows *out);
Row vwalk_next(Walk *w);
void vrows_copy(const Rows *rows, u64 *out);
bool index_add_in(Space *s, Index *x, u64 v, Row r); // space_view(), or that of the next version (view.c)
void index_cut_in(Space *s, Index *x, u64 v, Row r);
#endif
