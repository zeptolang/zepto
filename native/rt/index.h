// Where the rows of a table are found: by id, and by the value of a column. All of it lies in the memory of the tables
// (store.h). Nothing here is ever rebuilt or moved as a whole while the table changes: every change touches a few KB, so
// it takes as long in a table of millions of rows as in a small one.
#ifndef ZEPTO_INDEX_H
#define ZEPTO_INDEX_H
#include "desc.h"
#include "rt.h"
#include "table.h"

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

typedef struct Span {
    i64 at; // the ids at * 32768 ...
    Row **leaves;
} Span;

typedef struct Ids {
    Span *spans;
    i64 n, cap;
} Ids;

Row ids_get(Ids *x, i64 id);          // or 0
bool ids_room(Ids *x, i64 id);        // so that ids_set needs no memory; false if there is none
bool ids_place(Ids *x, i64 id);       // whether there is room already
void ids_set(Ids *x, i64 id, Row r);  // r is 0 to take it out: the place stays, for undoing, until ids_trim
void ids_trim(Ids *x, i64 id);
Row ids_after(Ids *x, i64 id, bool first); // the row with the next higher id, or with the lowest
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

typedef struct Index { // extendible hashing: a segment that is full is split in two
    Desc *d;
    i64 col;
    i64 bits; // dir has 2^bits entries
    Seg **dir;
    i64 n; // values
} Index;

// The rows with one value, in the order of ids.
typedef struct Rows {
    i64 n;
    u64 ref; // a row; or, with a tag in the lowest bits, a Few or a Many of index.c
} Rows;

typedef struct Walk {
    Rows rows;
    i64 part, at;
} Walk;

Index *index_new(Desc *d, i64 col); // or 0
void index_free(Index *x);
bool index_add(Index *x, u64 v, Row r); // false, and nothing has changed, if there is no memory
void index_cut(Index *x, u64 v, Row r); // needs no memory
Rows index_rows(Index *x, u64 v);
bool rows_hold(Rows rows, Row r);
bool reflexive(Desc *d, u64 v);         // v == v; what holds a NaN is not
u64 hash_of(Desc *d, u64 v);

Row walk_next(Walk *w); // from {rows, 0, 0}; or 0
void rows_copy(Rows rows, u64 *out);
#endif
