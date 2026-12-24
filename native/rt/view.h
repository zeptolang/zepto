// The tables of a worker when several share the data (ZEPTO_WORKERS). table.c goes on as with one: it has rows of its own, which
// the program sees and changes, and trees in which it finds them. Only where they come from and where they go is here.
//
//   shared row   one block in the shared memory (shared.h) with all its values: | version | 0 | columns | values |. It never changes
//   own row      what table.c knows as a row. It is made from the shared one when the program first gets it, and there is at most
//                one per id. As long as no transaction has touched it, it waits for the collector like a row that was deleted
//   view         the roots of a version (versions.h). A change copies the nodes on its way into the memory of this worker: there
//                the rows that the transaction has touched stand as own ones, all others as shared ones
//   commit       packs each changed row, puts it into the next version, and takes a new view of that
#ifndef ZEPTO_VIEW_H
#define ZEPTO_VIEW_H
#include "index.h"
#include "shared.h"
#include "versions.h"

extern bool view_on;   // the tables are shared
extern bool view_direct; // the route that runs changes nothing (ROUTE_READS): it gets the shared rows themselves, which stay as they are until it
                         // ends. What it leaves behind may not point into them. No variable that such a route may read can hold a row
extern bool view_lame; // there was no memory for a change of the view: it is of no use until view_reset, and nobody may look at it

// The start, before anybody is served. The file is read straight into the shared memory, a few MB at a time: no program has seen these
// rows. If a migrate has run, the rows are in the memory of this worker, as without the switch, and some variable may have one:
// they are let go, and the file is read again.
void view_tables(Table **all, i64 n); // first of all
bool view_let_go(Table *t); // its rows become own rows, and those that are in no variable go. t->rows has none any more. False: no memory
bool view_open(i64 stored); // no version has a row yet. False: the system refuses the memory, and nothing has changed
#define ROW_GONE ((Rec *)1)
#define IS_GONE(r) (REC(r) == ROW_GONE) // a row in t->rows that only says: the shared one with this id goes
bool view_take(Table *t, void (*done)(Table *t, Row r)); // moves what is in t->rows into the next versions; done frees each. False: no memory
bool view_has(Table *t, i64 id); // the newest version has this row

Row view_own(Table *t, Row r);      // the own row for a shared one; 0: no memory
void view_remember(Table *t, Row r); // a row that was added; view_room_for has said yes
bool view_room_for(Table *t, i64 id);
void view_forget(Table *t, i64 id);  // it was deleted, or its adding undone
void view_hold(Table *t, Row r);     // a transaction touches it: it does not wait any more
void view_loosen(Table *t, Row r);   // and does again

bool view_has_index(Table *t, i64 col); // the version under the view has it
Index *view_index(Table *t, i64 col, Rec *changes, u64 free); // for a column that has none; changes: the transaction. So much of the limit has to stay free. 0: no memory

bool view_may_grow(void); // the tables have more than their part of the limit: do whole pages that are free make up for it?
void view_clean(void);    // gives back in the shared memory what nobody needs and the disk has: a commit that had no memory may find some

// The next version, with these changes: only w->end is missing, and then commit_publish cannot fail. Or 0: no memory, and
// nothing has happened. Afterwards view_reset.
Version *view_commit(Rec *changes);
void view_close(void); // the shared memory goes back to the system
void view_reset(void); // the view is the newest version, and nothing of a transaction is left

// Other processes that read (workers.h). Each looks at the last version that is on the disk, and holds it only while a route runs.
void view_reader(i64 who); // this process is one of them, from 1 on
void view_look(void);      // before a route
void view_leave(void);     // when nothing points into the shared memory any more
void view_reader_gone(i64 who); // it has died: takes back what it held. No other one may have its number yet

i64 view_latest(void); // how late a range of the clock may begin that is told on the version under the view
u64 view_version(void); // the number of the version under the view; for tests

void view_synced(i64 no); // the lines of the journal are on the disk up to this one
bool view_back(void);     // an fsync has failed: the tables are again as they are on the disk. False: no memory
#endif
