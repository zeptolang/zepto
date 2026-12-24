// Versions of all shared data (tables and globals). A version never changes: who looks at one sees one state, for as long as he
// holds it, without a lock. A commit makes the next one, under the lock, from the newest one and what it changes.
//
// What the next version no longer has goes to a list, and is given back when nobody can need it: when `stored` has reached the
// version that dropped it (before, a failed fsync may bring the older one back), and nobody holds one that still has it. Holding a
// version is all that is looked at: who still names a row of an older one, as a route that waits for a change of it, holds it too.
#ifndef ZEPTO_VERSIONS_H
#define ZEPTO_VERSIONS_H
#include "shared.h"
#include "trees.h"

typedef struct Lost { // versions that never reached the disk: ranges, the oldest first
    u64 made, n;
    struct {
        u64 from, to;
    } r[];
} Lost;

typedef struct Version {
    u64 no;
    const struct Version *_Atomic next; // when there is one
    u64 end;                            // how far the journal goes with it, counted from the start of the service
    _Atomic i64 latest;                 // how late a range of the clock may begin for somebody who is on this version (workers.h); INT64_MAX as
                                        // long as there is no next one. Who makes the next one gives it there, and commit_publish puts it here
    u64 back;                           // after a failed fsync: the version whose content it has again. Otherwise 0
    const Lost *lost;                   // or 0
    u64 nparts;
    const void *part[]; // the roots of a table, or a global: a block whose first word is the version that made it; or 0
} Version;

// In the first process, after shared_open and before the fork: the first version, without parts, which counts as stored.
bool versions_open(i64 holders, i64 nparts);

// --- who runs: `me` is his number, below holders. One version, or all from the first one to the last one that he has moved to ---

const Version *version_hold(i64 me, bool newest); // the newest one, or the newest one that is stored
const Version *version_forward(i64 me);           // the newest one, too
void version_leave(i64 me);                       // also for one who has died

// --- the commit, under the lock ---

// If one of these has no memory the commit will not count; commit_undo, or commit_publish, which then says false, must follow. They
// give back all that nobody needs. So once more may work, or else when the disk has come further or somebody has left.
Version *commit_begin(Space *s); // the next version, to be written, and a space for its trees; 0: no memory
void *commit_part(Version *w, i64 i, u64 size); // to be written: a copy of the part, or zeros if there is none; its size never changes; 0: no memory
void *commit_take(u64 size); // a new block, to be written, for a row or a global: the first word has the number of the version, the rest anything; 0: no memory
bool commit_drop(const void *block, u64 made); // the next version no longer has this block, made in that version. False: no memory;
                                               // who does not look at that learns it from commit_publish
bool commit_sound(void);                       // whether commit_publish will say true if nothing else is asked for before
bool commit_publish(Version *w);               // now it counts; w->end and w->latest are filled in. False: no memory. From here on the
                                               // version before may be gone, but for those who hold it
void commit_undo(void);                        // instead of commit_publish: nothing has happened
void versions_clean(void);                     // between two commits: gives back all that nobody needs

// After a failed fsync, by who syncs, and under the lock: what is not stored is lost. The next version has the content of the stored
// one, and counts as stored at once. newer has to drop all in a part that was made at `since` or later, but not the part itself; it is called for
// parts of the newest version. Nobody waits any more for a change that he made before the version `waits`. False: no memory,
// nothing has happened; then the service must start again from its file. Who syncs has to leave word of the failed fsync before, where
// the next one finds it if he dies here: he would have to begin with this.
bool commit_back(u64 waits, void (*newer)(Space *s, i64 i, const void *part, u64 since, void *arg), void *arg);
bool version_lost(const Version *stored, u64 no); // whether the change that made this version is lost. The stored version has reached it
void versions_repair(void);                    // after the death of the one who had the lock, before anybody else gets it

// --- who syncs ---

// The journal is on the disk up to here. me: a holder that holds nothing. There is only one who syncs; if he dies the next one says
// this first. A version whose line is there already, or that has none, counts as stored as soon as it is published.
void versions_synced(i64 me, u64 end);

// For tests: every block that belongs to the versions themselves.
void versions_blocks(void (*each)(void *arg, const void *p, bool given_back_later), void *arg);
#endif
