// The memory of the tables when several workers share them. It is mapped twice: at one address everybody reads it, at another
// one it can be written. Only a commit does that, and only one worker at a time is in a commit: the one that has the lock.
//
// A worker may be killed between any two instructions of a commit. So every word of the administration is noted, with its old
// value, before it is changed. A commit counts as soon as its version is published, which is one store. If the worker dies
// before, shared_repair puts the old words back; the new blocks are free again then, and nobody has seen them.
// What has been given back may be taken again, and overwritten, in the same commit: so nobody may need it any more, not even if
// this commit dies.
#ifndef ZEPTO_SHARED_H
#define ZEPTO_SHARED_H
#include "rt.h"

extern u8 *shared_base;  // where it is read
extern u64 shared_bytes; // 0: there is none
extern i64 shared_shift; // from there to where it is written

bool shared_open(u64 bytes); // before the workers are forked: they all have it at the same addresses. False: the system refuses
void shared_only_read(void); // in a process that never commits: from here on it can write to nothing but shared_area()
void shared_close(void);     // gives all of it back to the system: nobody may point into it any more
static inline bool is_shared(const void *p) { return (u64)((const u8 *)p - shared_base) < shared_bytes; }
static inline void *to_write(const void *p) { return (u8 *)p + shared_shift; }
static inline const void *to_read(const void *p) { return (const u8 *)p - shared_shift; }

enum { SHARED_AREA = 48 << 10 };
void *shared_area(void); // zeroed memory of this size for the words of others, to be written

// One commit, under the lock.
void shared_begin(u64 version);   // the number that will be published
void *shared_take(u64 size);      // a block, to be written; not zeroed; 0: no memory, then shared_repair must follow. (In a commit of versions.h: commit_take)
bool shared_give(const void *p);  // a block at the address where it is read. False: not now, there is no room for more notes
bool shared_note(u64 *word);      // before a word that others look after is changed. False: no memory, as with shared_take
bool shared_busy(void);           // half of the room for notes is used: a commit that can end here should do so
void shared_done(void);           // after the version has been published. One that publishes nothing counts from here on
// After a death in a commit, or instead of shared_done if there was no memory; `published` is the number of the newest version.
void shared_repair(u64 published);

u64 shared_size(const void *p);   // how much room a block has
u64 shared_used(void);            // bytes in blocks
u64 shared_free(void);            // those in whole pages that are free and have not gone back. It looks at every run of them
u64 shared_held(void);            // bytes in all pages that the system has given and not got back
bool shared_in_commit(void);
void shared_shrink(u64 keep);     // free pages go back to the system, but for so many bytes, where 64 KB or more are in one piece. In a commit it does nothing
void shared_most(u64 more);       // shared_held may grow by so much from here on, then shared_take finds no memory. At first there is no such bound
// What is wrong with it, or 0; for tests. each: called for every block.
const char *shared_check(void (*each)(void *arg, const void *p, u64 size), void *arg);
#endif
