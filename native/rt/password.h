// hash_password and check_password (password.c), whole and in slices.
#ifndef ZEPTO_PASSWORD_H
#define ZEPTO_PASSWORD_H
#include "rt.h"

#ifndef ZEPTO_RT_VISIBLE
#pragma GCC visibility push(hidden)
#endif

Str *hash_password_(Str *p);
i64 check_password_(Str *p, Str *hash); // 0 or 1; without a hash (0) it takes as long as with one and gives 0

// The same work in slices, for a server with one thread: begin, then step until it returns 1 (the
// job is done), then ask for the result. A job is one block without pointers: whoever keeps it
// between slices keeps it where the collector looks, and begins it with rt_arena_on switched off if
// it outlives the request.
typedef struct PwJob PwJob;
PwJob *pw_begin_hash(Str *p);
PwJob *pw_begin_check(Str *p, Str *hash); // a broken hash gives a job that is done at once
i64 pw_step(PwJob *j, i64 rounds);        // does at most that many rounds; 1 when none are left
Str *pw_hash_room(void);                  // an empty text for the result of pw_begin_hash
Str *pw_hash(PwJob *j, Str *room);        // the result of a finished pw_begin_hash, in that text; allocates nothing
i64 pw_check(PwJob *j);                   // the result of a finished pw_begin_check

// HASHING BESIDE OTHER REQUESTS. A server with one thread does not want to hash while a route runs. So hash_password_ and
// check_password_ leave the run where it stands (pw_leave, web.c): its changes are undone, other requests run while the
// server does the work in slices, and then the route runs again from its start and finds the result here. That needs no
// word from the programmer: nobody has seen the first run, and the second one sees the tables as they are then.
//
// PwRun is what the runs of one request have found out so far, in the order of the calls: hashes, and also random tokens,
// because one of them may be what is hashed. If a run comes to another call than the one before it, because somebody has
// changed the user meanwhile, it hashes in place from there on. So a request hashes nothing twice but that one, and
// runs at most PW_KEPT + 1 times. (Several workers can use the same record for every run that is thrown away.)
enum { PW_KEPT = 16 };
enum { PW_HASH = 1, PW_CHECK, PW_TOKEN };
typedef struct PwKept {
    i64 kind;
    Str *p, *hash; // what was asked; PW_TOKEN: hash is 0 and p the token itself
    u64 result;
} PwKept;
typedef struct PwRun {
    i64 n, at;    // calls that are known, and how many of them this run has made
    PwKept *kept; // PW_KEPT of them, made with the first
    PwJob *job;   // the work for the last call; 0 when it is done
} PwRun;

extern PwRun *pw_run;              // of the request whose route runs now; 0: hash in place
extern bool (*pw_may_leave)(void); // may this run be thrown away?
extern void (*pw_leave)(void);     // that is done; it does not come back
void pw_again(PwRun *r);           // before every run
void pw_finish(PwRun *r);          // the work of r->job is done: keeps the result; allocates nothing
Str *pw_token(i64 n);              // random_token: the token of the run before, or 0
void pw_keep_token(Str *t);        // and the new one

#ifndef ZEPTO_RT_VISIBLE
#pragma GCC visibility pop
#endif
#endif
