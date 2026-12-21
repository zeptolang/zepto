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
Str *pw_hash(PwJob *j);                   // the result of a finished pw_begin_hash
i64 pw_check(PwJob *j);                   // the result of a finished pw_begin_check

#ifndef ZEPTO_RT_VISIBLE
#pragma GCC visibility pop
#endif
#endif
