// Waiting: the one place where a route gives up control so that others can run. fetch, sleep, send in a
// route with `-> Events` and hashing a password in steps all wait through rt_wait and through nothing
// else. They know no event loop and no switching of stacks: both belong to web.c, which puts its own
// version behind rt_wait. A program without serve, main before serve, and tests get poll() (wait.c).
#ifndef ZEPTO_WAIT_H
#define ZEPTO_WAIT_H
#include "rt.h"

enum { WAIT_READ = 1, WAIT_WRITE = 2 };

typedef struct FdWait {
    i64 fd;
    i64 want;  // WAIT_READ, WAIT_WRITE or both
    i64 ready; // written by rt_wait: which of them came; an error or a hang-up of fd counts as all of `want`
} FdWait;

enum { WAIT_MAX = 8 }; // descriptors in one call, at most (a DNS lookup waits for two questions to three servers)

// rt_wait: "give up control until one of these n descriptors is ready, or ms milliseconds have gone by".
// n may be 0 (then w is not looked at): only the time counts, and ms = 0 lets the others have a turn.
// Returns the number of descriptors with ready != 0; 0 when the time is over; or -1 when the caller
// should give up, because the program ends or the request was cancelled: it cleans up and fails.
//   - Coming back too early is always allowed (0 before the time is over, or ready though nothing can be
//     read): every caller looks at rt_now() and asks again. Coming back late only makes a timeout late.
//   - ms is 0 or more. There is no "for ever".
i64 rt_wait(FdWait *w, i64 n, i64 ms);

// The version of the event loop, with the same contract. web_serve sets it before the first route runs,
// by an assignment in code (the image may not hold pointers); 0: poll(), which stops the whole program.
// It must also work when no route runs (main, `every`): then it may block, or go back to rt_wait_poll.
extern i64 (*rt_wait_loop)(FdWait *w, i64 n, i64 ms);
i64 rt_wait_poll(FdWait *w, i64 n, i64 ms);

i64 rt_now(void); // nanoseconds of a clock that only goes forward; its zero means nothing

// WHAT rt_wait_loop HAS TO DO ABOUT THE DESCRIPTORS
//   - They belong to the caller: non-blocking, never one of the server's. The caller may close one right
//     after rt_wait returns, and the next accept() may get the same number. So they are in epoll/kqueue
//     only during the call: put in at its start, all n taken out before it returns. (EPOLLONESHOT alone
//     is not enough: the entry stays, and a later EPOLL_CTL_ADD fails with EEXIST.) Level-triggered: what
//     was ready before the call counts.
//   - w is on the stack of the route and stays valid while the route is suspended.
//
// WHAT BELONGS TO THE ROUTE THAT RUNS, and has to be exchanged when another one gets control:
//   - its stack and registers. The collector must read the stacks and saved registers of all suspended
//     routes as roots.
//   - THE MEMORY OF THE REQUEST. Every unfinished request has an arena of its own. It is taken when the
//     request starts and given back, whole, when its answer is out or the request is cancelled, never
//     while its route is suspended. The current arena (its range, its used end, rt_arena_on) is saved and
//     restored together with the stack of the route: what a route allocates after rt_wait goes into the
//     arena it had before, and what another route gives back at its end is only its own. Two things
//     follow from that in the runtime: the collector reads the used part of every unfinished request's
//     arena as roots, not only of the current one; rt_in_arena(p) is true for any of them.
//   - the globals rt_try_top, rt_route_frame, rt_route_trace, rt_trace_stop, rt_fail_status, rt_fail_has,
//     rt_caught_status, rt_caught_has, rt_stack_limit and the bounds stack_lo and stack_hi (all core.c).
//   - in web.c, whatever is held across the call of the route: the index of a connection (conn_close
//     moves the others) must be looked up again; a connection whose route waits starts no second request
//     that came behind the first one, and no deadline for reading or idleness closes it.
//
// WHAT rt_wait DOES NOT DO: it knows nothing about tables. Who may wait after a change of a table is a
// rule of each caller, checked before it calls rt_wait (fetch: see `changed` in fetch.h). With one
// thread there is no lock to give up; should routes run in several threads one day, rt_wait_loop is the
// place to give it up and to take it back.

#endif
