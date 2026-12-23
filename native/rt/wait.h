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
// must give up (see DECISIONS): it closes what it holds and fails with rt_wait_why, which unwinds the route.
//   - Coming back too early is always allowed (0 before the time is over, or ready though nothing can be
//     read): every caller looks at rt_now() and asks again. Coming back late only makes a timeout late.
//   - ms is 0 or more. There is no "for ever".
i64 rt_wait(FdWait *w, i64 n, i64 ms);

// Why rt_wait gave -1, set by the loop before it resumes the route: "the service stops", or "the data was read
// again from the disk while the route waited". fetch fails with "fetch URL: " and this text.
extern Str *rt_wait_why;

// The version of the event loop, with the same contract. web_serve sets it before the first route runs,
// by an assignment in code (the image may not hold pointers); 0: poll(), which stops the whole program.
// It must also work when no route runs (main, `every`): then it may block, or go back to rt_wait_poll.
extern i64 (*rt_wait_loop)(FdWait *w, i64 n, i64 ms);
i64 rt_wait_poll(FdWait *w, i64 n, i64 ms);

i64 rt_now(void); // nanoseconds of a clock that only goes forward; its zero means nothing
void rt_clock_linux(i64 id, i64 *ts); // clock_gettime, without a system call where the kernel offers that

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
// DECISIONS (with the server team, after its review of fetch.h at 4d86e26; their side: a context switch of
// x19-x30, sp and d8-d15, a stack from mmap per route with a guard page and its own rt_stack_limit, every paused
// stack registered in gc.c with its sp, the route found by pointer or generation, not by index, the pipeline of
// its connection frozen and its timeouts off while it waits; arenas from rt_arena_begin/rt_arena_end, branch
// native-web e5ee34c, rt_arena_cur and rt_arena_on saved with the route).
//   1. Who ends a paused route. Only the loop, and only by resuming it: rt_wait returns -1 and the route unwinds
//      through its own code, so its arena and stack are given back on the one path that every route takes.
//      - The service stops (SIGTERM): paused routes get the second that running requests get, as in the Go build.
//        Those still paused then are resumed with -1 ("the service stops") before the program ends; their answers
//        are not sent, as in Go, where the client sees the connection close. Nothing is half done: a route waits
//        only before its first change of a table (fetch.h; hashing a password follows the same rule).
//      - The data was read again after a lost fsync (table.h, data_sync -1: rows that a stopped route still has
//        count as deleted): every paused route is resumed with -1 ("the data was read again from the disk while
//        the route waited") before another route runs. Reason: what it read before is gone, and it must not go on
//        with deleted rows as if nothing had happened. It answers 500 like any other failure.
//      - The stack of a route overflows only while that route runs: its prologues compare sp with its own
//        rt_stack_limit. It unwinds to its own rt_route_frame as today and answers 500; paused routes are not
//        touched. So rt_wait never has to report an overflow (point 4).
//   2. How many may wait at once: no limit of its own. The number of connections limits it, as it limits
//      requests now. A request that finds all 64 arenas taken (rt_arena_begin gives -1) allocates from the shared
//      heap: slower, but correct, and the client sees no difference. Reason: a 503 would be a failure that the Go
//      build never gives under the same load.
//   3. The client goes away while its route waits: nothing changes for the route, as in Go; the wait goes on and
//      the route runs to its end. Its arena and stack are given back when it ends, its answer is thrown away. So
//      the connection may be closed while its route is paused, and the route must not find it again by index.
//   4. A stack overflow is not reported by rt_wait: it happens in the running route (point 1). An overflow inside
//      runtime code that runs past the guard page ends the program, as today (core.c, overflow_signal).
//
// WHAT rt_wait DOES NOT DO: it knows nothing about tables. Who may wait after a change of a table is a
// rule of each caller, checked before it calls rt_wait (fetch: see `changed` in fetch.h). With one
// thread there is no lock to give up; should routes run in several threads one day, rt_wait_loop is the
// place to give it up and to take it back.

#endif
