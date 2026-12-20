// fetch: the HTTP client of a Zepto program. This file is the border between three parts:
//   1. what the compiler calls (fetch_, fake_fetch_);
//   2. what the event loop of serve() gives, so that other routes run while one waits (rt_fetch_loop);
//   3. what carries the bytes (Wire): plain TCP now, TLS later, under the same HTTP client.
// fetch.c is the HTTP client, dns.c finds the addresses of a name. Both wait in one place only:
// rt_fetch_loop.wait, or poll() when no loop has been set.
#ifndef ZEPTO_FETCH_H
#define ZEPTO_FETCH_H
#include "rt.h"

// ---------------------------------------------------------------------------------------------
// 1. What the compiler calls
// ---------------------------------------------------------------------------------------------
//
// The prelude of web.go already gives the defaults, so the generator only lowers two built-ins:
//
//   __fetch(url, method, body, headers, timeout)           -> fetch_       (timeout, a float, is in d0)
//   __fake_fetch(prefix, body, status, type, headers)      -> fake_fetch_  (no result)
//
// headers is a {str: str} (map.c). The result is a new Response of the program, field by field in the
// order of webPrelude: {body, status, type, headers}, so it needs no conversion. Any status is a
// result; everything else is a fail() that `try` catches, with the text of the Go build.
typedef struct Response {
    Str *body;
    i64 status;
    Str *type;
    void *headers; // {str: str}
} Response;

Response *fetch_(Str *url, Str *method, Str *body, void *headers, f64 timeout);
void fake_fetch_(Str *prefix, Str *body, i64 status, Str *type, void *headers);

// For a native `zepto test`: call rt_fetch_test() before every test. From then on fetch_ reaches no
// network and answers from fake_fetch_; the fakes of the test before are forgotten. Without this call
// fake_fetch_ fails with "fake_fetch works only in `zepto test`".
void rt_fetch_test(void);

// ---------------------------------------------------------------------------------------------
// 2. What the event loop gives
// ---------------------------------------------------------------------------------------------
//
// web_serve fills rt_fetch_loop before it runs the first route:
//
//     rt_fetch_loop.wait = web_wait;
//     rt_fetch_loop.changed = web_changed;
//
// (assign in code, not in an initializer: the image may not hold pointers). While `wait` is 0, as in
// a program without serve, in main before serve and in tests, fetch blocks the whole program in poll().

enum { WAIT_READ = 1, WAIT_WRITE = 2 };

typedef struct FdWait {
    i64 fd;
    i64 want;  // WAIT_READ, WAIT_WRITE or both
    i64 ready; // written by wait(): which of them came; an error or a hang-up of the fd counts as all of `want`
} FdWait;

enum { FETCH_MAX_WAIT = 4 }; // a fetch waits for at most this many descriptors at once (two connections, or two DNS questions)

typedef struct FetchLoop {
    // wait: "until one of these n descriptors is ready, or ms milliseconds have gone by".
    // It suspends the route that calls it and lets the loop run others. It returns the number of
    // descriptors with ready != 0, 0 when the time is over, or -1 when the program is about to end and
    // the route should give up.
    //   - Coming back too early is always allowed (ready all 0, or ready though nothing can be read):
    //     fetch looks at its own clock and asks again. Coming back late only makes a timeout late.
    //   - ms is 0 or more. fetch always gives a limit, never "forever".
    //   - The descriptors are sockets of fetch: non-blocking, never one of the server's, and only in the
    //     loop's set during this call. fetch may close a descriptor right after wait() returns, and the
    //     number is then used again by the next accept(). So register them when wait() starts and take
    //     all n of them out of epoll/kqueue before it returns (EPOLLONESHOT alone is not enough: the
    //     entry stays and a later EPOLL_CTL_ADD fails with EEXIST; for kqueue EV_ONESHOT plus EV_DELETE
    //     of the others). Level-triggered.
    //   - w points into the stack of the route: it stays valid while the route is suspended.
    i64 (*wait)(FdWait *w, i64 n, i64 ms);

    // changed: has the route that runs now changed a table (runtime/web.go: currentRun() != nil &&
    // changed(), that is len(tx.undo) > 0 || len(tx.changed) > 0)? May be 0 while there are no tables.
    // fetch_ asks once, before anything else, and fails with "fetch must come before the first change
    // to a table: call fetch first, then change rows". The failure ends the route like any other error,
    // so its changes are undone. It is asked in `zepto test` too, where fetch does not wait.
    // Outside of a route (main, a test) it must give 0.
    i64 (*changed)(void);
} FetchLoop;

extern FetchLoop rt_fetch_loop;

// THE RULE ABOUT TABLES, AND WHAT HAPPENS DURING wait()
//
// Other routes run inside wait() and nowhere else in fetch. fetch_ has made sure before that the route
// has changed no table, so there is no half-done change that others could see, nothing to undo and
// nothing to write into the journal: the state of the transaction is empty when wait() is entered and
// must be empty again when it returns. With one thread there is no lock to give up. If routes run in
// several threads later, wait() is the place to give up the lock and to take it back before returning.
//
// Rows can have changed or gone when fetch_ returns. SPEC tells the program to read them again; the
// runtime does nothing about it. It must not crash, though: a route may hold a row, or stand in the
// middle of `for row in T.all()`, across a fetch. Rows and lists live in the collected heap, so what a
// suspended route points to stays alive (next point) and is at worst out of date.
//
// What the loop has to keep for a suspended route (as of web.c at deedbc6, one route at a time on the
// stack of the server):
//   - its stack. Either each route runs on a stack of its own, or routes run in threads. fetch and dns
//     keep their large buffers in rt_alloc, not on the stack (the depth is measured by the tests, see
//     native/rt/test_fetch/README at the top of run.sh).
//   - the collector must read the stacks and the saved registers of all suspended routes as roots
//     (gc.c reads one range from sp to stack_top now). Everything fetch holds is reachable from there.
//   - the globals that belong to the route that runs: rt_try_top, rt_route_frame, rt_route_trace,
//     rt_trace_stop, rt_fail_status, rt_fail_has, rt_caught_status, rt_caught_has (core.c), rt_arena_on
//     (gc.c), rt_stack_limit and the bounds stack_lo/stack_hi (core.c). Save them when wait() starts,
//     put them back before it returns.
//   - in web.c: work(idx) and on_read(idx) hold the index of a connection across the route, and
//     conn_close moves the others. After a wait the index must be looked up again. A connection whose
//     route waits must not start a second request that came behind the first one, and its deadline
//     (ReadTimeout, idle) must not close it.
//
// THE MEMORY OF THE REQUEST. A chunk of the arena is given back by the collector when nothing points into
// it, never reset, so requests that take turns in one chunk are safe: nothing has to be done but to
// save rt_arena_on as above. If chunks are reset one day, a route that waits needs chunks of its own.
// fetch itself allocates everything with the arena as it finds it; only what outlives the request (fakes)
// is allocated with rt_arena_on switched off.
//
// WHEN THE CLIENT OF THE ROUTE GOES AWAY: nothing. As in the Go build the fetch goes on, the route runs
// to its end and its changes are stored; only the answer is thrown away. (The other service may have
// acted on the request already.) So the connection's entry must outlive the route or the route must be
// told apart from it.
//
// WHEN THE SERVICE STOPS (SIGTERM): as in the Go build, routes that wait get the second that all running
// requests get (web.c: stop_at), so the loop keeps turning for them. After that the program ends, with
// the routes where they are; they have changed no table. wait() may return -1 instead: fetch closes its
// descriptors and fails with "fetch URL: the service stops", which unwinds the route.

// ---------------------------------------------------------------------------------------------
// 3. What carries the bytes
// ---------------------------------------------------------------------------------------------
//
// fetch.c opens the TCP connection itself (addresses, time limits, fallback from IPv6 to IPv4) and then
// speaks HTTP through a Wire. The one place that chooses the kind is wire_choose in fetch.c: there
// https:// fails today with "native: fetch with https is not supported yet", and there a TLS library
// sets its four functions.
//
// All functions are non-blocking and never wait. What cannot go on says what it needs, and fetch waits
// for that on w->fd and calls the same function again with the same arguments. TLS may need to write in
// order to read and the other way round, so any function may give either of them.
enum {
    WIRE_WANT_READ = -100001,  // call again when fd can be read
    WIRE_WANT_WRITE = -100002, // call again when fd can be written
    WIRE_FAILED = -100003,     // the error is the text in w->why
    // any other negative value is an errno (-ECONNRESET ...), as sys.h gives it
};

typedef struct Wire Wire;
struct Wire {
    i64 fd;      // connected, non-blocking; closed by close()
    Str *host;   // the name in the address, without brackets and port: for SNI and the check of the certificate
    void *state; // of the library; must come from rt_alloc, or be freed in close()
    Str *why;    // see WIRE_FAILED
    i64 (*start)(Wire *w);                          // after connect: the handshake. 0 when done
    i64 (*read)(Wire *w, u8 *p, i64 n);             // bytes read (n > 0), 0 at an orderly end (TLS: only after close_notify)
    i64 (*write)(Wire *w, const u8 *p, i64 n);      // bytes taken, 1 to n; the rest is given again
    void (*close)(Wire *w);                         // once, also after an error; may try to send close_notify, must not wait
};

#endif
