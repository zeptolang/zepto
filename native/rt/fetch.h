// fetch: the HTTP client of a Zepto program. This file is the border:
//   1. what the compiler calls (fetch_, fake_fetch_);
//   2. what the part with the tables gives (rt_fetch_changed), and what fetch means for a route;
//   3. what carries the bytes (Wire): plain TCP now, TLS later, under the same HTTP client.
// fetch.c is the HTTP client, dns.c finds the addresses of a name. Both wait only through rt_wait
// (wait.h), so other routes run meanwhile; there is no event loop and no switching of stacks here.
#ifndef ZEPTO_FETCH_H
#define ZEPTO_FETCH_H
#include "rt.h"
#include "wait.h"

// ---------------------------------------------------------------------------------------------
// 1. What the compiler calls
// ---------------------------------------------------------------------------------------------
//
// The prelude of web.go already gives the defaults, so the generator only lowers two built-ins:
//
//   __fetch(url, method, body, headers, timeout, public)   -> fetch_       (timeout, a float, is in d0; public: 0 or 1)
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

Response *fetch_(Str *url, Str *method, Str *body, void *headers, f64 timeout, i64 public);
void fake_fetch_(Str *prefix, Str *body, i64 status, Str *type, void *headers);

// For a native `zepto test`: call rt_fetch_test() before every test. From then on fetch_ reaches no
// network and answers from fake_fetch_; the fakes of the test before are forgotten. Without this call
// fake_fetch_ fails with "fake_fetch works only in `zepto test`".
void rt_fetch_test(void);

// ---------------------------------------------------------------------------------------------
// 2. fetch in a route
// ---------------------------------------------------------------------------------------------
//
// rt_fetch_changed: has the route that runs now changed a table (runtime/web.go: currentRun() != nil &&
// changed(), that is len(tx.undo) > 0 || len(tx.changed) > 0)? Set by an assignment in code when serve
// or a test starts; 0 while there are no tables. Outside of a route it must give 0.
// fetch_ asks once, before anything else, also in `zepto test`, and fails with "fetch must come before
// the first change to a table: call fetch first, then change rows". That ends the route like any other
// error, so its changes are undone.
extern i64 (*rt_fetch_changed)(void);

// rt_fetch_stored: waits until every change that the route can have seen is on the disk, before fetch writes its first
// byte: no other service may hear of an order that is gone after a power cut. Set by serve, 0 without. False if such a
// change was lost, or if the service stops: then fetch fails with rt_wait_why.
extern bool (*rt_fetch_stored)(void);

// TABLES. Because of that rule a route that waits in fetch has changed nothing: there is no half-done
// change that others could see, and the state of the transaction is empty when fetch_ waits and must be
// empty again when it goes on. Rows can have changed or gone when fetch_ returns. SPEC tells the program
// to read them again; the runtime does nothing about it, but it must not crash: a route may hold a row,
// or stand in the middle of `for row in T.all()`, across a fetch. Rows live in the collected heap, so
// what a suspended route points to stays alive and is at worst out of date.
//
// MEMORY. fetch allocates with rt_alloc as it finds it, in the arena of the request when that is on: it
// relies on the requirement in wait.h that every unfinished request has an arena of its own, saved and
// restored with its stack. What outlives the request (the fakes, kept connections, the text of
// /etc/hosts and /etc/resolv.conf) is allocated with rt_arena_on switched off.
//
// WHO ENDS A WAITING ROUTE, HOW MANY MAY WAIT: see DECISIONS in wait.h.
//
// WHEN THE CLIENT OF THE ROUTE GOES AWAY: nothing. As in the Go build the fetch goes on, the route runs
// to its end and its changes are stored; only the answer is thrown away (the other service may have
// acted on the request already). So rt_wait must not give -1 for that.
//
// WHEN THE SERVICE STOPS (SIGTERM): as in the Go build, routes that wait get the second that all running
// requests get (web.c: stop_at), so the loop keeps turning for them; then the program ends with the
// routes where they are. rt_wait gives -1 for the routes still paused then (wait.h): fetch closes its
// descriptors and fails with "fetch URL: " and rt_wait_why, which unwinds the route.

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
// order to read and the other way round, so start, read and write may give either of them at any moment.
// A library without sockets of its own (rustls as a state machine) reads and writes fd inside these
// functions and keeps its buffers in `state`. https:// never falls back to http.
enum {
    WIRE_WANT_READ = -100001,  // call again when fd can be read
    WIRE_WANT_WRITE = -100002, // call again when fd can be written
    WIRE_FAILED = -100003,     // the error is the text in w->why
    WIRE_CUT = -100004,        // read: the other side ended without saying so (TLS: no close_notify). Not an
                               // orderly end: a body that has no length of its own may have been cut off, and
                               // fetch fails with "unexpected EOF" instead of giving half an answer
    // any other negative value is an errno (-ECONNRESET ...), as sys.h gives it
};

typedef struct Wire Wire;
struct Wire {
    i64 fd;      // connected, non-blocking; closed by close()
    Str *host;   // the name in the address, without brackets and port: for SNI and the check of the certificate
    void *state; // of the library, freed in close(), which fetch calls exactly once. The connection may be kept for a
                 // later request of another route (fetch.c, pool), and the struct is copied then: so state is either
                 // outside the collector or allocated with rt_arena_on switched off
    Str *why;    // see WIRE_FAILED
    i64 (*start)(Wire *w);                          // after connect: the handshake. 0 when done
    i64 (*read)(Wire *w, u8 *p, i64 n);             // bytes read (n > 0), 0 at an orderly end (TLS: only after close_notify, else WIRE_CUT)
    i64 (*write)(Wire *w, const u8 *p, i64 n);      // bytes taken, 1 to n; the rest is given again
    void (*close)(Wire *w);                         // once, also after an error; may try to send close_notify, must not wait
};

// ---------------------------------------------------------------------------------------------
// Between fetch.c and dns.c
// ---------------------------------------------------------------------------------------------

typedef struct NetAddr {
    u8 ip[16]; // IPv4 in the first four bytes; an IPv4 address written as IPv6 (::ffff:1.2.3.4) counts as IPv4
    i64 v6;
    i64 scope; // 3 in fe80::1%3
    i64 none;  // there was no address, as in http://:80/: this computer (0.0.0.0), shown as ":80"
} NetAddr;

enum { NET_TIMEOUT = -200001, NET_STOP = -200002 }; // the time is over; rt_wait said to give up

i64 net_wait(FdWait *w, i64 n, i64 until); // rt_wait up to the time until (of rt_now): as rt_wait, or NET_STOP
i64 net_socket(i64 v6, bool udp);          // non-blocking, closed on exec, without SIGPIPE; or a negative errno
void net_close(i64 fd);
i64 net_connect(i64 fd, NetAddr *a, i64 port); // 0, or a negative errno; see net_pending
bool net_pending(i64 r);                       // the connection is being made (EINPROGRESS)
i64 net_connected(i64 fd);                     // 1 when connect() has done its work, 0 not yet, or a negative errno
i64 net_send(i64 fd, const u8 *p, i64 n);
bool net_would_block(i64 r);
Str *net_local(i64 fd);                           // "127.0.0.1:51234": the address of this side,
Str *net_remote(i64 fd);                          // and of the other one
i64 net_parse_ip(const u8 *p, i64 n, NetAddr *a); // 1, 0: no address, -1: one with the name of an interface (fe80::1%en0)
Str *net_show(NetAddr *a, i64 port);              // "127.0.0.1:80", "[::1]:80"
const char *net_refused(NetAddr *a, bool public); // why fetch does not connect to a, or 0

// The addresses of a name, best first (at most DNS_MAX): their number, or 0 and the reason in *why
// ("lookup x.test on 127.0.0.1:53: no such host"), or NET_TIMEOUT or NET_STOP.
enum { DNS_MAX = 32 };
i64 dns_lookup(Str *name, i64 until, NetAddr *out, Str **why);

// For tests: other files than /etc/resolv.conf and /etc/hosts (0: the usual ones).
extern const char *dns_resolv_conf, *dns_hosts;

#endif
