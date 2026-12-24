// Several processes that serve one program (ZEPTO_WORKERS=N, N from 2 on):
//
//   main      the program itself. It alone changes data, runs `every`, streams and whatever waits, and goes on after serve()
//   readers   N - 1 of them. Each runs the loop of web.c too, but only routes that change nothing, on the last version that is on
//             the disk (view_look). A connection whose next request is for another route goes to main: its descriptor and what has been read
//   template  forked in serve() when the data is there and nobody has been served yet. It forks the readers, and another one for each
//             that dies: main itself has other globals, connections and suspended routes by then
//
// A reader cannot write to the tables, so its death breaks its own connections and nothing else. When main ends, all others do.
#ifndef ZEPTO_WORKERS_H
#define ZEPTO_WORKERS_H
#include "rt.h"

enum { WORKERS_MOST = 64 };
extern i64 worker_me; // 0: main, or nobody else serves. From 1 on: a reader
extern i64 workers_n; // how many serve; 0: this process alone, without all that is here


// Returns in main and in every reader. child: in each new process, first of all: it lets go of what is main's alone.
void workers_start(void (*child)(void));
void workers_stop(void); // main: the service stops. Readers end what they have begun, and nobody forks a new one
void rest_a_moment(void); // 20 ms
bool workers_left(void); // main: some have not ended yet
void workers_end(void);  // main: ends those that are left. Then all are gone, and the port is free
void workers_hello(void); // a reader: waits until main knows it. Before that it holds no version: if the template died now, nobody would take that back

// In a reader, while a route runs: throws the run away, and main runs the route. For what only one process can do right. Otherwise 0.
extern void (*rt_not_here)(bool room); // gc.c. room: because there was no memory for it
static inline void only_in_main(void) {
    if (rt_not_here) rt_not_here(false);
}

// The clock. A look at it tells a range: a second (now) or a millisecond (now_ms). All runs have an order: who is on version v comes before the
// change that made v + 1. So nobody on v may tell a range that begins after one that this change, or anything behind it, has told, and a
// reader that would have to leaves the route to main. Main says what it tells: before each look that it is about to look, then the last
// moment of the shortest range since this run went on; and each version says how late somebody on it may still look (Version.latest).
// A reader that looks more than once may only tell ranges that have a moment in common: its run stands at that moment.
// Model: tests/workers/clock.py. All in milliseconds.
void clock_before(void);              // before a look, in all processes
void clock_told(i64 first, i64 last); // after it: the range that is told. In a reader it may not return
i64 clock_latest(void);               // main, just before it publishes a version: for those who are still on the one before
void clock_done(void);                // main: the run has ended or waits, and what it has changed is published. A reader: a run begins
#ifdef ZEPTO_RUNTIME_TESTS
extern i64 clock_at; // in a reader: the moment of this run (rt_now), 0 if it has not looked
#endif

// Memory. The limit is for all of them together: each says what it holds, and rt_held has the sum of all. What a reader has got with the fork is
// not counted: it is main's until somebody writes to it. Who finds no room asks the others for what they do not need. If that is not enough,
// a reader leaves the route to main, and main refuses it.
i64 workers_bell(void);      // a descriptor: somebody asks. Each process can ring that of each other one, also while main hears nothing
void memory_rung(void);
void memory_next(void);      // before each request: there can be many until the bell is heard
void workers_run(bool on);   // a route goes on, or has ended or waits
void memory_turn(bool rests); // in each turn of the loop. rests: there was nothing to do for a whole second

enum { DID_ANSWER, DID_PASS, DID_LEAVE, DIDS }; // requests that this process has answered, given to another one, and begun in vain
#ifdef ZEPTO_RUNTIME_TESTS
void workers_did(i64 what);
#else
static inline void workers_did(i64 what) { (void)what; }
#endif

// Which routes take long (more than 5 ms), as their last run did, whoever ran it.
void workers_took(i64 route, i64 ns);
bool workers_long(i64 route);

// How many connections each has, so that the next one goes to who has few. main counts double: it has more to do.
void workers_count(i64 conns);
bool workers_least(void); // nobody has less than this process
void workers_came(i64 conns); // a reader: one that main has given it is counted now
i64 workers_reader(bool is_long); // main: the reader that gets the next one. For a long route there always is one, for others only one that is not in a route itself. 0: none

// Messages. For main, 0 is the template and 1 to workers_n - 1 are the readers; for a reader, 0 is main.
enum { MSG_CONN = 1, MSG_STOP, MSG_READER, MSG_HELLO, MSG_TOOK };
enum { CONN_POSTED = 1, CONN_MUST = 2, CONN_ROOM = 4 };
typedef struct Msg {
    i64 kind, n; // n bytes come with it
    i64 who;     // MSG_READER: the socket to this reader comes with it. MSG_TOOK: so many descriptors have arrived
    i64 served, t0, flags; // MSG_CONN: what web.c knows of the connection that comes with it. CONN_POSTED: the last request was a POST;
                           // CONN_MUST: main runs the next route itself; CONN_ROOM: because a reader had no memory for it
} Msg;

i64 peer_fd(i64 i);          // -1: there is none
void peer_new(i64 i, i64 fd); // the socket of a MSG_READER. The reader hears that main has it
// Never waits: what the socket does not take is kept. fd: a descriptor (or -1); from here on it belongs to the message.
void peer_send(i64 i, const Msg *m, i64 fd, const u8 *p);
bool peer_waits(i64 i);      // there is something left to send
bool peer_has_all(i64 i);    // there is not, and (macOS) no descriptor is on its way, so this process may end
void peer_flush(i64 i);
bool peer_read(i64 i);       // what there is. False: the other side has ended; what has come before can still be taken
bool peer_next(i64 i, Msg *m, i64 *fd, const u8 **p); // the next whole message. p is good until the next call for a peer
void reader_gone(i64 i);     // takes back what a dead reader held. No other one may have its number yet
void reader_alone(i64 i);    // main: the template is dead. If this reader is, too: does what the template did then
void peer_gone(i64 i);       // closes the socket and what was on its way
#endif
