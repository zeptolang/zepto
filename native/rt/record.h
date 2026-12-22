// Recording a run of a program, and playing it back (record.c, webplay.h).
//
// A program is one thread that takes everything it does not compute itself from a few functions: the clock, random
// values, the environment, files, fetch, and the server, which decides what runs next. A recording holds these values and
// decisions in the order in which they happened, and the data file as it was at the start. Played back, the same program
// does the same again, byte for byte. notes: wt/handoff/replay.md has the list of all sources of difference.
//
// With ZEPTO_RECORD=DIR a program records; without it every hook is one test of rec_on or rec_run, which are 0.
#ifndef ZEPTO_RECORD_H
#define ZEPTO_RECORD_H
#include "desc.h"
#include "fetch.h"
#include "rt.h"

enum { REC_WRITE = 1, REC_PLAY = 2 };
extern i64 rec_on;  // 0 (off), REC_WRITE or REC_PLAY
extern i64 rec_run; // the run whose program code is running: 1 is main, 2 and up are requests and `every`; 0: the server's code

void rec_start(void);  // before the program runs: reads the environment
void rec_finish(void); // the program ends by itself

// --- values that a program asks for; called only while rec_run is not 0 ---

enum { REC_TOKEN = 4, REC_HASH = 6, REC_CHECK = 7, REC_STDIN = 8 };
void rec_time(i64 *s, i64 *ns);           // what the clock gave; played back: what it gave then
Str *rec_known(int kind);                 // played back: the recorded text; recording: 0
Str *rec_token(i64 n);                    // the same for random_token(n)
void rec_salt(u8 *p);                     // played back, for a hash that is not in the recording: 16 bytes, always the same
void rec_text(int kind, Str *s);          // recording: keeps the text
void rec_failed(Str *why);                // played back: a run failed for a reason that nobody caught
void rec_wrote(const u8 *line, i64 n);    // a line goes to the data file
void rec_stored(const u8 *line, i64 n);   // it is there
Str *rec_sha(Str *s, Str *sum);           // before sha256 with sum 0: the recorded sum, or 0; after it with the sum
bool rec_env(Str *name, Str **v);         // played back: true, and the value
void rec_env_put(Str *name, Str *v);
List *rec_args(void);                     // played back only
enum { REC_READ = 1, REC_WRITE_FILE, REC_APPEND, REC_EXISTS, REC_ISDIR, REC_LIST, REC_MKDIR, REC_REMOVE, REC_CHMOD };
bool rec_file(int op, Str *path, Str *text, u64 *result);   // played back: true, and the result (or it fails as it did then)
void rec_file_put(int op, Str *path, i64 e, Str *text, u64 result); // e: an errno, or 0
_Noreturn void rec_path_fail(Str *path, i64 e); // files.c: fails as the functions of files do
Response *rec_fetch(Str *url, Str *method, Str *body, void *headers, f64 timeout, bool public);
Str *rec_memory(Str *why, Str **trace);   // fail(): a run found no memory. Played back: the text and the trace of then
void rec_room(void);                      // played back: a run that had failed so by now fails here


// --- the data file (journal.c) ---

i64 rec_io(i64 r);                // the result of a system call of the data file: a failure is kept, and comes again
void rec_bytes(u8 *p, i64 n);     // the random bytes in its header
bool rec_compact(void);           // before it is written anew. Played back, true: that failed then
void rec_compacted(Str *e);       // after it: 0, or why it failed (the old file goes on, and the program does not notice)
extern bool rec_opening;          // serve() is opening the data
extern bool rec_no_compact;       // the state of a running process is being opened: its counter comes afterwards

// --- the server (web.c) ---

Str *rec_serve(Str *data);        // before the data is opened; gives the folder to open
void rec_opened(void);            // after that
void rec_loop(void);              // the loop begins
void rec_loop_end(void);
void rec_turn(bool busy);         // at the end of a turn, when everything is on the disk
i64 rec_req(u64 conn, const u8 *head, i64 nhead, const u8 *body, i64 nbody, i64 flags); // the number of its run
i64 rec_every(i64 i);
void rec_enter(i64 now);          // a coroutine goes on
void rec_leave(void);
void rec_done(i64 rec, Str *why, bool every); // the code of the program has ended
void rec_unbegun(i64 rec, Str *why); // there was no memory to begin its route
void rec_left(bool full);         // the route is thrown away and runs again when its password is hashed; full: too many wait
void rec_again(void);
void rec_date(i64 *s);            // the second in a Date header
void rec_answering(i64 rec);
void rec_answer(i64 rec, i64 status, Str *wire);
void rec_sent(Str *payload);      // send() in a stream
void rec_step(i64 flags);         // send() and sleep() are over: 1 the stream ends, 2 it had begun, 4 with 500
void rec_sync(bool lost);
void rec_stop(void);              // SIGTERM
enum { REC_CLOSE = 1, REC_ERR = 2, REC_CHUNKED = 4, REC_BIG = 8, REC_UNKEPT = 16, REC_MASKED = 32 }; // flags of rec_req

// --- playing back; web.c drives it with these ---

enum { PLAY_END, PLAY_REQ, PLAY_EVERY, PLAY_RESUME, PLAY_SYNC, PLAY_STOP, PLAY_LOOP_END };
typedef struct PlayStep {
    i64 kind, run, index; // run as in rec_run
    const u8 *head, *body;
    i64 nhead, nbody, flags;
    bool lost;
} PlayStep;
void play_next(PlayStep *s);
extern void (*play_yield)(void);  // suspends the coroutine that runs; web.c sets it
bool play_ready(i64 rec);         // what the suspended run waits for is there
bool play_unsynced(i64 rec, bool answer); // the recorded one did not wait for the disk here
bool play_again(void);            // before a route runs: waits until its last run began. false: too many waited then
Str *play_unbegun(i64 rec);       // why the route did not begin, or 0
i64 play_step(Str *payload);      // instead of waiting in send() and sleep(): the flags of rec_step
void play_req_info(i64 rec, Str *method, Str *path, Str *route);
_Noreturn void play_differs(i64 rec, Str *what);

bool rec_fault(u64 addr); // core.c: a write into the recording failed (SIGBUS); true: go on
u64 rec_hash(const u8 *p, i64 n);
#ifdef ZEPTO_RUNTIME_TESTS
Str *env_(Str *name);
// A switch of the tests. A recording does not know of it, only of what it did.
static inline Str *test_switch(Str *name) {
    i64 run = rec_run;
    rec_run = 0;
    Str *v = rec_on == REC_PLAY ? 0 : env_(name);
    rec_run = run;
    return v;
}
#endif
#endif
