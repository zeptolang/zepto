// What the fuzzers share: memory with red zones in place of gc.c, and a simulated Linux (host.c).
#ifndef HOST_H
#define HOST_H
#include "desc.h"
#include "rt.h"

// Runs f(arg) as the runtime runs a program: with memory that is freed afterwards, so that whatever is used
// too late is found by ASan. A `fail` ends f; its message is returned (0: none), valid until the next host_run.
Str *host_run(void (*f)(void *), void *arg);
extern u64 host_live, host_peak; // bytes allocated now, and at most, in this host_run
_Noreturn void host_bug(const char *what); // a finding that no sanitizer reports

// The network: one client. Its bytes are data[0..n); up to `arrived` the server can read them.
typedef struct Client {
    const u8 *data;
    i64 n, arrived, taken;
    bool ends;    // the client shuts its side after the last byte
    i64 accepts;  // bytes the client takes of an answer at a time (0: no limit)
    u8 *out;      // what the server has sent
    i64 nout, capout, room;
    bool closed;
} Client;
extern Client client;
extern i64 sim_ns; // the simulated clock
extern i64 (*sim_poll)(void *events, i64 max, i64 ms); // epoll_pwait of the server's loop
extern u32 sim_interest; // the events the server waits for on the client's connection
extern u64 sim_tag;      // and what it gave epoll for it
enum { SIM_LISTEN = 90, SIM_EPOLL = 91, SIM_SIGNAL = 92, SIM_CONN = 100 };
#endif
