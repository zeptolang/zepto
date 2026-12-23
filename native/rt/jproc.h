// The journal process: it writes the lines of the data file and makes them last, while the server goes on (jproc.c).
#ifndef ZEPTO_JPROC_H
#define ZEPTO_JPROC_H
#include "rt.h"

bool jproc_wanted(void); // ZEPTO_WORKERS is a number and not 0

// Forks the process if ZEPTO_WORKERS asks for it. Called before the data is read, so the process stays small. False: there
// is none, and the caller writes and syncs itself.
bool jproc_start(void);

// Lines belong to this file from here on, the first one at `size`; everything before, up to line `no`, is on the disk. Nothing
// may be on its way (jproc_settle), or it has failed.
void jproc_open(Str *path, i64 fd, i64 size, i64 no);

// Takes a line, whole. 0, or a negative errno if the file cannot take it (no room on the disk): the caller cuts the file, as
// when it writes itself. E_LOST: earlier lines are lost, and jproc_done will say so. E_GONE: there is no process (any more),
// everything that it had is in the file, and the caller writes this line itself.
enum { E_LOST = -3000, E_GONE = -3001 };
i64 jproc_put(const u8 *p, i64 n);

// The end of a turn of the server: the lines taken since the last call become one batch. no is the number of the last one.
void jproc_go(i64 no);

// The number of the last line that is on the disk, and the length of the file there. *err: 0, or why lines after it are
// lost, with *sync true if it was the fsync. After a loss jproc_forget, and jproc_open when the disk works again.
// If the process has died, the server has written the rest itself.
i64 jproc_done(i64 *size, i64 *err, bool *sync);

void jproc_forget(void);
void jproc_settle(void); // waits until nothing is on its way
void jproc_leave(void);  // the program ends at once: what was taken is still written
void jproc_stop(void);   // after jproc_settle: ends the process

// For the loop of the server: a file descriptor that can be read when there is news (-1: no process), and the question
// before it sleeps: true if lines are on their way, so that it will be woken.
i64 jproc_fd(void);
bool jproc_rest(void);
void jproc_news(void); // the descriptor was readable

i64 journal_sync_fd(i64 fd); // journal.c: fsync, 0 or a negative errno

// For the other processes of a service (workers.c):
i64 rt_fork(void);             // 0 in the new process, or a negative errno
bool two_sockets(i32 *s);      // two ends of one stream; no other program gets them
void ignore_signal(i64 sig);
void jproc_not_mine(void);     // in a process that is forked while there is one: lets go of it
void jproc_ends(i64 i, i64 pid); // when this program has ended, however that happens, the journal process ends that one, too. i: below 64; pid 0: nobody
#endif
