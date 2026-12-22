// Runs a program, and what it forks, and writes down, in order, the system calls that decide what is on the disk when an answer
// is sent:   trace LOG COMMAND...        (Linux on ARM64, each process with one thread)
// An fsync is written down when it returns, the others when they begin.
#include <elf.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ptrace.h>
#include <sys/uio.h>
#include <sys/user.h>
#include <sys/wait.h>
#include <unistd.h>

enum { CUT = 46, WRITE = 64, PWRITE = 68, FSYNC = 82, RENAME = 38 };

typedef struct { pid_t p; int in, fd; } Process; // in: it is in a call, on the descriptor fd

static Process *process(pid_t p) {
    static Process known[16];
    int i = 0;
    while (i < 15 && known[i].p && known[i].p != p) i++;
    known[i].p = p;
    return &known[i];
}

int main(int argc, char **argv) {
    FILE *log = fopen(argv[1], "w");
    pid_t first = argc > 2 ? fork() : -1, p;
    if (first == 0) {
        ptrace(PTRACE_TRACEME, 0, 0, 0);
        execv(argv[2], argv + 2);
        _exit(127);
    }
    int st, end = 1;
    waitpid(first, &st, 0);
    ptrace(PTRACE_SETOPTIONS, first, 0, PTRACE_O_TRACESYSGOOD | PTRACE_O_TRACEFORK | PTRACE_O_TRACECLONE | PTRACE_O_EXITKILL);
    ptrace(PTRACE_SYSCALL, first, 0, 0);
    while ((p = waitpid(-1, &st, __WALL)) > 0) {
        if (WIFEXITED(st) || WIFSIGNALED(st)) {
            if (p != first) continue;
            end = WIFEXITED(st) ? WEXITSTATUS(st) : 1;
            continue; // the others may still write
        }
        int sig = WSTOPSIG(st);
        if (sig != (SIGTRAP | 0x80)) { // a signal for the program, or news about a fork
            ptrace(PTRACE_SYSCALL, p, 0, sig == SIGTRAP || sig == SIGSTOP ? 0 : sig);
            continue;
        }
        Process *x = process(p);
        x->in = !x->in;
        struct user_regs_struct r;
        struct iovec v = {&r, sizeof r};
        ptrace(PTRACE_GETREGSET, p, (void *)NT_PRSTATUS, &v);
        int c = (int)r.regs[8];
        if (x->in) x->fd = (int)r.regs[0]; // when it returns the result is there
        const char *name = c == WRITE || c == PWRITE ? "write" : c == FSYNC ? "fsync" : c == CUT ? "cut" : c == RENAME ? "rename" : 0;
        char path[64], to[4096] = "";
        snprintf(path, sizeof path, "/proc/%d/fd/%d", (int)p, x->fd);
        if (name && x->in == (c != FSYNC) && (c == RENAME || readlink(path, to, sizeof to - 1) > 0)) {
            fprintf(log, "%s %s\n", name, c == WRITE && x->fd == 1 ? "answer" : strrchr(to, '/') ? strrchr(to, '/') + 1 : "");
            fflush(log);
        }
        ptrace(PTRACE_SYSCALL, p, 0, 0);
    }
    return end;
}
