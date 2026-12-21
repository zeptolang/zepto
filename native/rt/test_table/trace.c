// Runs a program and writes down, in order, the system calls that decide what is on the disk when an answer is sent:
//   trace LOG COMMAND...        (Linux on ARM64, one thread)
#include <elf.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ptrace.h>
#include <sys/uio.h>
#include <sys/user.h>
#include <sys/wait.h>
#include <unistd.h>

int main(int argc, char **argv) {
    FILE *log = fopen(argv[1], "w");
    pid_t p = argc > 2 ? fork() : -1;
    if (p == 0) {
        ptrace(PTRACE_TRACEME, 0, 0, 0);
        execv(argv[2], argv + 2);
        _exit(127);
    }
    int st, in = 0;
    waitpid(p, &st, 0);
    for (;;) {
        ptrace(PTRACE_SYSCALL, p, 0, 0);
        if (waitpid(p, &st, 0) < 0 || WIFEXITED(st) || WIFSIGNALED(st)) break;
        if (WSTOPSIG(st) != SIGTRAP || (in = !in) == 0) continue; // the return from a call
        struct user_regs_struct r;
        struct iovec v = {&r, sizeof r};
        ptrace(PTRACE_GETREGSET, p, (void *)NT_PRSTATUS, &v);
        const char *name = r.regs[8] == 64 ? "write" : r.regs[8] == 82 ? "fsync" : r.regs[8] == 46 ? "cut" : r.regs[8] == 38 ? "rename" : 0;
        if (!name) continue;
        char path[64], to[4096] = "";
        snprintf(path, sizeof path, "/proc/%d/fd/%d", (int)p, (int)r.regs[0]);
        if (r.regs[8] != 38 && readlink(path, to, sizeof to - 1) < 0) continue;
        fprintf(log, "%s %s\n", name, r.regs[8] == 64 && r.regs[0] == 1 ? "answer" : strrchr(to, '/') ? strrchr(to, '/') + 1 : "");
        fflush(log);
    }
    return WIFEXITED(st) ? WEXITSTATUS(st) : 1;
}
