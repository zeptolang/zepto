// What start.c gives a program of tests that zc has started in memory: its first argument, the name of the program, points to this.
#ifndef ZEPTO_START_H
#define ZEPTO_START_H
#include "rt.h"

#define AGAIN_MARK "--\0in memory\0\1\2\3" // 16 bytes
typedef struct Again {
    char mark[16];
    void (*begin)(char **envp, const char *var); // does not return
} Again;
#endif
