// What files.c offers to others that work with files (journal.c). Calls return a negative errno when they fail.
#ifndef ZEPTO_FILES_H
#define ZEPTO_FILES_H
#include "rt.h"
#include "sys.h"

enum { E_INTR = 4, E_NOENT = 2, E_INVAL = 22, E_NOTDIR = 20 }; // the same numbers on both systems

// open flags differ between the systems: oflags(L_..., D_...)
enum { L_WRONLY = 1, L_RDWR = 2, L_CREAT = 0x40, L_TRUNC = 0x200, L_APPEND = 0x400, L_CLOEXEC = 0x80000 };
enum { D_WRONLY = 1, D_RDWR = 2, D_CREAT = 0x200, D_TRUNC = 0x400, D_APPEND = 0x8, D_CLOEXEC = 0x1000000 };
static inline i64 oflags(i64 l, i64 d) { return rt_os == 0 ? l : d; }

Str *rt_errno_text(i64 e);
const char *rt_errno_name(i64 e);
const char *cpath(Str *p); // with a NUL at the end, or 0 if the path holds a NUL
i64 sys_open(const char *p, i64 flags, i64 mode);
void sys_close(i64 fd);
Str *rt_read_to_end(i64 fd, i64 first, i64 *e);
i64 sys_unlink(const char *p);
i64 sys_rmdir(const char *p);
void make_dirs(Str *path, i64 mode); // os.MkdirAll; fails with "path: text"
#endif
