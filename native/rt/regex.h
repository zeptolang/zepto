// The regular expressions of rules such as str(3..20, "[a-z0-9]+") (regex.c).
#ifndef ZEPTO_REGEX_H
#define ZEPTO_REGEX_H
#include "rt.h"

#ifndef ZEPTO_RT_VISIBLE
#pragma GCC visibility push(hidden)
#endif

// prog is the pattern as the compiler has translated it (the format is described in regex.c).
i64 rt_regex(Str *prog, Str *s);                // 1 if the pattern matches all of s
Str *rule_pattern(Str *s, Str *prog, Str *msg); // 0 if it does, otherwise msg ("must match ...")

#ifndef ZEPTO_RT_VISIBLE
#pragma GCC visibility pop
#endif
#endif
