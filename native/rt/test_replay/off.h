// For tests that hold single files of the runtime without record.c: recording is off, and nothing else is ever called.
#include "../record.h"
i64 rec_on, rec_run;
bool rec_opening, rec_no_compact;
i64 rec_io(i64 r) { return r; }
#define REC_OFF { __builtin_trap(); }
void rec_start(void) REC_OFF
void rec_finish(void) REC_OFF
void rec_time(i64 *s, i64 *ns) { (void)s, (void)ns; __builtin_trap(); }
void rec_date(i64 *s) { (void)s; __builtin_trap(); }
Str *rec_known(int kind) { (void)kind; __builtin_trap(); }
void rec_salt(u8 *p) { (void)p; __builtin_trap(); }
Str *rec_token(i64 n) { (void)n; __builtin_trap(); }
void rec_text(int kind, Str *s) { (void)kind, (void)s; __builtin_trap(); }
void rec_failed(Str *why) { (void)why; __builtin_trap(); }
void rec_wrote(const u8 *line, i64 n) { (void)line, (void)n; __builtin_trap(); }
Str *rec_sha(Str *s, Str *sum) { (void)s, (void)sum; __builtin_trap(); }
bool rec_env(Str *name, Str **v) { (void)name, (void)v; __builtin_trap(); }
void rec_env_put(Str *name, Str *v) { (void)name, (void)v; __builtin_trap(); }
List *rec_args(void) REC_OFF
bool rec_file(int op, Str *path, Str *text, u64 *result) { (void)op, (void)path, (void)text, (void)result; __builtin_trap(); }
void rec_file_put(int op, Str *path, i64 e, Str *text, u64 result) { (void)op, (void)path, (void)e, (void)text, (void)result; __builtin_trap(); }
Response *rec_fetch(Str *url, Str *method, Str *body, void *headers, f64 timeout, bool public) { (void)url, (void)method, (void)body, (void)headers, (void)timeout, (void)public; __builtin_trap(); }
Str *rec_memory(Str *why, Str **trace) { (void)why, (void)trace; __builtin_trap(); }
void rec_stored(const u8 *line, i64 n) { (void)line, (void)n; __builtin_trap(); }
bool rec_compact(void) REC_OFF
void rec_compacted(Str *e) { (void)e; __builtin_trap(); }
void rec_bytes(u8 *p, i64 n) { (void)p, (void)n; __builtin_trap(); }
