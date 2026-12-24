// The limit for the memory of the program: limit.c says how much, gc.c counts and refuses.
#ifndef ZEPTO_LIMIT_H
#define ZEPTO_LIMIT_H
#include "rt.h"

// For all, for one request, and where the tables stop growing; small until somebody has to know them (rt_limit_look).
extern u64 rt_limit, rt_limit_one, rt_limit_grow;
extern bool rt_in_route; // web.c: true while a route runs
void rt_limit_init(void);          // at the start: ZEPTO_MEMORY
bool rt_limit_look(void);          // finds the limits if that is not done yet; false if they do not change
extern Str *(*rt_full_because)(void); // the whole text when there is no memory, or 0: the usual one (view.c)
Str *rt_limit_text(void);          // "ZEPTO_MEMORY=512M", or "18 GB: 75% of ..."
extern Str *rt_limit_words;       // in a playback: what rt_limit_text says instead
bool rt_limit_is_off(void);
Str *rt_size_text(u64 bytes);      // "384 MB"
bool rt_is_no_memory(Str *msg);    // an error of gc.c: then nothing is wrong with what was being read

// gc.c
extern u64 rt_held;      // what the heap, the requests and the tables have from the system
extern void (*rt_others)(u64 more); // gc.c: brings what other processes hold in it up to date; 0 if there are none
bool rt_room(u64 bytes); // room for so much more of the tables? It may run a collection.
bool rt_room_to_grow(void);
bool rt_room_to_serve(void); // is enough left for requests, once the data has been read?
bool rt_plenty(u64 bytes); // so much that rt_alloc(bytes) succeeds? For what can also do with less, only slower. It may run a collection
// Who asks for memory from now on; with full memory each has another right (gc.c). It is the program at first.
enum { RT_PROGRAM, RT_READS, RT_STORES, RT_SERVER }; // the program or an `every`; a route for GET or HEAD; any other route; the server
void rt_gc_for(int who);
bool rt_room_to_answer(void); // may an answer that is ready be written with rt_reserve?
u64 rt_made(void);       // bytes of all blocks that were ever made, about
_Noreturn void rt_no_memory(void); // a table found none: fails with what they hold and the limit
// While it is on, the program may go beyond the limit: for the few KB that it takes to say what is wrong, and to end or take
// back the change of one row, which must not stop halfway. An error ends it.
bool rt_reserve(bool on);

// May a new or a larger row stay? Everything else that tables need, such as what a delete remembers, has more room.
static inline bool rt_may_grow(void) { return __builtin_expect(rt_held <= rt_limit_grow, 1) || rt_room_to_grow(); }
#endif
