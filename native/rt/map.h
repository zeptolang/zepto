// The head of a map or a set: map.c makes and changes it, pack.c, parts.c and table.c look into it.
//
// It has four words, like that of a list, so that it can lie in a struct (compiler/ir/embed.zepto) or in the frame of a
// function; it holds no address of itself, so it may be moved. All that only a larger map needs lies with its entries.
#ifndef ZEPTO_MAP_H
#define ZEPTO_MAP_H
#include "desc.h"

typedef struct Map {
    union {
        struct {
            u32 count; // entries that are not removed; compiled programs read it (compiler/ir/gen.zepto: map_len)
            u32 gone;  // removed ones that still have their places between the others
        };
        u64 both;      // read and written as one where it is often done: a load of both waits for a store of one
    };
    union {
        struct {
            u64 *es;       // the entries, and in front of them their codes; 0 if there is no room for any
            union {
                u64 tags;  // of up to 8 entries: a byte for each of them (map.c: tag_of), 0 for a removed one or none
                u64 *far;  // of up to 16: where these bytes are, behind the entries
                u32 *idx;  // of more: the slots of the index
            };
        };
        u64 one[2];        // MAP_ONE: the only entry itself, its key and its value
    };
    union {
        u64 rest;  // the description of the keys and, in the bits that its address leaves free, the four below
        struct {
            u32 low;  // MAP_LARGE: there is an index; MAP_ONE: the entry lies in the head; MAP_FAR: the tags are behind the entries
            u16 high;
            u8 how;   // how keys are hashed and compared
            u8 more;  // MAP_PAIR, MAP_KEYS, MAP_VALUES, and from bit 3 on: room for so many entries, or with an index the logarithm of its slots
        };
    };
} Map;
_Static_assert(sizeof(Map) == 32, "header_words of compiler/ir/embed.zepto; tools/harness/rt.zepto (zx_keys) reads the first word and `rest`");

enum { MAP_LARGE = 1, MAP_ONE = 2, MAP_FAR = 4 };
enum { MAP_PAIR = 1, MAP_KEYS = 2, MAP_VALUES = 4 }; // MAP_PAIR: entries have values; MAP_KEYS, MAP_VALUES: they are ATOMIC

static inline i64 map_len(const void *m) { return (u32)((const Map *)m)->both; }
static inline Desc *map_kd(const Map *m) { return (Desc *)(m->rest & 0x0000fffffffffff8ull); }
static inline i64 map_kkind(const Map *m) { return m->more >> 1 & 1; }
static inline i64 map_vkind(const Map *m) { return m->more >> 2 & 1; }
static inline i64 map_places(const Map *m) { u64 b = m->both; return (i64)((u32)b + (b >> 32)); } // entries with the removed ones
static inline u64 *map_entries(Map *m) { // (both are read, so that no jump is needed: loops over maps ask for every entry)
    u64 *es = m->es, *one = m->one;
    return m->rest & MAP_ONE ? one : es;
}
bool map_is_gone(Map *m, i64 i); // entry i of so many is removed (map.c)
#endif
