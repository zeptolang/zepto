// TLS for fetch: the border between the runtime and the TLS blob (native/tls: rustls in Rust, built
// once by native/tls/build.sh). The blob is a separate image that the compiler puts only into programs
// that use fetch. fetch.c knows only tls_wire.
//
// tls.c   loads the blob, gives it memory, random numbers and the time, carries its bytes through the
//         socket (struct Wire in fetch.h) and puts its errors into words;
// roots.c says who is trusted: the roots of the system, or on macOS the system itself.
#ifndef ZEPTO_TLS_H
#define ZEPTO_TLS_H
#include "fetch.h"
#include "rt.h"

// Sets the four functions of a connection that speaks TLS to w->host. Fails (with fail()) in a program
// without the blob.
void tls_wire(Wire *w);

// ---------------------------------------------------------------------------------------------
// What the linker of the compiler gives (native/tls/README.md, "For the linker")
// ---------------------------------------------------------------------------------------------

typedef struct TlsLink {
    u8 *image; // where offset 0 of the blob is in memory; a multiple of 4 KB
    // macOS: dlopen and dlsym of libSystem, as dyld binds them; through them the runtime asks the system
    // whether it trusts a server. 0 on Linux.
    void *(*dlopen)(const char *path, int mode);
    void *(*dlsym)(void *lib, const char *name);
} TlsLink;

// Called once at the start of a program that uses fetch, before its own code. l stays valid for ever.
void rt_tls_link(const TlsLink *l);

// ---------------------------------------------------------------------------------------------
// The blob
// ---------------------------------------------------------------------------------------------

// At offset 0 (native/tls/blob.ld). All numbers are offsets from there.
typedef struct TlsImage {
    u64 magic;                   // "ZTLTSB01"
    u32 relr, relr_end;          // the words to which the address of the image must be added
    u32 data, const_end;         // [data, const_end) is written by that and never again
    u32 file_end, data_end;      // the end of the file; from there to data_end zero bytes
    u32 init, version;           // and the functions below
    u32 roots_new, roots_add, config_new, config_free;
    u32 new, free, space, fed, out, sent, read, write, close, error;
} TlsImage;

// What the blob asks for (native/tls/src/host.rs: Host).
typedef struct TlsHost {
    void *(*alloc)(u64 n, u64 align);
    void (*free)(void *p, u64 n, u64 align); // as they were given to alloc
    void (*random)(u8 *p, u64 n);
    i64 (*now)(void);
    void (*die)(const u8 *p, u64 n);
    u64 hwcap;
} TlsHost;

// The state a connection is in, as bits (native/tls/src/conn.rs).
enum { TLS_READY = 1, TLS_ENDED = 2, TLS_FAILED = 4, TLS_PLAIN = 8, TLS_OUT = 16 };

// Why it failed (native/tls/src/errors.rs). TLS_SYSTEM and TLS_REVOKED come only from roots.c.
enum {
    TLS_EXPIRED = 1, TLS_NOT_YET, TLS_WRONG_NAME, TLS_UNKNOWN_ISSUER, TLS_SELF_SIGNED, TLS_NOT_A_CA, TLS_CONSTRAINTS,
    TLS_PURPOSE, TLS_BLOCKED, TLS_WEAK, TLS_BAD_SIGNATURE, TLS_BAD_CERTIFICATE, TLS_CA_AS_SERVER, TLS_SYSTEM, TLS_REVOKED,
    TLS_NOT_TLS = 20, TLS_OLD_VERSION, TLS_NOTHING_IN_COMMON, TLS_DAMAGED, TLS_ALERT, TLS_NO_HTTP11, TLS_PROTOCOL,
    TLS_CLIENT_CERTIFICATE,
};

typedef struct TlsPiece { // a certificate (DER)
    const u8 *p;
    u64 n;
} TlsPiece;

// ---------------------------------------------------------------------------------------------
// Between tls.c and roots.c
// ---------------------------------------------------------------------------------------------

// The roots of the system from its files: add() is called with every certificate. Returns how many it took,
// or -1 and the reason in *why when there is not one.
i64 roots_read(bool (*add)(const u8 *der, i64 n), Str **why);

// A number for the state of all those files. Another number: read them again.
u64 roots_stamp(void);

// Does this program ask the system (macOS without SSL_CERT_FILE and SSL_CERT_DIR) instead of reading files?
bool roots_system(void);

// macOS: does the system trust this chain (the server's certificate first) for this name? 0, or one of
// the numbers above. Needs roots_system_open before, which says in *why what is missing.
u32 roots_system_check(const TlsPiece *chain, i64 n, Str *host);
bool roots_system_open(const TlsLink *l, Str **why);
i64 roots_system_status(void); // the number macOS gave for the last refusal

// Keys of authorities that nobody should trust any more: SHA-256 of the SubjectPublicKeyInfo.
extern const u8 tls_blocked[][32];
extern const i64 tls_blocked_n;

extern i64 tls_live_bytes, tls_live_heaps; // for tests: what the library has from the system now

#endif
