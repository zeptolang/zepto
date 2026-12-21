// Who a program trusts when it speaks to https://.
//
// Linux, and macOS when one of the two variables is set: the certificates in files, exactly as Go's
// crypto/x509 looks for them (root.go: loadOnDiskRoots). The first file that can be read, and besides it
// every file of the folders. SSL_CERT_FILE names another file instead of the usual ones, SSL_CERT_DIR
// other folders (separated by ":"). If there is not one certificate, fetch fails: there is no way to go on
// without a check, and no list of roots is hidden in the program, because it would grow old unseen.
//
// macOS otherwise: the system itself is asked (SecTrust), as the Go build does it. No file on the disk
// says all it knows:
//   - /etc/ssl/cert.pem is a list of its own (macOS 27.2: 123 roots, 66 of the system's 151 are missing);
//   - /System/Library/Keychains/SystemRootCertificates.keychain has all 151, but also those that Apple
//     trusts for mail or signed code only and not for servers, and it does not say which;
//   - neither knows what Apple has blocked or limited since, what an administrator or a profile of a
//     company has added, and what the user has forbidden.
// So the program needs two functions of libSystem, dlopen and dlsym (tls.h: TlsLink).
#include "rt.h"
#include "sys.h"
#include "tls.h"

#define LINUX (rt_os == 0)

extern char **rt_envp;
Str *rt_errno_text(i64 e);

// Keys of authorities that are blocked for everybody: the SHA-256 of the SubjectPublicKeyInfo, as in Go's
// crypto/x509 (verify.go: distrustedSPKIHashes, go1.27.5). These are the eight eMudhra issuers whose
// keys leaked in October 2026. The TLS library refuses the same eight by itself; this list is here so that
// the next one needs no new blob. test_tls/run.sh compares it with the Go sources.
const u8 tls_blocked[][32] = {
    {0xeb, 0xed, 0x64, 0x75, 0xc2, 0xc2, 0xd8, 0x0f, 0xcb, 0x19, 0x9f, 0x3f, 0xe8, 0xdd, 0x6e, 0x6b,
     0x3c, 0xe6, 0x0b, 0x77, 0xeb, 0x15, 0xd4, 0xe4, 0x2c, 0x3d, 0xec, 0x0c, 0x6f, 0x5b, 0x51, 0x05},
    {0x49, 0xdd, 0x35, 0x3d, 0xc2, 0xb9, 0x19, 0xa3, 0x77, 0x06, 0x45, 0x11, 0x7d, 0x0e, 0x60, 0xc1,
     0x61, 0x15, 0xe7, 0xd1, 0xbc, 0x25, 0x9e, 0xef, 0xe7, 0x34, 0xb0, 0x0e, 0xa4, 0x34, 0xfe, 0x5f},
    {0xe0, 0x25, 0x4c, 0x7f, 0xcd, 0xc2, 0x65, 0xe2, 0xf0, 0xf8, 0xa4, 0x28, 0xda, 0xbb, 0x75, 0xab,
     0x4a, 0xe0, 0x39, 0xb4, 0x87, 0x2d, 0x62, 0xf5, 0xee, 0x57, 0xf0, 0x87, 0x7d, 0x5a, 0x8a, 0x41},
    {0x5c, 0x06, 0x60, 0xa2, 0xb1, 0x64, 0x91, 0x0d, 0x8f, 0xf5, 0x89, 0xc1, 0x8e, 0x14, 0x55, 0x2e,
     0x9e, 0x0e, 0xc2, 0x37, 0xdc, 0xef, 0xe2, 0xcb, 0x73, 0x6d, 0x41, 0xa4, 0x81, 0x1f, 0x81, 0xa0},
    {0x43, 0xbf, 0xfa, 0x19, 0xd6, 0xef, 0x65, 0x14, 0x51, 0xf6, 0x84, 0x1e, 0x01, 0x99, 0x31, 0xe9,
     0x6f, 0x6f, 0x2e, 0xae, 0xff, 0x28, 0xab, 0x4b, 0x6f, 0x1c, 0xe4, 0x57, 0x6d, 0xe2, 0x71, 0x7b},
    {0x63, 0xec, 0xef, 0xee, 0x43, 0x1d, 0x49, 0x52, 0x3b, 0xc1, 0x13, 0x6c, 0x4e, 0x72, 0xd0, 0x20,
     0x6a, 0x47, 0x70, 0x86, 0xca, 0xf6, 0x06, 0xcd, 0x5c, 0xf0, 0x25, 0x68, 0x6c, 0x10, 0x9c, 0xf8},
    {0xec, 0x4f, 0xfa, 0x1a, 0xd0, 0xac, 0x88, 0x08, 0x13, 0x14, 0xb7, 0xaa, 0xff, 0xef, 0x6a, 0x91,
     0xf9, 0x7c, 0xd5, 0x72, 0x91, 0xbb, 0x5b, 0xa6, 0x86, 0xc5, 0x41, 0x5f, 0x5e, 0xb4, 0xf6, 0xb6},
    {0x92, 0xc0, 0x63, 0xd6, 0x7e, 0x8f, 0x14, 0xdb, 0x71, 0xd2, 0x88, 0xe1, 0x12, 0x66, 0xff, 0xda,
     0xf6, 0x9c, 0xbf, 0x11, 0x5f, 0x7b, 0xab, 0x14, 0xf3, 0xbc, 0x2f, 0x68, 0xd2, 0x5e, 0x0e, 0x30},
};
const i64 tls_blocked_n = sizeof tls_blocked / 32;

// --- files ---

static const char *const_file(i64 i) { // one NUL-separated string, not a table of pointers: the runtime has no relocations
    static const char list[] =
        "/etc/ssl/certs/ca-certificates.crt\0"                // Debian, Ubuntu, Gentoo
        "/etc/pki/tls/certs/ca-bundle.crt\0"                  // Fedora, RHEL 6
        "/etc/ssl/ca-bundle.pem\0"                            // openSUSE
        "/etc/pki/tls/cacert.pem\0"                           // OpenELEC
        "/etc/pki/ca-trust/extracted/pem/tls-ca-bundle.pem\0" // RHEL 7 and later
        "/etc/ssl/cert.pem\0";                                // Alpine
    const char *p = list;
    for (; *p; i--) {
        if (i == 0) return p;
        while (*p++) {}
    }
    return 0;
}

static const char *const_dir(i64 i) {
    switch (i) {
    case 0: return "/etc/ssl/certs";     // SLES, Debian
    case 1: return "/etc/pki/tls/certs"; // Fedora, RHEL
    }
    return 0;
}

static const char *variable(const char *name) { // 0 if it is not set or empty
    for (char **e = rt_envp; e && *e; e++) {
        const char *a = *e, *b = name;
        while (*b && *a == *b) a++, b++;
        if (!*b && *a == '=' && a[1]) return a + 1;
    }
    return 0;
}

static i64 again(i64 linux_n, i64 darwin_n, i64 a, i64 b, i64 c, i64 d) {
    i64 r;
    do r = sys_call(linux_n, darwin_n, a, b, c, d, 0, 0);
    while (r == -4); // EINTR
    return r;
}

static i64 open_(const char *p) { // for reading, closed on exec, and without waiting should it be a pipe
    return LINUX ? again(56, 0, -100, (i64)p, 0x80800, 0) : again(0, 5, (i64)p, 0x1000004, 0, 0);
}

static void close_(i64 fd) { sys_call(57, 6, fd, 0, 0, 0, 0, 0); }

enum { FILE_MAX = 64 << 20, PATH = 4096 };

// --- PEM ---

static i64 base64_digit(u8 c) {
    if (c >= 'A' && c <= 'Z') return c - 'A';
    if (c >= 'a' && c <= 'z') return c - 'a' + 26;
    if (c >= '0' && c <= '9') return c - '0' + 52;
    return c == '+' ? 62 : c == '/' ? 63 : -1;
}

static bool starts(const u8 *p, const u8 *end, const char *with, i64 n) { return end - p >= n && memcmp(p, with, (size_t)n) == 0; }

// Calls add() for every certificate in the text. Everything else in it (comments, keys, "TRUSTED
// CERTIFICATE" of OpenSSL, a block that is cut off or holds other letters) is passed over.
static i64 pem(u8 *p, i64 n, bool (*add)(const u8 *der, i64 n)) {
    static const char begin[] = "-----BEGIN CERTIFICATE-----", finish[] = "-----END CERTIFICATE-----";
    u8 *end = p + n;
    i64 count = 0;
    for (bool line = true; p < end; line = *p++ == '\n') {
        if (!line || !starts(p, end, begin, sizeof begin - 1)) continue;
        u8 *q = p + sizeof begin - 1, *out = q; // decoded in place: three bytes for four
        u32 bits = 0;
        i64 have = 0, pads = 0;
        bool good = true;
        for (; q < end && *q != '-'; q++) {
            if (*q == '\n' || *q == '\r' || *q == ' ' || *q == '\t') continue;
            i64 d = base64_digit(*q);
            if (*q == '=') d = 0, pads++;
            else if (d < 0 || pads) good = false;
            bits = bits << 6 | (u32)(d & 63);
            if (++have % 4) continue;
            out[0] = (u8)(bits >> 16), out[1] = (u8)(bits >> 8), out[2] = (u8)bits;
            out += 3;
        }
        if (!starts(q, end, finish, sizeof finish - 1)) {
            p = q - 1; // the next line may begin another one
            continue;
        }
        if (good && have % 4 == 0 && pads <= 2 && have > 0 && add(p + sizeof begin - 1, out - (p + sizeof begin - 1) - pads)) count++;
        p = q;
    }
    return count;
}

// One buffer for all files of one reading: a folder has hundreds.
static u8 *file_buf;

// The certificates in one file: how many, or -1 if it cannot be read.
static i64 read_one(const char *path, bool (*add)(const u8 *der, i64 n)) {
    i64 fd = open_(path);
    if (fd < 0) return -1;
    u8 *b = file_buf;
    i64 n = 0, r = 1;
    while (r > 0 && n < FILE_MAX) {
        r = again(63, 3, fd, (i64)(b + n), FILE_MAX - n, 0);
        if (r > 0) n += r;
    }
    close_(fd);
    return r < 0 ? -1 : pem(b, n, add);
}

// --- folders ---

static i64 join(char *to, const char *dir, const char *name) { // the length, or -1 if it is too long
    i64 n = 0;
    while (*dir && n < PATH - 2) to[n++] = *dir++;
    to[n++] = '/';
    while (*name && n < PATH - 1) to[n++] = *name++;
    to[n] = 0;
    return *dir || *name ? -1 : n;
}

// A link to another name in the same folder: Debian has one under a hash for every certificate.
static bool is_alias(const char *path) {
    u8 to[PATH];
    i64 n = LINUX ? sys_call(78, 0, -100, (i64)path, (i64)to, PATH, 0, 0) : sys_call(0, 58, (i64)path, (i64)to, PATH, 0, 0, 0);
    if (n <= 0) return false;
    for (i64 i = 0; i < n; i++)
        if (to[i] == '/') return false;
    return true;
}

static i64 read_dir(const char *dir, bool (*add)(const u8 *der, i64 n)) {
    i64 fd = open_(dir), count = 0, base = 0;
    if (fd < 0) return 0;
    u64 entries[1024];
    char path[PATH];
    for (;;) {
        i64 n = again(61, 344, fd, (i64)entries, sizeof entries, (i64)&base); // getdents64, getdirentries64
        if (n <= 0) break;
        for (u8 *e = (u8 *)entries; e < (u8 *)entries + n; e += *(u16 *)(e + 16)) {
            const char *name = (const char *)e + (LINUX ? 19 : 21);
            if (name[0] == '.' && (!name[1] || (name[1] == '.' && !name[2]))) continue;
            if (join(path, dir, name) < 0 || is_alias(path)) continue;
            i64 k = read_one(path, add);
            if (k > 0) count += k;
        }
    }
    close_(fd);
    return count;
}

// --- all of them ---

// The i-th folder of SSL_CERT_DIR, or of the usual ones.
static const char *dir_at(i64 i, char *b) {
    const char *list = variable("SSL_CERT_DIR");
    if (!list) return const_dir(i);
    for (; i > 0; i--) {
        while (*list && *list != ':') list++;
        if (!*list++) return 0;
    }
    i64 n = 0;
    while (*list && *list != ':' && n < PATH - 1) b[n++] = *list++;
    b[n] = 0;
    return b;
}

static const char *file_at(i64 i) {
    const char *own = variable("SSL_CERT_FILE");
    return own ? i == 0 ? own : 0 : const_file(i);
}

i64 roots_read(bool (*add)(const u8 *der, i64 n), Str **why) {
    const char *p;
    char b[PATH];
    i64 count = 0;
    file_buf = sys_mmap(FILE_MAX); // only what is read takes memory
    if (!file_buf) return *why = S("out of memory"), -1;
    for (i64 i = 0; (p = file_at(i)); i++) {
        i64 k = read_one(p, add);
        if (k < 0) continue;
        count = k;
        break;
    }
    for (i64 i = 0; (p = dir_at(i, b)); i++)
        if (*p) count += read_dir(p, add);
    sys_munmap(file_buf, FILE_MAX);
    if (count > 0) return count;
    if ((p = variable("SSL_CERT_FILE"))) *why = rt_sprintf("no root certificates found in SSL_CERT_FILE (%c)", p);
    else if ((p = variable("SSL_CERT_DIR"))) *why = rt_sprintf("no root certificates found in SSL_CERT_DIR (%c)", p);
    else *why = S("no root certificates found; install ca-certificates, copy ca-certificates.crt into the image, or set SSL_CERT_FILE");
    return -1;
}

// What stat says of a file, without the time of the last reading, mixed into h.
static u64 stamp_one(u64 h, const char *path) {
    u64 b[32] = {0};
    i64 r = LINUX ? again(79, 0, -100, (i64)path, (i64)b, 0) : again(0, 338, (i64)path, (i64)b, 0, 0);
    if (r < 0) b[0] = (u64)r;
    else if (LINUX) b[9] = b[10] = 0; // st_atim
    else b[4] = b[5] = 0;             // st_atimespec
    for (i64 i = 0; i < 18; i++) h = (h ^ b[i]) * 0x100000001b3, h ^= h >> 29;
    return h;
}

u64 roots_stamp(void) {
    const char *p;
    char b[PATH];
    u64 h = 0xcbf29ce484222325;
    for (i64 i = 0; (p = file_at(i)); i++) h = stamp_one(h, p);
    for (i64 i = 0; (p = dir_at(i, b)); i++) h = stamp_one(h, p); // its time changes when a file comes or goes
    return h;
}

// --- macOS: SecTrust ---

bool roots_system(void) { return !LINUX && !variable("SSL_CERT_FILE") && !variable("SSL_CERT_DIR"); }

typedef const void *Ref; // of Core Foundation
// Numbers are passed as whole words: on macOS the caller extends small ones, gcc does not.
static struct {
    Ref (*data)(Ref, const u8 *, i64);                                   // CFDataCreate
    Ref (*text)(Ref, const u8 *, i64, u64 encoding, u64 external);       // CFStringCreateWithBytes
    void *(*array)(Ref, i64, const void *callbacks);                     // CFArrayCreateMutable
    void (*push)(void *, Ref);                                           // CFArrayAppendValue
    void (*release)(Ref);                                                // CFRelease
    i64 (*code)(Ref);                                                    // CFErrorGetCode
    Ref (*cert)(Ref, Ref);                                               // SecCertificateCreateWithData
    Ref (*policy)(u64 server, Ref name);                                 // SecPolicyCreateSSL
    i32 (*trust)(Ref certs, Ref policy, Ref *out);                       // SecTrustCreateWithCertificates
    i32 (*offline)(Ref trust, u64 allowed);                              // SecTrustSetNetworkFetchAllowed
    u8 (*evaluate)(Ref trust, Ref *error);                               // SecTrustEvaluateWithError
    void *(*pool)(void);                                                 // objc_autoreleasePoolPush
    void (*drain)(void *);                                               // objc_autoreleasePoolPop
    const void *callbacks;                                               // kCFTypeArrayCallBacks
} mac;
static i64 mac_status;

i64 roots_system_status(void) { return mac_status; }

bool roots_system_open(const TlsLink *l, Str **why) {
    if (mac.drain) return true;
    if (!l->dlopen || !l->dlsym) {
        *why = S("this program was linked without access to the trust settings of macOS; set SSL_CERT_FILE");
        return false;
    }
    void *cf = l->dlopen("/System/Library/Frameworks/CoreFoundation.framework/CoreFoundation", 5); // RTLD_LAZY | RTLD_LOCAL
    void *sec = l->dlopen("/System/Library/Frameworks/Security.framework/Security", 5);
    void *objc = l->dlopen("/usr/lib/libobjc.A.dylib", 5);
    bool ok = cf && sec && objc;
#define GET(lib, field, name) ok = ok && (*(void **)&mac.field = l->dlsym(lib, name)) != 0
    GET(cf, data, "CFDataCreate");
    GET(cf, text, "CFStringCreateWithBytes");
    GET(cf, array, "CFArrayCreateMutable");
    GET(cf, push, "CFArrayAppendValue");
    GET(cf, release, "CFRelease");
    GET(cf, code, "CFErrorGetCode");
    GET(cf, callbacks, "kCFTypeArrayCallBacks");
    GET(sec, cert, "SecCertificateCreateWithData");
    GET(sec, policy, "SecPolicyCreateSSL");
    GET(sec, trust, "SecTrustCreateWithCertificates");
    GET(sec, offline, "SecTrustSetNetworkFetchAllowed");
    GET(sec, evaluate, "SecTrustEvaluateWithError");
    GET(objc, pool, "objc_autoreleasePoolPush");
    GET(objc, drain, "objc_autoreleasePoolPop"); // the last one: it says that all are there
#undef GET
    if (!ok) mac.drain = 0, *why = S("the trust settings of macOS cannot be read");
    return ok;
}

static u32 mac_reason(i64 e) {
    switch (e) {
    case -67818: return TLS_EXPIRED;        // errSecCertificateExpired
    case -67819: return TLS_NOT_YET;        // errSecCertificateNotValidYet
    case -67602: return TLS_WRONG_NAME;     // errSecHostNameMismatch
    case -67843: return TLS_UNKNOWN_ISSUER; // errSecNotTrusted
    case -25318: return TLS_UNKNOWN_ISSUER; // errSecCreateChainFailed
    case -67820: return TLS_REVOKED;        // errSecCertificateRevoked
    }
    return TLS_SYSTEM;
}

u32 roots_system_check(const TlsPiece *chain, i64 n, Str *host) {
    void *pool = mac.pool();
    Ref name = mac.text(0, host->p, host->len, 0x08000100, 0); // UTF-8
    Ref policy = name ? mac.policy(1, name) : 0, trust = 0, error = 0;
    void *certs = mac.array(0, 0, mac.callbacks);
    u32 result = TLS_BAD_CERTIFICATE;
    for (i64 i = 0; certs && i < n; i++) {
        Ref d = mac.data(0, chain[i].p, (i64)chain[i].n), c = d ? mac.cert(0, d) : 0;
        if (c) mac.push(certs, c), mac.release(c);
        if (d) mac.release(d);
        if (!c && i == 0) goto done;
    }
    mac_status = -1;
    // Without the network: the program would stand still while the system asks authorities.
    if (policy && certs && mac.trust(certs, policy, &trust) == 0 && trust && mac.offline(trust, 0) == 0) {
        if (mac.evaluate(trust, &error)) result = 0;
        else {
            mac_status = error ? mac.code(error) : -1;
            result = mac_reason(mac_status);
        }
    } else result = TLS_SYSTEM;
done:
    if (error) mac.release(error);
    if (trust) mac.release(trust);
    if (policy) mac.release(policy);
    if (name) mac.release(name);
    if (certs) mac.release(certs);
    mac.drain(pool);
    return result;
}
