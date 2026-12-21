// The TLS blob of fetch in the release build. The own linker maps its two parts from the file of the program
// (native/link.go); a program of llgen.go carries them as constants instead, and main calls this before rt_start to
// put them into memory in the same shape: the code at offset 0, readable and executable, the data at `at`, writable.
// tls.c then works on it as on the blob of the own build. rt.sh adds this file to the runtime; rt_os is not set yet,
// so is_linux says which system it is.

#include "rt.h"
#include "sys.h"

void *zrel_tls_map(const u8 *text, u64 n, const u8 *data, u64 at, u64 d, u64 end, i64 is_linux) {
    const u64 page = 1 << 16; // a multiple of the pages of both systems
    u64 size = (end + page - 1) & ~(page - 1);
    i64 m = is_linux ? sys_linux(222, 0, (i64)size, 3, 0x22, -1, 0) : sys_darwin(197, 0, (i64)size, 3, 0x1002, -1, 0);
    i64 r = -1;
    if (!(m < 0 && m > -4096)) {
        memcpy((u8 *)m, text, n);
        memcpy((u8 *)m + at, data, d);
        u64 code = (n + page - 1) & ~(page - 1); // PROT_READ|PROT_EXEC
        r = is_linux ? sys_linux(226, m, (i64)code, 5, 0, 0, 0) : sys_darwin(74, m, (i64)code, 5, 0, 0, 0);
    }
    if (r != 0) {
        static const char msg[] = "fatal error: no memory for the TLS part of this program\n";
        if (is_linux) sys_linux(64, 2, (i64)msg, sizeof msg - 1, 0, 0, 0), sys_linux(94, 2, 0, 0, 0, 0, 0);
        sys_darwin(4, 2, (i64)msg, sizeof msg - 1, 0, 0, 0), sys_darwin(1, 2, 0, 0, 0, 0, 0);
    }
    return (void *)m;
}
