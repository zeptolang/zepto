# The TLS blob

`fetch("https://...")` of a native program is `rt/fetch.c` (HTTP), `rt/tls.c` (the socket, memory, the words of
errors), `rt/roots.c` (who is trusted) and this: rustls without Rust's standard library, built once into an image
that the compiler puts into programs that use `fetch`, and only into those.

| | |
|---|---|
| `Cargo.toml`, `Cargo.lock` | rustls 0.23.47, rustls-webpki 0.103.17, ring 0.17.14, exact versions with their hashes |
| `src/lib.rs` | the C interface (`rt/tls.h` is the other side) |
| `src/conn.rs` | a connection: received bytes in, bytes to send and plain text out |
| `src/certs.rs` | the check of certificates, with the five places where Go's rules differ from webpki's |
| `src/host.rs` | memory, random numbers, time from the runtime; the few libc functions that ring names |
| `mem.c`, `blob.ld`, `build.sh` | memcpy and the like, the layout of the image, the build with its checks |
| `linker.patch` | "For the linker" below as a working change of `ir.go`, `link.go`, `macho.go`, `nativegen.go` |

`sh native/tls/build.sh` writes `tls_arm64.elf` (`build.sh x86`: `tls_x86.elf`). It needs Rust with the target
`aarch64-linux-android`, clang and lld, and no network. The same sources and tools give the same bytes. The results
are committed as `native/rt/tls_arm64.elf` and `native/rt/tls_amd64.elf`, and are in every package.

## One image for Linux and macOS

The code never calls the system, so nothing in it belongs to one. It is compiled for Android and not for Linux
because then all compilers leave register x18 alone, which macOS overwrites. Otherwise the two have the same rules
for calls, the same sizes of types and unsigned `char`. What differs does not occur here: thread-local variables
(Android has its own way), the name of errno (`src/host.rs` has both), TLS slots of the C library. `build.sh` stops
if it finds x18, a system call, a thread register, an undefined symbol or a relocation that is not RELATIVE.

## For the linker

The file is an ELF with two PT_LOAD segments and no section or symbol that anyone needs:

- **text** (flags R+X), address 0, about 625 KB: a head of 96 bytes (`struct TlsImage` in `rt/tls.h`), code, constants.
- **data** (flags R+W), address = end of text + 64 KB (16-byte aligned), about 10 KB in the file and a few zero
  bytes more in memory: tables that hold addresses, and variables.

1. **When.** Only if the program calls `fetch_`. (A program without it stays byte for byte as it is now.)
2. **Where.** Copy both segments. Offset 0 must land on a multiple of 4 KB, and data must keep its distance from text.
   Write nothing into them: the 741 words that need the address of the image are listed inside it (RELR, 168
   bytes), and `rt/tls.c: relocate` adds the address at the first https request, then makes the tables read-only. So
   the linker applies no relocation, and it makes no difference whether the program is loaded where it was linked.
   Data must therefore be writable at start.
3. **`$tls`.** 24 bytes in the data of the program, 8-byte aligned (`struct TlsLink`): the address of offset 0 of
   the image; the address of `dlopen`; the address of `dlsym`. On Linux the last two are 0.
4. **The call.** `rt_tls_link(&$tls)` before the first `fetch_`. The patch emits it before every `fetch_`; once at
   the start does as well. `fetch_(url, method, body, headers, timeout)` returns the `Response` itself.

**ELF** (`buildELF`): the image goes behind the data in the file, at a multiple of 4 KB (`tlsOff`), and behind the
zeroed globals in memory (`tlsAddr`, the same place within 64 KB as `tlsOff`). Two more program headers:
`{PT_LOAD, R+X, tlsOff, tlsAddr, len(text), len(text), 64K}` and
`{PT_LOAD, R+W, tlsOff+len(text), tlsAddr+dataVaddr, len(data), memsz, 64K}`. Seven headers end at byte 456; there is
room for 1,024.

**Mach-O** (`buildMachO`): two more segments between `__DATA` and `__LINKEDIT`, both starting at 16 KB pages:
`__TLSTEXT` (r-x) at `tlsText`, the first page behind `__DATA`, and `__TLSDATA` (rw-) at
`(tlsText + dataVaddr) & ~0x3fff`; the bytes of data start within its first page where the address says. The
distance of 64 KB keeps the two apart. `LC_DYLD_CHAINED_FIXUPS` then counts 7 segments, still with fixups only in
`__DATA`. `$tls+0` is a rebase like every other address. `$tls+8` and `$tls+16` are binds in the same chain:
bit 63 set, bits 0-23 the number of the import (0 `_dlopen`, 1 `_dlsym`), bits 51-62 the distance to the next
fixup as before. The imports (format 1, `DYLD_CHAINED_IMPORT`) are two words `1 | name_offset << 9` (library 1 is
libSystem) and the names after them, `"\0_dlopen\0_dlsym\0"`; `imports_count` is 2.

**Stacks.** A fetch over https needs 26 KB of stack in C below the route, 53 KB on macOS, where the system's own
code runs on it. A route's stack must have that much left when it calls `fetch_`: 128 KB behind the limit is safe.

## Memory, random numbers, errors

Every connection has a heap of its own, outside the collected one, 256 KB reserved and about 33 KB used, given back to
the system when it is closed. If the system gives no random numbers the program ends (exit status 2). So it does if
the library panics, with "fatal error: TLS: panic"; nothing unwinds into C.

## A new version of a library

Watch github.com/rustls/rustls, github.com/rustls/webpki and github.com/briansmith/ring (security advisories). Change
the number in `Cargo.toml` and in `ztls_version`, `cargo update --precise`, build, and run
`rt/test_tls` (compare.py, more.py, mutate.py). Every fix needs a new Zepto and a rebuild of every service. A newly
blocked authority needs only a line in `rt/roots.c` (`tls_blocked`) and a new runtime.
