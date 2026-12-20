//! What the blob needs from the runtime, and the few functions of a libc that ring and getrandom ask
//! for, made out of it.
use core::alloc::{GlobalAlloc, Layout};
use core::ffi::{c_int, c_long, c_ulong, c_void};
use core::sync::atomic::{AtomicPtr, Ordering};
use core::time::Duration;

use rustls::pki_types::UnixTime;
use rustls::time_provider::TimeProvider;

/// struct TlsHost in native/rt/tls.h, field by field.
#[repr(C)]
pub struct Host {
    /// n bytes at a multiple of `align` (a power of two), or null. Need not be zero.
    alloc: unsafe extern "C" fn(n: usize, align: usize) -> *mut u8,
    /// n and align are those the block was made with.
    free: unsafe extern "C" fn(p: *mut u8, n: usize, align: usize),
    /// Fills p with n random bytes of the system. Does not come back if there are none.
    random: unsafe extern "C" fn(p: *mut u8, n: usize),
    /// Seconds since 1970.
    now: unsafe extern "C" fn() -> i64,
    /// Ends the program with this text (not NUL-terminated).
    die: unsafe extern "C" fn(p: *const u8, n: usize) -> !,
    /// AT_HWCAP of the auxiliary vector, or what the processors of macOS can do.
    hwcap: u64,
}

// SAFETY: the pointers are to functions, and there is one thread.
unsafe impl Sync for Host {}

static HOST: AtomicPtr<Host> = AtomicPtr::new(core::ptr::null_mut());

/// # Safety
/// h is valid for ever, and this is called before anything else of the blob.
pub unsafe fn set(h: *const Host) {
    HOST.store(h.cast_mut(), Ordering::Relaxed);
}

pub fn host() -> &'static Host {
    // SAFETY: tls.c calls ztls_init first, with a static of its own.
    unsafe { &*HOST.load(Ordering::Relaxed) }
}

pub fn die(why: &str) -> ! {
    // SAFETY: why is a string of that length; the function does not return.
    unsafe { (host().die)(why.as_ptr(), why.len()) }
}

struct Memory;

// SAFETY: alloc and free of the runtime keep the rules of GlobalAlloc: blocks of the size and alignment
// asked for, no two at the same place, null when there is no memory.
unsafe impl GlobalAlloc for Memory {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        // SAFETY: any size and alignment is allowed.
        unsafe { (host().alloc)(l.size(), l.align()) }
    }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        // SAFETY: p came from alloc above with the same layout, and Rust frees it once.
        unsafe { (host().free)(p, l.size(), l.align()) }
    }
}

#[global_allocator]
static MEMORY: Memory = Memory;

#[derive(Debug)]
pub struct Clock;

impl TimeProvider for Clock {
    fn current_time(&self) -> Option<UnixTime> {
        // SAFETY: no arguments, nothing to keep.
        let s = unsafe { (host().now)() };
        u64::try_from(s).ok().map(|s| UnixTime::since_unix_epoch(Duration::from_secs(s)))
    }
}

// --- the libc of ring and getrandom -------------------------------------------------------------
//
// ring takes its random numbers from the crate getrandom, which calls syscall(SYS_getrandom, p, n, 0)
// and, only if that says ENOSYS, reads /dev/urandom. Ours always succeeds (or the program ends), so
// the files and the lock of the second way are never reached: whoever calls them has found a bug.

const SYS_GETRANDOM: c_long = if cfg!(target_arch = "aarch64") { 278 } else { 318 };

/// syscall() is variadic in C. On both processors integers of a variadic call travel in the registers
/// of an ordinary call under the ELF rules, so this fits its callers inside the blob.
#[no_mangle]
unsafe extern "C" fn syscall(number: c_long, p: *mut u8, n: usize, _flags: usize) -> c_long {
    if number != SYS_GETRANDOM {
        die("an unknown system call");
    }
    if n > 0 {
        // SAFETY: getrandom passes a buffer of n writable bytes.
        unsafe { (host().random)(p, n) }
    }
    n as c_long
}

/// ring asks once which instructions the processor has.
#[no_mangle]
extern "C" fn getauxval(what: c_ulong) -> c_ulong {
    if what == 16 {
        host().hwcap
    } else {
        0
    }
}

macro_rules! never {
    ($($name:ident)*) => {$(
        #[no_mangle]
        extern "C" fn $name() -> c_int {
            die(concat!(stringify!($name), " was called"))
        }
    )*};
}
never!(open read close poll pthread_mutex_lock pthread_mutex_unlock);

/// Where errno is: Android calls it __errno, glibc __errno_location. Never read, see above.
#[no_mangle]
extern "C" fn __errno() -> *mut c_int {
    die("__errno was called")
}
#[no_mangle]
extern "C" fn __errno_location() -> *mut c_int {
    die("__errno_location was called")
}

/// The prebuilt parts of Rust name these two for unwinding. Nothing unwinds here: a panic ends the
/// program (lib.rs), and blob.ld leaves the tables out.
#[no_mangle]
extern "C" fn rust_eh_personality() {
    die("unwinding")
}
#[no_mangle]
extern "C" fn _Unwind_Resume(_: *mut c_void) {
    die("unwinding")
}
