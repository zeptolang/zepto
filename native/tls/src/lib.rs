//! TLS for the `fetch` of a Zepto program: rustls as a machine that turns bytes into bytes, behind a
//! C interface (native/rt/tls.h). It opens no socket, no file and no thread. Everything it needs from
//! the world (memory, random numbers, the time, how to end the program) comes through `Host`.
//!
//! The runtime has one thread, and so has this blob: nothing here may be called from two threads, or
//! again from inside a callback.
#![no_std]
extern crate alloc;

mod certs;
mod conn;
mod errors;
mod host;

use alloc::boxed::Box;
use alloc::sync::Arc;
use core::ffi::c_void;
use core::slice;

use rustls::ClientConfig;

use certs::{Roots, Verifier};
use conn::{Conn, NoCertificate};
use host::{Clock, Host};

/// Bytes from C. A length of 0 may come with any pointer.
///
/// # Safety
/// p points to n readable bytes that do not change before the result is dropped.
unsafe fn bytes<'a>(p: *const u8, n: usize) -> &'a [u8] {
    if n == 0 {
        return &[];
    }
    // SAFETY: the promise of the caller, and n > 0 so p is not null.
    unsafe { slice::from_raw_parts(p, n) }
}

// Every function below is called by native/rt/tls.c only. The pointers `c`, `r` and `g` are those the
// functions *_new gave out, not yet freed; that is the promise behind each `unsafe` here.

/// Once, before anything else. h stays valid for ever.
#[no_mangle]
pub unsafe extern "C" fn ztls_init(h: *const Host) {
    // SAFETY: called once, before any other function, by the only thread.
    unsafe { host::set(h) }
}

/// An empty list of trusted roots.
#[no_mangle]
pub extern "C" fn ztls_roots_new() -> *mut Roots {
    Box::into_raw(Box::new(Roots::new()))
}

/// Adds a certificate (DER). 1: added or there already, 0: it cannot be a root.
#[no_mangle]
pub unsafe extern "C" fn ztls_roots_add(r: *mut Roots, der: *const u8, n: usize) -> u32 {
    // SAFETY: r is a live list that nobody else uses, der is n bytes.
    unsafe { (*r).add(bytes(der, n)) as u32 }
}

/// What all connections share: the roots, the blocked keys (n hashes of 32 bytes), the settings.
/// Takes r. `verify`: the check of the chain by the system instead of by r, or null.
#[no_mangle]
pub unsafe extern "C" fn ztls_config_new(
    r: *mut Roots,
    blocked: *const u8,
    n: usize,
    verify: Option<certs::SystemVerify>,
) -> *const ClientConfig {
    // SAFETY: r came from Box::into_raw in ztls_roots_new and is given up by the caller.
    let roots = unsafe { Box::from_raw(r) };
    // SAFETY: blocked is n * 32 bytes of constant data of the runtime.
    let blocked = unsafe { bytes(blocked, n * 32) };
    let provider = Arc::new(rustls::crypto::ring::default_provider());
    let verifier = Arc::new(Verifier::new(*roots, blocked, verify, provider.signature_verification_algorithms));
    let built = ClientConfig::builder_with_details(provider, Arc::new(Clock)).with_safe_default_protocol_versions();
    let Ok(builder) = built else { host::die("no cipher suites") };
    // "dangerous" is the name rustls gives to any verifier that is not its own; ours is certs.rs.
    let mut config = builder.dangerous().with_custom_certificate_verifier(verifier).with_client_cert_resolver(Arc::new(NoCertificate));
    // The client speaks HTTP/1.1 only. Saying so makes a server that could also speak h2 choose right,
    // and one that speaks something else (mail, ftp) refuse at once.
    config.alpn_protocols.push(b"http/1.1".to_vec());
    Arc::into_raw(Arc::new(config))
}

/// Connections that still run keep it alive.
#[no_mangle]
pub unsafe extern "C" fn ztls_config_free(g: *const ClientConfig) {
    // SAFETY: g came from Arc::into_raw and its one reference is given up here.
    drop(unsafe { Arc::from_raw(g) });
}

/// A new connection to a name or an IP address, or null when `name` is neither.
#[no_mangle]
pub unsafe extern "C" fn ztls_new(g: *const ClientConfig, name: *const u8, n: usize) -> *mut Conn {
    // SAFETY: g is alive, so its count may go up; from_raw then owns that new reference.
    let config = unsafe {
        Arc::increment_strong_count(g);
        Arc::from_raw(g)
    };
    // SAFETY: name is n bytes.
    match Conn::new(config, unsafe { bytes(name, n) }) {
        Some(c) => Box::into_raw(Box::new(c)),
        None => core::ptr::null_mut(),
    }
}

#[no_mangle]
pub unsafe extern "C" fn ztls_free(c: *mut Conn) {
    // SAFETY: c came from Box::into_raw in ztls_new and is given up by the caller.
    drop(unsafe { Box::from_raw(c) });
}

/// Where received bytes go: *n of them may be written from the address it returns on, then
/// ztls_fed says how many came. The address is good until the next call with c.
#[no_mangle]
pub unsafe extern "C" fn ztls_space(c: *mut Conn, n: *mut usize) -> *mut u8 {
    // SAFETY: c is alive and not in use; n can be written.
    unsafe {
        let s = (*c).space();
        *n = s.len();
        s.as_mut_ptr()
    }
}

/// n bytes were received (0: go on without new ones, to start). Returns the state, see conn.rs.
#[no_mangle]
pub unsafe extern "C" fn ztls_fed(c: *mut Conn, n: usize) -> u32 {
    // SAFETY: c is alive and not in use.
    unsafe { (*c).fed(n) }
}

/// The bytes to send now, *n of them; ztls_sent says how many the socket took.
#[no_mangle]
pub unsafe extern "C" fn ztls_out(c: *mut Conn, n: *mut usize) -> *const u8 {
    // SAFETY: c is alive and not in use; n can be written.
    unsafe {
        let s = (*c).out();
        *n = s.len();
        s.as_ptr()
    }
}

#[no_mangle]
pub unsafe extern "C" fn ztls_sent(c: *mut Conn, n: usize) -> u32 {
    // SAFETY: c is alive and not in use.
    unsafe { (*c).sent(n) }
}

/// Takes up to n bytes of plain text out; 0 when there are none now.
#[no_mangle]
pub unsafe extern "C" fn ztls_read(c: *mut Conn, p: *mut u8, n: usize) -> usize {
    if n == 0 {
        return 0;
    }
    // SAFETY: c is alive and not in use; p is n writable bytes that hold something (the runtime
    // gives zeroed or used memory, never fresh stack).
    unsafe { (*c).read(slice::from_raw_parts_mut(p, n)) }
}

/// Encrypts up to n bytes of plain text for ztls_out. Returns how many it took: 0 when what is there
/// has to be sent first, when the handshake is not done, or when the connection has failed.
#[no_mangle]
pub unsafe extern "C" fn ztls_write(c: *mut Conn, p: *const u8, n: usize) -> usize {
    // SAFETY: c is alive and not in use; p is n bytes.
    unsafe { (*c).write(bytes(p, n)) }
}

/// Puts "this is the end" (close_notify) behind what is to be sent.
#[no_mangle]
pub unsafe extern "C" fn ztls_close(c: *mut Conn) -> u32 {
    // SAFETY: c is alive and not in use.
    unsafe { (*c).close() }
}

/// Why the connection failed: a number (errors.rs) and perhaps a text for it, good until ztls_free.
#[no_mangle]
pub unsafe extern "C" fn ztls_error(c: *const Conn, p: *mut *const u8, n: *mut usize) -> u32 {
    // SAFETY: c is alive; p and n can be written.
    unsafe {
        let (code, text) = (*c).error();
        *p = text.as_ptr();
        *n = text.len();
        code
    }
}

/// The version of the library, for `zepto` and for bug reports: NUL-terminated.
#[no_mangle]
pub extern "C" fn ztls_version() -> *const c_void {
    concat!("rustls 0.23.47, rustls-webpki 0.103.17, ring 0.17.14", "\0").as_ptr().cast()
}

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    // The place and text of the panic would pull in 60 KB of formatting; it is a bug in any case.
    host::die("panic")
}

const _: () = assert!(core::mem::size_of::<usize>() == 8);
