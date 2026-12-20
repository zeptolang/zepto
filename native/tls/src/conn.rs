//! One connection: three buffers around rustls' unbuffered client.
use alloc::string::String;
use alloc::sync::Arc;
use alloc::vec::Vec;
use core::sync::atomic::{AtomicBool, Ordering};

use rustls::client::{ResolvesClientCert, UnbufferedClientConnection};
use rustls::pki_types::{DnsName, IpAddr, ServerName};
use rustls::sign::CertifiedKey;
use rustls::unbuffered::{ConnectionState, EncodeError, EncryptError, UnbufferedStatus};
use rustls::{ClientConfig, Error, SignatureScheme};

use crate::errors;

// The state that the functions return, as bits; the same numbers stand in native/rt/tls.h.
const READY: u32 = 1; // the handshake is done: plain text may be written
const ENDED: u32 = 2; // the other side has said that nothing more comes
const FAILED: u32 = 4; // see error(); what is in out() may still be sent: it tells the other side why
const PLAIN: u32 = 8; // read() has something
const OUT: u32 = 16; // out() has something

/// Room for the largest record (5 + 16384 + 256, and 1792 more in TLS 1.2).
const RECORD: usize = 18437;
/// rustls keeps a message of the handshake here until it is whole, and takes none over 64 KB.
const MOST: usize = 0x10000 + 2 * RECORD;
/// Plain text per call of write: one record. A second one waits until the first is sent.
const CHUNK: usize = 16384;

pub struct Conn {
    tls: UnbufferedClientConnection,
    inb: Vec<u8>, // received; inb[..used] is not worked up yet
    used: usize,
    out: Vec<u8>, // to be sent from out_at on
    out_at: usize,
    plain: Vec<u8>, // to be read from plain_at on
    plain_at: usize,
    flags: u32,
    code: u32,
    text: String,
    asked: bool, // the server has asked for a certificate of the client
}

impl Conn {
    pub fn new(config: Arc<ClientConfig>, name: &[u8]) -> Option<Self> {
        let name = core::str::from_utf8(name).ok()?;
        // An IP address is checked against the IP addresses of the certificate and not sent as SNI.
        let name = match IpAddr::try_from(name) {
            Ok(ip) => ServerName::IpAddress(ip),
            Err(_) => ServerName::DnsName(DnsName::try_from(name).ok()?.to_owned()),
        };
        let tls = UnbufferedClientConnection::new(config, name).ok()?;
        Some(Self {
            tls,
            inb: Vec::new(),
            used: 0,
            out: Vec::new(),
            out_at: 0,
            plain: Vec::new(),
            plain_at: 0,
            flags: 0,
            code: 0,
            text: String::new(),
            asked: false,
        })
    }

    pub fn space(&mut self) -> &mut [u8] {
        if self.inb.len() - self.used < RECORD / 2 && self.inb.len() < MOST {
            let more = if self.inb.is_empty() { RECORD } else { (self.inb.len() * 2).min(MOST) };
            self.inb.resize(more, 0);
        }
        &mut self.inb[self.used..]
    }

    pub fn fed(&mut self, n: usize) -> u32 {
        // More than space() offered would be a bug in the caller; it must not become one here.
        self.used = self.used.saturating_add(n).min(self.inb.len());
        self.run(&[]);
        self.state()
    }

    pub fn out(&self) -> &[u8] {
        &self.out[self.out_at..]
    }

    pub fn sent(&mut self, n: usize) -> u32 {
        self.out_at = self.out_at.saturating_add(n).min(self.out.len());
        if self.out_at == self.out.len() {
            self.out.clear();
            self.out_at = 0;
        }
        self.state()
    }

    pub fn read(&mut self, to: &mut [u8]) -> usize {
        let rest = &self.plain[self.plain_at..];
        let n = rest.len().min(to.len());
        to[..n].copy_from_slice(&rest[..n]);
        self.plain_at += n;
        if self.plain_at == self.plain.len() {
            self.plain.clear();
            self.plain_at = 0;
        }
        n
    }

    pub fn write(&mut self, p: &[u8]) -> usize {
        if self.flags & (READY | FAILED) != READY || !self.out().is_empty() {
            return 0;
        }
        self.run(&p[..p.len().min(CHUNK)])
    }

    pub fn close(&mut self) -> u32 {
        if self.flags & (READY | FAILED) == READY {
            // The only state in which rustls lets us say it; what arrived before is worked up first.
            let Self { tls, inb, used, out, .. } = self;
            let UnbufferedStatus { discard, state } = tls.process_tls_records(&mut inb[..*used]);
            if let Ok(ConnectionState::WriteTraffic(mut w)) = state {
                let _ = append(out, |room| match w.queue_close_notify(room) {
                    Ok(n) => Ok(n),
                    Err(EncryptError::InsufficientSize(s)) => Err(Some(s.required_size)),
                    Err(_) => Err(None),
                });
            }
            drop_front(inb, used, discard);
        }
        self.state()
    }

    pub fn error(&self) -> (u32, &str) {
        (self.code, &self.text)
    }

    fn state(&self) -> u32 {
        let mut s = self.flags;
        if self.plain_at < self.plain.len() {
            s |= PLAIN;
        }
        if self.out_at < self.out.len() {
            s |= OUT;
        }
        s
    }

    fn fail(&mut self, e: &Error) {
        if self.flags & FAILED == 0 {
            self.flags |= FAILED;
            (self.code, self.text) = errors::explain(e, self.flags & READY != 0, self.asked);
        }
    }

    /// Lets rustls work until it needs bytes, and encrypts `app` as soon as that is allowed. Returns
    /// how many bytes of `app` it took: all or none.
    fn run(&mut self, app: &[u8]) -> usize {
        let mut took = 0;
        // After an error rustls goes on once more to hand out the alert for the other side; then it
        // repeats the error. So the second error ends the loop.
        let mut errors = 0;
        errors::found(0);
        loop {
            let Self { tls, inb, used, out, plain, flags, .. } = self;
            let UnbufferedStatus { discard, state } = tls.process_tls_records(&mut inb[..*used]);
            let mut wait = false;
            let mut error = None;
            match state {
                Err(e) => error = Some(e),
                Ok(ConnectionState::EncodeTlsData(mut e)) => {
                    let done = append(out, |room| match e.encode(room) {
                        Ok(n) => Ok(n),
                        Err(EncodeError::InsufficientSize(s)) => Err(Some(s.required_size)),
                        Err(EncodeError::AlreadyEncoded) => Err(None),
                    });
                    if !done {
                        error = Some(Error::EncryptError);
                    }
                }
                // "Transmitted" means here: it is in `out`, in the right order, and tls.c sends it.
                Ok(ConnectionState::TransmitTlsData(t)) => t.done(),
                Ok(ConnectionState::ReadTraffic(mut r)) => {
                    while let Some(record) = r.next_record() {
                        match record {
                            // record.discard is 0 in this version: rustls has copied the record
                            Ok(a) => plain.extend_from_slice(a.payload),
                            Err(e) => {
                                error = Some(e);
                                break;
                            }
                        }
                    }
                }
                Ok(ConnectionState::PeerClosed) => *flags |= ENDED,
                Ok(ConnectionState::WriteTraffic(mut w)) => {
                    *flags |= READY;
                    if app.len() > took {
                        let done = append(out, |room| match w.encrypt(app, room) {
                            Ok(n) => Ok(n),
                            Err(EncryptError::InsufficientSize(s)) => Err(Some(s.required_size)),
                            Err(EncryptError::EncryptExhausted) => Err(None),
                        });
                        if done {
                            took = app.len();
                        } else {
                            error = Some(Error::EncryptError);
                        }
                    }
                    wait = true;
                }
                Ok(ConnectionState::BlockedHandshake | ConnectionState::Closed) => wait = true,
                // Early data is for servers; a state we do not know must not be taken for success.
                Ok(_) => error = Some(Error::HandshakeNotComplete),
            }
            drop_front(inb, used, discard);
            self.asked |= ASKED.swap(false, Ordering::Relaxed);
            if let Some(e) = error {
                self.fail(&e);
                errors += 1;
                wait = errors == 2;
            }
            if wait {
                return took;
            }
        }
    }
}

/// Programs have no certificate to show. This stands where rustls would look for one, only to notice that
/// the server asked: if it then breaks off, that is the likely reason.
#[derive(Debug)]
pub struct NoCertificate;

static ASKED: AtomicBool = AtomicBool::new(false); // set and read within one call of process_tls_records

impl ResolvesClientCert for NoCertificate {
    fn resolve(&self, _: &[&[u8]], _: &[SignatureScheme]) -> Option<Arc<CertifiedKey>> {
        ASKED.store(true, Ordering::Relaxed);
        None
    }
    fn has_certs(&self) -> bool {
        false
    }
}

/// Lets `f` write at the end of `out`, with more room if it asks for it (Err(Some(size))).
fn append(out: &mut Vec<u8>, mut f: impl FnMut(&mut [u8]) -> Result<usize, Option<usize>>) -> bool {
    let at = out.len();
    let mut room = 0;
    loop {
        out.resize(at + room, 0);
        match f(&mut out[at..]) {
            Ok(n) => {
                out.truncate(at + n);
                return true;
            }
            Err(Some(size)) if size > room => room = size,
            Err(_) => {
                out.truncate(at);
                return false;
            }
        }
    }
}

fn drop_front(b: &mut [u8], used: &mut usize, n: usize) {
    if n > 0 {
        b.copy_within(n..*used, 0);
        *used -= n;
    }
}
