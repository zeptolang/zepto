//! Who is trusted: the roots, and the check of a server's certificates against them.
//!
//! The work is done by webpki. Around it stand five rules of Go's crypto/x509 that webpki leaves to its
//! caller, so that native programs and those of the Go build trust the same servers: a root whose time
//! is over counts for nothing, a certificate that is itself in the list of roots is trusted even if it
//! calls itself a CA (as `openssl req -x509` makes them), keys of a list are refused wherever they
//! stand in the chain, that list can be changed without a new blob, and a purpose of "any" is one.
use alloc::vec::Vec;
use core::time::Duration;

use ring::digest::{digest, SHA256};
use rustls::client::danger::{HandshakeSignatureValid, ServerCertVerified, ServerCertVerifier};
use rustls::crypto::{verify_tls12_signature, verify_tls13_signature, WebPkiSupportedAlgorithms};
use rustls::pki_types::{CertificateDer, ServerName, TrustAnchor, UnixTime};
use rustls::{CertificateError, DigitallySignedStruct, Error, SignatureScheme};
use webpki::{EndEntityCert, ExtendedKeyUsageValidator, KeyPurposeId, KeyPurposeIdIter, KeyUsage};
use webpki::{RequiredEkuNotFoundContext, VerifiedPath};

use crate::errors::{self, found};

struct Root {
    not_before: u64,
    not_after: u64,
    hash: [u8; 32], // of the whole certificate
}

#[derive(Default)]
pub struct Roots {
    anchors: Vec<TrustAnchor<'static>>,
    more: Vec<Root>, // more[i] belongs to anchors[i]
}

fn sha256(b: &[u8]) -> [u8; 32] {
    let mut h = [0; 32];
    h.copy_from_slice(digest(&SHA256, b).as_ref());
    h
}

impl Roots {
    pub fn new() -> Self {
        Self::default()
    }

    /// False for what cannot be a root: no certificate, or one webpki or we cannot read.
    pub fn add(&mut self, der: &[u8]) -> bool {
        let hash = sha256(der);
        if self.more.iter().any(|r| r.hash == hash) {
            return true; // files and folders of a system hold the same roots twice
        }
        let cert = CertificateDer::from(der);
        let Ok(anchor) = webpki::anchor_from_trusted_cert(&cert) else { return false };
        let Some((not_before, not_after)) = validity(der) else { return false };
        self.anchors.push(anchor.to_owned());
        self.more.push(Root { not_before, not_after, hash });
        true
    }
}

/// A piece of DER.
#[repr(C)]
pub struct Piece {
    p: *const u8,
    n: usize,
}

/// The check of a chain by the system (macOS: SecTrust) for the name of the connection, which tls.c
/// knows: n certificates, the server's own first. Returns 0 if it trusts them, else a number of errors.rs.
pub type SystemVerify = unsafe extern "C" fn(chain: *const Piece, n: usize) -> u32;

pub struct Verifier {
    roots: Roots,
    blocked: &'static [u8], // hashes of 32 bytes, one after the other
    system: Option<SystemVerify>,
    algorithms: WebPkiSupportedAlgorithms,
}

impl core::fmt::Debug for Verifier {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("Verifier")
    }
}

impl Verifier {
    pub fn new(
        roots: Roots,
        blocked: &'static [u8],
        system: Option<SystemVerify>,
        algorithms: WebPkiSupportedAlgorithms,
    ) -> Self {
        Self { roots, blocked, system, algorithms }
    }

    /// spki: the key as it stands in the certificate, with its outer SEQUENCE, as Go hashes it.
    fn is_blocked(&self, spki: &[u8]) -> bool {
        let h = sha256(spki);
        self.blocked.chunks_exact(32).any(|b| b == h)
    }

    /// Asked by webpki for every complete chain it finds; an error makes it look for another one.
    fn path(&self, path: &VerifiedPath<'_>, now: UnixTime) -> Result<(), webpki::Error> {
        let spki = path.end_entity().subject_public_key_info();
        if self.is_blocked(spki.as_ref())
            || self.is_blocked(webpki::spki_for_anchor(path.anchor()).as_ref())
            || path.intermediate_certificates().any(|c| self.is_blocked(c.subject_public_key_info().as_ref()))
        {
            return Err(webpki::Error::CertDistrusted);
        }
        // The anchor is one of ours, not a copy, so its place in memory says which.
        let i = self.roots.anchors.iter().position(|a| core::ptr::eq(a, path.anchor()));
        in_time(&self.roots.more[i.ok_or(webpki::Error::UnknownIssuer)?], now)
    }

    fn check(
        &self,
        server: &CertificateDer<'_>,
        others: &[CertificateDer<'_>],
        name: &ServerName<'_>,
        now: UnixTime,
    ) -> Result<(), webpki::Error> {
        let cert = EndEntityCert::try_from(server)?;
        let hash = sha256(server);
        if let Some(root) = self.roots.more.iter().find(|r| r.hash == hash) {
            in_time(root, now)?;
            if self.is_blocked(cert.subject_public_key_info().as_ref()) {
                return Err(webpki::Error::CertDistrusted);
            }
        } else {
            let each = |p: &VerifiedPath<'_>| self.path(p, now);
            cert.verify_for_usage(self.algorithms.all, &self.roots.anchors, others, now, ForServers, None, Some(&each))?;
        }
        cert.verify_is_valid_for_subject_name(name)
    }

    fn ask_system(
        &self,
        verify: SystemVerify,
        server: &CertificateDer<'_>,
        others: &[CertificateDer<'_>],
        name: &ServerName<'_>,
    ) -> Result<(), CertificateError> {
        let refuse = |e| reason(e, server);
        let cert = EndEntityCert::try_from(server).map_err(refuse)?;
        let mut chain = Vec::with_capacity(1 + others.len());
        for c in core::iter::once(server).chain(others) {
            // The system does not say which way it went, so a blocked key anywhere is refused.
            let spki = match EndEntityCert::try_from(c) {
                Ok(e) => e.subject_public_key_info(),
                Err(_) => continue, // junk beside the chain: the system shall not see it either
            };
            if self.is_blocked(spki.as_ref()) {
                return Err(refuse(webpki::Error::CertDistrusted));
            }
            chain.push(Piece { p: c.as_ptr(), n: c.len() });
        }
        // SAFETY: chain, and the certificates it points to, live until the call is over.
        let code = unsafe { verify(chain.as_ptr(), chain.len()) };
        // The name is checked by us in any case (it must not hang on the settings of a policy), and first
        // when that is what the system says, because we know the names.
        if code == 0 || code == errors::WRONG_NAME {
            cert.verify_is_valid_for_subject_name(name).map_err(refuse)?;
        }
        if code == 0 {
            return Ok(());
        }
        if code == errors::UNKNOWN_ISSUER {
            return Err(refuse(webpki::Error::UnknownIssuer)); // it looks whether the certificate signs itself
        }
        found(code);
        Err(match code {
            errors::EXPIRED => CertificateError::Expired,
            errors::NOT_YET => CertificateError::NotValidYet,
            errors::WRONG_NAME => CertificateError::NotValidForName,
            errors::REVOKED => CertificateError::Revoked,
            _ => CertificateError::UnknownIssuer,
        })
    }
}

/// What a certificate may be used for, asked for every one of the chain that says it: for servers, or for
/// anything. (webpki's own rule does not know "anything", with which some companies sign for themselves.)
struct ForServers;

impl ExtendedKeyUsageValidator for ForServers {
    fn validate(&self, ids: KeyPurposeIdIter<'_, '_>) -> Result<(), webpki::Error> {
        let mut none = true;
        let server = KeyPurposeId::new(&[0x2b, 6, 1, 5, 5, 7, 3, 1]); // 1.3.6.1.5.5.7.3.1
        let any = KeyPurposeId::new(&[0x55, 0x1d, 0x25, 0]); // 2.5.29.37.0
        for id in ids {
            let id = id?;
            if id == server || id == any {
                return Ok(());
            }
            none = false;
        }
        if none {
            return Ok(());
        }
        let (required, present) = (KeyUsage::server_auth(), Vec::new());
        Err(webpki::Error::RequiredEkuNotFoundContext(RequiredEkuNotFoundContext { required, present }))
    }
}

fn in_time(r: &Root, time: UnixTime) -> Result<(), webpki::Error> {
    let at = |s| UnixTime::since_unix_epoch(Duration::from_secs(s));
    if time.as_secs() < r.not_before {
        return Err(webpki::Error::CertNotValidYet { time, not_before: at(r.not_before) });
    }
    if time.as_secs() > r.not_after {
        return Err(webpki::Error::CertExpired { time, not_after: at(r.not_after) });
    }
    Ok(())
}

impl ServerCertVerifier for Verifier {
    fn verify_server_cert(
        &self,
        server: &CertificateDer<'_>,
        others: &[CertificateDer<'_>],
        name: &ServerName<'_>,
        _ocsp: &[u8],
        now: UnixTime,
    ) -> Result<ServerCertVerified, Error> {
        found(0);
        match self.system {
            Some(verify) => self.ask_system(verify, server, others, name)?,
            None => self.check(server, others, name, now).map_err(|e| reason(e, server))?,
        }
        Ok(ServerCertVerified::assertion())
    }

    // The signature over the handshake proves that the server has the key of its certificate.
    fn verify_tls12_signature(
        &self,
        message: &[u8],
        cert: &CertificateDer<'_>,
        dss: &DigitallySignedStruct,
    ) -> Result<HandshakeSignatureValid, Error> {
        verify_tls12_signature(message, cert, dss, &self.algorithms)
    }

    fn verify_tls13_signature(
        &self,
        message: &[u8],
        cert: &CertificateDer<'_>,
        dss: &DigitallySignedStruct,
    ) -> Result<HandshakeSignatureValid, Error> {
        verify_tls13_signature(message, cert, dss, &self.algorithms)
    }

    fn supported_verify_schemes(&self) -> Vec<SignatureScheme> {
        self.algorithms.supported_schemes()
    }
}

/// The error for rustls, which picks the alert for the server by it, and through found() the finer one
/// for our own text.
fn reason(e: webpki::Error, server: &CertificateDer<'_>) -> CertificateError {
    use webpki::Error::*;
    let signs_itself = || EndEntityCert::try_from(server).is_ok_and(|c| c.issuer() == c.subject());
    let (code, error) = match e {
        CertExpired { time, not_after } => (errors::EXPIRED, CertificateError::ExpiredContext { time, not_after }),
        CertNotValidYet { time, not_before } => {
            (errors::NOT_YET, CertificateError::NotValidYetContext { time, not_before })
        }
        CertNotValidForName(c) => (
            errors::WRONG_NAME,
            CertificateError::NotValidForNameContext { expected: c.expected, presented: c.presented },
        ),
        UnknownIssuer | CaUsedAsEndEntity if signs_itself() => (errors::SELF_SIGNED, CertificateError::UnknownIssuer),
        UnknownIssuer => (errors::UNKNOWN_ISSUER, CertificateError::UnknownIssuer),
        EndEntityUsedAsCa | PathLenConstraintViolated => (errors::NOT_A_CA, CertificateError::UnknownIssuer),
        NameConstraintViolation => (errors::CONSTRAINTS, CertificateError::UnknownIssuer),
        RequiredEkuNotFoundContext(_) => (errors::PURPOSE, CertificateError::InvalidPurpose),
        CertDistrusted => (errors::BLOCKED, CertificateError::Revoked),
        UnsupportedSignatureAlgorithmContext(_) | UnsupportedSignatureAlgorithmForPublicKeyContext(_) => {
            (errors::WEAK, CertificateError::UnknownIssuer)
        }
        InvalidSignatureForPublicKey => (errors::BAD_SIGNATURE, CertificateError::BadSignature),
        CaUsedAsEndEntity => (errors::CA_AS_SERVER, CertificateError::UnknownIssuer),
        // broken DER, an extension nobody knows that says it matters, far too long chains
        _ => (errors::BAD_CERTIFICATE, CertificateError::BadEncoding),
    };
    found(code);
    error
}

// --- the time in which a root is valid ----------------------------------------------------------

/// One element of DER at the start of b: its tag, its contents, what follows.
fn element(b: &[u8]) -> Option<(u8, &[u8], &[u8])> {
    let (&tag, b) = b.split_first()?;
    let (&first, mut b) = b.split_first()?;
    let mut n = first as usize;
    if n >= 0x80 {
        let k = n - 0x80;
        if k == 0 || k > 4 || k > b.len() {
            return None;
        }
        n = b[..k].iter().fold(0, |n, &x| n << 8 | x as usize);
        b = &b[k..];
    }
    (n <= b.len()).then(|| (tag, &b[..n], &b[n..]))
}

/// notBefore and notAfter of a certificate, in seconds since 1970.
fn validity(der: &[u8]) -> Option<(u64, u64)> {
    let (_, cert, _) = element(der)?;
    let (_, mut tbs, _) = element(cert)?;
    if tbs.first() == Some(&0xa0) {
        tbs = element(tbs)?.2; // the version; certificates of version 1 have none
    }
    for _ in 0..3 {
        tbs = element(tbs)?.2; // the number, the algorithm, the issuer
    }
    let (tag, times, _) = element(tbs)?;
    let (t1, from, rest) = element(times)?;
    let (t2, to, _) = element(rest)?;
    (tag == 0x30).then_some((seconds(t1, from)?, seconds(t2, to)?))
}

/// UTCTime (YYMMDDHHMMSSZ, 1950 to 2049) or GeneralizedTime (YYYYMMDDHHMMSSZ).
fn seconds(tag: u8, b: &[u8]) -> Option<u64> {
    let two = |i: usize| {
        let d = b.get(i..i + 2)?;
        (d[0].is_ascii_digit() && d[1].is_ascii_digit()).then(|| (d[0] - b'0') as u64 * 10 + (d[1] - b'0') as u64)
    };
    let (year, i) = match tag {
        0x17 => (two(0)? + if two(0)? < 50 { 2000 } else { 1900 }, 2),
        0x18 => (two(0)? * 100 + two(2)?, 4),
        _ => return None,
    };
    let (month, day, hour, minute, second) = (two(i)?, two(i + 2)?, two(i + 4)?, two(i + 6)?, two(i + 8)?);
    if b.len() != i + 11 || b[i + 10] != b'Z' || !(1..=12).contains(&month) || !(1..=31).contains(&day) {
        return None;
    }
    // days since 1970 by the usual count from 1 March; before 1970 is as good as 1970 here
    let (y, m) = if month > 2 { (year, month - 3) } else { (year - 1, month + 9) };
    let days = y * 365 + y / 4 - y / 100 + y / 400 + (153 * m + 2) / 5 + day - 1;
    Some(days.saturating_sub(719468) * 86400 + hour * 3600 + minute * 60 + second)
}
