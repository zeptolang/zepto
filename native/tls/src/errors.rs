//! The reasons for a failure as numbers. The words for them are in native/rt/tls.c.
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use core::sync::atomic::{AtomicU32, Ordering};

use rustls::pki_types::ServerName;
use rustls::{AlertDescription, CertificateError, Error, InvalidMessage, PeerIncompatible};

// The same numbers stand in native/rt/tls.h.
pub const EXPIRED: u32 = 1;
pub const NOT_YET: u32 = 2;
pub const WRONG_NAME: u32 = 3; // text: the names in the certificate
pub const UNKNOWN_ISSUER: u32 = 4;
pub const SELF_SIGNED: u32 = 5;
pub const NOT_A_CA: u32 = 6;
pub const CONSTRAINTS: u32 = 7;
pub const PURPOSE: u32 = 8;
pub const BLOCKED: u32 = 9;
pub const WEAK: u32 = 10;
pub const BAD_SIGNATURE: u32 = 11;
pub const BAD_CERTIFICATE: u32 = 12;
pub const CA_AS_SERVER: u32 = 13;
// 14 is a number of the system, see tls.h
pub const REVOKED: u32 = 15;
pub const NOT_TLS: u32 = 20;
pub const OLD_VERSION: u32 = 21;
pub const NOTHING_IN_COMMON: u32 = 22;
pub const DAMAGED: u32 = 23;
pub const ALERT: u32 = 24; // text: what the server said
pub const NO_HTTP11: u32 = 25;
pub const PROTOCOL: u32 = 26; // text: details
pub const CLIENT_CERTIFICATE: u32 = 27;

/// What the verifier found, finer than rustls' error can say. One thread, so one place is enough:
/// Conn clears it before and reads it right after the call that may set it.
static FOUND: AtomicU32 = AtomicU32::new(0);

pub fn found(code: u32) {
    FOUND.store(code, Ordering::Relaxed);
}

/// ready: the handshake was done; asked: the server has asked for a certificate of the client.
pub fn explain(e: &Error, ready: bool, asked: bool) -> (u32, String) {
    let found = FOUND.swap(0, Ordering::Relaxed);
    if let Error::InvalidCertificate(why) = e {
        let text = match why {
            CertificateError::NotValidForNameContext { expected, presented } => names(expected, presented),
            _ => String::new(),
        };
        if found != 0 {
            return (found, text);
        }
        return match why {
            // only from the signature of the handshake: the chain is done by then
            CertificateError::BadSignature => (BAD_SIGNATURE, String::new()),
            CertificateError::UnsupportedSignatureAlgorithmContext { .. }
            | CertificateError::UnsupportedSignatureAlgorithmForPublicKeyContext { .. } => (WEAK, String::new()),
            _ => (BAD_CERTIFICATE, text),
        };
    }
    let code = match e {
        Error::InvalidMessage(InvalidMessage::InvalidContentType | InvalidMessage::UnknownProtocolVersion) => NOT_TLS,
        Error::DecryptError | Error::PeerSentOversizedRecord => DAMAGED,
        Error::NoApplicationProtocol => NO_HTTP11,
        Error::PeerIncompatible(
            PeerIncompatible::ServerDoesNotSupportTls12Or13 | PeerIncompatible::ServerTlsVersionIsDisabledByOurConfig,
        ) => OLD_VERSION,
        Error::PeerIncompatible(_) => NOTHING_IN_COMMON,
        Error::AlertReceived(AlertDescription::CertificateRequired) => CLIENT_CERTIFICATE,
        Error::AlertReceived(a) if ready => return (ALERT, format!("{a:?}")),
        Error::AlertReceived(a) => match a {
            // TLS 1.2 has no alert of its own for this
            AlertDescription::HandshakeFailure | AlertDescription::BadCertificate if asked => CLIENT_CERTIFICATE,
            AlertDescription::ProtocolVersion => OLD_VERSION,
            AlertDescription::HandshakeFailure | AlertDescription::InsufficientSecurity => NOTHING_IN_COMMON,
            AlertDescription::NoApplicationProtocol => NO_HTTP11,
            _ => return (ALERT, format!("{a:?}")),
        },
        _ => return (PROTOCOL, format!("{e:?}")),
    };
    (code, String::new())
}

/// What the certificate is for: webpki's `DnsName("a.example")` and so on as "a.example, b.example and 5
/// more"; for an IP address only the addresses.
fn names(expected: &ServerName<'_>, presented: &[String]) -> String {
    let ip = matches!(expected, ServerName::IpAddress(_));
    let mut out = String::new();
    let fit: Vec<&String> = presented.iter().filter(|p| p.starts_with("IpAddress") == ip).collect();
    for (i, p) in fit.iter().enumerate() {
        if i == 3 {
            out += &format!(" and {} more", fit.len() - 3);
            break;
        }
        if i > 0 {
            out += ", ";
        }
        // The certificate is not trusted: only letters that cannot do harm in a log.
        let name = p.split_once('(').map_or(p.as_str(), |(_, n)| n.trim_end_matches(')').trim_matches('"'));
        out.extend(name.chars().take(100).map(|c| if c.is_ascii_graphic() { c } else { '?' }));
    }
    out
}
