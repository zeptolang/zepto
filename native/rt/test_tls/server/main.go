// The other side of the tests of tls.c: a certificate authority of its own and servers that do right and
// wrong, and the client of the Go build to compare with.
//
//	server serve DIR     makes the certificates, writes DIR/cases (name, port, host, path, want), serves
//	                     until its input ends
//	server client        requests from stdin, as ../test_fetch/prog.zepto, with the http.Client of
//	                     runtime/web.go; every name leads to 127.0.0.1
package main

import (
	"bufio"
	"bytes"
	"context"
	"crypto"
	"crypto/ecdsa"
	"crypto/ed25519"
	"crypto/elliptic"
	"crypto/rand"
	"crypto/rsa"
	"crypto/sha256"
	"crypto/tls"
	"crypto/x509"
	"crypto/x509/pkix"
	"encoding/asn1"
	"encoding/hex"
	"encoding/pem"
	"errors"
	"fmt"
	"io"
	"log"
	"math/big"
	mrand "math/rand"
	"net"
	"net/http"
	"net/url"
	"os"
	"path/filepath"
	"sort"
	"strconv"
	"strings"
	"sync/atomic"
	"time"
)

func must[T any](v T, err error) T {
	if err != nil {
		panic(err)
	}
	return v
}

// --- certificates ---

type pair struct {
	cert *x509.Certificate
	der  []byte
	key  crypto.Signer
}

var serial atomic.Int64

func newKey(kind string) crypto.Signer {
	switch kind {
	case "rsa1024":
		return must(rsa.GenerateKey(rand.Reader, 1024))
	case "rsa2048":
		return must(rsa.GenerateKey(rand.Reader, 2048))
	case "rsa4096":
		return must(rsa.GenerateKey(rand.Reader, 4096))
	case "p384":
		return must(ecdsa.GenerateKey(elliptic.P384(), rand.Reader))
	case "p521":
		return must(ecdsa.GenerateKey(elliptic.P521(), rand.Reader))
	case "ed25519":
		_, k, err := ed25519.GenerateKey(rand.Reader)
		return must(k, err)
	}
	return must(ecdsa.GenerateKey(elliptic.P256(), rand.Reader))
}

var day = 24 * time.Hour

// make signs a certificate; change may alter everything before. by == nil: it signs itself.
func makeCert(name, kind string, by *pair, change func(*x509.Certificate)) *pair {
	t := &x509.Certificate{
		SerialNumber: big.NewInt(1000 + serial.Add(1)),
		Subject:      pkix.Name{CommonName: name, Organization: []string{"Zepto test"}},
		NotBefore:    time.Now().Add(-day), NotAfter: time.Now().Add(90 * day),
		KeyUsage:    x509.KeyUsageDigitalSignature,
		ExtKeyUsage: []x509.ExtKeyUsage{x509.ExtKeyUsageServerAuth},
	}
	if change != nil {
		change(t)
	}
	key := newKey(kind)
	parent, signer := t, key
	if by != nil {
		parent, signer = by.cert, by.key
	}
	der, err := x509.CreateCertificate(rand.Reader, t, parent, key.Public(), signer)
	if err != nil {
		panic(name + ": " + err.Error())
	}
	return &pair{must(x509.ParseCertificate(der)), der, key}
}

func ca(t *x509.Certificate) {
	t.IsCA, t.BasicConstraintsValid, t.ExtKeyUsage = true, true, nil
	t.KeyUsage = x509.KeyUsageCertSign | x509.KeyUsageCRLSign
}

func names(n ...string) func(*x509.Certificate) {
	return func(t *x509.Certificate) {
		for _, x := range n {
			if ip := net.ParseIP(x); ip != nil {
				t.IPAddresses = append(t.IPAddresses, ip)
			} else {
				t.DNSNames = append(t.DNSNames, x)
			}
		}
	}
}

func both(f ...func(*x509.Certificate)) func(*x509.Certificate) {
	return func(t *x509.Certificate) {
		for _, g := range f {
			g(t)
		}
	}
}

func chain(p *pair, more ...*pair) *tls.Config {
	c := tls.Certificate{Certificate: [][]byte{p.der}, PrivateKey: p.key}
	for _, m := range more {
		c.Certificate = append(c.Certificate, m.der)
	}
	return &tls.Config{Certificates: []tls.Certificate{c}, NextProtos: []string{"http/1.1"}}
}

// --- cases ---

type testCase struct {
	name, host, path, want string // want: ok, no (refused), or the start of what Go says
}

var out *os.File
var damageRounds atomic.Int64

func listen() (net.Listener, int) {
	l := must(net.Listen("tcp", "127.0.0.1:0"))
	return l, l.Addr().(*net.TCPAddr).Port
}

func list(c testCase, port int) {
	if c.path == "" {
		c.path = "/"
	}
	fmt.Fprintf(out, "%s %d %s %s %s\n", c.name, port, c.host, c.path, c.want)
}

// handle answers HTTP on a connection that speaks TLS already or will on the first read.
func handle(w http.ResponseWriter, r *http.Request) {
	b, _ := io.ReadAll(r.Body)
	if f := strings.Split(r.URL.Path, "/"); len(f) == 5 { // for `harness many`: /id/round/size/ms
		id, _ := strconv.Atoi(f[1])
		round, _ := strconv.Atoi(f[2])
		size, _ := strconv.Atoi(f[3])
		ms, _ := strconv.Atoi(f[4])
		time.Sleep(time.Duration(ms) * time.Millisecond)
		t := make([]byte, size)
		x := uint32(id)*2654435761 + uint32(round)
		for i := range t {
			x = x*1103515245 + 12345
			t[i] = byte('a' + (x>>16)%26)
		}
		w.Header().Set("X-Echo", r.Header.Get("X-Check"))
		w.Header().Set("Content-Type", "text/plain")
		w.Write(t)
		return
	}
	if n, err := strconv.Atoi(strings.TrimPrefix(r.URL.Path, "/size/")); err == nil {
		w.Header().Set("Content-Length", strconv.Itoa(n))
		w.Write(bytes.Repeat([]byte("0123456789abcdef"), n/16+1)[:n])
		return
	}
	if r.URL.Path == "/sum" {
		fmt.Fprintf(w, "%d %x", len(b), sha256.Sum256(b))
		return
	}
	alpn := "none"
	if r.TLS.NegotiatedProtocol != "" {
		alpn = r.TLS.NegotiatedProtocol
	}
	w.Header().Set("X-Tls", fmt.Sprintf("%s sni=%q alpn=%s", tls.VersionName(r.TLS.Version), r.TLS.ServerName, alpn))
	io.WriteString(w, "hello")
}

var silent = log.New(io.Discard, "", 0)

func serveHTTP(c testCase, cfg *tls.Config) {
	l, port := listen()
	s := &http.Server{Handler: http.HandlerFunc(handle), TLSConfig: cfg, ErrorLog: silent, TLSNextProto: map[string]func(*http.Server, *tls.Conn, http.Handler){}}
	go s.Serve(tls.NewListener(l, cfg))
	list(c, port)
}

// serveRaw gives every connection to f, before TLS.
func serveRaw(c testCase, f func(net.Conn)) {
	l, port := listen()
	go func() {
		for {
			n, err := l.Accept()
			if err != nil {
				return
			}
			go func() {
				defer n.Close()
				f(n)
			}()
		}
	}()
	list(c, port)
}

func readRequest(t io.Reader) { // up to the empty line
	r := bufio.NewReader(t)
	for {
		l, err := r.ReadString('\n')
		if err != nil || strings.TrimSpace(l) == "" {
			return
		}
	}
}

// slow sends one byte at a time.
type slow struct{ net.Conn }

func (s slow) Write(p []byte) (int, error) {
	for i := range p {
		if _, err := s.Conn.Write(p[i : i+1]); err != nil {
			return i, err
		}
		if i%64 == 0 {
			time.Sleep(50 * time.Microsecond)
		}
	}
	return len(p), nil
}

// late reads slowly, through a small buffer.
type late struct{ net.Listener }
type lateConn struct{ net.Conn }

func (l late) Accept() (net.Conn, error) {
	c, err := l.Listener.Accept()
	if err != nil {
		return nil, err
	}
	c.(*net.TCPConn).SetReadBuffer(8192)
	return lateConn{c}, nil
}

func (c lateConn) Read(p []byte) (int, error) {
	time.Sleep(200 * time.Microsecond)
	return c.Conn.Read(p)
}

// damaged changes what the server sends, once, at a random place of the first `span` bytes.
type damaged struct {
	net.Conn
	at, seen int
	kind     int
	r        *mrand.Rand
}

func (d *damaged) Write(p []byte) (int, error) {
	n := len(p)
	if d.at >= 0 && d.seen+n > d.at {
		i := d.at - d.seen
		d.at = -1
		p = bytes.Clone(p)
		switch d.kind {
		case 0: // one bit
			p[i] ^= 1 << d.r.Intn(8)
		case 1: // another byte
			p[i] = byte(d.r.Intn(256))
		case 2: // a byte too few
			p = append(p[:i], p[i+1:]...)
		case 3: // some too many
			extra := make([]byte, 1+d.r.Intn(40))
			d.r.Read(extra)
			p = append(p[:i:i], append(extra, p[i:]...)...)
		case 4: // the rest is noise
			d.r.Read(p[i:])
		case 5: // cut
			d.Conn.Write(p[:i])
			d.Conn.Close()
			return 0, errors.New("cut")
		case 6: // a stretch twice
			j := max(0, i-d.r.Intn(200))
			p = append(p[:i:i], p[j:]...)
		case 7: // a length made huge: zeros and ones
			for k := i; k < min(i+3, len(p)); k++ {
				p[k] = []byte{0, 0xff}[d.r.Intn(2)]
			}
		}
	}
	d.seen += n
	if _, err := d.Conn.Write(p); err != nil {
		return 0, err
	}
	return n, nil
}

func serve(dir string) {
	out = must(os.Create(filepath.Join(dir, "cases.tmp")))
	root := makeCert("Zepto root", "", nil, ca)
	other := makeCert("Unknown root", "", nil, ca)
	inter := makeCert("Zepto intermediate", "", root, ca)
	expiredRoot := makeCert("Expired root", "", nil, both(ca, func(t *x509.Certificate) { t.NotAfter = time.Now().Add(-time.Hour) }))
	rsaRoot := makeCert("Zepto RSA root", "rsa2048", nil, ca)
	own := makeCert("own", "", nil, names("localhost"))                // signs itself, and is trusted
	ownCA := makeCert("own CA", "", nil, both(ca, names("localhost"))) // as openssl req -x509 makes them
	ownOld := makeCert("own old", "", nil, both(names("localhost"), func(t *x509.Certificate) { t.NotAfter = time.Now().Add(-time.Hour) }))
	blocked := makeCert("Blocked intermediate", "", root, ca)

	var trusted []byte
	for _, p := range []*pair{root, rsaRoot, expiredRoot, own, ownCA, ownOld} {
		trusted = append(trusted, []byte("# "+p.cert.Subject.CommonName+"\n")...)
		trusted = append(trusted, pem.EncodeToMemory(&pem.Block{Type: "CERTIFICATE", Bytes: p.der})...)
	}
	// Once more, one root, so that a list with it twice is tested as well.
	trusted = append(trusted, pem.EncodeToMemory(&pem.Block{Type: "CERTIFICATE", Bytes: root.der})...)
	if more, err := os.ReadFile(filepath.Join(dir, "sha1-root.pem")); err == nil { // see compare.py
		trusted = append(trusted, more...)
	}
	must(0, os.WriteFile(filepath.Join(dir, "ca.pem"), trusted, 0o644))
	must(0, os.WriteFile(filepath.Join(dir, "other.pem"), pem.EncodeToMemory(&pem.Block{Type: "CERTIFICATE", Bytes: other.der}), 0o644))
	h := sha256.Sum256(blocked.cert.RawSubjectPublicKeyInfo)
	must(0, os.WriteFile(filepath.Join(dir, "blocked"), []byte(hex.EncodeToString(h[:])), 0o644))
	lh := makeCert("localhost", "", root, names("localhost", "127.0.0.1", "::1"))
	keyDer := must(x509.MarshalPKCS8PrivateKey(lh.key))
	must(0, os.WriteFile(filepath.Join(dir, "localhost.pem"), append(pem.EncodeToMemory(&pem.Block{Type: "CERTIFICATE", Bytes: lh.der}),
		pem.EncodeToMemory(&pem.Block{Type: "PRIVATE KEY", Bytes: keyDer})...), 0o600))

	web := func(name, host, want string, cfg *tls.Config) { serveHTTP(testCase{name, host, "", want}, cfg) }
	leaf := func(by *pair, change func(*x509.Certificate)) *pair { return makeCert("leaf", "", by, change) }
	local := names("localhost")

	// who may be trusted
	web("good", "localhost", "ok", chain(lh))
	web("good-ip", "127.0.0.1", "ok", chain(lh))
	web("good-intermediate", "localhost", "ok", chain(leaf(inter, local), inter))
	web("good-intermediate-and-root", "localhost", "ok", chain(leaf(inter, local), inter, root))
	web("good-wrong-order", "localhost", "ok", chain(leaf(inter, local), other, root, inter))
	web("good-upper-case", "LOCALHOST", "ok", chain(lh))
	web("expired", "localhost", "no", chain(leaf(root, both(local, func(t *x509.Certificate) { t.NotAfter = time.Now().Add(-time.Hour) }))))
	web("not-yet-valid", "localhost", "no", chain(leaf(root, both(local, func(t *x509.Certificate) { t.NotBefore = time.Now().Add(time.Hour) }))))
	web("wrong-name", "localhost", "no", chain(leaf(root, names("www.example.test", "mail.example.test"))))
	web("no-names", "localhost", "no", chain(leaf(root, func(t *x509.Certificate) { t.Subject.CommonName = "localhost" })))
	web("many-names", "n77.example.test", "ok", chain(leaf(root, func(t *x509.Certificate) {
		for i := range 100 {
			t.DNSNames = append(t.DNSNames, fmt.Sprintf("n%d.example.test", i))
		}
	})))
	web("wildcard", "a.example.test", "ok", chain(leaf(root, names("*.example.test"))))
	web("wildcard-two-levels", "a.b.example.test", "no", chain(leaf(root, names("*.example.test"))))
	web("wildcard-base", "example.test", "no", chain(leaf(root, names("*.example.test"))))
	web("wildcard-inside", "a.example.test", "no", chain(leaf(root, names("a.*.test"))))
	web("wildcard-part", "a.example.test", "no", chain(leaf(root, names("*a.example.test"))))
	web("underscore", "my_host.example.test", "ok", chain(leaf(root, names("my_host.example.test"))))
	web("dot-at-the-end", "a.example.test.", "ok", chain(leaf(root, names("a.example.test"))))
	web("ip-without-entry", "127.0.0.1", "no", chain(leaf(root, local)))
	web("ip-as-a-name", "127.0.0.1", "no", chain(leaf(root, func(t *x509.Certificate) { t.DNSNames = []string{"127.0.0.1"} })))
	web("ip-wrong", "127.0.0.1", "no", chain(leaf(root, names("127.0.0.2"))))
	web("self-signed", "localhost", "no", chain(leaf(nil, local)))
	web("self-signed-ca", "localhost", "no", chain(leaf(nil, both(ca, local))))
	web("self-signed-trusted", "localhost", "ok", chain(own))
	web("self-signed-ca-trusted", "localhost", "ok", chain(ownCA))
	web("self-signed-ca-trusted-wrong-name", "a.example.test", "no", chain(ownCA))
	web("self-signed-trusted-expired", "localhost", "no", chain(ownOld))
	web("unknown-root", "localhost", "no", chain(leaf(other, local)))
	web("unknown-root-sent", "localhost", "no", chain(leaf(other, local), other))
	web("missing-intermediate", "localhost", "no", chain(leaf(inter, local)))
	web("blocked-issuer", "localhost", "ok", chain(leaf(blocked, local), blocked)) // ok for Go, which has another list
	notCA := leaf(root, names("www.example.test"))
	web("issuer-is-a-site", "localhost", "no", chain(leaf(notCA, local), notCA))
	noBasic := makeCert("No constraints", "", root, func(t *x509.Certificate) { t.KeyUsage = x509.KeyUsageCertSign })
	web("issuer-without-constraints", "localhost", "no", chain(leaf(noBasic, local), noBasic))
	short := makeCert("Path length 0", "", root, both(ca, func(t *x509.Certificate) { t.MaxPathLenZero = true }))
	deep := makeCert("Below path length 0", "", short, ca)
	web("path-too-long", "localhost", "no", chain(leaf(deep, local), deep, short))
	oldInter := makeCert("Old intermediate", "", root, both(ca, func(t *x509.Certificate) { t.NotAfter = time.Now().Add(-time.Hour) }))
	web("expired-intermediate", "localhost", "no", chain(leaf(oldInter, local), oldInter))
	web("expired-root", "localhost", "no", chain(leaf(expiredRoot, local)))
	only := func(permit, exclude string) *pair {
		return makeCert("Constrained "+permit+exclude, "", root, both(ca, func(t *x509.Certificate) {
			t.PermittedDNSDomainsCritical = true
			if permit != "" {
				t.PermittedDNSDomains = []string{permit}
			}
			if exclude != "" {
				t.ExcludedDNSDomains = []string{exclude}
			}
		}))
	}
	c := only("example.test", "")
	web("constraints-kept", "a.example.test", "ok", chain(leaf(c, names("a.example.test")), c))
	web("constraints-broken", "localhost", "no", chain(leaf(c, local), c))
	c = only("", "localhost")
	web("constraints-excluded", "localhost", "no", chain(leaf(c, local), c))
	web("for-clients", "localhost", "no", chain(leaf(root, both(local, func(t *x509.Certificate) { t.ExtKeyUsage = []x509.ExtKeyUsage{x509.ExtKeyUsageClientAuth} }))))
	web("no-purpose", "localhost", "ok", chain(leaf(root, both(local, func(t *x509.Certificate) { t.ExtKeyUsage = nil }))))
	web("any-purpose", "localhost", "any", chain(leaf(root, both(local, func(t *x509.Certificate) { t.ExtKeyUsage = []x509.ExtKeyUsage{x509.ExtKeyUsageAny} }))))
	mail := makeCert("For mail", "", root, both(ca, func(t *x509.Certificate) { t.ExtKeyUsage = []x509.ExtKeyUsage{x509.ExtKeyUsageEmailProtection} }))
	web("issuer-for-mail", "localhost", "no", chain(leaf(mail, local), mail))
	unknown := pkix.Extension{Id: asn1.ObjectIdentifier{1, 2, 3, 4}, Critical: true, Value: []byte{5, 0}}
	web("unknown-critical-extension", "localhost", "no", chain(leaf(root, both(local, func(t *x509.Certificate) { t.ExtraExtensions = []pkix.Extension{unknown} }))))
	web("leaf-is-a-ca", "localhost", "any", chain(leaf(root, both(ca, local))))
	forged := leaf(root, local)
	forged.der = bytes.Clone(forged.der)
	forged.der[len(forged.der)-5] ^= 1
	web("forged-signature", "localhost", "no", chain(forged))
	thief := leaf(root, local)
	web("stolen-certificate", "localhost", "no", &tls.Config{Certificates: []tls.Certificate{{Certificate: [][]byte{lh.der}, PrivateKey: wrongKey{thief.key, lh.key.Public()}}}})

	// kinds of keys and signatures
	for _, k := range []string{"rsa2048", "rsa4096", "p384", "ed25519"} {
		web("key-"+k, "localhost", "ok", chain(makeCert("leaf", k, root, local)))
	}
	web("key-p521", "localhost", "any", chain(makeCert("leaf", "p521", root, local)))
	web("signed-by-rsa", "localhost", "ok", chain(leaf(rsaRoot, local)))
	web("signed-by-rsa-pss", "localhost", "ok", chain(leaf(rsaRoot, both(local, func(t *x509.Certificate) { t.SignatureAlgorithm = x509.SHA256WithRSAPSS }))))
	web("weak-rsa1024", "localhost", "any", chain(makeCert("leaf", "rsa1024", root, local)))
	weakCA := makeCert("Weak CA", "rsa1024", root, ca)
	web("weak-issuer-rsa1024", "localhost", "any", chain(leaf(weakCA, local), weakCA))
	for _, f := range []string{"sha1", "sha1-issuer"} { // made by openssl (compare.py): Go signs no SHA-1
		if c, err := tls.LoadX509KeyPair(filepath.Join(dir, f+".pem"), filepath.Join(dir, f+".key")); err == nil {
			web("weak-"+f, "localhost", "no", &tls.Config{Certificates: []tls.Certificate{c}})
		}
	}

	// the protocol
	with := func(f func(*tls.Config)) *tls.Config { c := chain(lh); f(c); return c }
	ver := func(lo, hi uint16) *tls.Config {
		return with(func(c *tls.Config) { c.MinVersion, c.MaxVersion = lo, hi })
	}
	web("tls-1.0", "localhost", "no", ver(tls.VersionTLS10, tls.VersionTLS10))
	web("tls-1.1", "localhost", "no", ver(tls.VersionTLS10, tls.VersionTLS11))
	web("tls-1.2", "localhost", "ok", ver(tls.VersionTLS12, tls.VersionTLS12))
	web("tls-1.3", "localhost", "ok", ver(tls.VersionTLS13, tls.VersionTLS13))
	suites := func(s ...uint16) *tls.Config {
		c := chain(makeCert("leaf", "rsa2048", root, local))
		c.MaxVersion, c.CipherSuites = tls.VersionTLS12, s
		return c
	}
	web("tls-1.2-aes128", "localhost", "ok", suites(tls.TLS_ECDHE_RSA_WITH_AES_128_GCM_SHA256))
	web("tls-1.2-aes256", "localhost", "ok", suites(tls.TLS_ECDHE_RSA_WITH_AES_256_GCM_SHA384))
	web("tls-1.2-chacha20", "localhost", "ok", suites(tls.TLS_ECDHE_RSA_WITH_CHACHA20_POLY1305_SHA256))
	web("tls-1.2-cbc", "localhost", "any", suites(tls.TLS_ECDHE_RSA_WITH_AES_128_CBC_SHA))
	web("tls-1.2-no-forward-secrecy", "localhost", "no", suites(tls.TLS_RSA_WITH_AES_128_GCM_SHA256))
	web("tls-1.2-rc4", "localhost", "no", suites(tls.TLS_ECDHE_RSA_WITH_RC4_128_SHA))
	web("curve-p384", "localhost", "ok", with(func(c *tls.Config) { c.CurvePreferences = []tls.CurveID{tls.CurveP384} }))
	web("curve-p521", "localhost", "any", with(func(c *tls.Config) { c.CurvePreferences = []tls.CurveID{tls.CurveP521} }))
	web("alpn-none", "localhost", "ok", with(func(c *tls.Config) { c.NextProtos = nil }))
	h2, h2port := listen()
	go (&http.Server{Handler: http.HandlerFunc(handle), TLSConfig: chain(lh), ErrorLog: silent}).ServeTLS(h2, "", "")
	list(testCase{"alpn-h2-or-1.1", "localhost", "", "ok"}, h2port)
	web("alpn-something-else", "localhost", "no", with(func(c *tls.Config) { c.NextProtos = []string{"smtp"} }))
	web("wants-client-certificate", "localhost", "no", with(func(c *tls.Config) { c.ClientAuth = tls.RequireAnyClientCert }))
	web("wants-client-certificate-1.2", "localhost", "no", with(func(c *tls.Config) { c.ClientAuth, c.MaxVersion = tls.RequireAnyClientCert, tls.VersionTLS12 }))
	web("asks-client-certificate", "localhost", "ok", with(func(c *tls.Config) { c.ClientAuth = tls.RequestClientCert }))
	var junk []*pair
	for range 60 {
		junk = append(junk, makeCert(strings.Repeat("junk ", 40), "", other, ca))
	}
	web("long-chain", "localhost", "ok", chain(leaf(inter, local), append(junk, inter)...)) // a message over several records

	// connections that go wrong; the answers are written by hand
	overTLS := func(cfg *tls.Config, f func(*tls.Conn, net.Conn)) func(net.Conn) {
		return func(n net.Conn) {
			t := tls.Server(n, cfg)
			if t.Handshake() != nil {
				return
			}
			readRequest(t)
			f(t, n)
		}
	}
	for _, v := range []uint16{tls.VersionTLS12, tls.VersionTLS13} {
		s := map[uint16]string{tls.VersionTLS12: "-1.2", tls.VersionTLS13: "-1.3"}[v]
		cut := func(name, want, answer string, orderly bool) {
			serveRaw(testCase{name + s, "localhost", "", want}, overTLS(ver(v, v), func(t *tls.Conn, n net.Conn) {
				io.WriteString(t, answer)
				if orderly {
					t.CloseWrite()
				}
				time.Sleep(20 * time.Millisecond)
				n.Close()
			}))
		}
		cut("end-orderly", "ok", "HTTP/1.1 200 OK\r\n\r\nall of it", true)
		cut("end-cut-no-length", "any", "HTTP/1.1 200 OK\r\n\r\nhalf of", false)
		cut("end-cut-length-reached", "ok", "HTTP/1.1 200 OK\r\nContent-Length: 4\r\n\r\nfour", false)
		cut("end-cut-length-missing", "no", "HTTP/1.1 200 OK\r\nContent-Length: 40\r\n\r\nfour", false)
		cut("end-orderly-length-missing", "no", "HTTP/1.1 200 OK\r\nContent-Length: 40\r\n\r\nfour", true)
		cut("end-cut-chunked", "no", "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n4\r\nfour\r\n", false)
		cut("end-cut-in-head", "no", "HTTP/1.1 200 OK\r\nConte", false)
	}
	serveRaw(testCase{"one-byte-at-a-time", "localhost", "", "ok"}, func(n net.Conn) {
		overTLS(chain(leaf(inter, local), inter), func(t *tls.Conn, _ net.Conn) {
			io.WriteString(t, "HTTP/1.1 200 OK\r\nContent-Length: 9\r\n\r\npiecemeal")
			t.Close()
		})(slow{n})
	})
	serveRaw(testCase{"silent-from-the-start", "localhost", "", "time"}, func(n net.Conn) { time.Sleep(5 * time.Second) })
	serveRaw(testCase{"silent-after-hello", "localhost", "", "time"}, func(n net.Conn) {
		n.Read(make([]byte, 5))
		n.Write([]byte{22, 3, 3, 0, 100, 2, 0})
		time.Sleep(5 * time.Second)
	})
	serveRaw(testCase{"silent-after-request", "localhost", "", "time"}, overTLS(chain(lh), func(*tls.Conn, net.Conn) { time.Sleep(5 * time.Second) }))
	serveRaw(testCase{"http-on-the-port", "localhost", "", "no"}, func(n net.Conn) {
		n.Read(make([]byte, 2000))
		io.WriteString(n, "HTTP/1.1 400 Bad Request\r\nContent-Length: 0\r\n\r\n")
	})
	serveRaw(testCase{"ssh-on-the-port", "localhost", "", "no"}, func(n net.Conn) {
		io.WriteString(n, "SSH-2.0-OpenSSH_9.9\r\n")
		time.Sleep(100 * time.Millisecond)
	})
	serveRaw(testCase{"closed-at-once", "localhost", "", "no"}, func(n net.Conn) {})
	serveRaw(testCase{"closed-after-hello", "localhost", "", "no"}, func(n net.Conn) { n.Read(make([]byte, 2000)) })
	serveRaw(testCase{"alert-internal-error", "localhost", "", "no"}, func(n net.Conn) {
		n.Read(make([]byte, 2000))
		n.Write([]byte{21, 3, 3, 0, 2, 2, 80})
	})
	serveRaw(testCase{"noise", "localhost", "", "no"}, func(n net.Conn) {
		n.Read(make([]byte, 2000))
		b := make([]byte, 3000)
		mrand.Read(b)
		n.Write(b)
	})
	serveHTTP(testCase{"big-answer", "localhost", "/size/10000000", "ok"}, chain(lh))
	serveHTTP(testCase{"too-big-answer", "localhost", "/size/20000000", "no"}, chain(lh))

	// For the harness only: not in the comparison.
	serveHTTP(testCase{"=sum", "localhost", "/sum", "-"}, chain(lh))
	sl, slport := listen()
	go (&http.Server{Handler: http.HandlerFunc(handle), ErrorLog: silent, TLSNextProto: map[string]func(*http.Server, *tls.Conn, http.Handler){}}).Serve(tls.NewListener(late{sl}, chain(lh)))
	list(testCase{"=slow-sum", "localhost", "/sum", "-"}, slport)
	serveHTTP(testCase{"=many", "localhost", "/", "-"}, chain(lh))
	serveRaw(testCase{"=echo", "localhost", "/", "-"}, func(n net.Conn) {
		t := tls.Server(n, chain(lh))
		io.CopyBuffer(struct{ io.Writer }{t}, struct{ io.Reader }{t}, make([]byte, 50000))
	})
	l, port := listen()
	go func() {
		long, chainCfg := ver(tls.VersionTLS12, tls.VersionTLS12), chain(leaf(inter, local), inter)
		for i := int64(0); ; i++ {
			n, err := l.Accept()
			if err != nil {
				return
			}
			r := mrand.New(mrand.NewSource(i))
			cfg := []*tls.Config{long, chainCfg}[i%2]
			span := 2200 // the handshake, the answer, the end
			go func() {
				defer n.Close()
				n.SetDeadline(time.Now().Add(3 * time.Second))
				overTLS(cfg, func(t *tls.Conn, _ net.Conn) {
					body := strings.Repeat("0123456789abcdef", 20)
					fmt.Fprintf(t, "HTTP/1.1 200 OK\r\nContent-Length: %d\r\n\r\n%s", len(body), body)
					t.Close()
				})(&damaged{Conn: n, at: r.Intn(span), kind: r.Intn(8), r: r})
				damageRounds.Add(1)
			}()
		}
	}()
	list(testCase{"=damage", "localhost", "/", "-"}, port)
	out.Close()
	must(0, os.Rename(filepath.Join(dir, "cases.tmp"), filepath.Join(dir, "cases")))
	io.Copy(io.Discard, os.Stdin)
}

// wrongKey signs with a key that does not belong to the certificate, but says that it does.
type wrongKey struct {
	crypto.Signer
	says crypto.PublicKey
}

func (w wrongKey) Public() crypto.PublicKey { return w.says }

// --- the client of the Go build (runtime/web.go: fetchNow), with names that lead here ---

func client() {
	text := func(s string) string {
		if s == "-" {
			return ""
		}
		return string(must(hex.DecodeString(s)))
	}
	hexed := func(s string) string {
		if s == "" {
			return "-"
		}
		return hex.EncodeToString([]byte(s))
	}
	tr := http.DefaultTransport.(*http.Transport).Clone()
	tr.DisableKeepAlives = true
	tr.DialContext = func(ctx context.Context, network, addr string) (net.Conn, error) {
		_, port, _ := net.SplitHostPort(addr)
		return (&net.Dialer{}).DialContext(ctx, network, "127.0.0.1:"+port)
	}
	in := bufio.NewScanner(os.Stdin)
	in.Buffer(nil, 64<<20)
	for in.Scan() {
		f := strings.Split(in.Text(), " ")
		r := must(http.NewRequest(text(f[1]), text(f[0]), strings.NewReader(text(f[2]))))
		for i := 4; i+1 < len(f); i += 2 {
			r.Header.Set(text(f[i]), text(f[i+1]))
		}
		secs := must(strconv.ParseFloat(f[3], 64))
		c := &http.Client{Transport: tr, Timeout: time.Duration(secs * float64(time.Second)), CheckRedirect: func(*http.Request, []*http.Request) error { return http.ErrUseLastResponse }}
		res, err := c.Do(r)
		var b []byte
		if err == nil {
			b, err = io.ReadAll(io.LimitReader(res.Body, 10<<20+1))
			res.Body.Close()
			if err == nil && len(b) > 10<<20 {
				err = errors.New("the answer is larger than 10 MB")
			}
		}
		if err != nil {
			var ne net.Error
			var ue *url.Error
			if errors.As(err, &ne) && ne.Timeout() {
				err = errors.New("no answer within " + f[3] + " seconds")
			} else if errors.As(err, &ue) {
				err = ue.Err
			}
			fmt.Println("ERR", hexed("fetch "+text(f[0])+": "+err.Error()))
			continue
		}
		var keys []string
		for k := range res.Header {
			keys = append(keys, k)
		}
		sort.Strings(keys)
		fmt.Print("OK ", res.StatusCode, " ", hexed(res.Header.Get("Content-Type")), " ", hexed(string(b)))
		for _, k := range keys {
			fmt.Print(" ", hexed(k), " ", hexed(strings.Join(res.Header[k], ", ")))
		}
		fmt.Println()
	}
}

func main() {
	if len(os.Args) == 3 && os.Args[1] == "serve" {
		serve(os.Args[2])
	} else if len(os.Args) == 2 && os.Args[1] == "client" {
		client()
	} else {
		fmt.Fprintln(os.Stderr, "server serve DIR | server client")
		os.Exit(2)
	}
}
