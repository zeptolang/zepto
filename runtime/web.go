// The web server of compiled Zepto programs.
package main

import (
	"context"
	"crypto/pbkdf2"
	"crypto/rand"
	"crypto/sha256"
	"crypto/subtle"
	hexenc "encoding/hex"
	"errors"
	"fmt"
	"html"
	"io"
	"net"
	"net/http"
	"net/url"
	"os"
	"os/signal"
	"regexp"
	"runtime"
	"strconv"
	"strings"
	"syscall"
	"time"
	"unicode/utf8"
)

// httpError is raised by fail(status, message).
type httpError struct {
	status int
	msg    string
}

func failStatus(status int, msg string) { panic(httpError{status, msg}) }

// Html is text that is safe to put into a page.
type Html string

func escapeHTML(s string) string { return html.EscapeString(strings.ToValidUTF8(s, "\uFFFD")) }

// escapeURL is used for links: addresses that could run code are removed.
func escapeURL(s string) string {
	t := strings.Map(func(r rune) rune {
		if r <= ' ' || r == 0x7f {
			return -1
		}
		return r
	}, s)
	if i := strings.IndexAny(t, ":/?#"); i >= 0 && t[i] == ':' {
		switch strings.ToLower(t[:i]) {
		case "http", "https", "mailto":
		default:
			return "#"
		}
	}
	return escapeHTML(s)
}

func joinHtml(l *List[Html]) string {
	var b strings.Builder
	for _, x := range l.a {
		b.WriteString(string(x))
	}
	return b.String()
}

// Partial is a value of which only some fields were sent.
type Partial[T any] struct {
	v   T
	has map[string]bool
}

func partialGet[T any](has bool, v T) Opt[T] { return Opt[T]{v, has} }

func some[T any](v T) Opt[T] { return Opt[T]{v, true} }

// --- rules for values from outside ---

func utf8len(s string) int { return utf8.RuneCountInString(s) }

func compilePattern(p string) *regexp.Regexp { return regexp.MustCompile(`\A(?:` + p + `)\z`) }

func plural(n int, what string) string {
	if n == 1 {
		return "1 " + what
	}
	return strconv.Itoa(n) + " " + what + "s"
}

func ruleSize(n, lo, hi int, what string) string {
	switch {
	case n >= lo && (hi < 0 || n <= hi):
		return ""
	case hi < 0:
		return "must have at least " + plural(lo, what)
	case lo == 0:
		return "must have at most " + plural(hi, what)
	}
	return fmt.Sprintf("must have %d to %s", lo, plural(hi, what))
}

func ruleRange[T int | float64](x T, lo, hi *T) string {
	switch {
	case (lo == nil || x >= *lo) && (hi == nil || x <= *hi):
		return ""
	case hi == nil:
		return fmt.Sprintf("must be at least %v", *lo)
	case lo == nil:
		return fmt.Sprintf("must be at most %v", *hi)
	}
	return fmt.Sprintf("must be from %v to %v", *lo, *hi)
}

func ruleBig(x, lo, hi *Big) string {
	if lo != nil && x.Cmp(lo) < 0 || hi != nil && x.Cmp(hi) > 0 {
		return "is out of range"
	}
	return ""
}

func atIndex(i int, m string) string { return "[" + strconv.Itoa(i) + "] " + m }

func ruleOneOf(s string, vs ...string) string {
	for _, v := range vs {
		if s == v {
			return ""
		}
	}
	return "must be one of: " + strings.Join(vs, ", ")
}

func badParam(name string) func(string) { return func(m string) { failStatus(400, name+" "+m) } }

func missingParam(name string) { failStatus(400, name+" is missing") }

func queryInt(name, s string) int {
	n, err := strconv.Atoi(s)
	if err != nil || strings.HasPrefix(s, "+") || n > maxSafe || n < -maxSafe {
		failStatus(400, name+" must be an int")
	}
	return n
}

func queryFloat(name, s string) float64 {
	f, ok := parseFloat(s)
	if !ok || s != strings.TrimSpace(s) {
		failStatus(400, name+" must be a number")
	}
	return f
}

func queryBool(name, s string) bool {
	if s != "true" && s != "false" {
		failStatus(400, name+" must be true or false")
	}
	return s == "true"
}

func queryStr(_, s string) string { return s }

// maxSafe is the largest int that every JSON reader keeps exactly. Numbers in requests are limited
// to it, so adding or multiplying a few of them does not overflow.
const maxSafe = 1<<53 - 1

// --- requests ---

type route struct {
	method string
	path   []string
	run    func(*webRequest) *webAnswer
	reads  bool // it changes nothing, so it may run together with others that only read
}

var (
	routes      []route
	makeRequest func(method, path, url string, headers, query *Map[string, string], body string) any
)

func splitPath(p string) []string { return strings.Split(strings.TrimPrefix(p, "/"), "/") }

type webRequest struct {
	r      *http.Request
	vars   map[string]string
	query  url.Values
	body   string
	big    bool
	inside bool // the program's own code runs, not the reading of parameters
	req    any
	node   *jsonNode
}

type webAnswer struct {
	status  int
	kind    string
	body    string
	headers *Map[string, string]
	wait    int64 // the line of the data file that must be on the disk before this is sent
}

func (q *webRequest) checkSize() {
	if q.big {
		failStatus(413, "the body is too large")
	}
}

func (q *webRequest) asRequest() any {
	if q.req == nil {
		h, v := &Map[string, string]{}, &Map[string, string]{}
		for k, x := range q.r.Header {
			h.set(strings.ToLower(k), strings.Join(x, ", "))
		}
		h.set("host", q.r.Host)
		for k, x := range q.query {
			v.set(k, x[0])
		}
		q.req = makeRequest(q.r.Method, q.r.URL.Path, q.r.URL.String(), h, v, q.body)
	}
	return q.req
}

func (q *webRequest) json() *jsonNode {
	q.checkSize()
	if q.node == nil {
		if !utf8.ValidString(q.body) {
			failStatus(400, "the body is not valid UTF-8")
		}
		p := &jsonParser{s: q.body}
		n := p.value(nil, "")
		if p.space(); p.i < len(p.s) {
			p.fail("unexpected text after the value")
		}
		n.request = true
		q.node = n
	}
	return q.node
}

func (q *webRequest) object() *jsonNode {
	n := q.json()
	n.want('{', "an object")
	return n
}

func (q *webRequest) pathInt(name string) int {
	s := q.vars[name]
	n, err := strconv.Atoi(s)
	if err != nil || strconv.Itoa(n) != s || n > maxSafe || n < -maxSafe {
		failStatus(404, "not found")
	}
	return n
}

func (q *webRequest) param(name string) (string, bool) {
	v := q.query[name]
	if len(v) == 0 {
		return "", false
	}
	if !utf8.ValidString(v[0]) {
		failStatus(400, name+" is not valid text")
	}
	return v[0], true
}

// findRoute prefers plain text over {name}, from left to right.
func findRoute(method string, parts []string) (best *route, vars map[string]string, known bool) {
	score := ""
	for i := range routes {
		r := &routes[i]
		if len(r.path) != len(parts) {
			continue
		}
		v, s := map[string]string{}, ""
		for j, p := range r.path {
			if strings.HasPrefix(p, "{") {
				u, err := url.PathUnescape(parts[j])
				if err != nil || u == "" || !utf8.ValidString(u) {
					s = ""
					break
				}
				v[p[1:len(p)-1]] = u
				s += "1"
			} else if u, err := url.PathUnescape(parts[j]); err == nil && u == p {
				s += "2"
			} else {
				s = ""
				break
			}
		}
		if len(s) != len(parts) {
			continue
		}
		known = true
		if (r.method == method || r.method == "GET" && method == "HEAD") && s > score {
			best, vars, score = r, v, s
		}
	}
	return
}

func jsonError(status int, msg string) *webAnswer {
	return &webAnswer{status: status, kind: "application/json", body: `{"error": ` + quoteJSON(msg) + `}`}
}

// answer runs a route: alone, and either completely or without any effect.
func answer(r *http.Request, maxBody int) (a *webAnswer) {
	q := &webRequest{r: r}
	found, vars, known := findRoute(r.Method, splitPath(r.URL.EscapedPath()))
	if found == nil {
		if known {
			return jsonError(405, "this method is not allowed here")
		}
		return jsonError(404, "not found")
	}
	b, err := io.ReadAll(io.LimitReader(r.Body, int64(maxBody)+1)) // before taking the lock: clients may be slow
	if err != nil {
		return jsonError(400, "the body could not be read")
	}
	if q.big = len(b) > maxBody; !q.big {
		q.body = string(b)
	} else { // take in the rest, so that the client gets to read the answer
		io.Copy(io.Discard, io.LimitReader(r.Body, 100<<20))
	}
	q.vars = vars
	if q.query, err = url.ParseQuery(r.URL.RawQuery); err != nil {
		return jsonError(400, "bad query string")
	}
	if found.reads {
		lock.RLock()
		defer lock.RUnlock()
	} else {
		lock.Lock()
		defer lock.Unlock()
	}
	inRoutes.Add(1) // call() must know that a route is running
	defer inRoutes.Add(-1)
	defer func() { a.wait = journalSeq.Load() }() // what this request saw or changed
	defer func() {
		x := recover()
		if x == nil {
			return
		}
		if !found.reads {
			rollback()
		}
		if h, ok := x.(httpError); ok {
			a = jsonError(h.status, h.msg)
			return
		}
		msg := errorText(x)
		if _, plain := x.(zeptoError); plain && !q.inside { // a parameter could not be read
			a = jsonError(400, strings.TrimPrefix(strings.TrimPrefix(msg, "JSON: "), "."))
			return
		}
		fmt.Fprintf(errLog, "%s %s: %s\n%s", r.Method, r.URL.Path, msg, zeptoTrace())
		a = jsonError(500, "internal error")
	}()
	a = found.run(q)
	if !found.reads {
		commit()
	}
	return a
}

// zeptoTrace lists the places in the Zepto program that led to the current failure.
func zeptoTrace() string {
	pcs := make([]uintptr, 64)
	frames := runtime.CallersFrames(pcs[:runtime.Callers(2, pcs)])
	s, shown := "", 0
	for {
		f, more := frames.Next()
		if strings.HasSuffix(f.File, ".zepto") && shown < 8 {
			s += fmt.Sprintf("    at %s:%d\n", zeptoFile(f.File), f.Line)
			shown++
		}
		if !more {
			return s
		}
	}
}

func serve_(port int, data string, maxBody int, host string) {
	if inTest {
		fail("serve() does not run in a test: reach the routes with call(method, path)")
	}
	openData(data)
	flushOut()
	srv := &http.Server{
		ReadHeaderTimeout: 10 * time.Second, ReadTimeout: time.Minute, WriteTimeout: time.Minute, IdleTimeout: 2 * time.Minute,
		Handler: http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
			a := answer(r, maxBody)
			if !journalWait(a.wait) { // nothing is said about a change that is not on the disk
				a = jsonError(500, "internal error")
			}
			h := w.Header()
			if a.kind != "" {
				h.Set("Content-Type", a.kind)
			}
			h.Set("X-Content-Type-Options", "nosniff")
			if a.headers != nil {
				for it := a.headers.iter(); it.next(); {
					h.Set(it.k, it.v)
				}
			}
			if a.status < 200 || a.status > 599 {
				a = jsonError(500, "internal error")
			}
			w.WriteHeader(a.status)
			if a.status != 204 && a.status != 304 && r.Method != "HEAD" {
				io.WriteString(w, a.body)
			}
		}),
	}
	l, err := net.Listen("tcp", net.JoinHostPort(host, strconv.Itoa(port)))
	if err != nil {
		fail(err.Error())
	}
	stop := make(chan os.Signal, 1)
	signal.Notify(stop, os.Interrupt, syscall.SIGTERM)
	done := make(chan bool)
	go func() {
		<-stop
		ctx, cancel := context.WithTimeout(context.Background(), time.Second)
		defer cancel()
		srv.Shutdown(ctx)
		close(done)
	}()
	goEnter()
	err = srv.Serve(l)
	if errors.Is(err, http.ErrServerClosed) {
		<-done
		err = nil
	}
	goLeave()
	if journal.f != nil {
		journal.f.Sync()
		journal.f.Close()
		journal.f = nil
	}
	if err != nil {
		fail(err.Error())
	}
}

// --- helpers ---

const passwordRounds = 120000

func hash_password_(p string) string {
	salt := make([]byte, 16)
	rand.Read(salt)
	k, err := pbkdf2.Key(sha256.New, p, salt, passwordRounds, 32)
	if err != nil {
		fail(err.Error())
	}
	return fmt.Sprintf("pbkdf2-sha256$%d$%s$%s", passwordRounds, hexenc.EncodeToString(salt), hexenc.EncodeToString(k))
}

func check_password_(p, hash string) bool {
	f := strings.Split(hash, "$")
	if len(f) != 4 || f[0] != "pbkdf2-sha256" {
		return false
	}
	rounds, _ := strconv.Atoi(f[1])
	salt, _ := hexenc.DecodeString(f[2])
	want, _ := hexenc.DecodeString(f[3])
	if rounds < 1 || len(want) == 0 {
		return false
	}
	k, err := pbkdf2.Key(sha256.New, p, salt, rounds, len(want))
	return err == nil && subtle.ConstantTimeCompare(k, want) == 1
}

func sha256_(s string) string { return fmt.Sprintf("%x", sha256.Sum256([]byte(s))) }

func random_token_(n int) string {
	const letters = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789"
	out := make([]byte, 0, n)
	b := make([]byte, 64)
	for len(out) < n {
		rand.Read(b)
		for _, x := range b {
			if x < 248 && len(out) < n { // 248 = 4 * 62: every letter is equally likely
				out = append(out, letters[x%62])
			}
		}
	}
	return string(out)
}

func quote_url_(s string) string { return strings.ReplaceAll(url.QueryEscape(s), "+", "%20") }
