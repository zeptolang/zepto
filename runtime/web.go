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
	"maps"
	"math"
	"mime"
	"mime/multipart"
	"net"
	"net/http"
	"net/url"
	"os"
	"os/signal"
	"path/filepath"
	"regexp"
	"runtime"
	"slices"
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

// address is the beginning of a link, already escaped: "#" takes its place if a browser could run it as
// code. list means several addresses, separated by semicolons.
func address(list bool, s string) string {
	t := strings.Map(func(r rune) rune { // what a browser ignores
		if r <= ' ' || r == 0x7f {
			return -1
		}
		return r
	}, html.UnescapeString(s))
	for _, t := range strings.Split(t, map[bool]string{true: ";", false: "\x00"}[list]) {
		if i := strings.IndexAny(t, ":/?#"); i >= 0 && t[i] == ':' {
			switch strings.ToLower(t[:i]) {
			case "http", "https", "mailto", "tel", "sms":
			default:
				return "#"
			}
		}
	}
	return s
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

// compilePattern makes a rule's pattern match the whole text. A \Q that is not closed quotes to the end of the
// pattern, as it does in the pattern alone: it is closed before the end is added.
func compilePattern(p string) *regexp.Regexp {
	re, err := regexp.Compile(`\A(?:` + p + `)\z`)
	if _, alone := regexp.Compile(p); err != nil && alone == nil {
		re, err = regexp.Compile(`\A(?:` + p + `\E)\z`)
	}
	if err != nil {
		panic(err)
	}
	return re
}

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

// ruleAt and ruleKey name an element of a list or a map in the message of a broken rule.
func ruleAt(i int) string  { return "[" + strconv.Itoa(i) + "]" }
func ruleKey(k any) string { return "[" + fmt.Sprint(k) + "]" }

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

// missingFormParam is a missing query parameter of a route that takes a file: most likely the author
// meant a field of the form.
func missingFormParam(name string) {
	failStatus(400, name+" is missing in the query string (a field of the form is read with `"+name+": T = body`)")
}

func queryInt(name, s string) int {
	n, err := strconv.Atoi(s)
	if err != nil || strings.HasPrefix(s, "+") || n > maxSafe || n < -maxSafe {
		failStatus(400, name+" must be an int")
	}
	return n
}

func queryFloat(name, s string) float64 {
	f, ok := parseFloat(s)
	if !ok || s != strings.TrimSpace(s) || math.IsInf(f, 0) || math.IsNaN(f) { // JSON has no inf and nan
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
	repeat bool // it touches nothing but tables, so it may run twice (see routeRun)
	pace   pace // of a route that only reads
}

var (
	routes      []route
	makeRequest func(method, path, url string, headers, query *Map[string, string], body string) any
)

func splitPath(p string) []string { return strings.Split(strings.TrimPrefix(p, "/"), "/") }

type webRequest struct {
	r       *http.Request
	vars    map[string]string
	query   url.Values
	noQuery bool // the query string is broken
	body    string
	big     bool
	inside  bool // the program's own code runs, not the reading of parameters
	req     any
	node    *jsonNode
	files   map[string]*Upload // of a multipart form
}

// Upload is a file sent in a multipart form.
type Upload struct {
	filename, kind, data string
}

// upload is the file field name of a multipart form; nil if optional and not sent.
func (q *webRequest) upload(name string, optional bool) *Upload {
	q.checkSize()
	kind, _, _ := mime.ParseMediaType(q.r.Header.Get("Content-Type"))
	if kind != "multipart/form-data" {
		if optional {
			return nil
		}
		failStatus(400, name+" must be sent as multipart/form-data")
	}
	q.json()
	if u := q.files[name]; u != nil {
		return u
	}
	if n := q.node.field(name); n != nil && !(n.kind == '"' && n.text == "") { // a file field left empty is sent so
		failStatus(400, name+" must be a file")
	}
	if !optional {
		failStatus(400, name+" is missing")
	}
	return nil
}

func readUpload(h *multipart.FileHeader) *Upload {
	f, err := h.Open()
	if err != nil {
		failStatus(400, "the form could not be read")
	}
	defer f.Close()
	b, err := io.ReadAll(f)
	if err != nil {
		failStatus(400, "the form could not be read")
	}
	u := &Upload{filename: filepath.Base(strings.ReplaceAll(h.Filename, "\\", "/")), kind: h.Header.Get("Content-Type"), data: string(b)}
	if u.filename == "." || u.filename == ".." || u.filename == "/" || !utf8.ValidString(u.filename) {
		u.filename = ""
	}
	if u.kind == "" {
		u.kind = "application/octet-stream"
	}
	return u
}

type webAnswer struct {
	status  int
	kind    string
	body    string
	headers *Map[string, string]
	wait    int64 // the line of the data file that must be on the disk before this is sent
	sent    bool  // as events, by the route itself
}

func (q *webRequest) checkSize() {
	if q.big {
		failStatus(413, "the body is too large")
	}
}

// checkQuery refuses a broken query string. Like checkSize it is asked when the query is needed, so
// that functions to the left of that parameter answer first; and once more before the route runs.
func (q *webRequest) checkQuery() {
	if q.noQuery {
		failStatus(400, "bad query string")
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
		if n := q.form(); n != nil {
			q.node = n
			return n
		}
		if strings.TrimSpace(q.body) == "" { // no body: an object without fields, so fields with defaults work
			q.node = &jsonNode{kind: '{', request: true}
			return q.node
		}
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

// --- cookies ---

// cookie_ is req.cookie(name): the first cookie of that name.
func cookie_(headers *Map[string, string], name string) Opt[string] {
	line := headers.getOr("cookie", "")
	cs, _ := http.ParseCookie(line)
	if cs == nil { // one bad cookie spoils Go's whole line; read the others one by one
		for _, part := range strings.Split(line, ";") {
			if c, err := http.ParseCookie(strings.TrimSpace(part)); err == nil {
				cs = append(cs, c...)
			}
		}
	}
	for _, c := range cs {
		if c.Name == name {
			return Opt[string]{c.Value, true}
		}
	}
	return Opt[string]{}
}

// set_cookie_ is r.set_cookie(name, value, max_age): one line of Set-Cookie with the safe attributes.
// The lines of several cookies are kept in one header, separated by line breaks.
func set_cookie_(headers *Map[string, string], name, value string, maxAge Opt[int]) {
	if name == "" || strings.ContainsFunc(name, func(r rune) bool { return r <= ' ' || r >= 0x7f || strings.ContainsRune("()<>@,;:\\\"/[]?={}", r) }) {
		failf("set_cookie: %s is not a name for a cookie: use letters, digits and - _", quote(name))
	}
	if strings.ContainsFunc(value, func(r rune) bool { return r <= ' ' || r >= 0x7f || strings.ContainsRune("\",;\\", r) }) {
		failf("set_cookie: the value of %s may not hold spaces, quotes, commas, semicolons, backslashes or other characters than ASCII; use quote_url(value)", name)
	}
	line := name + "=" + value + "; Path=/"
	if maxAge.ok {
		line += "; Max-Age=" + strconv.Itoa(max(maxAge.v, 0))
	}
	line += "; HttpOnly; SameSite=Lax; Secure"
	if old := headers.get("Set-Cookie"); old.ok {
		line = old.v + "\n" + line
	}
	headers.set("Set-Cookie", line)
}

// --- HTML forms ---

// form reads the body of an HTML form as an object of text fields, or gives nil if the body is not
// a form. A field sent several times is a list. Files are kept for Upload parameters.
func (q *webRequest) form() *jsonNode {
	kind, params, _ := mime.ParseMediaType(q.r.Header.Get("Content-Type"))
	var values map[string][]string
	var order []string
	switch kind {
	case "application/x-www-form-urlencoded":
		if !utf8.ValidString(q.body) {
			failStatus(400, "the body is not valid UTF-8")
		}
		v, err := url.ParseQuery(q.body)
		if err != nil {
			failStatus(400, "the form could not be read")
		}
		values = v
		for _, kv := range strings.Split(q.body, "&") { // in the order they were sent
			if k, err := url.QueryUnescape(strings.SplitN(kv, "=", 2)[0]); err == nil && k != "" && !slices.Contains(order, k) {
				order = append(order, k)
			}
		}
	case "multipart/form-data":
		f, err := multipart.NewReader(strings.NewReader(q.body), params["boundary"]).ReadForm(int64(len(q.body)) + 1<<20)
		if err != nil {
			failStatus(400, "the form could not be read")
		}
		defer f.RemoveAll()
		values, q.files = f.Value, map[string]*Upload{}
		for k, fs := range f.File {
			if len(fs) > 0 {
				q.files[k] = readUpload(fs[0])
			}
		}
		order = slices.Sorted(maps.Keys(values))
	default:
		return nil
	}
	root := &jsonNode{kind: '{', request: true}
	for _, k := range order {
		vs := values[k]
		if len(vs) == 0 {
			continue
		}
		for _, v := range vs {
			if !utf8.ValidString(v) {
				failStatus(400, k+" is not valid text")
			}
		}
		n := &jsonNode{kind: '"', text: vs[0], form: true, parent: root, at: "." + k}
		if len(vs) > 1 {
			n = &jsonNode{kind: '[', parent: root, at: "." + k}
			for i, v := range vs {
				n.list = append(n.list, &jsonNode{kind: '"', text: v, form: true, parent: n, at: "[" + strconv.Itoa(i) + "]"})
			}
		}
		root.keys, root.list = append(root.keys, k), append(root.list, n)
	}
	return root
}

// retype turns the text of a form field into the kind of value that is asked for, where it can.
// What cannot be turned stays text, and the reader says what it expected.
func (n *jsonNode) retype(kind byte) {
	if n.kind != '"' {
		return
	}
	t := n.text
	switch kind {
	case 'i':
		if _, err := strconv.Atoi(t); err == nil && !strings.HasPrefix(t, "+") {
			n.kind = 'i'
		}
	case 'f':
		if f, ok := parseFloat(t); ok && t == strings.TrimSpace(t) && !math.IsInf(f, 0) && !math.IsNaN(f) {
			n.kind, n.text = 'f', strconv.FormatFloat(f, 'g', -1, 64)
		}
	case 'b':
		switch t {
		case "on", "true":
			n.kind, n.text = 'b', "true"
		case "false":
			n.kind = 'b'
		}
	case '[':
		one := *n
		one.parent, one.at = n, "[0]"
		n.kind, n.text, n.list, n.form = '[', "", []*jsonNode{&one}, false
	}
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
	q.checkQuery()
	v := q.query[name]
	if len(v) == 0 {
		return "", false
	}
	if !utf8.ValidString(v[0]) {
		failStatus(400, name+" is not valid text")
	}
	return v[0], true
}

// findRoute prefers plain text over {name}, from left to right. allow lists the methods of the
// routes with this path.
func findRoute(method string, parts []string) (best *route, vars map[string]string, allow []string) {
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
		if !slices.Contains(allow, r.method) {
			allow = append(allow, r.method)
			if r.method == "GET" {
				allow = append(allow, "HEAD")
			}
		}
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
	found, vars, allow := findRoute(r.Method, splitPath(r.URL.EscapedPath()))
	if found == nil {
		if allow != nil {
			a = jsonError(405, "this method is not allowed here")
			a.headers = &Map[string, string]{}
			a.headers.set("Allow", strings.Join(allow, ", "))
			return a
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
	q.query, err = url.ParseQuery(r.URL.RawQuery)
	q.noQuery = err != nil
	inRoutes.Add(1) // call() must know that a route is running
	defer inRoutes.Add(-1)
	defer func() { // what this request saw or changed, also if it ran twice
		if a != nil {
			a.wait = journalSeq.Load()
		}
	}()
	if found.reads {
		long := found.pace.long()
		lock.startReading(long)
		defer lock.stopReading(long)
		start := time.Now()
		defer func() { found.pace.took(time.Since(start)) }()
		return attempt(found, q, nil)
	}
	lock.Lock()
	defer lock.Unlock()
	var run *routeRun
	if releasing {
		run = enterRun(found.repeat)
		defer leaveRun()
	}
	if a = attempt(found, q, run); a == nil { // others wrote while a password was hashed: once more, alone
		run.rerun, run.calls, q.inside = true, 0, false
		a = attempt(found, q, run)
	}
	a.sent = run != nil && run.stream != nil && run.stream.begun
	return a
}

// attempt runs the route once. It gives nil if the route has to run again (see routeRun).
func attempt(found *route, q *webRequest, run *routeRun) (a *webAnswer) {
	r := q.r
	defer func() {
		x := recover()
		if x == nil {
			return
		}
		if !found.reads {
			rollback()
		}
		if _, ok := x.(restartRun); ok {
			a = nil
			return
		}
		if _, ok := x.(streamEnds); ok {
			a = &webAnswer{status: 200, kind: "text/event-stream", body: run.stream.text.String()}
			return
		}
		if h, ok := x.(httpError); ok && (run == nil || run.stream == nil || !run.stream.begun) {
			a = jsonError(h.status, h.msg)
			return
		}
		msg := errorText(x)
		if _, plain := x.(zeptoError); plain && !q.inside { // a parameter could not be read
			a = jsonError(400, strings.TrimPrefix(strings.TrimPrefix(msg, "JSON: "), "."))
			return
		}
		fmt.Fprintf(errLog, "%s %s: %s\n%s", r.Method, r.URL.Path, msg, zeptoTrace())
		if run != nil && run.stream != nil && run.stream.begun { // the client has the status already
			a = &webAnswer{status: 200, kind: "text/event-stream", body: run.stream.text.String()}
			return
		}
		a = jsonError(500, "internal error")
	}()
	a = found.run(q)
	if a.status < 200 || a.status > 599 { // before the changes are stored
		failf("the status of an answer must be from 200 to 599, not %d", a.status)
	}
	if !found.reads {
		if changed() {
			writes++
		}
		commit()
	}
	return a
}

// --- giving up the lock while waiting ---

// A route that changes tables holds the lock for its whole run, except while fetch waits and while a
// password is hashed. While fetch waits others may change rows: SPEC says to read them again. A hash,
// though, often stands between a check and the change it allows (register: find, then add), so if
// another route wrote meanwhile, the route stops right there (restartRun, which `try` does not catch),
// is undone, and runs once more from the start, alone throughout: the hashes of the first run are used
// again, call by call, so the second run is quick. So the part before the first hash may run twice, the
// rest runs once, and there is never a third run.
//
// Only routes that touch nothing but tables may run twice (repeat, found by the compiler: mayRepeat in
// fast.go); others, every block, and a route after its first fetch hash under the lock.
type routeRun struct {
	repeat bool         // the route may run twice
	rerun  bool         // the second run: nothing gives up the lock for a hash
	hashes []hashMemo   // of the first run, in the order of the calls
	calls  int          // hashes of this run so far
	waited bool         // the route has waited in fetch
	stream *eventStream // of a route with `-> Events`
}

type hashMemo struct{ key, hash string }

// hashWithoutLock switches the above off: false hashes under the lock, as 0.1 did (finding
// runtime-09 is then open again).
const hashWithoutLock = true

// restartRun stops a route whose reads may be stale after a hash.
type restartRun struct{}

// notCaught lets restartRun through a `try` of the program.
func notCaught(r any) {
	switch r.(type) {
	case restartRun, streamEnds:
		panic(r)
	}
}

var (
	releasing bool                    // the program calls fetch or hashes passwords, or sends events
	streams   bool                    // it has a route with `-> Events`
	writes    int                     // routes that could have changed something; under the lock
	runs      = map[int64]*routeRun{} // of the goroutines that run a route; under the lock
)

func enterRun(repeat bool) *routeRun {
	run := &routeRun{repeat: repeat}
	runs[goid()] = run
	return run
}

func leaveRun() { delete(runs, goid()) }

// currentRun is the run of a route that changes tables, or nil outside of one (main, a test, a route
// that only reads).
func currentRun() *routeRun {
	if !releasing || len(runs) == 0 {
		return nil
	}
	return runs[goid()]
}

func goid() int64 {
	var b [64]byte
	s := b[:runtime.Stack(b[:], false)]
	s = s[len("goroutine "):]
	var id int64
	for _, c := range s {
		if c < '0' || c > '9' {
			break
		}
		id = id*10 + int64(c-'0')
	}
	return id
}

// hashSlots leaves one processor to the other requests while many passwords are hashed at once.
var hashSlots = make(chan bool, max(1, runtime.GOMAXPROCS(0)-1))

func changed() bool { return len(tx.undo) > 0 || len(tx.changed) > 0 }

// hashed computes a password hash without the lock where that is safe.
func hashed(key string, f func() string) string {
	run := currentRun()
	if run == nil {
		return f()
	}
	i := run.calls
	run.calls++
	if i < len(run.hashes) && run.hashes[i].key == key { // the second run: the same call gets the same hash
		return run.hashes[i].hash
	}
	var h string
	if !hashWithoutLock || !run.repeat || run.rerun || run.waited || changed() { // changed: others must not see it
		h = f()
	} else {
		before := writes
		goEnter()
		func() {
			defer goLeave()
			hashSlots <- true
			defer func() { <-hashSlots }()
			h = f()
		}()
		run.hashes = append(run.hashes, hashMemo{key, h})
		if writes != before {
			panic(restartRun{})
		}
		return h
	}
	if !run.rerun {
		run.hashes = append(run.hashes, hashMemo{key, h})
	}
	return h
}

// --- fetch ---

// fetchLimit is the largest answer fetch takes.
const fetchLimit = 10 << 20

// fetch_ asks another service. While it waits, a route gives up the lock, so it may only do so before
// its first change: others would see the change, and could not tell it from their own (tx is shared).
func fetch_(address, method, body string, headers *Map[string, string], timeout float64) *webAnswer {
	run := currentRun()
	if run != nil && changed() {
		fail("fetch must come before the first change to a table: call fetch first, then change rows")
	}
	if !(timeout > 0) {
		fail("fetch: the timeout must be more than 0 seconds")
	}
	if inTest {
		return fakeAnswer(address)
	}
	// what Go needs is copied while the lock is held: the program may change the map meanwhile
	h := http.Header{}
	typed := false
	for it := headers.iter(); it.next(); {
		h.Set(it.k, it.v)
		typed = typed || strings.EqualFold(it.k, "Content-Type")
	}
	if body != "" && !typed {
		h.Set("Content-Type", "application/json")
	}
	var a *webAnswer
	why := ""
	if run != nil {
		run.waited = true // from now on hashes stay under the lock: the route never runs twice
		goEnter()
		func() {
			defer goLeave() // also if fetchNow panics: the lock must be held again when the panic arrives
			a, why = fetchNow(address, method, body, h, timeout)
		}()
	} else {
		a, why = fetchNow(address, method, body, h, timeout)
	}
	if why != "" {
		fail(why)
	}
	return a.copy()
}

// In `zepto test` there is no network: fetch answers with what the test gave to fake_fetch for the
// longest prefix of the address. runTest forgets the fakes before every test.
type fetchFake struct {
	prefix string
	a      *webAnswer
}

var fetchFakes []fetchFake

func fake_fetch_(prefix, body string, status int, kind string, headers *Map[string, string]) {
	if !inTest {
		fail("fake_fetch works only in `zepto test`")
	}
	a := &webAnswer{status: status, kind: kind, body: body, headers: &Map[string, string]{}}
	for it := headers.iter(); it.next(); { // as a real answer has them
		a.headers.set(http.CanonicalHeaderKey(it.k), it.v)
	}
	for i := range fetchFakes {
		if fetchFakes[i].prefix == prefix {
			fetchFakes[i].a = a
			return
		}
	}
	fetchFakes = append(fetchFakes, fetchFake{prefix, a})
}

func fakeAnswer(address string) *webAnswer {
	var best *fetchFake
	for i, f := range fetchFakes {
		if strings.HasPrefix(address, f.prefix) && (best == nil || len(f.prefix) > len(best.prefix)) {
			best = &fetchFakes[i]
		}
	}
	if best == nil {
		base := address
		if u, err := url.Parse(address); err == nil && u.Scheme != "" && u.Host != "" {
			base = u.Scheme + "://" + u.Host + "/"
		}
		failf("fetch in a test: no fake_fetch for %s\n    help: add `fake_fetch(%q, Response(...))` to the test", address, base)
	}
	return best.a.copy()
}

// fetchNow runs without the lock: it touches nothing of the program.
func fetchNow(address, method, body string, h http.Header, timeout float64) (*webAnswer, string) {
	where := "fetch " + address + ": "
	u, err := url.Parse(address)
	if err != nil || (u.Scheme != "http" && u.Scheme != "https") || u.Host == "" {
		return nil, where + "the address must start with http:// or https://"
	}
	r, err := http.NewRequest(method, address, strings.NewReader(body))
	if err != nil {
		return nil, where + "`" + method + "` is not a method"
	}
	r.Header = h
	limit := time.Duration(min(timeout, 1e6) * float64(time.Second))
	c := &http.Client{Timeout: limit, CheckRedirect: func(*http.Request, []*http.Request) error {
		return http.ErrUseLastResponse // a redirect is an answer: following it could send the body to another host
	}}
	res, err := c.Do(r)
	if err == nil {
		var b []byte
		b, err = io.ReadAll(io.LimitReader(res.Body, fetchLimit+1))
		res.Body.Close()
		if err == nil && len(b) > fetchLimit {
			return nil, where + "the answer is larger than 10 MB"
		}
		if err == nil {
			a := &webAnswer{status: res.StatusCode, kind: res.Header.Get("Content-Type"), body: string(b), headers: &Map[string, string]{}}
			for k, v := range res.Header {
				a.headers.set(k, strings.Join(v, ", ")) // canonical, as in call: Content-Type, Set-Cookie
			}
			return a, ""
		}
	}
	var ne net.Error
	if errors.As(err, &ne) && ne.Timeout() || errors.Is(err, context.DeadlineExceeded) {
		return nil, where + "no answer within " + strconv.FormatFloat(timeout, 'g', -1, 64) + " seconds"
	}
	var ue *url.Error
	if errors.As(err, &ue) {
		err = ue.Err
	}
	return nil, where + err.Error()
}

// copy gives the program an answer of its own: a second run may get the same one again.
func (a *webAnswer) copy() *webAnswer {
	c := *a
	c.headers = &Map[string, string]{}
	if a.headers != nil {
		for it := a.headers.iter(); it.next(); {
			c.headers.set(it.k, it.v)
		}
	}
	return &c
}

// --- every ---

type everyJob struct {
	at     string // file:line
	period func() float64
	run    func()
}

var (
	everys   []everyJob
	stopping bool // serve is ending; under the lock
)

// startEverys computes the periods (main holds the lock) and starts one goroutine per block.
func startEverys() {
	for _, job := range everys {
		secs := job.period()
		if !(secs > 0) || secs > 1e9 {
			failf("every (%s): the period must be more than 0 seconds, not %s", job.at, strconv.FormatFloat(secs, 'g', -1, 64))
		}
		go job.loop(time.Duration(secs * float64(time.Second)))
	}
}

// loop runs the block one period after the start, then a period after each run started; a run that
// takes longer is followed right away by the next one, never by two.
func (job everyJob) loop(period time.Duration) {
	next := time.Now().Add(period)
	for {
		time.Sleep(time.Until(next))
		started := time.Now()
		if !job.once() {
			return
		}
		next = started.Add(period)
	}
}

// once runs the block like a route that changes tables: alone, undone if it fails. It reports false
// when serve is ending.
func (job everyJob) once() bool {
	lock.Lock()
	defer lock.Unlock()
	if stopping {
		return false
	}
	var run *routeRun
	if releasing {
		run = enterRun(false)
		defer leaveRun()
	}
	job.attempt(run)
	return true
}

// attempt runs the block once; it never runs twice, since it hashes under the lock (see routeRun).
func (job everyJob) attempt(run *routeRun) {
	defer func() {
		if x := recover(); x != nil {
			rollback()
			fmt.Fprintf(errLog, "every (%s): %s\n%s", job.at, errorText(x), zeptoTrace())
		}
	}()
	job.run()
	if changed() {
		writes++
	}
	commit()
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
	startEverys()
	flushOut()
	srv := &http.Server{
		ReadHeaderTimeout: 10 * time.Second, ReadTimeout: time.Minute, WriteTimeout: time.Minute, IdleTimeout: 2 * time.Minute,
		Handler: http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
			if streams {
				r = r.WithContext(context.WithValue(r.Context(), writerKey{}, w))
			}
			a := answer(r, maxBody)
			if a.sent {
				return
			}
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
					if strings.EqualFold(it.k, "Set-Cookie") { // one header per cookie
						for _, c := range strings.Split(it.v, "\n") {
							h.Add("Set-Cookie", c)
						}
					} else {
						h.Set(it.k, it.v)
					}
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
		closeStream()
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
	stopping = true // a block of `every` that runs now has finished: this goroutine holds the lock again
	stopJournal()
	if err != nil {
		fail(err.Error())
	}
}

// --- helpers ---

// passwordRounds is OWASP's advice of 2023 for PBKDF2-SHA256. Hashes keep their number of rounds, so
// those made with the 120,000 of 0.1 still check.
const passwordRounds = 600000

func hash_password_(p string) string {
	salt := make([]byte, 16)
	rand.Read(salt)
	return hashed("h\x00"+p, func() string {
		k, err := pbkdf2.Key(sha256.New, p, salt, passwordRounds, 32)
		if err != nil {
			fail(err.Error())
		}
		return fmt.Sprintf("pbkdf2-sha256$%d$%s$%s", passwordRounds, hexenc.EncodeToString(salt), hexenc.EncodeToString(k))
	})
}

// check_password_ accepts only hashes that hash_password could have made: a whole key, a salt, and a
// number of rounds that is neither weak nor so large that one check takes minutes.
func check_password_(p, hash string) bool {
	f := strings.Split(hash, "$")
	if len(f) != 4 || f[0] != "pbkdf2-sha256" {
		return false
	}
	rounds, err1 := strconv.Atoi(f[1])
	salt, err2 := hexenc.DecodeString(f[2])
	want, err3 := hexenc.DecodeString(f[3])
	if err1 != nil || err2 != nil || err3 != nil || rounds < 100000 || rounds > 10000000 || len(salt) < 16 || len(want) != 32 {
		return false
	}
	return hashed("c\x00"+p+"\x00"+hash, func() string {
		k, err := pbkdf2.Key(sha256.New, p, salt, rounds, len(want))
		if err == nil && subtle.ConstantTimeCompare(k, want) == 1 {
			return "1"
		}
		return ""
	}) == "1"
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
