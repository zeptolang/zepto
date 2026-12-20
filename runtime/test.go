// Tests of Zepto programs: assert, call(), which runs a route without a network, and what
// `zepto test` runs instead of main.
package main

import (
	"bufio"
	"bytes"
	"fmt"
	"io"
	"net/http"
	"os"
	"os/exec"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"time"
)

// assertError is a failed assert. As text it is what `catch` gets and what a program that stops prints.
type assertError struct {
	text, msg, left, right string
	sides, structs         bool
}

func assertFail(text, msg string, sides bool, left, right string, structs bool) {
	panic(assertError{text, msg, left, right, sides, structs})
}

func (e assertError) String() string {
	s := e.text
	if e.msg != "" {
		s += "\n    message: " + e.msg
	}
	if e.sides {
		l, r, where := nearDifference(e.left, e.right)
		s += "\n    left:  " + l + "\n    right: " + r + where
	}
	if e.structs && e.left == e.right {
		s += "\n    help: `==` on structs asks whether both are the same object; compare `to_json(a) == to_json(b)`"
	}
	return s
}

// nearDifference cuts two long texts down to what is around the place where they first differ.
func nearDifference(left, right string) (l, r, where string) {
	const most = 200
	a, b := []rune(left), []rune(right)
	if len(a) <= most && len(b) <= most || left == right {
		return left, right, ""
	}
	d := 0
	for d < len(a) && d < len(b) && a[d] == b[d] {
		d++
	}
	from := max(0, d-most/4)
	cut := func(x []rune) string {
		s, end := "", min(len(x), from+most)
		if from > 0 {
			s = "..."
		}
		if from < len(x) {
			s += string(x[from:end])
		}
		if end < len(x) {
			s += "..."
		}
		return s
	}
	return cut(a), cut(b), fmt.Sprintf("\n    first difference at character %d", d+1)
}

// errLog gets the traces of routes that fail. `zepto test` keeps them for the report of the test.
var errLog io.Writer = os.Stderr

// defaultMaxBody is what serve() allows when the program does not say (the same number is in builtins.go).
const defaultMaxBody = 1000000

var lastCall string // for the report of a failed test

const noAnswer = " (no answer yet)"

// inRoutes counts the routes that are running: answer() keeps it.
var inRoutes atomic.Int32

// callRoute answers one request the way the server does, without a network: the same reading of
// parameters, the same answers to bad input, and a route that fails changes nothing.
func callRoute(method, path, body, kind, token string, headers *Map[string, string]) *webAnswer {
	if inRoutes.Load() > 0 { // tests run one at a time, and a program that serves runs no other code
		fail("`call` cannot run a route while a route runs; call the function that both need")
	}
	r, err := http.NewRequest(method, "http://localhost"+path, strings.NewReader(body))
	if err != nil || !strings.HasPrefix(path, "/") {
		fail("call: " + strconv.Quote(method+" "+path) + " is not a method and a path that starts with `/`")
	}
	if kind != "" { // of the body; headers may say otherwise
		r.Header.Set("Content-Type", kind)
	}
	if token != "" {
		r.Header.Set("Authorization", "Bearer "+token)
	}
	for it := headers.iter(); it.next(); {
		r.Header.Set(it.k, it.v)
	}
	commit() // what the caller has changed stays, whatever the route does
	lastCall = method + " " + path + noAnswer
	if goCallsBack {
		lock.Unlock()
	}
	a := answer(r, defaultMaxBody)
	if goCallsBack {
		lock.Lock()
	}
	if a.status < 200 || a.status > 599 {
		a = jsonError(500, "internal error")
	}
	if a.status == 204 || a.status == 304 || method == "HEAD" {
		a.body = ""
	}
	sent := &Map[string, string]{} // as a client sees them: x-total is X-Total
	if a.headers != nil {
		for it := a.headers.iter(); it.next(); {
			sent.set(http.CanonicalHeaderKey(it.k), it.v)
		}
	}
	a.headers = sent
	shown := "(no body)"
	if a.body != "" {
		if shown = a.body; len(shown) > 300 {
			shown = strings.ToValidUTF8(shown[:300], "") + "..."
		}
	}
	lastCall = fmt.Sprintf("%s %s -> %d %s", method, path, a.status, shown)
	return a
}

// reset empties a table.
func (t *Table[T]) reset() { t.rows, t.byID, t.last, t.index = nil, nil, 0, nil }

// testOutput collects what a test prints. The test may still be running when it is read.
type testOutput struct {
	mu sync.Mutex
	b  bytes.Buffer
}

func (o *testOutput) Write(p []byte) (int, error) {
	o.mu.Lock()
	defer o.mu.Unlock()
	return o.b.Write(p)
}

func (o *testOutput) text() string {
	o.mu.Lock()
	defer o.mu.Unlock()
	return o.b.String()
}

type zeptoTest struct {
	name, at string
	run      func()
}

var (
	inTest     bool // the program was built by `zepto test`
	zeptoTests []zeptoTest
)

// runTests runs the tests whose name contains the first argument, each with empty tables and with
// globals that have their first values, and reports them one per line. A test that fails does not
// stop the others.
func runTests() {
	filter, limit := "", 30
	if len(os.Args) > 1 {
		filter = os.Args[1]
	}
	if n, err := strconv.Atoi(os.Getenv("ZEPTO_TEST_SECONDS")); testHooks && err == nil && n > 0 {
		limit = n
	}
	var tests []zeptoTest
	width := 0
	for _, t := range zeptoTests {
		if strings.Contains(t.name, filter) {
			tests = append(tests, t)
			width = max(width, len(t.at))
		}
	}
	from, failed, parent := 0, 0, 0
	if fmt.Sscan(os.Getenv("ZEPTO_TEST_RESUME"), &from, &failed, &parent); parent != os.Getppid() { // only from this runner
		from, failed = 0, 0
	}
	say := func(format string, a ...any) { fmt.Fprintf(os.Stdout, format, a...) }
	// One broken function fails many tests in the same way: from five in a row on, the failure is shown
	// in full once, and the others name the first. What a test printed is always shown.
	type result struct{ line, name, same, why, printed string }
	var row []result
	flush := func() {
		for i, r := range row {
			if say("%s", r.line); len(row) >= 5 && i > 0 {
				say("    same failure as %q\n", row[0].name)
			} else {
				say("%s", r.why)
			}
			say("%s", r.printed)
		}
		row = nil
	}
	for i := from; i < len(tests); i++ {
		t := tests[i]
		printed := &testOutput{} // what the test prints is shown below its line
		out = bufio.NewWriter(printed)
		done := make(chan string, 1)
		go func() { done <- runTest(t) }()
		why, stuck := "", false
		select {
		case why = <-done:
		case <-time.After(time.Duration(limit) * time.Second):
			why, stuck = "    still running after "+plural(limit, "second")+"\n", true
			if strings.HasSuffix(lastCall, noAnswer) {
				why += "    waiting for: " + lastCall + "\n"
			} else if lastCall != "" {
				why += "    last call: " + lastCall + "\n"
			}
		}
		word := "ok  "
		if why != "" {
			word = "FAIL"
			failed++
		}
		func() {
			defer func() { recover() }() // the test may be printing at this moment, if it still runs
			out.Flush()
		}()
		out = bufio.NewWriter(io.Discard) // its code cannot be stopped, but what it still prints goes nowhere
		r := result{line: fmt.Sprintf("%s  %-*s  %s\n", word, width, t.at, t.name), name: t.name, why: why}
		for _, l := range strings.SplitAfter(why, "\n") { // the same failure: all of it but the way to its place
			if !strings.HasPrefix(l, "        at ") {
				r.same += l
			}
		}
		if text := strings.TrimSuffix(printed.text(), "\n"); text != "" {
			r.printed = "    > " + strings.ReplaceAll(text, "\n", "\n    > ") + "\n"
		}
		if len(row) > 0 && (r.same == "" || r.same != row[0].same) {
			flush()
		}
		if row = append(row, r); r.same == "" || stuck {
			flush()
		}
		if stuck && i+1 < len(tests) { // another process runs the rest
			c := exec.Command(os.Args[0], os.Args[1:]...)
			c.Env = append(os.Environ(), fmt.Sprintf("ZEPTO_TEST_RESUME=%d %d %d", i+1, failed, os.Getpid()))
			c.Stdin, c.Stdout, c.Stderr = os.Stdin, os.Stdout, os.Stderr
			if err := c.Run(); err == nil {
				os.Exit(0)
			}
			os.Exit(1)
		}
	}
	flush()
	switch {
	case len(zeptoTests) == 0:
		say("0 tests: the program has no `test \"name\" { ... }`\n")
	case len(tests) == 0:
		say("0 tests: no test has %q in its name%s\n", filter, os.Getenv("ZEPTO_TEST_NOTE"))
		failed++
	default:
		say("%s, %d failed\n", plural(len(tests), "test"), failed)
	}
	if failed > 0 {
		os.Exit(1)
	}
	os.Exit(0)
}

// runTest returns "" or what went wrong, as indented lines.
func runTest(t zeptoTest) (why string) {
	var log bytes.Buffer
	errLog, lastCall = &log, ""
	if goCallsBack {
		lock.Lock()
		defer lock.Unlock()
	}
	defer func() {
		r := recover()
		if r == nil {
			return
		}
		text := "runtime error: " + errorText(r)
		if a, ok := r.(assertError); ok {
			text = a.String()
		} else if h, ok := r.(httpError); ok { // fail(418, "teapot"), or a second equal value in a unique column
			text = fmt.Sprintf("failed with status %d: %s (nothing caught it)", h.status, h.msg)
		}
		at := strings.Split(strings.TrimSuffix(zeptoTrace(), "\n"), "\n") // "    at file:line", innermost first
		lines := strings.Split(text, "\n")
		if at[0] != "" {
			lines[0] = strings.TrimPrefix(at[0], "    at ") + ": " + lines[0]
			lines = append(lines, at[1:]...)
		}
		why = "    " + lines[0] + "\n"
		for _, l := range lines[1:] {
			why += "    " + l + "\n"
		}
		if lastCall != "" {
			why += "    last call: " + lastCall + "\n"
		}
		for _, l := range strings.Split(strings.TrimSuffix(log.String(), "\n"), "\n") {
			if l != "" {
				why += "    " + l + "\n"
			}
		}
	}()
	for _, t := range tables {
		t.(interface{ reset() }).reset()
	}
	clearTx()
	fetchFakes = nil // web.go
	initGlobals()
	log.Reset() // what the first values of the globals did is not what the test did
	lastCall = ""
	t.run()
	return ""
}
