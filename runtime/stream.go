// Routes with `-> Events`: an answer that is sent bit by bit, as server-sent events (text/event-stream).
package main

import (
	"context"
	"net/http"
	"strings"
	"sync"
	"time"
)

// eventStream is the answer of a route with `-> Events`. Between two calls of send or sleep the route runs alone
// and completely, like any other route: what it changed until then is stored before the event is sent, and other
// requests run while it sends or sleeps.
type eventStream struct {
	w     http.ResponseWriter // nil for call() in a test
	ctx   context.Context     // ends when the client has gone
	begun bool                // the status has been sent
	text  strings.Builder     // call(): what was sent
	steps int                 // call(): sends and sleeps
}

// streamEnds stops a route because nobody reads its events any more. `try` does not catch it.
type streamEnds struct{}

type writerKey struct{}

// streamSteps ends an endless route in a test, as if the client had gone.
const streamSteps = 100

// closing ends all streams when the service stops.
var (
	closing     = make(chan struct{})
	closeStream = sync.OnceFunc(func() { close(closing) })
)

// heartbeat is how often a sleeping stream sends a comment, so that proxies keep the connection open and a
// client that has gone is noticed.
const heartbeat = 15 * time.Second

func newStream(r *http.Request) *eventStream {
	w, _ := r.Context().Value(writerKey{}).(http.ResponseWriter)
	return &eventStream{w: w, ctx: r.Context()}
}

// runEvents runs the body of a route with `-> Events`.
func runEvents(q *webRequest, body func()) *webAnswer {
	run := currentRun()
	run.stream = newStream(q.r)
	a := &webAnswer{status: 200, kind: "text/event-stream"}
	if q.r.Method == "HEAD" {
		return a
	}
	body()
	a.body = run.stream.text.String()
	return a
}

// step stores what the route has changed, then does f while other requests run.
func (s *eventStream) step(run *routeRun, what string, f func() bool) {
	if len(tx.open) > 0 {
		fail("`" + what + "` cannot run in the middle of a change to a row: compute the value first")
	}
	if changed() {
		writes++
	}
	commit()
	seq := journalSeq.Load()
	run.waited = true // the route never runs twice
	if s.w == nil {
		s.begun = true
		if s.steps++; s.steps > streamSteps || !f() {
			panic(streamEnds{})
		}
		return
	}
	ok := false
	goEnter()
	func() {
		defer goLeave()
		ok = journalWait(seq) && s.begin() && f()
	}()
	if !ok {
		panic(streamEnds{})
	}
}

func (s *eventStream) begin() bool {
	if !s.begun {
		s.begun = true
		c := http.NewResponseController(s.w)
		c.SetReadDeadline(time.Time{}) // the limits of serve are for answers that are sent at once
		h := s.w.Header()
		h.Set("Content-Type", "text/event-stream")
		h.Set("Cache-Control", "no-store")
		h.Set("X-Content-Type-Options", "nosniff")
		h.Set("X-Accel-Buffering", "no") // nginx
		s.w.WriteHeader(200)
		return s.write("")
	}
	return true
}

func (s *eventStream) write(text string) bool {
	select {
	case <-closing:
		return false
	case <-s.ctx.Done():
		return false
	default:
	}
	if s.w == nil {
		s.text.WriteString(text)
		return true
	}
	c := http.NewResponseController(s.w)
	c.SetWriteDeadline(time.Now().Add(30 * time.Second))
	if _, err := s.w.Write([]byte(text)); err != nil {
		return false
	}
	return c.Flush() == nil
}

func (s *eventStream) sleep(d time.Duration) bool {
	if s.w == nil {
		return true
	}
	end := time.NewTimer(d)
	defer end.Stop()
	beat := time.NewTicker(heartbeat)
	defer beat.Stop()
	for {
		select {
		case <-end.C:
			return true
		case <-beat.C:
			if !s.write(":\n\n") {
				return false
			}
		case <-closing:
			return false
		case <-s.ctx.Done():
			return false
		}
	}
}

var oneLine = strings.NewReplacer("\r\n", "\n", "\r", "\n")

func send_(data, event string) {
	run := currentRun()
	if run == nil || run.stream == nil {
		fail("`send` works only in a route with the result `Events`")
	}
	if strings.ContainsAny(event, "\r\n") {
		fail("the name of an event must be one line")
	}
	var b strings.Builder
	if event != "" {
		b.WriteString("event: " + event + "\n")
	}
	for _, l := range strings.Split(oneLine.Replace(data), "\n") {
		b.WriteString("data: " + l + "\n")
	}
	b.WriteString("\n")
	run.stream.step(run, "send", func() bool { return run.stream.write(b.String()) })
}

func sleep_(seconds float64) {
	if !(seconds >= 0) || seconds > 1e9 {
		fail("sleep: the seconds must be 0 or more, not " + showFloat(seconds))
	}
	d := time.Duration(seconds * float64(time.Second))
	if run := currentRun(); run != nil && run.stream != nil {
		run.stream.step(run, "sleep", func() bool { return run.stream.sleep(d) })
	} else if run != nil || inRoutes.Load() > 0 {
		fail("`sleep` would hold up all other requests: it works only in a route with the result `Events`, and outside of services")
	} else if !inTest {
		time.Sleep(d)
	}
}
