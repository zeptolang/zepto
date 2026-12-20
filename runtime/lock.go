// The lock of compiled Zepto programs: one route that changes something, or any number that only read.
package main

import (
	"sync"
	"sync/atomic"
	"time"
)

// gate is a lock for readers and writers that keeps a long reader, such as a report over a whole table, from
// stopping everybody else. With sync.RWMutex a writer that waits for the report also holds up every reader that
// comes after it. Here short readers go on while a writer waits for a long one. When the long one is done, the
// writers that have come meanwhile go first, one after the other. Nobody waits forever: new long readers stay
// behind a writer that waits, short ones too unless a long one runs, and after a series of writers it is the
// turn of all readers that wait.
type gate struct {
	mu      sync.Mutex
	writing bool
	reading int // the readers that run
	slow    int // those of them that are long
	series  time.Time
	writers []chan struct{}
	readers []waiting
}

type waiting struct {
	c    chan struct{}
	long bool
}

// seriesOfWriters is how long writers may follow each other while readers wait.
const seriesOfWriters = time.Millisecond

func (g *gate) Lock() {
	g.mu.Lock()
	if !g.writing && g.reading == 0 {
		g.writing, g.series = true, time.Now()
		g.mu.Unlock()
		return
	}
	c := make(chan struct{})
	g.writers = append(g.writers, c)
	g.mu.Unlock()
	<-c
}

func (g *gate) Unlock() {
	g.mu.Lock()
	if !g.writing {
		panic("unlock of a lock that nobody holds")
	}
	if len(g.writers) > 0 && (len(g.readers) == 0 || time.Since(g.series) < seriesOfWriters) {
		g.letWrite()
	} else {
		g.writing = false
		for _, r := range g.readers {
			g.reading++
			if r.long {
				g.slow++
			}
			close(r.c)
		}
		clear(g.readers)
		g.readers = g.readers[:0]
	}
	g.mu.Unlock()
}

func (g *gate) letWrite() {
	c := g.writers[0]
	g.writers[0] = nil
	if g.writers = g.writers[1:]; len(g.writers) == 0 {
		g.writers = nil
	}
	close(c)
}

func (g *gate) startReading(long bool) {
	g.mu.Lock()
	if !g.writing && (len(g.writers) == 0 || !long && g.slow > 0) {
		g.reading++
		if long {
			g.slow++
		}
		g.mu.Unlock()
		return
	}
	c := make(chan struct{})
	g.readers = append(g.readers, waiting{c, long})
	g.mu.Unlock()
	<-c
}

func (g *gate) stopReading(long bool) {
	g.mu.Lock()
	g.reading--
	if long {
		g.slow--
	}
	if g.reading == 0 && len(g.writers) > 0 {
		g.writing, g.series = true, time.Now()
		g.letWrite()
	}
	g.mu.Unlock()
}

// pace remembers how long a route takes, to tell the long ones from the short ones. A slow run counts at once
// and is forgotten slowly.
type pace struct{ ns int64 }

// longRead is from where on a reader is a long one.
const longRead = int64(2 * time.Millisecond)

func (p *pace) long() bool { return atomic.LoadInt64(&p.ns) > longRead }

func (p *pace) took(d time.Duration) {
	atomic.StoreInt64(&p.ns, max(int64(d), atomic.LoadInt64(&p.ns)/8*7))
}
