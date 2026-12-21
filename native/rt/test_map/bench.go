//go:build ignore

// The cases of bench.c for Go's own map (without the order that Zepto's maps keep).   usage: go run bench.go [repeats=5] [part of a name]
package main

import (
	"fmt"
	"maps"
	"os"
	"runtime"
	"strconv"
	"strings"
	"time"
)

var repeats, only, sink = 5, "", 0

type tup struct{ a, b int }

var s uint64 = 1

func rnd() uint64 {
	s += 0x9e3779b97f4a7c15
	z := s
	z = (z ^ z>>30) * 0xbf58476d1ce4e5b9
	z = (z ^ z>>27) * 0x94d049bb133111eb
	return z ^ z>>31
}

type clock struct {
	best [12]float64
	t    time.Time
}

func (c *clock) start() { c.t = time.Now() }
func (c *clock) stop(i, ops int) {
	ns := float64(time.Since(c.t).Nanoseconds()) / float64(ops)
	if c.best[i] == 0 || ns < c.best[i] {
		c.best[i] = ns
	}
}

func sizes[K comparable](kind string, n int, key func(int) K) {
	name := fmt.Sprintf("%s/%d", kind, n)
	if !strings.Contains(name, only) {
		return
	}
	rounds := 200000 / n
	if n >= 1000000 {
		rounds = 1
	} else if n >= 10000 {
		rounds = 20
	}
	q := max(n, 4096)
	k, h, w := make([]K, n), make([]K, q), make([]K, q)
	for i := range k {
		k[i] = key(i)
	}
	for i := range h {
		h[i], w[i] = key(int(rnd()%uint64(n))), key(n+int(rnd()%uint64(n)))
	}
	var c clock
	for range repeats {
		var m map[K]int
		c.start()
		for range rounds {
			m = map[K]int{}
			for i, x := range k {
				m[x] = i
			}
		}
		c.stop(0, rounds*n)
		lr := rounds*n/q + 1
		c.start()
		for range lr {
			for _, x := range h {
				sink += m[x]
			}
		}
		c.stop(1, lr*q)
		c.start()
		for range lr {
			for _, x := range w {
				sink += m[x]
			}
		}
		c.stop(2, lr*q)
		c.start()
		for range lr {
			for i, x := range h {
				m[x] = i
			}
		}
		c.stop(3, lr*q)
		c.start()
		for range lr {
			for _, x := range h {
				m[x]++
			}
		}
		c.stop(4, lr*q)
		c.start()
		for range rounds {
			for _, v := range m {
				sink += v
			}
		}
		c.stop(5, rounds*n)
		c.start()
		for range rounds {
			sink += len(maps.Clone(m))
		}
		c.stop(6, rounds*n)
		var del time.Duration
		for range rounds {
			d := maps.Clone(m)
			a := time.Now()
			for _, x := range k {
				delete(d, x)
			}
			del += time.Since(a)
		}
		if ns := float64(del.Nanoseconds()) / float64(rounds*n); c.best[7] == 0 || ns < c.best[7] {
			c.best[7] = ns
		}
		var t map[K]struct{}
		c.start()
		for range rounds {
			t = map[K]struct{}{}
			for _, x := range k {
				t[x] = struct{}{}
			}
		}
		c.stop(8, rounds*n)
		c.start()
		for range lr {
			for _, x := range h {
				if _, ok := t[x]; ok {
					sink++
				}
			}
		}
		c.stop(9, lr*q)
		c.start()
		for range rounds {
			r := map[K]struct{}{}
			for x := range t {
				if _, ok := t[x]; ok {
					r[x] = struct{}{}
				}
			}
			sink += len(r)
		}
		c.stop(10, rounds*n)
		c.start()
		moves := max(100000, 3*n)
		if n >= 100000 {
			moves = 3 * n
		}
		for j := range moves {
			delete(m, k[j%n])
			m[k[j%n]] = 1
		}
		c.stop(11, moves)
	}
	for i, op := range []string{"set-new", "get-hit", "get-miss", "overwrite", "count", "iterate", "copy", "delete", "set-add", "set-has", "set-and", "queue"} {
		fmt.Printf("%s/%s %.2f\n", name, op, c.best[i])
	}
}

func kernel() {
	if !strings.Contains("kernel", only) {
		return
	}
	var c clock
	for range repeats {
		c.start()
		m := map[int]int{}
		for i := range 10000000 {
			m[i*7919%500009]++
		}
		sink += len(m)
		c.stop(0, 10000000)
	}
	fmt.Printf("kernel %.2f\n", c.best[0])
}

func words(distinct uint64, name string) {
	if !strings.Contains(name, only) {
		return
	}
	w := make([]string, 1000000)
	for i := range w {
		x := min(rnd()%distinct, rnd()%distinct)
		b := []byte{}
		for y := x * 0x9e3779b97f4a7c15 >> 20; len(b) < 3+int(x%9); y = y/26 + 7*x {
			b = append(b, byte('a'+y%26))
		}
		for y := x; y > 0; y /= 26 {
			b = append(b, byte('a'+y%26))
		}
		w[i] = string(b)
	}
	var c clock
	for range repeats {
		c.start()
		m := map[string]int{}
		for _, x := range w {
			m[x]++
		}
		sink += len(m)
		c.stop(0, len(w))
	}
	fmt.Printf("%s %.2f\n", name, c.best[0])
}

func memory() { // bytes of a map per entry
	alive := func() uint64 {
		runtime.GC()
		var s runtime.MemStats
		runtime.ReadMemStats(&s)
		return s.HeapAlloc
	}
	for _, n := range []int{4, 16, 100, 10000, 1000000} {
		c := max(1, 100000/n)
		a, ms := alive(), make([]map[int]int, c)
		for j := range ms {
			ms[j] = map[int]int{}
			for i := range n {
				ms[j][i] = i
			}
		}
		b, ss := alive(), make([]map[int]struct{}, c)
		for j := range ss {
			ss[j] = map[int]struct{}{}
			for i := range n {
				ss[j][i] = struct{}{}
			}
		}
		d := alive()
		fmt.Printf("bytes/map/%d %.1f\nbytes/set/%d %.1f\n", n, float64(b-a)/float64(n*c), n, float64(d-b)/float64(n*c))
		runtime.KeepAlive(ms)
		runtime.KeepAlive(ss)
	}
}

func main() {
	if len(os.Args) > 1 {
		repeats, _ = strconv.Atoi(os.Args[1])
	}
	if len(os.Args) > 2 {
		only = os.Args[2]
	}
	if only == "bytes" {
		memory()
		return
	}
	kernel()
	words(1000, "words-few")
	words(500000, "words-many")
	num := func(i int) int { return i*7919 + 13 }
	for _, n := range []int{4, 16, 100, 10000, 1000000} {
		sizes("int", n, num)
	}
	for _, n := range []int{4, 16, 100, 10000, 1000000} {
		sizes("str", n, func(i int) string { return fmt.Sprintf("user-%d", num(i)) })
	}
	for _, n := range []int{4, 16, 100, 10000} {
		sizes("tuple", n, func(i int) tup { return tup{num(i), i & 7} })
	}
	if sink == 42 {
		fmt.Println()
	}
}
