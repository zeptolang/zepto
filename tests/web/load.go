//go:build ignore

// How many rows per second a service stores, for a number of clients that each wait for their answer.
//
//	go run tests/web/load.go SERVICE [clients=32] [seconds=5]      SERVICE: a compiled tests/web/store.zepto
//
// Starts the service on a new data folder, lets every client POST /items over one connection, and
// prints the rate of answers and how long they took. The service adds what an fsync cost and how many
// requests shared one. The data folder is made in $TMPDIR: the kind of disk decides the numbers.
package main

import (
	"fmt"
	"io"
	"net"
	"net/http"
	"os"
	"os/exec"
	"sort"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"syscall"
	"time"
)

func main() {
	clients, seconds := 32, 5.0
	if len(os.Args) > 2 {
		clients, _ = strconv.Atoi(os.Args[2])
	}
	if len(os.Args) > 3 {
		seconds, _ = strconv.ParseFloat(os.Args[3], 64)
	}
	l, _ := net.Listen("tcp", "127.0.0.1:0")
	port := l.Addr().(*net.TCPAddr).Port
	l.Close()
	dir, _ := os.MkdirTemp("", "load-")
	defer os.RemoveAll(dir)
	srv := exec.Command(os.Args[1], strconv.Itoa(port), dir)
	srv.Stderr = os.Stderr
	srv.Env = append(os.Environ(), "ZEPTO_TEST_STATS=1")
	if err := srv.Start(); err != nil {
		fmt.Println(err)
		os.Exit(2)
	}
	defer func() { // let it say what the fsyncs cost
		srv.Process.Signal(syscall.SIGTERM)
		srv.Wait()
	}()
	url := fmt.Sprintf("http://127.0.0.1:%d", port)
	for i := 0; ; i++ {
		if r, err := http.Get(url + "/health"); err == nil {
			r.Body.Close()
			break
		} else if i > 200 {
			fmt.Println("the service did not start")
			os.Exit(2)
		}
		time.Sleep(20 * time.Millisecond)
	}
	var ok, bad atomic.Int64
	var mu sync.Mutex
	var slow []time.Duration
	var wg sync.WaitGroup
	end := time.Now().Add(time.Duration(seconds * float64(time.Second)))
	for c := 0; c < clients; c++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			h := &http.Client{Transport: &http.Transport{MaxIdleConnsPerHost: 1}}
			var mine []time.Duration
			for n := 0; time.Now().Before(end); n++ {
				t := time.Now()
				r, err := h.Post(url+"/items", "application/json", strings.NewReader(fmt.Sprintf(`{"name": "c%dn%d"}`, c, n)))
				if err != nil {
					bad.Add(1)
					continue
				}
				io.Copy(io.Discard, r.Body)
				r.Body.Close()
				if r.StatusCode == 201 {
					ok.Add(1)
				} else {
					bad.Add(1)
				}
				mine = append(mine, time.Since(t))
			}
			mu.Lock()
			slow = append(slow, mine...)
			mu.Unlock()
		}()
	}
	wg.Wait()
	sort.Slice(slow, func(i, j int) bool { return slow[i] < slow[j] })
	at := func(q float64) time.Duration { return slow[int(q*float64(len(slow)-1))].Round(10 * time.Microsecond) }
	fmt.Printf("%d clients, %.0f s: %.0f rows stored per second, %d refused; answer time: half under %v, 99%% under %v, slowest %v\n",
		clients, seconds, float64(ok.Load())/seconds, bad.Load(), at(.5), at(.99), at(1))
}
