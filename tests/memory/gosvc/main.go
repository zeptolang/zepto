// The service of tests/memory/service in ordinary Go: maps and structs in memory, a journal of JSON lines with an fsync
// before each answer. It is only there to compare with.
package main

import (
	"bufio"
	"encoding/json"
	"fmt"
	"net/http"
	"os"
	"os/signal"
	"runtime"
	"slices"
	"strconv"
	"sync"
	"syscall"
	"time"
)

type Item struct {
	ID      int64   `json:"id"`
	Sku     string  `json:"sku"`
	OwnerID int64   `json:"owner_id"`
	Name    string  `json:"name"`
	Note    string  `json:"note"`
	Status  string  `json:"status"`
	Price   float64 `json:"price"`
	Qty     int64   `json:"qty"`
	Updated int64   `json:"updated"`
}

type Change struct {
	Item   *Item `json:"item,omitempty"`
	Delete int64 `json:"delete,omitempty"`
}

var noSync = os.Getenv("NOSYNC") != "" // measures the memory and not the disk

type Store struct {
	mu    sync.RWMutex
	byID  map[int64]*Item
	bySku map[string]*Item
	owner map[int64][]*Item // in the order of ids
	last  int64
	file  *os.File
}

func (s *Store) put(i *Item) {
	s.byID[i.ID] = i
	s.bySku[i.Sku] = i
	s.owner[i.OwnerID] = append(s.owner[i.OwnerID], i)
	s.last = max(s.last, i.ID)
}

func (s *Store) drop(i *Item) {
	delete(s.byID, i.ID)
	delete(s.bySku, i.Sku)
	of := s.owner[i.OwnerID]
	if at := slices.Index(of, i); at >= 0 {
		of = slices.Delete(of, at, at+1)
	}
	if len(of) == 0 {
		delete(s.owner, i.OwnerID)
	} else {
		s.owner[i.OwnerID] = of
	}
}

func (s *Store) store(c Change) error {
	b, err := json.Marshal(c)
	if err != nil {
		return err
	}
	if _, err := s.file.Write(append(b, '\n')); err != nil {
		return err
	}
	if noSync {
		return nil
	}
	return s.file.Sync()
}

func open(path string) (*Store, error) {
	s := &Store{byID: map[int64]*Item{}, bySku: map[string]*Item{}, owner: map[int64][]*Item{}}
	f, err := os.OpenFile(path, os.O_RDWR|os.O_CREATE|os.O_APPEND, 0o600)
	if err != nil {
		return nil, err
	}
	s.file = f
	in := bufio.NewScanner(bufio.NewReaderSize(f, 1<<20))
	in.Buffer(nil, 1<<20)
	for in.Scan() {
		var c Change
		if err := json.Unmarshal(in.Bytes(), &c); err != nil {
			return nil, err
		}
		if c.Item != nil {
			if old := s.byID[c.Item.ID]; old != nil {
				s.drop(old)
			}
			s.put(c.Item)
		} else if old := s.byID[c.Delete]; old != nil {
			s.drop(old)
		}
	}
	return s, in.Err()
}

func answer(w http.ResponseWriter, status int, v any) {
	w.Header().Set("Content-Type", "application/json")
	w.WriteHeader(status)
	json.NewEncoder(w).Encode(v)
}

func refuse(w http.ResponseWriter, status int, text string) {
	answer(w, status, map[string]string{"error": text})
}

func main() {
	s, err := open(os.Args[2] + "/items.jsonl")
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
	find := func(w http.ResponseWriter, r *http.Request) *Item { // with the lock held
		id, _ := strconv.ParseInt(r.PathValue("id"), 10, 64)
		i := s.byID[id]
		if i == nil {
			refuse(w, 404, "no such item")
		}
		return i
	}
	http.HandleFunc("GET /health", func(w http.ResponseWriter, r *http.Request) { fmt.Fprint(w, "ok") })
	http.HandleFunc("GET /count", func(w http.ResponseWriter, r *http.Request) {
		s.mu.RLock()
		defer s.mu.RUnlock()
		answer(w, 200, len(s.byID))
	})
	http.HandleFunc("GET /items/{id}", func(w http.ResponseWriter, r *http.Request) {
		s.mu.RLock()
		defer s.mu.RUnlock()
		if i := find(w, r); i != nil {
			answer(w, 200, i)
		}
	})
	http.HandleFunc("GET /sku/{sku}", func(w http.ResponseWriter, r *http.Request) {
		s.mu.RLock()
		defer s.mu.RUnlock()
		if i := s.bySku[r.PathValue("sku")]; i != nil {
			answer(w, 200, i)
		} else {
			refuse(w, 404, "no such item")
		}
	})
	http.HandleFunc("GET /owners/{owner}", func(w http.ResponseWriter, r *http.Request) {
		owner, _ := strconv.ParseInt(r.PathValue("owner"), 10, 64)
		s.mu.RLock()
		defer s.mu.RUnlock()
		answer(w, 200, append([]*Item{}, s.owner[owner]...))
	})
	http.HandleFunc("POST /items", func(w http.ResponseWriter, r *http.Request) {
		i := &Item{Status: "new"}
		if err := json.NewDecoder(r.Body).Decode(i); err != nil || i.Sku == "" || i.Name == "" {
			refuse(w, 400, "wrong item")
			return
		}
		s.mu.Lock()
		defer s.mu.Unlock()
		if s.bySku[i.Sku] != nil {
			refuse(w, 409, "this sku is already taken")
			return
		}
		i.ID, i.Updated = s.last+1, time.Now().UnixMilli()
		if err := s.store(Change{Item: i}); err != nil {
			refuse(w, 500, "internal error")
			return
		}
		s.put(i)
		answer(w, 201, map[string]int64{"id": i.ID})
	})
	http.HandleFunc("PATCH /items/{id}", func(w http.ResponseWriter, r *http.Request) {
		var e struct {
			Name   string `json:"name"`
			Status string `json:"status"`
			Qty    int64  `json:"qty"`
		}
		if err := json.NewDecoder(r.Body).Decode(&e); err != nil || e.Name == "" {
			refuse(w, 400, "wrong item")
			return
		}
		s.mu.Lock()
		defer s.mu.Unlock()
		if i := find(w, r); i != nil {
			n := *i
			n.Name, n.Status, n.Qty, n.Updated = e.Name, e.Status, e.Qty, time.Now().UnixMilli()
			if err := s.store(Change{Item: &n}); err != nil {
				refuse(w, 500, "internal error")
				return
			}
			*i = n
			answer(w, 200, i)
		}
	})
	http.HandleFunc("DELETE /items/{id}", func(w http.ResponseWriter, r *http.Request) {
		s.mu.Lock()
		defer s.mu.Unlock()
		if i := find(w, r); i != nil {
			if err := s.store(Change{Delete: i.ID}); err != nil {
				refuse(w, 500, "internal error")
				return
			}
			s.drop(i)
			w.WriteHeader(204)
		}
	})
	go func() { // what bench.py reads when the service ends
		c := make(chan os.Signal, 1)
		signal.Notify(c, syscall.SIGTERM, syscall.SIGINT)
		<-c
		var m runtime.MemStats
		runtime.ReadMemStats(&m)
		pauses := []uint64{}
		for k := uint32(0); k < min(m.NumGC, 256); k++ {
			pauses = append(pauses, m.PauseNs[(m.NumGC+255-k)%256])
		}
		slices.Sort(pauses)
		if len(pauses) > 0 {
			fmt.Fprintf(os.Stderr, "gc: %d collections, longest pause %d ns, p99 %d ns, p50 %d ns, all pauses %d ns\n", m.NumGC, pauses[len(pauses)-1], pauses[(len(pauses)*99+99)/100-1], pauses[len(pauses)/2], m.PauseTotalNs)
		}
		os.Exit(0)
	}()
	http.ListenAndServe("127.0.0.1:"+os.Args[1], nil)
}
