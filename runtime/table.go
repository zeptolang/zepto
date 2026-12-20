// Tables of compiled Zepto programs: rows live in memory, and every change is appended to a file.
package main

import (
	"bufio"
	"os"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"sync"
	"time"
)

type column[T any] struct {
	name   string
	unique bool
	get    func(*T) any
}

// Table keeps the rows ordered by id. An index from value to rows is made for a column when it is
// first searched.
type Table[T any] struct {
	name  string
	cols  []column[T]
	id    func(*T) *int
	copy  func(*T) T
	write func(*T, *jsonWriter)
	read  func(*jsonNode) *T

	rows   []*T
	byID   map[int]*T
	last   int // the highest id ever used
	index  map[string]map[any][]*T
	making sync.Mutex // requests that only read may need the same new index
}

// anyTable is what the transaction and the file need to know about a table.
type anyTable interface {
	tableName() string
	load(n *jsonNode)
	drop(id int)
	lastID() int
	setLast(id int)
	size() int
	writeAll(f func(line string))
}

var tables []anyTable

// tx collects what a route has changed: how to undo it and what to store.
var tx struct {
	undo    []func()
	saved   map[any]bool // rows whose old content is in undo
	changed []func(w *jsonWriter)
	logged  map[any]bool
}

func (t *Table[T]) list() *List[*T] { return &List[*T]{slices.Clone(t.rows)} }

func (t *Table[T]) get(id int) Opt[*T] { r := t.byID[id]; return Opt[*T]{r, r != nil} }

func (t *Table[T]) position(id int) (int, bool) {
	return slices.BinarySearchFunc(t.rows, id, func(r *T, id int) int { return *t.id(r) - id })
}

func (t *Table[T]) indexOf(col int) map[any][]*T {
	t.making.Lock()
	defer t.making.Unlock()
	c := &t.cols[col]
	if m := t.index[c.name]; m != nil {
		return m
	}
	m := map[any][]*T{}
	for _, r := range t.rows {
		k := c.get(r)
		m[k] = append(m[k], r)
	}
	if t.index == nil {
		t.index = map[string]map[any][]*T{}
	}
	t.index[c.name] = m
	return m
}

func (t *Table[T]) link(r *T) {
	id := *t.id(r)
	less := func(x *T, id int) int { return *t.id(x) - id }
	for i := range t.cols {
		c := &t.cols[i]
		if m := t.index[c.name]; m != nil {
			k := c.get(r)
			if at, ok := slices.BinarySearchFunc(m[k], id, less); !ok { // an index made just now has it already
				m[k] = slices.Insert(m[k], at, r)
			}
		}
	}
}

func (t *Table[T]) unlink(r *T) {
	id := *t.id(r)
	for i := range t.cols {
		c := &t.cols[i]
		if m := t.index[c.name]; m != nil {
			k := c.get(r)
			if at, ok := slices.BinarySearchFunc(m[k], id, func(x *T, id int) int { return *t.id(x) - id }); ok {
				if m[k] = slices.Delete(m[k], at, at+1); len(m[k]) == 0 {
					delete(m, k)
				}
			}
		}
	}
}

func (t *Table[T]) put(r *T) {
	id := *t.id(r)
	at, _ := t.position(id)
	t.rows = slices.Insert(t.rows, at, r)
	if t.byID == nil {
		t.byID = map[int]*T{}
	}
	t.byID[id] = r
	t.last = max(t.last, id)
	t.link(r)
}

func (t *Table[T]) take(r *T) {
	id := *t.id(r)
	if at, ok := t.position(id); ok {
		t.rows = slices.Delete(t.rows, at, at+1)
	}
	delete(t.byID, id)
	t.unlink(r)
}

// conflict fails if another row has the same value in a unique column.
func (t *Table[T]) conflict(r *T) string {
	for i := range t.cols {
		if c := &t.cols[i]; c.unique {
			for _, o := range t.indexOf(i)[c.get(r)] {
				if o != r {
					return "this " + strings.ReplaceAll(c.name, "_", " ") + " is already taken"
				}
			}
		}
	}
	return ""
}

func (t *Table[T]) add(r *T) *T {
	last := t.last
	*t.id(r) = last + 1
	*r = t.copy(r) // lists in the new row are its own
	if m := t.conflict(r); m != "" {
		failStatus(409, m)
	}
	t.put(r)
	tx.undo = append(tx.undo, func() { t.take(r); t.last = last }) // nobody has seen this id
	t.note(r)
	return r
}

func (t *Table[T]) alive(r *T) {
	if t.byID[*t.id(r)] != r {
		failf("this row of %s was deleted", t.name)
	}
}

func (t *Table[T]) remove(r *T) {
	t.alive(r)
	t.before(r)
	t.take(r)
	tx.undo = append(tx.undo, func() { t.put(r) })
	t.note(r)
}

// before and after enclose every change of a row.
func (t *Table[T]) before(r *T) {
	t.alive(r)
	if !tx.saved[r] {
		if tx.saved == nil {
			tx.saved = map[any]bool{}
		}
		tx.saved[r] = true
		old := t.copy(r)
		tx.undo = append(tx.undo, func() { t.unlink(r); *r = old; t.link(r) })
	}
	t.unlink(r)
}

func (t *Table[T]) after(r *T) {
	t.link(r)
	if m := t.conflict(r); m != "" {
		failStatus(409, m)
	}
	t.note(r)
}

// note remembers to store the final state of a row when the transaction ends.
func (t *Table[T]) note(r *T) {
	if tx.logged[r] {
		return
	}
	if tx.logged == nil {
		tx.logged = map[any]bool{}
	}
	tx.logged[r] = true
	id := *t.id(r)
	tx.changed = append(tx.changed, func(w *jsonWriter) {
		w.item()
		w.open('[')
		w.item()
		jsonStr(t.name, w)
		w.item()
		if t.byID[id] == r {
			t.write(r, w)
		} else {
			jsonInt(id, w)
		}
		w.close(']')
	})
}

func (t *Table[T]) match(names []string, _ any, vals ...any) []*T {
	if len(names) == 0 {
		return t.rows
	}
	var best []*T
	at := make([]int, len(names))
	for i, n := range names {
		at[i] = slices.IndexFunc(t.cols, func(c column[T]) bool { return c.name == n })
		if b := t.indexOf(at[i])[vals[i]]; i == 0 || len(b) < len(best) {
			best = b
		}
	}
	if len(names) == 1 {
		return best
	}
	var out []*T
	for _, r := range best {
		ok := true
		for i := range names {
			ok = ok && t.cols[at[i]].get(r) == vals[i]
		}
		if ok {
			out = append(out, r)
		}
	}
	return out
}

func (t *Table[T]) find(names []string, _ any, vals ...any) Opt[*T] {
	if rs := t.match(names, nil, vals...); len(rs) > 0 {
		return Opt[*T]{rs[0], true}
	}
	return Opt[*T]{}
}

func (t *Table[T]) all(names []string, _ any, vals ...any) *List[*T] {
	return &List[*T]{slices.Clone(t.match(names, nil, vals...))}
}

func (t *Table[T]) count(names []string, _ any, vals ...any) int {
	return len(t.match(names, nil, vals...))
}

// --- transactions and the file ---

func rollback() {
	for i := len(tx.undo) - 1; i >= 0; i-- {
		tx.undo[i]()
	}
	clearTx()
}

func clearTx() { tx.undo, tx.saved, tx.changed, tx.logged = nil, nil, nil, nil }

var journal struct {
	f     *os.File
	dirty bool
}

// commit appends all changes as one line. A line that was not written completely is ignored at
// the next start, so a transaction is stored completely or not at all.
func commit() {
	if len(tx.changed) > 0 && journal.f != nil {
		w := &jsonWriter{}
		w.open('[')
		for _, f := range tx.changed {
			f(w)
		}
		w.close(']')
		if _, err := journal.f.Write(append(w.b, '\n')); err != nil {
			rollback()
			fail("cannot store the data: " + err.Error())
		}
		journal.dirty = true
	}
	clearTx()
}

func (t *Table[T]) tableName() string { return t.name }
func (t *Table[T]) lastID() int       { return t.last }
func (t *Table[T]) setLast(id int)    { t.last = max(t.last, id) }
func (t *Table[T]) size() int         { return len(t.rows) }

func (t *Table[T]) load(n *jsonNode) {
	r := t.read(n)
	if old := t.byID[*t.id(r)]; old != nil {
		t.unlink(old)
		*old = *r
		t.link(old)
		return
	}
	t.put(r)
}

func (t *Table[T]) drop(id int) {
	if r := t.byID[id]; r != nil {
		t.take(r)
	}
	t.last = max(t.last, id)
}

func (t *Table[T]) writeAll(f func(string)) {
	for _, r := range t.rows {
		w := &jsonWriter{}
		w.raw("[[")
		jsonStr(t.name, w)
		w.raw(", ")
		t.write(r, w)
		w.raw("]]")
		f(string(w.b))
	}
}

// openData reads the tables from a directory and keeps its file open for changes.
func openData(dir string) {
	check(os.MkdirAll(dir, 0o700))
	path := filepath.Join(dir, "tables.jsonl")
	byName := map[string]anyTable{}
	for _, t := range tables {
		if t.size() > 0 {
			fail("rows were added to `" + t.tableName() + "` before serve() opened the data")
		}
		byName[t.tableName()] = t
	}
	b, err := os.ReadFile(path)
	if err != nil && !os.IsNotExist(err) {
		check(err)
	}
	text := string(b)
	whole := strings.LastIndexByte(text, '\n') + 1
	text = text[:whole] // a half-written last line never happened
	lines := 0
	for i, l := range strings.Split(text, "\n") {
		if l == "" {
			continue
		}
		lines++
		p := &jsonParser{s: l}
		for _, c := range p.value(nil, path+" line "+strconv.Itoa(i+1)+" ").list {
			t := byName[c.list[0].text]
			switch v := c.list[1]; {
			case t == nil: // a table the program no longer has
			case v.kind == 'i':
				t.drop(jsonToInt(v))
			default:
				t.load(v)
			}
		}
	}
	rows := 0
	for _, t := range tables {
		rows += t.size()
	}
	if lines > 2*rows+1000 { // mostly history: write the file anew
		tmp, err := os.Create(path + ".new")
		check(err)
		w := bufio.NewWriter(tmp)
		for _, t := range tables {
			w.WriteString("[[" + quoteJSON(t.tableName()) + ", " + strconv.Itoa(t.lastID()) + "]]\n")
			t.writeAll(func(l string) { w.WriteString(l + "\n") })
		}
		check(w.Flush())
		check(tmp.Sync())
		check(tmp.Close())
		check(os.Rename(path+".new", path))
		whole = -1
	}
	f, err := os.OpenFile(path, os.O_CREATE|os.O_RDWR, 0o600)
	check(err)
	if whole >= 0 {
		check(f.Truncate(int64(whole)))
	}
	_, err = f.Seek(0, 2)
	check(err)
	journal.f = f
	go func() { // a power failure loses at most the last second
		for range time.Tick(time.Second) {
			lock.Lock()
			d := journal.dirty
			journal.dirty = false
			lock.Unlock()
			if d {
				f.Sync()
			}
		}
	}()
}

func quoteJSON(s string) string {
	w := &jsonWriter{}
	jsonStr(s, w)
	return string(w.b)
}
