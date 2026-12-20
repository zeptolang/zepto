// Tables of compiled Zepto programs: rows live in memory, and every change is appended to a file.
package main

import (
	"fmt"
	"os"
	"slices"
	"strings"
	"sync"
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

	together [][]int         // unique(a, b): numbers of columns
	rules    func(*T) string // what is wrong with the values of a row, or ""

	rows   []*T
	byID   map[int]*T
	last   int // the highest id ever used
	index  map[string]map[any][]*T
	making sync.Mutex // requests that only read may need the same new index
}

// tx collects what a route has changed: how to undo it and what to store.
var tx struct {
	undo    []func()
	saved   map[any]bool // rows whose old content is in undo
	was     map[any]any  // rows that are being changed: what they were before
	changed []func(w *jsonWriter)
	logged  map[any]bool
}

// dataOpened says that serve() has read the stored rows.
var dataOpened bool

// ready fails where a program that serves uses a table before serve() has read the stored rows: the
// table would look empty, and what the program then decides would be wrong.
func (t *Table[T]) ready() {
	if declared.serves && !dataOpened && !inTest {
		failf("table `%s` is used before serve() has read the stored rows, so it would look empty: use tables in routes, and write a `migrate` to change stored rows at the start", t.name)
	}
}

func (t *Table[T]) list() *List[*T] { t.ready(); return &List[*T]{slices.Clone(t.rows)} }

func (t *Table[T]) get(id int) Opt[*T] { t.ready(); r := t.byID[id]; return Opt[*T]{r, r != nil} }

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
	for _, set := range t.together {
		var few []*T // the shortest list of rows that have one of the values
		for n, i := range set {
			if l := t.indexOf(i)[t.cols[i].get(r)]; n == 0 || len(l) < len(few) {
				few = l
			}
		}
		for _, o := range few {
			if o != r && !slices.ContainsFunc(set, func(i int) bool { return t.cols[i].get(o) != t.cols[i].get(r) }) {
				return "this " + strings.ReplaceAll(t.names(set, " and "), "_", " ") + " are already taken together"
			}
		}
	}
	return ""
}

func (t *Table[T]) names(set []int, sep string) string {
	s := ""
	for n, i := range set {
		if n > 0 {
			s += sep
		}
		s += t.cols[i].name
	}
	return s
}

// wrong returns why a row must not be stored like this, or "".
func (t *Table[T]) wrong(r *T) string {
	if t.rules != nil {
		if m := t.rules(r); m != "" {
			return m
		}
	}
	return t.conflict(r)
}

// broken returns a row that breaks a rule of a column, and how.
func (t *Table[T]) broken() (id int, why string) {
	for _, r := range t.rows {
		if t.rules == nil {
			break
		}
		if why = t.rules(r); why != "" {
			return *t.id(r), why
		}
	}
	return 0, ""
}

func (t *Table[T]) add(r *T) *T {
	t.ready()
	last := t.last
	*t.id(r) = last + 1
	*r = t.copy(r) // lists in the new row are its own
	if migrating {
	} else if m := t.wrong(r); m != "" {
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

// before and after enclose every change of a row. The row stays in the indexes in between, under the
// values it had: if the change fails half-way and the program catches that, the row is still found.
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
	if tx.was == nil {
		tx.was = map[any]any{}
	}
	if len(t.cols) > 0 {
		was := t.copy(r)
		tx.was[r] = &was
	}
	t.note(r) // whatever happens to it from here on is stored
}

func (t *Table[T]) after(r *T) {
	was, _ := tx.was[r].(*T)
	if was == nil {
		return
	}
	delete(tx.was, r)
	id := *t.id(r)
	less := func(x *T, id int) int { return *t.id(x) - id }
	move := func(from, to *T) { // in the indexes, from the values of one to those of the other
		for i := range t.cols {
			c := &t.cols[i]
			m, k0, k := t.index[c.name], c.get(from), c.get(to)
			if m == nil || k == k0 {
				continue
			}
			if at, ok := slices.BinarySearchFunc(m[k0], id, less); ok {
				if m[k0] = slices.Delete(m[k0], at, at+1); len(m[k0]) == 0 {
					delete(m, k0)
				}
			}
			if at, ok := slices.BinarySearchFunc(m[k], id, less); !ok {
				m[k] = slices.Insert(m[k], at, r)
			}
		}
	}
	move(was, r)
	if migrating {
		return
	}
	if m := t.wrong(r); m != "" { // the change did not happen, also for a program that catches the failure
		now := *r
		*r = *was
		move(&now, r)
		failStatus(409, m)
	}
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
	t.ready()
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

func clearTx() { tx.undo, tx.saved, tx.was, tx.changed, tx.logged = nil, nil, nil, nil, nil }

// commit appends all changes as one line. A line that was not written completely is ignored at
// the next start, so a transaction is stored completely or not at all.
func commit() {
	if len(tx.changed) == 0 || journal.f == nil {
		clearTx()
		return
	}
	w := &jsonWriter{stored: true}
	w.open('[')
	for _, f := range tx.changed {
		f(w)
	}
	w.close(']')
	if _, _, err := journalAppend(w.b); err != nil {
		rollback()
		if err == errBroken {
			failStatus(503, "the data cannot be stored at the moment")
		}
		fail("cannot store the data: " + err.Error())
	}
	clearTx()
	journalCompact()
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
		w := &jsonWriter{stored: true}
		w.raw("[[")
		jsonStr(t.name, w)
		w.raw(", ")
		t.write(r, w)
		w.raw("]]")
		f(string(w.b))
	}
}

// row and collision serve the changes of tables that runtime/schema.go makes when the program starts.
func (t *Table[T]) row(id int) any {
	if r := t.byID[id]; r != nil {
		return r
	}
	return nil
}

func (t *Table[T]) collisions() (cs []clash) {
	for i := range t.cols {
		if c := &t.cols[i]; c.unique {
			seen := map[any]int{}
			for _, r := range t.rows {
				k, id := c.get(r), *t.id(r)
				if o, ok := seen[k]; !ok {
					seen[k] = id
				} else if len(cs) < 10 {
					v := fmt.Sprint(k)
					if s, ok := k.(string); ok {
						v = quoteJSON(s)
					}
					cs = append(cs, clash{c.name, v, o, id})
				}
			}
		}
	}
	for _, set := range t.together {
		seen := map[string]int{}
		for _, r := range t.rows {
			k, id := "", *t.id(r)
			for n, i := range set {
				v := t.cols[i].get(r)
				if n > 0 {
					k += ", "
				}
				if s, ok := v.(string); ok {
					k += quoteJSON(s)
				} else {
					k += fmt.Sprint(v)
				}
			}
			if o, ok := seen[k]; !ok {
				seen[k] = id
			} else if len(cs) < 10 {
				cs = append(cs, clash{t.names(set, ", "), k, o, id})
			}
		}
	}
	return
}

// openData reads the tables from a directory and keeps its file open for changes.
func openData(dir string) {
	dataOpened = true
	check(os.MkdirAll(dir, 0o700))
	for _, t := range tables {
		if t.size() > 0 {
			fail("rows were added to `" + t.tableName() + "` before serve() opened the data")
		}
	}
	startJournal(openJournal(dir))
}

func quoteJSON(s string) string {
	w := &jsonWriter{}
	jsonStr(s, w)
	return string(w.b)
}
