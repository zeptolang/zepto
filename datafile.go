package main

import (
	"bufio"
	"bytes"
	"crypto/rand"
	"encoding/json"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"regexp"
	"strings"
	"syscall"
)

// `zepto backup DATA DEST` and `zepto repair DATA` work on the data file of a service, tables.jsonl,
// without the program that wrote it. The file is a header line and then one line per transaction,
// `[[table, row or id], ...]`, appended while the service runs; a file that takes its place is always
// renamed into it complete. So every prefix that ends at a line end is a state the service was in.

func dataCommand(args []string) int {
	switch {
	case args[0] == "backup" && len(args) == 3:
		return backup(args[1], args[2])
	case args[0] == "repair" && len(args) == 2:
		return repair(args[1])
	}
	fmt.Fprint(os.Stderr, "usage:\n  zepto backup DATA DEST   copy the data folder of a service, also while it runs\n  zepto repair DATA        write a copy of a damaged data file without the lines that cannot be read\n")
	return 2
}

// checkLine says what is wrong with a line of the file, or which rows it changes.
func checkLine(line []byte, first bool) (rows []string, problem string) {
	var v []json.RawMessage
	d := json.NewDecoder(bytes.NewReader(line))
	if err := d.Decode(&v); err != nil {
		return nil, strings.TrimPrefix(err.Error(), "json: ")
	}
	if d.More() {
		return nil, "text after the end"
	}
	var name string
	if first && len(v) == 3 && json.Unmarshal(v[0], &name) == nil && name == "zepto-data" {
		return nil, ""
	}
	for _, c := range v {
		var change []json.RawMessage
		var row struct{ ID *int }
		var id int
		if json.Unmarshal(c, &change) != nil || len(change) != 2 || json.Unmarshal(change[0], &name) != nil {
			return rows, "not a list of [table, row]"
		}
		if json.Unmarshal(change[1], &id) != nil {
			if json.Unmarshal(change[1], &row) != nil || row.ID == nil {
				return rows, "a row without an id"
			}
			id = *row.ID
		}
		rows = append(rows, fmt.Sprintf("%s %d", name, id))
	}
	return rows, ""
}

// mentions finds the rows that a line which cannot be read was about, as far as that can be seen.
func mentions(line []byte) string {
	var found []string
	for _, m := range regexp.MustCompile(`\[\s*"([^"\\]+)"\s*,\s*(?:\{\s*"id"\s*:\s*)?(\d+)`).FindAllSubmatch(line, -1) {
		found = append(found, string(m[1])+" "+string(m[2]))
	}
	if len(found) == 0 {
		return "nothing in it can be read"
	}
	return "it seems to change: " + strings.Join(found, ", ")
}

func dataFail(format string, a ...any) int {
	fmt.Fprintf(os.Stderr, "zepto: "+format+"\n", a...)
	return 1
}

// copyLines copies the whole lines of the file to w. With skip it leaves out the lines that cannot be
// read and reports them; without, the first such line is an error.
func copyLines(src *os.File, w *bufio.Writer, skip func(line int, text []byte, problem string)) (lines int, size int64, err error) {
	r := bufio.NewReaderSize(src, 1<<20)
	for n := 1; ; n++ {
		b, e := r.ReadBytes('\n')
		if e == io.EOF {
			if len(b) > 0 && skip != nil {
				skip(n, b, "the last line was not written completely (a service ignores it)")
			}
			return lines, size, nil
		} else if e != nil {
			return lines, size, e
		}
		if len(bytes.TrimSpace(b)) > 0 {
			if _, problem := checkLine(b, n == 1); problem != "" {
				if skip == nil {
					return lines, size, fmt.Errorf("line %d cannot be read: %s", n, problem)
				}
				skip(n, b, problem)
				continue
			}
		}
		if _, err := w.Write(b); err != nil {
			return lines, size, err
		}
		lines, size = lines+1, size+int64(len(b))
	}
}

// replace writes path through a new file that is complete and on the disk before it gets the name.
func replace(path string, write func(w *bufio.Writer) error) error {
	tmp, err := os.OpenFile(path+".new", os.O_CREATE|os.O_TRUNC|os.O_WRONLY, 0o600)
	if err != nil {
		return err
	}
	w := bufio.NewWriterSize(tmp, 1<<20)
	if err = write(w); err == nil {
		err = w.Flush()
	}
	if err == nil {
		err = tmp.Sync()
	}
	if e := tmp.Close(); err == nil {
		err = e
	}
	if err == nil {
		err = os.Rename(path+".new", path)
	}
	if err != nil {
		os.Remove(path + ".new")
		return err
	}
	if d, e := os.Open(filepath.Dir(path)); e == nil {
		d.Sync()
		d.Close()
	}
	return nil
}

// backup copies the data file up to its last whole line. It needs nothing from the service: a line is
// a whole transaction, and if the service cut the file back meanwhile (a write that the disk
// refused), the copy is made again.
func backup(data, dest string) int {
	from, to := filepath.Join(data, "tables.jsonl"), filepath.Join(dest, "tables.jsonl")
	if a, _ := filepath.Abs(data); a == func() string { b, _ := filepath.Abs(dest); return b }() {
		return dataFail("the copy needs a folder of its own, not %s", data)
	}
	// Never over data: with the two folders swapped, a copy would put an old state over a running service.
	if _, err := os.Stat(to); err == nil {
		fmt.Fprintf(os.Stderr, "zepto: %s already holds data; nothing was copied\n    a copy goes into a new or empty folder: zepto backup %s NEW_FOLDER\n", to, data)
		return 2
	}
	if d, err := os.Open(dest); err == nil {
		busy := syscall.Flock(int(d.Fd()), syscall.LOCK_EX|syscall.LOCK_NB) != nil
		d.Close() // the lock, if taken, ends here
		if busy {
			fmt.Fprintf(os.Stderr, "zepto: a service is running on %s; nothing was copied\n    a copy goes into a folder of its own\n", dest)
			return 2
		}
	}
	if err := os.MkdirAll(dest, 0o700); err != nil {
		return dataFail("%v", err)
	}
	for try := 0; try < 5; try++ {
		src, err := os.Open(from)
		if err != nil {
			return dataFail("%v", err)
		}
		lines, size := 0, int64(0)
		err = replace(to, func(w *bufio.Writer) (err error) {
			lines, size, err = copyLines(src, w, nil)
			if st, e := src.Stat(); err == nil && e == nil && st.Size() < size {
				err = errCut
			}
			return err
		})
		src.Close()
		if err == errCut {
			continue
		} else if err != nil {
			return dataFail("%s: %v\n    nothing was copied; `zepto repair %s` writes a copy without the lines that cannot be read", from, err, data)
		}
		fmt.Printf("copied %d lines, %d bytes, to %s\n", lines, size, to)
		return 0
	}
	return dataFail("%s keeps getting shorter; nothing was copied", from)
}

var errCut = fmt.Errorf("the file got shorter")

// repair writes tables.jsonl.repaired without the lines that cannot be read, and says for each what
// is lost with it. It never changes the file itself. Exit code 0 when the copy is written or nothing
// needs repair, 1 when it cannot be done.
func repair(data string) int {
	from := filepath.Join(data, "tables.jsonl")
	src, err := os.Open(from)
	if err != nil {
		return dataFail("%v", err)
	}
	defer src.Close()
	left, lines := 0, 0
	err = replace(from+".repaired", func(w *bufio.Writer) (err error) {
		head := true
		lines, _, err = copyLines(src, bufio.NewWriter(io.Discard), nil) // only to see whether anything is wrong
		if err == nil {
			return errFine
		}
		if _, err = src.Seek(0, 0); err != nil {
			return err
		}
		lines, _, err = copyLines(src, w, func(line int, text []byte, problem string) {
			if strings.HasPrefix(problem, "the last line") {
				fmt.Printf("line %d: %s\n", line, problem)
				return
			}
			left++
			head = head && line != 1
			fmt.Printf("left out line %d: %s\n    %s\n", line, problem, mentions(text))
		})
		if !head {
			fmt.Println("    line 1 names the tables the file was written with; without it the service looks at the rows to find the columns")
		}
		return err
	})
	if err == errFine {
		fmt.Printf("%s: all %d lines can be read; nothing to repair\n", from, lines)
		return 0
	} else if err != nil {
		return dataFail("%v", err)
	}
	if err := newEpoch(from + ".repaired"); err != nil {
		return dataFail("%v", err)
	}
	fmt.Printf("%s.repaired has the other %d lines. A line is one request: the rows named above keep what earlier lines say about them.\n"+
		"To use it, stop the service and put the copy in place:\n    mv %s %s.damaged && mv %s.repaired %s\n", from, lines, from, from, from, from)
	return 0 // the repaired copy is written: 1 only when it could not be
}

var errFine = fmt.Errorf("nothing to repair")

// newEpoch gives a file its own identity in the header, as every file gets that is written anew.
func newEpoch(path string) error {
	b, err := os.ReadFile(path)
	if err != nil {
		return err
	}
	id := make([]byte, 8)
	rand.Read(id)
	end := bytes.IndexByte(b, '\n')
	if end < 0 || !bytes.HasPrefix(b, []byte(`["zepto-data"`)) {
		return nil
	}
	head := regexp.MustCompile(`"file": "[0-9a-f]*"`).ReplaceAll(b[:end], []byte(fmt.Sprintf(`"file": "%x"`, id)))
	return replace(path, func(w *bufio.Writer) error {
		w.Write(head)
		_, err := w.Write(b[end:])
		return err
	})
}
