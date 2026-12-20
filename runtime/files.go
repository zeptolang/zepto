// Files, arguments and the environment for compiled Zepto programs.
package main

import (
	"errors"
	"io/fs"
	"os"
	"strings"
	"syscall"
)

// check turns a Go error about a file into a short message: "notes.txt: no such file or directory".
func check(err error) {
	var p *fs.PathError
	if errors.As(err, &p) {
		if inRoutes.Load() > 0 { // a name that no file can have came with the request
			if errors.Is(err, syscall.ENAMETOOLONG) {
				failStatus(400, "the file name is too long")
			} else if strings.Contains(p.Path, "\x00") {
				failStatus(400, "the file name has a character with the code 0")
			}
		}
		fail(p.Path + ": " + p.Err.Error())
	}
	if err != nil {
		fail(err.Error())
	}
}

func args_() *List[string] { return &List[string]{append([]string(nil), os.Args[1:]...)} }

func env_(name string) Opt[string] {
	v, ok := os.LookupEnv(name)
	return Opt[string]{v, ok && v != ""} // a key that was set to nothing must not match an empty one
}

func read_file(path string) string {
	b, err := os.ReadFile(path)
	check(err)
	return string(b)
}

func write_file(path, text string) { check(os.WriteFile(path, []byte(text), 0o644)) }

func append_file(path, text string) {
	f, err := os.OpenFile(path, os.O_APPEND|os.O_CREATE|os.O_WRONLY, 0o644)
	check(err)
	_, err = f.WriteString(text)
	if e := f.Close(); err == nil {
		err = e
	}
	check(err)
}

func file_exists(path string) bool {
	_, err := os.Stat(path)
	return err == nil
}

func is_dir(path string) bool {
	i, err := os.Stat(path)
	return err == nil && i.IsDir()
}

func list_dir(path string) *List[string] {
	es, err := os.ReadDir(path)
	check(err)
	l := &List[string]{}
	for _, e := range es {
		l.a = append(l.a, e.Name())
	}
	return l
}

func make_dir(path string)    { check(os.MkdirAll(path, 0o755)) }
func remove_file(path string) { check(os.Remove(path)) }

// make_executable lets the file be run as a program: rwxr-xr-x.
func make_executable(path string) { check(os.Chmod(path, 0o755)) }
