// Command zepto compiles Zepto programs by translating them to Go.
package main

import (
	"embed"
	"fmt"
	"io/fs"
	"os"
	"os/exec"
	"path/filepath"
	"sort"
	"strings"
	"unicode"
)

const version = "0.2.1"

//go:embed runtime/*.go
var runtimeFiles embed.FS

const usage = `usage:
  zepto build PATH [-o PROGRAM]   compile to a native program
  zepto run PATH [ARGS]           compile and run
  zepto check PATH                only report errors
  zepto check --json PATH         report them as one JSON list: file (from the folder of the program), line, col,
                                  severity, message, help
  zepto test [PATH] [FILTER]      run the tests of the program whose name contains FILTER
  zepto fmt PATH ...              rewrite files in the standard style
  zepto fmt --check PATH ...      list files that are not in the standard style
  zepto emit PATH                 print the generated Go code
  zepto backup DATA DEST          copy the data folder of a service, also while it runs
  zepto repair DATA               copy a damaged data file without the lines that cannot be read
  zepto version
PATH is a file FILE.zepto, or a folder: all .zepto files in it and its subfolders are one program.
`

func main() {
	args := os.Args[1:]
	if len(args) == 1 && (args[0] == "version" || args[0] == "--version") {
		fmt.Println("Zepto " + version)
		return
	}
	if test := len(args) > 0 && args[0] == "test"; test && len(args) > 3 || !test && len(args) < 2 {
		fmt.Fprint(os.Stderr, usage)
		os.Exit(2)
	}
	if args[0] == "fmt" {
		os.Exit(fmtFiles(args[1:]))
	}
	if args[0] == "emit" && len(args) == 3 && strings.HasPrefix(args[1], "--") { // dump.go
		os.Exit(dumpMain(args[1], args[2]))
	}
	if args[0] == "backup" || args[0] == "repair" {
		os.Exit(dataCommand(args))
	}
	cmd, file, out := args[0], "", ""
	var rest []string
	if cmd == "test" { // the path may be left out: one argument that is no file or folder is the filter
		file, rest = ".", args[1:]
		if _, err := os.Stat(args[len(args)-1]); len(args) == 3 || len(args) == 2 && err == nil {
			file, rest = args[1], args[2:]
		} else if a := args[len(args)-1]; len(args) == 2 && (strings.ContainsAny(a, `/\`) || strings.HasSuffix(a, ".zepto")) {
			fatal(fmt.Errorf("no such file or folder: %s", a))
		} else if len(args) == 2 {
			os.Setenv("ZEPTO_TEST_NOTE", fmt.Sprintf(" (and %q is no file or folder)", a))
		}
		args = nil
	}
	asJSON := false
	for i := 1; i < len(args); i++ {
		if cmd == "run" && file != "" {
			rest = args[i:] // arguments of the program
			break
		}
		switch a := args[i]; {
		case a == "-o" && cmd == "build":
			if i+1 == len(args) || strings.HasPrefix(args[i+1], "-") {
				badArgs("`-o` needs the name of the program: zepto build PATH -o PROGRAM")
			}
			i++
			out = args[i]
		case a == "--json" && cmd == "check":
			asJSON = true
		case strings.HasPrefix(a, "-") && a != "-":
			badArgs(fmt.Sprintf("`zepto %s` has no option %s", cmd, a))
		case file == "":
			file = a
		default:
			badArgs(fmt.Sprintf("`zepto %s` takes one PATH (a file or a folder), not also %s", cmd, a))
		}
	}
	if file == "" {
		badArgs(fmt.Sprintf("`zepto %s` needs a PATH: a file FILE.zepto or a folder", cmd))
	}
	files, dir := load(file)
	var hint func(string) string
	if !dir {
		hint = elsewhere(cmd, file)
	}
	code, errs := compile(files, dir, hint, cmd == "test")
	if asJSON { // for agents and editors: one list and nothing else
		fmt.Println(errs.JSON(files))
	} else {
		fmt.Fprint(os.Stderr, errs.Render(files))
	}
	if len(errs.list) > 0 {
		os.Exit(1)
	}
	switch cmd {
	case "check":
	case "emit":
		fmt.Print(code)
	case "build":
		if out == "" && dir { // shop/shop
			abs, _ := filepath.Abs(file)
			out = filepath.Join(file, filepath.Base(abs))
		} else if out == "" {
			out = strings.TrimSuffix(file, filepath.Ext(file))
		}
		build(code, out)
	case "run", "test": // a program built for `test` runs its tests instead of main
		dir, err := os.MkdirTemp("", "zepto-run-")
		if err != nil {
			fatal(err)
		}
		prog := filepath.Join(dir, "prog")
		build(code, prog)
		p := exec.Command(prog, rest...)
		p.Stdin, p.Stdout, p.Stderr = os.Stdin, os.Stdout, os.Stderr
		err = p.Run()
		os.RemoveAll(dir)
		if e, ok := err.(*exec.ExitError); ok {
			os.Exit(e.ExitCode())
		} else if err != nil {
			fatal(err)
		}
	default:
		fmt.Fprint(os.Stderr, usage)
		os.Exit(2)
	}
}

// badArgs is a command line that cannot be meant: what is wrong, the usage, and exit code 2.
func badArgs(what string) {
	fmt.Fprintf(os.Stderr, "zepto: %s\n\n%s", what, usage)
	os.Exit(2)
}

func fatal(err error) {
	fmt.Fprintln(os.Stderr, "zepto:", err)
	os.Exit(2)
}

// load reads the program at path: one file, or every .zepto file of a folder.
func load(path string) (files []*Source, dir bool) {
	info, err := os.Stat(path)
	if err != nil {
		fatal(err)
	}
	names := []string{filepath.Base(path)}
	if dir = info.IsDir(); dir {
		if names, err = zeptoFiles(path, 0); err != nil {
			fatal(err)
		}
		if len(names) == 0 {
			fatal(fmt.Errorf("there are no .zepto files in %s", path))
		}
	}
	for _, n := range names {
		p := path
		if dir {
			p = filepath.Join(path, filepath.FromSlash(n))
		}
		src, err := os.ReadFile(p)
		if err != nil {
			fatal(err)
		}
		if strings.ContainsAny(n, "\n\r") { // the name is written into the generated code
			fatal(fmt.Errorf("the file name %q has a line break in it", n))
		}
		files = append(files, &Source{Name: n, Text: string(src)})
	}
	return files, dir
}

// zeptoFiles lists the .zepto files in a folder and its subfolders by their path inside it, sorted.
// Names that start with "." or "_" are skipped, and links are not followed. A limit above 0 ends
// the search after so many files and folders were looked at.
func zeptoFiles(dir string, limit int) (names []string, err error) {
	root, err := filepath.EvalSymlinks(dir)
	if err != nil {
		return nil, err
	}
	seen := 0
	err = filepath.WalkDir(root, func(p string, d fs.DirEntry, err error) error {
		if err != nil || p == root {
			return err
		}
		if seen++; seen == limit {
			return fs.SkipAll
		}
		if n := d.Name(); n[0] == '.' || n[0] == '_' {
			if d.IsDir() {
				return filepath.SkipDir
			}
			return nil
		}
		if d.Type().IsRegular() && strings.HasSuffix(d.Name(), ".zepto") {
			rel, err := filepath.Rel(root, p)
			if err != nil {
				return err
			}
			names = append(names, filepath.ToSlash(rel))
		}
		return nil
	})
	sort.Strings(names)
	return names, err
}

// elsewhere answers, for a name that a single file does not declare, whether another file of its
// folder declares it: then the folder is the program. The other files are only read when asked.
// A folder with more than one `fn main` holds separate programs, and gives no answers.
func elsewhere(cmd, path string) func(name string) string {
	var where map[string]string
	return func(name string) string {
		dir := filepath.Dir(path)
		if where == nil {
			where = map[string]string{}
			mains := 0
			names, _ := zeptoFiles(dir, 5000) // the folder may be anything, even the home folder
			for _, n := range names {
				src, err := os.ReadFile(filepath.Join(dir, filepath.FromSlash(n)))
				prog, _ := parseFile(string(src), 0) // what could be read of it
				if err != nil {
					continue
				}
				for _, d := range prog.names() {
					if d == "main" {
						mains++
					}
					if where[d] == "" && n != filepath.Base(path) {
						where[d] = n
					}
				}
			}
			if mains > 1 {
				clear(where)
			}
		}
		if where[name] == "" {
			return ""
		}
		special := func(r rune) bool {
			return r > 127 || !unicode.IsLetter(r) && !unicode.IsDigit(r) && !strings.ContainsRune("/._-+,:@%", r)
		}
		if strings.ContainsFunc(dir, special) {
			dir = "'" + strings.ReplaceAll(dir, "'", `'\''`) + "'" // as a shell takes it
		}
		return fmt.Sprintf("`%s` is declared in %s; build the folder: zepto %s %s", name, where[name], cmd, dir)
	}
}

// names lists what the top level of a program declares.
func (p *Program) names() (names []string) {
	for _, f := range p.Fns {
		names = append(names, f.Name)
	}
	for _, s := range p.Structs {
		names = append(names, s.Name)
	}
	for _, e := range p.Enums {
		names = append(names, e.Name)
	}
	for _, t := range p.Types {
		names = append(names, t.Name)
	}
	var pat func(q *LetPat)
	pat = func(q *LetPat) {
		if q.Subs == nil {
			names = append(names, q.Name)
		}
		for _, s := range q.Subs {
			pat(s)
		}
	}
	for _, l := range p.Lets {
		pat(l.Pat)
	}
	for _, e := range p.Enums {
		for _, v := range e.Variants {
			names = append(names, v.Name)
		}
	}
	return names
}

// compile translates a program to Go, or returns its errors. hint, if not nil, is asked
// about names that are not declared. The tests are always checked, but only a build for `zepto test`
// contains them.
func compile(files []*Source, dir bool, hint func(name string) string, test bool) (code string, d *Diags) {
	for absent := map[string]bool{}; ; {
		n := len(absent)
		if code, d = compileOnce(files, dir, hint, test, absent); len(absent) == n {
			return code, d
		}
	}
}

// compileOnce is compile with a set of global variables that may be none later (see checker.absent). If it
// finds more of them, it adds them, and its result does not count.
func compileOnce(files []*Source, dir bool, hint func(name string) string, test bool, absent map[string]bool) (code string, d *Diags) {
	d = &Diags{}
	prog := &Program{Files: files, Dir: dir, hint: hint, testing: test}
	src := ""
	for i, f := range files {
		one, errs := parseFile(f.Text, i)
		d.list = append(d.list, errs...)
		prog.add(one)
		src += f.Text + "\n"
	}
	if len(d.list) > 0 {
		return "", d
	}
	prelude(prog, src)
	if len(prog.Routes) > 0 || strings.Contains(src, "Response") || strings.Contains(src, "Request") {
		addPrelude(prog, webPrelude)
	}
	servicePrelude(prog, src) // web.go
	if strings.Contains(src, "parse_date") || strings.Contains(src, "Date") {
		addPrelude(prog, datePrelude)
	}
	known := len(absent)
	check(prog, d, absent)
	if len(absent) > known {
		return "", d
	}
	if len(d.list) > 0 {
		return "", d
	}
	if !test {
		prog.Tests = nil
	}
	optimize(prog)
	return generate(prog), d
}

// build compiles generated code with the Go toolchain.
func build(code, out string) {
	if _, err := exec.LookPath("go"); err != nil {
		fmt.Fprintln(os.Stderr, "zepto: compiling a program needs Go, and the command `go` was not found\n    help: install Go from https://go.dev/dl and make sure it is in your PATH")
		os.Exit(2)
	}
	dir, err := os.MkdirTemp("", "zepto-")
	if err != nil {
		fatal(err)
	}
	defer os.RemoveAll(dir)
	abs, err := filepath.Abs(out)
	if err != nil {
		fatal(err)
	}
	if info, err := os.Stat(abs); err == nil && info.IsDir() {
		fmt.Fprintf(os.Stderr, "zepto: cannot write the program to %s: it is a folder\n    help: choose another name with -o\n", out)
		os.Exit(2)
	}
	files := map[string]string{"go.mod": "module prog\n\ngo 1.24\n", "prog.go": code}
	names, _ := runtimeFiles.ReadDir("runtime")
	for _, f := range names {
		b, _ := runtimeFiles.ReadFile("runtime/" + f.Name())
		files[f.Name()] = string(b)
	}
	for name, text := range files {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0o644); err != nil {
			fatal(err)
		}
	}
	c := exec.Command("go", "build", "-trimpath", "-o", abs, ".")
	c.Dir = dir
	c.Env = goEnv()
	if os.Getenv("ZEPTO_RACE") != "" { // for tests of the runtime: report data races
		c = exec.Command("go", "build", "-race", "-o", abs, ".")
		c.Dir = dir
		c.Env = append(goEnv(), "CGO_ENABLED=1")
	}
	if text, err := c.CombinedOutput(); err != nil {
		os.RemoveAll(dir)
		fmt.Fprintf(os.Stderr, "zepto: internal compiler error: the generated Go code does not build (%v)\n%s", err, text)
		os.Exit(3)
	}
}
