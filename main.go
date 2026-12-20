// Command zepto compiles Zepto programs by translating them to Go.
package main

import (
	"embed"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
)

const version = "0.1.0"

//go:embed runtime/*.go
var runtimeFiles embed.FS

const usage = `usage:
  zepto build FILE.zepto [-o PROGRAM]   compile to a native program
  zepto run FILE.zepto [ARGS]           compile and run
  zepto check FILE.zepto                only report errors
  zepto fmt FILE.zepto ...              rewrite files in the standard style
  zepto fmt --check FILE.zepto ...      list files that are not in the standard style
  zepto emit FILE.zepto                 print the generated Go code
  zepto version
`

func main() {
	args := os.Args[1:]
	if len(args) == 1 && (args[0] == "version" || args[0] == "--version") {
		fmt.Println("Zepto " + version)
		return
	}
	if rest, native := nativeFlag(args); native {
		os.Exit(nativeMain(rest))
	}
	if len(args) < 2 {
		fmt.Fprint(os.Stderr, usage)
		os.Exit(2)
	}
	if args[0] == "fmt" {
		os.Exit(fmtFiles(args[1:]))
	}
	cmd, file, out := args[0], "", ""
	var rest []string
	for i := 1; i < len(args); i++ {
		if cmd == "run" && file != "" {
			rest = args[i:] // arguments of the program
			break
		}
		if args[i] == "-o" && i+1 < len(args) {
			i++
			out = args[i]
		} else if file == "" {
			file = args[i]
		}
	}
	src, err := os.ReadFile(file)
	if err != nil {
		fatal(err)
	}
	code, errors := compile(string(src), filepath.Base(file))
	if errors != "" {
		fmt.Fprint(os.Stderr, errors)
		os.Exit(1)
	}
	switch cmd {
	case "check":
	case "emit":
		fmt.Print(code)
	case "build":
		if out == "" {
			out = strings.TrimSuffix(file, filepath.Ext(file))
		}
		build(code, out)
	case "run":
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

func fatal(err error) {
	fmt.Fprintln(os.Stderr, "zepto:", err)
	os.Exit(2)
}

// compile translates a program to Go, or returns the rendered errors.
func compile(src, file string) (code, errors string) {
	d := &Diags{}
	prog, perr := parse(src)
	if perr != nil {
		d.list = append(d.list, *perr)
		return "", d.Render(file, src)
	}
	prelude(prog, src)
	if len(prog.Routes) > 0 || strings.Contains(src, "Response") || strings.Contains(src, "Request") {
		addPrelude(prog, webPrelude)
	}
	if strings.Contains(src, "parse_date") || strings.Contains(src, "Date") {
		addPrelude(prog, datePrelude)
	}
	check(prog, d)
	if len(d.list) > 0 {
		return "", d.Render(file, src)
	}
	optimize(prog)
	return generate(prog, file), ""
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
