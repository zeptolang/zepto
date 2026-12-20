// Command gocheck type-checks many generated Go programs in one process, so that a fuzzer
// can find generated code that does not build without running `go build` for each program.
//
//	gocheck RUNTIME_DIR FILE.go ...
//
// Each FILE.go is checked together with RUNTIME_DIR/*.go as one package main. For every file
// that does not type-check it prints "FAIL FILE: error", one line for each of the first 200 errors,
// and exits with status 1.
package main

import (
	"fmt"
	"go/ast"
	"go/importer"
	"go/parser"
	"go/token"
	"go/types"
	"os"
	"path/filepath"
)

func main() {
	if len(os.Args) < 2 {
		fmt.Fprintln(os.Stderr, "usage: gocheck RUNTIME_DIR FILE.go ...")
		os.Exit(2)
	}
	fset := token.NewFileSet()
	names, _ := filepath.Glob(filepath.Join(os.Args[1], "*.go"))
	var rt []*ast.File
	for _, n := range names {
		f, err := parser.ParseFile(fset, n, nil, parser.SkipObjectResolution)
		if err != nil {
			fmt.Fprintln(os.Stderr, "gocheck:", err)
			os.Exit(2)
		}
		rt = append(rt, f)
	}
	imp := importer.ForCompiler(fset, "source", nil)
	status := 0
	for _, name := range os.Args[2:] {
		var errs []error
		f, err := parser.ParseFile(fset, name, nil, parser.SkipObjectResolution)
		if err != nil {
			errs = append(errs, err)
		} else {
			conf := types.Config{Importer: imp, GoVersion: "go1.24", Error: func(e error) {
				if len(errs) < 200 {
					errs = append(errs, e)
				}
			}}
			conf.Check("main", fset, append([]*ast.File{f}, rt...), nil)
		}
		for _, e := range errs {
			fmt.Printf("FAIL %s: %v\n", name, e)
			status = 1
		}
	}
	os.Exit(status)
}
