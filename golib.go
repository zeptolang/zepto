package main

import (
	"fmt"
	"go/constant"
	"go/importer"
	"go/token"
	"go/types"
	"io"
	"math/big"
	"os"
	"os/exec"
	"path/filepath"
	"sort"
	"strconv"
	"strings"
)

// Go packages are used through `import go "net/http"`. The compiler reads their types from the
// Go toolchain, so nothing about a library has to be written down here. What crosses the border:
//   - numbers, strings, bools, slices, maps and functions become int, float, str, [T], {K: V}
//     and fn; []byte is a str; sizes are checked when a number goes into a smaller Go type;
//   - a trailing error result is raised as a failure, so it can't be ignored;
//   - a pointer that Go returns without an error may be nil, so it is an optional;
//   - everything else (http.Request, time.Duration, io.Reader, ...) keeps its Go type, kGo.
// Go code may call Zepto functions from several threads. Then a lock makes sure that only one of
// them runs Zepto code at a time, so programs have no data races.

type ImportDecl struct {
	Pos  Pos
	Path string
	Name string
}

type goPkg struct {
	path string
	pkg  *types.Package
}

// loadGo reads the types of packages from the export data the go command builds.
func loadGo(paths []string) (map[string]*types.Package, map[string]string) {
	bad := map[string]string{}
	dir, err := os.MkdirTemp("", "zepto-list-")
	if err != nil {
		fatal(err)
	}
	defer os.RemoveAll(dir)
	os.WriteFile(filepath.Join(dir, "go.mod"), []byte("module prog\n\ngo 1.24\n"), 0o644)
	args := append([]string{"list", "-e", "-export", "-trimpath", "-deps", "-f", "{{.ImportPath}}\t{{.Standard}}\t{{.Export}}"}, paths...)
	c := exec.Command("go", args...)
	c.Dir = dir
	c.Env = goEnv()
	out, err := c.Output()
	if err != nil {
		fatal(fmt.Errorf("cannot ask the go command about packages: %v", err))
	}
	export := map[string]string{}
	for _, l := range strings.Split(string(out), "\n") {
		if f := strings.Split(l, "\t"); len(f) == 3 && f[1] == "true" {
			export[f[0]] = f[2]
		}
	}
	imp := importer.ForCompiler(token.NewFileSet(), "gc", func(path string) (io.ReadCloser, error) {
		if export[path] == "" {
			return nil, fmt.Errorf("no such package")
		}
		return os.Open(export[path])
	})
	pkgs := map[string]*types.Package{}
	for _, p := range paths {
		if p == "unsafe" || p == "C" {
			bad[p] = "this package breaks memory safety and is not available"
			continue
		}
		pkg, err := imp.Import(p)
		if err != nil {
			bad[p] = "there is no package `" + p + "` in the Go standard library (other packages are not supported yet)"
			continue
		}
		pkgs[p] = pkg
	}
	return pkgs, bad
}

func goEnv() []string { return append(os.Environ(), "CGO_ENABLED=0", "GOFLAGS=", "GOWORK=off") }

func (c *checker) imports() {
	c.pkgs = map[string]*goPkg{}
	if len(c.prog.Imports) == 0 {
		return
	}
	var paths []string
	for _, i := range c.prog.Imports {
		paths = append(paths, i.Path)
	}
	pkgs, bad := loadGo(paths)
	first := map[string]Pos{}
	for _, i := range c.prog.Imports {
		if m := bad[i.Path]; m != "" {
			c.err(i.Pos, "", "%s", m)
			continue
		}
		name := i.Name
		if name == "" {
			name = pkgs[i.Path].Name()
		}
		if p := c.pkgs[name]; p != nil && p.path == i.Path && first[name].File != i.Pos.File {
			continue // an import holds for the whole program, and every file may state it
		} else if p != nil {
			c.d.add2(i.Pos, "the other is imported at", first[name], "give one of them another name: `import go \"...\" as name`", "two packages are called `%s`", name)
		}
		c.pkgs[name], first[name] = &goPkg{i.Path, pkgs[i.Path]}, i.Pos
	}
}

func goOf(t types.Type) *Type { return &Type{K: kGo, Go: t} }

func isError(t types.Type) bool { return types.Identical(t, types.Universe.Lookup("error").Type()) }

func isByteSlice(t types.Type) bool {
	s, ok := t.(*types.Slice)
	if !ok {
		return false
	}
	b, ok := types.Unalias(s.Elem()).(*types.Basic)
	return ok && b.Kind() == types.Uint8
}

// goType is the Zepto type of a Go value.
func goType(t types.Type) *Type {
	t = types.Unalias(t)
	switch t := t.(type) {
	case *types.Basic:
		switch i := t.Info(); {
		case i&types.IsInteger != 0:
			return tyInt
		case i&types.IsFloat != 0:
			return tyFloat
		case i&types.IsString != 0:
			return tyStr
		case i&types.IsBoolean != 0:
			return tyBool
		}
	case *types.Slice:
		if isByteSlice(t) {
			return tyStr
		}
		return listOf(goType(t.Elem()))
	case *types.Array:
		if b, ok := types.Unalias(t.Elem()).(*types.Basic); ok && b.Kind() == types.Uint8 {
			return tyStr
		}
		return listOf(goType(t.Elem()))
	case *types.Map:
		if k := goType(t.Key()); hashable(k) {
			return mapOf(k, goType(t.Elem()))
		}
	case *types.Named:
		if _, ok := t.Underlying().(*types.Struct); ok {
			return goOf(types.NewPointer(t)) // structs are references, as in Zepto
		}
	case *types.Signature:
		return goFn(t)
	}
	return goOf(t)
}

// goFn is the Zepto type of a Go function type. A final error result is left out.
func goFn(s *types.Signature) *Type {
	var ps []*Type
	for i := 0; i < s.Params().Len(); i++ {
		ps = append(ps, goType(s.Params().At(i).Type()))
	}
	rs, _ := goResults(s)
	var ts []*Type
	for _, r := range rs {
		ts = append(ts, goType(r))
	}
	return fnOf(packed(ts), ps...)
}

func packed(ts []*Type) *Type {
	switch len(ts) {
	case 0:
		return tyVoid
	case 1:
		return ts[0]
	}
	return tupleOf(ts...)
}

func goResults(s *types.Signature) (rs []types.Type, hasErr bool) {
	for i := 0; i < s.Results().Len(); i++ {
		rs = append(rs, s.Results().At(i).Type())
	}
	if n := len(rs); n > 0 && isError(rs[n-1]) {
		return rs[:n-1], true
	}
	return rs, false
}

// mayBeNil says whether a result is an optional. By convention a pointer is valid when the error is nil,
// and constructors don't return nil.
func mayBeNil(t types.Type, hasErr bool, name string) bool {
	_, ptr := types.Unalias(t).(*types.Pointer)
	return ptr && !hasErr && !strings.HasPrefix(name, "New") && !strings.HasPrefix(name, "Must")
}

// goBase is the plain Zepto type behind a named Go type such as time.Duration or url.Values, or nil.
func goBase(t *Type) *Type {
	if t = prune(t); t.K != kGo {
		return nil
	}
	if _, ok := t.Go.(*types.Named); !ok {
		return nil
	}
	if _, ok := t.Go.Underlying().(*types.Interface); ok {
		return nil
	}
	if b := goType(t.Go.Underlying()); b.K != kGo {
		return b
	}
	return nil
}

// open turns a value of a named Go type into the plain value behind it, if there is one.
func (c *checker) open(e *Expr) *Type {
	t := prune((*e).Type())
	if b := goBase(t); b != nil {
		*e = &Conv{node: node{(*e).P(), b}, X: *e, Kind: "gobase", Go: t.Go}
		return b
	}
	return t
}

func goName(t types.Type) string {
	if p, ok := t.(*types.Pointer); ok {
		if _, ok := p.Elem().(*types.Named); ok {
			t = p.Elem()
		}
	}
	return types.TypeString(t, func(p *types.Package) string { return p.Name() })
}

func nilable(t types.Type) bool {
	switch t.Underlying().(type) {
	case *types.Pointer, *types.Interface, *types.Signature, *types.Slice, *types.Map, *types.Chan:
		return true
	}
	return false
}

// toGo makes a checked Zepto expression fit a Go type.
func (c *checker) toGo(e *Expr, t types.Type, what string) {
	t = types.Unalias(t)
	from := prune((*e).Type())
	pos := (*e).P()
	if from.K == kErr {
		return
	}
	if from.K == kNever {
		*e = &Conv{node: node{pos, goOf(t)}, X: *e, Kind: "never", Go: t}
		return
	}
	wrapGo := func(kind string) {
		*e = &Conv{node: node{pos, goOf(t)}, X: *e, Kind: kind, Go: t}
	}
	if isNone(*e) && nilable(t) {
		*e = &Raw{node: node{pos, goOf(t)}, Code: "nil"}
		return
	}
	if from.K == kGo && types.AssignableTo(from.Go, t) {
		return
	}
	if i, ok := t.Underlying().(*types.Interface); ok {
		switch {
		case from.K == kVoid:
			c.err(pos, "", "%s is missing: this expression has no value", what)
		case i.Empty():
			wrapGo("toany")
		case isError(t) && from.K == kStr:
			wrapGo("goerror")
		default:
			help := ""
			if from.K == kOpt {
				help = "it may be none: check `x != none` first, or use `x!`"
			} else if from.K == kStr && goName(t) == "io.Reader" {
				help = "use `strings.NewReader(text)` from `import go \"strings\"`"
			}
			c.err(pos, help, "%s should be a Go `%s`, but it is %s", what, goName(t), from)
		}
		return
	}
	want := goType(t)
	if want.K == kGo {
		if from.K == kOpt && prune(from.Args[0]).K == kGo && types.Identical(prune(from.Args[0]).Go, want.Go) {
			if _, ok := t.(*types.Pointer); ok { // Go decides what a nil argument means
				wrapGo("optptr")
				return
			}
		}
		base := goBase(want)
		if base == nil {
			if from.K == kGo && types.Identical(from.Go, want.Go) {
				wrapGo("togo") // a struct passed by value
				return
			}
			help := ""
			if from.K == kOpt {
				help = "it may be none: check `x != none` first, or use `x!`"
			}
			c.err(pos, help, "%s should be a Go `%s`, but it is %s", what, goName(want.Go), from)
			return
		}
		if goName(want.Go) == "time.Duration" && from.K != kGo {
			if l, ok := (*e).(*IntLit); !ok || l.V.Sign() != 0 { // time.Sleep(2) would wait for 2 nanoseconds
				c.err(pos, "write for example `2 * time.Second`", "%s should be a `time.Duration`, but it is %s", what, from)
				return
			}
		}
		if from.K == kGo {
			c.err(pos, "", "%s should be a Go `%s`, but it is a `%s`", what, goName(want.Go), goName(from.Go))
			return
		}
		want = base
	}
	before := len(c.d.list)
	c.conv(e, want, what)
	if len(c.d.list) == before {
		wrapGo("togo")
	}
}

// goHint is what an argument for a Go parameter most likely is.
func goHint(t types.Type) *Type {
	h := goType(t)
	if b := goBase(h); b != nil {
		return b
	}
	if h.K == kGo {
		return nil
	}
	return h
}

func (c *checker) pkgOf(e Expr) *goPkg {
	if id, ok := e.(*Ident); ok && c.lookup(id.Name) == nil {
		return c.pkgs[id.Name]
	}
	return nil
}

func (c *checker) goMember(p *goPkg, f *Field) types.Object {
	o := p.pkg.Scope().Lookup(f.Name)
	if o == nil || !o.Exported() {
		best, dist := "", 3
		for _, n := range p.pkg.Scope().Names() {
			if d := distance(strings.ToLower(f.Name), strings.ToLower(n)); d < dist && token.IsExported(n) {
				best, dist = n, d
			}
		}
		help := ""
		if best != "" {
			help = "did you mean `" + best + "`?"
		}
		c.err(f.NamePos, help, "the Go package `%s` has no `%s`", p.path, f.Name)
		return nil
	}
	return o
}

// goValue is a constant, variable or function of a package used as a value.
func (c *checker) goValue(p *goPkg, e *Field) *Type {
	o := c.goMember(p, e)
	if o == nil {
		return tyErr
	}
	path, name := p.path, e.Name
	switch o := o.(type) {
	case *types.Const:
		t := goType(o.Type())
		if v := constant.ToInt(o.Val()); t.K == kInt && v.Kind() == constant.Int {
			if _, exact := constant.Int64Val(v); !exact {
				b, _ := new(big.Int).SetString(v.ExactString(), 10)
				e.goCode = func(g *gen) string { return "bigLit(" + strconv.Quote(b.String()) + ")" }
				return tyBig
			}
		}
		e.goCode = func(g *gen) string { return g.fromGo(o.Type(), g.imp(path)+"."+name) }
		if t.K != kGo {
			e.goCode = func(g *gen) string { return g.typ(t) + "(" + g.imp(path) + "." + name + ")" }
		}
		return t
	case *types.Var:
		t := goType(o.Type())
		e.goCode = func(g *gen) string { return g.fromGo(o.Type(), g.imp(path)+"."+name) }
		return t
	case *types.Func:
		s := o.Type().(*types.Signature)
		if s.TypeParams().Len() > 0 {
			return c.err(e.NamePos, "", "generic Go functions are not supported yet")
		}
		e.goCode = func(g *gen) string { return g.fromGo(s, g.imp(path)+"."+name) }
		return goType(s)
	}
	return c.err(e.NamePos, "create one with `"+p.pkg.Name()+"."+e.Name+"(...)`", "`%s.%s` is a type, not a value", p.pkg.Name(), e.Name)
}

func (c *checker) goTypeName(p Pos, name string) *Type {
	pkg, n, _ := strings.Cut(name, ".")
	q := c.pkgs[pkg]
	if q == nil {
		return c.err(p, "import it first: `import go \"...\"`", "there is no package `%s`", pkg)
	}
	o, ok := q.pkg.Scope().Lookup(n).(*types.TypeName)
	if !ok || !o.Exported() {
		return c.err(p, "", "the Go package `%s` has no type `%s`", q.path, n)
	}
	return goType(o.Type())
}

// goPkgCall is pkg.Name(...): a function call, a conversion or a new struct.
func (c *checker) goPkgCall(e *Call, p *goPkg, f *Field) *Type {
	o := c.goMember(p, f)
	path, name := p.path, f.Name
	switch o := o.(type) {
	case *types.Func:
		s := o.Type().(*types.Signature)
		if s.TypeParams().Len() > 0 {
			c.args(e)
			return c.err(f.NamePos, "", "generic Go functions are not supported yet")
		}
		return c.goCall(e, s, p.pkg.Name()+"."+name, name, pureGo[path], nil, func(g *gen) string { return g.imp(path) + "." + name })
	case *types.Var:
		if s, ok := o.Type().Underlying().(*types.Signature); ok {
			return c.goCall(e, s, p.pkg.Name()+"."+name, name, false, nil, func(g *gen) string { return g.imp(path) + "." + name })
		}
	case *types.TypeName:
		return c.goNew(e, o, p.pkg.Name()+"."+name)
	case nil:
		c.args(e)
		return tyErr
	}
	c.args(e)
	return c.err(f.NamePos, "", "`%s.%s` cannot be called", p.pkg.Name(), name)
}

func (c *checker) goNew(e *Call, o *types.TypeName, name string) *Type {
	t := goType(o.Type())
	s, isStruct := o.Type().Underlying().(*types.Struct)
	if !isStruct {
		if b := goBase(t); b != nil && len(e.Args) == 1 && len(e.Named) == 0 {
			c.check(e.Args[0], b)
			c.open(&e.Args[0])
			if c.conv(&e.Args[0], b, "the value"); prune(e.Args[0].Type()).K == b.K {
				e.Args[0] = &Conv{node: node{e.pos, t}, X: e.Args[0], Kind: "togo", Go: o.Type()}
			}
			e.argv = e.Args
			e.code("$0")
			return t
		}
		c.args(e)
		return c.err(e.pos, "", "a value of the Go type `%s` cannot be created this way", name)
	}
	if len(e.Args) > 0 {
		c.args(e)
		return c.err(e.Args[0].P(), "write `"+name+"(Field=value, ...)`", "fields of Go structs are given by name")
	}
	var names []string
	for _, n := range e.Named {
		var field *types.Var
		for i := 0; i < s.NumFields(); i++ {
			if s.Field(i).Name() == n.Name && s.Field(i).Exported() {
				field = s.Field(i)
			}
		}
		if field == nil {
			c.err(n.Pos, "", "the Go struct `%s` has no field `%s`", name, n.Name)
			continue
		}
		c.check(n.X, goHint(field.Type()))
		c.toGo(&n.X, field.Type(), "`"+n.Name+"`")
		names = append(names, n.Name)
		e.argv = append(e.argv, n.X)
	}
	gt := o.Type()
	e.emit = func(g *gen, a []string) string {
		for i := range a {
			a[i] = names[i] + ": " + a[i]
		}
		return "(&" + g.goT(gt) + "{" + strings.Join(a, ", ") + "})"
	}
	return t
}

// Packages whose functions don't print, wait or call back, so a call needs no preparation.
var pureGo = map[string]bool{"strings": true, "strconv": true, "math": true, "math/bits": true, "unicode": true, "unicode/utf8": true,
	"path": true, "path/filepath": true, "encoding/hex": true, "encoding/base64": true, "crypto/sha256": true, "crypto/md5": true, "crypto/sha1": true, "html": true, "net/url": true, "hash/crc32": true}

// goCall checks the arguments of a Go function or method. target writes what is called.
func (c *checker) goCall(e *Call, s *types.Signature, full, name string, pure bool, recv Expr, target func(g *gen) string) *Type {
	if len(e.Named) > 0 {
		c.args(e)
		return c.err(e.Named[0].Pos, "", "Go functions take no named arguments")
	}
	n := s.Params().Len()
	if len(e.Args) < n && !(s.Variadic() && len(e.Args) == n-1) || len(e.Args) > n && !s.Variadic() {
		c.args(e)
		return c.err(e.pos, "in Go: `func "+name+strings.TrimPrefix(types.TypeString(s, func(p *types.Package) string { return p.Name() }), "func")+"`",
			"`%s` takes %d argument(s), not %d", full, n, len(e.Args))
	}
	for i := range e.Args {
		var t types.Type
		if s.Variadic() && i >= n-1 {
			t = s.Params().At(n - 1).Type().(*types.Slice).Elem()
		} else {
			t = s.Params().At(i).Type()
		}
		what := fmt.Sprintf("argument %d of `%s`", i+1, full)
		if c.check(e.Args[i], goHint(t)).K == kVoid {
			c.err(e.Args[i].P(), "", "%s is missing: this expression has no value", what)
			continue
		}
		if _, ok := t.Underlying().(*types.Signature); ok {
			c.prog.callbacks = true
			pure = false
		}
		c.toGo(&e.Args[i], t, what)
	}
	e.argv = e.Args
	if recv != nil {
		e.argv = append([]Expr{recv}, e.Args...)
	}
	e.Changes = true
	e.emit = func(g *gen, a []string) string {
		fn := target(g)
		if recv != nil {
			fn, a = "("+a[0]+")."+name, a[1:]
		}
		return g.goReturn(s, name, pure, fn+"("+strings.Join(a, ", ")+")")
	}
	rs, hasErr := goResults(s)
	var ts []*Type
	for _, r := range rs {
		t := goType(r)
		if mayBeNil(r, hasErr, name) {
			t = optOf(t)
		}
		ts = append(ts, t)
	}
	if len(ts) > 8 {
		return c.err(e.pos, "", "`%s` returns too many values", full)
	}
	return packed(ts)
}

// goSelect finds a method or field of a Go value.
func goSelect(t types.Type, name string) types.Object {
	if !token.IsExported(name) {
		return nil
	}
	o, _, _ := types.LookupFieldOrMethod(t, true, nil, name)
	return o
}

// goMembers lists methods and fields for an error message.
func goMembers(t types.Type) string {
	var names []string
	ms := types.NewMethodSet(t)
	for i := 0; i < ms.Len(); i++ {
		if o := ms.At(i).Obj(); o.Exported() {
			names = append(names, o.Name())
		}
	}
	if p, ok := t.(*types.Pointer); ok {
		t = p.Elem()
	}
	if s, ok := t.Underlying().(*types.Struct); ok {
		for i := 0; i < s.NumFields(); i++ {
			if s.Field(i).Exported() {
				names = append(names, s.Field(i).Name())
			}
		}
	}
	sort.Strings(names)
	if len(names) > 25 {
		names = append(names[:25], "...")
	}
	return strings.Join(names, ", ")
}

func (c *checker) goMethod(e *Call, f *Field, t *Type) *Type {
	switch o := goSelect(t.Go, f.Name).(type) {
	case *types.Func:
		return c.goCall(e, o.Type().(*types.Signature), f.Name, f.Name, false, f.X, nil2)
	case *types.Var:
		return c.callValue(e)
	}
	c.args(e)
	return c.err(f.NamePos, "it has: "+goMembers(t.Go), "the Go type `%s` has no method `%s`", goName(t.Go), f.Name)
}

func nil2(*gen) string { return "" }

func (c *checker) goField(e *Field, t *Type) *Type {
	switch o := goSelect(t.Go, e.Name).(type) {
	case *types.Var:
		e.goVar = o.Type()
		r := goType(o.Type())
		if mayBeNil(o.Type(), false, "") {
			r = optOf(r)
		}
		return r
	case *types.Func:
		return c.err(e.NamePos, "call it: `."+e.Name+"(...)`", "`%s` is a method", e.Name)
	}
	return c.err(e.NamePos, "it has: "+goMembers(t.Go), "the Go type `%s` has no field `%s`", goName(t.Go), e.Name)
}

// --- generated code ---

// imp returns the name under which the generated program imports a Go package.
func (g *gen) imp(path string) string {
	name := "go_" + strings.Map(func(r rune) rune {
		if r < 128 && isIdent(byte(r)) {
			return r
		}
		return '_'
	}, path)
	g.imported[path] = name
	return name
}

func (g *gen) goT(t types.Type) string {
	return types.TypeString(t, func(p *types.Package) string { return g.imp(p.Path()) })
}

// sameInGo reports whether a Go value is represented in the same way in Zepto.
func (g *gen) sameInGo(t types.Type) bool { return g.goT(types.Unalias(t)) == g.typ(goType(t)) }

// fromGo converts Go code of type t to the Zepto value.
func (g *gen) fromGo(t types.Type, x string) string {
	t = types.Unalias(t)
	zepto := goType(t)
	fn := func(t types.Type) string {
		return "func(x " + g.goT(t) + ") " + g.typ(goType(t)) + " { return " + g.fromGo(t, "x") + " }"
	}
	switch t := t.(type) {
	case *types.Basic:
		switch {
		case t.Info()&types.IsUnsigned != 0 && t.Kind() != types.Uint8 && t.Kind() != types.Uint16 && t.Kind() != types.Uint32:
			return "fromUint(uint64(" + x + "))"
		case !g.sameInGo(t):
			return g.typ(zepto) + "(" + x + ")"
		}
	case *types.Slice:
		switch {
		case zepto.K == kStr:
			return "string(" + x + ")"
		case g.sameInGo(t.Elem()):
			return "goList(" + x + ")"
		}
		return "goListMap(" + x + ", " + fn(t.Elem()) + ")"
	case *types.Array:
		return "func() " + g.typ(zepto) + " { a := " + x + "; return " + g.fromGo(types.NewSlice(t.Elem()), "a[:]") + " }()"
	case *types.Map:
		if zepto.K == kMap {
			return "goMap(" + x + ", " + fn(t.Key()) + ", " + fn(t.Elem()) + ")"
		}
	case *types.Named:
		if _, ok := t.Underlying().(*types.Struct); ok {
			return "addr(" + x + ")"
		}
	case *types.Signature:
		var ps, as []string
		for i := 0; i < t.Params().Len(); i++ {
			p := t.Params().At(i).Type()
			ps = append(ps, fmt.Sprintf("a%d %s", i, g.typ(goType(p))))
			as = append(as, g.toGoCode(p, goType(p), fmt.Sprintf("a%d", i)))
		}
		if t.Variadic() {
			as[len(as)-1] += "..."
		}
		saved := g.lines
		g.lines = nil
		r := g.goReturn(t, "New", false, x+"("+strings.Join(as, ", ")+")")
		body := strings.Join(g.lines, "\n")
		g.lines = saved
		if prune(zepto.Ret).K == kVoid {
			return "func(" + strings.Join(ps, ", ") + ") {\n" + body + "\n" + r + "\n}"
		}
		return "func(" + strings.Join(ps, ", ") + ") " + g.typ(zepto.Ret) + " {\n" + body + "\nreturn " + r + "\n}"
	}
	return x
}

// toGoCode converts a Zepto value of type from (the plain type that fits t) to Go.
func (g *gen) toGoCode(t types.Type, from *Type, x string) string {
	t = types.Unalias(t)
	from = prune(from)
	fn := func(t types.Type, from *Type) string {
		return "func(x " + g.typ(from) + ") " + g.goT(t) + " { return " + g.toGoCode(t, from, "x") + " }"
	}
	if from.K == kGo {
		if _, ok := t.Underlying().(*types.Struct); ok { // structs are pointers here
			return "*" + x
		}
		return x
	}
	if n, ok := t.(*types.Named); ok {
		return g.goT(n) + "(" + g.toGoCode(n.Underlying(), from, x) + ")"
	}
	switch t := t.(type) {
	case *types.Basic:
		switch {
		case from.K == kInt && t.Kind() != types.Int && t.Kind() != types.Int64:
			return "sized[" + g.goT(t) + "](" + x + ")"
		case g.goT(t) != g.typ(from):
			return g.goT(t) + "(" + x + ")"
		}
	case *types.Slice:
		switch {
		case from.K == kStr:
			return "[]byte(" + x + ")"
		case g.goT(t.Elem()) == g.typ(from.Args[0]):
			return x + ".a"
		}
		return "toGoList(" + x + ", " + fn(t.Elem(), from.Args[0]) + ")"
	case *types.Array:
		return "[" + fmt.Sprint(t.Len()) + "]" + g.goT(t.Elem()) + "(" + g.toGoCode(types.NewSlice(t.Elem()), from, x) + ")"
	case *types.Map:
		return "toGoMap(" + x + ", " + fn(t.Key(), from.Args[0]) + ", " + fn(t.Elem(), from.Args[1]) + ")"
	case *types.Signature:
		return g.callback(t, from, x)
	}
	return x
}

// callback wraps a Zepto function for Go. It takes the lock, because Go may call it from any
// thread, and turns a failure into the error result if there is one.
func (g *gen) callback(s *types.Signature, f *Type, x string) string {
	var ps, as []string
	for i := 0; i < s.Params().Len(); i++ {
		p := s.Params().At(i).Type()
		ps = append(ps, fmt.Sprintf("a%d %s", i, g.goT(p)))
		as = append(as, g.fromGo(p, fmt.Sprintf("a%d", i)))
	}
	rs, hasErr := goResults(s)
	var names, outs []string
	for i, r := range rs {
		names = append(names, fmt.Sprintf("r%d", i))
		outs = append(outs, fmt.Sprintf("r%d %s", i, g.goT(r)))
	}
	head := "goLeave(); defer goEnter()\n" // back in Zepto, until the function returns
	if hasErr {
		outs = append(outs, "err error")
		head += "defer func() { if r := recover(); r != nil { err = goError(errorText(r)) } }()\n"
	}
	call := "f(" + strings.Join(as, ", ") + ")"
	switch len(rs) {
	case 0:
	case 1:
		call = "r0 = " + g.toGoCode(rs[0], f.Ret, call)
	default:
		call = "t := " + call
		for i, r := range rs {
			call += fmt.Sprintf("\n%s = %s", names[i], g.toGoCode(r, prune(f.Ret).Args[i], fmt.Sprintf("t.F%d", i)))
		}
	}
	return "func(f " + g.typ(f) + ") func(" + strings.Join(ps, ", ") + ") (" + strings.Join(outs, ", ") + ") { return func(" +
		strings.Join(ps, ", ") + ") (" + strings.Join(outs, ", ") + ") {\n" + head + call + "\nreturn\n} }(" + x + ")"
}

// goReturn writes a Go call and gives the Zepto value of its results.
func (g *gen) goReturn(s *types.Signature, name string, pure bool, call string) string {
	rs, hasErr := goResults(s)
	value := func(i int, x string) string {
		if mayBeNil(rs[i], hasErr, name) {
			return "goPtr(" + x + ")"
		}
		return g.fromGo(rs[i], x)
	}
	locked := g.callbacks && !pure
	if !locked && !hasErr && len(rs) <= 1 {
		if !pure {
			g.emit("flushOut()")
		}
		if len(rs) == 0 {
			return call
		}
		t := g.tmp() // a call must happen once and in its place, whatever is done with the value
		g.emit("%s := %s", t, call)
		return value(0, t)
	}
	if !pure {
		g.emit("flushOut()")
	}
	var names []string
	for i := range rs {
		names = append(names, g.tmp())
		if locked {
			g.emit("var %s %s", names[i], g.goT(rs[i]))
		}
	}
	vars := names
	if hasErr {
		vars = append(vars[:len(vars):len(vars)], g.tmp())
		if locked {
			g.emit("var %s error", vars[len(vars)-1])
		}
	}
	left := strings.Join(vars, ", ")
	switch {
	case locked && left == "":
		g.emit("func() { goEnter(); defer goLeave(); %s }()", call)
	case locked:
		g.emit("func() { goEnter(); defer goLeave(); %s = %s }()", left, call)
	default:
		g.emit("%s := %s", left, call)
	}
	if hasErr {
		e := vars[len(vars)-1]
		g.emit("if %s != nil { failGo(%s) }", e, e)
	}
	for _, n := range names {
		g.emit("_ = %s", n)
	}
	switch len(rs) {
	case 0:
		return ""
	case 1:
		return value(0, names[0])
	}
	var ts []*Type
	var xs []string
	for i := range rs {
		t := goType(rs[i])
		if mayBeNil(rs[i], hasErr, name) {
			t = optOf(t)
		}
		ts = append(ts, t)
		xs = append(xs, value(i, names[i]))
	}
	return "(" + g.typ(tupleOf(ts...)) + "{" + strings.Join(xs, ", ") + "})"
}

// anyFn returns Go code of a function that turns a Zepto value into what Go libraries expect in an `any`.
func (g *gen) anyFn(t *Type) string {
	t = prune(t)
	switch t.K {
	case kList:
		switch prune(t.Args[0]).K {
		case kInt, kFloat, kStr, kBool, kGo: // Go sees the list itself, so sort.Slice can sort it
			return "func(x " + g.typ(t) + ") any { return x.a }"
		}
		return "anyList(" + g.anyFn(t.Args[0]) + ")"
	case kMap:
		return "anyMap[" + g.typ(t.Args[0]) + "](" + g.anyFn(t.Args[1]) + ")"
	case kOpt:
		return "anyOpt(" + g.anyFn(t.Args[0]) + ")"
	case kTuple:
		var xs []string
		for i, a := range t.Args {
			xs = append(xs, fmt.Sprintf("%s(x.F%d)", g.anyFn(a), i))
		}
		return "func(x " + g.typ(t) + ") any { return []any{" + strings.Join(xs, ", ") + "} }"
	case kStruct:
		name := "any_" + t.Struct.Name
		if !g.helper[name] {
			g.helper[name] = true
			s := t.Struct
			g.queue = append(g.queue, func() {
				g.emit("func %s(x *S_%s) any { return map[string]any{", name, s.Name)
				for _, f := range s.Fields {
					g.emit("%q: %s(x.F_%s),", f.Name, g.anyFn(f.t), f.Name)
				}
				g.emit("} }")
			})
		}
		return name
	case kEnum, kSet, kFn:
		return "func(x " + g.typ(t) + ") any { return " + g.show(t) + "(x) }"
	}
	return "anyPlain[" + g.typ(t) + "]"
}
