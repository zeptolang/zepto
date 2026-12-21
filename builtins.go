package main

import (
	"fmt"
	"slices"
	"strings"
	"unicode/utf8"
)

// A built-in is described once: how its arguments are checked, its result type,
// and the Go code it becomes. In the code template, $0, $1, ... are the arguments.

func tmpl(format string, a []string) string {
	for i := len(a) - 1; i >= 0; i-- {
		format = strings.ReplaceAll(format, fmt.Sprintf("$%d", i), a[i])
	}
	return format
}

func (e *Call) code(format string) {
	e.emit = func(g *gen, a []string) string { return tmpl(format, a) }
}

var builtinNames = strings.Fields(`print eprint read_all read_lines read_line input exit fail
len range enumerate zip sorted reversed min max sum any all abs round divmod pow ord chr bytes list set str int float big bool map filter
parse_int parse_float sqrt floor ceil sin cos tan asin acos atan atan2 exp log log2 log10 isqrt gcd lcm hex bin oct
heappush heappop heapify trunc_div trunc_mod wrap64
args env read_file write_file append_file file_exists is_dir list_dir make_dir remove_file make_executable parse_json to_json
serve call hash_password check_password random_token now now_ms iso_time csv_rows csv_text quote_url today add_days days_between weekday unix_time sha256`)

func isBuiltin(n string) bool { return slices.Contains(builtinNames, n) }

func (c *checker) call(e *Call, want *Type) *Type {
	e.Impure = true // unless it turns out to be a built-in that only reads
	switch f := e.Fn.(type) {
	case *Ident:
		if s := c.lookup(f.Name); s != nil {
			if s.fn != nil && s.fn.Self && s.fn.owner == nil { // reported where it is declared
				c.args(e)
				return s.t.Ret
			}
			if s.fn != nil {
				f.Sym, f.t = s, s.t
				if c.bindArgs(e, s.fn.Params, "`"+f.Name+"`", nil) {
					goName := s.Go
					e.emit = func(g *gen, a []string) string { return goName + "(" + strings.Join(a, ", ") + ")" }
				}
				return s.t.Ret
			}
			if l, t := c.letOf[s], prune(s.t); l != nil && isBuiltin(f.Name) && t.K != kFn && t.K != kVar && t.K != kErr {
				c.args(e) // let max = 10 somewhere, and max(a, b) here
				return c.err(f.pos, fmt.Sprintf("`%s` is the global variable declared at %s, which takes the name from the built-in function: rename the variable", f.Name, c.place(l.Pat.Pos)), "%s is not a function", t)
			}
			return c.callValue(e)
		}
		if vs := c.variants[f.Name]; vs != nil {
			if t := c.types[f.Name]; t == nil || t.K != kStruct {
				if v := c.pick(vs, want, f.pos, f.Name); v != nil {
					return c.construct(e, v)
				}
				return tyErr
			}
		}
		if t := c.typeName(f); t != nil {
			if tableOf(t) != nil {
				c.args(e)
				return c.err(f.pos, "use `"+f.Name+".add(...)`", "`%s` is a table; its rows are made with `add`", f.Name)
			}
			if t.K == kStruct {
				s := t.Struct
				if s.Name == "Response" && s.Pos.Line == 0 { // Response(page(...)): a page is the text of an answer
					x := (*Expr)(nil)
					if body := e.named("body"); len(e.Args) > 0 {
						x = &e.Args[0]
					} else if body != nil {
						x = &body.X
					}
					if x != nil && c.check(*x, nil).K == kHtml {
						*x = &Conv{node: node{(*x).P(), tyStr}, X: *x, Kind: "text"}
						if len(e.Args) < 3 && e.named("type") == nil { // and its type is that of a page
							e.Named = append(e.Named, &NamedArg{Name: "type", X: &StrLit{node{(*x).P(), tyStr}, "text/html; charset=utf-8"}})
						}
					}
				}
				if c.bindArgs(e, s.Fields, "`"+s.Name+"`", nil) {
					e.emit = func(g *gen, a []string) string { return "(&S_" + s.Name + "{" + strings.Join(a, ", ") + "})" }
				}
				return t
			}
			c.args(e)
			return c.err(f.pos, "create a value with one of its variants", "`%s` is an enum", f.Name)
		}
		if isBuiltin(f.Name) {
			t := c.builtin(e, f.Name, want)
			// sorted(row.parts), enumerate, zip, min and the like hand on what is in the list they get, and a
			// function they are given may change it: then they get a copy of the part of the row.
			if hands := carries(t) || slices.ContainsFunc(e.argv, func(a Expr) bool { return a != nil && a.Type() != nil && prune(a.Type()).K == kFn }); hands {
				for _, a := range e.argv {
					for cv, ok := a.(*Conv); ok; cv, ok = a.(*Conv) {
						a = cv.X
					}
					if a != nil && rowField(a) != nil && a.Type() != nil && holdsParts(a.Type()) {
						unborrow(a)
					}
				}
			}
			return t
		}
		c.args(e)
		help := map[string]string{
			"println": "use `print(...)`", "printf": "use `print(f\"...\")`", "append": "use `xs.append(x)`", "panic": "use `fail(\"message\")`",
			"dict": "write `{}` or `{k: v}`", "format": "use an f-string", "Some": "a plain value converts to an optional by itself", "Ok": "return the value itself",
			"Err": "use `fail(\"message\")`", "type": "use `match`", "isinstance": "use `match`", "assert": "`assert` is a statement: write `assert condition` or `assert condition, \"message\"`", "next": "use a `for` loop",
			"deque": "a list is also a queue: `append` and `pop(0)`", "defaultdict": "use `m.get(k, default)` or `m.setdefault(k, default)`", "Counter": "use `m[k] = m.get(k, 0) + 1`",
			"trunc": "use `int(x)`", "copy": "use `x.copy()`", "open": "use `read_all()` for input", "string": "use `str(x)`", "tuple": "write `(a, b)`", "iter": "use a `for` loop",
			"mod": "use `%`", "frozenset": "use a tuple, or a string key",
		}[f.Name]
		if h := c.elsewhere(f.Name); h != "" {
			help = h
		} else if s := c.similar(f.Name); help == "" && s != "" {
			help = "did you mean `" + s + "`?"
		}
		return c.err(f.pos, help, "there is no function `%s`", f.Name)
	case *Field:
		if p := c.pkgOf(f.X); p != nil {
			return c.goPkgCall(e, p, f)
		}
		if t := c.typeName(f.X); t != nil {
			if tableOf(t) != nil && !slices.ContainsFunc(t.Struct.Methods, func(m *FnDecl) bool { return m.Name == f.Name && !m.Self }) {
				return c.tableCall(e, f, t)
			}
			if t.K == kEnum {
				for _, v := range t.Enum.Variants {
					if v.Name == f.Name {
						return c.construct(e, v)
					}
				}
			}
			for _, m := range methodsOf(t) {
				if m.Name == f.Name && !m.Self {
					return c.userMethod(e, t, m, nil)
				}
			}
			c.args(e)
			if t.K == kStruct && (f.Name == "new" || f.Name == "init") {
				return c.err(f.NamePos, "create it with `"+t.String()+"(...)`", "there is no `%s.%s`", t, f.Name)
			}
			return c.err(f.NamePos, "", "`%s` has no `%s` that can be called without a value", t, f.Name)
		}
		return c.method(e, f, want)
	}
	return c.callValue(e)
}

// args checks arguments whose types don't matter, after another error.
func (c *checker) args(e *Call) {
	for _, a := range e.Args {
		if _, ok := a.(*Lambda); !ok {
			c.check(a, nil)
		}
	}
}

// callValue calls a function stored in a variable, a field or returned by a call.
func (c *checker) callValue(e *Call) *Type {
	t := c.check(e.Fn, nil)
	if t.K == kVar {
		var ps []*Type
		for _, a := range e.Args {
			ps = append(ps, c.check(a, nil))
		}
		f := fnOf(newVar(), ps...)
		unify(t, f)
		t = f
	}
	if t.K != kFn {
		c.args(e)
		if t.K == kErr {
			return tyErr
		}
		return c.err(e.pos, "", "%s is not a function", t)
	}
	if len(e.Named) > 0 {
		return c.err(e.Named[0].Pos, "", "a function value takes no named arguments")
	}
	if len(e.Args) != len(t.Args) {
		c.args(e)
		return c.err(e.pos, "", "this function takes %d argument(s), not %d", len(t.Args), len(e.Args))
	}
	for i := range e.Args {
		c.checkTo(&e.Args[i], t.Args[i], fmt.Sprintf("argument %d", i+1))
	}
	e.argv = append([]Expr{e.Fn}, e.Args...)
	e.emit = func(g *gen, a []string) string { return a[0] + "(" + strings.Join(a[1:], ", ") + ")" }
	return t.Ret
}

// bindArgs matches plain and named arguments with parameters and fills in the defaults.
func (c *checker) bindArgs(e *Call, ps []*Param, what string, recv Expr) bool {
	out := make([]Expr, len(ps))
	var names []string
	for _, q := range ps {
		names = append(names, q.Name+": "+q.t.String())
	}
	sig := what + " takes (" + strings.Join(names, ", ") + ")"
	if len(e.Args) > len(ps) {
		c.args(e)
		c.err(e.Args[len(ps)].P(), sig, "too many arguments: %s takes %d, but %d are given", what, len(ps), len(e.Args))
		return false
	}
	copy(out, e.Args)
	ok := true
	for _, n := range e.Named {
		i := slices.IndexFunc(ps, func(q *Param) bool { return q.Name == n.Name })
		switch {
		case i < 0:
			c.err(n.Pos, sig, "%s has no parameter `%s`", what, n.Name)
			ok = false
		case out[i] != nil:
			c.err(n.Pos, "", "`%s` is given twice", n.Name)
			ok = false
		default:
			out[i] = n.X
		}
	}
	var missing []string
	for i, q := range ps {
		if out[i] == nil {
			if q.Def == nil {
				missing = append(missing, "`"+q.Name+"`")
				continue
			}
			out[i] = q.Def
			continue
		}
		name := "`" + q.Name + "`"
		if q.Name == "" {
			name = fmt.Sprintf("value %d", i+1)
		}
		c.checkTo(&out[i], q.t, name)
	}
	if len(missing) > 0 {
		c.err(e.pos, sig, "missing argument(s): %s", strings.Join(missing, ", "))
		return false
	}
	if recv != nil {
		out = append([]Expr{recv}, out...)
	}
	e.argv = out
	return ok
}

func (c *checker) construct(e *Call, v *Variant) *Type {
	if len(v.Fields) == 0 {
		c.err(e.pos, "write it without parentheses", "variant `%s` has no values", v.Name)
		return v.enum.t
	}
	if c.bindArgs(e, v.Fields, "`"+v.Name+"`", nil) {
		e.emit = func(g *gen, a []string) string {
			return "E_" + v.enum.Name + "(&" + variantStruct(v) + "{" + strings.Join(a, ", ") + "})"
		}
	}
	return v.enum.t
}

func methodsOf(t *Type) []*FnDecl {
	switch t.K {
	case kStruct:
		return t.Struct.Methods
	case kEnum:
		return t.Enum.Methods
	}
	return nil
}

func (c *checker) userMethod(e *Call, t *Type, m *FnDecl, recv Expr) *Type {
	e.method = m
	if c.bindArgs(e, m.Params, "`"+m.Name+"`", recv) {
		name := methodGo(m)
		e.emit = func(g *gen, a []string) string { return name + "(" + strings.Join(a, ", ") + ")" }
	}
	return m.t.Ret
}

func methodGo(m *FnDecl) string { return "m_" + m.owner.String() + "_" + m.Name }

// inRow is for a method that is called on a part of a row, such as row.tags.append(x) or row.by.get(k).
// If it changes the part, that is a change of the row: stored, and undone if the route fails. What
// it returns is a copy, like everything that is read out of a row.
func (e *Call) inRow(row *Field, changes bool) {
	inner, table := e.emit, tableOf(row.X.Type()).Name
	e.rowEmit, e.rowField, e.rowChanges = inner, row, changes
	if changes {
		e.Changes, e.Impure = true, true
	}
	e.emit = func(g *gen, a []string) string {
		r := ""
		if changes {
			r = g.expr(row.X)
			g.emit("T_%s.before(%s)", table, r)
		}
		s := inner(g, a)
		if k := prune(e.t).K; k == kVoid || k == kErr || k == kNever {
			if changes {
				g.emit("%s", s)
				s = ""
			}
		} else {
			cl, t := g.clone(e.t), prune(e.t)
			if e.method == nil && slices.Contains([]Kind{kList, kMap, kSet}, t.K) && g.clone(t.Args[len(t.Args)-1]) == "" {
				cl = "" // a built-in method makes a new list, map or set, and what is in this one cannot change
			}
			if cl != "" {
				s = cl + "(" + s + ")"
			}
			if changes {
				t := g.tmp()
				g.emit("%s := %s", t, s)
				s = t
			}
		}
		if changes {
			g.emit("T_%s.after(%s)", table, r)
		}
		return s
	}
}

// --- helpers for built-ins ---

// count checks the number of plain arguments and the names of the named ones.
func (c *checker) count(e *Call, name string, lo, hi int, named ...string) bool {
	if n := len(e.Args); n < lo || hi >= 0 && n > hi {
		want := fmt.Sprint(lo)
		if hi < 0 {
			want = fmt.Sprintf("at least %d", lo)
		} else if hi != lo {
			want = fmt.Sprintf("%d to %d", lo, hi)
		}
		c.args(e)
		c.err(e.pos, "", "`%s` takes %s argument(s), not %d", name, want, n)
		return false
	}
	for _, n := range e.Named {
		if !slices.Contains(named, n.Name) {
			help := ""
			if len(named) > 0 {
				help = "it takes: " + strings.Join(named, ", ")
			}
			c.err(n.Pos, help, "`%s` has no named argument `%s`", name, n.Name)
			return false
		}
	}
	return true
}

func (e *Call) named(n string) *NamedArg {
	for _, a := range e.Named {
		if a.Name == n {
			return a
		}
	}
	return nil
}

// keyFn checks key=...; the result is the key type.
func (c *checker) keyFn(e *Call, el *Type) (*Type, Expr) {
	n := e.named("key")
	if n == nil {
		c.needOrder(e.pos, el)
		return nil, nil
	}
	k := newVar()
	c.checkTo(&n.X, fnOf(k, el), "the key")
	c.needOrder(n.X.P(), k)
	return k, n.X
}

func (c *checker) needOrder(p Pos, t *Type) {
	if !ordered(t) {
		c.err(p, "give `key=x => ...` with a number, a string, or a tuple of these", "values of type %s have no order", t)
	}
}

func boolLit(b bool) Expr { return &BoolLit{node{t: tyBool}, b} }

func (c *checker) num(e *Expr) *Type {
	t := c.check(*e, nil)
	if t.K == kVar {
		unify(t, tyInt)
		return tyInt
	}
	if !t.numeric() && t.K != kErr {
		help := ""
		if t.K == kOpt {
			help = "it may be none: check `x != none` first, or use `x!`"
		}
		return c.err((*e).P(), help, "this must be a number, not %s", t)
	}
	return t
}

func (c *checker) sortArgs(e *Call, list Expr, el *Type, plain, keyed string) {
	k, kx := c.keyFn(e, el)
	rev := boolLit(false)
	if n := e.named("reverse"); n != nil {
		c.checkTo(&n.X, tyBool, "`reverse`")
		rev = n.X
	}
	e.sortsList = true
	top := func(g *gen) (string, string) { // see fast.go
		if e.top == nil {
			return "", ""
		}
		return "Top", ", " + g.expr(e.top)
	}
	if kx == nil {
		e.argv = []Expr{list, rev}
		e.emit = func(g *gen, a []string) string {
			t, n := top(g)
			return plain + t + "(" + a[0] + ", " + g.cmp(el) + ", " + a[1] + n + ")"
		}
		return
	}
	e.argv = []Expr{list, rev, kx}
	e.emit = func(g *gen, a []string) string {
		t, n := top(g)
		return keyed + t + "(" + a[0] + ", " + a[2] + ", " + g.cmp(k) + ", " + a[1] + n + ")"
	}
}

// --- built-in functions ---

func (c *checker) builtin(e *Call, name string, want *Type) *Type {
	if t, ok := c.serviceBuiltin(e, name); ok { // web.go
		return t
	}
	e.argv = e.Args
	e.Impure = slices.Contains([]string{"read_all", "read_lines", "read_line", "input", "heappop"}, name)
	e.Changes = slices.Contains([]string{"print", "read_all", "read_lines", "read_line", "input", "write_file", "append_file", "make_dir", "remove_file", "make_executable", "exit", "serve"}, name)
	e.freshList = slices.Contains([]string{"sorted", "list", "reversed"}, name)
	switch name {
	case "print", "eprint":
		if !c.count(e, name, 0, -1, "sep", "end") {
			return tyVoid
		}
		n := len(e.Args)
		for i := range e.Args {
			if t := c.check(e.Args[i], nil); t.K == kVoid || t.K == kFn {
				c.err(e.Args[i].P(), "", "this expression has no printable value")
			}
		}
		sep, end := Expr(&StrLit{node{t: tyStr}, " "}), Expr(&StrLit{node{t: tyStr}, "\n"})
		endFirst := false // they are computed in the order in which they are written
		for i, a := range e.Named {
			c.checkTo(&a.X, tyStr, "`"+a.Name+"`")
			if a.Name == "sep" {
				sep = a.X
			} else {
				end, endFirst = a.X, i == 0
			}
		}
		args := e.Args
		e.argv = append(slices.Clone(args), sep, end)
		if endFirst {
			e.argv = append(slices.Clone(args), end, sep)
		}
		fn := map[string]string{"print": "printOut", "eprint": "printErr"}[name]
		e.emit = func(g *gen, a []string) string {
			keep := func(i int) {
				if !simple(a[i]) {
					t := g.tmp()
					g.emit("%s := %s", t, a[i])
					a[i] = t
				}
			}
			if !simple(a[n]) || !simple(a[n+1]) { // they stand last, but Go would compute them first
				for i := 0; i < n; i++ {
					keep(i)
				}
			}
			if endFirst {
				if !simple(a[n+1]) {
					keep(n)
				}
				a[n], a[n+1] = a[n+1], a[n]
			}
			s := fn + "(" + a[n] + ", " + a[n+1]
			for i := 0; i < n; i++ {
				s += ", " + g.str(args[i].Type(), a[i])
			}
			return s + ")"
		}
		return tyVoid
	case "read_all", "read_lines", "read_line", "input":
		if name == "input" && len(e.Args) == 1 {
			return c.err(e.pos, "use `read_line()`", "`input` takes no prompt here")
		}
		c.count(e, name, 0, 0)
		e.code(name + "_()")
		return map[string]*Type{"read_all": tyStr, "read_lines": listOf(tyStr), "read_line": optOf(tyStr), "input": tyStr}[name]
	case "args", "env", "read_file", "write_file", "append_file", "file_exists", "is_dir", "list_dir", "make_dir", "remove_file", "make_executable":
		n := map[string]int{"args": 0, "write_file": 2, "append_file": 2}
		k, ok := n[name]
		if !ok {
			k = 1
		}
		res := map[string]*Type{"args": listOf(tyStr), "env": optOf(tyStr), "read_file": tyStr, "file_exists": tyBool, "is_dir": tyBool, "list_dir": listOf(tyStr)}[name]
		if res == nil {
			res = tyVoid
		}
		e.Impure = true
		if c.count(e, name, k, k) {
			for i := range e.Args {
				c.checkTo(&e.Args[i], tyStr, map[bool]string{true: "the text", false: "the name"}[i == 1])
			}
			fn := name
			if name == "args" || name == "env" {
				fn += "_"
			}
			e.emit = func(g *gen, a []string) string { return fn + "(" + strings.Join(a, ", ") + ")" }
		}
		return res
	case "parse_json":
		if !c.count(e, name, 1, 1) {
			return tyErr
		}
		c.checkTo(&e.Args[0], tyStr, "the JSON text")
		t := want
		if t == nil || prune(t).K == kVar {
			t = c.types["Json"]
		}
		if bad := jsonable(t, true, nil); bad != "" {
			return c.err(e.pos, "", "%s", bad)
		}
		e.emit = func(g *gen, a []string) string { return "parseJSON(" + a[0] + ", " + g.fromJSON(t) + ")" }
		return t
	case "to_json":
		if !c.count(e, name, 1, 2, "indent") {
			return tyStr
		}
		t := c.check(e.Args[0], nil)
		e.emit = func(g *gen, a []string) string {
			indent := "0"
			if len(a) > 1 {
				indent = a[1]
			}
			return "writeJSON(" + a[0] + ", " + g.toJSON(t) + ", " + indent + ")"
		}
		if n := e.named("indent"); n != nil {
			e.Args = append(e.Args, n.X)
		}
		if len(e.Args) > 1 {
			c.checkTo(&e.Args[1], tyInt, "`indent`")
		}
		e.argv = e.Args
		if bad := jsonable(t, false, nil); t.K != kVoid && bad != "" {
			c.err(e.Args[0].P(), "", "%s", bad)
		}
		return tyStr
	case "serve":
		if !c.count(e, name, 0, 0, "port", "data", "max_body", "host") {
			return tyNever
		}
		c.prog.callbacks = true
		e.argv = nil
		for _, q := range []struct {
			name string
			t    *Type
			def  Expr
		}{{"port", tyInt, nil}, {"data", tyStr, nil}, {"max_body", tyInt, intLit(1000000)}, {"host", tyStr, &StrLit{node{t: tyStr}, "127.0.0.1"}}} {
			x := q.def
			if n := e.named(q.name); n != nil {
				c.checkTo(&n.X, q.t, "`"+q.name+"`")
				x = n.X
			}
			if x == nil {
				return c.err(e.pos, "write `serve(port=8080, data=\"data\")`", "`serve` needs `%s`", q.name)
			}
			e.argv = append(e.argv, x)
		}
		e.code("serve_($0, $1, $2, $3)")
		return tyVoid
	case "call": // call(method, path, body=none, token="", headers={}) runs a route of the program, without a network
		// (body: a str is the text of the request, as a form or a file would be; any other value is sent as JSON)
		e.Impure, e.Changes = true, true
		res := c.types["Response"]
		if !c.count(e, name, 2, 5, "body", "token", "headers") {
			return tyErr
		}
		if len(c.prog.Routes) == 0 {
			c.args(e)
			return c.err(e.pos, "", "`call` runs a route, and the program has none")
		}
		if res == nil || res.K != kStruct || res.Struct.Pos.Line != 0 {
			c.args(e)
			return c.err(e.pos, "give the struct another name", "`call` answers with the built-in `Response`, but the program declares its own `Response`")
		}
		if c.fn.route {
			c.err(e.pos, "move what both need into a function, and call that", "a route cannot `call` a route")
		}
		c.checkTo(&e.Args[0], tyStr, "the method")
		c.checkTo(&e.Args[1], tyStr, "the path")
		opt := [3]Expr{} // body, token, headers
		copy(opt[:], e.Args[2:])
		for i, n := range []string{"body", "token", "headers"} {
			if a := e.named(n); a != nil && opt[i] != nil {
				return c.err(a.Pos, "", "`%s` is given twice", n)
			} else if a != nil {
				opt[i] = a.X
			}
		}
		var body *Type
		if opt[0] != nil && !isNone(opt[0]) {
			if body = c.check(opt[0], nil); body.K == kVoid {
				return c.err(opt[0].P(), "", "the body is missing: this expression has no value")
			} else if bad := jsonable(body, false, nil); bad != "" {
				return c.err(opt[0].P(), "", "%s", bad)
			}
		} else {
			opt[0] = &StrLit{node{t: tyStr}, ""}
		}
		if opt[1] == nil {
			opt[1] = &StrLit{node{t: tyStr}, ""}
		}
		if opt[2] == nil {
			opt[2] = &MapLit{node: node{pos: e.pos}}
		}
		c.checkTo(&opt[1], tyStr, "`token`")
		c.checkTo(&opt[2], mapOf(tyStr, tyStr), "`headers`")
		e.argv = append([]Expr{e.Args[0], e.Args[1]}, opt[:]...)
		e.emit = func(g *gen, a []string) string {
			if !g.helper["call_"] {
				g.helper["call_"] = true
				g.queue = append(g.queue, func() {
					g.emit("func call_(m, p, body, kind, token string, h *Map[string, string]) *S_Response { a := callRoute(m, p, body, kind, token, h); return &S_Response{F_body: a.body, F_status: a.status, F_type: a.kind, F_headers: a.headers} }")
				})
			}
			kind := `""` // of the body: a str is sent as it is, every other value as JSON
			if b := prune(body); body != nil && b.K == kStr {
				kind = `"text/plain; charset=utf-8"`
			} else if body != nil && b.K == kOpt && prune(b.Args[0]).K == kStr { // a str? that is none is no body
				t := g.tmp()
				g.emit("%s := %s", t, a[2])
				a[2], kind = t+".v", `map[bool]string{true: "text/plain; charset=utf-8"}[`+t+`.ok]`
			} else if body != nil {
				a[2], kind = "writeJSON("+a[2]+", "+g.toJSON(body)+", 0)", `"application/json"`
			}
			return fmt.Sprintf("call_(%s, %s, %s, %s, %s, %s)", a[0], a[1], a[2], kind, a[3], a[4])
		}
		return res
	case "sha256", "today", "add_days", "days_between", "weekday", "unix_time", "hash_password", "check_password", "random_token", "now", "now_ms", "iso_time", "csv_rows", "csv_text", "quote_url":
		sig := map[string][]*Type{"hash_password": {tyStr}, "check_password": {tyStr, tyStr}, "iso_time": {tyInt}, "csv_rows": {tyStr}, "csv_text": {listOf(listOf(tyStr))}, "quote_url": {tyStr}, "sha256": {tyStr}, "random_token": {tyInt},
			"add_days": {tyStr, tyInt}, "days_between": {tyStr, tyStr}, "weekday": {tyStr}, "unix_time": {tyStr}}[name]
		res := map[string]*Type{"check_password": tyBool, "days_between": tyInt, "weekday": tyInt, "unix_time": tyInt, "now": tyInt, "now_ms": tyInt, "csv_rows": listOf(listOf(tyStr))}[name]
		if res == nil {
			res = tyStr
		}
		if name == "random_token" && len(e.Args) == 0 {
			l := Expr(intLit(32))
			if n := e.named("length"); n != nil {
				l = n.X
			}
			e.Args, e.Named = []Expr{l}, nil
		}
		if c.count(e, name, len(sig), len(sig)) {
			for i := range e.Args {
				c.checkTo(&e.Args[i], sig[i], fmt.Sprintf("argument %d of `%s`", i+1, name))
			}
			e.argv = e.Args
			e.emit = func(g *gen, a []string) string { return name + "_(" + strings.Join(a, ", ") + ")" }
			if name == "hash_password" || name == "check_password" {
				c.releases(e) // web.go
			}
		}
		return res
	case "exit":
		if c.count(e, name, 0, 1) {
			e.code("exit_(0)")
			if len(e.Args) == 1 {
				c.checkTo(&e.Args[0], tyInt, "the exit code")
				e.code("exit_($0)")
			}
		}
		return tyNever
	case "fail":
		if len(e.Args) == 2 { // fail(404, "no such note")
			c.checkTo(&e.Args[0], tyInt, "the status")
			c.checkTo(&e.Args[1], tyStr, "the message")
			e.code("failStatus($0, $1)")
		} else if c.count(e, name, 1, 2) {
			c.checkTo(&e.Args[0], tyStr, "the message")
			e.code("fail($0)")
		}
		return tyNever
	case "len":
		if !c.count(e, name, 1, 1) {
			return tyInt
		}
		return c.length(e, e.Args[0])
	case "range":
		if c.count(e, name, 1, 3) {
			for i := range e.Args {
				c.checkTo(&e.Args[i], tyInt, "an argument of `range`")
			}
			e.rng = true
			e.code([]string{"rangeList(0, $0, 1)", "rangeList($0, $1, 1)", "rangeList($0, $1, $2)"}[len(e.Args)-1])
		}
		return listOf(tyInt)
	case "enumerate":
		if !c.count(e, name, 1, 2, "start") {
			return listOf(tyErr)
		}
		el := c.asList(&e.Args[0], nil)
		start := Expr(&IntLit{node{t: tyInt}, bigZero})
		if len(e.Args) == 2 {
			start = e.Args[1]
		}
		if n := e.named("start"); n != nil {
			start = n.X
		}
		c.checkTo(&start, tyInt, "`start`")
		e.argv = []Expr{e.Args[0], start}
		e.enum = true
		e.code("enumerate($0, $1)")
		return listOf(tupleOf(tyInt, el))
	case "zip":
		if !c.count(e, name, 2, 3) {
			return listOf(tyErr)
		}
		var ts []*Type
		for i := range e.Args {
			ts = append(ts, c.asList(&e.Args[i], nil))
		}
		e.code(map[int]string{2: "zip2($0, $1)", 3: "zip3($0, $1, $2)"}[len(ts)])
		return listOf(tupleOf(ts...))
	case "map", "filter":
		if !c.count(e, name, 2, 2) {
			return listOf(tyErr)
		}
		el := c.asList(&e.Args[1], nil)
		r := tyBool
		if name == "map" {
			r = newVar()
		}
		c.checkTo(&e.Args[0], fnOf(r, el), "the function")
		e.code(name + "List($0, $1)")
		if name == "map" && prune(r).K == kVoid {
			return listOf(c.err(e.Args[0].P(), "use a `for` loop", "this function returns nothing"))
		}
		if name == "map" {
			return listOf(r)
		}
		return listOf(el)
	case "sorted", "reversed":
		names := []string{"key", "reverse"}
		if name == "reversed" {
			names = nil
		}
		if !c.count(e, name, 1, 1, names...) {
			return listOf(tyErr)
		}
		var w *Type
		if want != nil && want.K == kList {
			w = prune(want.Args[0])
			if w.K == kVar {
				w = nil
			}
		}
		_ = w
		el := c.asList(&e.Args[0], nil)
		if name == "reversed" {
			e.code("reversed($0)")
		} else {
			c.sortArgs(e, e.Args[0], el, "sorted", "sortedBy")
		}
		return listOf(el)
	case "min", "max":
		return c.minmax(e, name)
	case "sum":
		if !c.count(e, name, 1, 2) {
			return tyErr
		}
		el := c.asList(&e.Args[0], nil)
		if el = prune(el); el.K == kVar {
			unify(el, tyInt)
			el = tyInt
		}
		if el.K == kErr {
			return tyErr
		}
		if !el.numeric() {
			help := ""
			if el.K == kStr {
				help = "use `\"\".join(xs)`"
			} else if el.K == kBool {
				help = "use `len([x for x in xs if ...])` or `sum([1 for ...])`"
			}
			return c.err(e.pos, help, "`sum` needs numbers, not %s", el)
		}
		f := map[Kind]string{kInt: "sumInt", kFloat: "sumFloat", kBig: "sumBig"}[el.K]
		e.code(f + "($0)")
		if len(e.Args) == 2 {
			c.checkTo(&e.Args[1], el, "the start value")
			e.code(map[Kind]string{kInt: "iadd(sumInt($0), $1)", kFloat: "sumFloatFrom($0, $1)", kBig: "bigAdd(sumBig($0), $1)"}[el.K])
		}
		return el
	case "any", "all":
		if c.count(e, name, 1, 1) {
			if el := c.asList(&e.Args[0], nil); !unify(el, tyBool) {
				c.err(e.pos, "write `"+name+"([condition for x in xs])`", "`%s` needs bools, not %s", name, el)
			}
			e.code(name + "Of($0)")
		}
		return tyBool
	case "abs":
		if !c.count(e, name, 1, 1) {
			return tyErr
		}
		t := c.num(&e.Args[0])
		e.code(map[Kind]string{kInt: "iabs($0)", kFloat: "math.Abs($0)", kBig: "bigAbs($0)"}[t.K])
		return t
	case "round":
		if !c.count(e, name, 1, 2) {
			return tyErr
		}
		t := c.num(&e.Args[0])
		if len(e.Args) == 2 && (t.K == kInt || t.K == kBig) { // round(1250, -2) is 1200
			c.checkTo(&e.Args[1], tyInt, "the number of digits")
			e.code(map[Kind]string{kInt: "roundIntTo($0, $1)", kBig: "bigRoundTo($0, $1)"}[t.K])
			return t
		}
		if len(e.Args) == 2 {
			c.conv(&e.Args[0], tyFloat, "the number")
			c.checkTo(&e.Args[1], tyInt, "the number of digits")
			e.code("roundTo($0, $1)")
			return tyFloat
		}
		if t.K == kFloat {
			e.code("roundInt($0)")
			return tyInt
		}
		e.code("$0")
		return t
	case "floor", "ceil":
		if c.count(e, name, 1, 1) {
			c.checkTo(&e.Args[0], tyFloat, "the argument")
			e.code("floatToInt(math." + strings.Title(name) + "($0))")
		}
		return tyInt
	case "divmod", "trunc_div", "trunc_mod", "gcd", "lcm":
		if !c.count(e, name, 2, 2) {
			return tyErr
		}
		a, b := c.num(&e.Args[0]), c.num(&e.Args[1])
		t := join(a, b)
		if a.K == kErr || b.K == kErr {
			return tyErr
		}
		if t == nil || t.K == kFloat {
			return c.err(e.pos, "", "`%s` needs two integers, not %s and %s", name, a, b)
		}
		c.conv(&e.Args[0], t, "")
		c.conv(&e.Args[1], t, "")
		pre := "i"
		if t.K == kBig {
			pre = "big"
		}
		fn := map[string]string{"divmod": "DivMod", "trunc_div": "Quo", "trunc_mod": "Rem", "gcd": "GCD", "lcm": "LCM"}[name]
		e.code(pre + fn + "($0, $1)")
		if name == "divmod" {
			return tupleOf(t, t)
		}
		return t
	case "pow":
		if !c.count(e, name, 2, 3) {
			return tyErr
		}
		if len(e.Args) == 2 {
			b := &Binary{node: node{pos: e.pos}, Op: "**", L: e.Args[0], R: e.Args[1]}
			t := c.check(b, want)
			e.argv = []Expr{b}
			e.code("$0")
			return t
		}
		t := tyInt
		for i := range e.Args {
			if a := c.num(&e.Args[i]); a.K == kBig {
				t = tyBig
			}
		}
		for i := range e.Args {
			c.conv(&e.Args[i], t, "an argument of `pow`")
		}
		e.code(map[Kind]string{kInt: "ipowMod($0, $1, $2)", kBig: "bigPowMod($0, $1, $2)"}[t.K])
		return t
	case "ord", "chr":
		if !c.count(e, name, 1, 1) {
			return map[string]*Type{"ord": tyInt, "chr": tyStr}[name]
		}
		e.code(name + "($0)")
		if name == "ord" {
			c.checkTo(&e.Args[0], tyStr, "the character")
			if l, ok := e.Args[0].(*StrLit); ok && utf8.RuneCountInString(l.V) == 1 && utf8.ValidString(l.V) {
				r, _ := utf8.DecodeRuneInString(l.V) // ord("{") is a constant
				e.emit = func(*gen, []string) string { return fmt.Sprintf("int(%d)", r) }
			}
			return tyInt
		}
		c.checkTo(&e.Args[0], tyInt, "the code point")
		return tyStr
	case "bytes":
		if c.count(e, name, 1, 1) {
			c.checkTo(&e.Args[0], listOf(tyInt), "the bytes")
			e.code("bytes_($0)")
		}
		return tyStr
	case "hex", "bin", "oct":
		if c.count(e, name, 1, 1) {
			c.checkTo(&e.Args[0], tyInt, "the number")
			e.code(name + "($0)")
		}
		return tyStr
	case "list", "set":
		if !c.count(e, name, 0, 1) {
			return tyErr
		}
		k := map[string]Kind{"list": kList, "set": kSet}[name]
		if len(e.Args) == 0 {
			t := &Type{K: k, Args: []*Type{newVar()}}
			if want != nil && want.K == k {
				t = want
			}
			e.emit = func(g *gen, a []string) string { return g.empty(t) }
			return t
		}
		el := c.asList(&e.Args[0], nil)
		if k == kSet {
			c.key(e.pos, el)
			e.code("setFrom($0)")
			return setOf(el)
		}
		e.code("$0.copy()")
		return listOf(el)
	case "str":
		if c.count(e, name, 1, 1) {
			t := c.check(e.Args[0], nil)
			if t.K == kVoid || t.K == kFn {
				c.err(e.pos, "", "this expression has no printable value")
			}
			arg := e.Args[0]
			e.emit = func(g *gen, a []string) string { return g.str(arg.Type(), a[0]) }
		}
		return tyStr
	case "bool":
		if c.count(e, name, 1, 1) {
			t := c.check(e.Args[0], nil)
			code := map[Kind]string{kInt: "($0 != 0)", kFloat: "($0 != 0)", kBig: "($0.Sign() != 0)", kBool: "$0", kStr: "($0 != \"\")", kList: "($0.len() > 0)", kMap: "($0.len() > 0)", kSet: "($0.len() > 0)", kOpt: "$0.ok"}[t.K]
			if code == "" && t.K != kErr {
				c.err(e.pos, "", "cannot convert %s to bool", t)
			}
			e.code(code)
		}
		return tyBool
	case "int", "float", "big":
		return c.number(e, name)
	case "parse_int", "parse_float":
		if c.count(e, name, 1, 1) {
			c.checkTo(&e.Args[0], tyStr, "the argument")
			e.code(name + "($0)")
		}
		return optOf(map[string]*Type{"parse_int": tyInt, "parse_float": tyFloat}[name])
	case "wrap64":
		if c.count(e, name, 1, 1) {
			c.checkTo(&e.Args[0], tyBig, "the argument")
			e.code("wrap64($0)")
		}
		return tyInt
	case "isqrt":
		if !c.count(e, name, 1, 1) {
			return tyErr
		}
		t := c.num(&e.Args[0])
		if t.K == kFloat {
			return c.err(e.pos, "use `sqrt`", "`isqrt` needs an integer")
		}
		e.code(map[Kind]string{kInt: "isqrt($0)", kBig: "bigSqrt($0)"}[t.K])
		return t
	case "sqrt", "sin", "cos", "tan", "asin", "acos", "atan", "exp", "log2", "log10", "atan2":
		n := 1
		if name == "atan2" {
			n = 2
		}
		if c.count(e, name, n, n) {
			for i := range e.Args {
				c.checkTo(&e.Args[i], tyFloat, "the argument")
			}
			fn := "math." + strings.Title(name)
			switch {
			case name == "sqrt":
				e.code("fsqrt($0)")
			case n == 2:
				e.code(fmt.Sprintf("math2(%q, %s, $0, $1)", name, fn))
			default: // a result that is not a number, or too large, is an error as in Python
				e.code(fmt.Sprintf("math1(%q, %s, $0)", name, fn))
			}
		}
		return tyFloat
	case "log":
		if c.count(e, name, 1, 2) {
			for i := range e.Args {
				c.checkTo(&e.Args[i], tyFloat, "the argument")
			}
			e.code([]string{`math1("log", math.Log, $0)`, `fdiv(math1("log", math.Log, $0), math1("log", math.Log, $1))`}[len(e.Args)-1])
		}
		return tyFloat
	case "heappush", "heappop", "heapify":
		n := 1
		if name == "heappush" {
			n = 2
		}
		if !c.count(e, name, n, n) {
			return tyErr
		}
		t := c.check(e.Args[0], nil)
		el := newVar()
		if !unify(t, listOf(el)) {
			return c.err(e.Args[0].P(), "", "`%s` works on a list, not on %s", name, t)
		}
		if rowField(e.Args[0]) != nil { // the argument would be a copy, and the change lost
			c.err(e.Args[0].P(), "take it out, change it and put it back: `let h = row.heap`, `"+name+map[int]string{1: "(h)", 2: "(h, x)"}[n]+"`, `row.heap = h`",
				"`%s` changes its list, but a list of a row is changed through the row", name)
		}
		if n == 2 {
			c.checkTo(&e.Args[1], el, "the new element")
		}
		c.needOrder(e.pos, el)
		e.emit = func(g *gen, a []string) string {
			return name + "(" + strings.Join(append(slices.Clone(a), g.cmp(el)), ", ") + ")"
		}
		if name == "heappop" {
			return el
		}
		return tyVoid
	}
	panic("builtin " + name)
}

func (c *checker) length(e *Call, x Expr) *Type {
	e.isLen = true
	t := c.check(x, nil)
	borrow(x)
	if goBase(t) != nil {
		t = c.open(&x)
	}
	e.argv = []Expr{x}
	switch t.K {
	case kStr:
		e.code("len($0)")
	case kList, kMap, kSet:
		e.code("$0.len()")
	case kErr:
	case kOpt:
		c.err(x.P(), "check `x != none` first, or use `x!`", "this value may be none, so it has no length")
	default:
		c.err(x.P(), "", "%s has no length", t)
	}
	return tyInt
}

func (c *checker) minmax(e *Call, name string) *Type {
	if !c.count(e, name, 1, -1, "key", "default") {
		return tyErr
	}
	want := map[string]string{"min": "-1", "max": "1"}[name]
	var el *Type
	if len(e.Args) == 1 {
		el = c.asList(&e.Args[0], nil)
	} else {
		el = c.joinAll(refs(e.Args), nil, "the arguments")
		if el.K == kErr {
			return tyErr
		}
		if e.named("key") == nil && (el.K == kInt || el.K == kStr || el.K == kFloat) {
			e.emit = func(g *gen, a []string) string { return name + "(" + strings.Join(a, ", ") + ")" }
			return el
		}
		l := &ListLit{node{e.pos, listOf(el)}, e.Args}
		e.Args = []Expr{l}
	}
	k, kx := c.keyFn(e, el)
	argv := []Expr{e.Args[0]}
	def := ""
	if n := e.named("default"); n != nil {
		c.checkTo(&n.X, el, "the default")
		argv = append(argv, n.X)
		def = ", $1"
	}
	if kx == nil {
		e.emit = func(g *gen, a []string) string {
			return tmpl("best($0, "+want+", "+g.cmp(el)+def+")", a)
		}
	} else {
		argv = append(argv, kx)
		i := len(argv) - 1
		e.emit = func(g *gen, a []string) string {
			return tmpl("bestBy($0, "+want+fmt.Sprintf(", $%d, ", i)+g.cmp(k)+def+")", a)
		}
	}
	e.argv = argv
	return el
}

func (c *checker) number(e *Call, name string) *Type {
	res := map[string]*Type{"int": tyInt, "float": tyFloat, "big": tyBig}[name]
	if !c.count(e, name, 1, 2, "base") {
		return res
	}
	c.check(e.Args[0], nil)
	t := c.open(&e.Args[0])
	if n := e.named("base"); n != nil {
		e.Args = append(e.Args, n.X)
		e.argv = e.Args
	}
	if len(e.Args) == 2 {
		c.conv(&e.Args[0], tyStr, "the text")
		c.checkTo(&e.Args[1], tyInt, "the base")
		if name == "float" {
			return c.err(e.pos, "", "`float` takes one argument")
		}
		e.code(name + "Base($0, $1)")
		return res
	}
	if t.K == kVar {
		unify(t, tyStr)
		t = tyStr
	}
	code := map[string]map[Kind]string{
		"int":   {kInt: "$0", kFloat: "floatToInt($0)", kBig: "bigToInt($0)", kBool: "boolInt($0)", kStr: "strToInt($0)"},
		"float": {kInt: "float64($0)", kFloat: "$0", kBig: "bigToFloat($0)", kBool: "float64(boolInt($0))", kStr: "strToFloat($0)"},
		"big":   {kInt: "bigOf($0)", kFloat: "floatToBig($0)", kBig: "$0", kBool: "bigOf(boolInt($0))", kStr: "strToBig($0)"},
	}[name][t.K]
	if code == "" && t.K != kErr {
		help := ""
		if t.K == kOpt {
			help = "it may be none: check `x != none` first, or use `x!`"
		}
		c.err(e.pos, help, "cannot convert %s to %s", t, name)
	}
	e.code(code)
	return res
}

// --- built-in methods ---

var methodHints = map[string]string{
	"push": "use `append(x)`", "len": "use `len(x)`", "contains": "use `x in xs`", "has": "use `x in xs`", "includes": "use `x in xs`", "contains_key": "use `k in m`", "has_key": "use `k in m`",
	"first": "use `xs[0]`", "last": "use `xs[-1]`", "is_empty": "use `len(xs) == 0`", "isEmpty": "use `len(xs) == 0`",
	"map": "use a comprehension: `[f(x) for x in xs]`", "filter": "use a comprehension: `[x for x in xs if ...]`", "iter": "loop over it directly",
	"to_string": "use `str(x)`", "toString": "use `str(x)`", "popleft": "use `pop(0)`", "appendleft": "use `insert(0, x)`", "pop_front": "use `pop(0)`",
	"pop_back": "use `pop()`", "push_back": "use `append(x)`", "chars": "use `list(s)`, or loop over the string", "parse": "use `int(s)` or `parse_int(s)`",
	"to_int": "use `int(s)` or `parse_int(s)`", "format": "use an f-string", "enumerate": "use `enumerate(xs)`", "sum": "use `sum(xs)`", "sorted": "use `sorted(xs)`",
	"rev": "use `reversed(xs)`", "reversed": "use `reversed(xs)`", "substring": "use `s[a:b]`", "slice": "use `xs[a:b]`", "trim": "use `strip()`", "isnumeric": "use `isdigit()`",
	"encode": "use `bytes()`", "unwrap": "use `x!`", "unwrap_or": "use `x ?? default`", "sort_by": "use `xs.sort(key=x => ...)`", "to_list": "use `list(x)`", "clone": "use `copy()`",
	"length": "use `len(x)`", "size": "use `len(x)`", "toUpperCase": "use `upper()`", "toLowerCase": "use `lower()`", "to_upper": "use `upper()`", "to_lower": "use `lower()`",
	"entries": "use `items()`", "delete": "use `m.pop(k)`", "del": "use `m.pop(k)`", "charAt": "use `s[i]`", "indexOf": "use `s.find(x)`",
}

func (c *checker) method(e *Call, f *Field, want *Type) *Type {
	t := c.check(f.X, nil)
	name := f.Name
	if t.K == kVar {
		c.args(e)
		return c.err(f.X.P(), "give the variable a type when you declare it", "the type of this value is not known yet")
	}
	for _, m := range methodsOf(t) {
		if m.Name == name {
			if !m.Self {
				return c.err(f.NamePos, fmt.Sprintf("call it as `%s.%s(...)`", t, name), "`%s` has no `self` parameter", name)
			}
			return c.userMethod(e, t, m, f.X)
		}
	}
	if t.K == kStruct {
		if slices.ContainsFunc(t.Struct.Fields, func(q *Param) bool { return q.Name == name }) {
			return c.callValue(e)
		}
		if t.Struct.Table && name == "delete" && c.count(e, name, 0, 0) {
			e.argv = []Expr{f.X}
			e.Changes = true
			e.code("T_" + t.Struct.Name + ".remove($0)")
			return tyVoid
		}
		if t.Struct.Table && name == "copy" {
			return c.err(f.NamePos, "use a struct for changed copies", "a table row cannot be copied")
		}
		if name == "copy" && c.count(e, name, 0, 0) {
			e.argv = []Expr{f.X}
			e.code("copyStruct($0)")
			return t
		}
	}
	if t.K == kPartial {
		return c.partialMethod(e, f, t)
	}
	if t.K == kGo {
		if goSelect(t.Go, f.Name) != nil || goBase(t) == nil {
			return c.goMethod(e, f, t)
		}
		t = c.open(&f.X) // a method of the plain value, such as url.Values as a map
	}
	e.argv = append([]Expr{f.X}, e.Args...)
	e.Impure = name == "pop" || name == "setdefault"
	row := rowField(f.X)
	borrow(f.X)
	defer func() {
		if row != nil && e.emit != nil { // row.tags.append(x) changes the row
			e.inRow(row, changing[name])
		}
	}()
	var r *Type
	switch t.K {
	case kErr:
		c.args(e)
		return tyErr
	case kOpt:
		c.args(e)
		help := "check `x != none` first, or use `x!." + name + "(...)`"
		if h := methodHints[name]; strings.HasPrefix(name, "unwrap") {
			help = h
		}
		return c.err(f.NamePos, help, "this value may be none, so it has no method `%s`", name)
	case kStr:
		r = c.strMethod(e, name)
	case kList:
		r = c.listMethod(e, t, name)
	case kMap:
		r = c.mapMethod(e, t, name)
	case kSet:
		r = c.setMethod(e, t, name)
	}
	if r != nil {
		return r
	}
	c.args(e)
	help := methodHints[name]
	if help == "" && (t.K == kStruct || t.K == kEnum) {
		var ms []string
		for _, m := range methodsOf(t) {
			ms = append(ms, m.Name)
		}
		if len(ms) > 0 {
			help = "its methods are: " + strings.Join(ms, ", ")
		}
	}
	if help == "" {
		if l := methodNames[t.K]; l != "" {
			help = "the methods of " + map[Kind]string{kStr: "str", kList: "lists", kMap: "maps", kSet: "sets"}[t.K] + " are: " + l
		}
	}
	return c.err(f.NamePos, help, "%s has no method `%s`", t, f.Name)
}

var methodNames = map[Kind]string{
	kStr:  "split, strip, lstrip, rstrip, splitlines, join, replace, find, rfind, count, startswith, endswith, removeprefix, removesuffix, upper, lower, capitalize, isdigit, isalpha, isalnum, isspace, isupper, islower, ljust, rjust, center, zfill, partition, bytes",
	kList: "append, extend, insert, pop, remove, index, count, sort, reverse, copy, clear",
	kMap:  "get, keys, values, items, pop, setdefault, update, copy, clear",
	kSet:  "add, remove, discard, pop, update, union, intersection, difference, issubset, issuperset, copy, clear",
}

// strMethods maps a name to its argument types (s str, i int, l [str]; after ? optional) and result.
var strMethods = map[string][2]string{
	"split": {"?si", "l"}, "strip": {"?s", "s"}, "lstrip": {"?s", "s"}, "rstrip": {"?s", "s"}, "splitlines": {"", "l"}, "join": {"l", "s"},
	"replace": {"ss?i", "s"}, "find": {"s?i", "i"}, "rfind": {"s", "i"}, "count": {"s", "i"}, "startswith": {"s", "b"}, "endswith": {"s", "b"},
	"removeprefix": {"s", "s"}, "removesuffix": {"s", "s"}, "upper": {"", "s"}, "lower": {"", "s"}, "capitalize": {"", "s"}, "isdigit": {"", "b"}, "isalpha": {"", "b"},
	"isalnum": {"", "b"}, "isspace": {"", "b"}, "isupper": {"", "b"}, "islower": {"", "b"}, "ljust": {"i?s", "s"}, "rjust": {"i?s", "s"},
	"center": {"i?s", "s"}, "zfill": {"i", "s"}, "partition": {"s", "t"}, "bytes": {"", "n"},
}

func (c *checker) strMethod(e *Call, name string) *Type {
	m, ok := strMethods[name]
	if !ok {
		return nil
	}
	need, opt, _ := strings.Cut(m[0], "?")
	res := map[string]*Type{"s": tyStr, "i": tyInt, "b": tyBool, "l": listOf(tyStr), "n": listOf(tyInt), "t": tupleOf(tyStr, tyStr, tyStr)}[m[1]]
	if n := e.named("maxsplit"); n != nil && name == "split" && len(e.Args) == 1 && len(e.Named) == 1 { // s.split(",", maxsplit=1)
		e.Args, e.argv, e.Named = append(slices.Clone(e.Args), n.X), append(slices.Clone(e.argv), n.X), nil
	} else if n != nil && name == "split" && len(e.Args) == 0 {
		c.args(e)
		c.err(n.Pos, "give the separator too: `s.split(\" \", maxsplit=1)`", "`split` at any whitespace has no `maxsplit`")
		return res
	}
	if !c.count(e, name, len(need), len(need)+len(opt)) {
		return res
	}
	code := "str_" + name
	for i := range e.Args {
		a := &e.argv[i+1]
		switch (need + opt)[i] {
		case 's':
			c.checkTo(a, tyStr, fmt.Sprintf("argument %d of `%s`", i+1, name))
		case 'i':
			c.checkTo(a, tyInt, fmt.Sprintf("argument %d of `%s`", i+1, name))
		case 'l':
			if el := c.asList(a, nil); !unify(el, tyStr) {
				c.err((*a).P(), "write `sep.join([str(x) for x in xs])`", "`join` needs strings, not %s", el)
			}
		}
		if i >= len(need) {
			code += "_" // str_split, str_split_, str_split__: one function per number of arguments
		}
	}
	e.emit = func(g *gen, a []string) string { return code + "(" + strings.Join(a, ", ") + ")" }
	return res
}

func (c *checker) listMethod(e *Call, t *Type, name string) *Type {
	el := t.Args[0]
	arity := map[string][2]int{"append": {1, 1}, "extend": {1, 1}, "insert": {2, 2}, "pop": {0, 1}, "remove": {1, 1}, "index": {1, 1}, "count": {1, 1}, "sort": {0, 0}, "reverse": {0, 0}, "copy": {0, 0}, "clear": {0, 0}}
	n, ok := arity[name]
	if !ok {
		return nil
	}
	var named []string
	if name == "sort" {
		named = []string{"key", "reverse"}
	}
	if !c.count(e, name, n[0], n[1], named...) {
		return tyErr
	}
	a := func(i int) *Expr { return &e.argv[i] }
	switch name {
	case "append":
		c.checkTo(a(1), el, "the new element")
		e.code("$0.append($1)")
	case "extend":
		w := el
		if prune(el).K == kVar {
			w = nil
		}
		if got := c.asList(a(1), w); !unify(got, el) {
			c.err((*a(1)).P(), "", "cannot extend %s with elements of type %s", t, got)
		}
		e.code("$0.extend($1)")
	case "insert":
		c.checkTo(a(1), tyInt, "the position")
		c.checkTo(a(2), el, "the new element")
		e.code("$0.insert($1, $2)")
	case "pop":
		e.code("$0.pop()")
		if len(e.Args) == 1 {
			if l, ok := e.Args[0].(*IntLit); ok && l.V.Sign() == 0 {
				e.code("$0.popFront()")
			} else if ok && l.V.IsInt64() && l.V.Int64() == -1 {
				l.t = tyInt
			} else {
				e.code("$0.popAt($1)")
			}
			c.checkTo(a(1), tyInt, "the position")
		}
		return el
	case "remove", "index", "count":
		c.checkTo(a(1), el, "the argument")
		if !comparable_(el) {
			c.err(e.pos, "", "values of type %s cannot be compared", el)
		}
		fn := map[string]string{"remove": "listRemove", "index": "listIndex", "count": "listCount"}[name]
		e.emit = func(g *gen, a []string) string { return fn + "(" + a[0] + ", " + a[1] + ", " + g.eq(el) + ")" }
		if name != "remove" {
			return tyInt
		}
	case "sort":
		c.sortArgs(e, e.argv[0], el, "sortList", "sortListBy")
	case "copy":
		e.code("$0.copy()")
		return t
	default:
		e.code("$0." + name + "()")
	}
	return tyVoid
}

func (c *checker) mapMethod(e *Call, t *Type, name string) *Type {
	k, v := t.Args[0], t.Args[1]
	arity := map[string][2]int{"keys": {0, 0}, "values": {0, 0}, "items": {0, 0}, "get": {1, 2}, "pop": {1, 2}, "remove": {1, 1}, "setdefault": {2, 2}, "update": {1, 1}, "copy": {0, 0}, "clear": {0, 0}}
	n, ok := arity[name]
	if !ok {
		return nil
	}
	if !c.count(e, name, n[0], n[1]) {
		return tyErr
	}
	if len(e.Args) > 0 && name != "update" {
		c.checkTo(&e.argv[1], k, "the key")
	}
	if len(e.Args) > 1 {
		if name == "get" && isNone(e.Args[1]) { // m.get(k, none)
			e.argv = e.argv[:2]
			e.Args = e.Args[:1]
		} else {
			if prune(v).K == kVar {
				if c.check(e.argv[2], nil).K == kErr {
					return tyErr
				}
			}
			c.checkTo(&e.argv[2], v, "the default")
		}
	}
	args := make([]string, 0)
	for i := range e.Args {
		args = append(args, fmt.Sprintf("$%d", i+1))
	}
	e.code("$0." + name + "(" + strings.Join(args, ", ") + ")")
	switch name {
	case "keys":
		return listOf(k)
	case "values":
		return listOf(v)
	case "items":
		e.items = true
		e.code("mapItems($0)")
		return listOf(tupleOf(k, v))
	case "get":
		if len(e.Args) == 2 {
			e.code("$0.getOr($1, $2)")
			return v
		}
		if vt := prune(v); vt.K == kOpt { // a map of optionals: missing and none are the same
			e.emit = func(g *gen, a []string) string { return "flat(" + a[0] + ".get(" + a[1] + "))" }
			return v
		}
		return optOf(v)
	case "pop":
		if len(e.Args) == 2 {
			e.code("$0.popOr($1, $2)")
		}
		return v
	case "remove":
		e.code("$0.pop($1)")
		return tyVoid
	case "setdefault":
		return v
	case "update":
		c.checkTo(&e.argv[1], t, "the argument")
	case "copy":
		return t
	}
	return tyVoid
}

func (c *checker) setMethod(e *Call, t *Type, name string) *Type {
	el := t.Args[0]
	switch name {
	case "add", "remove", "discard":
		if c.count(e, name, 1, 1) {
			c.checkTo(&e.argv[1], el, "the element")
			e.code("$0." + name + "($1)")
		}
		return tyVoid
	case "update":
		if c.count(e, name, 1, 1) {
			if got := c.asList(&e.argv[1], nil); !unify(got, el) {
				c.err(e.pos, "", "cannot add elements of type %s to %s", got, t)
			}
			e.code("$0.update($1)")
		}
		return tyVoid
	case "union", "intersection", "difference", "issubset", "issuperset":
		if c.count(e, name, 1, 1) {
			c.checkTo(&e.argv[1], t, "the argument")
			e.code("$0." + name + "($1)")
		}
		if strings.HasPrefix(name, "iss") {
			return tyBool
		}
		return t
	case "copy", "clear", "pop":
		if c.count(e, name, 0, 0) {
			e.code("$0." + name + "()")
		}
		return map[string]*Type{"copy": t, "clear": tyVoid, "pop": el}[name]
	}
	return nil
}

// --- f-strings ---

type fmtSpec struct {
	fill  string
	align byte
	sign  byte
	alt   bool
	zero  bool
	width Expr // nil, or an int expression
	comma byte
	prec  Expr
	typ   byte
}

func (c *checker) fstr(parts []*FmtPart) {
	for _, q := range parts {
		if q.X == nil {
			continue
		}
		t := c.check(q.X, nil)
		if t.K == kVoid || t.K == kFn {
			c.err(q.X.P(), "", "this expression has no printable value")
			continue
		}
		if t.K == kErr || !q.Fmt {
			continue
		}
		t = c.open(&q.X)
		q.fs = c.spec(q, t)
	}
}

func (c *checker) spec(q *FmtPart, t *Type) *fmtSpec {
	// Replace nested {expressions} by \x00 so the text can be scanned.
	text := ""
	var holes []Expr
	for _, s := range q.Spec {
		if s.X == nil {
			text += s.Lit
			continue
		}
		c.checkTo(&s.X, tyInt, "a width or precision")
		holes = append(holes, s.X)
		text += "\x00"
	}
	r := []rune(text)
	i := 0
	peek := func(k int) rune {
		if i+k < len(r) {
			return r[i+k]
		}
		return -1
	}
	isAlign := func(x rune) bool { return x == '<' || x == '>' || x == '^' || x == '=' }
	num := func() Expr {
		if peek(0) == 0 {
			i++
			h := holes[0]
			holes = holes[1:]
			return h
		}
		n, any := int64(0), false
		for peek(0) >= '0' && peek(0) <= '9' {
			n, any = n*10+int64(peek(0)-'0'), true
			i++
		}
		if !any {
			return nil
		}
		return intLit(n)
	}
	s := &fmtSpec{fill: " "}
	filled := len(r) > 1 && isAlign(r[1])
	if filled {
		s.fill, s.align = string(r[0]), byte(r[1])
		i = 2
	} else if isAlign(peek(0)) {
		s.align = byte(r[0])
		i = 1
	}
	if x := peek(0); x == '+' || x == '-' || x == ' ' {
		s.sign = byte(x)
		i++
	}
	if peek(0) == '#' {
		s.alt = true
		i++
	}
	if peek(0) == '0' {
		s.zero = !filled // a fill that is written wins over the 0
		i++
	}
	s.width = num()
	if x := peek(0); x == ',' || x == '_' {
		s.comma = byte(x)
		i++
	}
	if peek(0) == '.' {
		i++
		if s.prec = num(); s.prec == nil {
			c.err(q.X.P(), "", "the format spec has no digits after `.`")
		}
	}
	if i < len(r) {
		s.typ = byte(r[i])
		i++
	}
	if i != len(r) || s.typ != 0 && !strings.ContainsRune("sdfFeEgG%xXobcn", rune(s.typ)) {
		c.err(q.X.P(), "the form is [fill][align][sign][0][width][,][.digits][type]", "bad format spec `%s`", strings.ReplaceAll(text, "\x00", "{}"))
		return nil
	}
	isInt := s.typ != 0 && strings.ContainsRune("dxXobcn", rune(s.typ))
	isFloat := s.typ != 0 && strings.ContainsRune("fFeEgG%", rune(s.typ))
	bad := ""
	switch t.K {
	case kInt:
		if s.typ == 's' {
			bad = "leave out the `s`"
		}
		if isFloat {
			wrap(&q.X, "float", tyFloat)
		} else if s.prec != nil {
			bad = "add `f` to print decimals"
		}
	case kBig:
		if isFloat { // as for int
			wrap(&q.X, "bigfloat", tyFloat)
		} else if s.typ == 's' || s.prec != nil {
			bad = "add `f` to print decimals"
		}
	case kFloat:
		if s.typ == 's' || isInt {
			bad = "use `int(x)` or `round(x)`, or the type `f`"
		}
	case kStr:
		if isInt || isFloat || s.sign != 0 || s.comma != 0 || s.align == '=' {
			bad = "this value is a str; convert it first"
		}
	case kBool:
		if isInt || isFloat {
			bad = "use `int(x)`"
		}
	case kOpt:
		bad = "this value may be none; check it first or use `x!`"
	default:
		bad = "use `str(x)`"
	}
	if bad != "" {
		c.err(q.X.P(), bad, "this format does not work for %s", t)
	}
	return s
}
