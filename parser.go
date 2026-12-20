package main

import (
	"fmt"
	"maps"
	"math/big"
	"slices"
	"strconv"
	"strings"
)

type parser struct {
	src      string // what the tokens were read from, if it is a whole file
	errs     []Diag // one for each declaration of the top level that could not be read
	asserts  map[int]*assertMemo
	toks     []Token
	i        int
	nl       []bool // top is true where newlines end statements
	noLambda bool   // inside a match guard, where "=>" belongs to the arm
	col      bool   // the next param is a table column, which may say `was old`
	lay      *layout
}

// layout is what the formatter needs to know about the tokens, by token number.
type layout struct {
	starts map[int]bool // first token of a statement, member or match arm
	blocks map[int]int  // "{" that opens a block, to its "}"
	kinds  map[int]string
	spaced map[int]bool // "(" of a route
	tight  map[int]bool // "=" of a named argument, ":" of a slice
	conds  map[int]cond // a if c else b, by its first token

	noParams map[int]bool // the path of a route that is written without ()
	calls    map[int]bool // "(" or "[" after `assert` where the line may also be a call of the program's own assert
}

// add takes over what another layout says about its tokens.
func (l *layout) add(m *layout) {
	for _, x := range [][2]map[int]bool{{l.starts, m.starts}, {l.spaced, m.spaced}, {l.tight, m.tight}, {l.calls, m.calls}} {
		maps.Copy(x[0], x[1])
	}
	maps.Copy(l.blocks, m.blocks)
	maps.Copy(l.kinds, m.kinds)
	maps.Copy(l.conds, m.conds)
}

type cond struct{ ifTok, elseTok, end int }

func newLayout() *layout {
	return &layout{starts: map[int]bool{}, blocks: map[int]int{}, kinds: map[int]string{}, spaced: map[int]bool{}, tight: map[int]bool{}, conds: map[int]cond{}, noParams: map[int]bool{}, calls: map[int]bool{}}
}

// at number of the next token, for the layout.
func (p *parser) idx() int { p.peek(); return p.i }

func (p *parser) begin() { p.lay.starts[p.idx()] = true }

func parse(src string) (*Program, *Diag) {
	prog, errs := parseFile(src, 0)
	if len(errs) > 0 {
		return nil, &errs[0]
	}
	return prog, nil
}

// parseFile parses one file of a program; its positions carry the number of the file. A declaration
// that cannot be read gives one error and is left out of the program.
func parseFile(src string, file int) (*Program, []Diag) {
	p := newParser(lex(src, Pos{1, 1, file}, false))
	p.src = src
	prog := p.program()
	prog.words = map[string]bool{}
	prog.mention(p.toks)
	return prog, p.errs
}

// mention notes the names that stand in the program, also inside f-strings, but not words in comments and texts.
func (p *Program) mention(toks []Token) {
	for i := range toks {
		if toks[i].Kind == tIdent {
			p.words[toks[i].Text] = true
		}
		p.mentionParts(toks[i].Parts)
	}
}

func (p *Program) mentionParts(parts []FPart) {
	for i := range parts {
		p.mention(parts[i].Toks)
		p.mentionParts(parts[i].Spec)
	}
}

// uses reports whether one of the names stands in the program.
func (p *Program) uses(names ...string) bool {
	return slices.ContainsFunc(names, func(n string) bool { return p.words[n] })
}

// add appends the declarations of another file. Every kind of declaration of the top level is listed
// here, and nowhere else.
func (p *Program) add(q *Program) {
	if p.words == nil {
		p.words = map[string]bool{}
	}
	maps.Copy(p.words, q.words)
	p.Imports = append(p.Imports, q.Imports...)
	p.Fns = append(p.Fns, q.Fns...)
	p.Structs = append(p.Structs, q.Structs...)
	p.Enums = append(p.Enums, q.Enums...)
	p.Types = append(p.Types, q.Types...)
	p.Lets = append(p.Lets, q.Lets...)
	p.Routes = append(p.Routes, q.Routes...)
	p.Drops = append(p.Drops, q.Drops...)
	p.Migrates = append(p.Migrates, q.Migrates...)
	p.Tests = append(p.Tests, q.Tests...)
	p.Everys = append(p.Everys, q.Everys...) // web.go
}

func newParser(toks []Token) *parser {
	return &parser{toks: toks, nl: []bool{true}, lay: newLayout()}
}

// --- token helpers ---

func (p *parser) significant() bool { return p.nl[len(p.nl)-1] }
func (p *parser) push(nl bool)      { p.nl = append(p.nl, nl) }
func (p *parser) pop()              { p.nl = p.nl[:len(p.nl)-1] }

func (p *parser) peek() *Token {
	if !p.significant() {
		p.skipNL()
	}
	if t := &p.toks[p.i]; t.Kind == tErr {
		panic(syntaxError{*t.Err})
	}
	return &p.toks[p.i]
}

func (p *parser) next() *Token {
	t := p.peek()
	if t.Kind != tEOF {
		p.i++
	}
	return t
}

func (p *parser) skipNL() {
	for p.toks[p.i].Kind == tNL {
		p.i++
	}
}

// after returns the k-th token after the current one, ignoring newlines.
func (p *parser) after(k int) *Token {
	p.peek()
	j := p.i
	for ; k > 0 && p.toks[j].Kind != tEOF; k-- {
		j++
		for p.toks[j].Kind == tNL {
			j++
		}
	}
	return &p.toks[j]
}

func (t *Token) is(s string) bool {
	return (t.Kind == tOp || t.Kind == tKeyword) && t.Text == s
}

func (p *parser) at(s string) bool { return p.peek().is(s) }

func (p *parser) accept(s string) bool {
	if p.at(s) {
		p.next()
		return true
	}
	return false
}

func describe(t *Token) string {
	switch t.Kind {
	case tEOF:
		return "the end of the file"
	case tNL:
		return "the end of the line"
	case tStr, tFStr:
		return "a string"
	}
	return "`" + t.Text + "`"
}

func (p *parser) expect(s, where string) *Token {
	t := p.peek()
	if !t.is(s) {
		help := ""
		switch {
		case s == "{" && t.Kind == tOp && t.Text == ":":
			help = "blocks use braces: { ... }"
		case s == "{" && (t.Kind == tNL || t.Kind == tEOF):
			help = "the `{` stands on the same line, and nothing is declared without its body: `fn name() -> T { ... }`"
		case where == "" && strings.Contains(") ] }", s): // the bracket that it closes was read some time ago
			where = "to close the `" + map[string]string{")": "(", "]": "[", "}": "{"}[s] + "` before it"
			help = "close the bracket, or remove what stands in its way"
		default:
			help = "write `" + s + "` before " + describe(t)
		}
		if o := p.open(); o != nil && (s == ")" && o.is("(") || s == "]" && o.is("[")) {
			help = fmt.Sprintf("the `%s` on line %d, column %d is not closed", o.Text, o.Pos.Line, o.Pos.Col)
		}
		failAt(t.Pos, help, "%s, found %s", strings.TrimSpace("expected `"+s+"` "+where), describe(t))
	}
	return p.next()
}

// open returns the bracket that is still open where the parser stands, if there is one.
func (p *parser) open() *Token {
	depth := 0
	for j := p.i - 1; j >= 0; j-- {
		switch t := &p.toks[j]; {
		case t.is(")") || t.is("]") || t.is("}"):
			depth++
		case t.is("(") || t.is("[") || t.is("{"):
			if depth == 0 {
				return t
			}
			depth--
		}
	}
	return nil
}

func (p *parser) ident(what string) *Token {
	t := p.peek()
	if t.Kind != tIdent {
		help := ""
		if t.Kind == tKeyword {
			help = "`" + t.Text + "` is a keyword; pick another name"
		}
		failAt(t.Pos, help, "expected %s, found %s", what, describe(t))
	}
	return p.next()
}

// continueLine moves to the next line if it starts with one of the given tokens.
func (p *parser) continueLine(starts ...string) {
	if p.toks[p.i].Kind != tNL {
		return
	}
	j := p.i
	for p.toks[j].Kind == tNL {
		j++
	}
	for _, s := range starts {
		if p.toks[j].is(s) {
			p.i = j
			return
		}
	}
}

// --- declarations ---

var foreign = map[string]string{
	"def": "functions are declared with `fn`", "func": "functions are declared with `fn`", "function": "functions are declared with `fn`",
	"class": "use `struct Name { field: type ... }`", "var": "use `let`", "const": "use `let`", "mut": "every variable can be changed; leave out `mut`",
	"import": "the common functions are built in; Go packages are imported with `import go \"net/http\"`", "from": "there is nothing to import: everything is built in", "use": "there is nothing to import: everything is built in",
	"pub": "there are no visibility modifiers", "static": "there is no `static`", "impl": "write methods inside the struct or enum body",
	"switch": "use `match x { value => ..., _ => ... }`", "raise": "use `fail(\"message\")`", "throw": "use `fail(\"message\")`",
	"except": "use `try { ... } catch e { ... }`", "pass": "write an empty block: { }", "loop": "use `while true { ... }`", "del": "",
	"True": "write `true`", "False": "write `false`", "None": "write `none`", "null": "write `none`",
	"interface": "there are no interfaces; use an enum", "trait": "there are no traits; use an enum", "lambda": "write `x => expression`",
	"global": "global variables can be changed directly", "nonlocal": "outer variables can be changed directly",
}

func (p *parser) program() *Program {
	prog := &Program{}
	for p.declaration(prog) {
	}
	return prog
}

// otherDecls start a declaration in other languages. Each is an error of its own.
var otherDecls = strings.Fields("def func function class impl interface trait pub static const var")

// declaration reads one declaration of the top level into prog; false at the end of the file. After a
// syntax error it goes on at the next line that starts a declaration in its first column: there is
// one error for each declaration that is broken, and none for what follows from it.
func (p *parser) declaration(prog *Program) (more bool) {
	start := p.i
	defer func() {
		if r := recover(); r != nil {
			se, ok := r.(syntaxError)
			if !ok {
				panic(r)
			}
			d, first := se.d, &p.toks[start]
			p.nl, p.noLambda, more = p.nl[:1], false, true
			// How the text is laid out says where the declaration ends: a `}` in the first column closes it,
			// and a word in the first column then starts something new. A body that is itself written in
			// the first column says nothing until its `}`.
			flat, closed := false, false
			for j := start + 1; p.toks[j].Kind != tEOF; j++ {
				if t := &p.toks[j]; t.Pos.Line > first.Pos.Line && t.Kind != tNL {
					flat = t.Pos.Col == 1 && !t.is("}") && p.toks[j-1].Kind == tNL && j >= 2 && p.toks[j-2].is("{")
					break
				}
			}
			for p.i = start + 1; p.toks[p.i].Kind != tEOF; p.i++ {
				t := &p.toks[p.i]
				after := t.Pos.Line > d.Pos.Line
				if t.Pos.Col != 1 {
					continue
				}
				if t.is("}") {
					closed = true
					continue
				}
				if t.Kind == tErr && after { // `@decorator` above a declaration is no part of the one before
					break
				}
				if t.Kind != tIdent && t.Kind != tKeyword {
					continue
				}
				decl := slices.Contains(declWords, t.Text) || slices.Contains(otherDecls, t.Text)
				if flat {
					if after && closed {
						break
					}
					continue
				}
				// the error is at a line that starts a new declaration, or beyond one: the one above has no end
				if !before(d.Pos, t.Pos) && decl && (closed || t.Text != "let") && slices.Contains(declWords, first.Text) {
					name := p.toks[start+1].Text
					if p.toks[start+1].Kind == tStr {
						name = strconv.Quote(name)
					} else if first.Text == "route" && p.toks[start+2].Kind == tStr {
						name += " " + strconv.Quote(p.toks[start+2].Text)
					}
					d = Diag{Pos: t.Pos, Msg: fmt.Sprintf("`%s %s` on line %d is not finished, but this line starts a new declaration", first.Text, name, first.Pos.Line),
						Help: "a `}` or `)` is missing above this line"}
					break
				}
				if after && (decl || closed) {
					break
				}
			}
			p.errs = append(p.errs, d)
		}
	}()
	for {
		p.skipNL()
		p.begin()
		t := p.peek()
		start = p.i
		switch {
		case t.Kind == tEOF:
			return false
		case t.Kind == tIdent && t.Text == "import" && p.after(1).Text == "go" && p.after(2).Kind == tStr:
			p.next()
			p.next()
			d := &ImportDecl{Pos: t.Pos, Path: p.next().Text}
			if p.peek().Text == "as" {
				p.next()
				d.Name = p.ident("a name for the package").Text
			}
			prog.Imports = append(prog.Imports, d)
		case t.is("fn"):
			prog.Fns = append(prog.Fns, p.fnDecl())
		case t.Kind == tIdent && t.Text == "table" && p.after(1).Kind == tIdent:
			prog.Structs = append(prog.Structs, p.tableDecl())
		case p.atDrop():
			prog.Drops = append(prog.Drops, p.dropDecl())
		case p.atMigrate():
			prog.Migrates = append(prog.Migrates, p.migrateDecl())
		case p.atEvery(): // web.go
			prog.Everys = append(prog.Everys, p.everyDecl())
		case t.Kind == tIdent && t.Text == "route" && p.after(1).Kind == tIdent && p.after(2).Kind == tStr:
			prog.Routes = append(prog.Routes, p.routeDecl())
		case t.Kind == tIdent && t.Text == "test" && (p.after(1).Kind == tStr || p.after(1).Kind == tFStr) && p.after(2).is("{"):
			p.next()
			if n := p.next(); n.Kind == tFStr {
				failAt(n.Pos, "write the name without `f` and without `{...}`: test \"name\" { ... }", "the name of a test is a plain string")
			} else {
				prog.Tests = append(prog.Tests, &TestDecl{Pos: t.Pos, Name: n.Text, Body: p.block("fn")})
			}
		case t.is("struct"):
			prog.Structs = append(prog.Structs, p.structDecl())
		case t.is("enum"):
			prog.Enums = append(prog.Enums, p.enumDecl())
		case t.Kind == tIdent && t.Text == "type" && p.after(1).Kind == tIdent:
			p.next()
			n := p.ident("a type name")
			p.expect("=", "after the type name")
			prog.Types = append(prog.Types, &TypeDecl{n.Pos, n.Text, p.typeExpr()})
		case t.is("let"):
			prog.Lets = append(prog.Lets, p.letStmt())
		default:
			if h := foreign[t.Text]; t.Kind == tIdent && h != "" {
				failAt(t.Pos, h, "unexpected `%s`", t.Text)
			}
			if t.Text == "main" {
				failAt(t.Pos, "`fn main()` is called automatically; remove this line", "statements must be inside a function")
			}
			if n := p.after(1); t.Kind == tIdent && (n.is("=") || n.is(":")) { // MAX = 100
				failAt(t.Pos, "a global is declared with `let "+t.Text+" = value`", "statements must be inside a function")
			}
			if t.Kind == tIdent && t.Text == "route" && p.after(1).Kind == tStr { // route "/z" () -> ...
				failAt(t.Pos, "write the method: `route GET \""+p.after(1).Text+"\" ...`", "a route needs its method")
			}
			failAt(t.Pos, "put it inside `fn main() { ... }`", "statements must be inside a function")
		}
		p.endStmt("")
	}
}

func (p *parser) endStmt(where string) {
	t := p.peek()
	if t.Kind == tNL || t.Kind == tEOF || t.is("}") {
		return
	}
	help := ""
	prev := p.toks[p.i-1]
	switch {
	case prev.Kind == tIdent && foreign[prev.Text] != "":
		failAt(prev.Pos, foreign[prev.Text], "unexpected `%s`", prev.Text)
	case prev.Kind == tIdent && prev.Text == "every" && (t.Kind == tInt || t.Kind == tStr || t.Kind == tIdent):
		help = "`every` stands at the top level, beside the functions, not inside one"
	case t.is(":") && prev.Kind == tIdent:
		help = "declare variables with `let name: type = value`"
	case t.is("++"):
		help = "use `+= 1`"
	case t.is("--"):
		help = "use `-= 1`"
	case t.is(".."):
		help = "use `range(a, b)`"
	case t.is("?"):
		help = "a conditional is written `if c { a } else { b }`; a default for an optional is `x ?? d`"
	case t.is("if"):
		help = "a conditional is written `if c { a } else { b }`"
	case t.is("::"):
		help = "use `.` instead of `::`"
	default:
		help = "the statement is complete before " + describe(t) + ": an operator is missing there, or what follows belongs on a new line"
	}
	failAt(t.Pos, help, "expected the end of the statement%s, found %s", where, describe(t))
}

func (p *parser) fnDecl() *FnDecl {
	pos := p.expect("fn", "").Pos
	n := p.ident("a function name")
	f := &FnDecl{Pos: pos, Name: n.Text}
	if p.at("<") || p.at("[") {
		failAt(p.peek().Pos, "write the function for the concrete type", "there are no generic functions")
	}
	p.expect("(", "after the function name")
	p.push(false)
	for !p.at(")") {
		t := p.ident("a parameter name")
		if t.Text == "self" && len(f.Params) == 0 && !f.Self {
			f.Self = true
			if p.accept(":") {
				p.typeExpr()
			}
		} else {
			f.Params = append(f.Params, p.param(t, true))
		}
		if !p.accept(",") {
			break
		}
	}
	p.expect(")", "after the parameters")
	p.pop()
	if p.accept("->") {
		f.Ret = p.typeExpr()
	} else if p.at(":") {
		failAt(p.peek().Pos, "write the result type as `-> T`", "unexpected `:`")
	}
	f.Body = p.block("fn")
	return f
}

func (p *parser) routeDecl() *RouteDecl {
	r := &RouteDecl{Pos: p.next().Pos}
	r.Method, r.Path = p.next().Text, p.next().Text
	if path := p.i - 1; p.at("->") || p.at("{") { // the same as (), which the formatter writes
		p.lay.noParams[path] = true
	} else {
		p.lay.spaced[p.idx()] = true
		p.expect("(", "after the path (write `()` if there are no parameters)")
		p.push(false)
		for !p.at(")") {
			r.Params = append(r.Params, p.param(p.ident("a parameter name"), true))
			if !p.accept(",") {
				break
			}
		}
		p.expect(")", "after the parameters")
		p.pop()
	}
	if p.accept("->") {
		if t := p.peek(); t.Kind == tInt {
			p.next()
			fmt.Sscan(t.Text, &r.Status)
			if r.Status < 100 || r.Status > 599 {
				failAt(t.Pos, "a status is a number from 100 to 599, such as 201", "`%s` is not an HTTP status", t.Text)
			}
		}
		if !p.at("{") || p.looksLikeType() {
			r.Ret = p.typeExpr()
		}
	}
	r.Body = p.block("fn")
	return r
}

// looksLikeType tells the map type in `-> 201 {str: int} {` from the body of the route.
func (p *parser) looksLikeType() bool {
	depth := 0
	for j := p.idx(); j < len(p.toks); j++ {
		switch t := &p.toks[j]; {
		case t.is("{"):
			depth++
		case t.is("}"):
			if depth--; depth == 0 {
				for j++; p.toks[j].is("?"); j++ {
				}
				return p.toks[j].is("{")
			}
		case t.Kind == tNL:
			return false
		}
	}
	return false
}

func (p *parser) param(t *Token, typed bool) *Param {
	q := &Param{Name: t.Text, Pos: t.Pos}
	col := p.col
	p.col = false
	if p.accept(":") {
		q.TE = p.typeExpr()
		if u := p.peek(); u.Kind == tIdent && u.Text == "unique" {
			p.next()
			q.Unique = true
		}
		if col {
			p.ref(q)
		}
		p.was(q, col, false)
	} else if typed {
		failAt(t.Pos, "write `"+t.Text+": type`", "`%s` needs a type", t.Text)
	}
	if typed && p.accept("=") {
		q.Def = p.expr()
		p.was(q, col, true)
	}
	return q
}

func (p *parser) members(add func(*Token), method func(*FnDecl)) {
	open := p.idx()
	p.expect("{", "after the name")
	p.push(true)
	for {
		p.skipNL()
		for p.accept(",") {
			p.skipNL()
		}
		if p.at("}") {
			break
		}
		p.begin()
		if p.at("fn") {
			method(p.fnDecl())
		} else {
			add(p.ident("a name"))
		}
		if t := p.peek(); t.Kind != tNL && !t.is(",") && !t.is("}") {
			failAt(t.Pos, "put a comma between the names, or each on its own line", "expected a comma or a new line, found %s", describe(t))
		}
	}
	p.pop()
	p.closeBlock(open, "members")
	p.expect("}", "")
}

func (p *parser) structDecl() *StructDecl {
	lo := p.idx()
	p.next()
	n := p.ident("a struct name")
	d := &StructDecl{Pos: n.Pos, Name: n.Text}
	defer func() { d.src = srcRange{p, lo, p.i} }()
	if p.at("<") {
		failAt(p.peek().Pos, "write the struct for the concrete type", "there are no generic structs")
	}
	p.members(func(t *Token) {
		if t.Text == "unique" && p.at("(") {
			d.Uniques = append(d.Uniques, p.uniqueDecl(t))
		} else {
			d.Fields = append(d.Fields, p.param(t, true))
		}
	}, func(f *FnDecl) { d.Methods = append(d.Methods, f) })
	return d
}

func (p *parser) uniqueDecl(t *Token) *UniqueDecl {
	u := &UniqueDecl{Pos: t.Pos}
	p.next()
	p.push(false)
	for !p.at(")") {
		n := p.ident("a column")
		u.Cols = append(u.Cols, &Ident{node: node{pos: n.Pos}, Name: n.Text})
		if !p.accept(",") {
			break
		}
	}
	p.expect(")", "after the columns")
	p.pop()
	return u
}

func (p *parser) enumDecl() *EnumDecl {
	p.next()
	n := p.ident("an enum name")
	d := &EnumDecl{Pos: n.Pos, Name: n.Text}
	p.members(func(t *Token) {
		v := &Variant{Pos: t.Pos, Name: t.Text, enum: d}
		if p.accept("(") {
			p.push(false)
			for !p.at(")") {
				// "name: type" or just "type"
				if p.peek().Kind == tIdent && p.after(1).is(":") {
					v.Fields = append(v.Fields, p.param(p.next(), true))
				} else {
					at := p.peek().Pos
					v.Fields = append(v.Fields, &Param{Pos: at, TE: p.typeExpr()})
				}
				if !p.accept(",") {
					break
				}
			}
			p.expect(")", "after the fields")
			p.pop()
		} else if p.at("=") {
			failAt(p.peek().Pos, "use a method with a `match` to give variants values", "variants have no numeric value")
		}
		d.Variants = append(d.Variants, v)
	}, func(f *FnDecl) { d.Methods = append(d.Methods, f) })
	return d
}

// --- types ---

func (p *parser) typeExpr() TypeExpr {
	t := p.peek()
	var te TypeExpr
	switch {
	case t.is("["):
		p.next()
		p.push(false)
		e := p.typeExpr()
		p.expect("]", "after the element type")
		p.pop()
		te = &GenType{sp{t.Pos}, "list", []TypeExpr{e}}
	case t.is("{"):
		p.next()
		p.push(false)
		k := p.typeExpr()
		if p.accept(":") {
			te = &GenType{sp{t.Pos}, "map", []TypeExpr{k, p.typeExpr()}}
		} else {
			te = &GenType{sp{t.Pos}, "set", []TypeExpr{k}}
		}
		p.expect("}", "after the type")
		p.pop()
	case t.is("("):
		p.next()
		p.push(false)
		var xs []TypeExpr
		for !p.at(")") {
			xs = append(xs, p.typeExpr())
			if !p.accept(",") {
				break
			}
		}
		p.expect(")", "after the tuple type")
		p.pop()
		if len(xs) == 1 {
			te = xs[0]
		} else {
			te = &GenType{sp{t.Pos}, "tuple", xs}
		}
	case t.is("fn"):
		p.next()
		p.expect("(", "after fn")
		p.push(false)
		f := &FnType{sp: sp{t.Pos}}
		for !p.at(")") {
			if p.peek().Kind == tIdent && p.after(1).is(":") {
				p.next()
				p.next()
			}
			f.Params = append(f.Params, p.typeExpr())
			if !p.accept(",") {
				break
			}
		}
		p.expect(")", "after the parameter types")
		p.pop()
		if p.accept("->") {
			f.Ret = p.typeExpr()
		}
		return f
	case t.Kind == tIdent && t.Text == "partial" && p.after(1).Kind == tIdent:
		p.next()
		return &PartialType{sp{t.Pos}, p.typeExpr()}
	case t.Kind == tIdent:
		p.next()
		if p.at("<") || p.at("[") {
			failAt(t.Pos, "types are written [T], {K: V}, {T}, (A, B) and T?", "`%s%s...` is not a Zepto type", t.Text, p.peek().Text)
		}
		name := t.Text
		if p.at(".") && p.after(1).Kind == tIdent { // a type of a Go package
			p.next()
			name += "." + p.next().Text
		}
		te = &NameType{sp{t.Pos}, name}
	default:
		help := ""
		if t.is("&") || t.is("*") {
			help = "there are no pointers: structs, lists, maps and sets are references already"
		}
		failAt(t.Pos, help, "expected a type, found %s", describe(t))
	}
	if p.toks[p.i].is("(") && p.toks[p.i-1].End == p.toks[p.i].Pos { // str(1..200)
		te = p.rule(te)
	}
	for {
		if p.at("?") {
			p.next()
			te = &GenType{sp{t.Pos}, "opt", []TypeExpr{te}}
		} else if p.at("??") {
			failAt(p.peek().Pos, "use a single ?", "an optional of an optional is not allowed")
		} else if p.at("|") && p.after(1).is("none") {
			failAt(p.peek().Pos, "write `T?`", "unexpected `|` in a type")
		} else {
			return te
		}
	}
}

// --- statements ---

// closeBlock records a block whose "}" is the next token.
func (p *parser) closeBlock(open int, kind string) {
	p.lay.blocks[open] = p.idx()
	p.lay.kinds[open] = kind
}

func (p *parser) block(kind string) *Block {
	open := p.idx()
	t := p.expect("{", "to open a block")
	saved := p.noLambda
	p.noLambda = false
	p.push(true)
	b := &Block{Pos: t.Pos}
	for {
		p.skipNL()
		if p.at("}") {
			break
		}
		if p.peek().Kind == tEOF {
			failAt(t.Pos, "the file ends before its `}`", "this { is not closed")
		}
		p.begin()
		b.Stmts = append(b.Stmts, p.stmt())
		p.endStmt("")
	}
	p.pop()
	p.closeBlock(open, kind)
	b.End = p.expect("}", "").Pos
	p.noLambda = saved
	return b
}

// attempt parses with f from token i, with a layout of its own, and puts the parser back as it was.
// It returns the token at which f stopped, or -1 and the syntax error that stopped it.
func (p *parser) attempt(i int, f func()) (end int, lay *layout, err *syntaxError) {
	at, saved, depth, noLambda := p.i, p.lay, len(p.nl), p.noLambda
	p.i, p.lay = i, newLayout()
	defer func() {
		if r := recover(); r != nil {
			se, ok := r.(syntaxError)
			if !ok {
				panic(r)
			}
			end, err = -1, &se
		}
		lay, p.i, p.lay, p.nl, p.noLambda = p.lay, at, saved, p.nl[:depth], noLambda
	}()
	f()
	return p.i, nil, nil
}

// assertStmt reads `assert x` and `assert x, "message"`, as in Python. `assert` is not a keyword: a
// line where it can only be a name is left alone. Before `(` or `[` it may be a function or a variable
// of the program, so the line is read both ways: the reading that gets further is taken, and if both
// get to the same place, the checker knows whether the program has its own `assert`.
func (p *parser) assertStmt() Stmt {
	start := p.i
	n := &p.toks[p.i+1]
	switch {
	case n.Kind == tOp && !strings.Contains("( [ { - ~", n.Text), n.Kind == tKeyword && strings.Contains("and or in else", n.Text), n.Kind == tNL, n.Kind == tEOF:
		return nil
	}
	m := p.asserts[start] // a statement inside one that is read twice is still read once
	if m == nil {
		m = &assertMemo{stmt: &AssertStmt{sp: sp{p.toks[start].Pos}}}
		if p.asserts == nil {
			p.asserts = map[int]*assertMemo{}
		}
		p.asserts[start] = m
		s := m.stmt
		m.end, m.lay, m.err = p.attempt(start+1, func() {
			s.X = p.expr()
			if p.accept(",") {
				s.Msg = p.expr()
			}
		})
		if n.is("(") || n.is("[") {
			if endCall, layCall, _ := p.attempt(start, func() { s.Call = p.simple() }); endCall >= m.end && endCall >= 0 {
				if endCall > m.end { // assert [0] = 5
					s.X, s.Msg = nil, nil
				}
				m.end, m.lay, m.err = endCall, layCall, nil
			} else {
				s.Call = nil
			}
		}
		if m.err == nil {
			m.lay.spaced[start+1] = s.X != nil && (s.Call == nil || n.Pos != p.toks[start].End) // as written, if it may be a call
			m.lay.calls[start+1] = s.X != nil && s.Call != nil
			if last := p.toks[m.end-1]; p.src != "" {
				lines := strings.Split(p.src[p.toks[start].Off:last.EndOff], "\n")
				for i := range lines {
					lines[i] = strings.TrimSpace(lines[i])
				}
				s.Text = strings.Join(lines, " ")
			} else { // inside an f-string
				s.Text = "assert"
			}
		}
	}
	if m.err != nil {
		panic(*m.err)
	}
	p.lay.add(m.lay)
	p.i = m.end
	return m.stmt
}

// assertMemo is what assertStmt found at a token.
type assertMemo struct {
	stmt *AssertStmt
	end  int
	lay  *layout
	err  *syntaxError
}

func (p *parser) stmt() Stmt {
	t := p.peek()
	s := sp{t.Pos}
	switch {
	case t.Kind == tIdent && t.Text == "assert":
		if a := p.assertStmt(); a != nil {
			return a
		}
	case t.is("let"):
		return p.letStmt()
	case t.is("while"):
		p.next()
		c := p.expr()
		return &WhileStmt{s, c, p.block("loop")}
	case t.is("for"):
		p.next()
		pat := p.letPat()
		p.expect("in", "after the loop variable")
		x := p.expr()
		return &ForStmt{s, pat, x, p.block("loop")}
	case t.is("return"):
		p.next()
		if n := p.peek(); n.Kind == tNL || n.Kind == tEOF || n.is("}") || n.is(",") {
			return &ReturnStmt{sp: s}
		}
		return &ReturnStmt{s, p.exprOrTuple()}
	case t.is("break"):
		p.next()
		return &BreakStmt{s}
	case t.is("continue"):
		p.next()
		return &ContinueStmt{s}
	case t.is("try"):
		p.next()
		ts := &TryStmt{sp: s, Body: p.block("try")}
		p.continueLine("catch")
		p.expect("catch", "after the try block")
		if p.at("(") {
			failAt(p.peek().Pos, "write `catch e { ... }`", "unexpected `(`")
		}
		if p.peek().Kind == tIdent {
			ts.Name = p.next().Text
		}
		ts.Catch = p.block("try")
		return ts
	case t.is("fn") && p.after(1).Kind == tIdent:
		return &FnStmt{s, p.fnDecl()}
	case t.is("struct") || t.is("enum") || t.Kind == tIdent && t.Text == "type" && p.after(1).Kind == tIdent && p.after(2).is("="):
		failAt(t.Pos, "move it out of the function", "`%s` must be at the top level of the file", t.Text)
	case t.is("{") && !p.looksLikeLiteral():
		return &BlockStmt{s, p.block("plain")}
	case t.Kind == tIdent && t.Text == "del" && p.after(1).Kind == tIdent:
		failAt(t.Pos, "use `m.pop(key)` or `xs.pop(i)`", "there is no `del`")
	case t.Kind == tIdent && foreign[t.Text] != "" && p.after(1).Kind != tOp:
		failAt(t.Pos, foreign[t.Text], "unexpected `%s`", t.Text)
	}
	return p.simple()
}

// looksLikeLiteral tells a map or set literal from a block at "{".
func (p *parser) looksLikeLiteral() bool {
	a, b := p.after(1), p.after(2)
	if a.is("-") && (b.Kind == tInt || b.Kind == tFloat) { // {-7: "x"}
		a, b = b, p.after(3)
	}
	if a.is("}") || (a.Kind == tStr || a.Kind == tInt || a.Kind == tFloat || a.Kind == tIdent) && b.is(":") {
		return true
	}
	if a.Kind != tStr && a.Kind != tInt && a.Kind != tFloat && a.Kind != tIdent || !b.is(",") {
		return false
	}
	depth := 0
	for j := p.idx() + 1; ; j++ { // { a, b = b, a } is a block: there is an assignment on its first line
		switch t := &p.toks[j]; {
		case t.Kind == tEOF, t.Kind == tNL && depth == 0 && p.toks[j-1].Kind != tOp, t.is("}") && depth == 0:
			return true
		case t.is("(") || t.is("[") || t.is("{"):
			depth++
		case t.is(")") || t.is("]") || t.is("}"):
			depth--
		case depth == 0 && t.Kind == tOp && strings.HasSuffix(t.Text, "=") && !slices.Contains([]string{"==", "!=", "<=", ">="}, t.Text):
			return false
		}
	}
}

func (p *parser) simple() Stmt {
	s := sp{p.peek().Pos}
	x := p.exprOrTuple()
	t := p.peek()
	if t.Kind == tOp && t.Text == "=" {
		targets := []Expr{x}
		if tu, ok := x.(*TupleLit); ok {
			targets = tu.Xs
		}
		p.next()
		p.skipNL()
		return &AssignStmt{sp: s, Targets: targets, Op: "=", X: p.exprOrTuple()}
	}
	if t.Kind == tOp && len(t.Text) >= 2 && strings.HasSuffix(t.Text, "=") && strings.Contains("**= //= <<= >>= += -= *= /= %= &= |= ^=", t.Text) {
		p.next()
		p.skipNL()
		return &AssignStmt{sp: s, Targets: []Expr{x}, Op: strings.TrimSuffix(t.Text, "="), X: p.expr()}
	}
	return &ExprStmt{s, x}
}

func (p *parser) letStmt() *LetStmt {
	s := &LetStmt{sp: sp{p.next().Pos}}
	if t := p.peek(); t.Kind == tIdent && t.Text == "mut" && p.after(1).Kind == tIdent {
		failAt(t.Pos, foreign["mut"], "unexpected `mut`")
	}
	s.Pat = p.letPat()
	if p.accept(":") {
		s.TE = p.typeExpr()
	}
	if t := p.peek(); !t.is("=") {
		if g, ok := s.TE.(*GenType); ok && g.Kind == "opt" {
			s.X = &NoneLit{node{pos: t.Pos}}
			return s
		}
		failAt(t.Pos, "every variable needs a first value: `let x = value`", "expected `=`, found %s", describe(t))
	}
	p.next()
	p.skipNL()
	s.X = p.exprOrTuple()
	return s
}

func (p *parser) letPat() *LetPat {
	first := p.letPat1()
	if !p.at(",") {
		return first
	}
	pat := &LetPat{Pos: first.Pos, Subs: []*LetPat{first}}
	for p.accept(",") {
		pat.Subs = append(pat.Subs, p.letPat1())
	}
	return pat
}

func (p *parser) letPat1() *LetPat {
	if p.at("(") {
		pos := p.next().Pos
		p.push(false)
		q := p.letPat()
		p.expect(")", "")
		p.pop()
		q.Pos = pos
		return q
	}
	t := p.ident("a variable name")
	return &LetPat{Pos: t.Pos, Name: t.Text}
}

// --- expressions ---

func (p *parser) exprOrTuple() Expr {
	x := p.expr()
	if !p.at(",") {
		return x
	}
	tu := &TupleLit{node{pos: x.P()}, []Expr{x}}
	for p.accept(",") {
		p.skipNL()
		tu.Xs = append(tu.Xs, p.expr())
	}
	return tu
}

func (p *parser) expr() Expr {
	if l := p.lambda(); l != nil {
		return l
	}
	first := p.idx()
	x := p.or()
	if t := p.peek(); t.is("if") && !p.noLambda { // a if c else b, as in Python
		ifTok := p.i
		p.next()
		c := p.or()
		if !p.at("else") {
			p.i = ifTok
			if o := p.open(); o != nil && (o.is("(") || o.is("[")) && o.Pos.Line < t.Pos.Line { // (1 + 2  and then a line with if
				failAt(t.Pos, fmt.Sprintf("the `%s` on line %d, column %d is not closed", o.Text, o.Pos.Line, o.Pos.Col), "unexpected `if`")
			}
			failAt(t.Pos, "a conditional value is written `if c { a } else { b }`", "unexpected `if`")
		}
		elseTok := p.i
		p.next()
		one := func(x Expr) *Block {
			return &Block{Pos: x.P(), End: x.P(), Stmts: []Stmt{&ExprStmt{sp{x.P()}, x}}}
		}
		y := p.expr()
		p.lay.conds[first] = cond{ifTok, elseTok, p.i}
		return &If{node{pos: t.Pos}, c, one(x), one(y)}
	}
	return x
}

func (p *parser) lambda() Expr {
	if p.noLambda {
		return nil
	}
	t := p.peek()
	l := &Lambda{node: node{pos: t.Pos}}
	switch {
	case t.Kind == tIdent && p.toks[p.i+1].is("=>"):
		p.next()
		l.Params = []*Param{{Name: t.Text, Pos: t.Pos}}
	case t.is("(") && p.lambdaParens():
		p.next()
		p.push(false)
		for !p.at(")") {
			l.Params = append(l.Params, p.param(p.ident("a parameter name"), false))
			if !p.accept(",") {
				break
			}
		}
		p.expect(")", "")
		p.pop()
		if p.accept("->") {
			l.Ret = p.typeExpr()
		}
	case t.is("fn") && p.after(1).is("("):
		failAt(t.Pos, "write `(a, b) => expression` or `(a, b) => { ... }`", "function values have no `fn`")
	case t.is("|"):
		failAt(t.Pos, "write `x => expression` or `(a, b) => expression`", "expected an expression, found `|`")
	default:
		return nil
	}
	p.expect("=>", "")
	p.skipNL()
	if p.at("{") && !p.looksLikeLiteral() || p.at("{") && p.after(1).is("}") {
		l.Body = p.block("lambda")
	} else {
		x := p.expr()
		l.Body = &Block{Pos: x.P(), End: x.P(), Stmts: []Stmt{&ExprStmt{sp{x.P()}, x}}}
	}
	return l
}

// lambdaParens reports whether the "(" here opens lambda parameters: "( ... ) =>" or "( ... ) -> T =>".
func (p *parser) lambdaParens() bool {
	depth := 0
	for j := p.i; j < len(p.toks); j++ {
		t := &p.toks[j]
		if t.is("(") || t.is("[") || t.is("{") {
			depth++
		}
		if t.is(")") || t.is("]") || t.is("}") {
			depth--
			if depth == 0 {
				return p.toks[j+1].is("=>") || p.toks[j+1].is("->")
			}
		}
	}
	return false
}

func (p *parser) or() Expr {
	x := p.and()
	for {
		p.continueLine("or")
		t := p.peek()
		if !t.is("or") {
			return x
		}
		p.next()
		p.skipNL()
		x = &Logic{node{pos: t.Pos}, "or", x, p.and()}
	}
}

func (p *parser) and() Expr {
	x := p.not()
	for {
		p.continueLine("and")
		t := p.peek()
		if !t.is("and") {
			return x
		}
		p.next()
		p.skipNL()
		x = &Logic{node{pos: t.Pos}, "and", x, p.not()}
	}
}

func (p *parser) not() Expr {
	if t := p.peek(); t.is("not") {
		p.next()
		return &Unary{node{pos: t.Pos}, "not", p.not()}
	}
	return p.compare()
}

func (p *parser) compare() Expr {
	x := p.coalesce()
	var c *Compare
	for {
		t := p.peek()
		op := ""
		switch {
		case t.is("not") && p.after(1).is("in"):
			p.next()
			op = "not in"
		case t.is("==") || t.is("!=") || t.is("<") || t.is("<=") || t.is(">") || t.is(">=") || t.is("in"):
			op = t.Text
		case t.Kind == tIdent && t.Text == "is":
			failAt(t.Pos, "use == or !=", "there is no `is`")
		default:
			if c != nil {
				return c
			}
			return x
		}
		p.next()
		p.skipNL()
		if c == nil {
			c = &Compare{node: node{pos: t.Pos}, Xs: []Expr{x}}
		}
		c.Ops = append(c.Ops, op)
		c.Xs = append(c.Xs, p.coalesce())
	}
}

func (p *parser) coalesce() Expr {
	x := p.binary(0)
	p.continueLine("??")
	if t := p.peek(); t.is("??") {
		p.next()
		p.skipNL()
		return &Coalesce{node{pos: t.Pos}, x, p.coalesce()}
	}
	return x
}

var levels = [][]string{{"|"}, {"^"}, {"&"}, {"<<", ">>"}, {"+", "-"}, {"*", "/", "//", "%"}}

func (p *parser) binary(level int) Expr {
	if level == len(levels) {
		return p.unary()
	}
	x := p.binary(level + 1)
	for {
		if level == 4 {
			p.continueLine("+")
		}
		t := p.peek()
		found := false
		for _, op := range levels[level] {
			found = found || t.Kind == tOp && t.Text == op
		}
		if !found {
			return x
		}
		p.next()
		p.skipNL()
		x = &Binary{node: node{pos: t.Pos}, Op: t.Text, L: x, R: p.binary(level + 1)}
	}
}

func (p *parser) unary() Expr {
	t := p.peek()
	if t.is("!") {
		failAt(t.Pos, "write `not x`", "unexpected `!`")
	}
	if t.is("-") || t.is("+") || t.is("~") || t.is("--") {
		p.next()
		x := p.unary()
		switch t.Text {
		case "+", "--":
			return x
		case "-":
			if l, ok := x.(*IntLit); ok {
				return &IntLit{node{pos: t.Pos}, new(big.Int).Neg(l.V)}
			}
			if l, ok := x.(*FloatLit); ok && !strings.HasPrefix(l.Text, "-") {
				return &FloatLit{node{pos: t.Pos}, "-" + l.Text}
			}
		}
		return &Unary{node{pos: t.Pos}, t.Text, x}
	}
	x := p.postfix(p.primary())
	if t := p.peek(); t.is("**") {
		p.next()
		p.skipNL()
		return &Binary{node: node{pos: t.Pos}, Op: "**", L: x, R: p.unary()}
	}
	return x
}

func (p *parser) args(c *Call) {
	p.expect("(", "")
	p.push(false)
	saved := p.noLambda
	p.noLambda = false
	for !p.at(")") {
		t := p.peek()
		if t.Kind == tIdent && (p.after(1).is("=") || p.after(1).is(":")) {
			if p.after(1).is(":") {
				failAt(p.after(1).Pos, "write `"+t.Text+"=value`", "unexpected `:`")
			}
			p.next()
			p.lay.tight[p.idx()] = true
			p.next()
			c.Named = append(c.Named, &NamedArg{t.Text, t.Pos, p.expr()})
		} else {
			x := p.expr()
			if p.at("for") {
				x = p.comp('l', nil, x)
			}
			if len(c.Named) > 0 {
				failAt(x.P(), "move it before the first `name=value`, or give it a name too", "plain arguments must come before named ones")
			}
			c.Args = append(c.Args, x)
		}
		if !p.accept(",") {
			break
		}
	}
	p.expect(")", "after the arguments")
	p.noLambda = saved
	p.pop()
}

func (p *parser) postfix(x Expr) Expr {
	for {
		p.continueLine(".")
		t := p.peek()
		switch {
		case t.is("("):
			c := &Call{node: node{pos: x.P()}, Fn: x}
			p.args(c)
			x = c
		case t.is("["):
			x = p.index(x)
		case t.is("."):
			p.next()
			p.skipNL()
			n := p.peek()
			if n.Kind != tIdent && n.Kind != tInt {
				failAt(n.Pos, "after `.` stands the name of a field or method, or the number of a tuple element: `p.name`, `t.0`", "expected a name after `.`, found %s", describe(n))
			}
			p.next()
			x = &Field{node: node{pos: t.Pos}, X: x, Name: n.Text, NamePos: n.Pos, tuple: -1}
		case t.is("!"):
			p.next()
			x = &Unwrap{node: node{pos: t.Pos}, X: x}
		case t.is("?") && p.after(1).is("."):
			failAt(t.Pos, "check `x != none` first, or use `x!.field`", "there is no `?.`")
		default:
			return x
		}
	}
}

func (p *parser) index(x Expr) Expr {
	t := p.expect("[", "")
	p.push(false)
	saved := p.noLambda
	p.noLambda = false
	defer func() { p.noLambda = saved }()
	var part [3]Expr
	n := 0
	colon := false
	for !p.at("]") {
		if p.at(":") {
			p.lay.tight[p.i] = true
			p.next()
			colon = true
			if n++; n > 2 {
				failAt(t.Pos, "a slice is `x[start:end]` or `x[start:end:step]`", "too many `:` in a slice")
			}
			continue
		}
		if p.at("::") {
			p.lay.tight[p.i] = true
			p.next()
			colon = true
			if n += 2; n > 2 {
				failAt(t.Pos, "a slice is `x[start:end]` or `x[start:end:step]`", "too many `:` in a slice")
			}
			continue
		}
		if part[n] != nil {
			failAt(p.peek().Pos, "close the index with `]` before "+describe(p.peek()), "expected `]`, found %s", describe(p.peek()))
		}
		part[n] = p.exprOrTuple()
	}
	p.expect("]", "after the index")
	p.pop()
	if colon {
		return &Slice{node{pos: t.Pos}, x, part[0], part[1], part[2]}
	}
	if part[0] == nil {
		failAt(t.Pos, "write an index or a slice between the brackets: `x[0]`, `x[1:]`", "the index is missing")
	}
	return &Index{node: node{pos: t.Pos}, X: x, I: part[0]}
}

func (p *parser) primary() Expr {
	t := p.peek()
	at := node{pos: t.Pos}
	switch t.Kind {
	case tInt:
		p.next()
		v, ok := new(big.Int).SetString(t.Text, 0)
		if !ok { // a leading zero: 007
			if v, ok = new(big.Int).SetString(t.Text, 10); !ok {
				failAt(t.Pos, "numbers are written like 42, 1_000, 0xff, 0b101, 0o17, 3.5 and 1e9", "bad number `%s`", t.Text)
			}
		}
		if len(t.Text) > 1 && t.Text[0] == '0' && isDigit(t.Text[1]) {
			v.SetString(t.Text, 10)
		}
		return &IntLit{at, v}
	case tFloat:
		p.next()
		return &FloatLit{at, t.Text}
	case tStr:
		p.next()
		s := t.Text
		for p.toks[p.i].Kind == tStr { // adjacent literals join, as in Python
			s += p.next().Text
		}
		return &StrLit{at, s}
	case tFStr:
		p.next()
		return &FStr{node: at, Html: t.Text == "html", Parts: p.fparts(t.Parts)}
	case tIdent:
		if h := foreign[t.Text]; h != "" && p.toks[p.i+1].Kind == tIdent {
			failAt(t.Pos, h, "unexpected `%s`", t.Text)
		}
		p.next()
		return &Ident{node: at, Name: t.Text}
	case tKeyword:
		switch t.Text {
		case "true", "false":
			p.next()
			return &BoolLit{at, t.Text == "true"}
		case "none":
			p.next()
			return &NoneLit{at}
		case "if":
			return p.ifExpr()
		case "match":
			return p.matchExpr()
		}
	case tOp:
		switch t.Text {
		case "(":
			p.next()
			p.push(false)
			saved := p.noLambda
			p.noLambda = false
			var x Expr
			if p.at(")") {
				failAt(t.Pos, "there is no empty tuple: write `none` for no value, `[]` for an empty list", "empty parentheses are not a value")
			}
			x = p.expr()
			if p.at("for") {
				x = p.comp('l', nil, x)
			} else if p.at(",") {
				tu := &TupleLit{at, []Expr{x}}
				for p.accept(",") {
					if p.at(")") {
						break
					}
					tu.Xs = append(tu.Xs, p.expr())
				}
				if len(tu.Xs) == 1 {
					failAt(t.Pos, "remove the comma: `(x)` is x itself, and a list of one element is `[x]`", "a tuple needs at least two elements")
				}
				x = tu
			}
			p.expect(")", "")
			p.noLambda = saved
			p.pop()
			return x
		case "[":
			return p.listLit()
		case "{":
			return p.braceLit()
		}
	}
	help := ""
	if t.is("*") {
		help = "there is no unpacking with `*`"
	}
	if t.is("//") || p.i > 0 && p.toks[p.i-1].is("//") {
		help = "comments start with #"
	}
	if t.is("fn") {
		help = "write function values as `(a, b) => { ... }`"
	}
	for j := p.i - 1; j >= 0 && help == ""; j-- { // let a = b +   and then a new line
		if last := &p.toks[j]; last.Kind != tNL {
			if (last.Kind == tOp || last.Kind == tKeyword) && last.Pos.Line < t.Pos.Line {
				help = fmt.Sprintf("line %d ends with `%s`, so it goes on here: finish it there, or remove the `%s`", last.Pos.Line, last.Text, last.Text)
				if o := p.open(); last.is(",") && o != nil && (o.is("(") || o.is("[")) { // [1, 2,  and no ]
					help = fmt.Sprintf("the `%s` on line %d, column %d is not closed", o.Text, o.Pos.Line, o.Pos.Col)
				}
			}
			break
		}
	}
	if t.Kind == tEOF && p.src == "" { // the tokens are those between { and } of an f-string
		failAt(t.Pos, "finish the expression before the `}`, or remove what is left of it", "expected an expression, found the `}` that ends the f-string expression")
	}
	if help == "" {
		help = "a value is missing here: write it before " + describe(t)
	}
	failAt(t.Pos, help, "expected an expression, found %s", describe(t))
	return nil
}

func (p *parser) fparts(parts []FPart) []*FmtPart {
	var out []*FmtPart
	for _, q := range parts {
		if q.Toks == nil {
			out = append(out, &FmtPart{Lit: q.Lit})
			continue
		}
		sub := &parser{toks: q.Toks, nl: []bool{false}, lay: newLayout()}
		x := sub.exprOrTuple()
		if t := sub.peek(); t.Kind != tEOF {
			failAt(t.Pos, "between `{` and `}` stands one expression, and `:format` after it if needed; a brace itself is written `{{` or `}}`", "unexpected %s in an f-string expression", describe(t))
		}
		out = append(out, &FmtPart{X: x, Spec: p.fparts(q.Spec), Fmt: q.HasFmt})
	}
	return out
}

func (p *parser) listLit() Expr {
	t := p.next()
	p.push(false)
	saved := p.noLambda
	p.noLambda = false
	l := &ListLit{node: node{pos: t.Pos}}
	var x Expr = l
	for !p.at("]") {
		e := p.expr()
		if p.at("for") && len(l.Xs) == 0 {
			x = p.comp('l', nil, e)
			break
		}
		l.Xs = append(l.Xs, e)
		if !p.accept(",") {
			break
		}
	}
	p.expect("]", "after the list")
	p.noLambda = saved
	p.pop()
	return x
}

func (p *parser) braceLit() Expr {
	t := p.next()
	p.push(false)
	saved := p.noLambda
	p.noLambda = false
	m := &MapLit{node: node{pos: t.Pos}}
	s := &SetLit{node: node{pos: t.Pos}}
	var x Expr = m
	for !p.at("}") {
		k := p.expr()
		if p.accept(":") {
			v := p.expr()
			if p.at("for") && len(m.Keys) == 0 {
				x = p.comp('m', k, v)
				break
			}
			m.Keys, m.Vals = append(m.Keys, k), append(m.Vals, v)
		} else {
			if p.at("for") && len(s.Xs) == 0 {
				x = p.comp('s', nil, k)
				break
			}
			s.Xs = append(s.Xs, k)
			x = s
		}
		if len(s.Xs) > 0 && len(m.Keys) > 0 {
			failAt(k.P(), "in a map every element is `key: value`; in a set none is", "this literal mixes a map and a set")
		}
		if !p.accept(",") {
			break
		}
	}
	p.expect("}", "after the literal")
	p.noLambda = saved
	p.pop()
	return x
}

func (p *parser) comp(kind byte, k, v Expr) Expr {
	c := &Comp{node: node{pos: v.P()}, Kind: kind, Key: k, Val: v}
	for p.accept("for") {
		cl := &CompClause{Names: p.letPat()}
		p.expect("in", "after the loop variable")
		cl.In = p.or()
		for p.accept("if") {
			cl.Ifs = append(cl.Ifs, p.or())
		}
		c.Clauses = append(c.Clauses, cl)
	}
	return c
}

func (p *parser) ifExpr() Expr {
	t := p.next()
	x := &If{node: node{pos: t.Pos}}
	if p.at("let") {
		failAt(p.peek().Pos, "write `let x = ...` first, then `if x != none { ... }`", "there is no `if let`")
	}
	saved := p.noLambda
	p.noLambda = false
	x.Cond = p.expr()
	x.Then = p.block("if")
	p.noLambda = saved
	p.continueLine("elif", "else")
	switch e := p.peek(); {
	case e.is("elif"), e.is("else") && p.toks[p.i+1].is("if"):
		if e.is("else") {
			p.next()
		}
		sub := p.ifExpr() // consumes "elif" or "if"
		x.Else = &Block{Pos: e.Pos, End: e.Pos, Stmts: []Stmt{&ExprStmt{sp{e.Pos}, sub}}}
	case e.is("else"):
		p.next()
		x.Else = p.block("if")
	}
	return x
}

func (p *parser) matchExpr() Expr {
	t := p.next()
	m := &Match{node: node{pos: t.Pos}}
	m.X = p.exprOrTuple()
	openTok := p.idx()
	open := p.expect("{", "after the matched value")
	p.push(true)
	for {
		p.skipNL()
		for p.accept(",") {
			p.skipNL()
		}
		if p.at("}") {
			break
		}
		if p.peek().Kind == tEOF {
			failAt(open.Pos, "the file ends before its `}`", "this { is not closed")
		}
		if p.peek().Kind == tIdent && p.peek().Text == "case" && p.after(1).Kind != tOp {
			failAt(p.peek().Pos, "write `pattern => result`", "unexpected `case`")
		}
		p.begin()
		arm := &Arm{Pos: p.peek().Pos}
		for {
			arm.Pats = append(arm.Pats, p.pattern())
			p.continueLine("|")
			if !p.accept("|") {
				break
			}
			p.skipNL()
		}
		if p.accept("if") {
			saved := p.noLambda
			p.noLambda = true
			arm.Guard = p.or()
			p.noLambda = saved
		}
		if n := p.peek(); n.is(":") || n.is("->") {
			failAt(n.Pos, "write `pattern => result`", "expected `=>`, found %s", describe(n))
		}
		if n := p.peek(); n.is(",") {
			failAt(n.Pos, "separate alternatives with `|`; write a tuple pattern as `(a, b)`", "expected `=>`, found `,`")
		}
		p.expect("=>", "after the pattern")
		p.skipNL()
		if p.at("{") && !p.looksLikeLiteral() || p.at("{") && p.after(1).is("}") {
			arm.Body = p.block("arm")
		} else {
			saved := p.noLambda
			p.noLambda = false
			s := p.armStmt()
			p.noLambda = saved
			arm.Body = &Block{Pos: s.SP(), End: s.SP(), Stmts: []Stmt{s}}
		}
		m.Arms = append(m.Arms, arm)
		if n := p.peek(); n.Kind != tNL && !n.is(",") && !n.is("}") {
			p.endStmt(" after a match arm")
		}
	}
	p.pop()
	p.closeBlock(openTok, "match")
	p.expect("}", "")
	return m
}

// armStmt is a statement after "=>", where a comma ends the arm.
func (p *parser) armStmt() Stmt {
	t := p.peek()
	if t.is("return") {
		p.next()
		if n := p.peek(); n.Kind == tNL || n.is(",") || n.is("}") {
			return &ReturnStmt{sp: sp{t.Pos}}
		}
		return &ReturnStmt{sp{t.Pos}, p.expr()}
	}
	if t.Kind == tKeyword && !t.is("if") && !t.is("match") && !t.is("not") && !t.is("true") && !t.is("false") && !t.is("none") {
		return p.stmt()
	}
	x := p.expr()
	if n := p.peek(); n.Kind == tOp && strings.HasSuffix(n.Text, "=") && n.Text != "==" && n.Text != "!=" && n.Text != "<=" && n.Text != ">=" {
		p.next()
		return &AssignStmt{sp: sp{t.Pos}, Targets: []Expr{x}, Op: map[bool]string{true: "=", false: strings.TrimSuffix(n.Text, "=")}[n.Text == "="], X: p.expr()}
	}
	return &ExprStmt{sp{t.Pos}, x}
}

// subPattern is a pattern inside another one, where alternatives are allowed: Op("+" | "-").
func (p *parser) subPattern() *Pattern {
	q := p.pattern()
	if !p.at("|") {
		return q
	}
	or := &Pattern{Kind: "or", Pos: q.Pos, Subs: []*Pattern{q}}
	for p.accept("|") {
		or.Subs = append(or.Subs, p.pattern())
	}
	return or
}

func (p *parser) pattern() *Pattern {
	t := p.peek()
	q := &Pattern{Pos: t.Pos}
	switch {
	case t.is("none"):
		p.next()
		q.Kind = "none"
	case t.Kind == tInt, t.Kind == tFloat, t.Kind == tStr, t.is("true"), t.is("false"), t.is("-"):
		q.Kind = "lit"
		q.Lit = p.unary()
	case t.is("("):
		p.next()
		p.push(false)
		for !p.at(")") {
			q.Subs = append(q.Subs, p.subPattern())
			if !p.accept(",") {
				break
			}
		}
		p.expect(")", "")
		p.pop()
		if len(q.Subs) == 1 {
			return q.Subs[0]
		}
		q.Kind = "tuple"
	case t.Kind == tIdent:
		p.next()
		q.Name = t.Text
		q.Kind = "bind"
		if p.at(".") {
			p.next()
			q.Enum, q.Name = q.Name, p.ident("a variant name").Text
			q.Kind = "variant"
		}
		if p.at("(") {
			q.Kind, q.Parens = "variant", true
			p.next()
			p.push(false)
			for !p.at(")") {
				if p.peek().Kind == tIdent && (p.after(1).is(":") || p.after(1).is("=")) {
					failAt(p.peek().Pos, "list the fields in order: `Variant(a, b)`, with `_` for the ones you skip", "patterns have no field names")
				}
				if p.at("..") || p.at("...") {
					failAt(p.peek().Pos, "leave out the parentheses to ignore the fields, or use `_` for each", "unexpected `..`")
				}
				q.Subs = append(q.Subs, p.subPattern())
				if !p.accept(",") {
					break
				}
			}
			p.expect(")", "after the pattern")
			p.pop()
		}
		if q.Name == "_" {
			q.Kind = "wild"
		}
	default:
		failAt(t.Pos, "a pattern is a value, a variant such as `Circle(r)`, a name, or `_` for everything else", "expected a pattern, found %s", describe(t))
	}
	return q
}
