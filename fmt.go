package main

import (
	"bytes"
	"fmt"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"unicode/utf8"
)

// The formatter gives every program one look. It has no options:
//   - four spaces, one statement per line, blocks opened on the same line;
//   - an `if` without `else` around one simple statement stays on one line if it fits, and so do
//     short values and function values; every other block is spread out;
//   - where a construct has two spellings, one is used: elif, "double quotes", # comments,
//     and if c { a } else { b } for a conditional value.
// Line breaks inside brackets are the author's.

const maxLine = 100

type formatter struct {
	src      string
	toks     []Token
	lay      *layout
	comments map[int][]Comment
	short    bool // put blocks that may be short on one line
}

func formatSource(src string) (text string, err *Diag) {
	toks, comments := lexAll(src, Pos{Line: 1, Col: 1}, false)
	p := newParser(toks)
	prog := p.program()
	if len(p.errs) > 0 {
		return "", &p.errs[0]
	}
	if slices.Contains(prog.names(), "assert") { // the file has its own assert: `assert (x)` is a call of it
		for i := range p.lay.calls {
			delete(p.lay.spaced, i)
		}
	}
	f := &formatter{src: src, toks: toks, lay: p.lay, comments: map[int][]Comment{}}
	for _, c := range comments {
		// a comment belongs to the next token that is not a line end
		i := c.Tok
		for toks[i].Kind == tNL {
			i++
		}
		f.comments[i] = append(f.comments[i], c)
	}
	return f.body(0, len(toks)-1, 0, "top"), nil
}

func indent(n int) string { return strings.Repeat("    ", n) }

// skip returns the next token at or after i that is not a line end.
func (f *formatter) skip(i int) int {
	for i < len(f.toks) && f.toks[i].Kind == tNL {
		i++
	}
	return i
}

func commentText(c Comment) string {
	return strings.TrimRight("# "+c.Text, " ")
}

// body writes the statements between tokens lo and hi, each on its own line. hi is the closing
// brace, or the end of the file.
func (f *formatter) body(lo, hi, ind int, kind string) string {
	var b strings.Builder
	i := f.skip(lo)
	prevEnd, prevBig := 0, false // line of the previous statement's end; it was several lines long
	blank := func(line int, big bool) {
		if b.Len() == 0 || prevEnd == 0 {
			return
		}
		if big || prevBig || line > prevEnd+1 {
			b.WriteString("\n")
		}
	}
	for {
		last := i >= hi
		var own []Comment
		for _, c := range f.comments[i] {
			if c.OwnLine || b.Len() == 0 && kind == "top" {
				own = append(own, c)
			} else { // after the previous statement, on its line
				s := strings.TrimSuffix(b.String(), "\n")
				b.Reset()
				b.WriteString(s + "  " + commentText(c) + "\n")
			}
		}
		end, text, big := hi, "", false
		if !last {
			end = i + 1
			if c, ok := f.lay.blocks[i]; ok { // a block that is a statement by itself: { ... }
				end = c + 1
			}
			for end < hi && !f.lay.starts[end] {
				if c, ok := f.lay.blocks[end]; ok {
					end = c
				}
				end++
			}
			text = f.statement(i, end, ind)
			t := &f.toks[i]
			if kind == "top" || kind == "members" && t.is("fn") {
				big = strings.Contains(text, "\n")
			}
		}
		for k, c := range own {
			blank(c.Line, big && k == 0)
			prevBig = false
			b.WriteString(indent(ind) + commentText(c) + "\n")
			prevEnd = c.Line
		}
		if last {
			return b.String()
		}
		if len(own) > 0 {
			big2 := big
			blank(f.toks[i].Pos.Line, false)
			big = big2
		} else {
			blank(f.toks[i].Pos.Line, big)
		}
		b.WriteString(indent(ind) + text + "\n")
		e := end - 1
		for f.toks[e].Kind == tNL {
			e--
		}
		prevEnd, prevBig = f.toks[e].End.Line, big
		i = f.skip(end)
	}
}

// statement writes tokens lo to hi, on one line if the blocks in it allow that and it fits.
func (f *formatter) statement(lo, hi, ind int) string {
	saved := f.short
	defer func() { f.short = saved }()
	f.short = true
	s := f.run(lo, hi, ind)
	for _, l := range strings.Split(s, "\n") {
		if utf8.RuneCountInString(l)+4*ind > maxLine {
			f.short = false
			return f.run(lo, hi, ind)
		}
	}
	return s
}

// content counts the statements of a block.
func (f *formatter) content(open int) (first, n int) {
	for i := open + 1; i < f.lay.blocks[open]; i++ {
		if c, ok := f.lay.blocks[i]; ok && !f.lay.starts[i] {
			i = c
			continue
		}
		if f.lay.starts[i] {
			if n++; n == 1 {
				first = i
			}
			if c, ok := f.lay.blocks[i]; ok {
				i = c
			}
		}
	}
	return
}

func (f *formatter) commented(lo, hi int) bool {
	for i := lo; i <= hi; i++ {
		if len(f.comments[i]) > 0 {
			return true
		}
	}
	return false
}

// block writes "{ ... }". value says that it belongs to an expression, inside that this expression
// is inside brackets, where a short value is never spread out, and loneIf that it is the only block
// of an if statement.
func (f *formatter) block(open, ind int, value, inside, loneIf bool) string {
	end, kind := f.lay.blocks[open], f.lay.kinds[open]
	first, n := f.content(open)
	noComment := !f.commented(open+1, end)
	if n == 0 && noComment {
		return "{}"
	}
	if (f.short || inside && kind == "if") && noComment {
		switch kind {
		case "members":
			if s, ok := f.shortMembers(open, end); ok {
				return s
			}
		case "lambda", "arm", "if":
			t := &f.toks[first]
			simple := !t.is("while") && !t.is("for") && !t.is("try") && !t.is("let") && !t.is("fn") && !t.is("match")
			if n == 1 && simple && (kind != "if" || value || loneIf && !t.is("if")) {
				if s := f.run(first, end, ind); !strings.Contains(s, "\n") {
					return "{ " + s + " }"
				}
			}
		}
	}
	s := f.body(open+1, end, ind+1, kind)
	head := ""
	if c := f.comments[f.skip(open+1)]; len(c) > 0 && !c[0].OwnLine {
		// a comment right after the brace: body put it first, without a line of its own
		nl := strings.IndexByte(s, '\n')
		head, s = s[:nl], s[nl+1:]
	}
	return "{" + head + "\n" + s + indent(ind) + "}"
}

// shortMembers writes a struct or enum without methods on one line.
func (f *formatter) shortMembers(open, end int) (string, bool) {
	var parts []string
	for i := f.skip(open + 1); i < end; {
		if f.toks[i].is(",") {
			i = f.skip(i + 1)
			continue
		}
		if f.toks[i].is("fn") {
			return "", false
		}
		j := i + 1
		for j < end && !f.lay.starts[j] {
			j++
		}
		parts = append(parts, f.run(i, j, 0))
		i = f.skip(j)
	}
	s := "{ " + strings.Join(parts, ", ") + " }"
	return s, !strings.Contains(s, "\n") && len(s) <= 70
}

type bracket struct {
	broke bool // its content starts on a new line
}

// run writes the tokens of one statement or a part of one.
func (f *formatter) run(lo, hi, ind int) string {
	var b strings.Builder
	var open []bracket
	prev := -1
	parts := []int{} // blocks of this statement, to recognise an if without else
	for i := lo; i < hi; i++ {
		if c, ok := f.lay.blocks[i]; ok {
			parts = append(parts, i)
			i = c
		}
	}
	loneIf := f.toks[lo].is("if") && len(parts) == 1
	valueIf := !f.toks[lo].is("if") // an if that starts a statement is not a value ...
	if f.toks[lo].is("if") && lo > 0 {
		if o := f.outer(lo); o >= 0 && f.lay.kinds[o] != "fn" && f.lay.kinds[o] != "loop" && f.lay.kinds[o] != "try" && f.lay.kinds[o] != "match" {
			valueIf = false
		}
	}
	for i := f.skip(lo); i < hi; i = f.skip(i + 1) {
		t := &f.toks[i]
		if c, ok := f.lay.conds[i]; ok && c.end <= hi { // a if c else b
			s := f.conditional(i, c, ind+f.depth(open), len(open) > 0)
			if prev >= 0 && f.space(prev, i) {
				b.WriteByte(' ')
			}
			b.WriteString(s)
			prev = c.end - 1
			for f.toks[prev].Kind == tNL {
				prev--
			}
			i = prev
			continue
		}
		if j := i + 3; t.is("(") && j < hi && (prev < 0 || !f.operand(prev)) && f.toks[i+1].Kind == tIdent && f.toks[i+2].is(")") && f.toks[j].is("=>") {
			if prev >= 0 && f.space(prev, i) { // (x) => ... becomes x => ...
				b.WriteByte(' ')
			}
			b.WriteString(f.toks[i+1].Text)
			i += 2
			prev = i
			continue
		}
		closer := t.is(")") || t.is("]") || t.is("}")
		if t.is(",") { // no comma before a closing bracket on the same line, or at the end of a member
			n := f.skip(i + 1)
			if n >= hi || (f.toks[n].is(")") || f.toks[n].is("]") || f.toks[n].is("}")) && f.toks[n].Pos.Line == f.toks[i].End.Line {
				continue
			}
		}
		// line breaks and comments the author put here
		brk := prev >= 0 && f.toks[i-1].Kind == tNL && f.toks[i-1].Text == "\n" && !t.is("else") && !t.is("elif") && !t.is("catch")
		for _, c := range f.comments[i] {
			if prev < 0 {
				continue // written by body
			}
			if c.OwnLine {
				b.WriteString("\n" + indent(ind+f.depth(open)) + commentText(c))
			} else {
				b.WriteString("  " + commentText(c))
			}
			brk = true
		}
		if closer && len(open) > 0 {
			open = open[:len(open)-1]
		}
		switch {
		case brk:
			if !closer && f.isOpener(prev) {
				open[len(open)-1].broke = true
			}
			d := f.depth(open)
			if !closer && (len(open) == 0 || !open[len(open)-1].broke) { // the rest of a longer line
				d++
			}
			b.WriteString("\n" + indent(ind+d))
		case prev >= 0 && f.space(prev, i):
			b.WriteByte(' ')
		}
		if _, ok := f.lay.blocks[i]; ok {
			b.WriteString(f.block(i, ind+f.depth(open), valueIf || len(open) > 0, len(open) > 0, loneIf))
			i = f.lay.blocks[i]
			prev = i
			continue
		}
		if t.is("else") && f.toks[f.skip(i+1)].is("if") && i+1 < hi { // else if
			b.WriteString("elif")
			i = f.skip(i + 1)
			prev = i
			continue
		}
		b.WriteString(f.text(t))
		if f.lay.noParams[i] {
			b.WriteString(" ()")
		}
		if t.is("(") || t.is("[") || t.is("{") {
			open = append(open, bracket{})
		}
		prev = i
	}
	return b.String()
}

// outer returns the block that directly contains token i, or -1.
func (f *formatter) outer(i int) int {
	best := -1
	for o, c := range f.lay.blocks {
		if o < i && i < c && o > best {
			best = o
		}
	}
	return best
}

func (f *formatter) depth(open []bracket) int {
	n := 0
	for _, o := range open {
		if o.broke {
			n++
		}
	}
	return n
}

func (f *formatter) isOpener(i int) bool {
	t := &f.toks[i]
	return t.is("(") || t.is("[") || t.is("{")
}

// conditional writes a if c else b as if c { a } else { b }.
func (f *formatter) conditional(i int, c cond, ind int, inside bool) string {
	part := func(x string) string {
		if f.short || inside {
			return "{ " + x + " }"
		}
		return "{\n" + indent(ind+1) + x + "\n" + indent(ind) + "}"
	}
	inner := ind
	if !f.short && !inside {
		inner++
	}
	// take the entry out while its own first part is written
	delete(f.lay.conds, i)
	a := f.run(i, c.ifTok, inner)
	f.lay.conds[i] = c
	s := "if " + f.run(c.ifTok+1, c.elseTok, ind) + " " + part(a)
	e := f.skip(c.elseTok + 1)
	if c2, ok := f.lay.conds[e]; ok && c2.end == c.end {
		return s + " el" + f.conditional(e, c2, ind, inside)
	}
	return s + " else " + part(f.run(c.elseTok+1, c.end, inner))
}

func (f *formatter) text(t *Token) string {
	s := f.src[t.Off:t.EndOff]
	if t.Kind == tStr || t.Kind == tFStr {
		q := 0
		if s[0] == 'f' || s[0] == 'r' {
			q = 1
		}
		if s[q] == '\'' && !strings.HasPrefix(s[q:], "'''") && !strings.ContainsAny(s[q+1:len(s)-1], `"\`) {
			return s[:q] + `"` + s[q+1:len(s)-1] + `"`
		}
	}
	return s
}

// operand reports whether a token ends a value, so that a following ( or [ belongs to it
// and a following - is a subtraction.
func (f *formatter) operand(i int) bool {
	t := &f.toks[i]
	switch t.Kind {
	case tIdent:
		return !(t.Text == "assert" && f.lay.spaced[i+1]) // the word of the statement is no value
	case tInt, tFloat, tStr, tFStr:
		return true
	case tKeyword:
		return t.Text == "true" || t.Text == "false" || t.Text == "none"
	}
	return t.is(")") || t.is("]") || t.is("}") || t.is("!") || t.is("?")
}

// space says whether a space goes between two neighbouring tokens.
func (f *formatter) space(p, i int) bool {
	a, b := &f.toks[p], &f.toks[i]
	if f.lay.tight[p] || f.lay.tight[i] {
		return false
	}
	if f.lay.spaced[i] {
		return true
	}
	_, aBlock := f.lay.blocks[p]
	_, bBlock := f.lay.blocks[i]
	switch {
	case bBlock || aBlock:
		return true
	case a.is("(") || a.is("[") || a.is("{") || a.is(".") || a.is("~"):
		return false
	case b.is(".") && (a.Kind == tInt || a.Kind == tFloat): // 2 .0 is a field of 2, and must not become 2.0
		return true
	case b.is(")") || b.is("]") || b.is("}") || b.is(",") || b.is(".") || b.is(":") || b.is("!") || b.is("?"):
		return false
	case b.is("(") || b.is("["):
		return !f.operand(p) && !a.is("fn")
	case (a.is("-") || a.is("+")) && b.Kind == tOp && b.Text == a.Text: // - -x must not become --x
		return true
	case a.is("-") || a.is("+"): // a sign is written without a space
		q := p - 1
		for q >= 0 && f.toks[q].Kind == tNL {
			q--
		}
		return q >= 0 && f.operand(q) && !f.lay.starts[p]
	}
	return true
}

func fmtFiles(args []string) int {
	check, status := false, 0
	var names []string
	for _, name := range args {
		if name == "--check" {
			check = true
		} else if info, err := os.Stat(name); err == nil && info.IsDir() { // every file of the folder, each by itself
			inside, err := zeptoFiles(name, 0)
			if err != nil {
				fmt.Fprintln(os.Stderr, "zepto:", err)
				status = 2
			}
			for _, n := range inside {
				names = append(names, filepath.Join(name, filepath.FromSlash(n)))
			}
		} else {
			names = append(names, name)
		}
	}
	for _, name := range names {
		src, err := os.ReadFile(name)
		if err != nil {
			fmt.Fprintln(os.Stderr, "zepto:", err)
			status = 2
			continue
		}
		text, d := formatSource(string(src))
		if d != nil {
			ds := &Diags{list: []Diag{*d}}
			fmt.Fprint(os.Stderr, ds.Render([]*Source{{Name: name, Text: string(src)}}))
			status = max(status, 1)
			continue
		}
		if again, d := formatSource(text); d != nil || again != text {
			fmt.Fprintf(os.Stderr, "zepto: internal error: formatting %s is not stable; the file was left alone\n", name)
			status = 3
			continue
		}
		if bytes.Equal(src, []byte(text)) {
			continue
		}
		if check {
			fmt.Println(name)
			status = max(status, 1)
		} else if err := os.WriteFile(name, []byte(text), 0o644); err != nil {
			fmt.Fprintln(os.Stderr, "zepto:", err)
			status = 2
		}
	}
	return status
}
