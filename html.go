package main

import (
	"fmt"
	stdhtml "html"
	"regexp"
	"slices"
	"strconv"
	"strings"
)

// html"..." puts values into a page. Escaping a value is enough in text and in most quoted attributes;
// in other places a value is refused, and an address must be checked as a whole. Which place it is
// decides a tokenizer that reads the fixed text the way a browser does (the states of the HTML standard).

// urlAttrs hold addresses.
var urlAttrs = map[string]bool{"href": true, "src": true, "action": true, "formaction": true, "poster": true, "cite": true,
	"data": true, "codebase": true, "background": true, "ping": true, "values": true, "to": true, "from": true, "by": true}

// ownAddress is the beginning of an address whose server is fixed.
var ownAddress = regexp.MustCompile(`^(/[\w.-]+/|https?://[\w.:-]+/)`)

type htmlState int

const (
	hText       htmlState = iota
	hTagOpen              // after <
	hEndOpen              // after </
	hTagName              // <di
	hBeforeAttr           // <div _
	hAttrName             // <div tit
	hAfterAttr            // <div title _
	hBeforeVal            // <div title=
	hQuoted               // <div title="x
	hAfterQuote           // <div title="x"
	hUnquoted             // <div title=x
	hSlash                // <br/
	hMarkup               // <!
	hComment              // <!--
	hBogus                // <!doctype, <?
	hCdata                // <![CDATA[ inside of <svg>
	hRaw                  // inside of <script>, <style>, <title>, <textarea>, ...: text until the end tag
)

// urlSpan is the beginning of an address that holds values: from one place of the template to another.
// What stands there decides whether the address could run code.
type urlSpan struct {
	from, to [2]int // number of the part, offset in its text
	list     bool   // several addresses, separated by semicolons
}

type htmlScan struct {
	state   htmlState
	quote   byte
	closing bool
	tag     string
	attr    string
	text    string // of a comment, a declaration or a raw element, so far
	foreign int    // depth of <svg> and <math>, where <title> is a tag like others

	// the address that is being read
	open   bool   // nothing has decided yet whether it has a scheme
	lit    string // the fixed text since its start or since the last value
	start  [2]int
	values int
	scheme string // the fixed text begins with a scheme that a value must not follow
	before string // all of the attribute so far, with an x for every value
	spans  []urlSpan
}

func lower(c byte) byte {
	if c >= 'A' && c <= 'Z' {
		return c + 32
	}
	return c
}

func isLetter(c byte) bool { return c|0x20 >= 'a' && c|0x20 <= 'z' }

func isSpace(c byte) bool { return c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\f' }

// attrKey is the name of the attribute without a prefix such as xlink:.
func (h *htmlScan) attrKey() string { return h.attr[strings.LastIndexByte(h.attr, ':')+1:] }

// read takes one byte of the fixed text, which stands at the given place.
func (h *htmlScan) read(c byte, at [2]int) {
	again := func(s htmlState) { h.state = s; h.read(c, at) }
	switch h.state {
	case hText:
		if c == '<' {
			h.state = hTagOpen
		}
	case hTagOpen:
		h.tag, h.closing, h.text = "", false, ""
		switch {
		case c == '!':
			h.state = hMarkup
		case c == '/':
			h.state = hEndOpen
		case c == '?':
			h.state = hBogus
		case isLetter(c):
			again(hTagName)
		default:
			again(hText)
		}
	case hEndOpen:
		h.closing = true
		switch {
		case isLetter(c):
			again(hTagName)
		case c == '>':
			h.state = hText
		default:
			again(hBogus)
		}
	case hTagName:
		switch {
		case isSpace(c):
			h.state = hBeforeAttr
		case c == '/':
			h.state = hSlash
		case c == '>':
			h.tagEnd(false)
		default:
			h.tag += string(lower(c))
		}
	case hBeforeAttr:
		switch {
		case isSpace(c):
		case c == '/':
			h.state = hSlash
		case c == '>':
			h.tagEnd(false)
		default:
			h.attr, h.state = string(lower(c)), hAttrName // also "="
		}
	case hAttrName, hAfterAttr:
		switch {
		case isSpace(c):
			h.state = hAfterAttr
		case c == '/':
			h.state = hSlash
		case c == '>':
			h.tagEnd(false)
		case c == '=':
			h.state = hBeforeVal
		case h.state == hAfterAttr:
			h.attr, h.state = string(lower(c)), hAttrName
		default:
			h.attr += string(lower(c))
		}
	case hBeforeVal:
		switch {
		case isSpace(c):
		case c == '"' || c == '\'':
			h.state, h.quote = hQuoted, c
			h.lit, h.before, h.values, h.scheme, h.start = "", "", 0, "", [2]int{at[0], at[1] + 1}
			h.open = urlAttrs[h.attrKey()]
		case c == '>':
			h.tagEnd(false)
		default:
			h.state = hUnquoted
		}
	case hQuoted:
		if c == h.quote {
			h.addressEnd(at)
			h.state = hAfterQuote
			return
		}
		h.before += string(c)
		if h.open {
			h.lit += string(c)
			h.decide([2]int{at[0], at[1] + 1})
		}
	case hAfterQuote:
		again(hBeforeAttr)
	case hUnquoted:
		if isSpace(c) {
			h.state = hBeforeAttr
		} else if c == '>' {
			h.tagEnd(false)
		}
	case hSlash:
		if c == '>' {
			h.tagEnd(true)
		} else {
			again(hBeforeAttr)
		}
	case hMarkup:
		h.text += string(c)
		switch {
		case h.text == "--":
			h.state, h.text = hComment, ""
		case h.text == "[CDATA[":
			h.state, h.text = hCdata, ""
		case h.text != "-" && !(h.foreign > 0 && strings.HasPrefix("[CDATA[", h.text)):
			again(hBogus)
		}
	case hComment:
		h.text += string(c)
		if strings.HasSuffix(h.text, "-->") || strings.HasSuffix(h.text, "--!>") || h.text == ">" || h.text == "->" {
			h.state = hText
		}
	case hBogus:
		if c == '>' {
			h.state = hText
		}
	case hCdata:
		h.text += string(c)
		if strings.HasSuffix(h.text, "]]>") {
			h.state = hText
		}
	case hRaw:
		h.text += string(lower(c))
		if (isSpace(c) || c == '/' || c == '>') && strings.HasSuffix(h.text[:len(h.text)-1], "</"+h.tag) {
			h.closing = true
			again(hTagName)
		}
	}
}

// tagEnd is called at the > of a tag.
func (h *htmlScan) tagEnd(self bool) {
	h.state, h.text = hText, ""
	foreign := h.tag == "svg" || h.tag == "math"
	switch {
	case h.closing:
		if foreign && h.foreign > 0 {
			h.foreign--
		}
	case foreign && !self:
		h.foreign++
	case h.foreign > 0 && self:
	case h.tag == "script", h.tag == "style",
		h.foreign == 0 && slices.Contains([]string{"title", "textarea", "iframe", "noembed", "noframes", "xmp"}, h.tag):
		h.state = hRaw
	}
}

// decide looks for the first of : / ? # in the fixed text of an address. After it nothing can change
// what kind of address it is.
func (h *htmlScan) decide(end [2]int) {
	if h.attrKey() == "values" {
		return // each of several addresses begins anew
	}
	t := h.lit
	if i := strings.LastIndexByte(t, '&'); i >= 0 && strings.Trim(strings.ToLower(t[i+1:]), "#abcdefghijklmnopqrstuvwxyz0123456789") == "" {
		t = t[:i] // &#58; is not complete yet
	}
	t = stdhtml.UnescapeString(t)
	i := strings.IndexAny(t, ":/?#")
	if i < 0 {
		return
	}
	if h.values == 0 && t[i] == ':' {
		s := strings.ToLower(strings.Map(func(r rune) rune {
			if r <= ' ' {
				return -1
			}
			return r
		}, t[:i]))
		if !slices.Contains([]string{"http", "https", "mailto", "tel", "sms"}, s) {
			h.scheme = s
		}
	}
	h.addressEnd(end)
}

func (h *htmlScan) addressEnd(at [2]int) {
	if h.open && h.values > 0 {
		h.spans = append(h.spans, urlSpan{h.start, at, h.attrKey() == "values"})
	}
	h.open = false
}

// html checks where values are put into a page, and finds the addresses that need a check at run time.
func (c *checker) html(e *FStr) *Type {
	c.fstr(e.Parts)
	h := &htmlScan{}
	for i, q := range e.Parts {
		if q.X == nil {
			for j := 0; j < len(q.Lit); j++ {
				h.read(q.Lit[j], [2]int{i, j})
			}
			continue
		}
		c.htmlValue(h, q)
	}
	e.urls = h.spans
	what := "a tag"
	switch h.state {
	case hText:
		return tyHtml
	case hRaw:
		what = "`<" + h.tag + ">`"
	case hComment:
		what = "a comment"
	case hTagOpen:
		return c.err(e.pos, "write `&lt;` for the character <", "the text ends with the beginning of a tag")
	}
	return c.err(e.pos, "put everything from its beginning to its end into one `html\"...\"`", "%s is not closed in this text", what)
}

func (c *checker) htmlValue(h *htmlScan, q *FmtPart) {
	pos := q.X.P()
	css := "a value cannot be inserted into CSS; choose a class instead, from a fixed list of values: `class=\"label-{color}\"`"
	switch h.state {
	case hRaw:
		if h.tag == "script" {
			c.err(pos, "put the value into a `data-...` attribute and read it from there", "values cannot be inserted into a script")
		} else if h.tag == "style" {
			c.err(pos, css, "values cannot be inserted into a style sheet")
		}
		h.text += "x"
	case hTagOpen, hEndOpen, hTagName:
		c.err(pos, "write each tag in full: `if c { html\"<b>\" } else { html\"<i>\" }`", "a value cannot be the name of a tag")
		h.state = hTagName
	case hBeforeAttr, hAttrName, hAfterAttr, hAfterQuote, hSlash:
		c.err(pos, "values go inside the quotes of an attribute: `title=\"{x}\"`; for an attribute that is there or not, write the tag twice: `if on { html\"<input checked>\" } else { html\"<input>\" }`", "a value cannot be put among the attributes of a tag")
		h.state, h.attr = hAttrName, "x"
	case hBeforeVal, hUnquoted:
		c.err(pos, "write `=\"{...}\"`", "an attribute value needs quotes")
		h.state = hUnquoted
	case hQuoted:
		attr := h.attrKey()
		switch t := prune(q.X.Type()); {
		case attr == "style":
			c.err(pos, css, "values cannot be inserted into a style attribute")
		case strings.HasPrefix(attr, "on") || attr == "srcdoc":
			c.err(pos, "put the value into a `data-...` attribute and read it from there", "values cannot be inserted into `%s`, whose value is run as code", attr)
		case (h.tag == "script" && attr == "src" || h.tag == "base" && attr == "href") && !ownAddress.MatchString(h.before):
			c.err(pos, "begin the address with fixed text: `/static/{name}.js`", "a value cannot decide from where `<%s>` loads code", h.tag)
		case h.scheme != "":
			c.err(pos, "insert the whole address: `href=\"{url}\"`; addresses that could run code are then removed", "a value cannot be inserted into a `%s:` address", h.scheme)
		case t.K == kHtml || t.K == kList && prune(t.Args[0]).K == kHtml:
			c.err(pos, "", "Html cannot be inserted into a tag")
		}
		h.values++
		h.lit = ""
		h.before += "x"
	default:
		h.text += "x"
	}
}

// --- generated code ---

func (g *gen) htmlCode(e *FStr) string {
	// the pieces are generated like an f-string, then everything but Html is escaped
	isHtml := func(t *Type) bool { return t.K == kHtml || t.K == kList && prune(t.Args[0]).K == kHtml }
	var xs []Expr
	for _, q := range e.Parts {
		if q.X == nil {
		} else if isHtml(prune(q.X.Type())) {
			xs = append(xs, q.X)
		} else {
			xs = append(xs, &FStr{node: node{e.pos, tyStr}, Parts: []*FmtPart{q}})
		}
	}
	a := g.exprs(xs...)
	var out, address []string
	spans, inside := e.urls, false
	put := func(s string) {
		if inside {
			address = append(address, s)
		} else {
			out = append(out, s)
		}
	}
	for i, q := range e.Parts {
		if q.X != nil {
			v := a[0]
			a = a[1:]
			switch t := prune(q.X.Type()); {
			case t.K == kHtml:
				put("string(" + v + ")")
			case isHtml(t):
				put("joinHtml(" + v + ")")
			default:
				put("escapeHTML(" + v + ")")
			}
			continue
		}
		done := 0
		for upTo := func(to int) {
			if to > done {
				put(strconv.Quote(q.Lit[done:to]))
				done = to
			}
		}; ; {
			if !inside && len(spans) > 0 && spans[0].from[0] == i {
				upTo(spans[0].from[1])
				inside = true
			} else if inside && spans[0].to[0] == i {
				upTo(spans[0].to[1])
				inside = false
				out = append(out, fmt.Sprintf("address(%v, %s)", spans[0].list, strings.Join(address, " + ")))
				address, spans = nil, spans[1:]
			} else {
				upTo(len(q.Lit))
				break
			}
		}
	}
	if len(out) == 0 {
		return `Html("")`
	}
	return "Html(" + strings.Join(out, " + ") + ")"
}
