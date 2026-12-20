package native

import (
	"debug/dwarf"
	"debug/elf"
	"debug/macho"
	"encoding/binary"
	"fmt"
	"os"
	"sort"
	"strings"
)

// The lines "    at file:line in fn" of the release build. llgen.go gives every call the place of its instruction as
// debug information (!dbg), LLVM carries it through all its passes, also into functions that it inlines, and dsymutil
// links it. LineTable reads it back from there and writes the table that the runtime searches (release_test/lines.c).

// llplaces collects the debug information of a module.
type llplaces struct {
	on    bool
	m     *Module
	b     strings.Builder
	n     int // the next number of a metadata node
	unit  int
	files map[int32]int
	locs  map[[3]int]int // scope, line, file -> location
	scope int            // of the function being written
	file  int32          // and its file
	block map[int32]int  // file -> scope for the calls of this function that come from another file
	subs  int            // the empty type of all functions
}

const llFirstNode = 100 // the nodes before are those of llTail

func newPlaces(m *Module, darwin bool) llplaces {
	return llplaces{on: os.Getenv("ZEPTO_LL_LINES") != "0", m: m, n: llFirstNode, files: map[int32]int{}, locs: map[[3]int]int{}}
}

func (p *llplaces) node(format string, a ...any) int {
	p.n++
	fmt.Fprintf(&p.b, "!%d = %s\n", p.n, fmt.Sprintf(format, a...))
	return p.n
}

func llquote(s string) string {
	var b strings.Builder
	for i := 0; i < len(s); i++ {
		if c := s[i]; c < 32 || c > 126 || c == '"' || c == '\\' {
			fmt.Fprintf(&b, `\%02X`, c)
		} else {
			b.WriteByte(c)
		}
	}
	return b.String()
}

func (p *llplaces) fileNode(f int32) int {
	if n, ok := p.files[f]; ok {
		return n
	}
	name := ""
	if int(f) < len(p.m.Files) {
		name = p.m.Files[f]
	}
	p.files[f] = p.node(`!DIFile(filename: "%s", directory: "/")`, llquote(name))
	return p.files[f]
}

// scope starts the debug information of a function and returns what its definition carries. A function without a name
// for errors (Func.Where, those of the prelude) is called "-": LineTable leaves it out.
func (g *llgen) scope(f *Func) string {
	p := &g.places
	if !p.on {
		return ""
	}
	if p.unit == 0 {
		p.n++
		p.unit = p.n // written by finish
		p.subs = p.node("!DISubroutineType(types: !{null})")
	}
	p.file = 0
	for _, b := range f.Blocks {
		for i := range b.Ins {
			if b.Ins[i].Line > 0 {
				p.file = b.Ins[i].File
				goto found
			}
		}
	}
found:
	name := f.Where
	if name == "" {
		name = "-"
	}
	file := p.fileNode(p.file)
	p.scope = p.node(`distinct !DISubprogram(name: "%s", linkageName: "%s", scope: !%d, file: !%d, line: 0, type: !%d, spFlags: DISPFlagLocalToUnit | DISPFlagDefinition | DISPFlagOptimized, unit: !%d)`,
		llquote(name), llquote("z."+f.Name), file, file, p.subs, p.unit)
	p.block = map[int32]int{p.file: p.scope}
	return fmt.Sprintf(" !dbg !%d", p.scope)
}

// at is the place of an instruction that calls something; line 0 says that there is none.
func (g *llgen) at(i *Ins) string {
	p := &g.places
	if !p.on {
		return ""
	}
	line, file := int32(0), p.file
	if i != nil && i.Line > 0 {
		line, file = i.Line, i.File
	}
	scope, ok := p.block[file]
	if !ok {
		scope = p.node("!DILexicalBlockFile(scope: !%d, file: !%d, discriminator: 0)", p.scope, p.fileNode(file))
		p.block[file] = scope
	}
	k := [3]int{scope, int(line), int(file)}
	if _, ok := p.locs[k]; !ok {
		p.locs[k] = p.node("!DILocation(line: %d, scope: !%d)", line, scope)
	}
	return fmt.Sprintf(", !dbg !%d", p.locs[k])
}

func (p *llplaces) finish(g *llgen) {
	if !p.on || p.unit == 0 {
		return
	}
	file := p.fileNode(0)
	fmt.Fprintf(&p.b, "!%d = distinct !DICompileUnit(language: DW_LANG_C99, file: !%d, producer: \"zepto\", isOptimized: true, runtimeVersion: 0, emissionKind: FullDebug)\n", p.unit, file)
	a, b := p.node(`!{i32 7, !"Dwarf Version", i32 4}`), p.node(`!{i32 2, !"Debug Info Version", i32 3}`)
	fmt.Fprintf(&p.b, "!llvm.dbg.cu = !{!%d}\n!llvm.module.flags = !{!%d, !%d}\n", p.unit, a, b)
}

// LineTable makes the table of places from the debug information of a program: an ELF executable, or for macOS the flat
// dSYM file that dsymutil linked:
//
//	{n as 8 bytes, n entries {address, line, file name, function name}, the names}
//
// as Module.lineTable does, but an address is the first byte, from the start of the image, of a range that reaches to
// the next address, so that nothing here knows how long the instruction of a call is. A range whose code was inlined
// has an entry for every function, the innermost first; one without a place has a single entry with line 0.
func LineTable(dsym string) ([]byte, error) {
	var d *dwarf.Data
	var base uint64 // where the image starts in memory
	if f, err := elf.Open(dsym); err == nil {
		defer f.Close()
		if d, err = f.DWARF(); err != nil {
			return nil, err
		}
		base = ^uint64(0)
		for _, p := range f.Progs {
			if p.Type == elf.PT_LOAD && p.Vaddr-p.Off < base {
				base = p.Vaddr - p.Off
			}
		}
	} else {
		f, err := macho.Open(dsym)
		if err != nil {
			return nil, err
		}
		defer f.Close()
		if d, err = f.DWARF(); err != nil {
			return nil, err
		}
		if t := f.Segment("__TEXT"); t != nil {
			base = t.Addr
		}
	}
	type call struct {
		file string
		line int64
	}
	type span struct {
		lo, hi uint64
		depth  int
		name   string
		from   call // where an inlined function was called
	}
	var spans []span
	type row struct {
		at   uint64
		file string
		line int
		end  bool
	}
	var rows []row
	names := map[dwarf.Offset]string{}
	nameOf := func(e *dwarf.Entry) string {
		for e != nil {
			if n, ok := e.Val(dwarf.AttrName).(string); ok {
				return n
			}
			o, ok := e.Val(dwarf.AttrAbstractOrigin).(dwarf.Offset)
			if !ok {
				if o, ok = e.Val(dwarf.AttrSpecification).(dwarf.Offset); !ok {
					return "-"
				}
			}
			if n, ok := names[o]; ok {
				return n
			}
			r := d.Reader()
			r.Seek(o)
			e, _ = r.Next()
			if e != nil {
				if n, ok := e.Val(dwarf.AttrName).(string); ok {
					names[o] = n
				}
			}
		}
		return "-"
	}
	clean := func(s string) string { return strings.TrimPrefix(s, "/") }
	r := d.Reader()
	var files []*dwarf.LineFile
	depth := 0
	for {
		e, err := r.Next()
		if err != nil {
			return nil, err
		}
		if e == nil {
			break
		}
		if e.Tag == 0 {
			depth--
			continue
		}
		switch e.Tag {
		case dwarf.TagCompileUnit:
			lr, err := d.LineReader(e)
			if err != nil {
				return nil, err
			}
			files = nil
			if lr != nil {
				var l dwarf.LineEntry
				for lr.Next(&l) == nil {
					name := ""
					if l.File != nil {
						name = clean(l.File.Name)
					}
					rows = append(rows, row{l.Address, name, l.Line, l.EndSequence})
				}
				files = lr.Files()
			}
		case dwarf.TagSubprogram, dwarf.TagInlinedSubroutine:
			rs, err := d.Ranges(e)
			if err != nil {
				return nil, err
			}
			s := span{depth: depth, name: nameOf(e)}
			if e.Tag == dwarf.TagInlinedSubroutine {
				if k, ok := e.Val(dwarf.AttrCallFile).(int64); ok && int(k) < len(files) && files[k] != nil {
					s.from.file = clean(files[k].Name)
				}
				s.from.line, _ = e.Val(dwarf.AttrCallLine).(int64)
			}
			for _, x := range rs {
				s.lo, s.hi = x[0], x[1]
				spans = append(spans, s)
			}
		}
		if e.Children {
			depth++
		}
	}
	sort.SliceStable(rows, func(a, b int) bool { // the end of one function before the start of the next at the same address
		return rows[a].at < rows[b].at || rows[a].at == rows[b].at && rows[a].end && !rows[b].end
	})
	sort.SliceStable(spans, func(a, b int) bool {
		return spans[a].lo < spans[b].lo || spans[a].lo == spans[b].lo && spans[a].depth < spans[b].depth
	})
	// Sweep over the rows with the functions that are open at each.
	var pool []byte
	at := map[string]uint32{}
	text := func(s string) uint32 {
		if _, ok := at[s]; !ok {
			at[s] = uint32(len(pool))
			pool = append(append(pool, s...), 0)
		}
		return at[s]
	}
	var out []byte
	n, next := 0, 0
	var open []span
	last := ""
	for k, w := range rows {
		if k+1 < len(rows) && rows[k+1].at == w.at { // several rows at one address: the last one counts
			continue
		}
		for ; next < len(spans) && spans[next].lo <= w.at; next++ {
			open = append(open, spans[next])
		}
		live := open[:0]
		for _, s := range open {
			if s.hi > w.at {
				live = append(live, s)
			}
		}
		open = live
		entry := func(b []byte, line int64, file, fn string) []byte {
			b = binary.LittleEndian.AppendUint32(b, uint32(line))
			b = binary.LittleEndian.AppendUint32(b, text(file))
			return binary.LittleEndian.AppendUint32(b, text(fn))
		}
		var es [][]byte
		if !w.end {
			sort.SliceStable(open, func(a, b int) bool { return open[a].depth < open[b].depth })
			file, line := w.file, int64(w.line)
			for j := len(open) - 1; j >= 0; j-- {
				if line > 0 && open[j].name != "-" {
					es = append(es, entry(nil, line, file, open[j].name))
				}
				file, line = open[j].from.file, open[j].from.line
			}
		}
		if es == nil {
			es = append(es, entry(nil, 0, "", ""))
		}
		all := ""
		for _, e := range es {
			all += string(e)
		}
		if all == last { // the range before goes on
			continue
		}
		last = all
		for _, e := range es {
			out = binary.LittleEndian.AppendUint32(out, uint32(w.at-base))
			out = append(out, e...)
			n++
		}
	}
	return append(append(binary.LittleEndian.AppendUint64(nil, uint64(n)), out...), pool...), nil
}
