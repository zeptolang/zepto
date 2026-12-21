package native

import (
	"bytes"
	"debug/elf"
	_ "embed"
	"encoding/binary"
	"fmt"
	"sync"
)

// The runtime, compiled from rt/*.c by rt/build.sh: one position-independent image without
// relocations. It is copied into every program; its symbol table gives the addresses to call.
//
//go:embed rt/rt_arm64.elf
var rtARM64 []byte

// The TLS blob for fetch, from tls/build.sh: an image of the same shape, with relocations of its own that
// the runtime applies at the first https request (rt/tls.c).
//
//go:embed rt/tls_arm64.elf
var tlsARM64 []byte

type tlsImage struct {
	text, data []byte // the two parts of the file
	dataAt     uint64 // the address of data, with text at 0
	memEnd     uint64 // the end of data with its zero bytes
}

func loadTLS() (*tlsImage, error) {
	f, err := elf.NewFile(bytes.NewReader(tlsARM64))
	if err != nil {
		return nil, err
	}
	t := &tlsImage{}
	for _, p := range f.Progs {
		if p.Type != elf.PT_LOAD {
			continue
		}
		b := tlsARM64[p.Off : p.Off+p.Filesz]
		if p.Flags&elf.PF_W != 0 {
			t.data, t.dataAt, t.memEnd = b, p.Vaddr, p.Vaddr+p.Memsz
		} else {
			t.text = b
		}
	}
	return t, nil
}

type rtImage struct {
	file      []byte // the bytes of the loadable part
	syms      map[string]uint64
	data      uint64 // the writable part: [data, dataEnd), also the end of the image in memory
	dataEnd   uint64
	dataOff   uint64 // its offset in file
	textEnd   uint64 // end of the read-only part in file and in memory
	textStart uint64 // where its code starts; the bytes before it are not used
	err       error
}

var (
	rtOnce sync.Once
	rtImg  rtImage
)

func loadRT() *rtImage {
	rtOnce.Do(func() {
		r := &rtImg
		f, err := elf.NewFile(bytes.NewReader(rtARM64))
		if err != nil {
			r.err = err
			return
		}
		var end uint64
		for _, p := range f.Progs {
			if p.Type != elf.PT_LOAD {
				continue
			}
			if p.Off+p.Filesz > end {
				end = p.Off + p.Filesz
			}
			if p.Flags&elf.PF_W != 0 {
				r.data, r.dataEnd, r.dataOff = p.Vaddr, p.Vaddr+p.Memsz, p.Off
			} else {
				r.textEnd = p.Off + p.Filesz
			}
		}
		r.file = rtARM64[:end]
		if s := f.Section(".text"); s != nil {
			r.textStart = s.Offset
		}
		r.syms = map[string]uint64{}
		syms, err := f.Symbols()
		if err != nil {
			r.err = err
			return
		}
		for _, s := range syms {
			if s.Section != elf.SHN_UNDEF && s.Name != "" {
				r.syms[s.Name] = s.Value
			}
		}
	})
	return &rtImg
}

// HasRuntime reports whether the runtime has a function of this name.
func HasRuntime(name string) bool {
	_, ok := loadRT().syms[name]
	return ok
}

// Debug, if set, gets the text of every function after Optimize (ZEPTO_NATIVE_IR=1).
var Debug func(text string)

func alignUp(n, a uint64) uint64 { return (n + a - 1) &^ (a - 1) }

const pageSize = 0x10000 // the largest page size of ARM64 systems

// Build compiles the module for a target, "linux/arm64" or "darwin/arm64", and returns the executable file.
func Build(m *Module, target string) ([]byte, error) {
	if target != "linux/arm64" && target != "darwin/arm64" {
		return nil, fmt.Errorf("native: target %s is not supported yet", target)
	}
	rt := loadRT()
	if rt.err != nil {
		return nil, rt.err
	}
	darwin := target == "darwin/arm64"
	p := compile(m, startStub(m, darwin))
	if darwin {
		return buildMachO(p, rt)
	}
	return buildELF(p, rt)
}

type placed struct {
	at   int // word index in the text
	rels []Rel
}

// program is the machine code of a module before its addresses are known.
type program struct {
	m    *Module
	text []uint32 // the start stub, then the functions
	all  []placed
	fnAt map[string]int
}

// layout says where the pieces of a program are in memory.
type layout struct {
	rt          uint64 // offset 0 of the runtime image
	text        uint64
	data        uint64
	bss, bssEnd uint64 // the zeroed globals
	tls         uint64 // offset 0 of the TLS blob
}

// startStub is the entry point: it calls rt_start(argc, argv, envp, &info) with a ProgInfo on the stack.
// Linux leaves argc and argv on the stack; dyld calls the entry like a C main, with them in x0-x2.
func startStub(m *Module, darwin bool) *a64 {
	stub := &a64{}
	if !darwin {
		stub.emit(0xF94003E0) // ldr x0, [sp]             argc
		stub.emit(0x910023E1) // add x1, sp, #8           argv
		stub.emit(0x91000402) // add x2, x0, #1
		stub.emit(0x8B020C22) // add x2, x1, x2, lsl #3   envp
	}
	stub.emit(0xD10143FF) // sub sp, sp, #80
	for i, s := range []string{m.Main, m.Init, "$bss", "$bss_end", "$rtdata", "$rtdata_end", "", "$text", "$lines"} {
		if s == "" {
			continue // the system, below
		}
		stub.rel(RelPage, s, 0)
		stub.emit(0x90000000 | 9)
		stub.rel(RelLo12, s, 0)
		stub.emit(0x91000000 | 9<<5 | 9)
		stub.mem(strX, 9, sp, int64(i)*8, 8)
	}
	if darwin {
		stub.emit(0xD2800029) // mov x9, #1
		stub.emit(0xF9001BE9) // str x9, [sp, #48]        os = macOS
	} else {
		stub.emit(0xF9001BFF) // str xzr, [sp, #48]       os = Linux
	}
	stub.emit(0x910003E3) // mov x3, sp
	stub.call("rt_start")
	return stub
}

func compile(m *Module, stub *a64) *program {
	p := &program{m: m, text: stub.w, all: []placed{{0, stub.rels}}, fnAt: map[string]int{}}
	var lines []lineEntry
	for _, f := range m.Funcs {
		Optimize(f)
		if Debug != nil {
			Debug(f.String())
		}
		w, rels, ls := compileARM64(f)
		p.fnAt[f.Name] = len(p.text)
		if f.Where != "" {
			for _, l := range ls {
				lines = append(lines, lineEntry{len(p.text) + l.At, l.Line, l.File, f.Where})
			}
		}
		p.all = append(p.all, placed{len(p.text), rels})
		p.text = append(p.text, w...)
	}
	m.lineTable(lines)
	return p
}

type lineEntry struct {
	at         int // word index in the text of the return address
	line, file int32
	fn         string
}

// lineTable adds the data "$lines" that the runtime reads for the "at file:line in fn" lines of
// an error nothing catches: {n, n entries {return address in words from $text, line, offset of the
// file name, offset of the function name}, the names}, sorted by address, names ending in a NUL.
func (m *Module) lineTable(es []lineEntry) {
	names := map[string]uint32{}
	var pool []byte
	name := func(s string) uint32 {
		if off, ok := names[s]; ok {
			return off
		}
		names[s] = uint32(len(pool))
		pool = append(append(pool, s...), 0)
		return names[s]
	}
	b := binary.LittleEndian.AppendUint64(nil, uint64(len(es)))
	for _, e := range es { // already in order of the code
		file := ""
		if int(e.file) < len(m.Files) {
			file = m.Files[e.file]
		}
		b = binary.LittleEndian.AppendUint32(b, uint32(e.at))
		b = binary.LittleEndian.AppendUint32(b, uint32(e.line))
		b = binary.LittleEndian.AppendUint32(b, name(file))
		b = binary.LittleEndian.AppendUint32(b, name(e.fn))
	}
	sym := m.AddData(append(b, pool...))
	if m.DataSym == nil {
		m.DataSym = map[string]int{}
	}
	m.DataSym["$lines"] = m.DataSym[sym]
}

// link fills in the calls and addresses of the code, and returns the data with its absolute addresses
// for the program loaded at l.
func (p *program) link(rt *rtImage, l layout) ([]byte, error) {
	m := p.m
	resolve := func(sym string) (uint64, error) {
		switch sym {
		case "bss", "$bss":
			return l.bss, nil
		case "$bss_end":
			return l.bssEnd, nil
		case "$rtdata":
			return l.rt + rt.data, nil
		case "$rtdata_end":
			return l.rt + rt.dataEnd, nil
		case "$text":
			return l.text, nil
		case "$tlsimage":
			return l.tls, nil
		}
		if at, ok := p.fnAt[sym]; ok {
			return l.text + uint64(at)*4, nil
		}
		if off, ok := m.DataSym[sym]; ok {
			return l.data + uint64(off), nil
		}
		if v, ok := rt.syms[sym]; ok {
			return l.rt + v, nil
		}
		return 0, fmt.Errorf("native: the runtime has no `%s`", sym)
	}
	text := p.text
	for _, pl := range p.all {
		for _, r := range pl.rels {
			target, err := resolve(r.Sym)
			if err != nil {
				return nil, err
			}
			target += uint64(r.Add)
			at := pl.at + r.At
			pc := l.text + uint64(at)*4
			switch r.Kind {
			case RelCall:
				d := (int64(target) - int64(pc)) >> 2
				if d >= 1<<25 || d < -(1<<25) {
					return nil, fmt.Errorf("native: the program is too large for a direct call")
				}
				text[at] |= uint32(d) & 0x3ffffff
			case RelPage:
				d := int64(target>>12) - int64(pc>>12)
				text[at] |= uint32(d&3)<<29 | uint32(d>>2)&0x7ffff<<5
			case RelLo12:
				text[at] |= uint32(target&0xfff) << 10
			case RelLo12S:
				if target%8 != 0 {
					return nil, fmt.Errorf("native: misaligned global")
				}
				text[at] |= uint32(target&0xfff) / 8 << 10
			}
		}
	}
	data := append([]byte(nil), m.Data...)
	for _, r := range m.DataRel {
		target, err := resolve(r.Sym)
		if err != nil {
			return nil, err
		}
		binary.LittleEndian.PutUint64(data[r.Off:], target+uint64(r.Add))
	}
	return data, nil
}

// buildELF writes the executable for Linux: the runtime image at the start of the file (its unused
// ELF header becomes ours), then code, then data, at a fixed address.
func buildELF(p *program, rt *rtImage) ([]byte, error) {
	const base = 0x400000
	textOff := alignUp(uint64(len(rt.file)), 16)
	textAddr := alignUp(base+rt.dataEnd, pageSize) + textOff%pageSize
	textSize := uint64(len(p.text)) * 4
	dataOff := alignUp(textOff+textSize, 16)
	dataAddr := alignUp(textAddr+textSize, pageSize) + dataOff%pageSize
	bssAddr := alignUp(dataAddr+uint64(len(p.m.Data)), 16)
	bssEnd := bssAddr + alignUp(uint64(p.m.BSS), 16)
	// The blob starts at a multiple of 4 KB in the file and in memory, at the same place of a 64 KB page.
	var tls *tlsImage
	var tlsOff, tlsAddr uint64
	if p.m.TLS {
		var err error
		if tls, err = loadTLS(); err != nil {
			return nil, err
		}
		tlsOff = alignUp(dataOff+uint64(len(p.m.Data)), 0x1000)
		tlsAddr = alignUp(bssEnd, pageSize) + tlsOff%pageSize
	}
	data, err := p.link(rt, layout{base, textAddr, dataAddr, bssAddr, bssEnd, tlsAddr})
	if err != nil {
		return nil, err
	}
	out := make([]byte, dataOff, dataOff+uint64(len(data)))
	copy(out, rt.file)
	for i, w := range p.text {
		binary.LittleEndian.PutUint32(out[textOff+uint64(i)*4:], w)
	}
	out = append(out, data...)
	if tls != nil {
		out = append(out, make([]byte, tlsOff-uint64(len(out)))...)
		out = append(append(out, tls.text...), tls.data...)
	}
	// The ELF header and five to seven program headers must fit before the code of the runtime.
	type phdr struct {
		typ, flags                              uint32
		off, vaddr, paddr, filesz, memsz, align uint64
	}
	hs := []phdr{
		{1, 5, 0, base, base, rt.textEnd, rt.textEnd, pageSize},
		{1, 6, rt.dataOff, base + rt.data, base + rt.data, uint64(len(rt.file)) - rt.dataOff, rt.dataEnd - rt.data, pageSize},
		{1, 5, textOff, textAddr, textAddr, textSize, textSize, pageSize},
		{1, 6, dataOff, dataAddr, dataAddr, uint64(len(data)), bssEnd - dataAddr, pageSize},
		{0x6474e551, 6, 0, 0, 0, 0, 0, 16}, // PT_GNU_STACK: the stack is not executable
	}
	if tls != nil {
		n, d := uint64(len(tls.text)), uint64(len(tls.data))
		hs = append(hs, phdr{1, 5, tlsOff, tlsAddr, tlsAddr, n, n, pageSize},
			phdr{1, 6, tlsOff + n, tlsAddr + tls.dataAt, tlsAddr + tls.dataAt, d, tls.memEnd - tls.dataAt, pageSize})
	}
	head := make([]byte, 64+56*len(hs))
	if uint64(len(head)) > 0x400 || rt.textStart < 0x400 {
		return nil, fmt.Errorf("native: no room for the program headers")
	}
	copy(head, "\x7fELF\x02\x01\x01")
	le := binary.LittleEndian
	le.PutUint16(head[16:], 2)   // ET_EXEC
	le.PutUint16(head[18:], 183) // EM_AARCH64
	le.PutUint32(head[20:], 1)
	le.PutUint64(head[24:], textAddr) // entry: the stub
	le.PutUint64(head[32:], 64)       // program headers follow
	le.PutUint16(head[52:], 64)
	le.PutUint16(head[54:], 56)
	le.PutUint16(head[56:], uint16(len(hs)))
	le.PutUint16(head[58:], 64)
	for i, h := range hs {
		p := head[64+56*i:]
		le.PutUint32(p[0:], h.typ)
		le.PutUint32(p[4:], h.flags)
		for j, v := range [...]uint64{h.off, h.vaddr, h.paddr, h.filesz, h.memsz, h.align} {
			le.PutUint64(p[8+8*j:], v)
		}
	}
	for i := range out[:0x400] {
		out[i] = 0
	}
	copy(out, head)
	return out, nil
}
