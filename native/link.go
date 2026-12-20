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

func alignUp(n, a uint64) uint64 { return (n + a - 1) &^ (a - 1) }

const pageSize = 0x10000 // the largest page size of ARM64 systems

// Build compiles the module for Linux on ARM64 and returns the executable file.
func Build(m *Module) ([]byte, error) {
	rt := loadRT()
	if rt.err != nil {
		return nil, rt.err
	}
	const base = 0x400000
	// Code: the start stub, then the functions.
	type placed struct {
		at   int // word index in the text
		rels []Rel
	}
	var text []uint32
	var all []placed
	fnAt := map[string]int{}
	stub := &a64{}
	stub.emit(0xF94003E0) // ldr x0, [sp]             argc
	stub.emit(0x910023E1) // add x1, sp, #8           argv
	stub.emit(0x91000402) // add x2, x0, #1
	stub.emit(0x8B020C22) // add x2, x1, x2, lsl #3   envp
	stub.emit(0xD10103FF) // sub sp, sp, #64
	for i, s := range []string{m.Main, m.Init, "$bss", "$bss_end", "$rtdata", "$rtdata_end"} {
		stub.rel(RelPage, s, 0)
		stub.emit(0x90000000 | 9)
		stub.rel(RelLo12, s, 0)
		stub.emit(0x91000000 | 9<<5 | 9)
		stub.mem(strX, 9, sp, int64(i)*8, 8)
	}
	stub.emit(0xF9001BFF) // str xzr, [sp, #48]      os = Linux
	stub.emit(0x910003E3) // mov x3, sp
	stub.call("rt_start")
	text = append(text, stub.w...)
	all = append(all, placed{0, stub.rels})
	for _, f := range m.Funcs {
		w, rels := compileARM64(f)
		fnAt[f.Name] = len(text)
		all = append(all, placed{len(text), rels})
		text = append(text, w...)
	}
	// Layout: the runtime image at the start of the file (its unused ELF header becomes ours), then code, then data.
	textOff := alignUp(uint64(len(rt.file)), 16)
	textAddr := alignUp(base+rt.dataEnd, pageSize) + textOff%pageSize
	textSize := uint64(len(text)) * 4
	dataOff := alignUp(textOff+textSize, 16)
	dataAddr := alignUp(textAddr+textSize, pageSize) + dataOff%pageSize
	data := append([]byte(nil), m.Data...)
	bssAddr := alignUp(dataAddr+uint64(len(data)), 16)
	bssEnd := bssAddr + alignUp(uint64(m.BSS), 16)
	resolve := func(sym string) (uint64, error) {
		switch sym {
		case "bss", "$bss":
			return bssAddr, nil
		case "$bss_end":
			return bssEnd, nil
		case "$rtdata":
			return base + rt.data, nil
		case "$rtdata_end":
			return base + rt.dataEnd, nil
		}
		if at, ok := fnAt[sym]; ok {
			return textAddr + uint64(at)*4, nil
		}
		if off, ok := m.DataSym[sym]; ok {
			return dataAddr + uint64(off), nil
		}
		if v, ok := rt.syms[sym]; ok {
			return base + v, nil
		}
		return 0, fmt.Errorf("native: the runtime has no `%s`", sym)
	}
	for _, p := range all {
		for _, r := range p.rels {
			target, err := resolve(r.Sym)
			if err != nil {
				return nil, err
			}
			target += uint64(r.Add)
			at := p.at + r.At
			pc := textAddr + uint64(at)*4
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
	for _, r := range m.DataRel {
		target, err := resolve(r.Sym)
		if err != nil {
			return nil, err
		}
		binary.LittleEndian.PutUint64(data[r.Off:], target+uint64(r.Add))
	}
	out := make([]byte, dataOff, dataOff+uint64(len(data)))
	copy(out, rt.file)
	for i, w := range text {
		binary.LittleEndian.PutUint32(out[textOff+uint64(i)*4:], w)
	}
	out = append(out, data...)
	// The ELF header and five program headers must fit before the code of the runtime.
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
