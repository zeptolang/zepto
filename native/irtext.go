package native

import (
	"encoding/hex"
	"fmt"
	"os"
	"sort"
	"strings"
)

// The text of a module: everything Build needs, before Optimize and register allocation, so that the
// executable can be made from the text alone (by selfnative/, the back half written in Zepto). It is
// written by `zepto build --native --emit-ir OUT PATH`. One item per line, fields separated by one space:
//
//	zepto-ir 1
//	target linux/arm64                    or darwin/arm64
//	main NAME / init NAME / bss BYTES / opt 1|0 (0: ZEPTO_NATIVE_OPT=0, Optimize does nothing)
//	tls 1                                 optional; present only when Module.TLS is true
//	file NAME                             the files of the program, in order (the rest of the line)
//	data BYTES, then lines "x HEX" of up to 64 bytes
//	sym NAME OFFSET                       a symbol of the data, sorted by name
//	rel OFFSET SYM ADD                    8 bytes of the data hold the address of SYM + ADD
//	func NAME                             then, in this order:
//	regs CLASSES                          one letter per virtual register: i (integer) or f (float); "-" for none
//	params R...                           frame WORDS / noregs 0|1 / where TEXT (the rest of the line, may be empty)
//	block ID                              the blocks in order (ID is the index), each followed by its instructions:
//	OP DST A B C IMM COND SIZE HDR LINE FILE SYM T E ARG...
//	end                                   the end of the function
//
// In an instruction a missing register or block is -1 and a missing symbol "-"; OP is the name of the
// operation (see opNames), COND one of eq ne lt le gt ge ult uge.

// EmitIR, when not empty, is the file that the text of the module is written to before it is built.
var EmitIR string

var condText = [...]string{"eq", "ne", "lt", "le", "gt", "ge", "ult", "uge"}

// WriteText writes the text of m for target to the file path.
func WriteText(m *Module, target, path string) error {
	t, err := Text(m, target)
	if err != nil {
		return err
	}
	return os.WriteFile(path, []byte(t), 0o644)
}

// Text returns the text of m for target.
func Text(m *Module, target string) (string, error) {
	var s strings.Builder
	word := func(w string) error {
		if w == "" || w == "-" || strings.ContainsAny(w, " \t\r\n") {
			return fmt.Errorf("native: the name %q cannot be written as text", w)
		}
		return nil
	}
	line := func(w string) error {
		if strings.ContainsAny(w, "\r\n") {
			return fmt.Errorf("native: the text %q cannot be written on one line", w)
		}
		return nil
	}
	for _, w := range []string{m.Main, m.Init} {
		if err := word(w); err != nil {
			return "", err
		}
	}
	opt := 0
	if Opt {
		opt = 1
	}
	fmt.Fprintf(&s, "zepto-ir 1\ntarget %s\nmain %s\ninit %s\nbss %d\nopt %d\n", target, m.Main, m.Init, m.BSS, opt)
	if m.TLS {
		s.WriteString("tls 1\n")
	}
	for _, f := range m.Files {
		if err := line(f); err != nil {
			return "", err
		}
		fmt.Fprintf(&s, "file %s\n", f)
	}
	fmt.Fprintf(&s, "data %d\n", len(m.Data))
	for i := 0; i < len(m.Data); i += 64 {
		fmt.Fprintf(&s, "x %s\n", hex.EncodeToString(m.Data[i:min(i+64, len(m.Data))]))
	}
	names := make([]string, 0, len(m.DataSym))
	for n := range m.DataSym {
		if err := word(n); err != nil {
			return "", err
		}
		names = append(names, n)
	}
	sort.Strings(names)
	for _, n := range names {
		fmt.Fprintf(&s, "sym %s %d\n", n, m.DataSym[n])
	}
	for _, r := range m.DataRel {
		if err := word(r.Sym); err != nil {
			return "", err
		}
		fmt.Fprintf(&s, "rel %d %s %d\n", r.Off, r.Sym, r.Add)
	}
	reg := func(r Reg) string { return fmt.Sprint(int32(r)) }
	for _, f := range m.Funcs {
		if err := word(f.Name); err != nil {
			return "", err
		}
		if err := line(f.Where); err != nil {
			return "", err
		}
		cls := make([]byte, len(f.Class))
		for i, c := range f.Class {
			cls[i] = "if"[c]
		}
		if len(cls) == 0 {
			cls = []byte("-")
		}
		fmt.Fprintf(&s, "func %s\nregs %s\nparams", f.Name, cls)
		for _, p := range f.Params {
			s.WriteString(" " + reg(p))
		}
		noregs := 0
		if f.NoRegs {
			noregs = 1
		}
		fmt.Fprintf(&s, "\nframe %d\nnoregs %d\nwhere %s\n", f.FrameWords, noregs, f.Where)
		for bi, b := range f.Blocks {
			if b.ID != bi {
				return "", fmt.Errorf("native: block %d of %s is at place %d", b.ID, f.Name, bi)
			}
			fmt.Fprintf(&s, "block %d\n", bi)
			for k := range b.Ins {
				i := &b.Ins[k]
				name, ok := opNames[i.Op]
				if !ok {
					return "", fmt.Errorf("native: operation %d has no name", i.Op)
				}
				sym := i.Sym
				if sym == "" {
					sym = "-"
				} else if err := word(sym); err != nil {
					return "", err
				}
				blk := func(b *Block) string {
					if b == nil {
						return "-1"
					}
					return fmt.Sprint(b.ID)
				}
				hdr := 0
				if i.Hdr {
					hdr = 1
				}
				fmt.Fprintf(&s, "%s %s %s %s %s %d %s %d %d %d %d %s %s %s", name, reg(i.Dst), reg(i.A), reg(i.B), reg(i.C), i.Imm,
					condText[i.Cond], i.Size, hdr, i.Line, i.File, sym, blk(i.T), blk(i.E))
				for _, a := range i.Args {
					s.WriteString(" " + reg(a))
				}
				s.WriteString("\n")
			}
		}
		s.WriteString("end\n")
	}
	return s.String(), nil
}
