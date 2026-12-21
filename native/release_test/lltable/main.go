// lltable DSYM OUT writes the table of places of a release build, see native/lllines.go.
// lltable -code PROGRAM writes where the code is, to compare two links: the sections of code and the functions with their
// addresses (on ELF the code itself differs where it refers to data, which the table moves).
package main

import (
	"crypto/sha256"
	"debug/elf"
	"debug/macho"
	"fmt"
	"os"

	"github.com/zeptolang/zepto/native"
)

func main() {
	if len(os.Args) == 3 && os.Args[1] == "-code" {
		if err := code(os.Args[2]); err != nil {
			fmt.Fprintln(os.Stderr, "lltable:", err)
			os.Exit(1)
		}
		return
	}
	b, err := native.LineTable(os.Args[1])
	if err == nil {
		err = os.WriteFile(os.Args[2], b, 0o644)
	}
	if err != nil {
		fmt.Fprintln(os.Stderr, "lltable:", err)
		os.Exit(1)
	}
}

func code(path string) error {
	if f, err := elf.Open(path); err == nil {
		defer f.Close()
		for _, s := range f.Sections {
			if s.Flags&elf.SHF_EXECINSTR != 0 {
				fmt.Printf("%s %#x %d\n", s.Name, s.Addr, s.Size)
			}
		}
		syms, err := f.Symbols()
		if err != nil {
			return err
		}
		for _, s := range syms {
			if elf.ST_TYPE(s.Info) == elf.STT_FUNC {
				fmt.Printf("%s %#x %d\n", s.Name, s.Value, s.Size)
			}
		}
		return nil
	}
	f, err := macho.Open(path)
	if err != nil {
		return err
	}
	defer f.Close()
	for _, s := range f.Sections {
		if s.Seg == "__TEXT" {
			b, err := s.Data()
			if err != nil {
				return err
			}
			fmt.Printf("%s %#x %d %x\n", s.Name, s.Addr, s.Size, sha256.Sum256(b))
		}
	}
	return nil
}
