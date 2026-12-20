//go:build ignore

// The part of the compiler that native/rt/regex.c needs. It belongs next to nativeobj.go (without the first
// line); it is here because the tests are its only user so far.
package main

import (
	"encoding/binary"
	"fmt"
	"regexp/syntax"
	"slices"
	"unicode"
)

// regexProgram translates the pattern of a rule, which the checker has accepted, into the program that
// rule_pattern runs: the bytes of a string constant, in the format described in native/rt/regex.c.
func regexProgram(pattern string) string {
	re, err := syntax.Parse(pattern, syntax.Perl)
	if err != nil {
		panic(err)
	}
	prog, err := syntax.Compile(re.Simplify())
	if err != nil {
		panic(err)
	}
	const (
		opFail = iota
		opMatch
		opChar
		opSet
		opAlt
		opLook
	)
	// skip passes over the instructions that do nothing here.
	skip := func(i uint32) uint32 {
		for prog.Inst[i].Op == syntax.InstNop || prog.Inst[i].Op == syntax.InstCapture {
			i = prog.Inst[i].Out
		}
		return i
	}
	order := []uint32{skip(uint32(prog.Start))} // the instructions that can be reached
	number := map[uint32]uint32{order[0]: 0}
	to := func(i uint32) uint32 {
		i = skip(i)
		n, ok := number[i]
		if !ok {
			n = uint32(len(order))
			number[i] = n
			order = append(order, i)
		}
		return n
	}
	var code, sets []uint32
	type use struct{ code, set int } // the word of an instruction that gets the place of a set
	var uses []use
	known := map[string]int{}
	looks := uint32(0)
	for k := 0; k < len(order); k++ { // order grows
		in := prog.Inst[order[k]]
		switch in.Op {
		case syntax.InstFail:
			code = append(code, opFail, 0)
		case syntax.InstMatch:
			code = append(code, opMatch, 0)
		case syntax.InstAlt, syntax.InstAltMatch:
			code = append(code, opAlt|to(in.Arg)<<3, to(in.Out))
		case syntax.InstEmptyWidth:
			looks = 1
			code = append(code, opLook|in.Arg<<3, to(in.Out))
		default: // a character
			rs := in.Rune
			if len(rs) == 1 {
				r := rs[0]
				rs = []rune{r, r}
				if syntax.Flags(in.Arg)&syntax.FoldCase != 0 {
					for f := unicode.SimpleFold(r); f != r; f = unicode.SimpleFold(f) {
						rs = append(rs, f, f)
					}
				}
			}
			if len(rs) == 2 && rs[0] == rs[1] {
				code = append(code, opChar|uint32(rs[0])<<3, to(in.Out))
				continue
			}
			set := runeSet(rs)
			key := fmt.Sprint(set)
			at, ok := known[key]
			if !ok {
				at = len(sets)
				known[key] = at
				sets = append(sets, set...)
			}
			uses = append(uses, use{len(code), at})
			code = append(code, opSet, to(in.Out))
		}
	}
	for _, u := range uses {
		code[u.code] |= uint32(3+len(code)+u.set) << 3
	}
	var b []byte
	for _, w := range slices.Concat([]uint32{uint32(len(order)), 0, looks}, code, sets) {
		b = binary.LittleEndian.AppendUint32(b, w)
	}
	return string(b)
}

// runeSet writes pairs of lo, hi as a set: a bit for each ASCII character, then the ranges from 0x80 on.
func runeSet(rs []rune) []uint32 {
	var pairs [][2]rune
	for i := 0; i < len(rs); i += 2 {
		pairs = append(pairs, [2]rune{rs[i], rs[i+1]})
	}
	slices.SortFunc(pairs, func(a, b [2]rune) int { return int(a[0] - b[0]) })
	set := make([]uint32, 5)
	for _, p := range pairs {
		for r := p[0]; r <= p[1] && r < 0x80; r++ {
			set[r/32] |= 1 << (r % 32)
		}
		if p[1] >= 0x80 {
			set = append(set, uint32(max(p[0], 0x80)), uint32(p[1]))
			set[4]++
		}
	}
	return set
}
