package native

import "sort"

// Optimize makes the two improvements that matter most for loops over lists and strings. Both are
// about the header words of a list or string (length, data pointer), which only calls can change:
//
//   - inside a block, a header word is loaded once, and an index is checked once against it;
//   - a loop without calls loads the header words of values it does not assign before it starts.
//
// The translator marks such loads with Hdr and guarantees that their base is a valid pointer
// wherever the register is defined.
func Optimize(f *Func) {
	if !Opt {
		return
	}
	simplify(f)
	hoist(f)
	for _, b := range f.Blocks {
		localCSE(b)
	}
	simplify(f)
}

// Opt can be set to false to see what the program does without Optimize (ZEPTO_NATIVE_OPT=0).
var Opt = true

type hdrKey struct {
	base Reg
	off  int64
}

func localCSE(b *Block) {
	avail := map[hdrKey]Reg{}
	alias := map[Reg]Reg{} // the register holds the same value as another one
	checked := map[[2]Reg]bool{}
	canon := func(r Reg) Reg {
		if a, ok := alias[r]; ok {
			return a
		}
		return r
	}
	kill := func(r Reg) { // r gets a new value
		delete(alias, r)
		for k, v := range alias {
			if v == r {
				delete(alias, k)
			}
		}
		for k, v := range avail {
			if k.base == r || v == r {
				delete(avail, k)
			}
		}
		for k := range checked {
			if k[0] == r || k[1] == r {
				delete(checked, k)
			}
		}
	}
	for i := range b.Ins {
		ins := &b.Ins[i]
		switch {
		case ins.Op == OpCall || ins.Op == OpCallR:
			avail = map[hdrKey]Reg{}
		case ins.Op == OpLoad && ins.Hdr:
			k := hdrKey{canon(ins.A), ins.Imm}
			dst := ins.Dst
			if prev, ok := avail[k]; ok && prev != dst {
				*ins = NewIns(OpMov)
				ins.Dst, ins.A = dst, prev
				kill(dst)
				alias[dst] = canon(prev)
			} else {
				kill(dst)
				avail[k] = dst
			}
			continue
		case ins.Op == OpMov:
			a := canon(ins.A)
			kill(ins.Dst)
			if a != ins.Dst {
				alias[ins.Dst] = a
			}
			continue
		case ins.Op == OpBound && ins.B != NoReg:
			k := [2]Reg{canon(ins.A), canon(ins.B)}
			if checked[k] {
				*ins = NewIns(OpNop)
			} else {
				checked[k] = true
			}
			continue
		}
		if ins.Dst != NoReg {
			kill(ins.Dst)
		}
	}
}

// hoist moves header loads out of loops that call nothing. Loops are found as jumps back to an
// earlier block; the blocks of a loop are contiguous because the translator places them in order.
func hoist(f *Func) {
	type loop struct{ head, end int }
	last := map[int]int{}
	for j, b := range f.Blocks {
		if len(b.Ins) == 0 {
			continue
		}
		t := &b.Ins[len(b.Ins)-1]
		for _, to := range [...]*Block{t.T, t.E} {
			if to != nil && to.ID <= j && j+1 > last[to.ID] {
				last[to.ID] = j + 1 // the loop that starts at to reaches at least to here
			}
		}
	}
	var loops []loop
	for h, e := range last {
		loops = append(loops, loop{h, e})
	}
	sort.Slice(loops, func(a, b int) bool { // inner loops first, so that their loads can move out again
		if la, lb := loops[a].end-loops[a].head, loops[b].end-loops[b].head; la != lb {
			return la < lb
		}
		return loops[a].head < loops[b].head
	})
	for _, l := range loops {
		if l.head == 0 {
			continue
		}
		pre := f.Blocks[l.head-1]
		if n := len(pre.Ins); n == 0 || pre.Ins[n-1].Op != OpJmp || pre.Ins[n-1].T != f.Blocks[l.head] {
			continue
		}
		ok := true
		assigned := map[Reg]bool{}
		for j, b := range f.Blocks {
			inside := j >= l.head && j < l.end
			if len(b.Ins) == 0 {
				continue
			}
			t := &b.Ins[len(b.Ins)-1]
			if !inside {
				if j != l.head-1 && (t.T == f.Blocks[l.head] || t.E == f.Blocks[l.head]) {
					ok = false // entered from somewhere else
				}
				continue
			}
			for i := range b.Ins {
				ins := &b.Ins[i]
				if (ins.Op == OpCall || ins.Op == OpCallR) && t.Op != OpDead {
					ok = false // a call that returns may change any list
				}
				if ins.Dst != NoReg {
					assigned[ins.Dst] = true
				}
			}
		}
		if !ok {
			continue
		}
		moved := map[hdrKey]Reg{}
		var out []Ins
		for j := l.head; j < l.end; j++ {
			b := f.Blocks[j]
			for i := range b.Ins {
				ins := &b.Ins[i]
				if ins.Op != OpLoad || !ins.Hdr || assigned[ins.A] {
					continue
				}
				k := hdrKey{ins.A, ins.Imm}
				h, done := moved[k]
				if !done {
					h = f.NewReg(I)
					moved[k] = h
					load := *ins
					load.Dst = h
					out = append(out, load)
				}
				dst := ins.Dst
				*ins = NewIns(OpMov)
				ins.Dst, ins.A = dst, h
			}
		}
		if len(out) > 0 {
			n := len(pre.Ins)
			jump := pre.Ins[n-1]
			pre.Ins = append(append(pre.Ins[:n-1:n-1], out...), jump)
		}
	}
}

// simplify cleans up after the translator and the passes above: a copy of a register that is
// assigned once is replaced by its source, a small constant becomes an immediate operand, and what
// nobody reads any more is dropped. Registers with one assignment whose assignment dominates their
// uses behave like SSA values, which is what makes this safe without building SSA.
func simplify(f *Func) {
	n := len(f.Class)
	count := func() (defs, uses []int) {
		defs, uses = make([]int, n), make([]int, n)
		for _, p := range f.Params {
			defs[p]++
		}
		for _, b := range f.Blocks {
			for i := range b.Ins {
				if d := b.Ins[i].Dst; d != NoReg {
					defs[d]++
				}
				b.Ins[i].uses(func(r Reg) { uses[r]++ })
			}
		}
		return
	}
	defs, _ := count()
	header := map[Reg]bool{} // registers whose list or string header is loaded: they are never none
	for _, b := range f.Blocks {
		for i := range b.Ins {
			if b.Ins[i].Op == OpLoad && b.Ins[i].Hdr {
				header[b.Ins[i].A] = true
			}
		}
	}
	repl := map[Reg]Reg{}
	konst := map[Reg]int64{}
	for _, b := range f.Blocks {
		for i := range b.Ins {
			ins := &b.Ins[i]
			switch {
			case ins.Op == OpMov && defs[ins.Dst] == 1 && defs[ins.A] == 1 && ins.Dst != ins.A && f.Class[ins.Dst] == f.Class[ins.A] &&
				(!header[ins.Dst] || header[ins.A]): // the source may be an optional that is none on another path, and hoist would load its header there
				repl[ins.Dst] = ins.A
			case ins.Op == OpConst && defs[ins.Dst] == 1:
				konst[ins.Dst] = ins.Imm
			}
		}
	}
	find := func(r Reg) Reg {
		for {
			s, ok := repl[r]
			if !ok {
				return r
			}
			r = s
		}
	}
	immediate := map[Op]bool{OpAdd: true, OpSub: true, OpMul: true, OpAnd: true, OpOr: true, OpXor: true, OpShl: true, OpShr: true, OpSar: true,
		OpSDiv: true, OpAddV: true, OpSubV: true, OpMulV: true, OpSet: true, OpBr: true, OpBound: true}
	for _, b := range f.Blocks {
		for i := range b.Ins {
			ins := &b.Ins[i]
			if _, gone := repl[ins.Dst]; gone && ins.Op == OpMov {
				*ins = NewIns(OpNop)
				continue
			}
			if ins.A != NoReg {
				ins.A = find(ins.A)
			}
			if ins.B != NoReg {
				ins.B = find(ins.B)
			}
			if ins.C != NoReg {
				ins.C = find(ins.C)
			}
			for k := range ins.Args {
				ins.Args[k] = find(ins.Args[k])
			}
			if v, ok := konst[ins.B]; ok && ins.B != NoReg && immediate[ins.Op] {
				ins.B, ins.Imm = NoReg, v
			}
		}
	}
	_, uses := count()
	for _, b := range f.Blocks { // a comparison that only feeds the branch after it becomes the branch
		for i := 0; i+1 < len(b.Ins); i++ {
			set, br := &b.Ins[i], &b.Ins[i+1]
			if (set.Op != OpSet && set.Op != OpFSet) || br.Op != OpBr || br.A != set.Dst || br.B != NoReg || br.Imm != 0 || uses[set.Dst] != 1 || defs[set.Dst] != 1 {
				continue
			}
			if br.Cond != NE && br.Cond != EQ {
				continue
			}
			t, e := br.T, br.E
			if br.Cond == EQ { // branch if the comparison is false
				t, e = e, t
			}
			*br = *set
			br.Dst, br.T, br.E = NoReg, t, e
			br.Op = OpBr
			if set.Op == OpFSet {
				br.Op = OpFBr
			}
			*set = NewIns(OpNop)
		}
	}
	_, uses = count()
	for _, b := range f.Blocks {
		for i := range b.Ins {
			ins := &b.Ins[i]
			pure := ins.Op == OpConst || ins.Op == OpFConst || ins.Op == OpAddr || ins.Op == OpMov || ins.Op == OpLoad && ins.Hdr
			if pure && uses[ins.Dst] == 0 {
				*ins = NewIns(OpNop)
			}
		}
	}
}
