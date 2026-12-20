package native

import "sort"

// NewIns returns an instruction with no registers.
func NewIns(op Op) Ins { return Ins{Op: op, Dst: NoReg, A: NoReg, B: NoReg, C: NoReg} }

// pools of machine registers a backend offers to the allocator.
type regPools struct {
	saved   [2][]int // by class: registers that survive calls
	scratch [2][]int // by class: registers that calls destroy
	args    [2][]int // by class: registers that carry arguments; free between calls
}

type interval struct {
	r          Reg
	start, end int
	call       bool // a call happens while the value is needed
	arg        bool // the value is an argument or the result of a call, or a parameter
}

// allocate gives every virtual register a home: a machine register (>= 0) or a frame slot (^slot).
// It is linear scan over one live interval per register, from its first to its last live position.
func allocate(f *Func, pools regPools) (home []int32, nslots int, used [2]map[int]bool) {
	n := len(f.Class)
	home = make([]int32, n)
	used = [2]map[int]bool{{}, {}}
	if f.NoRegs {
		for i := range home {
			home[i] = ^int32(i)
		}
		return home, n, used
	}
	// Positions: every instruction has one; a block covers [first[b], last[b]].
	first, last := make([]int, len(f.Blocks)), make([]int, len(f.Blocks))
	pos := 0
	var calls []int
	for _, b := range f.Blocks {
		first[b.ID] = pos
		// A call in a block that ends with OpDead does not come back, so it destroys nothing that is used later.
		returns := len(b.Ins) == 0 || b.Ins[len(b.Ins)-1].Op != OpDead
		for i := range b.Ins {
			if op := b.Ins[i].Op; returns && (op == OpCall || op == OpCallR) {
				calls = append(calls, pos)
			}
			pos++
		}
		last[b.ID] = pos - 1
		if len(b.Ins) == 0 {
			last[b.ID] = pos
			pos++
		}
	}
	// Liveness of registers at block borders, by the usual backward iteration.
	words := (n + 63) / 64
	type set []uint64
	has := func(s set, r Reg) bool { return s[r/64]>>(uint(r)%64)&1 != 0 }
	add := func(s set, r Reg) { s[r/64] |= 1 << (uint(r) % 64) }
	gen, kill := make([]set, len(f.Blocks)), make([]set, len(f.Blocks))
	in, out := make([]set, len(f.Blocks)), make([]set, len(f.Blocks))
	for _, b := range f.Blocks {
		g, k := make(set, words), make(set, words)
		for i := range b.Ins {
			ins := &b.Ins[i]
			ins.uses(func(r Reg) {
				if !has(k, r) {
					add(g, r)
				}
			})
			if ins.Dst != NoReg {
				add(k, ins.Dst)
			}
		}
		gen[b.ID], kill[b.ID], in[b.ID], out[b.ID] = g, k, make(set, words), make(set, words)
	}
	for changed := true; changed; {
		changed = false
		for bi := len(f.Blocks) - 1; bi >= 0; bi-- {
			b := f.Blocks[bi]
			o := out[b.ID]
			if len(b.Ins) > 0 {
				t := &b.Ins[len(b.Ins)-1]
				for _, s := range [...]*Block{t.T, t.E} {
					if s != nil {
						for w := range o {
							o[w] |= in[s.ID][w]
						}
					}
				}
			}
			for w := range o {
				v := gen[b.ID][w] | o[w]&^kill[b.ID][w]
				if v != in[b.ID][w] {
					in[b.ID][w] = v
					changed = true
				}
			}
		}
	}
	start, end := make([]int, n), make([]int, n)
	for i := range start {
		start[i], end[i] = 1<<30, -2
	}
	touch := func(r Reg, p int) {
		if p < start[r] {
			start[r] = p
		}
		if p > end[r] {
			end[r] = p
		}
	}
	for _, p := range f.Params {
		touch(p, -1)
	}
	pos = 0
	for _, b := range f.Blocks {
		for r := Reg(0); int(r) < n; r++ {
			if has(in[b.ID], r) {
				touch(r, first[b.ID])
			}
			if has(out[b.ID], r) {
				touch(r, last[b.ID])
			}
		}
		for i := range b.Ins {
			ins := &b.Ins[i]
			ins.uses(func(r Reg) { touch(r, pos) })
			if ins.Dst != NoReg {
				touch(ins.Dst, pos)
			}
			pos++
		}
		if len(b.Ins) == 0 {
			pos++
		}
	}
	// Tier 0 are the argument registers: only for values that no call touches, so that moving
	// arguments into place can never overwrite one. Tier 1 are destroyed by calls, tier 2 survive them.
	touched := make([]bool, n)
	for _, p := range f.Params {
		touched[p] = true
	}
	for _, b := range f.Blocks {
		for i := range b.Ins {
			if ins := &b.Ins[i]; ins.Op == OpCall || ins.Op == OpCallR {
				ins.uses(func(r Reg) { touched[r] = true })
				if ins.Dst != NoReg {
					touched[ins.Dst] = true
				}
			}
		}
	}
	var ivs []*interval
	for r := 0; r < n; r++ {
		if end[r] < -1 {
			home[r] = ^int32(0) // never used
			continue
		}
		iv := &interval{r: Reg(r), start: start[r], end: end[r], arg: touched[r]}
		k := sort.SearchInts(calls, iv.start+1) // the first call after the start
		iv.call = k < len(calls) && calls[k] < iv.end
		ivs = append(ivs, iv)
	}
	sort.SliceStable(ivs, func(a, b int) bool { return ivs[a].start < ivs[b].start })
	var free [2][3][]int
	tierOf := [2]map[int]int{{}, {}}
	for c := 0; c < 2; c++ {
		for t, l := range [3][]int{pools.args[c], pools.scratch[c], pools.saved[c]} {
			free[c][t] = append([]int(nil), l...)
			for _, reg := range l {
				tierOf[c][reg] = t
			}
		}
	}
	lowest := func(iv *interval) int { // the lowest tier the interval may use
		switch {
		case iv.call:
			return 2
		case iv.arg:
			return 1
		}
		return 0
	}
	var active []*interval
	for _, iv := range ivs {
		// Give back the registers of intervals that are over.
		k := 0
		for _, a := range active {
			if a.end < iv.start {
				c := f.Class[a.r]
				reg := int(home[a.r])
				free[c][tierOf[c][reg]] = append(free[c][tierOf[c][reg]], reg)
			} else {
				active[k] = a
				k++
			}
		}
		active = active[:k]
		c := f.Class[iv.r]
		got := false
		for t := lowest(iv); t < 3 && !got; t++ {
			if l := free[c][t]; len(l) > 0 {
				home[iv.r] = int32(l[len(l)-1])
				free[c][t] = l[:len(l)-1]
				used[c][int(home[iv.r])] = true
				active = append(active, iv)
				got = true
			}
		}
		if got {
			continue
		}
		// No register: the interval of this class that ends last goes to the frame, if it can give its register.
		var victim *interval
		vi := -1
		for i, a := range active {
			if f.Class[a.r] == c && a.end > iv.end && (victim == nil || a.end > victim.end) && tierOf[c][int(home[a.r])] >= lowest(iv) {
				victim, vi = a, i
			}
		}
		if victim != nil {
			home[iv.r] = home[victim.r]
			home[victim.r] = ^int32(nslots)
			nslots++
			active[vi] = iv
			continue
		}
		home[iv.r] = ^int32(nslots)
		nslots++
	}
	return home, nslots, used
}
