import Model
/-!
# Every step under the good rules, written out

`Move s s'` says what `step` does when all rules hold; the proofs in `Theorems.lean` go through these cases. `moves` proves
that no step is missing.
-/
namespace Cores
variable {R D L O : Type}

/-- The rules that the theorems are about. -/
abbrev good : Rules := {}

/-- The connection after a section, under the good rules. -/
def Conn.went (x : Conn R L O) (w : Wait O) (r : R) (sec : Nat) (reads : Bool) (next : Option L) : Conn R L O :=
  { x with
    queue := x.queue ++ [{ w with more := next.isSome }]
    phase := match next with | some l => .ready r l (sec + 1) (!reads) none | none => .idle }

theorem after_good (x : Conn R L O) (w : Wait O) (r : R) (sec : Nat) (b : Bool) (n : Option L) (h : b = !reads) :
    x.after good w r sec b n = x.went w r sec reads n := by
  subst h; cases n <;> simp [Conn.after, Conn.went]

variable (p : Prog R D L O)

inductive Move (s : St R D L O) : St R D L O → Prop
  | tick : Move s { s with now := s.now + 1 }
  | start {c x r rest} (hx : s.conns[c]? = some x) (hp : x.phase = .idle) (ht : x.todo = r :: rest) (hq : x.queue = []) :
      Move s (s.setConn c { x with todo := rest, req := x.req + 1, phase := .ready r (p.start r) 0 false none })
  | snap {c x r l sec clk} (hx : s.conns[c]? = some x) (hp : x.phase = .ready r l sec false clk) (hq : x.queue = []) :
      Move s (s.setConn c { x with phase := .snap r l sec s.cur (s.delivered.map (·.1)) })
  | lock {c x r l sec must clk} (hx : s.conns[c]? = some x) (hp : x.phase = .ready r l sec must clk) (hq : x.queue = [])
      (hl : s.lock = none) :
      Move s { s.setConn c { x with phase := .locked r l sec s.now clk (s.delivered.map (·.1)) } with lock := some c }
  | again {c x r l sec k before g} (hx : s.conns[c]? = some x) (hp : x.phase = .snap r l sec k before) (hg : s.segs[k]? = some g)
      (ha : (p.sect r l g.d (s.readClock good k)).new.isSome ∨ p.reads r = false) :
      Move s (s.setConn c { x with phase := .ready r (p.start r) 0 true none })
  | saw {c x r l sec k before g o n} (hx : s.conns[c]? = some x) (hp : x.phase = .snap r l sec k before) (hg : s.segs[k]? = some g)
      (ha : p.sect r l g.d (s.readClock good k) = ⟨none, o, n⟩) :
      Move s { s.setConn c (x.went ⟨(c, x.req, sec), o, true, k, s.gen, false⟩ r sec (p.reads r) n) with
        segs := modifyAt s.segs k fun g => { g with reads := g.reads ++ [⟨(c, x.req, sec), r, l, s.readClock good k, false, o, n, before⟩] } }
  | commit {c x r l sec t0 clk before g d o n} (hx : s.conns[c]? = some x) (hp : x.phase = .locked r l sec t0 clk before)
      (hg : s.segs[s.last]? = some g) (ha : p.sect r l g.d (clk.getD s.now) = ⟨some d, o, n⟩) :
      Move s { s.setConn c (x.went ⟨(c, x.req, sec), o, false, s.last + 1, s.gen, false⟩ r sec (p.reads r) n) with
        lock := none
        segs := modifyAt s.segs s.last ({ · with cap := some t0 }) ++
          [⟨d, some ⟨(c, x.req, sec), r, l, clk.getD s.now, true, o, n, before⟩, [], none⟩] }
  | keep {c x r l sec t0 clk before g o n} (hx : s.conns[c]? = some x) (hp : x.phase = .locked r l sec t0 clk before)
      (hg : s.segs[s.last]? = some g) (ha : p.sect r l g.d (clk.getD s.now) = ⟨none, o, n⟩) :
      Move s { s.setConn c (x.went ⟨(c, x.req, sec), o, false, s.last, s.gen, false⟩ r sec (p.reads r) n) with
        lock := none
        segs := modifyAt s.segs s.last fun g => { g with reads := g.reads ++ [⟨(c, x.req, sec), r, l, clk.getD s.now, false, o, n, before⟩] } }
  | leave {c x w rest} (hx : s.conns[c]? = some x) (hq : x.queue = w :: rest)
      (hv : w.free = true ∨ (w.gen = s.gen ∧ w.k ≤ s.dur) ∨ (w.gen ≠ s.gen ∧ w.k ≤ s.ends.getD w.gen 0)) :
      Move s { s.setConn c { x with queue := rest } with delivered := s.delivered ++ [(w.id, w.out)] }
  | lost {c x w rest} (hx : s.conns[c]? = some x) (hq : x.queue = w :: rest)
      (hv : w.free = false ∧ w.gen ≠ s.gen ∧ s.ends.getD w.gen 0 < w.k) :
      Move s { s.setConn c { x with queue := rest, phase := if w.more then .idle else x.phase } with refused := s.refused ++ [w.id] }
  | seal (hb : s.batch = none) (hl : s.lock = none) (hd : s.dur < s.last) : Move s { s with batch := some (s.last, .sealed) }
  | write {k} (hb : s.batch = some (k, .sealed)) : Move s { s with batch := some (k, .written) }
  | fsyncOk {k} (hb : s.batch = some (k, .written)) : Move s { s with batch := some (k, .synced), synced := k, tail := [] }
  | fsyncFail {k} (hb : s.batch = some (k, .written)) : Move s { s with batch := some (k, .failed) }
  | show1 {k} (hb : s.batch = some (k, .synced)) : Move s { s with cur := k, batch := some (k, .half) }
  | show2 {k} (hb : s.batch = some (k, .half)) : Move s { s with dur := k, batch := none }
  | rollback {k} (hb : s.batch = some (k, .failed)) (hl : s.lock = none) :
      Move s { s with
        batch := none, segs := modifyAt (s.segs.take (s.dur + 1)) s.dur ({ · with cap := none }), tail := []
        gen := s.gen + 1, ends := s.ends ++ [s.dur] }
  | kill {m} (h : s.inFile.1 ≤ m ∧ m ≤ s.inFile.2) : Move s (s.restart (s.segs.take (m + 1)) m)
  | power {m j} (h : s.synced ≤ m ∧ m ≤ (match s.batch with | some (k, _) => k | none => s.dur))
      (hj : j = 0 ∨ m = s.synced ∧ j ≤ s.tail.length) :
      Move s (s.restart (s.segs.take (m + 1) ++ s.tail.take j) ((s.segs.take (m + 1) ++ s.tail.take j).length - 1))

theorem moves {s s' : St R D L O} {a : Act} (h : step p good s a = some s') : Move p s s' := by
  cases a <;> simp only [step, St.conn?, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  case tick => cases h; exact .tick
  case start c =>
    obtain ⟨x, hx, h⟩ := h
    split at h <;> try contradiction
    rename_i r rest hp ht
    simp only [goesOn, hp, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨hq, rfl⟩ := h
    exact .start hx hp ht (by simpa using hq)
  case clock c =>
    obtain ⟨x, hx, h⟩ := h
    split at h <;> simp at h
  case snap c =>
    obtain ⟨x, hx, h⟩ := h
    split at h <;> try contradiction
    rename_i r l sec clk hp
    simp only [goesOn, hp, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨hq, rfl⟩ := h
    have hq : x.queue = [] := by simpa using hq
    simpa [St.seen, hq] using Move.snap (p := p) hx hp hq
  case lock c =>
    obtain ⟨x, hx, h⟩ := h
    split at h <;> try contradiction
    rename_i r l sec must clk hp
    simp only [goesOn, hp, Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true] at h
    obtain ⟨⟨hq, hl⟩, rfl⟩ := h
    have hq : x.queue = [] := by simpa using hq
    simpa [St.seen, hq] using Move.lock (p := p) hx hp hq (by simpa using hl)
  case run c =>
    obtain ⟨x, hx, h⟩ := h
    split at h
    · rename_i r l sec k before hp
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨g, hg, h⟩ := h
      split at h
      · rename_i ha
        cases h
        refine .again hx hp hg ?_
        simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at ha
        grind
      · rename_i ha
        simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_true] at ha
        cases h
        generalize he : p.sect r l g.d (s.readClock good k) = a at *
        obtain ⟨nw, o, n⟩ := a
        cases nw with
        | some d => simp at ha
        | none =>
          simp only [Bool.and_true]
          rw [after_good (reads := p.reads r) _ _ _ _ _ _ rfl]
          exact .saw hx hp hg he
    · rename_i r l sec t0 clk before hp
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨g, hg, h⟩ := h
      generalize he : p.sect r l g.d (clk.getD s.now) = a at *
      obtain ⟨nw, o, n⟩ := a
      cases nw with
      | some d => cases h; rw [after_good (reads := p.reads r) _ _ _ _ _ _ rfl]; exact .commit hx hp hg he
      | none => cases h; rw [after_good (reads := p.reads r) _ _ _ _ _ _ rfl]; exact .keep hx hp hg he
    · contradiction
  case leave c =>
    obtain ⟨x, hx, h⟩ := h
    split at h <;> try contradiction
    rename_i w rest hq
    simp only [St.verdict] at h
    split at h <;> try contradiction
    · rename_i hv
      cases h
      refine .leave hx hq ?_
      grind
    · rename_i hv
      cases h
      refine .lost hx hq ?_
      grind
  case «seal» =>
    simp only [Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hb, hl⟩, hd⟩, rfl⟩ := h
    exact .seal (by simpa using hb) (by simpa using hl) hd
  case write => split at h <;> simp at h; rename_i k hb; subst h; exact .write hb
  case fsyncOk => split at h <;> simp at h; rename_i k hb; subst h; exact .fsyncOk hb
  case fsyncFail => split at h <;> simp at h; rename_i k hb; subst h; exact .fsyncFail hb
  case show1 => split at h <;> simp at h; rename_i k hb; subst h; exact .show1 hb
  case show2 => split at h <;> simp at h; rename_i k hb; subst h; exact .show2 hb
  case rollback =>
    split at h <;> try contradiction
    rename_i k hb
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨hl, rfl⟩ := h
    exact .rollback hb (by simpa using hl)
  case kill m =>
    split at h <;> try contradiction
    rename_i hm
    cases h
    exact .kill hm
  case power m j =>
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨hm, rfl⟩ := h
    exact .power ⟨hm.1, hm.2.1⟩ hm.2.2

end Cores
