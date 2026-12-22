import CoreTold
/-!
# The first design follows the core

The first design and its prototype (branch `mc-proto`): one lock for routes that change something, readers on snapshots.
-/
namespace Cores
variable {R D L O : Type}

/-- The rules that the theorems are about. -/
abbrev good : Rules := {}

/-! ## Every step under the good rules, written out -/

theorem after_good (x : Conn R L O) (w : Wait O) (r : R) (sec : Nat) (b : Bool) (n : Option L) :
    x.after good w r sec b n = x.went w r sec b n := by
  cases n <;> simp [Conn.after, Conn.went]

variable (p : Prog R D L O)

inductive LMove (s : St R D L O) : St R D L O → Prop
  | tick : LMove s { s with now := s.now + 1 }
  | start {c x r rest} (hx : s.conns[c]? = some x) (hp : x.phase = .idle) (ht : x.todo = r :: rest) (hq : x.queue = []) :
      LMove s (s.setConn c { x with todo := rest, req := x.req + 1, phase := .ready r (p.start r) 0 false none })
  | snap {c x r l sec clk} (hx : s.conns[c]? = some x) (hp : x.phase = .ready r l sec false clk) (hq : x.queue = []) :
      LMove s (s.setConn c { x with phase := .snap r l sec s.cur (s.delivered.map (·.1)) })
  | lock {c x r l sec must clk} (hx : s.conns[c]? = some x) (hp : x.phase = .ready r l sec must clk) (hq : x.queue = [])
      (hl : s.lock = none) :
      LMove s { s.setConn c { x with phase := .locked r l sec s.cur s.now clk (s.delivered.map (·.1)) } with lock := some c }
  | again {c x r l sec k before g} (hx : s.conns[c]? = some x) (hp : x.phase = .snap r l sec k before) (hg : s.segs[k]? = some g)
      (ha : (p.sect r l g.d (s.readClock good k)).new.isSome ∨ p.reads r = false) :
      LMove s (s.setConn c { x with phase := .ready r (p.start r) 0 true none })
  | saw {c x r l sec k before g o n} (hx : s.conns[c]? = some x) (hp : x.phase = .snap r l sec k before) (hg : s.segs[k]? = some g)
      (ha : p.sect r l g.d (s.readClock good k) = ⟨none, o, n⟩) :
      LMove s { s.setConn c (x.went ⟨(c, x.req, sec), o, true, k, s.gen, false⟩ r sec (!p.reads r) n) with
        segs := modifyAt s.segs k fun g => { g with reads := g.reads ++ [⟨(c, x.req, sec), r, l, s.readClock good k, false, o, n, before, none⟩] } }
  | commit {c x r l sec k₀ t0 clk before g d o n} (hx : s.conns[c]? = some x) (hp : x.phase = .locked r l sec k₀ t0 clk before)
      (hg : s.segs[s.last]? = some g) (ha : p.sect r l g.d (clk.getD s.now) = ⟨some d, o, n⟩) :
      LMove s { s.setConn c (x.went ⟨(c, x.req, sec), o, false, s.last + 1, s.gen, false⟩ r sec (!p.reads r) n) with
        lock := none
        segs := modifyAt s.segs s.last ({ · with cap := some t0 }) ++
          [⟨d, some ⟨(c, x.req, sec), r, l, clk.getD s.now, true, o, n, before, none⟩, [], none⟩] }
  | keep {c x r l sec k₀ t0 clk before g o n} (hx : s.conns[c]? = some x) (hp : x.phase = .locked r l sec k₀ t0 clk before)
      (hg : s.segs[s.last]? = some g) (ha : p.sect r l g.d (clk.getD s.now) = ⟨none, o, n⟩) :
      LMove s { s.setConn c (x.went ⟨(c, x.req, sec), o, false, s.last, s.gen, false⟩ r sec (!p.reads r) n) with
        lock := none
        segs := modifyAt s.segs s.last fun g => { g with reads := g.reads ++ [⟨(c, x.req, sec), r, l, clk.getD s.now, false, o, n, before, none⟩] } }
  | anew {c x r l k before} (hx : s.conns[c]? = some x) (hp : x.phase = .snap r l 0 k before) :
      LMove s (s.setConn c { x with phase := .ready r (p.start r) 0 true none })
  | refuse {c x r l sec k₀ t0 clk before} (hx : s.conns[c]? = some x) (hp : x.phase = .locked r l sec k₀ t0 clk before) :
      LMove s { s.setConn c { x with phase := .idle } with lock := none, refused := s.refused ++ [(c, x.req, sec)] }
  | close {c x} (hx : s.conns[c]? = some x) (hp : ∀ r l sec k₀ t0 clk before, x.phase ≠ .locked r l sec k₀ t0 clk before) :
      LMove s (s.setConn c { x with phase := .idle, queue := [] })
  | leave {c x w rest} (hx : s.conns[c]? = some x) (hq : x.queue = w :: rest)
      (hv : w.free = true ∨ (w.gen = s.gen ∧ w.k ≤ s.dur) ∨ (w.gen ≠ s.gen ∧ w.k ≤ s.ends.getD w.gen 0)) :
      LMove s { s.setConn c { x with queue := rest } with delivered := s.delivered ++ [(w.id, w.out)] }
  | lost {c x w rest} (hx : s.conns[c]? = some x) (hq : x.queue = w :: rest)
      (hv : w.free = false ∧ w.gen ≠ s.gen ∧ s.ends.getD w.gen 0 < w.k) :
      LMove s { s.setConn c { x with queue := rest, phase := if w.more then .idle else x.phase } with refused := s.refused ++ [w.id] }
  | seal (hb : s.batch = none) (hl : s.lock = none) (hd : s.dur < s.last) : LMove s { s with batch := some (s.last, .sealed) }
  | write {k} (hb : s.batch = some (k, .sealed)) : LMove s { s with batch := some (k, .written) }
  | fsyncOk {k} (hb : s.batch = some (k, .written)) : LMove s { s with batch := some (k, .synced), synced := k, tail := [] }
  | fsyncFail {k} (hb : s.batch = some (k, .written) ∨ s.batch = some (k, .sealed)) : LMove s { s with batch := some (k, .failed) }
  | show1 {k} (hb : s.batch = some (k, .synced)) : LMove s { s with cur := k, batch := some (k, .half) }
  | show2 {k} (hb : s.batch = some (k, .half)) : LMove s { s with dur := k, batch := none }
  | rollback {k} (hb : s.batch = some (k, .failed)) (hl : s.lock = none) :
      LMove s { s with
        batch := none, segs := modifyAt (s.segs.take (s.dur + 1)) s.dur ({ · with cap := none }), tail := []
        gen := s.gen + 1, ends := s.ends ++ [s.dur] }
  | kill {m} (h : s.inFile.1 ≤ m ∧ m ≤ s.inFile.2) : LMove s (s.restart (s.segs.take (m + 1)) m)
  | power {m j} (h : s.synced ≤ m ∧ m ≤ (match s.batch with | some (k, _) => k | none => s.dur))
      (hj : j = 0 ∨ m = s.synced ∧ j ≤ s.tail.length) :
      LMove s (s.restart (s.segs.take (m + 1) ++ s.tail.take j) ((s.segs.take (m + 1) ++ s.tail.take j).length - 1))

/-- The numbers of the journal process fit together. -/
structure LNums (s : St R D L O) : Prop where
  ne : 0 < s.segs.length
  gens : s.ends.length = s.gen
  endsLe : ∀ e ∈ s.ends, e ≤ s.dur
  tail : s.tail = []
  batch : match s.batch with
    | none => s.cur = s.dur ∧ s.synced = s.dur ∧ s.dur ≤ s.last
    | some (k, .synced) => s.cur = s.dur ∧ s.synced = k ∧ s.dur < k ∧ k ≤ s.last
    | some (k, .half) => s.cur = k ∧ s.synced = k ∧ s.dur < k ∧ k ≤ s.last
    | some (k, _) => s.cur = s.dur ∧ s.synced = s.dur ∧ s.dur < k ∧ k ≤ s.last

theorem lmoves {s s' : St R D L O} {a : Act} (hf : Fair s a) (h : step p good s a = some s') : LMove p s s' := by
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
    simpa [St.seen, hq] using LMove.snap (p := p) hx hp hq
  case lock c =>
    obtain ⟨x, hx, h⟩ := h
    split at h <;> try contradiction
    rename_i r l sec must clk hp
    simp only [goesOn, hp, Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true] at h
    obtain ⟨⟨hq, hl⟩, rfl⟩ := h
    have hq : x.queue = [] := by simpa using hq
    simpa [St.seen, hq] using LMove.lock (p := p) hx hp hq (by simpa using hl)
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
          rw [after_good]
          exact .saw hx hp hg he
    · rename_i r l sec k₀ t0 clk before hp
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨g, hg, h⟩ := h
      generalize he : p.sect r l g.d (clk.getD s.now) = a at *
      obtain ⟨nw, o, n⟩ := a
      cases nw with
      | some d => cases h; rw [after_good]; exact .commit hx hp hg he
      | none => cases h; rw [after_good]; exact .keep hx hp hg he
    · contradiction
  case again c =>
    obtain ⟨x, hx, h⟩ := h
    split at h <;> simp at h
    rename_i hp; subst h
    exact .anew hx hp
  case refuse c =>
    obtain ⟨x, hx, h⟩ := h
    split at h <;> simp at h
    rename_i hp; subst h
    exact .refuse hx hp
  case close c =>
    obtain ⟨x, hx, h⟩ := h
    split at h
    · simp at h
    · rename_i hp; cases h
      exact .close hx fun r l sec k₀ t0 clk before h' => hp _ _ _ _ _ _ _ h'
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
  case fsyncFail =>
    split at h <;> simp at h
    · rename_i k hb; subst h; exact .fsyncFail (.inl hb)
    · rename_i k hb; subst h; exact .fsyncFail (.inr hb)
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
    have hs : (true && !s.forgets || decide (m ≤ s.synced)) = true := by
      cases hf' : s.forgets with
      | false => simp
      | true =>
        simp only [St.forgets] at hf'
        split at hf' <;> simp at hf'
        rename_i k hb
        simp [hf k m hb rfl]
    simp only [hs, ite_true] at h
    cases h
    exact .kill hm
  case power m j =>
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨hm, rfl⟩ := h
    exact .power ⟨hm.1, hm.2.1⟩ hm.2.2

theorem LNums.move {s s' : St R D L O} (n : LNums s) (h : LMove p s s') : LNums s' := by
  obtain ⟨ne, gens, endsLe, tail, nb⟩ := n
  cases h
  case saw hg _ => constructor <;> simp_all [St.last, length_modifyAt, St.setConn]
  case keep => constructor <;> simp_all [St.last, length_modifyAt, St.setConn]
  case commit =>
    constructor <;> simp_all [St.last, length_modifyAt, St.setConn]
    split <;> simp_all <;> omega
  case rollback k hb hl =>
    constructor <;> simp_all [St.last, length_modifyAt]
    · omega
    · grind
    · omega
  case kill m h =>
    have : s.cur ≤ m ∧ m ≤ s.last := by simp only [St.inFile] at h; grind
    have hl : (s.segs.take (m + 1)).length - 1 = m := by simp only [St.last, List.length_take] at *; omega
    constructor <;> simp_all [St.last, length_modifyAt, St.restart] <;> omega
  case power m j h hj =>
    have hm : s.cur ≤ m ∧ m ≤ s.last := by grind
    have hl : (s.segs.take (m + 1)).length - 1 = m := by simp only [St.last, List.length_take] at *; omega
    constructor <;> simp_all [St.last, length_modifyAt, St.restart] <;> omega
  all_goals (constructor <;> simp_all [St.last, St.setConn] <;> grind)

/-! ## The state as the core sees it -/

def Seg.strip (g : Seg R D L O) : Seg R D L O := { g with cap := none }
def Conn.abs (x : Conn R L O) : Conn R L O :=
  { x with phase := match x.phase with | .locked r l sec k _ _ b => .snap r l sec k b | ph => ph }

/-- Without the lock, the clock of the lock, and the journal process. -/
def St.abs (s : St R D L O) : C R D L O :=
  { now := s.now, segs := s.segs.map Seg.strip, cur := s.cur, gen := s.gen, ends := s.ends, conns := s.conns.map Conn.abs
    delivered := s.delivered, refused := s.refused }

def St.upTo (s : St R D L O) (k : Nat) : List (Exec R L O) := s.abs.upTo k

theorem flat_strip (l : List (Seg R D L O)) : flat (l.map Seg.strip) = flat l := by
  induction l with
  | nil => rfl
  | cons g l ih => simp only [flat, List.map_cons, List.flatMap_cons] at *; rw [ih]; rfl

theorem abs_last (s : St R D L O) : s.abs.last = s.last := by simp [C.last, St.last, St.abs]
theorem abs_order (s : St R D L O) : s.abs.order = s.order := flat_strip _
theorem St.upTo_eq (s : St R D L O) (k : Nat) : s.upTo k = flat (s.segs.take (k + 1)) := by
  rw [St.upTo, C.upTo, St.abs, ← List.map_take, flat_strip]

theorem St.upTo_mono (s : St R D L O) {j k : Nat} (h : j ≤ k) : ∃ m, s.upTo k = s.upTo j ++ m := Cores.upTo_mono _ h
theorem St.upTo_last (s : St R D L O) {k : Nat} (h : s.last ≤ k) : s.upTo k = s.order := by
  rw [St.upTo, Cores.upTo_last _ (by rw [abs_last]; exact h), abs_order]

/-- A section `e` that changes nothing is added behind the others that have seen the tables after `k` changes. -/
def addRead (l : List (Seg R D L O)) (k : Nat) (e : Exec R L O) := modifyAt l k fun g => { g with reads := g.reads ++ [e] }

theorem strip_modifyAt (l : List (Seg R D L O)) (k : Nat) (f f' : Seg R D L O → Seg R D L O) (h : ∀ g, (f g).strip = f' g.strip) :
    (modifyAt l k f).map Seg.strip = modifyAt (l.map Seg.strip) k f' := by
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_map, getElem?_modifyAt]
  split <;> cases l[i]? <;> simp [h]

theorem strip_cap (l : List (Seg R D L O)) (k : Nat) (c : Option Nat) : (modifyAt l k ({ · with cap := c })).map Seg.strip = l.map Seg.strip := by
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_map, getElem?_modifyAt]
  split <;> cases l[i]? <;> simp [Seg.strip]

theorem St.upTo_addRead {s s' : St R D L O} {k e g} (hg : s.segs[k]? = some g) (h : s'.segs = addRead s.segs k e) (j : Nat) :
    (j < k ∧ s'.upTo j = s.upTo j) ∨ (k ≤ j ∧ ∃ m, s.upTo j = s.upTo k ++ m ∧ s'.upTo j = s.upTo k ++ e :: m) := by
  have hg' : s.abs.segs[k]? = some g.strip := by simp [St.abs, hg]
  have hs : g.strip.reads = g.reads ++ [] := by simp [Seg.strip]
  have h' : s'.abs.segs = modifyAt s.abs.segs k fun g' => { g' with reads := g.reads ++ e :: [] } := by
    simp only [St.abs, h, addRead]
    apply List.ext_getElem?
    intro i
    simp only [List.getElem?_map, getElem?_modifyAt]
    split
    · rename_i hk; subst hk; simp [hg, Seg.strip]
    · rfl
  have hf : s.abs.front k g.strip g.reads = s.upTo k := by rw [St.upTo, upTo_front hg' hs, List.append_nil]
  rcases upTo_saw hg' hs h' j with h1 | ⟨h1, m, h2, h3⟩
  · exact .inl h1
  · exact .inr ⟨h1, m, by rw [← hf]; rw [List.nil_append] at h2; exact h2, by rw [← hf]; rw [List.nil_append] at h3; exact h3⟩

theorem St.upTo_commit {s s' : St R D L O} {c g} (ne : 0 < s.segs.length) (h : s'.segs = modifyAt s.segs s.last ({ · with cap := c }) ++ [g]) (j : Nat) :
    (j ≤ s.last ∧ s'.upTo j = s.upTo j) ∨ (s.last < j ∧ s'.upTo j = s.order ++ g.execs) := by
  have := upTo_snoc (s := s.abs) (s' := s'.abs) (g := g.strip) (by simpa [St.abs] using ne) (by simp only [St.abs, h, List.map_append, strip_cap]; rfl) j
  rw [abs_last, abs_order] at this
  exact this

theorem St.upTo_cut {s s' : St R D L O} {m} (h : s'.segs = modifyAt (s.segs.take (m + 1)) m ({ · with cap := none })) (j : Nat) :
    s'.upTo j = s.upTo (min j m) :=
  Cores.upTo_cut (s := s.abs) (s' := s'.abs) (by simp only [St.abs, h, strip_cap, List.map_take]) j

variable {p : Prog R D L O}

/-- The lock belongs to the one connection whose section runs under it. -/
structure Locks (s : St R D L O) : Prop where
  held : ∀ (c : Nat) (x : Conn R L O) r l sec k₀ t0 clk b, s.conns[c]? = some x → x.phase = .locked r l sec k₀ t0 clk b → s.lock = some c ∧ clk = none ∧ t0 ≤ s.now ∧ x.queue = []
  ready : ∀ (c : Nat) (x : Conn R L O) r l sec must clk, s.conns[c]? = some x → x.phase = .ready r l sec must clk → clk = none
  owner : ∀ c, s.lock = some c → ∃ x r l sec k₀ t0 b, s.conns[c]? = some x ∧ x.phase = .locked r l sec k₀ t0 none b

theorem getElem?_setConn (s : St R D L O) (c c' : Nat) (y : Conn R L O) :
    (s.setConn c y).conns[c']? = if c = c' then (if c < s.conns.length then some y else none) else s.conns[c']? := by
  simp only [St.setConn, List.getElem?_set]

theorem went_phase (x : Conn R L O) (w : Wait O) (r : R) (sec : Nat) (b : Bool) (n : Option L) :
    (x.went w r sec b n).phase = .idle ∨ ∃ l, n = some l ∧ (x.went w r sec b n).phase = .ready r l (sec + 1) b none := by
  cases n <;> simp [Conn.went]

theorem Locks.move {s s' : St R D L O} (i : Locks s) (h : LMove p s s') : Locks s' := by
  obtain ⟨held, ready, owner⟩ := i
  cases h
  case kill | power => constructor <;> simp [St.restart, List.getElem?_map] <;> grind
  case saw hx hp _ _ =>
    have := @went_phase R L O
    constructor <;> simp only [getElem?_setConn] <;> grind [St.setConn]
  case commit hx hp _ _ =>
    have := @went_phase R L O
    constructor <;> simp only [getElem?_setConn] <;> grind [St.setConn]
  case keep hx hp _ _ =>
    have := @went_phase R L O
    constructor <;> simp only [getElem?_setConn] <;> grind [St.setConn]
  case tick | «seal» | write | fsyncOk | fsyncFail | show1 | show2 | rollback => constructor <;> grind
  case leave => constructor <;> simp only [getElem?_setConn] <;> grind [St.setConn]
  case lost c x w rest hx hq hv =>
    have h1 : ∀ r l sec k₀ t0 clk b, x.phase ≠ .locked r l sec k₀ t0 clk b := by grind
    have h2 : ∀ ph : Phase R L, (if w.more then .idle else x.phase) = ph → ph = .idle ∨ x.phase = ph := by grind
    constructor <;> simp only [getElem?_setConn] <;> grind [St.setConn]
  case start => constructor <;> simp only [getElem?_setConn] <;> grind [St.setConn]
  case anew => constructor <;> simp only [getElem?_setConn] <;> grind [St.setConn]
  case refuse => constructor <;> simp only [getElem?_setConn] <;> grind [St.setConn]
  case close => constructor <;> simp only [getElem?_setConn] <;> grind [St.setConn]
  case snap => constructor <;> simp only [getElem?_setConn] <;> grind [St.setConn]
  case again => constructor <;> simp only [getElem?_setConn] <;> grind [St.setConn]
  case lock c x r l sec must clk hx hp hq hl =>
    have hc : c < s.conns.length := by grind
    have hk := ready c x r l sec must clk hx hp
    subst hk
    have h0 : ∀ (c : Nat) (x : Conn R L O) r l sec k₀ t0 clk b, s.conns[c]? = some x → x.phase ≠ .locked r l sec k₀ t0 clk b := by grind
    constructor <;> simp only [getElem?_setConn, hc, ite_true]
    · intro c' x' r' l' sec' k₀' t' clk' b' hx' hp'
      by_cases h : c = c'
      · subst h
        simp only [ite_true, Option.some.injEq] at hx'
        subst hx'
        simp only [Phase.locked.injEq] at hp'
        simp only [St.setConn]
        grind
      · rw [ite_eq_right h] at hx'; exact absurd hp' (h0 _ _ _ _ _ _ _ _ _ hx')
    · grind
    · intro c' hc'
      cases hc'
      exact ⟨_, r, l, sec, s.cur, s.now, _, by rw [ite_eq_left rfl], rfl⟩

/-- The time at which a change was begun lies between what stands before it and what stands behind it. -/
structure Clock (s : St R D L O) : Prop where
  now : ∀ e ∈ s.order, e.t ≤ s.now
  /-- every section has read the clock of its place -/
  own : ∀ e ∈ s.order, e.late = none
  sorted : s.order.Pairwise fun (a b : Exec R L O) => a.t ≤ b.t
  cap : ∀ (k : Nat) (g : Seg R D L O), s.segs[k]? = some g → k < s.last →
    ∃ c : Nat, g.cap = some c ∧ c ≤ s.now ∧ (∀ e ∈ s.upTo k, e.t ≤ c) ∧ (∀ m : List (Exec R L O), s.order = s.upTo k ++ m → ∀ e ∈ m, c ≤ e.t)
  caps : ∀ (j k : Nat) (g g' : Seg R D L O) (c c' : Nat), s.segs[j]? = some g → s.segs[k]? = some g' → j ≤ k → g.cap = some c → g'.cap = some c' → c ≤ c'
  last : ∀ g : Seg R D L O, s.segs[s.last]? = some g → g.cap = none
  held : ∀ (c : Nat) (x : Conn R L O) r l sec k₀ t0 clk b, s.conns[c]? = some x → x.phase = .locked r l sec k₀ t0 clk b →
    (∀ e ∈ s.order, e.t ≤ t0) ∧ ∀ (k : Nat) (g : Seg R D L O) (c : Nat), s.segs[k]? = some g → g.cap = some c → c ≤ t0

/-- The clock that a route on snapshot `k` gets fits between what the snapshot holds and what it does not hold. -/
theorem Clock.read {s : St R D L O} (i : Clock s) (lk : Locks s) {k g} (hg : s.segs[k]? = some g) :
    let t := s.readClock good k
    t ≤ s.now ∧ (∀ e ∈ s.upTo k, e.t ≤ t) ∧ (∀ m : List (Exec R L O), s.order = s.upTo k ++ m → ∀ e ∈ m, t ≤ e.t) ∧
    (∀ (j : Nat) (g : Seg R D L O) (c : Nat), s.segs[j]? = some g → j < k → g.cap = some c → c ≤ t) ∧ (∀ (j : Nat) (g : Seg R D L O) (c : Nat), s.segs[j]? = some g → k ≤ j → g.cap = some c → t ≤ c) ∧
    (∀ (c : Nat) (x : Conn R L O) r l sec k₀ t0 clk b, s.conns[c]? = some x → x.phase = .locked r l sec k₀ t0 clk b → t ≤ t0) := by
  have hk : k ≤ s.last := by simp only [St.last]; grind
  have hsub : ∀ e ∈ s.upTo k, e ∈ s.order := by
    obtain ⟨m, hm⟩ := St.upTo_mono s hk
    rw [St.upTo_last s (Nat.le_refl _)] at hm
    grind
  simp only [St.readClock, hg, Option.bind_some, Bool.not_true, Bool.false_eq_true, ite_false]
  by_cases hl : k = s.last
  · have h0 := i.last g (hl ▸ hg)
    have hall : ∀ m, s.order = s.upTo k ++ m → m = [] := by
      intro m hm; rw [St.upTo_last s (by omega)] at hm; simpa using hm
    have hc : ∀ (j : Nat) (g : Seg R D L O) (c : Nat), s.segs[j]? = some g → g.cap = some c → j < k ∧ c ≤ s.now := by
      intro j g c hj hgc
      have hj' : j ≤ s.last := by simp only [St.last]; grind
      have hne : j ≠ s.last := by rintro rfl; have := i.last g hj; simp_all
      obtain ⟨c', h1, h2, _⟩ := i.cap j g hj (by omega)
      grind
    rw [h0]
    cases hlock : s.lock with
    | none =>
      simp only [Option.bind_none]
      have := i.now; have := lk.held
      grind
    | some c =>
      obtain ⟨x, r, l, sec, k₀, t0, b, hx, hp⟩ := lk.owner c hlock
      have h1 := i.held c x r l sec k₀ t0 none b hx hp
      have h2 := lk.held c x r l sec k₀ t0 none b hx hp
      have h3 := lk.held
      obtain ⟨td, rq, ph, q⟩ := x
      simp only at hp
      subst hp
      simp only [Option.bind_some, St.conn?, hx, hl, ite_true]
      have := i.now
      refine ⟨by omega, ?_, by grind, by grind, by grind, ?_⟩
      · grind
      · intro c' x' r' l' sec' k₀' t0' clk' b' hx' hp'
        have := h3 c' x' r' l' sec' k₀' t0' clk' b' hx' hp'
        have : c' = c := by grind
        subst this
        rw [hx] at hx'
        cases hx'
        cases hp'
        omega
  · obtain ⟨c, h0, h1, h2, h3⟩ := i.cap k g hg (by omega)
    simp only [h0]
    have := i.now; have := i.caps; have := i.held
    refine ⟨by omega, by grind, by grind, ?_, by grind, by grind⟩
    intro j g' c' hj hjk hc'
    have hj' : j < s.last := by omega
    have h4 := i.caps j k g' g c' c hj hg (by omega) hc' h0
    obtain ⟨c'', h5, h6, _⟩ := i.cap j g' hj hj'
    grind

theorem last_eq {s s' : St R D L O} (h : s'.segs.length = s.segs.length) : s'.last = s.last := by simp only [St.last, h]

theorem Clock.addRead {s s' : St R D L O} (i : Clock s) {k g e} (hg : s.segs[k]? = some g) (h : s'.segs = Cores.addRead s.segs k e)
    (hn : s'.now = s.now) (ho : e.late = none)
    (hc : ∀ (c : Nat) (x : Conn R L O) r l sec k₀ t0 clk b, s'.conns[c]? = some x → x.phase = .locked r l sec k₀ t0 clk b → s.conns[c]? = some x ∧ e.t ≤ t0)
    (t1 : e.t ≤ s.now) (t2 : ∀ e' ∈ s.upTo k, e'.t ≤ e.t) (t3 : ∀ m : List (Exec R L O), s.order = s.upTo k ++ m → ∀ e' ∈ m, e.t ≤ e'.t)
    (t4 : ∀ (j : Nat) (g : Seg R D L O) (c : Nat), s.segs[j]? = some g → j < k → g.cap = some c → c ≤ e.t)
    (t5 : ∀ (j : Nat) (g : Seg R D L O) (c : Nat), s.segs[j]? = some g → k ≤ j → g.cap = some c → e.t ≤ c) : Clock s' := by
  have hl : s'.last = s.last := last_eq (by rw [h, Cores.addRead, length_modifyAt])
  have hk : k ≤ s.last := by simp only [St.last]; grind
  obtain ⟨m, hm, hm'⟩ : ∃ m, s.order = s.upTo k ++ m ∧ s'.order = s.upTo k ++ e :: m := by
    rcases St.upTo_addRead hg h s.last with ⟨_, _⟩ | ⟨_, m, h1, h2⟩
    · omega
    · exact ⟨m, by rwa [St.upTo_last s (Nat.le_refl _)] at h1, by rwa [St.upTo_last s' (by omega)] at h2⟩
  have hget : ∀ (j : Nat) (g' : Seg R D L O), s'.segs[j]? = some g' → ∃ g₀, s.segs[j]? = some g₀ ∧ g₀.cap = g'.cap := by
    intro j g' hj
    rw [h, Cores.addRead, getElem?_modifyAt] at hj
    split at hj <;> grind
  have inow := i.now
  have isorted := i.sorted
  have t3 := t3 m hm
  rw [hm] at inow isorted
  have iown := i.own
  rw [hm] at iown
  constructor
  · rw [hm', hn]; grind
  · rw [hm']; grind
  · rw [hm']
    simp only [List.pairwise_append, List.pairwise_cons] at isorted ⊢
    grind
  · intro j g' hj hjl
    obtain ⟨g₀, hg₀, hcap⟩ := hget j g' hj
    obtain ⟨c, c1, c2, c3, c4⟩ := i.cap j g₀ hg₀ (by omega)
    refine ⟨c, by rw [← hcap, c1], by omega, ?_⟩
    rcases St.upTo_addRead hg h j with ⟨hjk, hu⟩ | ⟨hjk, mj, hu, hu'⟩
    · obtain ⟨mk, hmk⟩ := St.upTo_mono s (Nat.le_of_lt hjk)
      rw [hu]
      refine ⟨c3, fun m' hm'' => ?_⟩
      rw [hm', hmk, List.append_assoc, List.append_cancel_left_eq] at hm''
      have c4 := c4 (mk ++ m) (by rw [hm, hmk, List.append_assoc])
      have := t4 j g₀ c hg₀ hjk c1
      subst hm''
      grind
    · rw [hu']
      have := t5 j g₀ c hg₀ hjk c1
      rw [hu] at c3 c4
      refine ⟨by grind, fun m' hm'' => ?_⟩
      rw [hm', List.append_assoc, List.append_cancel_left_eq, List.cons_append, List.cons.injEq] at hm''
      exact c4 m' (by rw [hm, hm''.2, List.append_assoc])
  · intro j k' g1 g2 c c' h1 h2 hjk h3 h4
    obtain ⟨_, h5, h6⟩ := hget _ _ h1
    obtain ⟨_, h7, h8⟩ := hget _ _ h2
    exact i.caps j k' _ _ c c' h5 h7 hjk (h6 ▸ h3) (h8 ▸ h4)
  · intro g' hg'
    obtain ⟨_, h5, h6⟩ := hget _ _ hg'
    rw [← h6]
    exact i.last _ (hl ▸ h5)
  · intro c x r l sec k₀ t0 clk b hx hp
    obtain ⟨h1, h2⟩ := hc c x r l sec k₀ t0 clk b hx hp
    obtain ⟨h3, h4⟩ := i.held c x r l sec k₀ t0 clk b h1 hp
    rw [hm] at h3
    rw [hm']
    refine ⟨by grind, fun j g' c' h5 h6 => ?_⟩
    obtain ⟨_, h7, h8⟩ := hget _ _ h5
    exact h4 _ _ _ h7 (h8 ▸ h6)

theorem Clock.cut {s s' : St R D L O} (i : Clock s) {m} (hm : m ≤ s.last) (h : s'.segs = modifyAt (s.segs.take (m + 1)) m ({ · with cap := none }))
    (ne : 0 < s.segs.length) (hn : s'.now = s.now)
    (hc : ∀ (c : Nat) (x : Conn R L O) r l sec k₀ t0 clk b, s'.conns[c]? = some x → x.phase ≠ .locked r l sec k₀ t0 clk b) : Clock s' := by
  have hl : s'.last = m := by simp only [St.last, h, length_modifyAt, List.length_take] at *; omega
  obtain ⟨rest, hr⟩ := St.upTo_mono s hm
  rw [St.upTo_last s (Nat.le_refl _)] at hr
  have ho : s'.order = s.upTo m := by rw [← St.upTo_last s' (Nat.le_refl _), St.upTo_cut h, hl, Nat.min_self]
  have hget : ∀ (j : Nat) (g' : Seg R D L O), s'.segs[j]? = some g' → ∃ g₀, s.segs[j]? = some g₀ ∧ j ≤ m ∧ (j < m → g₀.cap = g'.cap) ∧ (j = m → g'.cap = none) := by
    intro j g' hj
    rw [h, getElem?_modifyAt, List.getElem?_take] at hj
    split at hj <;> split at hj <;> grind
  have inow := i.now
  have isorted := i.sorted
  rw [hr] at inow isorted
  have iown := i.own
  rw [hr] at iown
  constructor
  · rw [ho, hn]; grind
  · rw [ho]; grind
  · rw [ho]; exact (List.pairwise_append.mp isorted).1
  · intro j g' hj hjl
    obtain ⟨g₀, hg₀, _, hcap, _⟩ := hget j g' hj
    obtain ⟨c, c1, c2, c3, c4⟩ := i.cap j g₀ hg₀ (by omega)
    refine ⟨c, by rw [← hcap (by omega), c1], by omega, ?_, ?_⟩
    · rw [St.upTo_cut h, Nat.min_eq_left (by omega)]; exact c3
    · rw [St.upTo_cut h, Nat.min_eq_left (by omega), ho]
      intro m' hm'
      have := c4 (m' ++ rest) (by rw [hr, hm', List.append_assoc])
      grind
  · intro j k g1 g2 c c' h1 h2 hjk h3 h4
    obtain ⟨_, h5, h6, h7, h8⟩ := hget _ _ h1
    obtain ⟨_, h9, h10, h11, h12⟩ := hget _ _ h2
    have := i.caps j k _ _ c c' h5 h9 hjk
    grind
  · intro g' hg'
    obtain ⟨_, _, _, _, h8⟩ := hget _ _ hg'
    exact h8 hl
  · intro c x r l sec k₀ t0 clk b hx hp
    exact absurd hp (hc c x r l sec k₀ t0 clk b hx)

theorem Clock.move {s s' : St R D L O} (n : LNums s) (lk : Locks s) (i : Clock s) (h : LMove p s s') : Clock s' := by
  have lk' := lk.move h
  have hcut := n.batch
  cases h
  case saw c x r l sec k before g o nx hx hp hg ha =>
    obtain ⟨t1, t2, t3, t4, t5, t6⟩ := i.read lk hg
    refine i.addRead hg rfl rfl rfl ?_ t1 t2 t3 t4 t5
    intro c' x' r' l' sec' k₀' t0' clk' b' hx' hp'
    have := @went_phase R L O
    have h1 : s.conns[c']? = some x' := by simp only [getElem?_setConn] at hx'; grind
    exact ⟨h1, t6 c' x' r' l' sec' k₀' t0' clk' b' h1 hp'⟩
  case keep c x r l sec k₀ t0 clk before g o nx hx hp hg ha =>
    obtain ⟨h1, h2, h3, h4⟩ := lk.held c x r l sec k₀ t0 clk before hx hp
    subst h2
    have inow := i.now
    have hord := St.upTo_last s (Nat.le_refl _)
    have hheld := i.held c x r l sec k₀ t0 none before hx hp
    refine i.addRead hg rfl rfl rfl ?_ (Nat.le_refl _) (by rw [hord]; exact inow) ?_ ?_ ?_
    · intro c' x' r' l' sec' k₀' t0' clk' b' hx' hp'
      have := (lk'.held c' x' r' l' sec' k₀' t0' clk' b' hx' hp').1
      simp at this
    · intro m hm e' he'
      rw [hord] at hm
      rw [List.self_eq_append_right.mp hm] at he'
      simp at he'
    · intro j g' c' h1 h2 h3
      have := hheld.2 j g' c' h1 h3
      simp only [Option.getD_none]; omega
    · intro j g' c' h1 h2 h3
      have : j = s.last := by have : j < s.segs.length := by grind
                              simp only [St.last] at *; omega
      subst this
      have := i.last g' h1
      simp_all
  case commit c x r l sec k₀ t0 clk before g d o nx hx hp hg ha =>
    obtain ⟨h1, h2, h3, h4⟩ := lk.held c x r l sec k₀ t0 clk before hx hp
    subst h2
    have inow := i.now
    have hheld := i.held c x r l sec k₀ t0 none before hx hp
    have ne := n.ne
    generalize hs' : ({ s.setConn c (x.went ⟨(c, x.req, sec), o, false, s.last + 1, s.gen, false⟩ r sec (!p.reads r) nx) with
        lock := none
        segs := modifyAt s.segs s.last ({ · with cap := some t0 }) ++
          [⟨d, some ⟨(c, x.req, sec), r, l, (none : Option Nat).getD s.now, true, o, nx, before, none⟩, [], none⟩] } : St R D L O) = s' at *
    have hseg : s'.segs = modifyAt s.segs s.last ({ · with cap := some t0 }) ++
          [⟨d, some ⟨(c, x.req, sec), r, l, s.now, true, o, nx, before, none⟩, [], none⟩] := by rw [← hs']; rfl
    have hnow : s'.now = s.now := by rw [← hs']; rfl
    have hlock : s'.lock = none := by rw [← hs']
    clear hs'
    have hlen : s.segs.length = s.last + 1 := by simp only [St.last]; omega
    have hl : s'.last = s.last + 1 := by simp only [St.last] at *; rw [hseg]; simp only [List.length_append, length_modifyAt, List.length_cons, List.length_nil]; omega
    have ho : s'.order = s.order ++ [⟨(c, x.req, sec), r, l, s.now, true, o, nx, before, none⟩] := by
      rcases St.upTo_commit ne hseg s'.last with ⟨h, _⟩ | ⟨_, h⟩
      · omega
      · rw [St.upTo_last s' (Nat.le_refl _)] at h; simpa [Seg.execs] using h
    have hget : ∀ (j : Nat) (g' : Seg R D L O), s'.segs[j]? = some g' →
        (j < s.last ∧ s.segs[j]? = some g') ∨ (j = s.last ∧ g'.cap = some t0) ∨ (j = s.last + 1 ∧ g'.cap = none) := by
      intro j g' hj
      rw [hseg] at hj
      by_cases h : j < s.segs.length
      · rw [List.getElem?_append_left (by rwa [length_modifyAt]), getElem?_modifyAt] at hj
        split at hj <;> grind
      · rw [List.getElem?_append_right (by rw [length_modifyAt]; omega), length_modifyAt] at hj
        grind
    constructor
    · rw [ho, hnow]; grind
    · rw [ho]; have := i.own; grind
    · rw [ho, List.pairwise_append]
      refine ⟨i.sorted, by simp, ?_⟩
      grind
    · intro j g' hj hjl
      rcases St.upTo_commit ne hseg j with ⟨_, hu⟩ | ⟨_, _⟩
      · rcases hget j g' hj with ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨h5, h6⟩
        · obtain ⟨c', c1, c2, c3, c4⟩ := i.cap j g' h6 h5
          refine ⟨c', c1, by omega, by rwa [hu], fun m hm => ?_⟩
          obtain ⟨m', hm'⟩ := St.upTo_mono s (Nat.le_of_lt h5)
          rw [St.upTo_last s (Nat.le_refl _)] at hm'
          have := c4 m' hm'
          rw [ho, hu, hm', List.append_assoc, List.append_cancel_left_eq] at hm
          subst hm
          grind
        · refine ⟨t0, h6, by omega, by rw [hu, h5, St.upTo_last s (Nat.le_refl _)]; exact hheld.1, fun m hm => ?_⟩
          rw [ho, hu, h5, St.upTo_last s (Nat.le_refl _), List.append_cancel_left_eq] at hm
          subst hm
          simpa using h3
        · omega
      · omega
    · intro j k g1 g2 c1 c2 h5 h6 hjk h7 h8
      have a := hget _ _ h5
      have b := hget _ _ h6
      have e1 := hheld.2 j g1 c1
      have e2 := i.caps j k g1 g2 c1 c2
      grind
    · intro g' hg'
      have := hget _ _ hg'
      grind
    · intro c' x' r' l' sec' k₀' t0' clk' b' hx' hp'
      have := (lk'.held c' x' r' l' sec' k₀' t0' clk' b' hx' hp').1
      simp [hlock] at this
  case rollback k hb hl =>
    refine i.cut (m := s.dur) (by grind) rfl n.ne rfl ?_
    intro c x r l sec k₀ t0 clk b hx hp
    have := (lk.held c x r l sec k₀ t0 clk b hx hp).1
    simp [hl] at this
  case kill m h =>
    have hm : m ≤ s.last := by simp only [St.inFile] at h; grind
    have hl : (s.segs.take (m + 1)).length - 1 = m := by have := n.ne; simp only [St.last, List.length_take] at *; omega
    refine i.cut hm (by simp only [St.restart, hl]) n.ne rfl ?_
    intro c x r l sec k₀ t0 clk b hx hp
    have := (lk'.held c x r l sec k₀ t0 clk b hx hp).1
    simp [St.restart] at this
  case power m j h hj =>
    have hm : m ≤ s.last := by grind
    have hl : (s.segs.take (m + 1)).length - 1 = m := by have := n.ne; simp only [St.last, List.length_take] at *; omega
    have ht : s.tail.take j = [] := by simp [n.tail]
    refine i.cut hm (by simp only [St.restart, ht, List.append_nil, hl]) n.ne rfl ?_
    intro c x r l sec k₀ t0 clk b hx hp
    have := (lk'.held c x r l sec k₀ t0 clk b hx hp).1
    simp [St.restart] at this
  case lock c x r l sec must clk hx hp hq hl =>
    obtain ⟨a1, a0, a2, a3, a4, a5, a6⟩ := i
    refine ⟨a1, a0, a2, a3, a4, a5, ?_⟩
    intro c' x' r' l' sec' k₀' t0' clk' b' hx' hp'
    have hc : c < s.conns.length := by grind
    have h0 := lk.held
    simp only [getElem?_setConn, hc, ite_true] at hx'
    have : t0' = s.now := by
      by_cases h : c = c'
      · rw [ite_eq_left h] at hx'; cases hx'; cases hp'; rfl
      · rw [ite_eq_right h] at hx'; have := (h0 _ _ _ _ _ _ _ _ _ hx' hp').1; simp [hl] at this
    subst this
    refine ⟨a1, fun k g c h1 h2 => ?_⟩
    have hk : k ≤ s.last := by have : k < s.segs.length := by have h1 : s.segs[k]? = some g := h1
                                                              grind
                               simp only [St.last]; omega
    by_cases hk' : k = s.last
    · subst hk'; have := a5 g h1; simp_all
    · obtain ⟨c'', h3, h4, _⟩ := a3 k g h1 (by omega)
      grind
  all_goals
    obtain ⟨a1, a0, a2, a3, a4, a5, a6⟩ := i
    refine ⟨?_, a0, a2, ?_, a4, a5, ?_⟩
  all_goals first | exact a1 | exact a3 | skip
  case tick.refine_1 => intro e he; have := a1 e he; simp only; omega
  case tick.refine_2 =>
    intro k g h1 h2
    obtain ⟨c, h3, h4, h5⟩ := a3 k g h1 h2
    exact ⟨c, h3, by simp only; omega, h5⟩
  all_goals first | exact a6 | skip
  all_goals
    intro c' x' r' l' sec' k₀' t0' clk' b' hx' hp'
    simp only [getElem?_setConn] at hx'
    have h1 : ∃ x : Conn R L O, s.conns[c']? = some x ∧ x.phase = .locked r' l' sec' k₀' t0' clk' b' := by grind
    obtain ⟨x, h1, h2⟩ := h1
    exact a6 c' x r' l' sec' k₀' t0' clk' b' h1 h2


/-! ## The first design follows the core -/

/-- A route that may change something is tried on a snapshot only at its start. -/
structure Tried (p : Prog R D L O) (s : St R D L O) : Prop where
  ready : ∀ (c : Nat) (x : Conn R L O) r l sec must clk, s.conns[c]? = some x → x.phase = .ready r l sec must clk → 0 < sec → must = !p.reads r
  snap : ∀ (c : Nat) (x : Conn R L O) r l sec k b, s.conns[c]? = some x → x.phase = .snap r l sec k b → 0 < sec → p.reads r = true
  place : ∀ (c : Nat) (x : Conn R L O) r l sec k b, s.conns[c]? = some x → x.phase = .snap r l sec k b → k ≤ s.cur

theorem Tried.move {s s' : St R D L O} (n : LNums s) (i : Tried p s) (h : LMove p s s') : Tried p s' := by
  obtain ⟨i1, i2, i3⟩ := i
  have nb := n.batch
  cases h
  case kill | power => constructor <;> simp [St.restart, List.getElem?_map] <;> grind
  case saw => have := @went_phase R L O; constructor <;> simp only [getElem?_setConn] <;> grind [St.setConn]
  case commit => have := @went_phase R L O; constructor <;> simp only [getElem?_setConn] <;> grind [St.setConn]
  case keep => have := @went_phase R L O; constructor <;> simp only [getElem?_setConn] <;> grind [St.setConn]
  case tick | «seal» | write | fsyncOk | fsyncFail | show1 | show2 | rollback => constructor <;> grind
  case snap => constructor <;> simp only [getElem?_setConn] <;> grind [St.setConn]
  all_goals (constructor <;> simp only [getElem?_setConn] <;> grind [St.setConn])

theorem abs_setConn (s : St R D L O) (c : Nat) (x : Conn R L O) : (s.setConn c x).abs = s.abs.setConn c x.abs := by
  simp [St.abs, St.setConn, C.setConn, List.map_set]

theorem abs_went (x : Conn R L O) (w : Wait O) (r : R) (sec : Nat) (b : Bool) (n : Option L) :
    (x.went w r sec b n).abs = x.abs.went w r sec b n := by
  cases n <;> simp [Conn.went, Conn.abs]

/-- One step of the first design is one move of the core, or none. -/
theorem LMove.sim (hreads : ∀ r l d t, p.reads r = true → (p.sect r l d t).new = none) {d₀ : D} {todo : List (List R)} {s s' : St R D L O}
    (n : LNums s) (lk : Locks s) (cl : Clock s) (tr : Tried p s) (i : Inv p d₀ todo s.abs) (h : LMove p s s') : Moves p s.abs s'.abs := by
  have nb := n.batch
  have one : ∀ {a : C R D L O}, Move p s.abs a → a = s'.abs → Moves p s.abs s'.abs := fun m h => h ▸ .step .refl m
  have at_ : ∀ {c : Nat} {x : Conn R L O}, s.conns[c]? = some x → s.abs.conns[c]? = some x.abs := fun h => by simp [St.abs, h]
  have hcur : s.abs.cur ≤ s.cur ∧ s.cur ≤ s.abs.last := ⟨Nat.le_refl _, by rw [abs_last]; grind⟩
  have hcut : ∀ {m}, s.cur ≤ m ∧ m ≤ s.last → ∀ x, s' = s.restart (s.segs.take (m + 1)) x → Moves p s.abs s'.abs := by
    intro m hm x hs
    refine one (.restart (m := m) (by rw [abs_last]; exact hm)) ?_
    have hl : (s.segs.take (m + 1)).length - 1 = m := by have := n.ne; simp only [St.last, List.length_take] at *; omega
    rw [hs]
    simp only [St.abs, St.restart, hl, strip_cap, List.map_take, List.map_map]
    congr 1
  cases h
  case tick => exact one (.tick (n := s.now + 1) (Nat.le_succ _)) rfl
  case «seal» | write | fsyncOk | fsyncFail | show2 => exact .refl
  case anew c x r l k before hx hp =>
    refine one (.again (c := c) (x := x.abs) (r := r) (l := l) (k := k) (b := before) (at_ hx) (by simp only [Conn.abs, hp]) true) ?_
    rw [abs_setConn]; rfl
  case refuse c x r l sec k₀ t0 clk before hx hp =>
    have hq := (lk.held c x r l sec k₀ t0 clk before hx hp).2.2.2
    refine one (.refuse (c := c) (x := x.abs) (sec := sec) (at_ hx) (by simp only [Conn.abs, hp, Phase.sec?]) (by simp [Conn.abs, hq])) ?_
    simp only [St.abs, C.setConn, St.setConn, List.map_set]; rfl
  case close c x hx hp =>
    refine one (.hangup (c := c) (x := x.abs) (at_ hx)) ?_
    rw [abs_setConn]; rfl
  case start c x r rest hx hp ht hq =>
    refine one (.start (c := c) (x := x.abs) (r := r) (rest := rest) (at_ hx) (by simp [Conn.abs, hp]) ht false) ?_
    rw [abs_setConn]; rfl
  case snap c x r l sec clk hx hp hq =>
    refine one (.begin (c := c) (x := x.abs) (r := r) (l := l) (sec := sec) (must := false) (clk := clk) (k := s.cur) (at_ hx) (by simp only [Conn.abs, hp]) hcur (fun _ => hq) (by simp [Conn.abs, hq])) ?_
    rw [abs_setConn]; simp [Conn.abs, hq, St.abs]
  case lock c x r l sec must clk hx hp hq hl =>
    refine one (.begin (c := c) (x := x.abs) (r := r) (l := l) (sec := sec) (must := must) (clk := clk) (k := s.cur) (at_ hx) (by simp only [Conn.abs, hp]) hcur (fun _ => hq) (by simp [Conn.abs, hq])) ?_
    refine Eq.trans ?_ (abs_setConn s c { x with phase := .locked r l sec s.cur s.now clk (s.delivered.map (·.1)) }).symm
    simp [Conn.abs, hq, St.abs]
  case again c x r l sec k before g hx hp hg ha =>
    have hs : sec = 0 := by
      rcases Nat.eq_zero_or_pos sec with h | h
      · exact h
      · have h1 := tr.snap c x r l sec k before hx hp h
        rcases ha with ha | ha
        · rw [hreads r l _ _ h1] at ha; simp at ha
        · simp [h1] at ha
    subst hs
    refine one (.again (c := c) (x := x.abs) (r := r) (l := l) (k := k) (b := before) (at_ hx) (by simp only [Conn.abs, hp]) true) ?_
    rw [abs_setConn]; rfl
  case saw c x r l sec k before g o nx hx hp hg ha =>
    obtain ⟨t1, t2, t3, _⟩ := cl.read lk hg
    have hp' : x.abs.phase = .snap r l sec k before := by simp only [Conn.abs, hp]
    obtain ⟨_, h3, h4⟩ := (i.told.conns c x.abs (at_ hx)).snap _ _ _ _ _ hp'
    have h2 := tr.place c x r l sec k before hx hp
    have hg' : s.abs.segs[k]? = some g.strip := by simp [St.abs, hg]
    have hs : g.strip.reads = g.reads ++ [] := by simp [Seg.strip]
    have hf : s.abs.front k g.strip g.reads = s.abs.upTo k := by rw [upTo_front hg' hs, List.append_nil]
    refine one (.saw (c := c) (x := x.abs) (k := k) (t := s.readClock good k) (late := none) (o := o) (n := nx) (free := true) (must := !p.reads r)
      (at_ hx) hp' hg' hs (by rw [hf]; exact h3) (by rw [hf]; exact t2) (t3 _ (by rw [← abs_order, order_front hg' hs, hf]; rfl)) t1 t1 ha (fun _ => h2)) ?_
    rw [← abs_went]
    simp only [St.abs, C.setConn, St.setConn, List.map_set]
    congr 1
    exact (strip_modifyAt' s.segs k _ g hg).symm
  case commit c x r l sec k₀ t0 clk before g d o nx hx hp hg ha =>
    obtain ⟨_, h2, _, h4⟩ := lk.held c x r l sec k₀ t0 clk before hx hp
    subst h2
    have hp' : x.abs.phase = .snap r l sec k₀ before := by simp only [Conn.abs, hp]
    refine one (.commit (c := c) (x := x.abs) (g := g.strip) (t := s.now) (late := none) (d := d) (o := o) (n := nx) (must := !p.reads r) (at_ hx) hp'
      (by rw [abs_last]; simp [St.abs, hg]) (by rw [abs_order]; exact cl.now) (Nat.le_refl _) (Nat.le_refl _) ha) ?_
    rw [← abs_went]
    simp only [St.abs, C.setConn, St.setConn, List.map_set, List.map_append, strip_cap, ← abs_last]
    rfl
  case keep c x r l sec k₀ t0 clk before g o nx hx hp hg ha =>
    obtain ⟨_, h2, _, h4⟩ := lk.held c x r l sec k₀ t0 clk before hx hp
    subst h2
    have hp' : x.abs.phase = .snap r l sec k₀ before := by simp only [Conn.abs, hp]
    obtain ⟨_, h3, _⟩ := (i.told.conns c x.abs (at_ hx)).snap _ _ _ _ _ hp'
    have hg' : s.abs.segs[s.last]? = some g.strip := by simp [St.abs, hg]
    have hs : g.strip.reads = g.reads ++ [] := by simp [Seg.strip]
    have hf : s.abs.front s.last g.strip g.reads = s.order := by rw [← abs_order, ← Cores.upTo_last s.abs (Nat.le_of_eq (abs_last s)), upTo_front hg' hs, List.append_nil]
    have hb : s.abs.behind s.last [] = [] := by
      have := order_front hg' hs
      rw [hf, abs_order] at this
      exact (List.self_eq_append_right.mp this)
    refine one (.saw (c := c) (x := x.abs) (k := s.last) (t := s.now) (late := none) (o := o) (n := nx) (free := false) (must := !p.reads r)
      (at_ hx) hp' hg' hs (by rw [hf, ← abs_order]; exact fun j hj => let ⟨a, h5, h6⟩ := h3 j hj; ⟨a, order_sub _ a h5, h6⟩)
      (by rw [hf]; exact cl.now) (by rw [hb]; simp) (Nat.le_refl _) (Nat.le_refl _) ha (by simp)) ?_
    rw [← abs_went]
    simp only [St.abs, C.setConn, St.setConn, List.map_set]
    congr 1
    exact (strip_modifyAt' s.segs s.last _ g hg).symm
  case leave c x w rest hx hq hv =>
    refine one (.leave (c := c) (x := x.abs) (w := w) (rest := rest) (at_ hx) hq ?_) ?_
    · have : s.dur ≤ s.cur := by grind
      rcases hv with h | h | h
      · exact .inl h
      · exact .inr (.inl ⟨h.1, by have := h.2; simp only [St.abs]; omega⟩)
      · exact .inr (.inr h)
    · simp only [St.abs, C.setConn, St.setConn, List.map_set]; rfl
  case lost c x w rest hx hq hv =>
    refine one (.lost (c := c) (x := x.abs) (w := w) (rest := rest) (at_ hx) hq hv) ?_
    simp only [St.abs, C.setConn, St.setConn, List.map_set]
    congr 2
    simp only [Conn.abs]
    split <;> rfl
  case show1 k hb =>
    exact one (.stored (m := k) (by rw [abs_last]; simp only [St.abs]; grind)) rfl
  case rollback k hb hl =>
    refine one (.back fun c y r l sec k b hy hp => ?_) ?_
    · obtain ⟨x, hx, rfl⟩ : ∃ x, s.conns[c]? = some x ∧ x.abs = y := by simpa [St.abs] using hy
      cases hph : x.phase with
      | locked r' l' sec' k' t0 clk b' => have := (lk.held c x r' l' sec' k' t0 clk b' hx hph).1; simp [hl] at this
      | snap r' l' sec' k' b' =>
        simp only [Conn.abs, hph, Phase.snap.injEq] at hp
        obtain ⟨_, _, _, h4, _⟩ := hp
        subst h4
        exact tr.place c x r' l' sec' k' b' hx hph
      | _ => simp [Conn.abs, hph] at hp
    have : s.cur = s.dur := by grind
    simp only [St.abs, strip_cap, List.map_take, this]
  case kill m h => exact hcut (m := m) (by simp only [St.inFile] at h; grind) _ rfl
  case power m j h hj =>
    have ht : s.tail.take j = [] := by simp [n.tail]
    exact hcut (m := m) (by grind) _ (by rw [ht, List.append_nil])
where
  strip_modifyAt' (l : List (Seg R D L O)) (k : Nat) (e : Exec R L O) (g : Seg R D L O) (hg : l[k]? = some g) :
      (modifyAt l k fun g => { g with reads := g.reads ++ [e] }).map Seg.strip = modifyAt (l.map Seg.strip) k fun g' => { g' with reads := g.reads ++ e :: [] } := by
    apply List.ext_getElem?
    intro i
    simp only [List.getElem?_map, getElem?_modifyAt]
    split
    · rename_i h; subst h; simp [hg, Seg.strip]
    · rfl

structure LInv (p : Prog R D L O) (d₀ : D) (todo : List (List R)) (s : St R D L O) : Prop where
  nums : LNums s
  locks : Locks s
  clock : Clock s
  tried : Tried p s
  core : Inv p d₀ todo s.abs

theorem LInv.init (d₀ : D) (todo : List (List R)) : LInv p d₀ todo (init d₀ todo) where
  nums := by constructor <;> simp [Cores.init, St.last]
  locks := by constructor <;> simp [Cores.init] <;> grind
  clock := by
    constructor <;> simp [Cores.init, St.order, Seg.execs, St.last]
    · intro j k g g' c c' h1 h2 h3 h4
      cases j <;> simp_all
      subst h1; simp at h4
    · grind
  tried := by constructor <;> simp [Cores.init] <;> grind
  core := by
    have : (Cores.init d₀ todo : St R D L O).abs = C.init d₀ todo := by simp [Cores.init, St.abs, C.init, Seg.strip, Conn.abs]
    rw [this]; exact .init d₀ todo

theorem LInv.reach (hreads : ∀ r l d t, p.reads r = true → (p.sect r l d t).new = none) {d₀ : D} {todo : List (List R)} {s : St R D L O}
    (h : Reach p good d₀ todo s) : LInv p d₀ todo s := by
  induction h with
  | init => exact .init d₀ todo
  | step a _ hf hs ih =>
    have m := lmoves p hf hs
    exact ⟨ih.nums.move p m, ih.locks.move m, ih.clock.move ih.nums ih.locks m, ih.tried.move ih.nums m,
      ih.core.moves (m.sim hreads ih.nums ih.locks ih.clock ih.tried ih.core)⟩

/-- **The first design is right.** For every program whose reading routes change nothing (`hreads`: what the compiler's ROUTE_READS
promises), any number of connections with any requests, and every sequence of steps, crashes, power losses and failed writes
and fsyncs that is `Fair` (part of `Reach`). Here every section has read the clock of its place. -/
theorem lock_right (hreads : ∀ r l d t, p.reads r = true → (p.sect r l d t).new = none) {d₀ : D} {todo : List (List R)} {s : St R D L O}
    (h : Reach p good d₀ todo s) : Right p d₀ todo s.abs ∧ ∀ e ∈ s.abs.order, e.late = none :=
  have i := LInv.reach hreads h
  ⟨i.core.right, by rw [abs_order]; exact i.clock.own⟩

/-- One state of the first design after another is moves of the core, so `real_time` holds for it as it stands. -/
theorem lock_moves (hreads : ∀ r l d t, p.reads r = true → (p.sect r l d t).new = none) {d₀ : D} {todo : List (List R)} {s s' : St R D L O} {a : Act}
    (h : Reach p good d₀ todo s) (hf : Fair s a) (hs : step p good s a = some s') : Moves p s.abs s'.abs :=
  have i := LInv.reach hreads h
  (lmoves p hf hs).sim hreads i.nums i.locks i.clock i.tried i.core

end Cores

#print axioms Cores.lock_right
#print axioms Cores.lock_moves
