import CoreTold
import Commit
/-!
# The design that will be built follows the core
-/
namespace Cores.Commit
open Cores
set_option linter.unusedSectionVars false

/-- The only thing that has to be known about tables: a change changes nothing else. -/
class Lawful (D : Type) (X V : outParam Type) [BEq X] [Tables D X V] : Prop where
  keep : ∀ (d : D) (ws : List (X × V)) (x : X), x ∉ ws.map (·.1) → Tables.get (Tables.put d ws) x = Tables.get d x

/-- What is assumed of a program and of what the runtime notes about it. -/
structure Honest (p : CProg R X V L O) : Prop where
  /-- the runtime notes everything that a run looks at: with the same values there, the run is the same -/
  notes : ∀ r l (f f' : X → V) t, (∀ x ∈ (p.run r l f t).looked, f x = f' x) → p.run r l f' t = p.run r l f t
  /-- and it knows how fine the run has read the clock: it is the same for all times of one block. (With 0 for every time: `t / 0 = 0`) -/
  clock : ∀ r l f t t', t' / (p.run r l f t).clock = t / (p.run r l f t).clock → p.run r l f t' = p.run r l f t

abbrev good : CRules := {}

variable {R D X V L O : Type} [BEq X] [LawfulBEq X] [Tables D X V] [Lawful D X V] [Inhabited V] {p : CProg R X V L O}

/-! ## The state as the core sees it -/

/-- A run that began on something that is lost has begun again. -/
def absPhase (p : CProg R X V L O) (s : S R D X V L O) : CPhase R D X V L → Phase R L
  | .idle => .idle
  | .ready r l sec _ => .ready r l sec false none
  | .runs u _ _ _ _ _ | .asks u _ _ _ | .commits u _ _ _ _ | .way u _ _ | .fails u =>
    if s.lost u.k u.gen then .ready u.r (p.start u.r) 0 false none else .snap u.r u.l u.sec u.k u.before

def absConn (p : CProg R X V L O) (s : S R D X V L O) (x : CConn R D X V L O) : Conn R L O := ⟨x.todo, x.req, absPhase p s x.phase, x.queue⟩

def S.abs (p : CProg R X V L O) (s : S R D X V L O) : C R D L O :=
  { now := s.now, segs := s.segs, cur := s.dur, gen := s.gen, ends := s.ends, conns := s.conns.map (absConn p s)
    delivered := s.delivered, refused := s.refused }

/-! ## Values that a run knows -/

theorem on_same {known : List (X × V)} {f : X → V} (h : ∀ k ∈ known, k.2 = f k.1) : on known f = f := by
  funext x
  simp only [on]
  split
  · rename_i k hk
    have h1 := List.mem_of_find?_eq_some hk
    have h2 := List.find?_some hk
    rw [h k h1, eq_of_beq h2]
  · rfl

/-- What it has looked at decides what it does. -/
theorem only_eq (hp : Honest p) {r : R} {l : L} {known : List (X × V)} {f : X → V} {t : Nat} (h : ∀ k ∈ known, k.2 = f k.1)
    (hc : ∀ x ∈ (only p r l known t).looked, known.any (·.1 == x) = true) : p.run r l f t = only p r l known t := by
  refine hp.notes r l _ f t fun x hx => ?_
  have := hc x hx
  simp only [on]
  split
  · rename_i k hk
    have h1 := List.mem_of_find?_eq_some hk
    have h2 := List.find?_some hk
    rw [h k h1, eq_of_beq h2]
  · rename_i hk
    rw [List.find?_eq_none] at hk
    obtain ⟨k, h1, h2⟩ := List.any_eq_true.mp this
    exact absurd h2 (hk k h1)

/-- The other way round: what a run does that has everything at hand, it also does with what it has noted. -/
theorem only_seen (hp : Honest p) {r : R} {l : L} {f : X → V} {t : Nat} :
    only p r l (seen [] f (p.run r l f t).looked) t = p.run r l f t := by
  refine hp.notes r l f _ t fun x hx => ?_
  simp only [on]
  split
  · rename_i k hk
    have h1 := List.mem_of_find?_eq_some hk
    have h2 := List.find?_some hk
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp h1
    have : y = x := eq_of_beq h2
    subst this; simp [on]
  · rename_i hk
    rw [List.find?_eq_none] at hk
    exact absurd (by simp) (hk (x, on [] f x) (List.mem_map_of_mem hx))

theorem seen_same {known : List (X × V)} {f : X → V} {xs : List X} (h : on known f = f) : seen known f xs = seen [] f xs := by
  simp only [seen, h]
  rw [show on ([] : List (X × V)) f = f from funext fun _ => rfl]

theorem seen_val {f : X → V} {xs : List X} : ∀ k ∈ seen [] f xs, k.2 = f k.1 := by
  intro k hk; obtain ⟨y, _, rfl⟩ := List.mem_map.mp hk; rfl

theorem seen_has {known : List (X × V)} {f : X → V} {xs : List X} {x : X} (h : x ∈ xs) : (seen known f xs).any (·.1 == x) = true :=
  List.any_eq_true.mpr ⟨_, List.mem_map_of_mem h, by simp⟩

/-! ## Blocks of the clock -/

theorem block_le (g t : Nat) : block g t ≤ t := Nat.div_mul_le_self t g

/-- The start of a block, or something later that is not behind its end, lies in the block. -/
theorem in_block {g t m : Nat} (h : m / g ≤ t / g) : max (block g t) m / g = t / g := by
  have h1 : block g t / g = t / g := by
    rcases Nat.eq_zero_or_pos g with h0 | h0
    · subst h0; simp
    · exact Nat.mul_div_cancel _ h0
  rcases Nat.le_total (block g t) m with h2 | h2
  · rw [Nat.max_eq_right h2]; exact Nat.le_antisymm h (h1 ▸ Nat.div_le_div_right h2)
  · rw [Nat.max_eq_left h2, h1]

theorem seen_key {known : List (X × V)} {f : X → V} {xs : List X} : ∀ k ∈ seen known f xs, k.1 ∈ xs := by
  intro k hk; obtain ⟨y, h, rfl⟩ := List.mem_map.mp hk; exact h

/-! ## Every step under the good rules, written out -/

theorem after_good (x : CConn R D X V L O) (w : Wait O) (r : R) (sec : Nat) (b : Bool) (n : Option L) :
    x.after good w r sec b n = { x with queue := x.queue ++ [{ w with more := n.isSome }], phase := match n with | some l => .ready r l (sec + 1) (!b) | none => .idle } := by
  cases n <;> simp [CConn.after]

variable (p : CProg R X V L O)

/-- `hang`: may connections be hung up (a worker dies, or a new start)? `lose`: may the service step back after a failed fsync? -/
inductive Moved (hang lose : Prop) (s : S R D X V L O) : S R D X V L O → Prop
  | tick {n} : Moved hang lose s { s with now := s.now + n }
  | start {c x r rest} (hx : s.conns[c]? = some x) (hp : x.phase = .idle) (ht : x.todo = r :: rest) :
      Moved hang lose s (s.setConn c { x with todo := rest, req := x.req + 1, phase := .ready r (p.start r) 0 (!p.reads r) })
  | begin {c x r l sec chg v g} (hx : s.conns[c]? = some x) (hp : x.phase = .ready r l sec chg) (hs : 0 < sec → x.queue = [] ∧ p.reads r = true)
      (hw : ∀ w ∈ x.queue, s.verdict w ≠ .lost ∧ w.k ≤ x.queue.foldl (fun m w => max m w.k) 0)
      (hv : v = if chg then s.last else max s.dur (x.queue.foldl (fun m w => max m w.k) 0)) (hg : s.segs[v]? = some g) :
      Moved hang lose s (s.setConn c { x with phase := .runs ⟨r, l, sec, v, s.gen, s.delivered.map (·.1) ++ x.queue.map (·.id), s.now⟩ v g.d [] chg none })
  | clockRun {c x u v d known chg} (hx : s.conns[c]? = some x) (hp : x.phase = .runs u v d known chg none) :
      Moved hang lose s (s.setConn c { x with phase := .runs u v d known chg (some s.now) })
  | clockWay {c x u known} (hx : s.conns[c]? = some x) (hp : x.phase = .way u known none) :
      Moved hang lose s (s.setConn c { x with phase := .way u known (some s.now) })
  | forward {c x u v d known clk n g} (hx : s.conns[c]? = some x) (hp : x.phase = .runs u v d known true clk) (hg : s.segs[s.last]? = some g)
      (hu : u.gen = s.gen) (hv : v < s.last)
      (hn : known.length ≤ n) (hs : ∀ y ∈ (p.run u.r u.l (on known (Tables.get d)) (clk.getD 0)).looked.take n, s.stamp y ≤ v) :
      Moved hang lose s (s.setConn c { x with phase := .runs u s.last g.d (seen known (Tables.get d) ((p.run u.r u.l (on known (Tables.get d)) (clk.getD 0)).looked.take n)) true clk })
  /-- the run is thrown away and begins again: it wants to change something and was a reading run, or what it stands on is lost, or its
  commit is refused -/
  | anew {c x u chg s'} (hx : s.conns[c]? = some x) (hs : u.sec = 0)
      (hs' : (s' = s ∧ ((∃ v d known chg clk, x.phase = .runs u v d known chg clk) ∨ ∃ v known t, x.phase = .asks u v known t)) ∨
        ∃ v known clk gave, x.phase = .commits u v known clk gave ∧ s.right ≠ some c ∧ s' = { s with closing := none }) :
      Moved hang lose s (s'.setConn c { x with phase := .ready u.r u.l 0 chg })
  | toCommit {c x u v d known chg clk a} (hx : s.conns[c]? = some x) (hp : x.phase = .runs u v d known chg clk) (hc : s.closing = none)
      (hs : u.sec = 0 → chg = true) (ha : p.run u.r u.l (on known (Tables.get d)) (clk.getD 0) = a) (hk : clk = none → a.clock = 0) (hw : a.writes ≠ []) :
      Moved hang lose s { s.setConn c { x with phase := .commits u v (seen known (Tables.get d) a.looked) (clk.getD 0) s.gaveMax } with closing := some c }
  | ask {c x u v d known chg t a} (hx : s.conns[c]? = some x) (hp : x.phase = .runs u v d known chg (some t)) (hl : s.lost v u.gen = false)
      (ha : p.run u.r u.l (on known (Tables.get d)) t = a) (hw : a.writes = []) :
      Moved hang lose s { s.setConn c { x with phase := .asks u v (seen known (Tables.get d) a.looked) t } with gave := s.gave.modify x.worker (max (block a.clock t)) }
  | free {c x u v d known chg clk a} (hx : s.conns[c]? = some x) (hp : x.phase = .runs u v d known chg clk) (hl : s.lost v u.gen = false)
      (ha : p.run u.r u.l (on known (Tables.get d)) (clk.getD 0) = a) (hw : a.writes = []) (hk : a.clock = 0) :
      Moved hang lose s (s.placed good (p.reads u.r) c x u v (s.point v u.before) none a)
  | wayOver {c x u known clk} (hx : s.conns[c]? = some x) (hp : x.phase = .way u known clk) (hc : s.closing = none)
      (hl : ∀ y ∈ (only p u.r u.l known (clk.getD 0)).looked, known.any (·.1 == y) = true) (hk : clk = none → (only p u.r u.l known (clk.getD 0)).clock = 0) :
      Moved hang lose s { s.setConn c { x with phase := .commits u s.last known (clk.getD 0) s.gaveMax } with closing := some c }
  | place {c x u v known t a} (hx : s.conns[c]? = some x) (hp : x.phase = .asks u v known t) (hl : s.lost v u.gen = false) (hc : s.closing = none)
      (ha : only p u.r u.l known t = a) (h1 : v = s.last ∨ block a.clock t ≤ s.time (v + 1)) (h2 : s.time v / a.clock ≤ t / a.clock) :
      Moved hang lose s (s.placed good (p.reads u.r) c x u v (max (block a.clock t) (s.point v u.before)) none a)
  /-- E1 -/
  | placeLate {c x u v known t a} (hx : s.conns[c]? = some x) (hp : x.phase = .asks u v known t) (hl : s.lost v u.gen = false) (hc : s.closing = none)
      (ha : only p u.r u.l known t = a) :
      Moved hang lose s { s.placed good (p.reads u.r) c x u v (s.point v u.before) (some t) a with excused := (c, x.req, u.sec) :: s.excused }
  | onceMore {c x u v known t g} (hx : s.conns[c]? = some x) (hp : x.phase = .asks u v known t) (hl : s.lost v u.gen = false) (hg : s.segs[s.last]? = some g) :
      Moved hang lose s (s.setConn c { x with phase := .runs { u with gen := s.gen, since := s.now } s.last g.d [] (!p.reads u.r) none })
  /-- a section after a wait has begun on something that is lost now -/
  | giveUp {c x u} (hx : s.conns[c]? = some x) (hp : (∃ v d known chg clk, x.phase = .runs u v d known chg clk) ∨ ∃ v known t, x.phase = .asks u v known t) (hn : u.gen ≠ s.gen) :
      Moved hang lose s (s.setConn c { x with phase := .fails u })
  | wayLost {c x u known clk} (hx : s.conns[c]? = some x) (hp : x.phase = .way u known clk) (hc : s.closing = none) (hn : u.gen ≠ s.gen) :
      Moved hang lose s ((s.opens true).setConn c { x with phase := .fails u })
  | noCommit {c x u v known clk gave b} (hx : s.conns[c]? = some x) (hp : x.phase = .commits u v known clk gave)
      (hb : b = true → s.blamed = true ∨ (s.right ≠ some c ∧ 0 < u.sec ∧ p.reads u.r = false))
      (hn : u.gen ≠ s.gen ∨ s.right ≠ some c ∧ 0 < u.sec) :
      Moved hang lose s { (s.opens (s.right == some c)).setConn c { x with phase := .fails u } with blamed := b }
  | refuse {c x u} (hx : s.conns[c]? = some x) (hp : x.phase = .fails u) (hq : x.queue = []) :
      Moved hang lose s { s.setConn c { x with phase := .idle } with refused := s.refused ++ [(c, x.req, u.sec)] }
  /-- `T`: its place in time; `late`: its clock, if that is another one, which makes it one of `ex` -/
  | readOver {c x u v known clk gave g a T late ex} (hx : s.conns[c]? = some x) (hp : x.phase = .commits u v known clk gave) (hg : s.segs[s.last]? = some g) (hu : u.gen = s.gen)
      (ha : only p u.r u.l known clk = a) (h1 : s.right ≠ some c → ∀ y ∈ a.looked, s.stamp y ≤ v) (hT : T = max (block a.clock clk) (max (s.time s.last) gave))
      (hl : late = none ∧ ex = s.excused ∧ max (s.time s.last) gave / a.clock ≤ clk / a.clock ∨ late = some clk ∧ ex = (c, x.req, u.sec) :: s.excused)
      (hw : a.writes = []) :
      Moved hang lose s { (S.opens { s with excused := ex } (s.right == some c)).placed good (p.reads u.r) c x u s.last T late a with
        gave := s.gave.modify x.worker (max (block a.clock clk)) }
  | publish {c x u v known clk gave g a T late ex} (hx : s.conns[c]? = some x) (hp : x.phase = .commits u v known clk gave) (hg : s.segs[s.last]? = some g) (hu : u.gen = s.gen)
      (ha : only p u.r u.l known clk = a) (h1 : s.right ≠ some c → (∀ y ∈ a.looked, s.stamp y ≤ v) ∧ ∀ w ∈ a.writes, w.1 ∉ s.reserved)
      (hT : T = max (block a.clock clk) (max (s.time s.last) gave))
      (hl : late = none ∧ ex = s.excused ∧ max (s.time s.last) gave / a.clock ≤ clk / a.clock ∨ late = some clk ∧ ex = (c, x.req, u.sec) :: s.excused)
      (hw : a.writes ≠ []) :
      Moved hang lose s { (S.opens { s with excused := ex } (s.right == some c)).setConn c (x.after good ⟨(c, x.req, u.sec), a.out, false, s.last + 1, s.gen, false⟩ u.r u.sec (p.reads u.r) a.next) with
        segs := s.segs ++ [⟨Tables.put g.d a.writes, some ⟨(c, x.req, u.sec), u.r, u.l, T, true, a.out, a.next, u.before, late⟩, [], none⟩]
        info := s.info ++ [(a.writes.map (·.1), T)] }
  | right {c x r l sec chg} (hx : s.conns[c]? = some x) (hp : x.phase = .ready r l sec chg) (hr : s.right = none) (hs : 0 < sec → x.queue = []) (hw : ∀ w ∈ x.queue, s.verdict w ≠ .lost) :
      Moved hang lose s { s.setConn c { x with phase := .way ⟨r, l, sec, if sec = 0 then s.last else s.dur, s.gen, s.delivered.map (·.1) ++ x.queue.map (·.id), s.now⟩ [] none } with right := some c }
  | reserve {c x u known clk y g} (hx : s.conns[c]? = some x) (hp : x.phase = .way u known clk) (hc : s.closing = none) (hu : u.gen = s.gen)
      (hg : s.segs[s.last]? = some g) :
      Moved hang lose s { s.setConn c { x with phase := .way u (known ++ [(y, Tables.get g.d y)]) clk } with reserved := y :: s.reserved }
  | leave {c x w rest} (hx : s.conns[c]? = some x) (hq : x.queue = w :: rest) (hv : s.verdict w = .yes) :
      Moved hang lose s { s.setConn c { x with queue := rest } with delivered := s.delivered ++ [(w.id, w.out)] }
  | lost {c x w rest} (hx : s.conns[c]? = some x) (hq : x.queue = w :: rest) (hv : s.verdict w = .lost) :
      Moved hang lose s { s.setConn c { x with queue := rest, phase := if w.more then .idle else x.phase } with refused := s.refused ++ [w.id] }
  /-- the journal process takes, writes or fails -/
  | batch {b} (h : ∀ k st, b = some (k, st) → (s.batch = none ∧ k = s.last ∧ s.dur < s.last) ∨ ∃ st', s.batch = some (k, st')) (hn : b = none → s.batch = none)
      (hs : ∀ k st, b = some (k, st) → st = .sealed ∨ st = .written ∨ st = .failed) : Moved hang lose s { s with batch := b }
  | stored {k st} (h : s.batch = some (k, st)) : Moved hang lose s { s with batch := none, synced := k, dur := k }
  | back {k st} (hl : lose) (h : s.batch = some (k, st)) (hc : s.closing = none) :
      Moved hang lose s { s with segs := s.segs.take (s.dur + 1), info := s.info.take (s.dur + 1), gen := s.gen + 1, ends := s.ends ++ [s.dur], batch := none }
  | die {w cl ri re} (hh : hang) (hc : cl = s.closing ∧ (∀ c x, s.closing = some c → s.conns[c]? = some x → x.worker ≠ w) ∨ cl = none ∧ ∀ c x, s.closing = some c → s.conns[c]? = some x → x.worker = w)
      (hr : (ri = s.right ∧ re = s.reserved) ∧ (∀ c x, s.right = some c → s.conns[c]? = some x → x.worker ≠ w) ∨ ri = none ∧ re = [] ∧ ∀ c x, s.right = some c → s.conns[c]? = some x → x.worker = w) :
      Moved hang lose s { s with closing := cl, right := ri, reserved := re, conns := s.conns.map fun x => if x.worker == w then { x with phase := .idle, queue := [] } else x }
  | restart {m} (hh : hang) (h : s.dur ≤ m ∧ m ≤ s.last) : Moved hang lose s { s.restart m with synced := m }

abbrev CMove (s s' : S R D X V L O) : Prop := Moved p True True s s'

theorem foldl_max_le {l : List α} {f : α → Nat} {m : Nat} : m ≤ l.foldl (fun m a => max m (f a)) m ∧ ∀ a ∈ l, f a ≤ l.foldl (fun m a => max m (f a)) m := by
  induction l generalizing m with
  | nil => simp
  | cons b l ih =>
    obtain ⟨h1, h2⟩ := ih (m := max m (f b))
    simp only [List.foldl_cons]
    refine ⟨by omega, fun a ha => ?_⟩
    rcases List.mem_cons.mp ha with rfl | ha
    · omega
    · exact h2 a ha

/-- The numbers of the journal process, as far as the steps need them. -/
structure Batch (s : S R D X V L O) : Prop where
  ne : 0 < s.segs.length
  synced : s.synced = s.dur
  batch : ∀ k st, s.batch = some (k, st) → s.dur < k ∧ k ≤ s.last
  dur : s.dur ≤ s.last

/-- What leaves the connections alone. -/
def CAct.steady : CAct → Bool
  | .die _ | .kill _ | .power _ => false
  | _ => true

theorem moved {hang lose : Prop} {s s' : S R D X V L O} {a : CAct} (n : Batch s) (h : step p good s a = some s') (hh : a.steady = false → hang) (hl' : a = .back → lose) :
    Moved p hang lose s s' := by
  have nb := n.batch
  have thrown : ∀ {c : Nat} {x : CConn R D X V L O} {u : Run R L} {chg : Bool}, s.conns[c]? = some x → ((∃ v d known chg clk, x.phase = .runs u v d known chg clk) ∨ ∃ v known t, x.phase = .asks u v known t) →
      u.gen ≠ s.gen → Moved p hang lose s (s.thrown c x u chg) := by
    intro c x u chg hx hp hn
    by_cases hs : u.sec = 0
    · simp only [S.thrown, hs, ite_true]; exact .anew hx hs (.inl ⟨rfl, hp⟩)
    · simp only [S.thrown, hs, ite_false]; exact .giveUp hx hp hn
  have gone : ∀ {v g : Nat}, s.lost v g = true → g ≠ s.gen := by
    intro v g hl; simp only [S.lost, Bool.and_eq_true, bne_iff_ne] at hl; exact hl.1
  cases a <;> simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  case tick => cases h; exact .tick
  case start c =>
    obtain ⟨x, hx, h⟩ := h
    split at h <;> simp at h
    rename_i hp ht; subst h; exact .start hx hp ht
  case begin c =>
    obtain ⟨x, hx, h⟩ := h
    split at h <;> try contradiction
    rename_i r l sec chg hp
    split at h <;> try contradiction
    rename_i hs
    split at h <;> try contradiction
    rename_i hw
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨g, hg, h⟩ := h
    cases h
    refine .begin hx hp ?_ ?_ (by rfl) hg
    · intro h0
      simp only [Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true', not_and, not_or, h0, true_implies] at hs
      exact ⟨by simpa using hs.1, by simpa using hs.2⟩
    · intro w hw'
      refine ⟨fun h => hw ?_, (foldl_max_le (f := fun w : Wait O => w.k)).2 w hw'⟩
      exact List.any_eq_true.mpr ⟨w, hw', by rw [h]; rfl⟩
  case clock c =>
    obtain ⟨x, hx, h⟩ := h
    split at h <;> try contradiction
    · cases h; exact .clockRun hx ‹_›
    · cases h; exact .clockWay hx ‹_›
  case forward c n =>
    obtain ⟨x, hx, h⟩ := h
    split at h <;> try contradiction
    rename_i u v d known clk hp
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨g, hg, h⟩ := h
    split at h <;> simp at h
    rename_i hh
    subst h
    exact .forward hx hp hg hh.1 hh.2.1 hh.2.2.2.1 (by simpa [good] using hh.2.2.2.2)
  case over c =>
    obtain ⟨x, hx, h⟩ := h
    split at h <;> try contradiction
    · rename_i u v d known chg clk hp
      split at h <;> try contradiction
      rename_i hk
      split at h
      · rename_i hw
        split at h
        · rename_i hs
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
          cases h; exact .anew hx hs.2 (.inl ⟨rfl, by simp [hp]⟩)
        · rename_i hs
          split at h <;> simp at h
          rename_i hc; subst h
          exact .toCommit hx hp (by simpa using hc) (fun h0 => by simpa [h0] using hs) rfl (fun h0 => by simpa [h0] using hk) (by simpa using hw)
      · rename_i hw
        have hw : (p.run u.r u.l (on known (Tables.get d)) (clk.getD 0)).writes = [] := by simpa using hw
        split at h
        · cases h; exact thrown hx (by simp [hp]) (gone ‹_›)
        · rename_i hl
          have hl : s.lost v u.gen = false := by simpa using hl
          split at h
          · rename_i hc
            cases h
            cases clk with
            | none => simp only [Option.getD_none, Option.isNone_none, Bool.and_true] at hk; exact absurd hc hk
            | some t => exact .ask hx hp hl rfl hw
          · rename_i hc
            cases h
            exact .free hx hp hl rfl hw (by simpa using hc)
    · rename_i u known clk hp
      split at h <;> try contradiction
      rename_i hk
      split at h <;> try contradiction
      rename_i hl
      split at h <;> try contradiction
      rename_i hc
      cases h
      refine .wayOver hx hp (by simpa using hc) ?_ (fun h0 => by simpa [h0] using hk)
      intro y hy
      simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_true', Bool.not_eq_false] at hl
      simpa using hl y hy
  case place c slow =>
    obtain ⟨x, hx, h⟩ := h
    split at h <;> try contradiction
    rename_i u v known t hp
    split at h
    · cases h; exact thrown hx (by simp [hp]) (gone ‹_›)
    · rename_i hl
      have hl : s.lost v u.gen = false := by simpa using hl
      split at h <;> try contradiction
      rename_i hc
      have hc : s.closing = none := by simpa [good] using hc
      simp only [good, ite_true] at h
      split at h
      · rename_i ht
        cases h
        simp only [Bool.not_true, Bool.false_eq_true, false_or] at ht
        exact .place hx hp hl hc rfl ht.1 ht.2
      · split at h
        · cases h; exact .placeLate hx hp hl hc rfl
        · simp only [Option.bind_eq_some_iff] at h
          obtain ⟨g, hg, h⟩ := h
          cases h
          exact .onceMore hx hp hl hg
  case publish c slow =>
    obtain ⟨x, hx, h⟩ := h
    split at h <;> try contradiction
    rename_i u v known clk gave hp
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨g, hg, h⟩ := h
    split at h
    · split at h
      · rename_i hs
        cases h
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hs
        have hr : s.right ≠ some c := by have := hs.2; simpa using this
        have : s.opens (s.right == some c) = { s with closing := none } := by simp [S.opens, hs.2]
        rw [this]
        exact .anew hx hs.1 (.inr ⟨v, known, clk, gave, hp, hr, rfl⟩)
      · rename_i hh hs
        cases h
        simp only [Bool.true_and, Bool.and_true, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at hh hs
        have hn : u.gen ≠ s.gen ∨ s.right ≠ some c := by
          rcases hh with ((hh | hh) | hh) | hh
          · exact .inl hh
          · exact .inr hh.1
          · exact .inr hh.1
          · exact .inr hh.1.2
        refine .noCommit hx hp (fun hb => ?_) (hn.imp_right fun hr => ⟨hr, Nat.pos_of_ne_zero fun h0 => hs ⟨h0, hr⟩⟩)
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at hb
        rcases hb with hb | ⟨hb, hg⟩
        · exact .inl hb
        · have hr := hn.resolve_left (fun h => h hg); exact .inr ⟨hr, hb.resolve_left hr⟩
    · rename_i hh
      simp only [Bool.true_and, Bool.and_true, Bool.or_eq_true, Bool.and_eq_true, not_or, not_and, bne_iff_ne, ne_eq, Decidable.not_not, decide_eq_true_eq, Nat.not_lt,
        Bool.not_eq_true', beq_eq_false_iff_ne, List.any_eq_true, not_exists] at hh
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, _⟩ := hh
      have hl : ∀ (q : Bool), (q = true ↔ max (s.time s.last) gave / (only p u.r u.l known clk).clock ≤ clk / (only p u.r u.l known clk).clock) →
          (if q then none else some clk) = none ∧ (if q then s.excused else (c, x.req, u.sec) :: s.excused) = s.excused ∧
            max (s.time s.last) gave / (only p u.r u.l known clk).clock ≤ clk / (only p u.r u.l known clk).clock ∨
          (if q then none else some clk) = some clk ∧ (if q then s.excused else (c, x.req, u.sec) :: s.excused) = (c, x.req, u.sec) :: s.excused := by
        intro q hq
        cases q with
        | true => exact .inl ⟨rfl, rfl, hq.mp rfl⟩
        | false => exact .inr ⟨rfl, rfl⟩
      split at h
      · rename_i hw
        cases h
        exact .readOver hx hp hg h1 rfl (fun hr y hy => h2 hr y hy) rfl (hl _ (by simp)) (by simpa using hw)
      · rename_i hw
        cases h
        refine .publish hx hp hg h1 rfl (fun hr => ⟨fun y hy => h2 hr y hy, fun w hw' hm => ?_⟩) rfl (hl _ (by simp)) (by simpa using hw)
        exact h3 hr w hw' (by simpa using hm)
  case right c =>
    obtain ⟨x, hx, h⟩ := h
    split at h <;> try contradiction
    rename_i r l sec chg hp
    split at h <;> simp at h
    rename_i hh
    subst h
    simp only [not_or, not_and] at hh
    refine .right hx hp (by simpa using hh.1) (fun h0 => by simpa using hh.2.1 h0) fun w hw h => hh.2.2 ?_
    exact List.any_eq_true.mpr ⟨w, hw, by rw [h]; rfl⟩
  case reserve c =>
    obtain ⟨x, hx, h⟩ := h
    split at h <;> try contradiction
    rename_i u known clk hp
    split at h <;> try contradiction
    rename_i hc
    split at h
    · cases h; exact .wayLost hx hp (by simpa using hc) (by simpa using ‹(u.gen != s.gen) = true›)
    · rename_i hu
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨y, hy, g, hg, h⟩ := h
      cases h
      exact .reserve hx hp (by simpa using hc) (by simpa using hu) (by simpa [good] using hg)
  case leave c =>
    obtain ⟨x, hx, h⟩ := h
    split at h
    · split at h <;> simp at h
      subst h; exact .refuse hx ‹_› ‹_›
    rename_i w rest hq
    split at h <;> simp at h
    · subst h; exact .leave hx hq ‹_›
    · subst h; exact .lost hx hq ‹_›
  case «seal» =>
    split at h <;> simp at h
    rename_i hh; subst h
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq] at hh
    exact .batch (b := some (s.last, .sealed)) (fun k st h => by cases h; exact .inl ⟨hh.1, rfl, hh.2⟩) (by simp) (by simp)
  case write =>
    split at h <;> simp at h
    rename_i k hb; subst h
    exact .batch (b := some (k, .written)) (fun k' st h => by cases h; exact .inr ⟨_, hb⟩) (by simp) (by simp)
  case fsyncOk =>
    split at h <;> simp at h
    rename_i k hb; subst h
    exact .stored hb
  case fsyncFail =>
    split at h <;> simp at h
    rename_i k hb; subst h
    exact .batch (b := some (k, .failed)) (fun k' st h => by cases h; exact .inr ⟨_, hb⟩) (by simp) (by simp)
  case back =>
    split at h <;> try contradiction
    rename_i k hb
    split at h <;> simp at h
    rename_i hc; subst h
    exact .back (hl' rfl) hb (by simpa using hc)
  case die w =>
    cases h
    refine .die (hh rfl) ?_ ?_
    · split
      · rename_i hh; refine .inr ⟨rfl, fun c x h1 h2 => ?_⟩; simpa [h1, h2] using hh
      · rename_i hh; refine .inl ⟨rfl, fun c x h1 h2 => ?_⟩; simpa [h1, h2] using hh
    · split
      · rename_i hh; refine .inr ⟨rfl, rfl, fun c x h1 h2 => ?_⟩; simpa [h1, h2] using hh
      · rename_i hh; refine .inl ⟨⟨rfl, rfl⟩, fun c x h1 h2 => ?_⟩; simpa [h1, h2] using hh
  case kill m =>
    simp only [Bool.true_or, ite_true] at h
    have hd := n.dur
    cases hb : s.batch with
    | none =>
      simp only [hb] at h
      split at h <;> simp at h
      rename_i hm; subst h
      exact .restart (hh rfl) (by omega)
    | some b =>
      obtain ⟨k, st⟩ := b
      have := nb k st hb
      cases st <;> simp only [hb] at h <;> split at h <;> simp at h <;> rename_i hm <;> subst h <;> exact .restart (hh rfl) (by omega)
  case power m =>
    have hd := n.dur
    have hy := n.synced
    have hr : s.restart m = { s.restart m with synced := m } := rfl
    cases hb : s.batch with
    | none =>
      simp only [hb] at h
      split at h <;> simp at h
      rename_i hm; subst h
      rw [hr]; exact .restart (hh rfl) (by omega)
    | some b =>
      obtain ⟨k, st⟩ := b
      have := nb k st hb
      simp only [hb] at h
      split at h <;> simp at h
      rename_i hm; subst h
      rw [hr]; exact .restart (hh rfl) (by omega)

theorem cmoves {s s' : S R D X V L O} {a : CAct} (n : Batch s) (h : step p good s a = some s') : CMove p s s' := moved p n h (fun _ => trivial) fun _ => trivial

end Cores.Commit
