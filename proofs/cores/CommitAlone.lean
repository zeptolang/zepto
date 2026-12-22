import CommitAlive
/-!
# The design that will be built: who is not disturbed gets an answer

`never_stuck` allows a service that begins every run again for ever, and `Right` one that refuses everything or leaves an answer out. `alone_answers`: if nobody else does anything and nothing
fails, a section comes to its end and its answer leaves. `no_refusal`: without a failed fsync nobody gets 500. `commit_no_gap`: no answer of a connection is left out.
-/
namespace Cores.Commit
open Cores
set_option linter.unusedSectionVars false
variable {R D X V L O : Type} [BEq X] [LawfulBEq X] [Tables D X V] [Lawful D X V] [Inhabited V] {p : CProg R X V L O}
variable {d₀ : D} {workers : Nat} {todo : List (Nat × List R)}

/-! ## Alone -/

/-- The steps of the route on connection `c` and of the journal process, and nothing fails. `way`: with the right of way. Nobody is excused because of 5 ms. -/
def CAct.alone (c : Nat) (way : Bool) : CAct → Bool
  | .begin c' | .clock c' | .over c' | .place c' false | .publish c' false | .leave c' => c' == c
  | .right c' | .reserve c' => way && c' == c
  | .seal | .write | .fsyncOk | .back => true
  | _ => false

inductive Alone (p : CProg R X V L O) (c : Nat) (way : Bool) : S R D X V L O → S R D X V L O → Prop
  | refl {s} : Alone p c way s s
  | step {s s' s''} (a : CAct) (ha : a.alone c way = true) : Alone p c way s s' → step p good s' a = some s'' → Alone p c way s s''

variable {c : Nat} {way : Bool}

theorem Alone.steps {s s' : S R D X V L O} (h : Alone p c way s s') : Steps p good s s' := by
  induction h with
  | refl => exact .refl
  | step a _ _ hs ih => exact .step a ih hs

theorem Alone.trans {a b d : S R D X V L O} (h : Alone p c way a b) (h' : Alone p c way b d) : Alone p c way a d := by
  induction h' with
  | refl => exact h
  | step a hc _ hs ih => exact .step a hc ih hs

theorem Alone.one {s s' : S R D X V L O} (a : CAct) (hc : a.alone c way = true) (h : Commit.step p good s a = some s') : Alone p c way s s' := .step a hc .refl h

/-- Nothing is reserved when nobody has the right of way. -/
theorem CMove.unreserved {s s' : S R D X V L O} (i : Ok p s) (h : s.right = none → s.reserved = []) (m : CMove p s s') : s'.right = none → s'.reserved = [] := by
  have opens : ∀ ex b, (S.opens { s with excused := ex } b).right = none → (S.opens { s with excused := ex } b).reserved = [] := by
    intro ex b; cases b
    · exact h
    · exact fun _ => rfl
  cases m
  case anew hs' => rcases hs' with ⟨rfl, _⟩ | ⟨_, _, _, _, _, _, rfl⟩ <;> exact h
  case noCommit => exact opens s.excused _
  case readOver => exact opens _ _
  case publish => exact opens _ _
  case wayLost => exact fun _ => rfl
  case right => intro h1; cases h1
  case reserve c x u known clk y g hx hp hc hu hg =>
    intro h1
    have := (i.conns c x hx).2
    rw [hp] at this
    exact absurd (this.1.1.symm.trans h1) (by simp)
  case die hr => rcases hr with ⟨⟨rfl, rfl⟩, _⟩ | ⟨_, rfl, _⟩ <;> first | exact h | exact fun _ => rfl
  case restart => exact fun _ => rfl
  all_goals exact h

theorem unreserved (hp : Honest p) (hw : ∀ t ∈ todo, t.1 < workers) {s : S R D X V L O} (h : Reach p good d₀ workers todo s) : s.right = none → s.reserved = [] := by
  induction h with
  | init => exact fun _ => rfl
  | step a h hs ih => have i := (reach_ok hp hw h).1; exact (cmoves p i.batch hs).unreserved i ih

/-- Nothing can have changed after the newest version. -/
theorem stamp_le {s : S R D X V L O} (i : Ok p s) (x : X) : s.stamp x ≤ s.last := by
  have : ∀ (l : List ((List X × Nat) × Nat)) (m : Nat), m ≤ s.last → (∀ q ∈ l, q.2 ≤ s.last) → l.foldl (fun m q => if q.1.1.contains x then max m q.2 else m) m ≤ s.last := by
    intro l
    induction l with
    | nil => intro m h _; exact h
    | cons a l ih =>
      intro m h ha
      refine ih _ ?_ fun q hq => ha q (by simp [hq])
      have := ha a (by simp)
      dsimp only; split
      · exact Nat.max_le.mpr ⟨h, this⟩
      · exact h
  refine this _ 0 (Nat.zero_le _) fun q hq => ?_
  have h1 := (List.mem_zipIdx hq).2.1
  have := i.info
  simp only [S.last]; omega

/-- The section `i` is over, and only its answer waits. -/
structure Waits (s : S R D X V L O) (c : Nat) (i : Id) : Prop where
  closing : s.closing = none
  batch : s.batch = none
  queue : ∃ y w, s.conns[c]? = some y ∧ y.queue = [w] ∧ w.id = i ∧ w.gen = s.gen ∧ w.k ≤ s.last ∧ w.free = false

/-- Where connection `c` may run: nobody is in the middle of a commit, and the journal process has nothing to do. -/
structure Quiet (s : S R D X V L O) (c : Nat) (x : CConn R D X V L O) : Prop where
  closing : s.closing = none
  batch : s.batch = none
  conn : s.conns[c]? = some x
  queue : x.queue = []

theorem at_set {l : List α} {c : Nat} {x y : α} (h : l[c]? = some x) : (l.set c y)[c]? = some y := by
  have : c < l.length := by grind
  rw [List.getElem?_set]; simp [this]

theorem after_queue {x : CConn R D X V L O} (hq : x.queue = []) (w : Wait O) (r : R) (sec : Nat) (b : Bool) (n : Option L) :
    (x.after good w r sec b n).queue = [{ w with more := n.isSome }] := by simp [CConn.after, hq]

theorem placed_waits {s : S R D X V L O} {x y : CConn R D X V L O} {u : Run R L} {b t late a} (hc : s.closing = none) (hb : s.batch = none) (hx : s.conns[c]? = some y) (hq : x.queue = []) :
    Waits (s.placed good b c x u s.last t late a) c (c, x.req, u.sec) :=
  ⟨hc, hb, _, _, at_set hx, after_queue hq _ _ _ _ _, rfl, rfl, by simp only [S.placed, S.last, length_modifyAt, S.setConn]; exact Nat.le_refl _, rfl⟩

/-- A commit of a run on the newest version, with the clock of now, succeeds. -/
theorem commit_succeeds (hp : Honest p) (hw : ∀ t ∈ todo, t.1 < workers) {s : S R D X V L O} (h : Reach p good d₀ workers todo s) {x : CConn R D X V L O} {u known}
    (hx : s.conns[c]? = some x) (hb : s.batch = none) (hq : x.queue = []) (hph : x.phase = .commits u s.last known s.now s.gaveMax) (hu : u.gen = s.gen) (hr : s.right = none ∨ s.right = some c) :
    ∃ s', step p good s (.publish c false) = some s' ∧ Waits s' c (c, x.req, u.sec) := by
  obtain ⟨i, a⟩ := reach_ok hp hw h
  have hg := List.getElem?_eq_getElem (l := s.segs) (i := s.last) (by have := i.batch.ne; simp only [S.last]; omega)
  have o : ∀ ex b, (S.opens { s with excused := ex } b).closing = none ∧ (S.opens { s with excused := ex } b).batch = none ∧ (S.opens { s with excused := ex } b).conns = s.conns ∧
      (S.opens { s with excused := ex } b).segs = s.segs ∧ (S.opens { s with excused := ex } b).gen = s.gen := by intro ex b; cases b <;> exact ⟨rfl, hb, rfl, rfl, rfl⟩
  have fits : max (s.time s.last) s.gaveMax / (only p u.r u.l known s.now).clock ≤ s.now / (only p u.r u.l known s.now).clock :=
    Nat.div_le_div_right (by have := i.gave; have := i.time_now a; omega)
  have h1 : ((only p u.r u.l known s.now).looked.any fun x => decide (s.last < s.stamp x)) = false := by
    simp only [List.any_eq_false, decide_eq_true_eq, Nat.not_lt]; exact fun y _ => stamp_le i y
  have h2 : (!(s.right == some c) && (only p u.r u.l known s.now).writes.any fun x => s.reserved.contains x.1) = false := by
    rcases hr with hr | hr
    · simp [unreserved hp hw h hr]
    · simp [hr]
  have last : ∀ ex b, (S.opens { s with excused := ex } b).segs.length - 1 = s.segs.length - 1 := fun ex b => by rw [(o ex b).2.2.2.1]
  simp only [step, Option.bind_eq_bind, hx, Option.bind_some, hph, hg, hu, bne_self_eq_false, Bool.and_false, Bool.false_or, h1, Bool.and_true, h2, fits, decide_true,
    Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false, ite_true]
  split
  · refine ⟨_, rfl, (o _ _).1, (o _ _).2.1, _, _, at_set (by rw [(o _ _).2.2.1]; exact hx), after_queue hq _ _ _ _ _, rfl, ((o _ _).2.2.2.2).symm ▸ rfl, ?_, rfl⟩
    simp only [S.placed, S.last, length_modifyAt, S.setConn, last]; exact Nat.le_refl _
  · refine ⟨_, rfl, (o _ _).1, (o _ _).2.1, _, _, at_set (by rw [(o _ _).2.2.1]; exact hx), after_queue hq _ _ _ _ _, rfl, ((o _ _).2.2.2.2).symm ▸ rfl, ?_, rfl⟩
    simp only [S.last, List.length_append, List.length_singleton]; have := i.batch.ne; omega

/-- A run on the newest version that has read the clock of now comes to its end, or begins once more because it was a reading run and wants to change something (2). -/
theorem run_over (hp : Honest p) (hw : ∀ t ∈ todo, t.1 < workers) {s : S R D X V L O} (h : Reach p good d₀ workers todo s) {x : CConn R D X V L O} {u chg d}
    (q : Quiet s c x) (hph : x.phase = .runs u s.last d [] chg (some s.now)) (hu : u.gen = s.gen) (hr : s.right = none) (hd : s.last ≤ s.dur) :
    ∃ s', Alone p c way s s' ∧ (Waits s' c (c, x.req, u.sec) ∨
      (u.sec = 0 ∧ chg = false ∧ Quiet s' c { x with phase := .ready u.r u.l 0 true } ∧ s'.right = none ∧ s'.last ≤ s'.dur)) := by
  obtain ⟨i, a⟩ := reach_ok hp hw h
  have hl : s.lost s.last u.gen = false := by simp [S.lost, hu]
  have hc : (CAct.over c).alone c way = true := by simp [CAct.alone]
  have time : ∀ g, s.time s.last / g ≤ s.now / g := fun g => Nat.div_le_div_right (i.time_now a)
  by_cases hw' : (p.run u.r u.l (on [] (Tables.get d)) s.now).writes = []
  · by_cases hk : (p.run u.r u.l (on [] (Tables.get d)) s.now).clock = 0
    · have h1 : step p good s (.over c) = some (s.placed good (p.reads u.r) c x u s.last (s.point s.last u.before) none (p.run u.r u.l (on [] (Tables.get d)) s.now)) := by
        simp only [step, Option.bind_eq_bind, q.conn, Option.bind_some, hph, Option.getD_some, hk, hw', hl, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ite_false, List.isEmpty_nil,
          Bool.not_true]
      exact ⟨_, .one (.over c) hc h1, .inl (placed_waits q.closing q.batch q.conn q.queue)⟩
    · let b := p.run u.r u.l (on [] (Tables.get d)) s.now
      let s₁ : S R D X V L O := { s.setConn c { x with phase := .asks u s.last (seen [] (Tables.get d) b.looked) s.now } with gave := s.gave.modify x.worker (max (block b.clock s.now)) }
      have h1 : step p good s (.over c) = some s₁ := by
        simp only [step, Option.bind_eq_bind, q.conn, Option.bind_some, hph, Option.getD_some, hw', hl, bne_iff_ne, ne_eq, hk, not_false_eq_true, ite_true, Option.isNone_some, Bool.and_false,
          Bool.false_eq_true, ite_false, List.isEmpty_nil, Bool.not_true, s₁, b]
      let y : CConn R D X V L O := { x with phase := .asks u s.last (seen [] (Tables.get d) b.looked) s.now }
      let b' := only p u.r u.l (seen [] (Tables.get d) b.looked) s.now
      have hl' : s₁.lost s.last u.gen = false := hl
      have h2 : step p good s₁ (.place c false) = some (s₁.placed good (p.reads u.r) c y u s₁.last (max (block b'.clock s.now) (s₁.point s.last u.before)) none b') := by
        have hx : s₁.conns[c]? = some y := at_set q.conn
        have hc₁ : s₁.closing = none := q.closing
        have ht : (s.last = s₁.last ∨ (!true) = true ∨ block b'.clock s.now ≤ s₁.time (s.last + 1)) ∧ ((!true) = true ∨ s₁.time s.last / b'.clock ≤ s.now / b'.clock) := ⟨.inl rfl, .inr (time _)⟩
        simp only [step, Option.bind_eq_bind, hx, Option.bind_some, y, hl', hc₁, Bool.false_eq_true, ite_false, Option.isSome_none, Bool.and_false, ite_true]
        exact ite_eq_left ht
      exact ⟨_, (Alone.one (.over c) hc h1).trans (.one (.place c false) (by simp [CAct.alone]) h2), .inl (placed_waits (x := y) q.closing q.batch (at_set q.conn) q.queue)⟩
  · have hw'' : (p.run u.r u.l (on [] (Tables.get d)) s.now).writes.isEmpty = false := by simpa using hw'
    by_cases hs : chg = false ∧ u.sec = 0
    · have h1 : step p good s (.over c) = some (s.setConn c { x with phase := .ready u.r u.l 0 true }) := by
        simp only [step, Option.bind_eq_bind, q.conn, Option.bind_some, hph, Option.getD_some, Option.isNone_some, Bool.and_false, hw'', hs.1, hs.2, Bool.not_false, ite_true, decide_true, Bool.and_true,
          Bool.false_eq_true, ite_false]
      exact ⟨_, .one (.over c) hc h1, .inr ⟨hs.2, hs.1, ⟨q.closing, q.batch, at_set q.conn, q.queue⟩, hr, hd⟩⟩
    · let b := p.run u.r u.l (on [] (Tables.get d)) s.now
      let s₁ : S R D X V L O := { s.setConn c { x with phase := .commits u s.last (seen [] (Tables.get d) b.looked) s.now s.gaveMax } with closing := some c }
      have hs' : (!chg && decide (u.sec = 0)) = false := by cases chg <;> simp_all
      have h1 : step p good s (.over c) = some s₁ := by
        simp only [step, Option.bind_eq_bind, q.conn, Option.bind_some, hph, Option.getD_some, Option.isNone_some, Bool.and_false, hw'', hs', q.closing, Bool.not_false, ite_true,
          Bool.false_eq_true, ite_false, Option.isSome_none, s₁, b]
      obtain ⟨s', h2, h3⟩ := commit_succeeds (c := c) (u := u) hp hw (.step _ h h1) (at_set q.conn) q.batch q.queue rfl hu (.inl hr)
      exact ⟨s', (Alone.one (.over c) hc h1).trans (.one _ (by simp [CAct.alone]) h2), .inl h3⟩

/-- The same from the beginning of the section. -/
theorem ready_over (hp : Honest p) (hw : ∀ t ∈ todo, t.1 < workers) {s : S R D X V L O} (h : Reach p good d₀ workers todo s) {x : CConn R D X V L O} {r l sec chg}
    (q : Quiet s c x) (hph : x.phase = .ready r l sec chg) (hs : 0 < sec → p.reads r = true) (hr : s.right = none) (hd : s.last ≤ s.dur) :
    ∃ s', Alone p c way s s' ∧ (Waits s' c (c, x.req, sec) ∨
      (sec = 0 ∧ chg = false ∧ Quiet s' c { x with phase := .ready r l 0 true } ∧ s'.right = none ∧ s'.last ≤ s'.dur)) := by
  have i := (reach_ok hp hw h).1
  obtain ⟨g, hg⟩ : ∃ g, s.segs[s.last]? = some g := ⟨_, List.getElem?_eq_getElem (by have := i.batch.ne; simp only [S.last]; omega)⟩
  let u : Run R L := ⟨r, l, sec, s.last, s.gen, s.delivered.map (·.1) ++ x.queue.map (·.id), s.now⟩
  let s₁ : S R D X V L O := s.setConn c { x with phase := .runs u s.last g.d [] chg none }
  let s₂ : S R D X V L O := s₁.setConn c { x with phase := .runs u s.last g.d [] chg (some s.now) }
  have h1 : step p good s (.begin c) = some s₁ := by
    have h2 : (decide (sec > 0) && (!x.queue.isEmpty && true || !p.reads r && true)) = false := by
      rw [q.queue]
      cases hr' : p.reads r <;> simp_all
    have h3 : (if chg = true then s.last else max s.dur 0) = s.last := by have := i.batch.dur; split <;> omega
    simp only [step, Option.bind_eq_bind, q.conn, Option.bind_some, hph]
    rw [h2]
    simp only [q.queue, List.any_nil, Bool.false_eq_true, ite_false, List.foldl_nil, ite_true, h3, hg, Option.bind_some, s₁, u]
  have h2 : step p good s₁ (.clock c) = some s₂ := by
    simp only [step, Option.bind_eq_bind, s₁, S.setConn, at_set q.conn, Option.bind_some, s₂]
  have hx₂ : s₂.conns[c]? = some { x with phase := .runs u s.last g.d [] chg (some s.now) } := at_set (at_set q.conn)
  obtain ⟨s', h3, h4⟩ := run_over (c := c) (way := way) (s := s₂) hp hw (.step _ (.step _ h h1) h2) ⟨q.closing, q.batch, hx₂, q.queue⟩ rfl rfl hr hd
  exact ⟨s', ((Alone.one (.begin c) (by simp [CAct.alone]) h1).trans (.one (.clock c) (by simp [CAct.alone]) h2)).trans h3, h4⟩

/-! ## With the right of way -/

/-- `reserve`: what a run knows that reserves the first thing which it looks at and does not know yet, until there is none. `f`: the tables. -/
def grow (p : CProg R X V L O) (r : R) (l : L) (f : X → V) (t : Nat) (k : List (X × V)) : List (X × V) :=
  match (only p r l k t).looked.find? fun x => !k.any (·.1 == x) with
  | some y => k ++ [(y, f y)]
  | none => k

def grown (p : CProg R X V L O) (r : R) (l : L) (f : X → V) (t : Nat) : Nat → List (X × V)
  | 0 => []
  | n + 1 => grow p r l f t (grown p r l f t n)

/-- This comes to an end: a run that never stopped to look at new things would, on the tables made of all that it ever reserved, look at infinitely many. -/
theorem grown_ends (hp : Honest p) (r : R) (l : L) (f : X → V) (t : Nat) :
    ∃ n, ∀ y ∈ (only p r l (grown p r l f t n) t).looked, (grown p r l f t n).any (·.1 == y) = true := by
  classical
  refine Classical.byContradiction fun hn => ?_
  let k := grown p r l f t
  have new : ∀ n, ∃ y, y ∈ (only p r l (k n) t).looked ∧ (k n).any (·.1 == y) = false ∧ k (n + 1) = k n ++ [(y, f y)] := by
    intro n
    cases hf : (only p r l (k n) t).looked.find? fun x => !(k n).any (·.1 == x) with
    | none =>
      refine absurd ⟨n, fun y hy => ?_⟩ hn
      simpa using List.find?_eq_none.mp hf y hy
    | some y =>
      refine ⟨y, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf, ?_⟩
      show grow p r l f t (k n) = _
      simp only [grow, hf]
  have mono : ∀ n m x, (k n).any (·.1 == x) = true → (k (n + m)).any (·.1 == x) = true := by
    intro n m x h
    induction m with
    | zero => exact h
    | succ m ih => obtain ⟨y, _, _, h1⟩ := new (n + m); rw [← Nat.add_assoc, h1, List.any_append, ih]; rfl
  have vals : ∀ n, ∀ q ∈ k n, q.2 = f q.1 := by
    intro n
    induction n with
    | zero => intro q hq; cases hq
    | succ n ih =>
      obtain ⟨y, _, _, h1⟩ := new n
      intro q hq
      rw [h1, List.mem_append, List.mem_singleton] at hq
      rcases hq with hq | rfl
      · exact ih q hq
      · rfl
  let K : X → Prop := fun x => ∃ n, (k n).any (·.1 == x) = true
  let h : X → V := fun x => if K x then f x else default
  have all : ∀ L : List X, ∃ N, ∀ x ∈ L, K x → (k N).any (·.1 == x) = true := by
    intro L
    induction L with
    | nil => exact ⟨0, by simp⟩
    | cons a L ih =>
      obtain ⟨N, hN⟩ := ih
      by_cases ha : K a
      · obtain ⟨n, h1⟩ := ha
        refine ⟨N + n, fun x hx hk => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · rw [Nat.add_comm]; exact mono n N _ h1
        · exact mono N n _ (hN x hx hk)
      · refine ⟨N, fun x hx hk => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact absurd hk ha
        · exact hN x hx hk
  obtain ⟨N, hN⟩ := all (p.run r l h t).looked
  have same : only p r l (k N) t = p.run r l h t := by
    refine hp.notes r l h _ t fun x hx => ?_
    by_cases hk : K x
    · simp only [on, h, hk, ite_true]
      split
      · rename_i q hq
        have h2 : (q.1 == x) = true := List.find?_some (p := fun q : X × V => q.1 == x) hq
        rw [vals N q (List.mem_of_find?_eq_some hq), eq_of_beq h2]
      · rename_i hq
        obtain ⟨q, h1, h2⟩ := List.any_eq_true.mp (hN x hx hk)
        exact absurd h2 (List.find?_eq_none.mp hq q h1)
    · have : (k N).find? (·.1 == x) = none := List.find?_eq_none.mpr fun q h1 h2 => hk ⟨N, List.any_eq_true.mpr ⟨q, h1, h2⟩⟩
      simp only [on, h, hk, ite_false, this]
  obtain ⟨y, h1, h2, h3⟩ := new N
  rw [same] at h1
  have := hN y h1 ⟨N + 1, by rw [h3]; simp⟩
  rw [h2] at this; cases this

/-- It reserves one thing after the other. -/
theorem reserves {s : S R D X V L O} {x : CConn R D X V L O} {u : Run R L} {g : Seg R D L O} {t : Nat} (hx : s.conns[c]? = some x) (hc : s.closing = none) (hg : s.segs[s.last]? = some g)
    (hu : u.gen = s.gen) (n : Nat) : ∃ res, Alone p c true { s.setConn c { x with phase := .way u [] (some t) } with right := some c }
      { s.setConn c { x with phase := .way u (grown p u.r u.l (Tables.get g.d) t n) (some t) } with right := some c, reserved := res } := by
  induction n with
  | zero => exact ⟨s.reserved, .refl⟩
  | succ n ih =>
    obtain ⟨res, h1⟩ := ih
    cases hf : (only p u.r u.l (grown p u.r u.l (Tables.get g.d) t n) t).looked.find? fun x => !(grown p u.r u.l (Tables.get g.d) t n).any (·.1 == x) with
    | none =>
      have : grown p u.r u.l (Tables.get g.d) t (n + 1) = grown p u.r u.l (Tables.get g.d) t n := by simp only [grown, grow]; rw [hf]
      rw [this]; exact ⟨res, h1⟩
    | some y =>
      have h2 : grown p u.r u.l (Tables.get g.d) t (n + 1) = grown p u.r u.l (Tables.get g.d) t n ++ [(y, Tables.get g.d y)] := by simp only [grown, grow]; rw [hf]
      let s₁ : S R D X V L O := { s.setConn c { x with phase := .way u (grown p u.r u.l (Tables.get g.d) t n) (some t) } with right := some c, reserved := res }
      have hx₁ : s₁.conns[c]? = some { x with phase := .way u (grown p u.r u.l (Tables.get g.d) t n) (some t) } := at_set hx
      have hc₁ : s₁.closing = none := hc
      have hu₁ : (u.gen != s₁.gen) = false := by show (u.gen != s.gen) = false; simp [hu]
      have hg₁ : s₁.segs[s₁.last]? = some g := hg
      refine ⟨y :: res, h1.trans (.one (.reserve c) (by simp [CAct.alone]) ?_)⟩
      show step p good s₁ _ = _
      simp only [step, Option.bind_eq_bind, hx₁, Option.bind_some, hc₁, Option.isSome_none, Bool.false_eq_true, ite_false, hu₁, Option.getD_some, hf, ite_true, hg₁]
      simp only [s₁, S.setConn, List.set_set, h2]

/-- A section with the right of way comes to its end. -/
theorem way_over (hp : Honest p) (hw : ∀ t ∈ todo, t.1 < workers) {s : S R D X V L O} (h : Reach p good d₀ workers todo s) {x : CConn R D X V L O} {r l sec chg}
    (q : Quiet s c x) (hph : x.phase = .ready r l sec chg) (hr : s.right = none) : ∃ s', Alone p c true s s' ∧ Waits s' c (c, x.req, sec) := by
  have i := (reach_ok hp hw h).1
  obtain ⟨g, hg⟩ : ∃ g, s.segs[s.last]? = some g := ⟨_, List.getElem?_eq_getElem (by have := i.batch.ne; simp only [S.last]; omega)⟩
  let u : Run R L := ⟨r, l, sec, if sec = 0 then s.last else s.dur, s.gen, s.delivered.map (·.1) ++ x.queue.map (·.id), s.now⟩
  let s₁ : S R D X V L O := { s.setConn c { x with phase := .way u [] none } with right := some c }
  have h1 : step p good s (.right c) = some s₁ := by
    simp only [step, Option.bind_eq_bind, q.conn, Option.bind_some, hph, hr, q.queue]
    simp [s₁, u, q.queue]
  have h2 : step p good s₁ (.clock c) = some { s.setConn c { x with phase := .way u [] (some s.now) } with right := some c } := by
    have hx : s₁.conns[c]? = some { x with phase := .way u [] none } := at_set q.conn
    simp only [step, Option.bind_eq_bind, hx, Option.bind_some]
    simp only [s₁, S.setConn, List.set_set]
  obtain ⟨n, hn⟩ := grown_ends hp r l (Tables.get g.d) s.now
  obtain ⟨res, h3⟩ := reserves (p := p) (u := u) (t := s.now) q.conn q.closing hg rfl n
  have a := ((Alone.one (way := true) (.right c) (by simp [CAct.alone]) h1).trans (.one (.clock c) (by simp [CAct.alone]) h2)).trans h3
  let k := grown p r l (Tables.get g.d) s.now n
  let s₂ : S R D X V L O := { s.setConn c { x with phase := .way u k (some s.now) } with right := some c, reserved := res }
  let s₃ : S R D X V L O := { s₂.setConn c { x with phase := .commits u s₂.last k s₂.now s₂.gaveMax } with closing := some c }
  have h4 : step p good s₂ (.over c) = some s₃ := by
    have hx : s₂.conns[c]? = some { x with phase := .way u k (some s.now) } := at_set q.conn
    have hc : s₂.closing = none := q.closing
    have hl : ((only p r l k s.now).looked.any fun x => !k.any (·.1 == x)) = false := by
      rw [List.any_eq_false]; intro y hy; simpa using hn y hy
    simp only [step, Option.bind_eq_bind, hx, Option.bind_some, Option.getD_some, Option.isNone_some, Bool.and_false, Bool.false_eq_true, ite_false, hc, Option.isSome_none, u]
    rw [hl]
    simp only [Bool.false_eq_true, ite_false, s₃, u]; rfl
  obtain ⟨s', h5, h6⟩ := commit_succeeds (c := c) (u := u) hp hw (.step _ (a.steps.reach h) h4) (at_set (at_set q.conn)) q.batch q.queue rfl rfl (.inr rfl)
  exact ⟨s', (a.trans (.one (.over c) (by simp [CAct.alone]) h4)).trans (.one _ (by simp [CAct.alone]) h5), h6⟩

/-! ## To the end -/

/-- The journal process finishes what it has begun, and stores all that is there. -/
theorem comes_to_rest {s : S R D X V L O} (hc : s.closing = none) (ht : Stages s) :
    ∃ s', Alone p c way s s' ∧ s'.conns = s.conns ∧ s'.closing = none ∧ s'.right = s.right ∧ s'.batch = none ∧ s'.last ≤ s'.dur ∧ (s.batch = none → s'.gen = s.gen ∧ s'.last = s.last ∧ s'.delivered = s.delivered) := by
  have rest : ∀ s : S R D X V L O, s.closing = none → s.batch = none → ∃ s', Alone p c way s s' ∧ s'.conns = s.conns ∧ s'.closing = none ∧ s'.right = s.right ∧ s'.batch = none ∧ s'.last ≤ s'.dur ∧
      s'.gen = s.gen ∧ s'.last = s.last ∧ s'.delivered = s.delivered := by
    intro s hc hb
    by_cases hd : s.dur < s.last
    · refine ⟨{ s with batch := none, synced := s.last, dur := s.last }, ?_, rfl, hc, rfl, rfl, Nat.le_refl _, rfl, rfl, rfl⟩
      let a : S R D X V L O := { s with batch := some (s.last, .sealed) }
      let b : S R D X V L O := { s with batch := some (s.last, .written) }
      exact ((Alone.one (s' := a) .seal rfl (by simp [Commit.step, hb, hd, a])).trans (.one (s' := b) .write rfl rfl)).trans (.one .fsyncOk rfl rfl)
    · exact ⟨s, .refl, rfl, hc, rfl, hb, by omega, rfl, rfl, rfl⟩
  cases hb : s.batch with
  | none => obtain ⟨s', h1, h2, h3, h4, h5, h6, h7⟩ := rest s hc hb; exact ⟨s', h1, h2, h3, h4, h5, h6, fun _ => h7⟩
  | some b =>
    obtain ⟨k, st⟩ := b
    have next : ∀ s₁ : S R D X V L O, Alone p c way s s₁ → s₁.conns = s.conns → s₁.closing = none → s₁.right = s.right → s₁.batch = none →
        ∃ s', Alone p c way s s' ∧ s'.conns = s.conns ∧ s'.closing = none ∧ s'.right = s.right ∧ s'.batch = none ∧ s'.last ≤ s'.dur ∧
          (some (k, st) = (none : Option (Nat × Stage)) → s'.gen = s.gen ∧ s'.last = s.last ∧ s'.delivered = s.delivered) := by
      intro s₁ a h1 h2 h3 h4
      obtain ⟨s', h5, h6, h7, h8, h9, h10, _⟩ := rest s₁ h2 h4
      exact ⟨s', a.trans h5, h6.trans h1, h7, h8.trans h3, h9, h10, fun h => by cases h⟩
    cases st with
    | synced | half => have := ht k _ hb; simp at this
    | written => exact next { s with batch := none, synced := k, dur := k } (.one .fsyncOk rfl (by simp only [Commit.step, hb])) rfl hc rfl rfl
    | sealed =>
      let s₁ : S R D X V L O := { s with batch := some (k, .written) }
      exact next { s with batch := none, synced := k, dur := k } ((Alone.one (s' := s₁) .write rfl (by simp only [Commit.step, hb, s₁])).trans (.one .fsyncOk rfl rfl)) rfl hc rfl rfl
    | failed =>
      exact next { s with segs := s.segs.take (s.dur + 1), info := s.info.take (s.dur + 1), gen := s.gen + 1, ends := s.ends ++ [s.dur], batch := none }
        (.one .back rfl (by simp [Commit.step, hb, hc])) rfl hc rfl rfl

/-- **Who is not disturbed gets an answer.** In every state that can be reached, also right after a failed fsync, a section that is to begin (or to begin again) comes to its end and its
answer leaves, with nothing but its own steps and those of the journal process: no 500, no second attempt but the one of a reading run that wants to change something (2), and
the right of way only for a section after a wait whose route may change something. Assumed: nobody else is in the middle of a commit or has the right of way, and the answers before it have
left (`commit_leaves`). -/
theorem alone_answers (hp : Honest p) (hw : ∀ t ∈ todo, t.1 < workers) {s : S R D X V L O} (h : Reach p good d₀ workers todo s) {x : CConn R D X V L O} {r l sec chg}
    (hx : s.conns[c]? = some x) (hph : x.phase = .ready r l sec chg) (hq : x.queue = []) (hc : s.closing = none) (hr : s.right = none) :
    ∃ s', Alone p c (decide (0 < sec) && !p.reads r) s s' ∧ (c, x.req, sec) ∈ s'.delivered.map (·.1) := by
  -- when it waits, it leaves
  have leaves : ∀ (way : Bool) (s : S R D X V L O), Reach p good d₀ workers todo s → ∀ i, Waits s c i → ∃ s', Alone p c way s s' ∧ i ∈ s'.delivered.map (·.1) := by
    intro way s h i q
    obtain ⟨y, w, h1, h2, h3, h4, h5, h6⟩ := q.queue
    obtain ⟨s', a, h7, _, _, _, h8, h9⟩ := comes_to_rest (p := p) (c := c) (way := way) q.closing (holder hp hw h).2
    obtain ⟨h9, h10, h11⟩ := h9 q.batch
    have hv : s'.verdict w = .yes := by simp only [S.verdict, h6, Bool.false_eq_true, ite_false, h4, h9, ite_true]; rw [ite_eq_left]; omega
    refine ⟨_, a.trans (.one (.leave c) (by simp [CAct.alone]) (by simp only [Commit.step, h7, h1, Option.bind_eq_bind, Option.bind_some, h2, hv]; rfl)), ?_⟩
    simp [h3]
  obtain ⟨s₁, a₁, h1, h2, h3, h4, h5, _⟩ := comes_to_rest (p := p) (c := c) (way := decide (0 < sec) && !p.reads r) hc (holder hp hw h).2
  have r₁ := a₁.steps.reach h
  have q : Quiet s₁ c x := ⟨h2, h4, h1 ▸ hx, hq⟩
  cases hway : decide (0 < sec) && !p.reads r with
  | true =>
    rw [hway] at a₁
    obtain ⟨s₂, a₂, h6⟩ := way_over hp hw r₁ q hph (h3.trans hr)
    obtain ⟨s₃, a₃, h7⟩ := leaves true s₂ (a₂.steps.reach r₁) _ h6
    exact ⟨s₃, (a₁.trans a₂).trans a₃, h7⟩
  | false =>
    rw [hway] at a₁
    have hs : 0 < sec → p.reads r = true := by intro h0; simpa [h0] using hway
    obtain ⟨s₂, a₂, h6⟩ := ready_over (way := false) hp hw r₁ q hph hs (h3.trans hr) h5
    have r₂ := a₂.steps.reach r₁
    rcases h6 with h6 | ⟨rfl, _, h6, h7, h8⟩
    · obtain ⟨s₃, a₃, h7⟩ := leaves false s₂ r₂ _ h6
      exact ⟨s₃, (a₁.trans a₂).trans a₃, h7⟩
    · obtain ⟨s₃, a₃, h9⟩ := ready_over (way := false) hp hw r₂ h6 rfl (by simp) h7 h8
      have h9 := h9.resolve_right (by simp)
      obtain ⟨s₄, a₄, h10⟩ := leaves false s₃ (a₃.steps.reach r₂) _ h9
      exact ⟨s₄, ((a₁.trans a₂).trans a₃).trans a₄, h10⟩

/-! ## Without a failed fsync there is no 500 -/

/-- As `Reach`, but no fsync has failed so far that the service had to step back. Workers may die, and the service may be killed. -/
inductive Healthy (p : CProg R X V L O) (d₀ : D) (workers : Nat) (todo : List (Nat × List R)) : S R D X V L O → Prop
  | init : Healthy p d₀ workers todo (Commit.init d₀ workers todo)
  | step {s s'} (a : CAct) (ha : a ≠ .back) : Healthy p d₀ workers todo s → step p good s a = some s' → Healthy p d₀ workers todo s'

theorem Healthy.reach {s : S R D X V L O} (h : Healthy p d₀ workers todo s) : Reach p good d₀ workers todo s := by
  induction h with
  | init => exact .init
  | step a _ _ hs ih => exact .step a ih hs

structure Well (s : S R D X V L O) : Prop where
  gen : s.gen = 0
  refused : s.refused = []
  conns : ∀ (c : Nat) x, s.conns[c]? = some x → (∀ u, x.phase ≠ .fails u) ∧ ∀ u v known clk gave, x.phase = .commits u v known clk gave → s.right ≠ some c → u.sec = 0

theorem Moved.well (hr : ∀ r l f t, p.reads r = true → (p.run r l f t).writes = []) {s s' : S R D X V L O} (i : Ok p s) (a : Inv p.toProg d₀ (todo.map (·.2)) (s.abs p)) (w : Well s)
    (m : Moved p True False s s') : Well s' := by
  have put : ∀ {s' : S R D X V L O} {c : Nat} {y : CConn R D X V L O}, s'.gen = s.gen → s'.refused = s.refused → s'.conns = s.conns.set c y →
      (∀ c', c' ≠ c → s'.right ≠ some c' → s.right ≠ some c') → (∀ u, y.phase ≠ .fails u) → (∀ u v known clk gave, y.phase = .commits u v known clk gave → s'.right ≠ some c → u.sec = 0) → Well s' := by
    intro s' c y h1 h2 h3 h4 h5 h6
    refine ⟨h1.trans w.gen, h2.trans w.refused, fun c' z hz => ?_⟩
    rw [h3] at hz
    by_cases hc : c = c'
    · subst hc
      have : c < s.conns.length := by grind
      rw [List.getElem?_set] at hz; simp only [this, ite_true, Option.some.injEq] at hz; subst hz; exact ⟨h5, h6⟩
    · rw [List.getElem?_set_ne hc] at hz
      exact ⟨(w.conns c' z hz).1, fun u v known clk gave hp h => (w.conns c' z hz).2 u v known clk gave hp (h4 c' (Ne.symm hc) h)⟩
  have opens : ∀ ex c, (S.opens { s with excused := ex } (s.right == some c)).gen = s.gen ∧ (S.opens { s with excused := ex } (s.right == some c)).refused = s.refused ∧
      (S.opens { s with excused := ex } (s.right == some c)).conns = s.conns ∧ ∀ c', c' ≠ c → (S.opens { s with excused := ex } (s.right == some c)).right ≠ some c' → s.right ≠ some c' := by
    intro ex c
    cases hb : s.right == some c
    · exact ⟨rfl, rfl, rfl, fun _ _ h => h⟩
    · have := eq_of_beq hb
      refine ⟨rfl, rfl, rfl, fun c' h _ => ?_⟩
      rw [this]; simp [Ne.symm h]
  have gen : ∀ {c : Nat} {x : CConn R D X V L O} {u : Run R L}, s.conns[c]? = some x → RunOk p s u → u.gen = s.gen := by
    intro c x u _ h; have := h.gen; have := w.gen; omega
  have after : ∀ {x : CConn R D X V L O} {q r sec b n}, (∀ u, (x.after good q r sec b n).phase ≠ .fails u) ∧ ∀ u v known clk gave, (x.after good q r sec b n).phase ≠ .commits u v known clk gave := by
    intro x q r sec b n; cases n <;> simp [CConn.after]
  cases m
  case tick => exact ⟨w.gen, w.refused, w.conns⟩
  case batch => exact ⟨w.gen, w.refused, w.conns⟩
  case stored => exact ⟨w.gen, w.refused, w.conns⟩
  case back hl _ _ => exact hl.elim
  case restart =>
    refine ⟨rfl, w.refused, fun c y hy => ?_⟩
    obtain ⟨x, _, rfl⟩ : ∃ x, s.conns[c]? = some x ∧ { x with phase := .idle, queue := [] } = y := by simpa [S.restart] using hy
    simp
  case die wk cl ri re _ hc hr' =>
    refine ⟨w.gen, w.refused, fun c y hy => ?_⟩
    obtain ⟨x, hx, rfl⟩ : ∃ x, s.conns[c]? = some x ∧ (if x.worker == wk then { x with phase := .idle, queue := [] } else x) = y := by simpa using hy
    split
    · simp
    · rename_i hw
      refine ⟨(w.conns c x hx).1, fun u v known clk gave hp h => (w.conns c x hx).2 u v known clk gave hp fun h' => ?_⟩
      rcases hr' with ⟨⟨h1, _⟩, _⟩ | ⟨_, _, h1⟩
      · exact h (h1.trans h')
      · exact hw (by simpa using h1 c x h' hx)
  case giveUp c x u hx hp hn =>
    refine absurd (gen hx ?_) hn
    have := (i.conns c x hx).2
    rcases hp with ⟨v, d, known, chg, clk, hp⟩ | ⟨v, known, t, hp⟩ <;> rw [hp] at this <;> exact this.2.1
  case wayLost c x u known clk hx hp hc hn =>
    have := (i.conns c x hx).2
    rw [hp] at this
    exact absurd (gen hx this.2.1) hn
  case noCommit c x u v known clk gave b hx hp hb hn =>
    have := (i.conns c x hx).2
    rw [hp] at this
    obtain ⟨h1, h2⟩ := hn.resolve_left fun h => h (gen hx this.2.1)
    have := (w.conns c x hx).2 _ _ _ _ _ hp h1
    omega
  case refuse c x u hx hp hq => exact absurd hp ((w.conns c x hx).1 u)
  case lost c x q rest hx hq hv =>
    have h := ((a.told.conns c _ (at_ hx)).waits q (by show q ∈ x.queue; simp [hq])).2.gen
    have h : q.gen ≤ s.gen := h
    have : q.gen = s.gen := by have := w.gen; omega
    simp only [S.verdict, this, ite_true] at hv
    split at hv <;> first | cases hv | (split at hv <;> cases hv)
  case leave c x q rest hx hq hv => exact put rfl rfl rfl (fun _ _ h => h) (w.conns c x hx).1 (w.conns c x hx).2
  case anew hx hs hs' =>
    rcases hs' with ⟨rfl, _⟩ | ⟨_, _, _, _, _, _, rfl⟩ <;> exact put rfl rfl rfl (fun _ _ h => h) (by simp) (by simp)
  case toCommit c x u v d known chg clk b hx hp hc hs hb hk hw =>
    refine put rfl rfl rfl (fun _ _ h => h) (by simp) fun u' _ _ _ _ h _ => ?_
    cases h
    have := (i.conns c x hx).2
    rw [hp] at this
    refine Classical.byContradiction fun h0 => hw (hb ▸ hr _ _ _ _ (this.2.2.2.2.2.2 (Nat.pos_of_ne_zero h0)).1)
  case wayOver c x u known clk hx hp hc hl hk =>
    refine put rfl rfl rfl (fun _ _ h => h) (by simp) fun u' _ _ _ _ _ h => ?_
    have := (i.conns c x hx).2
    rw [hp] at this
    exact absurd this.1.1 h
  case right c x r l sec chg hx hp hr' hs hw => exact put rfl rfl rfl (fun c' _ _ => by simp [hr']) (by simp) (by simp)
  case readOver c x u v known clk gave g b T late ex hx hp hg hu hb h1 hT hl hw =>
    obtain ⟨h1, h2, h3, h4⟩ := opens ex c
    exact put h1 h2 (by simp only [S.placed, S.setConn, h3]; rfl) h4 after.1 fun _ _ _ _ _ h => absurd h (after.2 _ _ _ _ _)
  case publish c x u v known clk gave g b T late ex hx hp hg hu hb h1 hT hl hw =>
    obtain ⟨h1, h2, h3, h4⟩ := opens ex c
    exact put h1 h2 (by simp only [S.setConn, h3]; rfl) h4 after.1 fun _ _ _ _ _ h => absurd h (after.2 _ _ _ _ _)
  case free => exact put rfl rfl rfl (fun _ _ h => h) after.1 fun _ _ _ _ _ h => absurd h (after.2 _ _ _ _ _)
  case place => exact put rfl rfl rfl (fun _ _ h => h) after.1 fun _ _ _ _ _ h => absurd h (after.2 _ _ _ _ _)
  case placeLate => exact put rfl rfl rfl (fun _ _ h => h) after.1 fun _ _ _ _ _ h => absurd h (after.2 _ _ _ _ _)
  all_goals exact put rfl rfl rfl (fun _ _ h => h) (by simp) (by simp)

/-- **Without a failed fsync nobody gets a 500 from this machinery,** however many workers and requests there are, whoever dies, and however the service is killed: a run that finds what it
stands on changed begins again, or has the right of way. `hr`: the compiler marks no route as reading that changes something. (503 and limits of time are not in the model.) -/
theorem no_refusal (hp : Honest p) (hr : ∀ r l f t, p.reads r = true → (p.run r l f t).writes = []) (hw : ∀ t ∈ todo, t.1 < workers) {s : S R D X V L O} (h : Healthy p d₀ workers todo s) :
    s.refused = [] := by
  have : Well s := by
    induction h with
    | init =>
      refine ⟨rfl, rfl, fun c x hx => ?_⟩
      obtain ⟨t, _, rfl⟩ : ∃ t, todo[c]? = some t ∧ (⟨t.1, t.2, 0, .idle, []⟩ : CConn R D X V L O) = x := by simpa [Commit.init] using hx
      simp
    | step a ha h hs ih => obtain ⟨i, v⟩ := reach_ok hp hw h.reach; exact (moved p i.batch hs (fun _ => trivial) fun h => ha h).well hr i v ih
  exact this.refused

/-! ## No gap in the answers of a connection -/

/-- Request `q` of connection `c` has got its last answer: an output after which its route does not go on, or a 500. -/
def S.ended (p : CProg R X V L O) (s : S R D X V L O) (c q : Nat) : Prop :=
  ∃ n, (c, q, n) ∈ s.refused ∨ (c, q, n) ∈ s.delivered.map (·.1) ∧ ∃ e ∈ (s.abs p).order, e.id = (c, q, n) ∧ e.next = none

/-- Every request since `q₀` has ended, or its last answer waits, or it still runs. -/
def Unbroken (p : CProg R X V L O) (c q₀ : Nat) (s : S R D X V L O) : Prop :=
  ∀ x, s.conns[c]? = some x → ∀ q, q₀ < q → q ≤ x.req → s.ended p c q ∨ (∃ w ∈ x.queue, w.id.2.1 = q ∧ w.more = false) ∨ (q = x.req ∧ x.phase ≠ .idle)

theorem Moved.unbroken {s s' : S R D X V L O} {q₀ : Nat} (a : Inv p.toProg d₀ (todo.map (·.2)) (s.abs p)) (keep : ∀ q, s.ended p c q → s'.ended p c q) (u : Unbroken p c q₀ s)
    (m : Moved p False True s s') : Unbroken p c q₀ s' := by
  have put : ∀ {s' : S R D X V L O} {k : Nat} {x y : CConn R D X V L O}, (∀ q, s.ended p c q → s'.ended p c q) → s.conns[k]? = some x → s'.conns = s.conns.set k y →
      (k = c → ∀ q, q₀ < q → q ≤ y.req → s'.ended p c q ∨ (∃ w ∈ y.queue, w.id.2.1 = q ∧ w.more = false) ∨ (q = y.req ∧ y.phase ≠ .idle)) → Unbroken p c q₀ s' := by
    intro s' k x y keep hx hs hy z hz
    rw [hs] at hz
    by_cases hc : k = c
    · subst hc
      have : k < s.conns.length := by grind
      rw [List.getElem?_set] at hz; simp only [this, ite_true, Option.some.injEq] at hz; subst hz; exact hy rfl
    · rw [List.getElem?_set_ne hc] at hz
      exact fun q h1 h2 => (u z hz q h1 h2).imp_left (keep q)
  -- a step of a route that is not its last one
  have runs : ∀ {s' : S R D X V L O} {k : Nat} {x y : CConn R D X V L O}, (∀ q, s.ended p c q → s'.ended p c q) → s.conns[k]? = some x → s'.conns = s.conns.set k y → y.req = x.req → y.queue = x.queue →
      y.phase ≠ .idle → Unbroken p c q₀ s' := by
    intro s' k x y keep hx hs h1 h2 h3
    refine put keep hx hs fun hc q h4 h5 => ?_
    subst hc
    rw [h1] at h5
    rcases u x hx q h4 h5 with h | h | h
    · exact .inl (keep q h)
    · rw [h2]; exact .inr (.inl h)
    · exact .inr (.inr ⟨by rw [h1]; exact h.1, h3⟩)
  -- a section is over
  have over : ∀ {s' : S R D X V L O} {k : Nat} {x : CConn R D X V L O} {o f v g m r sec b n}, (∀ q, s.ended p c q → s'.ended p c q) → s.conns[k]? = some x →
      s'.conns = s.conns.set k (x.after good ⟨(k, x.req, sec), o, f, v, g, m⟩ r sec b n) → Unbroken p c q₀ s' := by
    intro s' k x o f v g m r sec b n keep hx hs
    refine put keep hx hs fun hc q h4 h5 => ?_
    subst hc
    rw [after_good] at h5 ⊢
    rcases u x hx q h4 h5 with h | ⟨w, h, h'⟩ | ⟨rfl, h⟩
    · exact .inl (keep q h)
    · exact .inr (.inl ⟨w, by simp [h], h'⟩)
    · cases n with
      | none => exact .inr (.inl ⟨⟨(k, x.req, sec), o, f, v, g, false⟩, by simp, rfl, rfl⟩)
      | some l => exact .inr (.inr ⟨rfl, by simp⟩)
  have opens : ∀ ex b, (S.opens { s with excused := ex } b).conns = s.conns := by intro ex b; cases b <;> rfl
  cases m
  case tick => exact fun x hx q h1 h2 => (u x hx q h1 h2).imp_left (keep q)
  case batch => exact fun x hx q h1 h2 => (u x hx q h1 h2).imp_left (keep q)
  case stored => exact fun x hx q h1 h2 => (u x hx q h1 h2).imp_left (keep q)
  case back => exact fun x hx q h1 h2 => (u x hx q h1 h2).imp_left (keep q)
  case die hh _ _ => exact hh.elim
  case restart hh _ => exact hh.elim
  case start k x r rest hx hp ht =>
    refine put keep hx rfl fun hc q h1 h2 => ?_
    subst hc
    by_cases hq : q = x.req + 1
    · exact .inr (.inr ⟨hq, by simp⟩)
    · rcases u x hx q h1 (by simp only at h2; omega) with h | h | h
      · exact .inl (keep q h)
      · exact .inr (.inl h)
      · exact absurd hp h.2
  case anew hx hs hs' => rcases hs' with ⟨rfl, _⟩ | ⟨_, _, _, _, _, _, rfl⟩ <;> exact runs keep hx rfl rfl rfl (by simp)
  case noCommit k x u v known clk gave b hx hp hb hn => exact runs (y := { x with phase := .fails u }) keep hx (by simp only [S.setConn, opens s.excused]) rfl rfl (by simp)
  case wayLost hx hp hc hn => exact runs keep hx rfl rfl rfl (by simp)
  case free hx hp hl hb hw hk => exact over keep hx rfl
  case place hx hp hl hc hb h1 h2 => exact over keep hx rfl
  case placeLate hx hp hl hc hb => exact over keep hx rfl
  case readOver hx hp hg hu hb h1 hT hl hw => exact over keep hx (by simp only [S.placed, S.setConn, opens]; rfl)
  case publish hx hp hg hu hb h1 hT hl hw => exact over keep hx (by simp only [S.setConn, opens]; rfl)
  case refuse k x v hx hp hq =>
    refine put keep hx rfl fun hc q h1 h2 => ?_
    subst hc
    rcases u x hx q h1 h2 with h | ⟨w, h, _⟩ | ⟨rfl, _⟩
    · exact .inl (keep q h)
    · simp [hq] at h
    · exact .inl ⟨v.sec, .inl (by simp)⟩
  case leave k x w rest hx hq hv =>
    refine put keep hx rfl fun hc q h1 h2 => ?_
    subst hc
    rcases u x hx q h1 h2 with h | ⟨w', h, h3, h4⟩ | h
    · exact .inl (keep q h)
    · rw [hq] at h
      rcases List.mem_cons.mp h with rfl | h
      · obtain ⟨h5, h6⟩ := (a.told.conns k _ (at_ hx)).waits w' (by show w' ∈ x.queue; simp [hq])
        have hal : w'.alive (s.abs p) := by
          simp only [S.verdict] at hv
          split at hv
          · rename_i h; exact .inl h
          · split at hv
            · rename_i h; exact .inr (.inl h)
            · split at hv <;> simp at hv
              rename_i h; exact .inr (.inr h)
        obtain ⟨g, e, h7, h8, h9, _, h10⟩ := h6.there hal
        have hid : w'.id = (k, q, w'.id.2.2) := by rw [← h3, ← h5]
        refine .inl ⟨w'.id.2.2, .inr ⟨by simp [← hid], e, ?_, h9.trans hid, by simpa [h4] using h10⟩⟩
        exact order_sub (s := s.abs p) w'.k e (at_upTo h7 e h8)
      · exact .inr (.inl ⟨w', h, h3, h4⟩)
    · exact .inr (.inr h)
  case lost k x w rest hx hq hv =>
    refine put keep hx rfl fun hc q h1 h2 => ?_
    subst hc
    have i := a.told.conns k _ (at_ hx)
    have hw : w ∈ (absConn p s x).queue := by show w ∈ x.queue; simp [hq]
    have hid : w.id = (k, w.id.2.1, w.id.2.2) := by rw [← (i.waits w hw).1]
    rcases u x hx q h1 h2 with h | ⟨w', h, h3, h4⟩ | ⟨rfl, h⟩
    · exact .inl (keep q h)
    · rw [hq] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact .inl ⟨w'.id.2.2, .inl (by rw [← h3, ← hid]; simp)⟩
      · exact .inr (.inl ⟨w', h, h3, h4⟩)
    · cases hm : w.more with
      | false => exact .inr (.inr ⟨rfl, by simpa [hm] using h⟩)
      | true =>
        obtain ⟨_, _, n, _, _, _, h5, _⟩ := i.more w hw hm
        exact .inl ⟨n, .inl (by rw [show (k, x.req, n) = w.id from h5.symm]; simp)⟩
  all_goals
    have hx := ‹s.conns[_]? = some _›
    exact runs keep hx rfl rfl rfl (by simp)

/-- Steps in which no worker dies and the service is not killed: then no connection is hung up. -/
inductive Steady (p : CProg R X V L O) : S R D X V L O → S R D X V L O → Prop
  | refl {s} : Steady p s s
  | step {s s' s''} (a : CAct) (ha : a.steady = true) : Steady p s s' → step p good s' a = some s'' → Steady p s s''

/-- **No request of a connection is left out:** if request `i.2.1` has got an answer, every request that was taken before it on this connection since state `s₁` has ended, that is, its last answer has
left, as long as no worker has died since `s₁`. With `commit_in_order`: a client may count the answers. (A worker that dies closes its connections, so nobody takes the answer of a later request
for that of an earlier one.) -/
theorem commit_no_gap (hp : Honest p) (hw : ∀ t ∈ todo, t.1 < workers) {s₁ s₂ : S R D X V L O} (h₁ : Reach p good d₀ workers todo s₁) (h₂ : Steady p s₁ s₂) {x : CConn R D X V L O}
    (hx : s₁.conns[c]? = some x) {i : Id} (hi : i ∈ s₂.delivered.map (·.1) ∨ i ∈ s₂.refused) (hc : i.1 = c) :
    ∀ q, x.req < q → q < i.2.1 → s₂.ended p c q := by
  have all : Steps p good s₁ s₂ ∧ Unbroken p c x.req s₂ := by
    clear hi
    induction h₂ with
    | refl => refine ⟨.refl, fun y hy q h1 h2 => ?_⟩; rw [hx] at hy; cases hy; omega
    | @step s s' a ha _ hs ih =>
      obtain ⟨h3, h4⟩ := ih
      have h := h3.reach h₁
      obtain ⟨i, v⟩ := reach_ok hp hw h
      refine ⟨.step a h3 hs, (moved p i.batch hs (fun h => by rw [ha] at h; cases h) fun _ => trivial).unbroken v (fun q => ?_) h4⟩
      rintro ⟨n, h5 | ⟨h5, e, h6, h7, h8⟩⟩
      · refine ⟨n, .inl ?_⟩
        have o : ∀ ex b, (S.opens { s with excused := ex } b).refused = s.refused := by intro ex b; cases b <;> rfl
        cases cmoves p i.batch hs
        case anew hs' => rcases hs' with ⟨rfl, _⟩ | ⟨_, _, _, _, _, _, rfl⟩ <;> exact h5
        case refuse => exact List.mem_append_left _ h5
        case lost => exact List.mem_append_left _ h5
        case noCommit => show _ ∈ (S.opens s _).refused; rw [o s.excused]; exact h5
        case readOver => show _ ∈ (S.opens _ _).refused; rw [o]; exact h5
        case publish => show _ ∈ (S.opens _ _).refused; rw [o]; exact h5
        all_goals exact h5
      · obtain ⟨h9, h10⟩ := stays (h.moves hp hw) (commit_moves hp hw h hs) h6 (by rw [h7]; exact h5)
        exact ⟨n, .inr ⟨by rw [← h7]; exact h10, e, h9, h7, h8⟩⟩
  intro q h1 h2
  have l := (reach_ok hp hw (all.1.reach h₁)).2.line
  have hi' : i ∈ (s₂.abs p).answered := by simpa [C.answered, S.abs] using hi
  obtain ⟨y, hy⟩ : ∃ y, s₂.conns[c]? = some y := by
    have t := (reach_ok hp hw (all.1.reach h₁)).2.told
    have : Past (s₂.abs p) i := hi.elim (fun h => by obtain ⟨d, h3, rfl⟩ := List.mem_map.mp h; exact t.pastD d h3) (t.pastR i)
    obtain ⟨z, h3, _⟩ := this
    rw [hc] at h3
    simp only [S.abs, List.getElem?_map, Option.map_eq_some_iff] at h3
    exact ⟨_, h3.choose_spec.1⟩
  have ly := (l.conns c _ (at_ hy)).done i hi' hc
  rcases all.2 y hy q h1 (by have : i.2.1 ≤ y.req := ly.1; omega) with h | ⟨w, h3, h4, _⟩ | ⟨h3, _⟩
  · exact h
  · have := ly.2.1 w h3; simp only [Id.lt] at this; omega
  · have : i.2.1 ≤ y.req := ly.1; omega

end Cores.Commit

#print axioms Cores.Commit.alone_answers
#print axioms Cores.Commit.no_refusal
#print axioms Cores.Commit.commit_no_gap
