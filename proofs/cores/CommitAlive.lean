import CommitTold
/-!
# The design that will be built: nothing gets stuck

`commit_right` says that nothing wrong happens; a service that does nothing would fulfil it. `commit_leaves`: every answer that waits can leave.
`never_stuck`: every section that runs can take its next step, also after a failed fsync; that these steps lead to an end is `CommitAlone.lean`. How long that takes, that the system lets the
workers run, and that the right of way goes around (the queue of rule 9) is not said.
-/
namespace Cores.Commit
open Cores
set_option linter.unusedSectionVars false
variable {R D X V L O : Type} [BEq X] [LawfulBEq X] [Tables D X V] [Lawful D X V] [Inhabited V] {p : CProg R X V L O}
variable {d₀ : D} {workers : Nat} {todo : List (Nat × List R)}

/-- What a working service does by itself: nobody asks for anything, nothing fails. -/
def CAct.calm : CAct → Bool
  | .publish _ false | .leave _ | .seal | .write | .fsyncOk | .back => true
  | _ => false

inductive Calm (p : CProg R X V L O) : S R D X V L O → S R D X V L O → Prop
  | refl {s} : Calm p s s
  | step {s s' s''} (a : CAct) (hc : a.calm = true) : Calm p s s' → step p good s' a = some s'' → Calm p s s''

theorem Calm.steps {s s' : S R D X V L O} (h : Calm p s s') : Steps p good s s' := by
  induction h with
  | refl => exact .refl
  | step a _ _ hs ih => exact .step a ih hs

theorem Calm.trans {a b c : S R D X V L O} (h : Calm p a b) (h' : Calm p b c) : Calm p a c := by
  induction h' with
  | refl => exact h
  | step a hc _ hs ih => exact .step a hc ih hs

theorem Calm.one {s s' : S R D X V L O} (a : CAct) (hc : a.calm = true) (h : Commit.step p good s a = some s') : Calm p s s' := .step a hc .refl h

/-- Who has the lock or the right of way is there. -/
def Holder (s : S R D X V L O) : Prop := (∀ c, s.closing = some c → ∃ x, s.conns[c]? = some x) ∧ ∀ c, s.right = some c → ∃ x, s.conns[c]? = some x

/-- The steps of the journal process that this design has. -/
def Stages (s : S R D X V L O) : Prop := ∀ k st, s.batch = some (k, st) → st = .sealed ∨ st = .written ∨ st = .failed

theorem CMove.stages {s s' : S R D X V L O} (i : Stages s) (h : CMove p s s') : Stages s' := by
  have opens : ∀ ex b, (S.opens { s with excused := ex } b).batch = s.batch := by intro ex b; cases b <;> rfl
  cases h
  case anew hs' => rcases hs' with ⟨rfl, _⟩ | ⟨_, _, _, _, _, _, rfl⟩ <;> exact i
  case noCommit => intro k st h; exact i k st ((opens s.excused _).symm.trans h)
  case readOver => intro k st h; exact i k st ((opens _ _).symm.trans h)
  case publish => intro k st h; exact i k st ((opens _ _).symm.trans h)
  case batch hs => exact hs
  case stored => intro k st h; cases h
  case back => intro k st h; cases h
  case restart => intro k st h; cases h
  all_goals exact i

theorem CMove.holder {s s' : S R D X V L O} (i : Holder s) (h : CMove p s s') : Holder s' := by
  have set : ∀ {o : Option Nat} {c : Nat} {x y : CConn R D X V L O}, s.conns[c]? = some x → (∀ c', o = some c' → c' = c ∨ ∃ x, s.conns[c']? = some x) →
      ∀ c', o = some c' → ∃ x, (s.conns.set c y)[c']? = some x := by
    intro o c x y hx h c' hc
    have hl : c < s.conns.length := by grind
    rcases h c' hc with rfl | ⟨z, hz⟩
    · exact ⟨y, by rw [List.getElem?_set]; simp [hl]⟩
    · rw [List.getElem?_set]; split <;> simp_all
  have old : ∀ {c : Nat} {x y : CConn R D X V L O}, s.conns[c]? = some x → (∀ c', s.closing = some c' → ∃ x, (s.conns.set c y)[c']? = some x) ∧ ∀ c', s.right = some c' → ∃ x, (s.conns.set c y)[c']? = some x :=
    fun hx => ⟨set hx fun c' h => .inr (i.1 c' h), set hx fun c' h => .inr (i.2 c' h)⟩
  have opens : ∀ ex b {c : Nat} {x y : CConn R D X V L O}, s.conns[c]? = some x → (∀ c', (S.opens { s with excused := ex } b).closing = some c' → ∃ x, ((S.opens { s with excused := ex } b).conns.set c y)[c']? = some x) ∧
      ∀ c', (S.opens { s with excused := ex } b).right = some c' → ∃ x, ((S.opens { s with excused := ex } b).conns.set c y)[c']? = some x := by
    intro ex b c x y hx
    cases b
    · exact ⟨by simp [S.opens], (old hx).2⟩
    · exact ⟨by simp [S.opens], by simp [S.opens]⟩
  cases h
  case tick => exact i
  case anew hx hs hs' =>
    rcases hs' with ⟨rfl, _⟩ | ⟨_, _, _, _, _, _, rfl⟩
    · exact old hx
    · exact ⟨by simp [S.setConn], (old hx).2⟩
  case toCommit c x u v d known chg clk a hx hp hc hs ha hk _ => exact ⟨set hx fun c' h => .inl (by cases h; rfl), (old hx).2⟩
  case wayOver c x u known clk hx hp hc hl hk => exact ⟨set hx fun c' h => .inl (by cases h; rfl), (old hx).2⟩
  case right c x r l sec chg hx hp hr hs hw => exact ⟨(old hx).1, set hx fun c' h => .inl (by cases h; rfl)⟩
  case wayLost hx hp hc _ => exact opens s.excused true hx
  case noCommit c x u v known clk gave b hx hp hb _ => exact opens s.excused (s.right == some c) hx
  case readOver ex hx hp hg hu ha h1 hT hl hw => exact opens ex _ hx
  case publish ex hx hp hg hu ha h1 hT hl hw => exact opens ex _ hx
  case batch => exact i
  case stored => exact i
  case back => exact i
  case restart => exact ⟨by simp [S.restart], by simp [S.restart]⟩
  case die w cl ri re _ hc hr =>
    have h1 : ∀ c : Nat, (∃ x, s.conns[c]? = some x) → ∃ x, (s.conns.map fun x => if x.worker == w then { x with phase := .idle, queue := [] } else x)[c]? = some x := by
      rintro c ⟨x, hx⟩; exact ⟨_, by rw [List.getElem?_map, hx]; rfl⟩
    refine ⟨fun c h => h1 c ?_, fun c h => h1 c ?_⟩
    · rcases hc with ⟨h2, _⟩ | ⟨h2, _⟩
      · exact i.1 c (h2 ▸ h)
      · exact absurd (h2.symm.trans h) (by simp)
    · rcases hr with ⟨⟨h2, _⟩, _⟩ | ⟨h2, _⟩
      · exact i.2 c (h2 ▸ h)
      · exact absurd (h2.symm.trans h) (by simp)
  all_goals exact old (by assumption)

theorem holder (hp : Honest p) (hw : ∀ t ∈ todo, t.1 < workers) {s : S R D X V L O} (h : Reach p good d₀ workers todo s) : Holder s ∧ Stages s := by
  induction h with
  | init => exact ⟨⟨by simp [Commit.init], by simp [Commit.init]⟩, by simp [Commit.init, Stages]⟩
  | step a h hs ih => have m := cmoves p (reach_ok hp hw h).1.batch hs; exact ⟨m.holder ih.1, m.stages ih.2⟩

/-! ## Every answer that waits can leave -/

/-- Who commits can finish, whatever comes of it, and opens the lock. -/
theorem commit_ends {s : S R D X V L O} (i : Ok p s) {c : Nat} {x : CConn R D X V L O} (hx : s.conns[c]? = some x) {u v known clk gave} (hp : x.phase = .commits u v known clk gave) :
    ∃ s', step p good s (.publish c false) = some s' ∧ s'.closing = none ∧ ∃ y, s'.conns = s.conns.set c y ∧ ∃ l, y.queue = x.queue ++ l := by
  have hg := List.getElem?_eq_getElem (l := s.segs) (i := s.last) (by have := i.batch.ne; simp only [S.last]; omega)
  have o : ∀ ex b, (S.opens { s with excused := ex } b).closing = none ∧ (S.opens { s with excused := ex } b).conns = s.conns := by intro ex b; cases b <;> exact ⟨rfl, rfl⟩
  have o' : ∀ b, (s.opens b).closing = none ∧ (s.opens b).conns = s.conns := by intro b; cases b <;> exact ⟨rfl, rfl⟩
  simp only [step, Option.bind_eq_bind, hx, Option.bind_some, hp, hg]
  split
  · split
    · exact ⟨_, rfl, (o' _).1, _, by simp only [S.setConn, (o' _).2]; rfl, [], by simp⟩
    · exact ⟨_, rfl, (o' _).1, _, by simp only [S.setConn, (o' _).2]; rfl, [], by simp⟩
  · split
    · exact ⟨_, rfl, (o _ _).1, _, by simp only [S.placed, S.setConn, (o _ _).2]; rfl, _, by simp only [CConn.after]; rfl⟩
    · exact ⟨_, rfl, (o _ _).1, _, by simp only [S.setConn, (o _ _).2]; rfl, _, by simp only [CConn.after]; rfl⟩

/-- The journal process can finish what it has begun, and all that is there after it. -/
theorem all_stored {s : S R D X V L O} (hc : s.closing = none) (ht : Stages s) : ∃ s', Calm p s s' ∧ s'.conns = s.conns ∧ s'.last ≤ s'.dur := by
  have rest : ∀ s : S R D X V L O, s.batch = none → ∃ s', Calm p s s' ∧ s'.conns = s.conns ∧ s'.last ≤ s'.dur := by
    intro s hb
    by_cases hd : s.dur < s.last
    · refine ⟨{ s with batch := none, synced := s.last, dur := s.last }, ?_, rfl, Nat.le_refl _⟩
      let a : S R D X V L O := { s with batch := some (s.last, .sealed) }
      let b : S R D X V L O := { s with batch := some (s.last, .written) }
      exact ((Calm.one (s' := a) .seal rfl (by simp [Commit.step, hb, hd, a])).trans (.one (s' := b) .write rfl rfl)).trans (.one .fsyncOk rfl rfl)
    · exact ⟨s, .refl, rfl, by omega⟩
  cases hb : s.batch with
  | none => exact rest s hb
  | some b =>
    obtain ⟨k, st⟩ := b
    have written : ∀ s : S R D X V L O, s.batch = some (k, .written) → ∃ s', Calm p s s' ∧ s'.conns = s.conns ∧ s'.last ≤ s'.dur := by
      intro s hb
      obtain ⟨s', h1, h2, h3⟩ := rest { s with batch := none, synced := k, dur := k } rfl
      exact ⟨s', (Calm.one .fsyncOk rfl (by simp only [Commit.step, hb])).trans h1, h2, h3⟩
    cases st with
    | synced | half => have := ht k _ hb; simp at this
    | written => exact written s hb
    | sealed =>
      obtain ⟨s', h1, h2, h3⟩ := written { s with batch := some (k, .written) } rfl
      exact ⟨s', (Calm.one .write rfl (by simp only [Commit.step, hb])).trans h1, h2, h3⟩
    | failed =>
      obtain ⟨s', h1, h2, h3⟩ := rest { s with segs := s.segs.take (s.dur + 1), info := s.info.take (s.dur + 1), gen := s.gen + 1, ends := s.ends ++ [s.dur], batch := none } rfl
      exact ⟨s', (Calm.one .back rfl (by simp [Commit.step, hb, hc])).trans h1, h2, h3⟩

/-- **Every answer that waits can leave**, or its place is taken by a 500 if what it had seen is lost: from every state that can be reached, also in the middle of a
commit or of a failed fsync, without any step of a client or of another route but the one that has the lock. -/
theorem commit_leaves (hp : Honest p) (hw : ∀ t ∈ todo, t.1 < workers) {s : S R D X V L O} (h : Reach p good d₀ workers todo s) {c : Nat} {x : CConn R D X V L O} {w rest}
    (hx : s.conns[c]? = some x) (hq : x.queue = w :: rest) : ∃ s', Calm p s s' ∧ (w.id ∈ s'.delivered.map (·.1) ∨ w.id ∈ s'.refused) := by
  have opened : ∃ s₁, Calm p s s₁ ∧ s₁.closing = none ∧ ∃ x₁ rest₁, s₁.conns[c]? = some x₁ ∧ x₁.queue = w :: rest₁ := by
    cases hc : s.closing with
    | none => exact ⟨s, .refl, hc, x, rest, hx, hq⟩
    | some c' =>
      have i := (reach_ok hp hw h).1
      obtain ⟨z, hz⟩ := (holder hp hw h).1.1 c' hc
      have hz' := (i.conns c' z hz).2
      obtain ⟨u, v, known, clk, gave, hph⟩ : ∃ u v known clk gave, z.phase = .commits u v known clk gave := by
        cases hph : z.phase <;> simp_all [PhaseOk]
      obtain ⟨s₁, h1, h2, y, h3, l, h4⟩ := commit_ends i hz hph
      refine ⟨s₁, .one _ rfl h1, h2, ?_⟩
      by_cases hcc : c' = c
      · subst hcc
        rw [hx] at hz; cases hz
        have hl : c' < s.conns.length := by grind
        exact ⟨y, rest ++ l, by rw [h3, List.getElem?_set]; simp [hl], by rw [h4, hq]; rfl⟩
      · exact ⟨x, rest, by rw [h3, List.getElem?_set_ne hcc]; exact hx, hq⟩
  obtain ⟨s₁, l1, h1, x₁, rest₁, h2, h3⟩ := opened
  obtain ⟨s₂, l2, h4, h5⟩ := all_stored (p := p) h1 (holder hp hw (l1.steps.reach h)).2
  have l := l1.trans l2
  have hx₂ : s₂.conns[c]? = some x₁ := by rw [h4]; exact h2
  obtain ⟨_, a⟩ := reach_ok hp hw (l.steps.reach h)
  have hwo := ((a.told.conns c _ (at_ hx₂)).waits w (by show w ∈ x₁.queue; simp [h3])).2
  have hv : s₂.verdict w ≠ .notYet := by
    simp only [S.verdict]
    split
    · simp
    · split
      · rename_i hg
        obtain ⟨g, e, h10, _⟩ := hwo.there (.inr (.inl hg))
        have h10 : s₂.segs[w.k]? = some g := h10
        have : w.k ≤ s₂.dur := by simp only [S.last] at h5; grind
        simp [this]
      · split <;> simp
  cases hver : s₂.verdict w with
  | notYet => exact absurd hver hv
  | yes => exact ⟨_, l.trans (.one (.leave c) rfl (by simp only [Commit.step, hx₂, Option.bind_eq_bind, Option.bind_some, h3, hver]; rfl)), .inl (by simp)⟩
  | lost => exact ⟨_, l.trans (.one (.leave c) rfl (by simp only [Commit.step, hx₂, Option.bind_eq_bind, Option.bind_some, h3, hver]; rfl)), .inr (by simp)⟩

/-! ## Every section can go on -/

/-- The next step of the route on connection `c`. -/
def CAct.own (c : Nat) : CAct → Prop
  | .begin c' | .clock c' | .over c' | .place c' false | .publish c' false | .right c' | .reserve c' | .leave c' => c' = c
  | _ => False

/-- **Nothing is stuck.** If nobody else is in the middle of a commit, the route on connection `c` can take its next step, whatever has failed before: it runs on, gets its place,
begins again, or ends with 500. Only a section after a wait that may change something has to wait for another one that has the right of way, and that one can take its
next step then, for this theorem speaks of it, too. (`x.queue = []`: the answers before it can leave by `commit_leaves`.) -/
theorem never_stuck (hp : Honest p) (hw : ∀ t ∈ todo, t.1 < workers) {s : S R D X V L O} (h : Reach p good d₀ workers todo s) {c : Nat} {x : CConn R D X V L O}
    (hx : s.conns[c]? = some x) (hi : x.phase ≠ .idle) (hc : s.closing = none ∨ s.closing = some c) (hq : x.queue = []) :
    (∃ a s', a.own c ∧ step p good s a = some s') ∨
      (∃ r l sec chg, x.phase = .ready r l sec chg ∧ 0 < sec ∧ p.reads r = false) ∧ ∃ c' y, c' ≠ c ∧ s.right = some c' ∧ s.conns[c']? = some y ∧ y.phase ≠ .idle := by
  have i := (reach_ok hp hw h).1
  have hh := (holder hp hw h).1
  have hl : ∀ v, v ≤ s.last → ∃ g, s.segs[v]? = some g := fun v hv => ⟨_, List.getElem?_eq_getElem (l := s.segs) (i := v) (by have := i.batch.ne; simp only [S.last] at hv; omega)⟩
  obtain ⟨g, hg⟩ := hl s.last (Nat.le_refl _)
  have hph := (i.conns c x hx).2
  have ok : ∀ {o : Option (S R D X V L O)}, o.isSome = true → ∃ s', o = some s' := fun h => Option.isSome_iff_exists.mp h
  have free : (∀ u v known clk gave, x.phase ≠ .commits u v known clk gave) → s.closing = none := by
    intro h1
    refine hc.resolve_right fun h2 => ?_
    cases hp : x.phase <;> first | exact h1 _ _ _ _ _ hp | (rw [hp] at hph; simp only [PhaseOk] at hph; first | exact hph.1.2 h2 | exact hph.2 h2)
  cases hp' : x.phase with
  | idle => exact absurd hp' hi
  | fails u =>
    refine .inl ⟨.leave c, ?_⟩
    simp only [step, Option.bind_eq_bind, hx, Option.bind_some, hq, hp']
    exact ⟨_, rfl, rfl⟩
  | commits u v known clk gave =>
    obtain ⟨s', h1, _⟩ := commit_ends i hx hp'
    exact .inl ⟨.publish c false, s', rfl, h1⟩
  | asks u v known t =>
    have hcl := free (by simp [hp'])
    refine .inl ⟨.place c false, ?_⟩
    simp only [step, Option.bind_eq_bind, hx, Option.bind_some, hp', hcl, CAct.own, true_and]
    apply ok
    repeat' split
    all_goals simp_all
  | runs u v d known chg clk =>
    have hcl := free (by simp [hp'])
    by_cases hk : ((p.run u.r u.l (on known (Tables.get d)) (clk.getD 0)).clock != 0 && clk.isNone) = true
    · have : clk = none := by simp_all
      subst this
      refine .inl ⟨.clock c, ?_⟩
      simp only [step, Option.bind_eq_bind, hx, Option.bind_some, hp']
      exact ⟨_, rfl, rfl⟩
    · refine .inl ⟨.over c, ?_⟩
      simp only [step, Option.bind_eq_bind, hx, Option.bind_some, hp', hcl, hk, CAct.own, true_and]
      apply ok
      repeat' split
      all_goals simp_all
  | way u known clk =>
    have hcl := free (by simp [hp'])
    by_cases hk : ((only p u.r u.l known (clk.getD 0)).clock != 0 && clk.isNone) = true
    · have : clk = none := by simp_all
      subst this
      refine .inl ⟨.clock c, ?_⟩
      simp only [step, Option.bind_eq_bind, hx, Option.bind_some, hp']
      exact ⟨_, rfl, rfl⟩
    · by_cases hy : ((only p u.r u.l known (clk.getD 0)).looked.any fun x => !known.any (·.1 == x)) = true
      · refine .inl ⟨.reserve c, ?_⟩
        have : ∃ y, ((only p u.r u.l known (clk.getD 0)).looked.find? fun x => !known.any (·.1 == x)) = some y := by
          rw [← Option.isSome_iff_exists, List.find?_isSome]; simpa using hy
        obtain ⟨y, hy⟩ := this
        simp only [step, Option.bind_eq_bind, hx, Option.bind_some, hp', hcl, hy, ite_true, hg, CAct.own, true_and]
        apply ok
        repeat' split
        all_goals simp_all
      · refine .inl ⟨.over c, ?_⟩
        simp only [step, Option.bind_eq_bind, hx, Option.bind_some, hp', hcl, hk, hy]
        exact ⟨_, rfl, rfl⟩
  | ready r l sec chg =>
    rw [hp'] at hph
    by_cases hs : 0 < sec ∧ p.reads r = false
    · cases hr : s.right with
      | none =>
        refine .inl ⟨.right c, ?_⟩
        simp only [step, Option.bind_eq_bind, hx, Option.bind_some, hp', hr, hq]
        exact ⟨_, rfl, by simp; rfl⟩
      | some c' =>
        obtain ⟨y, hy⟩ := hh.2 c' hr
        refine .inr ⟨⟨r, l, sec, chg, rfl, hs⟩, c', y, fun hcc => hph.1.1 (hcc ▸ hr), rfl, hy, fun h1 => ?_⟩
        have := (i.conns c' y hy).2
        rw [h1] at this
        exact this.1 hr
    · refine .inl ⟨.begin c, ?_⟩
      have hd := i.batch.dur
      have hcond : (decide (sec > 0) && (!x.queue.isEmpty && true || !p.reads r && true)) = false := by
        simp only [not_and, Bool.not_eq_false] at hs
        cases hr : p.reads r <;> simp_all
      obtain ⟨a, ha⟩ := hl (if chg then s.last else max s.dur 0) (by split <;> omega)
      simp only [step, Option.bind_eq_bind, hx, Option.bind_some, hp']
      rw [hcond]
      simp only [hq, List.any_nil, Bool.false_eq_true, ite_false, List.foldl_nil, ite_true, ha, Option.bind_some]
      exact ⟨_, rfl, rfl⟩

end Cores.Commit

#print axioms Cores.Commit.commit_leaves
#print axioms Cores.Commit.never_stuck
