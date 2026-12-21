import Needed
/-!
# Nothing gets stuck

`lock_right` says that nothing wrong happens; a service that does nothing would fulfil it. Here: from every state that can be
reached, also in the middle of a failed fsync, a waiting answer needs only the next steps of the lock's owner and of the
journal process to leave. (How long these take, and that the system lets them run, is not said.)
-/
namespace Cores
variable {R D L O : Type} {p : Prog R D L O}

/-- The steps that a working service does by itself: nobody has to ask anything, nothing fails. -/
def Act.calm : Act → Bool
  | .run _ | .leave _ | .seal | .write | .fsyncOk | .show1 | .show2 | .rollback => true
  | _ => false

/-- Some calm steps lead from one state to the other. -/
def Leads (p : Prog R D L O) (s s' : St R D L O) : Prop := ∃ as, (∀ a ∈ as, a.calm = true) ∧ play p good s as = some s'

theorem Leads.refl (s : St R D L O) : Leads p s s := ⟨[], by simp, rfl⟩

theorem play_append {rules : Rules} {s : St R D L O} {as bs : List Act} : play p rules s (as ++ bs) = (play p rules s as).bind (play p rules · bs) := by
  induction as generalizing s with
  | nil => rfl
  | cons a as ih => simp only [List.cons_append, play]; cases step p rules s a <;> simp [ih]

theorem Leads.trans {a b c : St R D L O} (h : Leads p a b) (h' : Leads p b c) : Leads p a c := by
  obtain ⟨as, h1, h2⟩ := h
  obtain ⟨bs, h3, h4⟩ := h'
  exact ⟨as ++ bs, fun x hx => (List.mem_append.mp hx).elim (h1 x) (h3 x), by rw [play_append, h2]; exact h4⟩

theorem Leads.one {s s' : St R D L O} (a : Act) (hc : a.calm = true) (h : step p good s a = some s') : Leads p s s' :=
  ⟨[a], by simpa using hc, by simp [play, h]⟩

theorem Leads.reach {d₀ : D} {todo : List (List R)} {s s' : St R D L O} (h : Leads p s s') (hr : Reach p good d₀ todo s) : Reach p good d₀ todo s' := by
  obtain ⟨as, _, h2⟩ := h
  exact play_reach hr h2

variable {d₀ : D} {todo : List (List R)}

theorem linv (hreads : ∀ r l d t, p.reads r = true → (p.sect r l d t).new = none) {s : St R D L O} (h : Reach p good d₀ todo s) : LInv p d₀ s := by
  induction h with
  | init => exact .init d₀ todo
  | step a _ hs ih =>
    have m := lmoves p hs
    exact ⟨ih.nums.move p m, ih.locks.move m, ih.clock.move ih.nums ih.locks m, ih.tried.move ih.nums m,
      ih.core.moves (m.sim hreads ih.nums ih.locks ih.clock ih.tried ih.core)⟩

/-- Whoever has the lock can run to the end and gives it back. -/
theorem unlock {s : St R D L O} (i : LInv p d₀ s) : ∃ s', Leads p s s' ∧ s'.lock = none ∧ s'.batch = s.batch ∧
    ∀ (c : Nat) (x : Conn R L O), s.conns[c]? = some x → x.queue ≠ [] → s'.conns[c]? = some x := by
  cases hl : s.lock with
  | none => exact ⟨s, .refl s, hl, rfl, fun _ _ h _ => h⟩
  | some c =>
    obtain ⟨x, r, l, sec, k₀, t0, b, hx, hp⟩ := i.locks.owner c hl
    have hq := (i.locks.held c x r l sec k₀ t0 none b hx hp).2.2.2
    have hg : ∃ g, s.segs[s.last]? = some g := ⟨_, List.getElem?_eq_getElem (by have := i.nums.ne; simp only [St.last]; omega)⟩
    obtain ⟨g, hg⟩ := hg
    have other : ∀ (y : Conn R L O) (c' : Nat) (x' : Conn R L O), s.conns[c']? = some x' → x'.queue ≠ [] → (s.conns.set c y)[c']? = some x' := by
      intro y c' x' hx' hq'
      have : c ≠ c' := by rintro rfl; rw [hx] at hx'; cases hx'; exact hq' hq
      rw [List.getElem?_set_ne this]; exact hx'
    have : ∃ s', step p good s (.run c) = some s' ∧ s'.lock = none ∧ s'.batch = s.batch ∧ ∃ y, s'.conns = s.conns.set c y := by
      cases ha : (p.sect r l g.d s.now).new <;>
        simp only [step, St.conn?, hx, Option.bind_eq_bind, Option.bind_some, hp, hg, Option.getD_none, ha] <;> exact ⟨_, rfl, rfl, rfl, _, rfl⟩
    obtain ⟨s', h1, h2, h3, y, h4⟩ := this
    exact ⟨s', .one (.run c) rfl h1, h2, h3, fun c' x' hx' hq' => by rw [h4]; exact other y c' x' hx' hq'⟩

/-- The journal process can finish its batch, whatever has become of it. -/
theorem settle_batch {s : St R D L O} (hl : s.lock = none) : ∃ s', Leads p s s' ∧ s'.lock = none ∧ s'.batch = none ∧ s'.conns = s.conns := by
  have half : ∀ (s : St R D L O) k, s.lock = none → s.batch = some (k, .half) → ∃ s', Leads p s s' ∧ s'.lock = none ∧ s'.batch = none ∧ s'.conns = s.conns :=
    fun s k h1 h2 => ⟨{ s with dur := k, batch := none }, .one .show2 rfl (by simp [step, h2]), h1, rfl, rfl⟩
  have synced : ∀ (s : St R D L O) k, s.lock = none → s.batch = some (k, .synced) → ∃ s', Leads p s s' ∧ s'.lock = none ∧ s'.batch = none ∧ s'.conns = s.conns := by
    intro s k h1 h2
    obtain ⟨s', h3, h4⟩ := half { s with cur := k, batch := some (k, .half) } k h1 rfl
    exact ⟨s', (Leads.one .show1 rfl (by simp [step, h2])).trans h3, h4⟩
  have written : ∀ (s : St R D L O) k, s.lock = none → s.batch = some (k, .written) → ∃ s', Leads p s s' ∧ s'.lock = none ∧ s'.batch = none ∧ s'.conns = s.conns := by
    intro s k h1 h2
    obtain ⟨s', h3, h4⟩ := synced { s with batch := some (k, .synced), synced := k, tail := [] } k h1 rfl
    exact ⟨s', (Leads.one .fsyncOk rfl (by simp only [step, h2])).trans h3, h4⟩
  cases hb : s.batch with
  | none => exact ⟨s, .refl s, hl, hb, rfl⟩
  | some b =>
    obtain ⟨k, st⟩ := b
    cases st with
    | half => exact half s k hl hb
    | synced => exact synced s k hl hb
    | written => exact written s k hl hb
    | sealed =>
      obtain ⟨s', h3, h4⟩ := written { s with batch := some (k, .written) } k hl rfl
      exact ⟨s', (Leads.one .write rfl (by simp only [step, hb])).trans h3, h4⟩
    | failed =>
      have : ∃ s', step p good s .rollback = some s' ∧ s'.lock = none ∧ s'.batch = none ∧ s'.conns = s.conns := by
        simp only [step, hb, hl, Option.isNone_none, ite_true]; exact ⟨_, rfl, rfl, rfl, rfl⟩
      obtain ⟨s', h1, h2⟩ := this
      exact ⟨s', .one .rollback rfl h1, h2⟩

/-- **Every waiting answer can leave** (or is refused), from every state that can be reached, without anybody asking for anything
more and without waiting for another client. -/
theorem answers_leave (hreads : ∀ r l d t, p.reads r = true → (p.sect r l d t).new = none) {s : St R D L O} (h : Reach p good d₀ todo s)
    {c : Nat} {x : Conn R L O} {w rest} (hx : s.conns[c]? = some x) (hq : x.queue = w :: rest) :
    ∃ s', Leads p s s' ∧ (w.id ∈ s'.delivered.map (·.1) ∨ w.id ∈ s'.refused) := by
  obtain ⟨s₁, l1, h1, h2, h3⟩ := unlock (linv hreads h)
  have hx₁ := h3 c x hx (by simp [hq])
  obtain ⟨s₂, l2, h4, h5, h6⟩ := settle_batch (p := p) h1
  -- what is not sealed yet goes the same way
  have : ∃ s₃, Leads p s₂ s₃ ∧ s₃.conns = s₂.conns ∧ s₃.batch = none ∧ s₃.last ≤ s₃.dur := by
    by_cases hd : s₂.dur < s₂.last
    · let a : St R D L O := { s₂ with batch := some (s₂.last, .sealed) }
      have e1 : Leads p s₂ a := .one .seal rfl (by simp [step, h5, h4, hd, a])
      let b : St R D L O := { s₂ with batch := none, synced := s₂.last, tail := [], cur := s₂.last, dur := s₂.last }
      have e2 : Leads p a b := ⟨[.write, .fsyncOk, .show1, .show2], by decide, rfl⟩
      exact ⟨b, e1.trans e2, rfl, rfl, Nat.le_refl _⟩
    · exact ⟨s₂, .refl _, rfl, h5, by omega⟩
  obtain ⟨s₃, l3, h7, h8, h9⟩ := this
  have l := (l1.trans l2).trans l3
  have hx₃ : s₃.conns[c]? = some x := by rw [h7, h6]; exact hx₁
  have i := linv hreads (l.reach h)
  have hwo := ((i.core.told.conns c x.abs (by simp [St.abs, hx₃])).waits w (by show w ∈ x.queue; simp [hq])).2
  have hv : s₃.verdict good w ≠ .notYet := by
    simp only [St.verdict]
    split
    · simp
    · split
      · rename_i hg
        obtain ⟨g, e, h10, _⟩ := hwo.there (.inr (.inl hg))
        have : w.k < s₃.abs.segs.length := by grind
        have : w.k ≤ s₃.dur := by
          have h11 := abs_last s₃
          simp only [C.last] at h11; omega
        simp [this]
      · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false]; split <;> simp
  cases hver : s₃.verdict good w with
  | notYet => exact absurd hver hv
  | yes =>
    exact ⟨_, l.trans (.one (.leave c) rfl (by simp only [step, St.conn?, hx₃, Option.bind_eq_bind, Option.bind_some, hq, hver]; rfl)), .inl (by simp)⟩
  | lost =>
    exact ⟨_, l.trans (.one (.leave c) rfl (by simp only [step, St.conn?, hx₃, Option.bind_eq_bind, Option.bind_some, hq, hver]; rfl)), .inr (by simp)⟩

end Cores

#print axioms Cores.answers_leave
