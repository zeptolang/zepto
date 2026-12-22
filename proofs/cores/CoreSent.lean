import CoreProof
/-!
# The core: answers leave in order, and nothing goes on before it was sent
-/
namespace Cores
variable {R D L O : Type} {p : Prog R D L O}

theorem conn_set {s : C R D L O} {P : Nat → Conn R L O → Prop} {c : Nat} {y : Conn R L O} (hy : P c y)
    (h : ∀ (c' : Nat) x, c' ≠ c → s.conns[c']? = some x → P c' x) : ∀ (c' : Nat) x, (s.conns.set c y)[c']? = some x → P c' x := by
  intro c' z hz
  by_cases hc : c = c'
  · subst hc
    have : c < s.conns.length := by grind
    rw [List.getElem?_set] at hz; simp only [this, ite_true, Option.some.injEq] at hz; subst hz; exact hy
  · rw [List.getElem?_set_ne hc] at hz; exact h c' z (Ne.symm hc) hz

/-! ## The answers of a connection stand in the order of its requests -/

/-- `A`: what was answered. All of it on this connection comes before what waits there, and that in its order before what runs. -/
structure LineOk (A : List Id) (c : Nat) (x : Conn R L O) : Prop where
  done : ∀ i ∈ A, i.1 = c → i.2.1 ≤ x.req ∧ (∀ w ∈ x.queue, i.lt w.id) ∧ ∀ n, x.phase.sec? = some n → i.lt (c, x.req, n)
  queue : x.queue.Pairwise fun v w => v.id.lt w.id
  waits : ∀ w ∈ x.queue, w.id.1 = c ∧ 0 < w.id.2.1 ∧ w.id.2.1 ≤ x.req ∧ ∀ n, x.phase.sec? = some n → w.id.lt (c, x.req, n)
  runs : ∀ n, x.phase.sec? = some n → 0 < x.req

structure Line (s : C R D L O) : Prop where
  conns : ∀ (c : Nat) (x : Conn R L O), s.conns[c]? = some x → LineOk s.answered c x
  once : s.answered.Nodup
  pos : ∀ i ∈ s.answered, 0 < i.2.1

theorem Line.none {s s' : C R D L O} (i : Line s) (ha : s'.answered = s.answered) (hc : s'.conns = s.conns) : Line s' :=
  ⟨by rw [ha, hc]; exact i.conns, by rw [ha]; exact i.once, by rw [ha]; exact i.pos⟩

/-- A step of connection `c` that answers nothing. -/
theorem Line.set {s s' : C R D L O} (i : Line s) (ha : s'.answered = s.answered) {c : Nat} {y : Conn R L O} (hc : s'.conns = s.conns.set c y)
    (hy : LineOk s.answered c y) : Line s' :=
  ⟨by rw [ha, hc]; exact conn_set hy fun c' x _ hx => i.conns c' x hx, by rw [ha]; exact i.once, by rw [ha]; exact i.pos⟩

/-- A step of connection `c` that answers `j`. -/
theorem Line.answer {s s' : C R D L O} (i : Line s) {j : Id} (ha : s'.answered.Perm (j :: s.answered)) {c : Nat} {y : Conn R L O}
    (hc : s'.conns = s.conns.set c y) (hj : j.1 = c) (h0 : 0 < j.2.1) (hl : ∀ k ∈ s.answered, k.1 = c → k.lt j)
    (hy : LineOk s.answered c y) (h1 : j.2.1 ≤ y.req ∧ (∀ w ∈ y.queue, j.lt w.id) ∧ ∀ n, y.phase.sec? = some n → j.lt (c, y.req, n)) : Line s' := by
  have hm : ∀ k, k ∈ s'.answered ↔ k = j ∨ k ∈ s.answered := fun k => by rw [ha.mem_iff, List.mem_cons]
  refine ⟨?_, ?_, ?_⟩
  · rw [hc]
    refine conn_set (P := fun c x => LineOk s'.answered c x) ⟨fun k hk hkc => ?_, hy.queue, hy.waits, hy.runs⟩ fun c' z hn hz => ?_
    · rcases (hm k).mp hk with rfl | hk
      · exact h1
      · exact hy.done k hk hkc
    · obtain ⟨a, b, d, e⟩ := i.conns c' z hz
      refine ⟨fun k hk hkc => ?_, b, d, e⟩
      rcases (hm k).mp hk with rfl | hk
      · exact absurd (hkc.symm.trans hj) hn
      · exact a k hk hkc
  · refine ha.nodup_iff.mpr (List.nodup_cons.mpr ⟨fun h => ?_, i.once⟩)
    have := hl j h hj
    simp only [Id.lt] at this; omega
  · intro k hk
    rcases (hm k).mp hk with rfl | hk
    · exact h0
    · exact i.pos k hk

theorem Line.move {s s' : C R D L O} (i : Line s) (h : Move p s s') : Line s' := by
  have went : ∀ {c : Nat} {x : Conn R L O} {r : R} {l : L} {sec k : Nat} {b : List Id} {w : Wait O} {must : Bool} {n : Option L}, s.conns[c]? = some x → x.phase = .snap r l sec k b →
      w.id = (c, x.req, sec) → LineOk s.answered c (x.went w r sec must n) := by
    intro c x r l sec k b w must n hx hp hw
    obtain ⟨a, b, d, e⟩ := i.conns c x hx
    simp only [hp, Phase.sec?, Option.some.injEq, forall_eq'] at a d e
    refine ⟨fun j hj hc => ⟨(a j hj hc).1, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro v hv
      simp only [Conn.went, List.mem_append, List.mem_singleton] at hv
      rcases hv with hv | rfl
      · exact (a j hj hc).2.1 v hv
      · simp only [hw]; exact (a j hj hc).2.2
    · intro m hm
      cases n <;> simp only [Conn.went, Phase.sec?, Option.some.injEq, reduceCtorEq] at hm
      subst hm
      have := (a j hj hc).2.2
      simp only [Conn.went, Id.lt] at this ⊢; omega
    · simp only [Conn.went, List.pairwise_append, List.pairwise_singleton, List.mem_singleton, true_and]
      exact ⟨b, fun v hv u hu => by subst hu; simp only [hw]; exact (d v hv).2.2.2⟩
    · intro v hv
      simp only [Conn.went, List.mem_append, List.mem_singleton] at hv
      have h1 : v.id.1 = c ∧ 0 < v.id.2.1 ∧ v.id.2.1 ≤ x.req ∧ v.id.lt (c, x.req, sec + 1) := by
        rcases hv with hv | rfl
        · obtain ⟨d1, d2, d3, d4⟩ := d v hv
          refine ⟨d1, d2, d3, ?_⟩
          simp only [Id.lt] at d4 ⊢; omega
        · simp only [hw, Id.lt]; exact ⟨trivial, e, Nat.le_refl _, .inr ⟨trivial, Nat.lt_succ_self _⟩⟩
      refine ⟨h1.1, h1.2.1, h1.2.2.1, fun m hm => ?_⟩
      cases n <;> simp only [Conn.went, Phase.sec?, Option.some.injEq, reduceCtorEq] at hm
      subst hm; exact h1.2.2.2
    · intro _ _; exact e
  cases h
  case start c x r rest hx hp ht must =>
    obtain ⟨a, b, d, e⟩ := i.conns c x hx
    refine i.set rfl rfl ⟨fun j hj hc => ?_, b, fun w hw => ?_, fun _ _ => Nat.succ_pos _⟩
    · have := a j hj hc
      refine ⟨by simp only; omega, this.2.1, fun n _ => ?_⟩
      simp only [Id.lt]; omega
    · have := d w hw
      refine ⟨this.1, this.2.1, by simp only; omega, fun n _ => ?_⟩
      simp only [Id.lt]; omega
  case begin c x r l sec must clk k hx hp hk hq hw =>
    have := i.conns c x hx
    exact i.set rfl rfl ⟨by simpa [hp, Phase.sec?] using this.done, this.queue, by simpa [hp, Phase.sec?] using this.waits, by simpa [hp, Phase.sec?] using this.runs⟩
  case again c x r l k b hx hp must =>
    have := i.conns c x hx
    exact i.set rfl rfl ⟨by simpa [hp, Phase.sec?] using this.done, this.queue, by simpa [hp, Phase.sec?] using this.waits, by simpa [hp, Phase.sec?] using this.runs⟩
  case saw hx hp hg hs hb h1 h2 h3 h4' ha hf => exact i.set rfl rfl (went hx hp rfl)
  case commit hx hp hg h1 h2 h4' ha => exact i.set rfl rfl (went hx hp rfl)
  case leave c x w rest hx hq hv =>
    obtain ⟨a, b, d, e⟩ := i.conns c x hx
    rw [hq] at a b d
    have b := List.pairwise_cons.mp b
    have h1 := d w (by simp)
    refine i.answer (j := w.id) ?_ rfl h1.1 h1.2.1 (fun k hk hc => (a k hk hc).2.1 w (by simp))
      ⟨fun j hj hc => ⟨(a j hj hc).1, fun v hv => (a j hj hc).2.1 v (by simp [hv]), (a j hj hc).2.2⟩, b.2, fun v hv => d v (by simp [hv]), e⟩ ⟨h1.2.2.1, b.1, h1.2.2.2⟩
    simp only [C.answered, C.setConn, List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.singleton_append]
    exact List.perm_middle
  case lost c x w rest hx hq hv =>
    obtain ⟨a, b, d, e⟩ := i.conns c x hx
    rw [hq] at a b d
    have b := List.pairwise_cons.mp b
    have h1 := d w (by simp)
    have h2 : ∀ n, (if w.more then Phase.idle else x.phase).sec? = some n → x.phase.sec? = some n := by intro n h; split at h <;> simp_all [Phase.sec?]
    refine i.answer (j := w.id) ?_ rfl h1.1 h1.2.1 (fun k hk hc => (a k hk hc).2.1 w (by simp))
      ⟨fun j hj hc => ⟨(a j hj hc).1, fun v hv => (a j hj hc).2.1 v (by simp [hv]), fun n hn => (a j hj hc).2.2 n (h2 n hn)⟩, b.2,
        fun v hv => ⟨(d v (by simp [hv])).1, (d v (by simp [hv])).2.1, (d v (by simp [hv])).2.2.1, fun n hn => (d v (by simp [hv])).2.2.2 n (h2 n hn)⟩, fun n hn => e n (h2 n hn)⟩
      ⟨h1.2.2.1, b.1, fun n hn => h1.2.2.2 n (h2 n hn)⟩
    simp only [C.answered, C.setConn, ← List.append_assoc]
    exact List.perm_append_singleton _ _
  case refuse c x sec hx hp hq =>
    obtain ⟨a, b, d, e⟩ := i.conns c x hx
    refine i.answer (j := (c, x.req, sec)) ?_ rfl rfl (e sec hp) (fun k hk hc => (a k hk hc).2.2 sec hp)
      ⟨fun j hj hc => ⟨(a j hj hc).1, by simp [hq], by simp [Phase.sec?]⟩, by simp [hq], by simp [hq], by simp [Phase.sec?]⟩ ⟨Nat.le_refl _, by simp [hq], by simp [Phase.sec?]⟩
    simp only [C.answered, C.setConn, ← List.append_assoc]
    exact List.perm_append_singleton _ _
  case hangup c x hx =>
    exact i.set rfl rfl ⟨fun j hj hc => ⟨((i.conns c x hx).done j hj hc).1, by simp, by simp [Phase.sec?]⟩, by simp, by simp, by simp [Phase.sec?]⟩
  case restart m h =>
    refine ⟨?_, i.once, i.pos⟩
    intro c y hy
    obtain ⟨z, hz, rfl⟩ : ∃ z, s.conns[c]? = some z ∧ { z with phase := .idle, queue := [] } = y := by simpa using hy
    exact ⟨fun j hj hc => ⟨((i.conns c z hz).done j hj hc).1, by simp, by simp [Phase.sec?]⟩, by simp, by simp, by simp [Phase.sec?]⟩
  all_goals exact i.none rfl rfl

/-! ## A route goes on when its output has left -/

structure Sent (s : C R D L O) : Prop where
  snap : ∀ (c : Nat) (x : Conn R L O), s.conns[c]? = some x → ∀ r l sec k b, x.phase = .snap r l sec k b → 0 < sec → ∀ i ∈ b, i ∈ s.delivered.map (·.1)
  order : ∀ e ∈ s.order, 0 < e.id.2.2 → ∀ i ∈ e.before, i ∈ s.delivered.map (·.1)

theorem Sent.move {s s' : C R D L O} (i : Sent s) (h : Move p s s') : Sent s' := by
  have del : ∀ j ∈ s.delivered.map (·.1), j ∈ s'.delivered.map (·.1) := by
    intro j hj
    cases h <;> first | exact hj | (simp only [List.map_append, List.mem_append]; exact .inl hj)
  constructor
  · have old : ∀ (c : Nat) (x : Conn R L O), s.conns[c]? = some x → ∀ r l sec k b, x.phase = .snap r l sec k b → 0 < sec → ∀ i ∈ b, i ∈ s'.delivered.map (·.1) :=
      fun c x hx r l sec k b hp h0 j hj => del j (i.snap c x hx r l sec k b hp h0 j hj)
    cases h
    case start hx hp ht must => exact conn_set (by simp) fun c x _ => old c x
    case begin hx hp hk hq hw =>
      refine conn_set ?_ fun c x _ => old c x
      intro r l sec k b h h0 j hj
      cases h
      simpa [hq h0, C.setConn] using hj
    case again hx hp must => exact conn_set (by simp) fun c x _ => old c x
    case saw nx _ _ hx hp hg hs hb h1 h2 h3 h4' ha hf => exact conn_set (by cases nx <;> simp [Conn.went]) fun c x _ => old c x
    case commit nx _ hx hp hg h1 h2 h4' ha => exact conn_set (by cases nx <;> simp [Conn.went]) fun c x _ => old c x
    case leave c x w rest hx hq hv => exact conn_set (old c x hx) fun c x _ => old c x
    case lost c x w rest hx hq hv =>
      refine conn_set ?_ fun c x _ => old c x
      intro r l sec k b h
      split at h
      · simp at h
      · exact old c x hx r l sec k b h
    case refuse hx hp hq => exact conn_set (by simp) fun c x _ => old c x
    case hangup hx => exact conn_set (by simp) fun c x _ => old c x
    case restart m h =>
      intro c y hy
      obtain ⟨z, _, rfl⟩ : ∃ z, s.conns[c]? = some z ∧ { z with phase := .idle, queue := [] } = y := by simpa using hy
      simp
    all_goals exact old
  · rcases h.order with h1 | ⟨c, x, r, l, sec, k, b, e, hx, hp, h1, _, hb, _, _, h3⟩
    · exact fun e he h0 j hj => del j (i.order e (h1 e he) h0 j hj)
    · intro a ha h0 j hj
      rcases h3 a ha with h | h
      · exact del j (i.order a h h0 j hj)
      · subst h
        rw [h1] at h0; rw [hb] at hj
        exact del j (i.snap c x hx r l sec k b hp h0 j hj)

end Cores
