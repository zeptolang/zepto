import Serial
/-!
# The lock, and a clock that never goes back along the order
-/
namespace Cores
variable {R D L O : Type} {p : Prog R D L O}

/-- The lock belongs to the one connection whose section runs under it. -/
structure Locks (s : St R D L O) : Prop where
  held : ∀ (c : Nat) (x : Conn R L O) r l sec t0 clk b, s.conns[c]? = some x → x.phase = .locked r l sec t0 clk b → s.lock = some c ∧ clk = none ∧ t0 ≤ s.now ∧ x.queue = []
  ready : ∀ (c : Nat) (x : Conn R L O) r l sec must clk, s.conns[c]? = some x → x.phase = .ready r l sec must clk → clk = none
  owner : ∀ c, s.lock = some c → ∃ x r l sec t0 b, s.conns[c]? = some x ∧ x.phase = .locked r l sec t0 none b

theorem getElem?_setConn (s : St R D L O) (c c' : Nat) (y : Conn R L O) :
    (s.setConn c y).conns[c']? = if c = c' then (if c < s.conns.length then some y else none) else s.conns[c']? := by
  simp only [St.setConn, List.getElem?_set]

theorem went_phase (x : Conn R L O) (w : Wait O) (r : R) (sec : Nat) (b : Bool) (n : Option L) :
    (x.went w r sec b n).phase = .idle ∨ ∃ l, n = some l ∧ (x.went w r sec b n).phase = .ready r l (sec + 1) (!b) none := by
  cases n <;> simp [Conn.went]

theorem Locks.move {s s' : St R D L O} (i : Locks s) (h : Move p s s') : Locks s' := by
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
    have h1 : ∀ r l sec t0 clk b, x.phase ≠ .locked r l sec t0 clk b := by grind
    have h2 : ∀ ph : Phase R L, (if w.more then .idle else x.phase) = ph → ph = .idle ∨ x.phase = ph := by grind
    constructor <;> simp only [getElem?_setConn] <;> grind [St.setConn]
  case start => constructor <;> simp only [getElem?_setConn] <;> grind [St.setConn]
  case snap => constructor <;> simp only [getElem?_setConn] <;> grind [St.setConn]
  case again => constructor <;> simp only [getElem?_setConn] <;> grind [St.setConn]
  case lock c x r l sec must clk hx hp hq hl =>
    have hc : c < s.conns.length := by grind
    have hk := ready c x r l sec must clk hx hp
    subst hk
    have h0 : ∀ (c : Nat) (x : Conn R L O) r l sec t0 clk b, s.conns[c]? = some x → x.phase ≠ .locked r l sec t0 clk b := by grind
    constructor <;> simp only [getElem?_setConn, hc, ite_true]
    · intro c' x' r' l' sec' t' clk' b' hx' hp'
      by_cases h : c = c'
      · subst h
        simp only [ite_true, Option.some.injEq] at hx'
        subst hx'
        simp only [Phase.locked.injEq] at hp'
        simp only [St.setConn]
        grind
      · rw [ite_eq_right h] at hx'; exact absurd hp' (h0 _ _ _ _ _ _ _ _ hx')
    · grind
    · intro c' hc'
      cases hc'
      exact ⟨_, r, l, sec, s.now, _, by rw [ite_eq_left rfl], rfl⟩

/-- The time at which a change was begun lies between what stands before it and what stands behind it. -/
structure Clock (s : St R D L O) : Prop where
  now : ∀ e ∈ s.order, e.t ≤ s.now
  sorted : s.order.Pairwise fun (a b : Exec R L O) => a.t ≤ b.t
  cap : ∀ (k : Nat) (g : Seg R D L O), s.segs[k]? = some g → k < s.last →
    ∃ c : Nat, g.cap = some c ∧ c ≤ s.now ∧ (∀ e ∈ s.upTo k, e.t ≤ c) ∧ (∀ m : List (Exec R L O), s.order = s.upTo k ++ m → ∀ e ∈ m, c ≤ e.t)
  caps : ∀ (j k : Nat) (g g' : Seg R D L O) (c c' : Nat), s.segs[j]? = some g → s.segs[k]? = some g' → j ≤ k → g.cap = some c → g'.cap = some c' → c ≤ c'
  last : ∀ g : Seg R D L O, s.segs[s.last]? = some g → g.cap = none
  held : ∀ (c : Nat) (x : Conn R L O) r l sec t0 clk b, s.conns[c]? = some x → x.phase = .locked r l sec t0 clk b →
    (∀ e ∈ s.order, e.t ≤ t0) ∧ ∀ (k : Nat) (g : Seg R D L O) (c : Nat), s.segs[k]? = some g → g.cap = some c → c ≤ t0

/-- The clock that a route on snapshot `k` gets fits between what the snapshot holds and what it does not hold. -/
theorem Clock.read {s : St R D L O} (i : Clock s) (lk : Locks s) {k g} (hg : s.segs[k]? = some g) :
    let t := s.readClock good k
    t ≤ s.now ∧ (∀ e ∈ s.upTo k, e.t ≤ t) ∧ (∀ m : List (Exec R L O), s.order = s.upTo k ++ m → ∀ e ∈ m, t ≤ e.t) ∧
    (∀ (j : Nat) (g : Seg R D L O) (c : Nat), s.segs[j]? = some g → j < k → g.cap = some c → c ≤ t) ∧ (∀ (j : Nat) (g : Seg R D L O) (c : Nat), s.segs[j]? = some g → k ≤ j → g.cap = some c → t ≤ c) ∧
    (∀ (c : Nat) (x : Conn R L O) r l sec t0 clk b, s.conns[c]? = some x → x.phase = .locked r l sec t0 clk b → t ≤ t0) := by
  have hk : k ≤ s.last := by simp only [St.last]; grind
  have hsub : ∀ e ∈ s.upTo k, e ∈ s.order := by
    obtain ⟨m, hm⟩ := upTo_mono s hk
    rw [upTo_last s (Nat.le_refl _)] at hm
    grind
  simp only [St.readClock, hg, Option.bind_some, Bool.not_true, Bool.false_eq_true, ite_false]
  by_cases hl : k = s.last
  · have h0 := i.last g (hl ▸ hg)
    have hall : ∀ m, s.order = s.upTo k ++ m → m = [] := by
      intro m hm; rw [upTo_last s (by omega)] at hm; simpa using hm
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
      obtain ⟨x, r, l, sec, t0, b, hx, hp⟩ := lk.owner c hlock
      have h1 := i.held c x r l sec t0 none b hx hp
      have h2 := lk.held c x r l sec t0 none b hx hp
      have h3 := lk.held
      obtain ⟨td, rq, ph, q⟩ := x
      simp only at hp
      subst hp
      simp only [Option.bind_some, St.conn?, hx, hl, ite_true]
      have := i.now
      refine ⟨by omega, ?_, by grind, by grind, by grind, ?_⟩
      · grind
      · intro c' x' r' l' sec' t0' clk' b' hx' hp'
        have := h3 c' x' r' l' sec' t0' clk' b' hx' hp'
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
    (hn : s'.now = s.now)
    (hc : ∀ (c : Nat) (x : Conn R L O) r l sec t0 clk b, s'.conns[c]? = some x → x.phase = .locked r l sec t0 clk b → s.conns[c]? = some x ∧ e.t ≤ t0)
    (t1 : e.t ≤ s.now) (t2 : ∀ e' ∈ s.upTo k, e'.t ≤ e.t) (t3 : ∀ m : List (Exec R L O), s.order = s.upTo k ++ m → ∀ e' ∈ m, e.t ≤ e'.t)
    (t4 : ∀ (j : Nat) (g : Seg R D L O) (c : Nat), s.segs[j]? = some g → j < k → g.cap = some c → c ≤ e.t)
    (t5 : ∀ (j : Nat) (g : Seg R D L O) (c : Nat), s.segs[j]? = some g → k ≤ j → g.cap = some c → e.t ≤ c) : Clock s' := by
  have hl : s'.last = s.last := last_eq (by rw [h, Cores.addRead, length_modifyAt])
  have hk : k ≤ s.last := by simp only [St.last]; grind
  obtain ⟨m, hm, hm'⟩ : ∃ m, s.order = s.upTo k ++ m ∧ s'.order = s.upTo k ++ e :: m := by
    rcases upTo_addRead hg h s.last with ⟨_, _⟩ | ⟨_, m, h1, h2⟩
    · omega
    · exact ⟨m, by rwa [upTo_last s (Nat.le_refl _)] at h1, by rwa [upTo_last s' (by omega)] at h2⟩
  have hget : ∀ (j : Nat) (g' : Seg R D L O), s'.segs[j]? = some g' → ∃ g₀, s.segs[j]? = some g₀ ∧ g₀.cap = g'.cap := by
    intro j g' hj
    rw [h, Cores.addRead, getElem?_modifyAt] at hj
    split at hj <;> grind
  have inow := i.now
  have isorted := i.sorted
  have t3 := t3 m hm
  rw [hm] at inow isorted
  constructor
  · rw [hm', hn]; grind
  · rw [hm']
    simp only [List.pairwise_append, List.pairwise_cons] at isorted ⊢
    grind
  · intro j g' hj hjl
    obtain ⟨g₀, hg₀, hcap⟩ := hget j g' hj
    obtain ⟨c, c1, c2, c3, c4⟩ := i.cap j g₀ hg₀ (by omega)
    refine ⟨c, by rw [← hcap, c1], by omega, ?_⟩
    rcases upTo_addRead hg h j with ⟨hjk, hu⟩ | ⟨hjk, mj, hu, hu'⟩
    · obtain ⟨mk, hmk⟩ := upTo_mono s (Nat.le_of_lt hjk)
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
  · intro c x r l sec t0 clk b hx hp
    obtain ⟨h1, h2⟩ := hc c x r l sec t0 clk b hx hp
    obtain ⟨h3, h4⟩ := i.held c x r l sec t0 clk b h1 hp
    rw [hm] at h3
    rw [hm']
    refine ⟨by grind, fun j g' c' h5 h6 => ?_⟩
    obtain ⟨_, h7, h8⟩ := hget _ _ h5
    exact h4 _ _ _ h7 (h8 ▸ h6)

theorem Clock.cut {s s' : St R D L O} (i : Clock s) {m} (hm : m ≤ s.last) (h : s'.segs = modifyAt (s.segs.take (m + 1)) m ({ · with cap := none }))
    (ne : 0 < s.segs.length) (hn : s'.now = s.now)
    (hc : ∀ (c : Nat) (x : Conn R L O) r l sec t0 clk b, s'.conns[c]? = some x → x.phase ≠ .locked r l sec t0 clk b) : Clock s' := by
  have hl : s'.last = m := by simp only [St.last, h, length_modifyAt, List.length_take] at *; omega
  obtain ⟨rest, hr⟩ := upTo_mono s hm
  rw [upTo_last s (Nat.le_refl _)] at hr
  have ho : s'.order = s.upTo m := by rw [← upTo_last s' (Nat.le_refl _), upTo_cut h, hl, Nat.min_self]
  have hget : ∀ (j : Nat) (g' : Seg R D L O), s'.segs[j]? = some g' → ∃ g₀, s.segs[j]? = some g₀ ∧ j ≤ m ∧ (j < m → g₀.cap = g'.cap) ∧ (j = m → g'.cap = none) := by
    intro j g' hj
    rw [h, getElem?_modifyAt, List.getElem?_take] at hj
    split at hj <;> split at hj <;> grind
  have inow := i.now
  have isorted := i.sorted
  rw [hr] at inow isorted
  constructor
  · rw [ho, hn]; grind
  · rw [ho]; exact (List.pairwise_append.mp isorted).1
  · intro j g' hj hjl
    obtain ⟨g₀, hg₀, _, hcap, _⟩ := hget j g' hj
    obtain ⟨c, c1, c2, c3, c4⟩ := i.cap j g₀ hg₀ (by omega)
    refine ⟨c, by rw [← hcap (by omega), c1], by omega, ?_, ?_⟩
    · rw [upTo_cut h, Nat.min_eq_left (by omega)]; exact c3
    · rw [upTo_cut h, Nat.min_eq_left (by omega), ho]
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
  · intro c x r l sec t0 clk b hx hp
    exact absurd hp (hc c x r l sec t0 clk b hx)

theorem Clock.move {s s' : St R D L O} (n : Nums s) (lk : Locks s) (i : Clock s) (h : Move p s s') : Clock s' := by
  have lk' := lk.move h
  have hcut := n.batch
  cases h
  case saw c x r l sec k before g o nx hx hp hg ha =>
    obtain ⟨t1, t2, t3, t4, t5, t6⟩ := i.read lk hg
    refine i.addRead hg rfl rfl ?_ t1 t2 t3 t4 t5
    intro c' x' r' l' sec' t0' clk' b' hx' hp'
    have := @went_phase R L O
    have h1 : s.conns[c']? = some x' := by simp only [getElem?_setConn] at hx'; grind
    exact ⟨h1, t6 c' x' r' l' sec' t0' clk' b' h1 hp'⟩
  case keep c x r l sec t0 clk before g o nx hx hp hg ha =>
    obtain ⟨h1, h2, h3, h4⟩ := lk.held c x r l sec t0 clk before hx hp
    subst h2
    have inow := i.now
    have hord := upTo_last s (Nat.le_refl _)
    have hheld := i.held c x r l sec t0 none before hx hp
    refine i.addRead hg rfl rfl ?_ (Nat.le_refl _) (by rw [hord]; exact inow) ?_ ?_ ?_
    · intro c' x' r' l' sec' t0' clk' b' hx' hp'
      have := (lk'.held c' x' r' l' sec' t0' clk' b' hx' hp').1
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
  case commit c x r l sec t0 clk before g d o nx hx hp hg ha =>
    obtain ⟨h1, h2, h3, h4⟩ := lk.held c x r l sec t0 clk before hx hp
    subst h2
    have inow := i.now
    have hheld := i.held c x r l sec t0 none before hx hp
    have ne := n.ne
    generalize hs' : ({ s.setConn c (x.went ⟨(c, x.req, sec), o, false, s.last + 1, s.gen, false⟩ r sec (p.reads r) nx) with
        lock := none
        segs := modifyAt s.segs s.last ({ · with cap := some t0 }) ++
          [⟨d, some ⟨(c, x.req, sec), r, l, (none : Option Nat).getD s.now, true, o, nx, before⟩, [], none⟩] } : St R D L O) = s' at *
    have hseg : s'.segs = modifyAt s.segs s.last ({ · with cap := some t0 }) ++
          [⟨d, some ⟨(c, x.req, sec), r, l, s.now, true, o, nx, before⟩, [], none⟩] := by rw [← hs']; rfl
    have hnow : s'.now = s.now := by rw [← hs']; rfl
    have hlock : s'.lock = none := by rw [← hs']
    clear hs'
    have hlen : s.segs.length = s.last + 1 := by simp only [St.last]; omega
    have hl : s'.last = s.last + 1 := by simp only [St.last] at *; rw [hseg]; simp only [List.length_append, length_modifyAt, List.length_cons, List.length_nil]; omega
    have ho : s'.order = s.order ++ [⟨(c, x.req, sec), r, l, s.now, true, o, nx, before⟩] := by
      rcases upTo_commit ne hseg s'.last with ⟨h, _⟩ | ⟨_, h⟩
      · omega
      · rw [upTo_last s' (Nat.le_refl _)] at h; simpa [Seg.execs] using h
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
    · rw [ho, List.pairwise_append]
      refine ⟨i.sorted, by simp, ?_⟩
      grind
    · intro j g' hj hjl
      rcases upTo_commit ne hseg j with ⟨_, hu⟩ | ⟨_, _⟩
      · rcases hget j g' hj with ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨h5, h6⟩
        · obtain ⟨c', c1, c2, c3, c4⟩ := i.cap j g' h6 h5
          refine ⟨c', c1, by omega, by rwa [hu], fun m hm => ?_⟩
          obtain ⟨m', hm'⟩ := upTo_mono s (Nat.le_of_lt h5)
          rw [upTo_last s (Nat.le_refl _)] at hm'
          have := c4 m' hm'
          rw [ho, hu, hm', List.append_assoc, List.append_cancel_left_eq] at hm
          subst hm
          grind
        · refine ⟨t0, h6, by omega, by rw [hu, h5, upTo_last s (Nat.le_refl _)]; exact hheld.1, fun m hm => ?_⟩
          rw [ho, hu, h5, upTo_last s (Nat.le_refl _), List.append_cancel_left_eq] at hm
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
    · intro c' x' r' l' sec' t0' clk' b' hx' hp'
      have := (lk'.held c' x' r' l' sec' t0' clk' b' hx' hp').1
      simp [hlock] at this
  case rollback k hb hl =>
    refine i.cut (m := s.dur) (by grind) rfl n.ne rfl ?_
    intro c x r l sec t0 clk b hx hp
    have := (lk.held c x r l sec t0 clk b hx hp).1
    simp [hl] at this
  case kill m h =>
    have hm : m ≤ s.last := by simp only [St.inFile] at h; grind
    have hl : (s.segs.take (m + 1)).length - 1 = m := by have := n.ne; simp only [St.last, List.length_take] at *; omega
    refine i.cut hm (by simp only [St.restart, hl]) n.ne rfl ?_
    intro c x r l sec t0 clk b hx hp
    have := (lk'.held c x r l sec t0 clk b hx hp).1
    simp [St.restart] at this
  case power m j h hj =>
    have hm : m ≤ s.last := by grind
    have hl : (s.segs.take (m + 1)).length - 1 = m := by have := n.ne; simp only [St.last, List.length_take] at *; omega
    have ht : s.tail.take j = [] := by simp [n.tail]
    refine i.cut hm (by simp only [St.restart, ht, List.append_nil, hl]) n.ne rfl ?_
    intro c x r l sec t0 clk b hx hp
    have := (lk'.held c x r l sec t0 clk b hx hp).1
    simp [St.restart] at this
  case lock c x r l sec must clk hx hp hq hl =>
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := i
    refine ⟨a1, a2, a3, a4, a5, ?_⟩
    intro c' x' r' l' sec' t0' clk' b' hx' hp'
    have hc : c < s.conns.length := by grind
    have h0 := lk.held
    simp only [getElem?_setConn, hc, ite_true] at hx'
    have : t0' = s.now := by
      by_cases h : c = c'
      · rw [ite_eq_left h] at hx'; cases hx'; cases hp'; rfl
      · rw [ite_eq_right h] at hx'; have := (h0 _ _ _ _ _ _ _ _ hx' hp').1; simp [hl] at this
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
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := i
    refine ⟨?_, a2, ?_, a4, a5, ?_⟩
  all_goals first | exact a1 | exact a3 | skip
  case tick.refine_1 => intro e he; have := a1 e he; simp only; omega
  case tick.refine_2 =>
    intro k g h1 h2
    obtain ⟨c, h3, h4, h5⟩ := a3 k g h1 h2
    exact ⟨c, h3, by simp only; omega, h5⟩
  all_goals first | exact a6 | skip
  all_goals
    intro c' x' r' l' sec' t0' clk' b' hx' hp'
    simp only [getElem?_setConn] at hx'
    have h1 : ∃ x : Conn R L O, s.conns[c']? = some x ∧ x.phase = .locked r' l' sec' t0' clk' b' := by grind
    obtain ⟨x, h1, h2⟩ := h1
    exact a6 c' x r' l' sec' t0' clk' b' h1 h2

end Cores
