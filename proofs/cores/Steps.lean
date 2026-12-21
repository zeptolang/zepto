import Told
/-!
# Every step keeps the promises
-/
namespace Cores
variable {R D L O : Type} {p : Prog R D L O}

theorem Past.set {s s' : St R D L O} {c : Nat} {x y : Conn R L O} (hx : s.conns[c]? = some x) (hs : s'.conns = s.conns.set c y)
    (h : ∀ q n, x.did q n → y.did q n) : ∀ i, Past s i → Past s' i := by
  intro i ⟨z, hz, hd⟩
  have hc : c < s.conns.length := by grind
  rw [Past, hs]
  by_cases hi : c = i.1
  · subst hi
    rw [hx] at hz; cases hz
    exact ⟨y, by rw [List.getElem?_set]; simp [hc], h _ _ hd⟩
  · exact ⟨z, by rw [List.getElem?_set_ne hi]; exact hz, hd⟩

theorem Past.same {s s' : St R D L O} (hs : s'.conns = s.conns) : ∀ i, Past s i → Past s' i := by
  intro i ⟨z, hz, hd⟩; exact ⟨z, by rw [hs]; exact hz, hd⟩

theorem Grow.sameSegs {s s' : St R D L O} (hc : s.cur ≤ s'.cur) (hg : s'.gen = s.gen ∧ s'.ends = s.ends) (hs : s'.segs = s.segs)
    (hp : ∀ i, Past s i → Past s' i) : Grow s s' where
  cur := hc
  gen := hg
  upTo j e he := by simpa only [St.upTo, hs] using he
  segs j g hj := ⟨g, by rw [hs]; exact hj, fun _ h => h⟩
  order e he := .inl (by simpa only [St.order, hs] using he)
  past := hp

/-- What a connection does before its section runs. -/
theorem Told.begin {s s' : St R D L O} (i : Told p s) {c x y} (hx : s.conns[c]? = some x) (hs : s'.conns = s.conns.set c y)
    (hsegs : s'.segs = s.segs) (hcur : s'.cur = s.cur) (hg : s'.gen = s.gen ∧ s'.ends = s.ends) (hd : s'.delivered = s.delivered)
    (hr : s'.refused = s.refused) (h : ∀ q n, x.did q n → y.did q n) (hy : ConnOk p s' c y) : Told p s' := by
  refine i.grow (.sameSegs (by omega) hg hsegs (Past.set hx hs h)) (by simp only [St.order, hsegs]) hd (by rw [hr]; exact fun _ h => .inl h) ?_
  intro c' z hz
  rw [hs, List.getElem?_set] at hz
  split at hz
  · split at hz
    · cases hz; rename_i h _; subst h; exact .inr hy
    · cases hz
  · exact .inl hz

theorem went_did {x : Conn R L O} {w : Wait O} {r : R} {sec : Nat} {b : Bool} {n : Option L}
    (h : ∀ q m, x.did q m ↔ q < x.req ∨ q = x.req ∧ m < sec) :
    (∀ q m, x.did q m → (x.went w r sec b n).did q m) ∧ (x.went w r sec b n).did x.req sec := by
  have hw : ∀ q m, (x.went w r sec b n).did q m ↔ q < x.req ∨ q = x.req ∧ (n = none ∨ m < sec + 1) := by
    intro q m; cases n <;> simp [Conn.did, Conn.went]
  exact ⟨fun q m hd => (hw q m).mpr (by have := (h q m).mp hd; omega), (hw _ _).mpr (.inr ⟨rfl, .inr (by omega)⟩)⟩

/-- A section has run: `e` stands behind `U` in the order, before `M`. -/
theorem Told.add {s s' : St R D L O} (i : Told p s) {c x r l sec w n U M} {e : Exec R L O} (hx : s.conns[c]? = some x)
    (hq : x.queue = []) (hdid : ∀ q m, x.did q m ↔ q < x.req ∨ q = x.req ∧ m < sec)
    (hs : s'.conns = s.conns.set c (x.went w r sec (p.reads r) n))
    (he : e.id = (c, x.req, sec) ∧ e.r = r ∧ e.l = l ∧ e.next = n) (ho : s.order = U ++ M) (ho' : s'.order = U ++ e :: M)
    (hb : ∀ j ∈ e.before, ∃ a ∈ U, a.id = j) (hgo : Goes p U c x.req r l sec)
    (hw : w.id = e.id ∧ w.out = e.out ∧ w.gen = s.gen ∧ (w.free = true → w.k ≤ s.cur)) (hat : ∃ g, s'.segs[w.k]? = some g ∧ e ∈ g.execs)
    (hcur : s'.cur = s.cur) (hg : s'.gen = s.gen ∧ s'.ends = s.ends) (hd : s'.delivered = s.delivered) (hr : s'.refused = s.refused)
    (hup : ∀ j, ∀ a ∈ s.upTo j, a ∈ s'.upTo j)
    (hsegs : ∀ (j : Nat) (g : Seg R D L O), s.segs[j]? = some g → ∃ g', s'.segs[j]? = some g' ∧ ∀ a ∈ g.execs, a ∈ g'.execs) : Told p s' := by
  obtain ⟨e1, e2, e3, e4⟩ := he
  obtain ⟨w1, w2, w3, w4⟩ := hw
  have hclen : c < s.conns.length := by grind
  have hnew : ¬ Past s e.id := by
    rintro ⟨z, hz, hdz⟩
    rw [e1] at hz hdz
    simp only at hz hdz
    rw [hx] at hz; cases hz
    rw [hdid] at hdz; omega
  have hwd := went_did (w := w) (r := r) (b := p.reads r) (n := n) hdid
  have grow : Grow s s' := by
    refine ⟨by omega, hg, hup, hsegs, ?_, Past.set hx hs hwd.1⟩
    intro a ha
    rw [ho'] at ha
    rw [ho]
    by_cases h : a = e
    · subst h; exact .inr hnew
    · exact .inl (by simp only [List.mem_append, List.mem_cons] at ha ⊢; grind)
  have hc' : s'.conns[c]? = some (x.went w r sec (p.reads r) n) := by rw [hs, List.getElem?_set]; simp [hclen]
  have hpe : Past s' e.id := ⟨_, by rw [e1]; exact hc', by rw [e1]; exact hwd.2⟩
  have hme : ConnOk p s' c (x.went w r sec (p.reads r) n) := by
    refine ⟨by simp [Conn.went, hq], ?_, ?_, ?_, ?_⟩
    · intro w' hw'
      simp only [Conn.went, hq, List.nil_append, List.mem_singleton] at hw'
      subst hw'
      refine ⟨by simp [w1, e1], ⟨by simpa [w1] using hpe, by simp [w3, hg.1], by simpa [hcur] using w4, ?_, ?_, ?_⟩⟩
      · intro d h h'
        rw [hd] at h
        exact hnew (by have := i.pastD d h; rwa [h', w1] at this)
      · intro _
        obtain ⟨g, h1, h2⟩ := hat
        exact ⟨g, e, h1, h2, w1.symm, w2.symm⟩
      · intro h; exact absurd (.inr (.inl (by simp [w3, hg.1]))) h
    · intro r' l' sec' must clk hp'
      cases n with
      | none => simp [Conn.went] at hp'
      | some l₁ =>
        simp only [Conn.went, Phase.ready.injEq] at hp'
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hp'
        refine ⟨fun _ => rfl, by simp [Conn.went, hq], ?_⟩
        intro w' hw'
        simp only [Conn.went, hq, List.nil_append, List.mem_singleton] at hw'
        subst hw'
        refine ⟨by omega, by simp, fun _ => ?_⟩
        obtain ⟨g, h1, h2⟩ := hat
        exact ⟨g, h1, e, h2, e1, e2, e4⟩
    · intro r' l' sec' k b hp'; cases n <;> simp [Conn.went] at hp'
    · intro r' l' sec' t0 clk b hp'; cases n <;> simp [Conn.went] at hp'
  constructor
  · intro c' z hz
    by_cases h : c = c'
    · subst h; rw [hc'] at hz; cases hz; exact hme
    · rw [hs, List.getElem?_set_ne h] at hz
      exact (i.conns c' z hz).grow grow (by rw [hd]; exact fun d h => .inl h)
  · intro a ha
    rcases grow.order a ha with h | h
    · exact grow.past _ (i.past a h)
    · have : a = e := by
        apply Classical.byContradiction
        intro hne
        rw [ho'] at ha
        have : a ∈ s.order := by rw [ho]; simp only [List.mem_append, List.mem_cons] at ha ⊢; grind
        exact h (i.past a this)
      rw [this]; exact hpe
  · rw [hd]; exact fun d h => grow.past _ (i.pastD d h)
  · rw [hr]; exact fun d h => grow.past _ (i.pastR d h)
  · have h1 := i.nodup
    have h2 : e.id ∉ s.order.map (·.id) := by
      intro h
      obtain ⟨a, ha, h'⟩ := List.mem_map.mp h
      exact hnew (h' ▸ i.past a ha)
    rw [ho] at h1 h2
    rw [ho']
    simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons, List.mem_append, List.mem_cons] at h1 h2 ⊢
    grind
  · have h1 := i.orderly
    rw [ho, Orderly.append] at h1
    rw [ho', Orderly.append]
    refine ⟨h1.1, ?_⟩
    simp only [List.nil_append, Orderly] at h1 ⊢
    refine ⟨hb, by rw [e1, e2, e3]; exact hgo, h1.2.mono fun a h => List.mem_append_left _ h⟩
  · rw [hd, hcur]
    intro d h
    obtain ⟨a, h1, h2⟩ := i.delivered d h
    exact ⟨a, hup _ a h1, h2⟩
  · rw [hd]; exact i.once
  · rw [hr]
    intro j hj a ha
    rcases grow.order a ha with h | h
    · exact i.refused j hj a h
    · intro h'; exact h (h' ▸ i.pastR j hj)

/-- An answer leaves, or its request is told that nothing happened. -/
theorem Told.queue {s s' : St R D L O} (i : Told p s) {c x w rest y} (hx : s.conns[c]? = some x) (hq : x.queue = w :: rest)
    (hs : s'.conns = s.conns.set c y) (hy : y.req = x.req ∧ y.queue = rest ∧ (y.phase = x.phase ∨ y.phase = .idle ∧ w.more = true))
    (hsegs : s'.segs = s.segs) (hcur : s'.cur = s.cur) (hg : s'.gen = s.gen ∧ s'.ends = s.ends)
    (h : w.alive s ∧ w.k ≤ s.cur ∧ s'.refused = s.refused ∧ s'.delivered = s.delivered ++ [(w.id, w.out)] ∧ y.phase = x.phase ∨
      ¬ w.alive s ∧ s'.refused = s.refused ++ [w.id] ∧ s'.delivered = s.delivered ∧ (w.more = true → y.phase = .idle)) : Told p s' := by
  have hclen : c < s.conns.length := by grind
  have ix := i.conns c x hx
  have hrest : rest = [] := by have := ix.one; rw [hq] at this; cases rest <;> simp_all
  subst hrest
  obtain ⟨hwc, hwo⟩ := ix.waits w (by simp [hq])
  have hdid : ∀ q m, x.did q m → y.did q m := by
    intro q m h
    rcases hy.2.2 with h1 | h1 <;> simp only [Conn.did, hy.1, h1] at h ⊢
    · exact h
    · rcases h with h | h
      · exact .inl h
      · exact .inr ⟨h.1, trivial⟩
  have grow : Grow s s' := .sameSegs (by omega) hg hsegs (Past.set hx hs hdid)
  have hord : s'.order = s.order := by simp only [St.order, hsegs]
  have hup : ∀ j, s'.upTo j = s.upTo j := by intro j; simp only [St.upTo, hsegs]
  have hc' : s'.conns[c]? = some y := by rw [hs, List.getElem?_set]; simp [hclen]
  have hdel : ∀ d ∈ s'.delivered, d ∈ s.delivered ∨ d = (w.id, w.out) := by
    rcases h with h | h
    · rw [h.2.2.2.1]; intro d hd; simpa using hd
    · rw [h.2.2.1]; exact fun d hd => .inl hd
  have hyo : ConnOk p s' c y := by
    refine ⟨by simp [hy.2.1], by simp [hy.2.1], ?_, ?_, ?_⟩
    · intro r l sec must clk hp
      have hph : x.phase = .ready r l sec must clk := by rcases hy.2.2 with h1 | h1 <;> simp_all
      obtain ⟨h1, _, h3⟩ := ix.ready r l sec must clk hph
      refine ⟨h1, fun _ => ?_, by simp [hy.2.1]⟩
      obtain ⟨_, h5, h6⟩ := h3 w (by simp [hq])
      rcases h with h | h
      · obtain ⟨g, h7, h8⟩ := h6 h.1
        rw [hup, hcur, hy.1]
        exact h8.mono fun e he => upTo_sub h.2.1 e (at_upTo h7 e he)
      · have := h.2.2.2 h5; simp_all
    · intro r l sec k b hp
      have hph : x.phase = .snap r l sec k b := by rcases hy.2.2 with h1 | h1 <;> simp_all
      have := (ix.snap r l sec k b hph).1; simp_all
    · intro r l sec t0 clk b hp
      have hph : x.phase = .locked r l sec t0 clk b := by rcases hy.2.2 with h1 | h1 <;> simp_all
      have := (ix.locked r l sec t0 clk b hph).1; simp_all
  constructor
  · intro c' z hz
    by_cases h : c = c'
    · subst h; rw [hc'] at hz; cases hz; exact hyo
    · rw [hs, List.getElem?_set_ne h] at hz
      refine (i.conns c' z hz).grow grow fun d hd => ?_
      rcases hdel d hd with h1 | h1
      · exact .inl h1
      · subst h1; exact .inr (by rw [hwc]; exact h)
  · rw [hord]; exact fun e he => grow.past _ (i.past e he)
  · intro d hd
    rcases hdel d hd with h1 | h1
    · exact grow.past _ (i.pastD d h1)
    · subst h1; exact grow.past _ hwo.past
  · intro j hj
    rcases h with h | h
    · rw [h.2.2.1] at hj; exact grow.past _ (i.pastR j hj)
    · rw [h.2.1] at hj
      rcases List.mem_append.mp hj with hj | hj
      · exact grow.past _ (i.pastR j hj)
      · simp only [List.mem_singleton] at hj; subst hj; exact grow.past _ hwo.past
  · rw [hord]; exact i.nodup
  · rw [hord]; exact i.orderly
  · intro d hd
    rw [hup, hcur]
    rcases hdel d hd with h1 | h1
    · exact i.delivered d h1
    · subst h1
      rcases h with h | h
      · obtain ⟨g, e, h2, h3, h4⟩ := hwo.there h.1
        exact ⟨e, upTo_sub h.2.1 e (at_upTo h2 e h3), h4⟩
      · rw [h.2.2.1] at hd; exact i.delivered _ hd
  · rcases h with h | h
    · rw [h.2.2.2.1, List.map_append, List.nodup_append]
      refine ⟨i.once, by simp, ?_⟩
      intro a ha b hb
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ha
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
      subst hb
      exact hwo.fresh d hd
    · rw [h.2.2.1]; exact i.once
  · rw [hord]
    intro j hj
    rcases h with h | h
    · rw [h.2.2.1] at hj; exact i.refused j hj
    · rw [h.2.1] at hj
      rcases List.mem_append.mp hj with hj | hj
      · exact i.refused j hj
      · simp only [List.mem_singleton] at hj; subst hj; exact hwo.gone h.1

/-- Back to the tables after `m` changes: what was cut off had not been told to anybody. -/
theorem Told.cut {s s' : St R D L O} (i : Told p s) {m : Nat} (hup : ∀ j, s'.upTo j = s.upTo (min j m))
    (hord : ∃ rest, s.order = s'.order ++ rest) (hcur : s.cur ≤ s'.cur ∧ s'.cur ≤ m) (hd : s'.delivered = s.delivered)
    (hr : s'.refused = s.refused) (hp : ∀ j, Past s j → Past s' j)
    (hc : ∀ (c : Nat) (y : Conn R L O), s'.conns[c]? = some y → ConnOk p s' c y) : Told p s' := by
  obtain ⟨rest, hrest⟩ := hord
  have hsub : ∀ e ∈ s'.order, e ∈ s.order := by rw [hrest]; exact fun e he => List.mem_append_left _ he
  refine ⟨hc, fun e he => hp _ (i.past e (hsub e he)), by rw [hd]; exact fun d h => hp _ (i.pastD d h), by rw [hr]; exact fun d h => hp _ (i.pastR d h),
    ?_, ?_, ?_, by rw [hd]; exact i.once, by rw [hr]; exact fun j hj e he => i.refused j hj e (hsub e he)⟩
  · have := i.nodup; rw [hrest, List.map_append, List.nodup_append] at this; exact this.1
  · have := i.orderly; rw [hrest, Orderly.append] at this; exact this.1
  · rw [hd]
    intro d h
    obtain ⟨e, h1, h2⟩ := i.delivered d h
    exact ⟨e, by rw [hup]; exact upTo_sub (by omega) e h1, h2⟩

end Cores
