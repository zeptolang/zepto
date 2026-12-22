import CoreSent
/-!
# The core: what clients were told, and in which order
-/
namespace Cores
variable {R D L O : Type}

/-- The section `n` of request `q` is over on this connection. -/
def Conn.did (x : Conn R L O) (q n : Nat) : Prop :=
  q < x.req ∨ q = x.req ∧ match x.phase with
    | .idle => True
    | .ready _ _ sec _ _ | .snap _ _ sec _ _ | .locked _ _ sec _ _ _ _ => n < sec

def Past (s : C R D L O) (i : Id) : Prop := ∃ x : Conn R L O, s.conns[i.1]? = some x ∧ x.did i.2.1 i.2.2

structure WaitOk (s : C R D L O) (w : Wait O) : Prop where
  past : Past s w.id
  gen : w.gen ≤ s.gen
  free : w.free = true → w.k ≤ s.cur
  fresh : ∀ d ∈ s.delivered, d.1 ≠ w.id
  there : w.alive s → ∃ g e, s.segs[w.k]? = some g ∧ e ∈ g.execs ∧ e.id = w.id ∧ e.out = w.out ∧ e.next.isSome = w.more
  gone : ¬ w.alive s → ∀ e ∈ s.order, e.id ≠ w.id

structure ConnOk (p : Prog R D L O) (s : C R D L O) (c : Nat) (x : Conn R L O) : Prop where
  ids : (x.queue.map (·.id)).Nodup
  waits : ∀ w ∈ x.queue, w.id.1 = c ∧ WaitOk s w
  /-- the output before a pause: the next section of the route has not begun -/
  more : ∀ w ∈ x.queue, w.more = true → ∃ r l n must clk, x.phase = .ready r l (n + 1) must clk ∧ w.id = (c, x.req, n) ∧
    (w.alive s → ∃ g, s.segs[w.k]? = some g ∧ ∃ a ∈ g.execs, a.id = (c, x.req, n) ∧ a.r = r ∧ a.next = some l)
  ready : ∀ r l sec must clk, x.phase = .ready r l sec must clk → (∃ w ∈ x.queue, w.more = true) ∨ Goes p (s.upTo s.cur) (s.delivered.map (·.1)) c x.req r l sec
  snap : ∀ r l sec k b, x.phase = .snap r l sec k b → k ≤ s.last ∧ (∀ i ∈ b, ∃ a ∈ s.upTo k, a.id = i) ∧ Goes p (s.upTo k) b c x.req r l sec
  locked : ∀ r l sec k t0 clk b, x.phase ≠ .locked r l sec k t0 clk b

structure Told (p : Prog R D L O) (s : C R D L O) : Prop where
  conns : ∀ (c : Nat) (x : Conn R L O), s.conns[c]? = some x → ConnOk p s c x
  past : ∀ e ∈ s.order, Past s e.id
  pastD : ∀ d ∈ s.delivered, Past s d.1
  pastR : ∀ i ∈ s.refused, Past s i
  nodup : (s.order.map (·.id)).Nodup
  orderly : Orderly p [] s.order
  delivered : ∀ d ∈ s.delivered, ∃ e ∈ s.upTo s.cur, e.id = d.1 ∧ e.out = d.2
  once : (s.delivered.map (·.1)).Nodup
  refused : ∀ i ∈ s.refused, ∀ e ∈ s.order, e.id ≠ i

/-- What a step leaves alone: nothing that was there goes away (all steps but `rollback`, `kill`, `power`). -/
structure Grow (s s' : C R D L O) : Prop where
  last : s.last ≤ s'.last
  delivered : ∀ d ∈ s.delivered, d ∈ s'.delivered
  cur : s.cur ≤ s'.cur
  gen : s'.gen = s.gen ∧ s'.ends = s.ends
  upTo : ∀ j, ∀ e ∈ s.upTo j, e ∈ s'.upTo j
  segs : ∀ (j : Nat) (g : Seg R D L O), s.segs[j]? = some g → ∃ g', s'.segs[j]? = some g' ∧ ∀ e ∈ g.execs, e ∈ g'.execs
  order : ∀ e ∈ s'.order, e ∈ s.order ∨ ¬ Past s e.id
  past : ∀ i, Past s i → Past s' i

variable {p : Prog R D L O}

theorem Goes.mono {a b : List (Exec R L O)} {i j : List Id} {c q r l n} (h : ∀ e ∈ a, e ∈ b) (h' : ∀ e ∈ i, e ∈ j) (g : Goes p a i c q r l n) :
    Goes p b j c q r l n := by
  cases n with
  | zero => exact g
  | succ n => obtain ⟨h1, e, h2, h3⟩ := g; exact ⟨h' _ h1, e, h _ h2, h3⟩

theorem Orderly.mono {l a b : List (Exec R L O)} (h : ∀ e ∈ a, e ∈ b) (o : Orderly p a l) : Orderly p b l := by
  induction l generalizing a b with
  | nil => trivial
  | cons e l ih =>
    obtain ⟨h1, h2, h3⟩ := o
    refine ⟨fun i hi => ?_, h2.mono h (fun _ h => h), ih (by grind) h3⟩
    obtain ⟨x, hx, hi⟩ := h1 i hi
    exact ⟨x, h _ hx, hi⟩

theorem Orderly.append {l l' a : List (Exec R L O)} : Orderly p a (l ++ l') ↔ Orderly p a l ∧ Orderly p (a ++ l) l' := by
  induction l generalizing a with
  | nil => simp [Orderly]
  | cons e l ih => simp only [List.cons_append, Orderly, ih, List.append_assoc, List.nil_append]; grind

theorem Grow.order' {s s' : C R D L O} (g : Grow s s') : ∀ e ∈ s.order, e ∈ s'.order := by
  intro e he
  rw [← upTo_last s (Nat.le_refl _)] at he
  exact order_sub _ e (g.upTo _ e he)

theorem alive_grow {s s' : C R D L O} (g : Grow s s') (w : Wait O) : w.alive s' ↔ w.alive s := by simp [Wait.alive, g.gen]

theorem WaitOk.grow {s s' : C R D L O} {w : Wait O} (i : WaitOk s w) (g : Grow s s') (hd : ∀ d ∈ s'.delivered, d ∈ s.delivered ∨ d.1 ≠ w.id) : WaitOk s' w := by
  refine ⟨g.past _ i.past, by rw [g.gen.1]; exact i.gen, fun h => Nat.le_trans (i.free h) g.cur, ?_, ?_, ?_⟩
  · intro d h; rcases hd d h with h | h
    · exact i.fresh d h
    · exact h
  · rw [alive_grow g]
    intro h
    obtain ⟨a, e, h1, h2, h3⟩ := i.there h
    obtain ⟨a', h4, h5⟩ := g.segs _ _ h1
    exact ⟨a', e, h4, h5 e h2, h3⟩
  · rw [alive_grow g]
    intro h e he
    rcases g.order e he with h1 | h1
    · exact i.gone h e h1
    · intro h2; exact h1 (h2 ▸ i.past)

theorem ConnOk.grow {s s' : C R D L O} {c x} (i : ConnOk p s c x) (g : Grow s s') (hd : ∀ d ∈ s'.delivered, d ∈ s.delivered ∨ d.1.1 ≠ c) : ConnOk p s' c x := by
  refine ⟨i.ids, ?_, ?_, ?_, ?_, i.locked⟩
  · intro w hw
    obtain ⟨h1, h2⟩ := i.waits w hw
    exact ⟨h1, h2.grow g fun d h => (hd d h).imp id fun h3 h4 => h3 (h4 ▸ h1)⟩
  · intro w hw hm
    obtain ⟨r, l, n, must, clk, h1, h2, h3⟩ := i.more w hw hm
    refine ⟨r, l, n, must, clk, h1, h2, fun ha => ?_⟩
    obtain ⟨a, h4, e, h5, h6⟩ := h3 ((alive_grow g w).mp ha)
    obtain ⟨a', h7, h8⟩ := g.segs _ _ h4
    exact ⟨a', h7, e, h8 e h5, h6⟩
  · intro r l sec must clk hp
    refine (i.ready r l sec must clk hp).imp id fun h => h.mono (fun e he => g.upTo _ e he |> upTo_sub g.cur e) ?_
    intro e he
    obtain ⟨d, h1, rfl⟩ := List.mem_map.mp he
    exact List.mem_map_of_mem (g.delivered d h1)
  · intro r l sec k b hp
    obtain ⟨h2, h3, h4⟩ := i.snap r l sec k b hp
    refine ⟨Nat.le_trans h2 g.last, fun j hj => ?_, h4.mono (g.upTo _) fun _ h => h⟩
    obtain ⟨a, h6, h7⟩ := h3 j hj
    exact ⟨a, g.upTo _ _ h6, h7⟩

/-- When nothing new has run and nothing has left. -/
theorem Told.grow {s s' : C R D L O} (i : Told p s) (g : Grow s s') (ho : s'.order = s.order) (hd : s'.delivered = s.delivered)
    (hr : ∀ j ∈ s'.refused, j ∈ s.refused ∨ Past s j ∧ ∀ e ∈ s.order, e.id ≠ j)
    (hc : ∀ (c : Nat) (x : Conn R L O), s'.conns[c]? = some x → s.conns[c]? = some x ∨ ConnOk p s' c x) : Told p s' where
  conns c x h := by
    rcases hc c x h with h | h
    · exact (i.conns c x h).grow g (by rw [hd]; grind)
    · exact h
  past := by rw [ho]; exact fun e he => g.past _ (i.past e he)
  pastD := by rw [hd]; exact fun e he => g.past _ (i.pastD e he)
  pastR j hj := by
    rcases hr j hj with h | h
    · exact g.past _ (i.pastR j h)
    · exact g.past _ h.1
  nodup := by rw [ho]; exact i.nodup
  orderly := by rw [ho]; exact i.orderly
  delivered := by
    rw [hd]
    intro d h
    obtain ⟨e, h1, h2⟩ := i.delivered d h
    exact ⟨e, upTo_sub g.cur _ (g.upTo _ _ h1), h2⟩
  once := by rw [hd]; exact i.once
  refused := by
    rw [ho]
    intro j hj
    rcases hr j hj with h | h
    · exact i.refused j h
    · exact h.2

theorem Past.set {s s' : C R D L O} {c : Nat} {x y : Conn R L O} (hx : s.conns[c]? = some x) (hs : s'.conns = s.conns.set c y)
    (h : ∀ q n, x.did q n → y.did q n) : ∀ i, Past s i → Past s' i := by
  intro i ⟨z, hz, hd⟩
  have hc : c < s.conns.length := by grind
  rw [Past, hs]
  by_cases hi : c = i.1
  · subst hi
    rw [hx] at hz; cases hz
    exact ⟨y, by rw [List.getElem?_set]; simp [hc], h _ _ hd⟩
  · exact ⟨z, by rw [List.getElem?_set_ne hi]; exact hz, hd⟩

theorem Past.same {s s' : C R D L O} (hs : s'.conns = s.conns) : ∀ i, Past s i → Past s' i := by
  intro i ⟨z, hz, hd⟩; exact ⟨z, by rw [hs]; exact hz, hd⟩

theorem Grow.sameSegs {s s' : C R D L O} (hd : ∀ d ∈ s.delivered, d ∈ s'.delivered) (hc : s.cur ≤ s'.cur) (hg : s'.gen = s.gen ∧ s'.ends = s.ends) (hs : s'.segs = s.segs)
    (hp : ∀ i, Past s i → Past s' i) : Grow s s' where
  last := by simp only [C.last, hs]; exact Nat.le_refl _
  delivered := hd
  cur := hc
  gen := hg
  upTo j e he := by simpa only [C.upTo, hs] using he
  segs j g hj := ⟨g, by rw [hs]; exact hj, fun _ h => h⟩
  order e he := .inl (by simpa only [C.order, hs] using he)
  past := hp

/-- What a connection does before its section runs. -/
theorem Told.begin {s s' : C R D L O} (i : Told p s) {c x y} (hx : s.conns[c]? = some x) (hs : s'.conns = s.conns.set c y)
    (hsegs : s'.segs = s.segs) (hcur : s'.cur = s.cur) (hg : s'.gen = s.gen ∧ s'.ends = s.ends) (hd : s'.delivered = s.delivered)
    (hr : s'.refused = s.refused) (h : ∀ q n, x.did q n → y.did q n) (hy : ConnOk p s' c y) : Told p s' := by
  refine i.grow (.sameSegs (by rw [hd]; exact fun _ h => h) (by omega) hg hsegs (Past.set hx hs h)) (by simp only [C.order, hsegs]) hd (by rw [hr]; exact fun _ h => .inl h) ?_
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
theorem Told.add {s s' : C R D L O} (i : Told p s) {c x r l sec w n U M must} {e : Exec R L O} (hx : s.conns[c]? = some x)
    (hq : ∀ w ∈ x.queue, w.more = false) (hdid : ∀ q m, x.did q m ↔ q < x.req ∨ q = x.req ∧ m < sec)
    (hs : s'.conns = s.conns.set c (x.went w r sec must n))
    (he : e.id = (c, x.req, sec) ∧ e.r = r ∧ e.l = l ∧ e.next = n) (ho : s.order = U ++ M) (ho' : s'.order = U ++ e :: M)
    (hb : ∀ j ∈ e.before, ∃ a ∈ U, a.id = j) (hgo : Goes p U e.before c x.req r l sec)
    (hw : w.id = e.id ∧ w.out = e.out ∧ w.gen = s.gen ∧ (w.free = true → w.k ≤ s.cur)) (hat : ∃ g, s'.segs[w.k]? = some g ∧ e ∈ g.execs)
    (hcur : s'.cur = s.cur) (hg : s'.gen = s.gen ∧ s'.ends = s.ends) (hd : s'.delivered = s.delivered) (hr : s'.refused = s.refused)
    (hup : ∀ j, ∀ a ∈ s.upTo j, a ∈ s'.upTo j) (hlast : s.last ≤ s'.last)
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
  have hwd := went_did (w := w) (r := r) (b := must) (n := n) hdid
  have grow : Grow s s' := by
    refine ⟨hlast, by rw [hd]; exact fun _ h => h, by omega, hg, hup, hsegs, ?_, Past.set hx hs hwd.1⟩
    intro a ha
    rw [ho'] at ha
    rw [ho]
    by_cases h : a = e
    · subst h; exact .inr hnew
    · exact .inl (by simp only [List.mem_append, List.mem_cons] at ha ⊢; grind)
  have hc' : s'.conns[c]? = some (x.went w r sec must n) := by rw [hs, List.getElem?_set]; simp [hclen]
  have hpe : Past s' e.id := ⟨_, by rw [e1]; exact hc', by rw [e1]; exact hwd.2⟩
  have ix := (i.conns c x hx).grow grow (by rw [hd]; exact fun d h => .inl h)
  have hw' : ∀ w' ∈ (x.went w r sec must n).queue, w' ∈ x.queue ∨ w' = { w with more := n.isSome } := by
    intro w' h; simpa [Conn.went] using h
  have hme : ConnOk p s' c (x.went w r sec must n) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Conn.went, List.map_append, List.map_cons, List.map_nil, List.nodup_append]
      refine ⟨ix.ids, by simp, fun a ha b hb => ?_⟩
      obtain ⟨w', h1, rfl⟩ := List.mem_map.mp ha
      simp only [List.mem_singleton] at hb
      subst hb
      intro h2
      exact hnew (by have := ((i.conns c x hx).waits w' h1).2.past; rwa [h2, w1] at this)
    · intro w' h
      rcases hw' w' h with h | h
      · exact ix.waits w' h
      · subst h
        refine ⟨by simp [w1, e1], ⟨by simpa [w1] using hpe, by simp [w3, hg.1], by simpa [hcur] using w4, ?_, ?_, ?_⟩⟩
        · intro d h h'
          rw [hd] at h
          exact hnew (by have := i.pastD d h; rwa [h', w1] at this)
        · intro _
          obtain ⟨g, h1, h2⟩ := hat
          exact ⟨g, e, h1, h2, w1.symm, w2.symm, by rw [e4]⟩
        · intro h; exact absurd (.inr (.inl (by simp [w3, hg.1]))) h
    · intro w' h hm
      rcases hw' w' h with h | h
      · rw [hq w' h] at hm; simp at hm
      · subst h
        cases n with
        | none => simp at hm
        | some l₁ =>
          obtain ⟨g, h1, h2⟩ := hat
          exact ⟨r, l₁, sec, must, none, by simp [Conn.went], by simp [w1, e1, Conn.went], fun _ => ⟨g, h1, e, h2, by simp [e1, Conn.went], e2, e4⟩⟩
    · intro r' l' sec' must' clk hp'
      cases n with
      | none => simp [Conn.went] at hp'
      | some l₁ => exact .inl ⟨{ w with more := (some l₁).isSome }, by simp [Conn.went], by simp⟩
    · intro r' l' sec' k b hp'; cases n <;> simp [Conn.went] at hp'
    · intro r' l' sec' k t0 clk b hp'; cases n <;> simp [Conn.went] at hp'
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
theorem Told.queue {s s' : C R D L O} (i : Told p s) {c x w rest y} (hx : s.conns[c]? = some x) (hq : x.queue = w :: rest)
    (hs : s'.conns = s.conns.set c y) (hy : y.req = x.req ∧ y.queue = rest ∧ (y.phase = x.phase ∨ y.phase = .idle ∧ w.more = true))
    (hsegs : s'.segs = s.segs) (hcur : s'.cur = s.cur) (hg : s'.gen = s.gen ∧ s'.ends = s.ends)
    (h : w.alive s ∧ w.k ≤ s.cur ∧ s'.refused = s.refused ∧ s'.delivered = s.delivered ++ [(w.id, w.out)] ∧ y.phase = x.phase ∨
      ¬ w.alive s ∧ s'.refused = s.refused ++ [w.id] ∧ s'.delivered = s.delivered ∧ (w.more = true → y.phase = .idle)) : Told p s' := by
  have hclen : c < s.conns.length := by grind
  have ix := i.conns c x hx
  obtain ⟨hwc, hwo⟩ := ix.waits w (by simp [hq])
  have hdid : ∀ q m, x.did q m → y.did q m := by
    intro q m h
    rcases hy.2.2 with h1 | h1 <;> simp only [Conn.did, hy.1, h1] at h ⊢
    · exact h
    · rcases h with h | h
      · exact .inl h
      · exact .inr ⟨h.1, trivial⟩
  have grow : Grow s s' := .sameSegs (by
    rcases h with h | h
    · rw [h.2.2.2.1]; exact fun d hd => List.mem_append_left _ hd
    · rw [h.2.2.1]; exact fun d hd => hd) (by omega) hg hsegs (Past.set hx hs hdid)
  have hord : s'.order = s.order := by simp only [C.order, hsegs]
  have hup : ∀ j, s'.upTo j = s.upTo j := by intro j; simp only [C.upTo, hsegs]
  have hc' : s'.conns[c]? = some y := by rw [hs, List.getElem?_set]; simp [hclen]
  have hdel : ∀ d ∈ s'.delivered, d ∈ s.delivered ∨ d = (w.id, w.out) := by
    rcases h with h | h
    · rw [h.2.2.2.1]; intro d hd; simpa using hd
    · rw [h.2.2.1]; exact fun d hd => .inl hd
  have hids := ix.ids
  rw [hq, List.map_cons, List.nodup_cons] at hids
  have hne : ∀ w' ∈ rest, w'.id ≠ w.id := fun w' h h' => hids.1 (h' ▸ List.mem_map_of_mem h)
  have hmem : ∀ w' ∈ rest, w' ∈ x.queue := fun w' h => by rw [hq]; exact List.mem_cons_of_mem _ h
  have moved : ∀ w' ∈ rest, w'.id.1 = c ∧ WaitOk s' w' := fun w' h => by
    obtain ⟨h1, h2⟩ := ix.waits w' (hmem w' h)
    refine ⟨h1, h2.grow grow fun d hd => (hdel d hd).imp id fun h3 => ?_⟩
    subst h3; exact fun h4 => hne w' h h4.symm
  have hyo : ConnOk p s' c y := by
    refine ⟨by rw [hy.2.1]; exact hids.2, by rw [hy.2.1]; exact moved, ?_, ?_, ?_, ?_⟩
    · rw [hy.2.1]
      intro w' hw' hm'
      obtain ⟨r, l, n, must, clk, h1, h2, h3⟩ := ix.more w' (hmem w' hw') hm'
      have hph : y.phase = x.phase := by
        rcases hy.2.2 with h4 | ⟨_, h4⟩
        · exact h4
        · obtain ⟨_, _, n', _, _, h5, h6, _⟩ := ix.more w (by simp [hq]) h4
          rw [h1] at h5; cases h5
          exact absurd (h2.trans h6.symm) (hne w' hw')
      refine ⟨r, l, n, must, clk, by rw [hph, h1], by rw [hy.1]; exact h2, fun ha => ?_⟩
      obtain ⟨g, h4, e, h5, h6⟩ := h3 ((alive_grow grow w').mp ha)
      exact ⟨g, by rw [hsegs]; exact h4, e, h5, by rw [hy.1]; exact h6⟩
    · intro r l sec must clk hp
      have hph : x.phase = .ready r l sec must clk := by rcases hy.2.2 with h1 | h1 <;> simp_all
      rcases ix.ready r l sec must clk hph with ⟨w', h1, h2⟩ | h1
      · rw [hq] at h1
        rcases List.mem_cons.mp h1 with h1 | h1
        · subst h1
          rcases h with h | h
          · obtain ⟨r', l', n, _, _, h3, h4, h5⟩ := ix.more w' (by simp [hq]) h2
            rw [hph] at h3; cases h3
            obtain ⟨g, h6, e, h7, h8⟩ := h5 h.1
            refine .inr ⟨?_, e, ?_, by rw [hy.1]; exact h8⟩
            · rw [h.2.2.2.1, hy.1, ← h4]; simp
            · rw [hup, hcur]; exact upTo_sub h.2.1 e (at_upTo h6 e h7)
          · have := h.2.2.2 h2; simp_all
        · exact .inl ⟨w', by rw [hy.2.1]; exact h1, h2⟩
      · refine .inr ?_
        rw [hy.1, hup, hcur]
        refine h1.mono (fun _ h => h) fun j hj => ?_
        obtain ⟨d, h2, rfl⟩ := List.mem_map.mp hj
        refine List.mem_map_of_mem ?_
        rcases h with h | h
        · rw [h.2.2.2.1]; exact List.mem_append_left _ h2
        · rw [h.2.2.1]; exact h2
    · intro r l sec k b hp
      have hph : x.phase = .snap r l sec k b := by rcases hy.2.2 with h1 | h1 <;> simp_all
      obtain ⟨h1, h2, h3⟩ := ix.snap r l sec k b hph
      rw [hup, hy.1]
      exact ⟨Nat.le_trans h1 grow.last, h2, h3⟩
    · intro r l sec k t0 clk b hp
      have hph : x.phase = .locked r l sec k t0 clk b := by rcases hy.2.2 with h1 | h1 <;> simp_all
      exact ix.locked _ _ _ _ _ _ _ hph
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
        exact ⟨e, upTo_sub h.2.1 e (at_upTo h2 e h3), h4.1, h4.2.1⟩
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
theorem Told.cut {s s' : C R D L O} (i : Told p s) {m : Nat} (hup : ∀ j, s'.upTo j = s.upTo (min j m))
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

theorem gone_after_cut {s : C R D L O} (hn : (s.order.map (·.id)).Nodup) {m k : Nat} (hmk : m < k) {g : Seg R D L O} (hg : s.segs[k]? = some g)
    {e} (he : e ∈ g.execs) : ∀ e' ∈ s.upTo m, e'.id ≠ e.id := by
  intro e' he' heq
  have hk : k ≤ s.last := by have : k < s.segs.length := by grind
                             simp only [C.last]; omega
  obtain ⟨r1, h1⟩ := upTo_mono s hk
  rw [upTo_last s (Nat.le_refl _)] at h1
  have h2 : s.upTo k = s.upTo (k - 1) ++ g.execs := by
    rw [C.upTo, C.upTo, show k - 1 + 1 = k by omega, List.take_add_one, hg, flat_append]; simp [flat]
  obtain ⟨r2, h3⟩ := upTo_mono s (show m ≤ k - 1 by omega)
  rw [h1, h2, h3] at hn
  simp only [List.map_append, List.append_assoc, List.nodup_append] at hn
  have := hn.2.2 e'.id (List.mem_map_of_mem he') e.id (by simp only [List.mem_append]; exact .inr (.inl (List.mem_map_of_mem he)))
  exact this heq

theorem getD_snoc (l : List Nat) (a i : Nat) : (l ++ [a]).getD i 0 = if i < l.length then l.getD i 0 else if i = l.length then a else 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  split
  · rfl
  · split
    · simp_all
    · rw [List.getElem?_eq_none (by simp; omega)]; rfl


theorem eq_of_id {l : List (Exec R L O)} (h : (l.map (·.id)).Nodup) {a b} (ha : a ∈ l) (hb : b ∈ l) (hi : a.id = b.id) : a = b := by
  induction l with
  | nil => simp at ha
  | cons e l ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and, List.mem_cons] at h ha hb
    grind

/-- What had left when the section began stands before the place that it gets, so the section before it does, too. -/
theorem Goes.front {s : C R D L O} (hn : (s.order.map (·.id)).Nodup) {U b c q r l sec k} (hU : ∀ e ∈ U, e ∈ s.order)
    (hb : ∀ i ∈ b, ∃ a ∈ U, a.id = i) (h : Goes p (s.upTo k) b c q r l sec) : Goes p U b c q r l sec := by
  cases sec with
  | zero => exact h
  | succ n =>
    obtain ⟨h1, a, h2, h3, h4⟩ := h
    obtain ⟨a', h5, h6⟩ := hb _ h1
    have : a = a' := eq_of_id hn (order_sub _ a h2) (hU a' h5) (h3.trans h6.symm)
    subst this
    exact ⟨h1, a, h5, h3, h4⟩

theorem Told.idle {s s' : C R D L O} (i : Told p s) {c x y} (hx : s.conns[c]? = some x) (hs : s' = { s.setConn c y with refused := s'.refused })
    (hy : y.req = x.req ∧ y.phase = .idle ∧ (y.queue = [] ∨ y.queue = x.queue))
    (hm : ∀ w ∈ y.queue, w.more = false)
    (hr : ∀ j ∈ s'.refused, j ∈ s.refused ∨ x.phase.sec? = some j.2.2 ∧ j = (c, x.req, j.2.2)) : Told p s' := by
  have hdid : ∀ q m, x.did q m → y.did q m := by
    intro q m h
    simp only [Conn.did, hy.1, hy.2.1] at h ⊢
    rcases h with h | h
    · exact .inl h
    · exact .inr ⟨h.1, trivial⟩
  have hcon : s'.conns = s.conns.set c y := by rw [hs]; rfl
  have hc' : s'.conns[c]? = some y := by rw [hcon, List.getElem?_set]; have : c < s.conns.length := by grind
                                         simp [this]
  have grow : Grow s s' := .sameSegs (by rw [hs]; exact fun _ h => h) (by rw [hs]; exact Nat.le_refl _) (by rw [hs]; exact ⟨rfl, rfl⟩)
    (by rw [hs]; rfl) (Past.set hx hcon hdid)
  have hdel : s'.delivered = s.delivered := by rw [hs]; rfl
  have hord : s'.order = s.order := by rw [hs]; rfl
  have new : ∀ j ∈ s'.refused, j ∈ s.refused ∨ Past s' j ∧ ∀ e ∈ s.order, e.id ≠ j := by
    intro j hj
    rcases hr j hj with h | ⟨hp, h⟩
    · exact .inl h
    · refine .inr ⟨⟨y, by rw [h]; exact hc', by rw [h]; simp [Conn.did, hy.1, hy.2.1]⟩, fun e he heq => ?_⟩
      obtain ⟨z, hz, hd⟩ := i.past e he
      rw [heq, h] at hz hd
      simp only at hz hd
      rw [hx] at hz; cases hz
      cases hph : x.phase <;> simp only [hph, Phase.sec?, Option.some.injEq, reduceCtorEq] at hp <;> simp only [Conn.did, hph] at hd <;> omega
  have ix := i.conns c x hx
  have hyo : ConnOk p s' c y := by
    refine ⟨?_, ?_, fun w hw h => by simp [hm w hw] at h, by simp [hy.2.1], by simp [hy.2.1], by simp [hy.2.1]⟩
    · rcases hy.2.2 with h | h
      · simp [h]
      · rw [h]; exact ix.ids
    · intro w hw
      rcases hy.2.2 with h | h
      · simp [h] at hw
      · obtain ⟨h1, h2⟩ := ix.waits w (h ▸ hw)
        exact ⟨h1, h2.grow grow (by rw [hdel]; exact fun d h => .inl h)⟩
  refine ⟨?_, ?_, ?_, ?_, by rw [hord]; exact i.nodup, by rw [hord]; exact i.orderly, ?_, by rw [hdel]; exact i.once, ?_⟩
  · intro c' z hz
    by_cases h : c = c'
    · subst h; rw [hc'] at hz; cases hz; exact hyo
    · rw [hcon, List.getElem?_set_ne h] at hz
      exact (i.conns c' z hz).grow grow (by rw [hdel]; exact fun d h => .inl h)
  · rw [hord]; exact fun e he => grow.past _ (i.past e he)
  · rw [hdel]; exact fun e he => grow.past _ (i.pastD e he)
  · intro j hj
    rcases new j hj with h | h
    · exact grow.past _ (i.pastR j h)
    · exact h.1
  · rw [hdel]
    intro d h
    obtain ⟨e, h1, h2⟩ := i.delivered d h
    exact ⟨e, upTo_sub grow.cur _ (grow.upTo _ _ h1), h2⟩
  · rw [hord]
    intro j hj
    rcases new j hj with h | h
    · exact i.refused j h
    · exact h.2

/-- An output before a pause waits only as long as the next section has not begun. -/
theorem ConnOk.noMore {s : C R D L O} {c x} (i : ConnOk p s c x) (h : ∀ r l n must clk, x.phase ≠ .ready r l (n + 1) must clk) : ∀ w ∈ x.queue, w.more = false := by
  intro w hw
  cases hm : w.more with
  | false => rfl
  | true => obtain ⟨r, l, n, must, clk, h1, _⟩ := i.more w hw hm; exact absurd h1 (h r l n must clk)

theorem Told.move {s s' : C R D L O} (n : Nums s) (i : Told p s) (h : Move p s s') : Told p s' := by
  cases h
  case start c x r rest hx hp ht must =>
    have ix := i.conns c x hx
    have hm := ix.noMore (by simp [hp])
    refine i.begin hx rfl rfl rfl ⟨rfl, rfl⟩ rfl rfl ?_ ?_
    · intro q m h; simp only [Conn.did, hp] at h ⊢; omega
    · have hdid : ∀ q m, x.did q m → ({ x with todo := rest, req := x.req + 1, phase := .ready r (p.start r) 0 must none } : Conn R L O).did q m := by
        intro q m h; simp only [Conn.did, hp] at h ⊢; omega
      have g : Grow s (s.setConn c { x with todo := rest, req := x.req + 1, phase := .ready r (p.start r) 0 must none }) :=
        .sameSegs (fun _ h => h) (Nat.le_refl _) ⟨rfl, rfl⟩ rfl (Past.set hx rfl hdid)
      refine ⟨ix.ids, fun w hw => ⟨(ix.waits w hw).1, (ix.waits w hw).2.grow g fun d h => .inl h⟩, fun w hw h => by simp [hm w hw] at h, ?_, by simp, by simp⟩
      intro r' l' sec' must' clk hp'
      cases hp'
      exact .inr rfl
  case begin c x r l sec must clk k hx hp hk hq hw =>
    have ix := i.conns c x hx
    have hmore : ∀ w ∈ x.queue, w.more = false := by
      intro w h
      cases hm : w.more with
      | false => rfl
      | true =>
        obtain ⟨r', l', n', _, _, h1, _⟩ := ix.more w h hm
        rw [hp] at h1; cases h1
        have := hq (Nat.succ_pos _)
        simp [this] at h
    refine i.begin hx rfl rfl rfl ⟨rfl, rfl⟩ rfl rfl ?_ ?_
    · intro q m h; simpa only [Conn.did, hp] using h
    · have hdid : ∀ q m, x.did q m → ({ x with phase := .snap r l sec k (s.delivered.map (·.1) ++ x.queue.map (·.id)) } : Conn R L O).did q m := by
        intro q m h; simpa only [Conn.did, hp] using h
      have g : Grow s (s.setConn c { x with phase := .snap r l sec k (s.delivered.map (·.1) ++ x.queue.map (·.id)) }) :=
        .sameSegs (fun _ h => h) (Nat.le_refl _) ⟨rfl, rfl⟩ rfl (Past.set hx rfl hdid)
      refine ⟨ix.ids, fun w hw => ⟨(ix.waits w hw).1, (ix.waits w hw).2.grow g fun d h => .inl h⟩, fun w hw h => by simp [hmore w hw] at h, by simp, ?_, by simp⟩
      intro r' l' sec' k' b hp'
      cases hp'
      refine ⟨hk.2, ?_, ?_⟩
      · intro j hj
        rcases List.mem_append.mp hj with hj | hj
        · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hj
          obtain ⟨e, h4, h5, _⟩ := i.delivered d hd
          exact ⟨e, upTo_sub hk.1 e h4, h5⟩
        · obtain ⟨w, h1, rfl⟩ := List.mem_map.mp hj
          obtain ⟨g', e, h4, h5, h6, _⟩ := (ix.waits w h1).2.there (hw w h1).1
          exact ⟨e, upTo_sub (hw w h1).2 e (at_upTo h4 e h5), h6⟩
      · rcases ix.ready r l sec must clk hp with ⟨w, h1, h2⟩ | h1
        · simp [hmore w h1] at h2
        · exact h1.mono (fun e he => upTo_sub hk.1 e he) fun j hj => List.mem_append_left _ hj
  case again c x r l k b hx hp must =>
    have ix := i.conns c x hx
    have hm := ix.noMore (by simp [hp])
    refine i.begin hx rfl rfl rfl ⟨rfl, rfl⟩ rfl rfl ?_ ?_
    · intro q m h; simpa only [Conn.did, hp] using h
    · have hdid : ∀ q m, x.did q m → ({ x with phase := .ready r (p.start r) 0 must none } : Conn R L O).did q m := by
        intro q m h; simpa only [Conn.did, hp] using h
      have g : Grow s (s.setConn c { x with phase := .ready r (p.start r) 0 must none }) :=
        .sameSegs (fun _ h => h) (Nat.le_refl _) ⟨rfl, rfl⟩ rfl (Past.set hx rfl hdid)
      refine ⟨ix.ids, fun w hw => ⟨(ix.waits w hw).1, (ix.waits w hw).2.grow g fun d h => .inl h⟩, fun w hw h => by simp [hm w hw] at h, ?_, by simp, by simp⟩
      intro r' l' sec' must' clk hp'
      cases hp'
      exact .inr rfl
  case saw c x r l sec k₀ b k g t late pre post o nx free must hx hp hg hs hb h1 h2 h3' h4' ha hf =>
    obtain ⟨_, _, h4⟩ := (i.conns c x hx).snap _ _ _ _ _ hp
    have h3 := (i.conns c x hx).noMore (by simp [hp])
    have hord := order_front hg hs
    have hU : ∀ e ∈ s.front k g pre, e ∈ s.order := by rw [hord]; exact fun e he => List.mem_append_left _ he
    have hup := upTo_saw (s' := { s.setConn c (x.went ⟨(c, x.req, sec), o, free, k, s.gen, false⟩ r sec must nx) with
        segs := modifyAt s.segs k fun g => { g with reads := pre ++ ⟨(c, x.req, sec), r, l, t, false, o, nx, b, late⟩ :: post } }) hg hs rfl
    refine i.add (e := ⟨(c, x.req, sec), r, l, t, false, o, nx, b, late⟩) (U := s.front k g pre) (M := s.behind k post) hx h3
      (by intro q m; simp only [Conn.did, hp]) rfl ⟨rfl, rfl, rfl, rfl⟩ hord ?_ hb (h4.front i.nodup hU hb) ⟨rfl, rfl, rfl, hf⟩ ?_ rfl ⟨rfl, rfl⟩ rfl rfl ?_ (by simp [C.last, length_modifyAt]) ?_
    · rcases hup (max k s.last) with ⟨_, _⟩ | ⟨_, m, hm, hu⟩
      · omega
      · rw [upTo_last s (by omega), hord, List.append_cancel_left_eq] at hm
        rw [upTo_last _ (by simp only [C.last, length_modifyAt]; omega), ← hm] at hu
        exact hu
    · exact ⟨_, by rw [getElem?_modifyAt]; simp [hg]; rfl, by simp [Seg.execs]⟩
    · intro j a ha'
      rcases hup j with ⟨_, h⟩ | ⟨_, m, h5, h6⟩
      · exact h.symm ▸ ha'
      · refine h6.symm ▸ ?_
        rw [h5] at ha'; simp only [List.mem_append, List.mem_cons] at ha' ⊢; grind
    · intro j g₀ hj
      by_cases hjk : k = j
      · subst hjk
        rw [hg] at hj; cases hj
        exact ⟨_, by rw [getElem?_modifyAt]; simp [hg]; rfl, by simp only [Seg.execs, hs]; grind⟩
      · exact ⟨g₀, by rw [getElem?_modifyAt]; simp [hjk, hj], fun _ h => h⟩
  case commit c x r l sec k₀ b g t late d o nx must hx hp hg h1 h2' h4' ha =>
    obtain ⟨h5, h6, h4⟩ := (i.conns c x hx).snap _ _ _ _ _ hp
    have h3 := (i.conns c x hx).noMore (by simp [hp])
    have ne := n.ne
    have hlen : s.segs.length = s.last + 1 := by simp only [C.last]; omega
    have hb : ∀ i ∈ b, ∃ a ∈ s.order, a.id = i := fun j hj => by obtain ⟨a, h7, h8⟩ := h6 j hj; exact ⟨a, order_sub _ a h7, h8⟩
    refine i.add (e := ⟨(c, x.req, sec), r, l, t, true, o, nx, b, late⟩) (U := s.order) (M := []) hx h3
      (by intro q m; simp only [Conn.did, hp]) rfl ⟨rfl, rfl, rfl, rfl⟩ (by simp) ?_ hb (h4.mono (order_sub _) fun _ h => h) ⟨rfl, rfl, rfl, by simp⟩ ?_ rfl ⟨rfl, rfl⟩ rfl rfl ?_ (by simp [C.last]) ?_
    · show flat (_ ++ _) = _
      rw [flat_append]; simp [flat, C.order, Seg.execs]
    · exact ⟨⟨d, some ⟨(c, x.req, sec), r, l, t, true, o, nx, b, late⟩, [], none⟩, by simp only [← hlen]; simp, by simp [Seg.execs]⟩
    · intro j a ha'
      rcases upTo_snoc (s' := { s.setConn c (x.went ⟨(c, x.req, sec), o, false, s.last + 1, s.gen, false⟩ r sec must nx) with
        segs := s.segs ++ [⟨d, some ⟨(c, x.req, sec), r, l, t, true, o, nx, b, late⟩, [], none⟩] }) ne rfl j with ⟨_, h⟩ | ⟨_, h⟩
      · exact h.symm ▸ ha'
      · exact h.symm ▸ List.mem_append_left _ (order_sub j a ha')
    · intro j g₀ hj
      have hjl : j < s.segs.length := by grind
      exact ⟨g₀, by simp only [List.getElem?_append_left hjl]; exact hj, fun _ h => h⟩
  case leave c x w rest hx hq hv =>
    have hwo := ((i.conns c x hx).waits w (by simp [hq])).2
    refine i.queue hx hq rfl ⟨rfl, rfl, .inl rfl⟩ rfl rfl ⟨rfl, rfl⟩ (.inl ⟨?_, ?_, rfl, rfl, rfl⟩)
    · rcases hv with h | h | h
      · exact .inl h
      · exact .inr (.inl h.1)
      · exact .inr (.inr h.2)
    · rcases hv with h | h | h
      · exact hwo.free h
      · exact h.2
      · have h1 : w.gen < s.ends.length := by rw [n.gens]; have := hwo.gen; omega
        have h2 := n.endsLe (s.ends.getD w.gen 0) (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]; simp)
        omega
  case lost c x w rest hx hq hv =>
    refine i.queue hx hq rfl ⟨rfl, rfl, ?_⟩ rfl rfl ⟨rfl, rfl⟩ (.inr ⟨?_, rfl, rfl, by intro h; simp [h]⟩)
    · cases w.more <;> simp
    · simp only [Wait.alive, not_or]
      refine ⟨by simp [hv.1], hv.2.1, by omega⟩
  case refuse c x sec hx hp hq =>
    refine i.idle (y := { x with phase := .idle }) hx rfl ⟨rfl, rfl, .inr rfl⟩ (by simp [hq]) ?_
    intro j hj
    rcases List.mem_append.mp hj with hj | hj
    · exact .inl hj
    · simp only [List.mem_singleton] at hj; subst hj; exact .inr ⟨hp, rfl⟩
  case hangup c x hx => exact i.idle (y := { x with phase := .idle, queue := [] }) hx rfl ⟨rfl, rfl, .inl rfl⟩ (by simp) fun j hj => .inl hj
  case tick n h =>
    exact i.grow (.sameSegs (fun _ h => h) (Nat.le_refl _) ⟨rfl, rfl⟩ rfl (Past.same rfl)) rfl rfl (fun _ h => .inl h) (fun _ _ h => .inl h)
  case stored m h =>
    exact i.grow (.sameSegs (fun _ h => h) h.1 ⟨rfl, rfl⟩ rfl (Past.same rfl)) rfl rfl (fun _ h => .inl h) (fun _ _ h => .inl h)
  case back hback =>
    have hup : ∀ j, ({ s with segs := s.segs.take (s.cur + 1), gen := s.gen + 1, ends := s.ends ++ [s.cur] } : C R D L O).upTo j = s.upTo (min j s.cur) := upTo_cut rfl
    have hcl := n.cur
    have hget : ∀ (j : Nat) (g : Seg R D L O), s.segs[j]? = some g → j ≤ s.cur → (s.segs.take (s.cur + 1))[j]? = some g := by
      intro j g hg hj; rw [List.getElem?_take]; simp [hg]; omega
    refine i.cut hup ?_ ⟨Nat.le_refl _, Nat.le_refl _⟩ rfl rfl (Past.same rfl) ?_
    · refine ⟨flat (s.segs.drop (s.cur + 1)), ?_⟩
      show flat s.segs = flat _ ++ _
      rw [← flat_append, List.take_append_drop]
    · intro c y hy
      have iy := i.conns c y hy
      have halive : ∀ w ∈ y.queue, w.alive { s with segs := s.segs.take (s.cur + 1), gen := s.gen + 1, ends := s.ends ++ [s.cur] } → w.alive s ∧ w.k ≤ s.cur := by
        intro w hw ha
        have hwo := (iy.waits w hw).2
        rcases ha with h | h | h
        · exact ⟨.inl h, hwo.free h⟩
        · have := hwo.gen; simp only at h; omega
        · simp only at h
          by_cases h1 : w.gen = s.gen
          · rw [h1, ← n.gens, getD_snoc] at h
            simp at h
            exact ⟨.inr (.inl h1), h⟩
          · have h2 : w.gen < s.ends.length := by rw [n.gens]; have := hwo.gen; omega
            rw [getD_snoc, ite_eq_left h2] at h
            have h3 := n.endsLe (s.ends.getD w.gen 0) (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]; simp)
            exact ⟨.inr (.inr h), by omega⟩
      refine ⟨iy.ids, fun w hw => ?_, ?_, ?_, ?_, iy.locked⟩
      · obtain ⟨h1, hwo⟩ := iy.waits w hw
        refine ⟨h1, hwo.past, by have := hwo.gen; simp only; omega, hwo.free, hwo.fresh, ?_, ?_⟩
        · intro ha
          obtain ⟨h2, h3⟩ := halive w hw ha
          obtain ⟨g, e, h4, h5, h6⟩ := hwo.there h2
          exact ⟨g, e, hget _ _ h4 h3, h5, h6⟩
        · intro ha e he
          have he : e ∈ s.upTo s.cur := he
          by_cases h2 : w.alive s
          · have h3 : s.cur < w.k := by
              refine Nat.lt_of_not_le fun h3 => ha ?_
              rcases h2 with h | h | h
              · exact .inl h
              · refine .inr (.inr ?_)
                simp only
                rw [h, ← n.gens, getD_snoc]; simpa using h3
              · by_cases h4 : w.gen < s.ends.length
                · refine .inr (.inr ?_); simp only; rw [getD_snoc, ite_eq_left h4]; exact h
                · have := hwo.gen; have := n.gens
                  refine .inr (.inr ?_)
                  simp only
                  rw [show w.gen = s.ends.length by omega, getD_snoc]; simpa using h3
            obtain ⟨g, a, h4, h5, h6, _⟩ := hwo.there h2
            rw [← h6]
            exact gone_after_cut i.nodup h3 h4 h5 e he
          · exact hwo.gone h2 e (order_sub _ e he)
      · intro w hw hm
        obtain ⟨r, l, n', must, clk, h1, h2, h3⟩ := iy.more w hw hm
        refine ⟨r, l, n', must, clk, h1, h2, fun ha => ?_⟩
        obtain ⟨h7, h8⟩ := halive w hw ha
        obtain ⟨g, h9, h10⟩ := h3 h7
        exact ⟨g, hget _ _ h9 h8, h10⟩
      · intro r l sec must clk hp
        refine (iy.ready r l sec must clk hp).imp id fun h => ?_
        rw [hup, Nat.min_self]; exact h
      · intro r l sec k' b hp
        obtain ⟨_, h3, h4⟩ := iy.snap r l sec k' b hp
        have h2 := hback c y r l sec k' b hy hp
        rw [hup, Nat.min_eq_left h2]
        refine ⟨?_, h3, h4⟩
        have := n.ne
        simp only [C.last, List.length_take] at hcl ⊢; omega
  case restart m h =>
    refine i.cut (upTo_cut rfl) ?_ ⟨h.1, Nat.le_refl _⟩ rfl rfl ?_ ?_
    · refine ⟨flat (s.segs.drop (m + 1)), ?_⟩
      show flat s.segs = flat _ ++ _
      rw [← flat_append, List.take_append_drop]
    · intro j ⟨y, hy, hd⟩
      refine ⟨{ y with phase := .idle, queue := [] }, by simp [hy], ?_⟩
      simp only [Conn.did] at hd ⊢; grind
    · intro c y hy
      obtain ⟨z, _, rfl⟩ : ∃ z, s.conns[c]? = some z ∧ { z with phase := .idle, queue := [] } = y := by simpa using hy
      exact ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩

/-! ## Nothing runs that nobody asked for -/

def Phase.route? : Phase R L → Option R
  | .idle => none
  | .ready r _ _ _ _ | .snap r _ _ _ _ | .locked r _ _ _ _ _ _ => some r

def Asks (todo : List (List R)) (c q : Nat) (r : R) : Prop := ∃ rs, todo[c]? = some rs ∧ 0 < q ∧ rs[q - 1]? = some r

structure Asked (todo : List (List R)) (s : C R D L O) : Prop where
  order : ∀ e ∈ s.order, Asks todo e.id.1 e.id.2.1 e.r
  conns : ∀ (c : Nat) (x : Conn R L O), s.conns[c]? = some x → (∃ rs, todo[c]? = some rs ∧ rs.drop x.req = x.todo ∧ x.req ≤ rs.length) ∧ ∀ r, x.phase.route? = some r → Asks todo c x.req r

theorem Asked.move {todo : List (List R)} {s s' : C R D L O} (i : Asked todo s) (h : Move p s s') : Asked todo s' := by
  have set : ∀ {c : Nat} {x y : Conn R L O}, s.conns[c]? = some x → ((∃ rs, todo[c]? = some rs ∧ rs.drop y.req = y.todo ∧ y.req ≤ rs.length) ∧ ∀ r, y.phase.route? = some r → Asks todo c y.req r) →
      ∀ (c' : Nat) (z : Conn R L O), (s.conns.set c y)[c']? = some z → (∃ rs, todo[c']? = some rs ∧ rs.drop z.req = z.todo ∧ z.req ≤ rs.length) ∧ ∀ r, z.phase.route? = some r → Asks todo c' z.req r := by
    intro c x y hx hy c' z hz
    by_cases hc : c = c'
    · subst hc
      have : c < s.conns.length := by grind
      rw [List.getElem?_set] at hz; simp only [this, ite_true, Option.some.injEq] at hz; subst hz; exact hy
    · rw [List.getElem?_set_ne hc] at hz; exact i.conns c' z hz
  constructor
  · rcases h.order with h1 | ⟨c, x, r, l, sec, k, b, e, hx, hp, h1, h2, _, _, _, h3⟩
    · exact fun e he => i.order e (h1 e he)
    · intro a ha
      rcases h3 a ha with h | h
      · exact i.order a h
      · subst h
        rw [h1, h2]
        exact (i.conns c x hx).2 r (by simp [hp, Phase.route?])
  · cases h
    case start c x r rest hx hp ht must =>
      obtain ⟨⟨rs, h1, h2, _⟩, _⟩ := i.conns c x hx
      rw [ht] at h2
      have h3 : rs[x.req]? = some r := by have := congrArg (·[0]?) h2; simpa using this
      refine set hx ⟨⟨rs, h1, ?_, (List.getElem?_eq_some_iff.mp h3).1⟩, ?_⟩
      · have := congrArg (List.drop 1) h2; simpa [List.drop_drop, Nat.add_comm] using this
      · intro r' hr; simp only [Phase.route?, Option.some.injEq] at hr; subst hr
        exact ⟨rs, h1, by simp, by simpa using h3⟩
    case begin c x r l sec must clk k hx hp hk hq hw =>
      have h1 := i.conns c x hx
      exact set hx ⟨h1.1, fun r' hr => h1.2 r' (by simpa [Phase.route?, hp] using hr)⟩
    case again c x r l k b hx hp must =>
      have h1 := i.conns c x hx
      exact set hx ⟨h1.1, fun r' hr => h1.2 r' (by simpa [Phase.route?, hp] using hr)⟩
    case saw c x r l sec k₀ b k g t late pre post o nx free must hx hp hg hs hb h1 h2 h3 h4' ha hf =>
      have h1 := i.conns c x hx
      refine set hx ⟨by simpa [Conn.went] using h1.1, fun r' hr => ?_⟩
      have := h1.2 r (by simp [Phase.route?, hp])
      cases nx <;> simp [Conn.went, Phase.route?] at hr ⊢
      subst hr; exact this
    case commit c x r l sec k₀ b g t late d o nx must hx hp hg h1 h2 h4' ha =>
      have h1 := i.conns c x hx
      refine set hx ⟨by simpa [Conn.went] using h1.1, fun r' hr => ?_⟩
      have := h1.2 r (by simp [Phase.route?, hp])
      cases nx <;> simp [Conn.went, Phase.route?] at hr ⊢
      subst hr; exact this
    case leave c x w rest hx hq hv => exact set hx (i.conns c x hx)
    case lost c x w rest hx hq hv =>
      have h1 := i.conns c x hx
      refine set hx ⟨h1.1, fun r' hr => h1.2 r' ?_⟩
      split at hr
      · simp [Phase.route?] at hr
      · exact hr
    case refuse c x sec hx hp hq => exact set hx ⟨(i.conns c x hx).1, by simp [Phase.route?]⟩
    case hangup c x hx => exact set hx ⟨(i.conns c x hx).1, by simp [Phase.route?]⟩
    case restart m h =>
      intro c y hy
      obtain ⟨z, hz, rfl⟩ : ∃ z, s.conns[c]? = some z ∧ { z with phase := .idle, queue := [] } = y := by simpa using hy
      exact ⟨(i.conns c z hz).1, by simp [Phase.route?]⟩
    all_goals exact i.conns

/-! ## The theorem of the core -/

structure Inv (p : Prog R D L O) (d₀ : D) (todo : List (List R)) (s : C R D L O) : Prop where
  nums : Nums s
  serial : SerialOk p d₀ s
  clock : s.order.Pairwise fun a b => a.t ≤ b.t
  ahead : ∀ e ∈ s.order, e.t ≤ s.now ∧ e.clk ≤ s.now
  told : Told p s
  asked : Asked todo s
  line : Line s
  sent : Sent s

def C.init (d : D) (todo : List (List R)) : C R D L O :=
  { now := 0, segs := [⟨d, none, [], none⟩], cur := 0, gen := 0, ends := [], conns := todo.map fun t => ⟨t, 0, .idle, []⟩, delivered := [], refused := [] }

theorem Inv.init (d₀ : D) (todo : List (List R)) : Inv p d₀ todo (C.init d₀ todo) where
  nums := by constructor <;> simp [C.init]
  serial := by
    constructor
    · intro k g h
      cases k with
      | zero => simp only [C.init, List.getElem?_cons_zero, Option.some.injEq] at h; subst h; simp [C.init, C.upTo, flat, Seg.execs, Serial]
      | succ k => simp [C.init] at h
    · simp [C.init]
  clock := by simp [C.init, C.order, Seg.execs]
  ahead := by simp [C.init, C.order, Seg.execs]
  told := by
    constructor <;> simp [C.init, C.order, Seg.execs, Orderly]
    intro c x _
    exact ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
  asked := by
    constructor
    · simp [C.init, C.order, Seg.execs]
    · intro c x hx
      obtain ⟨t, ht, rfl⟩ : ∃ t, todo[c]? = some t ∧ (⟨t, 0, .idle, []⟩ : Conn R L O) = x := by simpa [C.init] using hx
      exact ⟨⟨t, ht, rfl, Nat.zero_le _⟩, by simp [Phase.route?]⟩
  line := by
    constructor <;> simp [C.init, C.answered]
    intro c x _
    exact ⟨by simp, by simp, by simp, by simp [Phase.sec?]⟩
  sent := by
    constructor
    · intro c x hx
      obtain ⟨t, _, rfl⟩ : ∃ t, todo[c]? = some t ∧ (⟨t, 0, .idle, []⟩ : Conn R L O) = x := by simpa [C.init] using hx
      simp
    · simp [C.init, C.order, Seg.execs]

theorem Inv.move {d₀ : D} {todo : List (List R)} {s s' : C R D L O} (i : Inv p d₀ todo s) (m : Move p s s') : Inv p d₀ todo s' :=
  ⟨i.nums.move m, i.serial.move i.nums m, clock_move i.clock m, ahead_move i.ahead m, i.told.move i.nums m, i.asked.move m, i.line.move m, i.sent.move m⟩

theorem Inv.moves {d₀ : D} {todo : List (List R)} {s s' : C R D L O} (i : Inv p d₀ todo s) (m : Moves p s s') : Inv p d₀ todo s' := by
  induction m with
  | refl => exact i
  | step _ m ih => exact ih.move m

theorem Inv.right {d₀ : D} {todo : List (List R)} {s : C R D L O} (i : Inv p d₀ todo s) : Right p d₀ todo s where
  serial := by
    have hl : s.last < s.segs.length := by have := i.nums.ne; simp only [C.last]; omega
    have hg := List.getElem?_eq_getElem hl
    refine ⟨_, by rw [hg]; rfl, ?_⟩
    have := i.serial.at_ _ _ hg
    rwa [upTo_last s (Nat.le_refl _)] at this
  asked := by
    refine ⟨i.asked.order, fun j hj => ?_⟩
    obtain ⟨x, hx, hd⟩ := i.told.pastR j hj
    obtain ⟨⟨rs, h1, _, h2⟩, _⟩ := i.asked.conns j.1 x hx
    refine ⟨rs, h1, i.line.pos j (List.mem_append_right _ hj), ?_⟩
    simp only [Conn.did] at hd; omega
  orderly := i.told.orderly
  sent := by
    intro e he n hn
    have ho := i.told.orderly
    obtain ⟨A, B, hAB⟩ := List.append_of_mem he
    rw [hAB, Orderly.append] at ho
    have hg := ho.2.2.1
    rw [hn] at hg
    exact i.sent.order e he (by omega) _ hg.1
  clock := ⟨i.clock, i.ahead⟩
  told d hd := by
    obtain ⟨e, h1, h2⟩ := i.told.delivered d hd
    exact ⟨e, order_sub _ e h1, h2⟩
  once := ⟨i.line.once, i.told.nodup⟩
  refused := i.told.refused

/-- **The core.** Whatever respects `Move`, behaves as one thread that never forgets what somebody has seen. -/
theorem core {d₀ : D} {todo : List (List R)} {s : C R D L O} (h : Moves p (C.init d₀ todo) s) : Right p d₀ todo s := ((Inv.init d₀ todo).moves h).right

/-! ## What a client can observe -/

theorem Move.answered {s s' : C R D L O} (m : Move p s s') : ∀ j ∈ s.answered, j ∈ s'.answered := by
  intro j hj
  cases m <;> first | exact hj | (simp only [C.answered, C.setConn, List.map_append, List.mem_append] at hj ⊢; grind)

theorem in_order_step {d₀ : D} {todo : List (List R)} {s s' : C R D L O} (h : Moves p (C.init d₀ todo) s) (m : Move p s s') {i j : Id} (hj : j ∈ s.answered)
    (hi : i ∈ s'.answered) (hn : i ∉ s.answered) (hc : j.1 = i.1) : j.lt i := by
  have l := ((Inv.init d₀ todo).moves h).line
  cases m <;> try exact absurd hi hn
  case leave c x w rest hx hq hv =>
    simp only [C.answered, C.setConn, List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton] at hi hn
    have : i = w.id := by grind
    subst this
    exact ((l.conns c x hx).done j hj (hc.trans ((l.conns c x hx).waits w (by simp [hq])).1)).2.1 w (by simp [hq])
  case lost c x w rest hx hq hv =>
    simp only [C.answered, C.setConn, List.mem_append, List.mem_singleton] at hi hn
    have : i = w.id := by grind
    subst this
    exact ((l.conns c x hx).done j hj (hc.trans ((l.conns c x hx).waits w (by simp [hq])).1)).2.1 w (by simp [hq])
  case refuse c x sec hx hp hq =>
    simp only [C.answered, C.setConn, List.mem_append, List.mem_singleton] at hi hn
    have : i = (c, x.req, sec) := by grind
    subst this
    exact ((l.conns c x hx).done j hj hc).2.2 sec hp

/-- **The answers of a connection leave in the order of its requests**, outputs, 500 and 503 alike: what is answered later belongs to a later request, or to a
later section of the same one, than all that was answered on this connection before. -/
theorem in_order {d₀ : D} {todo : List (List R)} {s s' : C R D L O} (h : Moves p (C.init d₀ todo) s) (m : Moves p s s') {i j : Id} (hj : j ∈ s.answered)
    (hi : i ∈ s'.answered) (hn : i ∉ s.answered) (hc : j.1 = i.1) : j.lt i := by
  have all : Moves p (C.init d₀ todo) s' ∧ j ∈ s'.answered ∧ (i ∈ s'.answered → j.lt i) := by
    clear hi
    induction m with
    | refl => exact ⟨h, hj, fun hi => absurd hi hn⟩
    | @step s₂ s₃ _ m ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      refine ⟨.step h1 m, m.answered j h2, fun hi => ?_⟩
      by_cases hi' : i ∈ s₂.answered
      · exact h3 hi'
      · exact in_order_step h1 m h2 hi hi' hc
  exact all.2.2 hi

theorem Told.begun {s : C R D L O} (t : Told p s) {e : Exec R L O} (he : e ∈ s.order) : ¬ s.yet e.id := by
  rintro ⟨z, h3, h4⟩
  obtain ⟨x, h1, h2⟩ := t.past e he
  rw [h1] at h3; cases h3
  rcases h4 with h4 | ⟨h4, n, h5, h6⟩
  · simp only [Conn.did] at h2; omega
  · cases hp : z.phase <;> simp [hp, Phase.next?] at h5 <;> simp only [Conn.did, hp] at h2 <;> omega

/-- What has left stays in the order as it is. -/
theorem stays {d₀ : D} {todo : List (List R)} {s s' : C R D L O} (h : Moves p (C.init d₀ todo) s) (m : Moves p s s') {e : Exec R L O} (he : e ∈ s.order) (hd : e.id ∈ s.delivered.map (·.1)) :
    e ∈ s'.order ∧ e.id ∈ s'.delivered.map (·.1) := by
  induction m with
  | refl => exact ⟨he, hd⟩
  | @step s₂ s₃ m' m ih =>
    have t := (((Inv.init d₀ todo).moves h).moves m').told
    have t' := (((Inv.init d₀ todo).moves h).moves (m'.step m)).told
    have hd' : e.id ∈ s₃.delivered.map (·.1) := by
      have := ih.2
      cases m <;> first | exact this | (simp only [List.map_append, List.mem_append]; exact .inl this)
    obtain ⟨d, h1, h2⟩ := List.mem_map.mp hd'
    obtain ⟨a, h3, h4, _⟩ := t'.delivered d h1
    have h3 := order_sub _ a h3
    suffices a = e by subst this; exact ⟨h3, hd'⟩
    have old : a ∈ s₂.order → a = e := fun h => eq_of_id t.nodup h ih.1 (h4.trans h2)
    rcases m.order with h5 | ⟨c, x, r, l, sec, k, b, n, hx, hp, h5, _, _, _, _, h6⟩
    · exact old (h5 a h3)
    · rcases h6 a h3 with h7 | h7
      · exact old h7
      · obtain ⟨z, h8, h9⟩ := t.past e ih.1
        rw [← h2, ← h4, h7, h5] at h8 h9
        rw [hx] at h8; cases h8
        simp only [Conn.did, hp] at h9; omega

/-- What was known in state `s₁` (what had left) is behind no section that began later. -/
structure Later (s₁ : C R D L O) (s : C R D L O) : Prop where
  del : ∀ i ∈ s₁.delivered.map (·.1), i ∈ s.delivered.map (·.1)
  conns : ∀ (c : Nat) (x₁ : Conn R L O), s₁.conns[c]? = some x₁ → ∃ x, s.conns[c]? = some x ∧ x₁.req ≤ x.req ∧
    (∀ r l sec k b, x.phase = .snap r l sec k b → s₁.yet (c, x.req, sec) → ∀ i ∈ s₁.delivered.map (·.1), i ∈ b)
  order : ∀ e ∈ s.order, s₁.yet e.id → ∀ i ∈ s₁.delivered.map (·.1), i ∈ e.before

theorem Later.move {s₁ s s' : C R D L O} (i : Later s₁ s) (h : Move p s s') : Later s₁ s' := by
  have set : ∀ {c : Nat} {x y : Conn R L O}, s.conns[c]? = some x → x.req ≤ y.req →
      (∀ r l sec k b, y.phase = .snap r l sec k b → (x.phase = .snap r l sec k b ∧ y.req = x.req) ∨ ∀ j ∈ s.delivered.map (·.1), j ∈ b) →
      ∀ (c' : Nat) (x₁ : Conn R L O), s₁.conns[c']? = some x₁ → ∃ z, (s.conns.set c y)[c']? = some z ∧ x₁.req ≤ z.req ∧
        (∀ r l sec k b, z.phase = .snap r l sec k b → s₁.yet (c', z.req, sec) → ∀ i ∈ s₁.delivered.map (·.1), i ∈ b) := by
    intro c x y hx hr hy c' x₁ h1
    obtain ⟨z, h2, h3, h4⟩ := i.conns c' x₁ h1
    by_cases hc : c = c'
    · subst hc
      rw [hx] at h2; cases h2
      have : c < s.conns.length := by grind
      refine ⟨y, by rw [List.getElem?_set]; simp [this], by omega, fun r l sec k b h6 h5 => ?_⟩
      rcases hy r l sec k b h6 with ⟨h7, h8⟩ | h7
      · exact h4 r l sec k b h7 (h8 ▸ h5)
      · exact fun j hj => h7 j (i.del j hj)
    · exact ⟨z, by rw [List.getElem?_set_ne hc]; exact h2, h3, h4⟩
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    have := i.del j hj
    cases h <;> first | exact this | (simp only [List.map_append, List.mem_append]; exact .inl this)
  · cases h
    case start hx hp ht must => exact set hx (by simp) (by simp)
    case begin hx hp hk hq hw => exact set hx (Nat.le_refl _) (by intro r l sec k b h; cases h; exact .inr fun j hj => List.mem_append_left _ hj)
    case again hx hp must => exact set hx (Nat.le_refl _) (by simp)
    case saw nx _ _ hx hp hg hs hb h1 h2 h3 h4' ha hf => exact set hx (Nat.le_refl _) (by cases nx <;> simp [Conn.went])
    case commit nx _ hx hp hg h1 h2 h4' ha => exact set hx (Nat.le_refl _) (by cases nx <;> simp [Conn.went])
    case leave hx hq hv => exact set hx (Nat.le_refl _) (fun _ _ _ _ _ h => .inl ⟨h, rfl⟩)
    case lost hx hq hv => exact set hx (Nat.le_refl _) (by intro r l sec k b h; split at h <;> simp_all)
    case refuse hx hp hq => exact set hx (Nat.le_refl _) (by simp)
    case hangup hx => exact set hx (Nat.le_refl _) (by simp)
    case restart m h =>
      intro c x₁ h1
      obtain ⟨z, h2, h3, _⟩ := i.conns c x₁ h1
      exact ⟨{ z with phase := .idle, queue := [] }, by simp [h2], h3, by simp⟩
    all_goals exact i.conns
  · rcases h.order with h1 | ⟨c, x, r, l, sec, k, b, e, hx, hp, h1, h2, hb, _, _, h3⟩
    · exact fun e he => i.order e (h1 e he)
    · intro a ha
      rcases h3 a ha with h | h
      · exact i.order a h
      · subst h
        rw [h1, hb]
        intro h5
        obtain ⟨x₁, h4, _⟩ := id h5
        obtain ⟨z, h6, _, h7⟩ := i.conns c x₁ h4
        rw [hx] at h6; cases h6
        exact h7 r l sec k b hp h5

/-- **A client cannot tell it from one thread.** If something (section `i`: an answer, an event, a request to another service) had left
the service in state `s₁`, and section `e` had not begun then, then `i` stands before `e` in the order of `Right.serial`, whatever happens
between. A client that sends a request after it, or another one, has got an answer is such a case, and so is a stream that goes on after
its wait. -/
theorem real_time {d₀ : D} {todo : List (List R)} {s₁ s₂ : C R D L O} (h₁ : Moves p (C.init d₀ todo) s₁) (h₂ : Moves p s₁ s₂)
    {i : Id} (hi : i ∈ s₁.delivered.map (·.1)) {e : Exec R L O} (he : e ∈ s₂.order) (hy : s₁.yet e.id) : ∃ before after a, s₂.order = before ++ e :: after ∧ a ∈ before ∧ a.id = i := by
  have l : Later s₁ s₂ := by
    clear he
    induction h₂ with
    | refl =>
      refine ⟨fun _ h => h, fun c x h => ⟨x, h, Nat.le_refl _, ?_⟩, ?_⟩
      · rintro r l sec k b hp ⟨z, h3, h4⟩
        rw [h] at h3; cases h3
        simp [hp, Phase.next?] at h4; omega
      · exact fun e he hy => absurd hy (((Inv.init d₀ todo).moves h₁).told.begun he)
    | step _ m ih => exact ih.move m
  have ho := (((Inv.init d₀ todo).moves h₁).moves h₂).told.orderly
  obtain ⟨A, B, hAB⟩ := List.append_of_mem he
  have hb := l.order e he hy i hi
  rw [hAB, Orderly.append] at ho
  obtain ⟨a, ha, hai⟩ := ho.2.1 i hb
  exact ⟨A, B, a, hAB, by simpa using ha, hai⟩

/-- Answered, or computed and waiting on its connection. -/
def C.has (s : C R D L O) (i : Id) : Prop := i ∈ s.delivered.map (·.1) ∨ ∃ (x : Conn R L O), s.conns[i.1]? = some x ∧ i ∈ x.queue.map (·.id)

structure Piped (s : C R D L O) : Prop where
  order : ∀ e ∈ s.order, ∀ i, s.has i → i.1 = e.id.1 → i.2.1 < e.id.2.1 → i ∈ e.before
  snap : ∀ (c : Nat) (x : Conn R L O) r l sec k b, s.conns[c]? = some x → x.phase = .snap r l sec k b → ∀ i, s.has i → i.1 = c → i.2.1 < x.req → i ∈ b

theorem Piped.move {s s' : C R D L O} (t : Told p s) (i : Piped s) (h : Move p s s') : Piped s' := by
  -- what is new in `has` belongs to the request that runs
  have old : ∀ j, s'.has j → s.has j ∨ ∃ (x : Conn R L O), s.conns[j.1]? = some x ∧ j.2.1 = x.req ∧ ∃ r l sec k b, x.phase = .snap r l sec k b := by
    have set : ∀ {c : Nat} {x y : Conn R L O} {j : Id}, s.conns[c]? = some x → (∀ i ∈ y.queue.map (·.id), i ∈ x.queue.map (·.id) ∨ i.2.1 = x.req ∧ ∃ r l sec k b, x.phase = .snap r l sec k b) →
        (∃ (z : Conn R L O), (s.conns.set c y)[j.1]? = some z ∧ j ∈ z.queue.map (·.id)) → s.has j ∨ ∃ (x : Conn R L O), s.conns[j.1]? = some x ∧ j.2.1 = x.req ∧ ∃ r l sec k b, x.phase = .snap r l sec k b := by
      intro c x y j hx hy ⟨z, hz, hj⟩
      by_cases hc : c = j.1
      · subst hc
        have : j.1 < s.conns.length := by grind
        rw [List.getElem?_set] at hz; simp only [this, ite_true, Option.some.injEq] at hz; subst hz
        rcases hy j hj with h | h
        · exact .inl (.inr ⟨x, hx, h⟩)
        · exact .inr ⟨x, hx, h⟩
      · rw [List.getElem?_set_ne hc] at hz; exact .inl (.inr ⟨z, hz, hj⟩)
    intro j hj
    cases h
    case start hx hp ht must => exact hj.elim (fun h => .inl (.inl h)) (set hx fun _ h => .inl h)
    case begin hx hp hk hq hw => exact hj.elim (fun h => .inl (.inl h)) (set hx fun _ h => .inl h)
    case again hx hp must => exact hj.elim (fun h => .inl (.inl h)) (set hx fun _ h => .inl h)
    case saw hx hp hg hs hb h1 h2 h3 h4' ha hf =>
      refine hj.elim (fun h => .inl (.inl h)) (set hx fun i h => ?_)
      simp only [Conn.went, List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton] at h
      rcases h with h | h
      · exact .inl h
      · subst h; exact .inr ⟨rfl, _, _, _, _, _, hp⟩
    case commit hx hp hg h1 h2 h4' ha =>
      refine hj.elim (fun h => .inl (.inl h)) (set hx fun i h => ?_)
      simp only [Conn.went, List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton] at h
      rcases h with h | h
      · exact .inl h
      · subst h; exact .inr ⟨rfl, _, _, _, _, _, hp⟩
    case leave c x w rest hx hq hv =>
      rcases hj with h | h
      · simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton] at h
        rcases h with h | h
        · exact .inl (.inl h)
        · subst h
          have := ((t.conns c x hx).waits w (by simp [hq])).1
          exact .inl (.inr ⟨x, by rw [this]; exact hx, by simp [hq]⟩)
      · exact set hx (fun i h => .inl (by rw [hq]; exact List.mem_cons_of_mem _ h)) h
    case lost c x w rest hx hq hv => exact hj.elim (fun h => .inl (.inl h)) (set hx fun i h => .inl (by rw [hq]; exact List.mem_cons_of_mem _ h))
    case refuse hx hp hq => exact hj.elim (fun h => .inl (.inl h)) (set hx fun _ h => .inl h)
    case hangup hx => exact hj.elim (fun h => .inl (.inl h)) (set hx fun i h => by simp at h)
    case restart m h =>
      rcases hj with h | ⟨z, hz, h⟩
      · exact .inl (.inl h)
      · obtain ⟨y, _, rfl⟩ : ∃ y, s.conns[j.1]? = some y ∧ { y with phase := .idle, queue := [] } = z := by simpa using hz
        simp at h
    all_goals exact .inl hj
  have past : ∀ e ∈ s.order, ∀ (x : Conn R L O), s.conns[e.id.1]? = some x → e.id.2.1 ≤ x.req := by
    intro e he x hx
    obtain ⟨y, hy, hd⟩ := t.past e he
    rw [hx] at hy; cases hy
    simp only [Conn.did] at hd; omega
  constructor
  · have keep : ∀ e ∈ s.order, ∀ j, s'.has j → j.1 = e.id.1 → j.2.1 < e.id.2.1 → j ∈ e.before := by
      intro e he j hj h1 h2
      rcases old j hj with h | ⟨x, hx, h, _⟩
      · exact i.order e he j h h1 h2
      · have := past e he x (h1 ▸ hx); omega
    rcases h.order with h1 | ⟨c, x, r, l, sec, k, b, e, hx, hp, h1, _, hb, _, _, h3⟩
    · exact fun e he => keep e (h1 e he)
    · intro a ha j hj h4 h5
      rcases h3 a ha with h | h
      · exact keep a h j hj h4 h5
      · subst h
        rw [h1] at h4 h5
        rw [hb]
        rcases old j hj with h | ⟨y, hy, h, _⟩
        · exact i.snap c x r l sec k b hx hp j h h4 h5
        · simp only at h4 h5; rw [h4, hx] at hy; cases hy; omega
  · intro c y r l sec k b hy hp j hj h1 h2
    have keep : ∀ x : Conn R L O, s.conns[c]? = some x → x.req = y.req → x.phase = .snap r l sec k b → j ∈ b := by
      intro x hx hr hp'
      rcases old j hj with h | ⟨z, hz, h, _⟩
      · exact i.snap c x r l sec k b hx hp' j h h1 (by omega)
      · rw [h1, hx] at hz; cases hz; omega
    have set : ∀ {c' : Nat} {x y' : Conn R L O}, s.conns[c']? = some x → (s.conns.set c' y')[c]? = some y →
        (y'.phase = .snap r l sec k b → x.req = y'.req ∧ x.phase = .snap r l sec k b) → j ∈ b := by
      intro c' x y' hx hy' h
      by_cases hc : c' = c
      · subst hc
        have : c' < s.conns.length := by grind
        rw [List.getElem?_set] at hy'; simp only [this, ite_true, Option.some.injEq] at hy'; subst hy'
        exact keep x hx (h hp).1 (h hp).2
      · rw [List.getElem?_set_ne hc] at hy'; exact keep y hy' rfl hp
    cases h
    case start hx hp' ht must => exact set hx hy (by simp)
    case begin c' x r' l' sec' must clk k' hx hp' hk hq hw =>
      by_cases hc : c' = c
      · subst hc
        have : c' < s.conns.length := by grind
        simp only [C.setConn, List.getElem?_set, this, ite_true, Option.some.injEq] at hy
        subst hy
        cases hp
        rcases hj with h | ⟨z, hz, h⟩
        · exact List.mem_append_left _ h
        · simp only [C.setConn, h1, List.getElem?_set, this, ite_true, Option.some.injEq] at hz
          subst hz
          exact List.mem_append_right _ h
      · exact keep y (by rw [← List.getElem?_set_ne hc]; exact hy) rfl hp
    case again hx hp' must => exact set hx hy (by simp)
    case saw nx _ _ hx hp' hg hs hb h1 h2 h3 h4' ha hf => exact set hx hy (by cases nx <;> simp [Conn.went])
    case commit nx _ hx hp' hg h1 h2 h4' ha => exact set hx hy (by cases nx <;> simp [Conn.went])
    case leave hx hq hv => exact set hx hy (fun h => ⟨rfl, h⟩)
    case lost hx hq hv => exact set hx hy (by intro h; split at h <;> simp_all)
    case refuse hx hp' hq => exact set hx hy (by simp)
    case hangup hx => exact set hx hy (by simp)
    case restart m h =>
      obtain ⟨z, _, rfl⟩ : ∃ z, s.conns[c]? = some z ∧ { z with phase := .idle, queue := [] } = y := by simpa using hy
      simp at hp
    all_goals exact keep y hy rfl hp

/-- **Requests that are sent on one connection without waiting for the answers take effect in their order:** if section `i` belongs to an earlier
request of the same connection than `e` and its output has arrived, it stands before `e`. -/
theorem same_connection {d₀ : D} {todo : List (List R)} {s : C R D L O} (h : Moves p (C.init d₀ todo) s) {i : Id} (hi : i ∈ s.delivered.map (·.1))
    {e : Exec R L O} (he : e ∈ s.order) (hc : i.1 = e.id.1) (hq : i.2.1 < e.id.2.1) : ∃ before after a, s.order = before ++ e :: after ∧ a ∈ before ∧ a.id = i := by
  have hp : Piped s := by
    clear hi he hc hq
    induction h with
    | refl => constructor <;> simp [C.init, C.order, Seg.execs]; intro c x r l sec k b t _ h; subst h; simp
    | step h m ih => exact ih.move ((Inv.init d₀ todo).moves h).told m
  have ho := ((Inv.init d₀ todo).moves h).told.orderly
  obtain ⟨A, B, hAB⟩ := List.append_of_mem he
  rw [hAB, Orderly.append] at ho
  obtain ⟨a, ha, hai⟩ := ho.2.1 i (hp.order e he i (.inl hi) hc hq)
  exact ⟨A, B, a, hAB, by simpa using ha, hai⟩

end Cores

#print axioms Cores.core
#print axioms Cores.in_order
#print axioms Cores.real_time
#print axioms Cores.same_connection
