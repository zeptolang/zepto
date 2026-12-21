import Clock
/-!
# What clients were told, and in which order
-/
namespace Cores
variable {R D L O : Type}

/-- Where a section of a route begins: at the start of the route, or where the section before it, one of `seen`, went on. -/
def Goes (p : Prog R D L O) (seen : List (Exec R L O)) (c q : Nat) (r : R) (l : L) : Nat → Prop
  | 0 => l = p.start r
  | n + 1 => ∃ a ∈ seen, a.id = (c, q, n) ∧ a.r = r ∧ a.next = some l

theorem Goes.mono {p : Prog R D L O} {a b : List (Exec R L O)} {c q r l n} (h : ∀ e ∈ a, e ∈ b) (g : Goes p a c q r l n) : Goes p b c q r l n := by
  cases n with
  | zero => exact g
  | succ n => obtain ⟨e, h1, h2⟩ := g; exact ⟨e, h _ h1, h2⟩

/-- An order that clients can observe: whatever had left the service when a section began stands before it, and so does the
section of the same route before it. `seen`: what stands before the list. -/
def Orderly (p : Prog R D L O) (seen : List (Exec R L O)) : List (Exec R L O) → Prop
  | [] => True
  | e :: es => (∀ i ∈ e.before, ∃ a ∈ seen, a.id = i) ∧ Goes p seen e.id.1 e.id.2.1 e.r e.l e.id.2.2 ∧ Orderly p (seen ++ [e]) es

theorem Orderly.mono {p : Prog R D L O} {l a b : List (Exec R L O)} (h : ∀ e ∈ a, e ∈ b) (o : Orderly p a l) : Orderly p b l := by
  induction l generalizing a b with
  | nil => trivial
  | cons e l ih =>
    obtain ⟨h1, h2, h3⟩ := o
    refine ⟨fun i hi => ?_, h2.mono h, ih (by grind) h3⟩
    obtain ⟨x, hx, hi⟩ := h1 i hi
    exact ⟨x, h _ hx, hi⟩

theorem Orderly.append {p : Prog R D L O} {l l' a : List (Exec R L O)} : Orderly p a (l ++ l') ↔ Orderly p a l ∧ Orderly p (a ++ l) l' := by
  induction l generalizing a with
  | nil => simp [Orderly]
  | cons e l ih => simp only [List.cons_append, Orderly, ih, List.append_assoc, List.nil_append]; grind

/-- The section `n` of request `q` is over on this connection. -/
def Conn.did (x : Conn R L O) (q n : Nat) : Prop :=
  q < x.req ∨ q = x.req ∧ match x.phase with
    | .idle => True
    | .ready _ _ sec _ _ | .snap _ _ sec _ _ | .locked _ _ sec _ _ _ => n < sec

def Past (s : St R D L O) (i : Id) : Prop := ∃ x : Conn R L O, s.conns[i.1]? = some x ∧ x.did i.2.1 i.2.2

/-- What it has seen was not lost. -/
def Wait.alive (s : St R D L O) (w : Wait O) : Prop := w.free = true ∨ w.gen = s.gen ∨ w.k ≤ s.ends.getD w.gen 0

structure WaitOk (s : St R D L O) (w : Wait O) : Prop where
  past : Past s w.id
  gen : w.gen ≤ s.gen
  free : w.free = true → w.k ≤ s.cur
  fresh : ∀ d ∈ s.delivered, d.1 ≠ w.id
  there : w.alive s → ∃ g e, s.segs[w.k]? = some g ∧ e ∈ g.execs ∧ e.id = w.id ∧ e.out = w.out
  gone : ¬ w.alive s → ∀ e ∈ s.order, e.id ≠ w.id

structure ConnOk (p : Prog R D L O) (s : St R D L O) (c : Nat) (x : Conn R L O) : Prop where
  one : x.queue.length ≤ 1
  waits : ∀ w ∈ x.queue, w.id.1 = c ∧ WaitOk s w
  ready : ∀ r l sec must clk, x.phase = .ready r l sec must clk →
    (0 < sec → must = !p.reads r) ∧ (x.queue = [] → Goes p (s.upTo s.cur) c x.req r l sec) ∧
    ∀ w ∈ x.queue, 0 < sec ∧ w.more = true ∧ (w.alive s → ∃ g, s.segs[w.k]? = some g ∧ Goes p g.execs c x.req r l sec)
  snap : ∀ r l sec k b, x.phase = .snap r l sec k b →
    x.queue = [] ∧ k ≤ s.cur ∧ (∀ i ∈ b, ∃ a ∈ s.upTo k, a.id = i) ∧ Goes p (s.upTo k) c x.req r l sec ∧ (0 < sec → p.reads r = true)
  locked : ∀ r l sec t0 clk b, x.phase = .locked r l sec t0 clk b →
    x.queue = [] ∧ (∀ i ∈ b, ∃ a ∈ s.order, a.id = i) ∧ Goes p s.order c x.req r l sec

structure Told (p : Prog R D L O) (s : St R D L O) : Prop where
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
structure Grow (s s' : St R D L O) : Prop where
  cur : s.cur ≤ s'.cur
  gen : s'.gen = s.gen ∧ s'.ends = s.ends
  upTo : ∀ j, ∀ e ∈ s.upTo j, e ∈ s'.upTo j
  segs : ∀ (j : Nat) (g : Seg R D L O), s.segs[j]? = some g → ∃ g', s'.segs[j]? = some g' ∧ ∀ e ∈ g.execs, e ∈ g'.execs
  order : ∀ e ∈ s'.order, e ∈ s.order ∨ ¬ Past s e.id
  past : ∀ i, Past s i → Past s' i

variable {p : Prog R D L O}

theorem order_sub {s : St R D L O} (j : Nat) : ∀ e ∈ s.upTo j, e ∈ s.order := by
  intro e he
  rcases Nat.le_total j s.last with h | h
  · obtain ⟨m, hm⟩ := upTo_mono s h
    rw [upTo_last s (Nat.le_refl _)] at hm
    rw [hm]; exact List.mem_append_left _ he
  · rwa [upTo_last s h] at he

theorem upTo_sub {s : St R D L O} {j k : Nat} (h : j ≤ k) : ∀ e ∈ s.upTo j, e ∈ s.upTo k := by
  obtain ⟨m, hm⟩ := upTo_mono s h
  intro e he; rw [hm]; exact List.mem_append_left _ he

theorem at_upTo {s : St R D L O} {j : Nat} {g : Seg R D L O} (h : s.segs[j]? = some g) : ∀ e ∈ g.execs, e ∈ s.upTo j := by
  intro e he
  have : g ∈ s.segs.take (j + 1) := List.mem_of_getElem? (i := j) (by rw [List.getElem?_take]; simp [h])
  exact List.mem_flatMap.mpr ⟨g, this, he⟩

theorem Grow.order' {s s' : St R D L O} (g : Grow s s') : ∀ e ∈ s.order, e ∈ s'.order := by
  intro e he
  rw [← upTo_last s (Nat.le_refl _)] at he
  exact order_sub _ e (g.upTo _ e he)

theorem alive_grow {s s' : St R D L O} (g : Grow s s') (w : Wait O) : w.alive s' ↔ w.alive s := by simp [Wait.alive, g.gen]

theorem WaitOk.grow {s s' : St R D L O} {w : Wait O} (i : WaitOk s w) (g : Grow s s') (hd : ∀ d ∈ s'.delivered, d ∈ s.delivered ∨ d.1 ≠ w.id) : WaitOk s' w := by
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

theorem ConnOk.grow {s s' : St R D L O} {c x} (i : ConnOk p s c x) (g : Grow s s') (hd : ∀ d ∈ s'.delivered, d ∈ s.delivered ∨ d.1.1 ≠ c) : ConnOk p s' c x := by
  refine ⟨i.one, ?_, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨h1, h2⟩ := i.waits w hw
    exact ⟨h1, h2.grow g fun d h => (hd d h).imp id fun h3 h4 => h3 (h4 ▸ h1)⟩
  · intro r l sec must clk hp
    obtain ⟨h1, h2, h3⟩ := i.ready r l sec must clk hp
    refine ⟨h1, fun h => (h2 h).mono fun e he => g.upTo _ e he |> upTo_sub g.cur e, fun w hw => ?_⟩
    obtain ⟨h4, h5, h6⟩ := h3 w hw
    refine ⟨h4, h5, fun ha => ?_⟩
    obtain ⟨a, h7, h8⟩ := h6 ((alive_grow g w).mp ha)
    obtain ⟨a', h9, h10⟩ := g.segs _ _ h7
    exact ⟨a', h9, h8.mono h10⟩
  · intro r l sec k b hp
    obtain ⟨h1, h2, h3, h4, h5⟩ := i.snap r l sec k b hp
    refine ⟨h1, Nat.le_trans h2 g.cur, fun j hj => ?_, h4.mono (g.upTo _), h5⟩
    obtain ⟨a, h6, h7⟩ := h3 j hj
    exact ⟨a, g.upTo _ _ h6, h7⟩
  · intro r l sec t0 clk b hp
    obtain ⟨h1, h2, h3⟩ := i.locked r l sec t0 clk b hp
    refine ⟨h1, fun j hj => ?_, h3.mono g.order'⟩
    obtain ⟨a, h6, h7⟩ := h2 j hj
    exact ⟨a, g.order' _ h6, h7⟩

/-- When nothing new has run and nothing has left. -/
theorem Told.grow {s s' : St R D L O} (i : Told p s) (g : Grow s s') (ho : s'.order = s.order) (hd : s'.delivered = s.delivered)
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

end Cores
