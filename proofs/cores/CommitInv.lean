import CommitProof
/-!
# What holds in every state of the design that will be built
-/
namespace Cores.Commit
open Cores
set_option linter.unusedSectionVars false
variable {R D X V L O : Type} [BEq X] [LawfulBEq X] [Tables D X V] [Lawful D X V] [Inhabited V] {p : CProg R X V L O}

/-! ## Numbers and lists -/

theorem foldl_max_out {l : List Nat} {a t : Nat} : l.foldl max (max a t) = max (l.foldl max a) t := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => simp only [List.foldl_cons]; rw [show max (max a t) b = max (max a b) t by omega, ih]

theorem foldl_max_modify {l : List Nat} {a i t : Nat} (h : i < l.length) : (l.modify i (max t)).foldl max a = max (l.foldl max a) t := by
  induction l generalizing a i with
  | nil => simp at h
  | cons b l ih =>
    cases i with
    | zero => simp only [List.modify_zero_cons, List.foldl_cons]; rw [show max a (max t b) = max (max a b) t by omega, foldl_max_out]
    | succ i => simp only [List.modify_succ_cons, List.foldl_cons]; exact ih (by simpa using h)

theorem foldl_le {l : List α} {f : α → Nat} {m b : Nat} (h0 : m ≤ b) (h : ∀ a ∈ l, f a ≤ b) : l.foldl (fun m a => max m (f a)) m ≤ b := by
  induction l generalizing m with
  | nil => simpa
  | cons a l ih =>
    simp only [List.foldl_cons]
    exact ih (by have := h a (by simp); omega) fun a ha => h a (by simp [ha])

/-- A thing that changes in version `j` has a stamp of `j` at least. -/
theorem le_stamp (s : S R D X V L O) {j : Nat} {i : List X × Nat} {x : X} (hi : s.info[j]? = some i) (hx : x ∈ i.1) : j ≤ s.stamp x := by
  have mono : ∀ (l : List ((List X × Nat) × Nat)) (m : Nat), m ≤ l.foldl (fun m q => if q.1.1.contains x then max m q.2 else m) m := by
    intro l
    induction l with
    | nil => intro m; exact Nat.le_refl _
    | cons a l ih =>
      intro m
      simp only [List.foldl_cons]
      refine Nat.le_trans ?_ (ih _)
      split
      · exact Nat.le_max_left _ _
      · exact Nat.le_refl _
  have all : ∀ (l : List ((List X × Nat) × Nat)) (m : Nat), (i, j) ∈ l → j ≤ l.foldl (fun m q => if q.1.1.contains x then max m q.2 else m) m := by
    intro l
    induction l with
    | nil => intro m h; simp at h
    | cons a l ih =>
      intro m h
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp h with rfl | h
      · refine Nat.le_trans ?_ (mono l _)
        simp only [List.contains_iff_mem, hx, ite_true]
        exact Nat.le_max_right _ _
      · exact ih _ h
  exact all _ 0 (List.mem_zipIdx_iff_getElem?.mpr hi)

theorem insertRead_split (g : Seg R D L O) (e : Exec R L O) :
    g.reads = g.reads.takeWhile (·.t ≤ e.t) ++ g.reads.dropWhile (·.t ≤ e.t) := (List.takeWhile_append_dropWhile).symm

/-! ## Every state -/

/-- What a section that has begun stands on: a route that has let something out never stands on something that can be lost. -/
structure RunOk (p : CProg R X V L O) (s : S R D X V L O) (u : Run R L) : Prop where
  l : u.sec = 0 → u.l = p.start u.r
  gen : u.gen ≤ s.gen
  sec : 0 < u.sec → s.lost u.k u.gen = false ∧ (u.gen = s.gen → u.k ≤ s.dur)

/-- What had left when it began stands in the order at a time that is not after `t`. -/
def Behind (p : CProg R X V L O) (s : S R D X V L O) (u : Run R L) (t : Nat) : Prop :=
  s.lost u.k u.gen = false → ∀ i ∈ u.before, ∃ e ∈ (s.abs p).upTo u.k, e.id = i ∧ e.t ≤ t

/-- What it knows is so in version `v`. -/
def Knows (s : S R D X V L O) (v : Nat) (known : List (X × V)) : Prop := ∃ g, s.segs[v]? = some g ∧ ∀ k ∈ known, k.2 = Tables.get g.d k.1

/-- The run with the right of way: what it knows is reserved, and so is so in the newest version. -/
def Holds (s : S R D X V L O) (u : Run R L) (known : List (X × V)) : Prop :=
  (∀ k ∈ known, k.1 ∈ s.reserved) ∧ (u.gen = s.gen → Knows s s.last known)

/-- No section has a clock after what the holder of `closing` compares with. -/
def Closed (p : CProg R X V L O) (s : S R D X V L O) (gave : Nat) : Prop := gave ≤ s.gaveMax ∧ ∀ e ∈ (s.abs p).order, e.t ≤ max (s.time s.last) gave

/-- It has noted all that it looks at. -/
def Whole (p : CProg R X V L O) (u : Run R L) (known : List (X × V)) (t : Nat) : Prop := ∀ y ∈ (only p u.r u.l known t).looked, known.any (·.1 == y) = true

def PhaseOk (p : CProg R X V L O) (s : S R D X V L O) (c : Nat) : CPhase R D X V L → Prop
  | .idle => s.right ≠ some c ∧ s.closing ≠ some c
  | .ready r l sec chg => (s.right ≠ some c ∧ s.closing ≠ some c) ∧ (sec = 0 → l = p.start r) ∧ (0 < sec → chg = !p.reads r)
  | .runs u v d known chg clk => (s.right ≠ some c ∧ s.closing ≠ some c) ∧ RunOk p s u ∧ u.k ≤ v ∧ (s.lost v u.gen = false → ∃ g, s.segs[v]? = some g ∧ g.d = d) ∧
      (∀ k ∈ known, k.2 = Tables.get d k.1) ∧ (∀ t, clk = some t → t ≤ s.now ∧ Behind p s u t) ∧ (0 < u.sec → p.reads u.r = true ∧ chg = false)
  | .asks u v known t => (s.right ≠ some c ∧ s.closing ≠ some c) ∧ RunOk p s u ∧ u.k ≤ v ∧ (s.lost v u.gen = false → Knows s v known) ∧ Whole p u known t ∧
      (only p u.r u.l known t).writes = [] ∧ t ≤ s.now ∧ block (only p u.r u.l known t).clock t ≤ s.gaveMax ∧ Behind p s u t ∧ (0 < u.sec → p.reads u.r = true)
  | .commits u v known clk gave => s.closing = some c ∧ RunOk p s u ∧ Closed p s gave ∧ clk ≤ s.now ∧ Whole p u known clk ∧ (s.right = some c → Holds s u known) ∧
      (s.right ≠ some c → u.gen = s.gen → Knows s v known ∧ ∀ k ∈ known, k.1 ∈ (only p u.r u.l known clk).looked) ∧ (s.right ≠ some c → 0 < u.sec → p.reads u.r = true)
  | .fails u => (s.right ≠ some c ∧ s.closing ≠ some c) ∧ RunOk p s u
  | .way u known clk => (s.right = some c ∧ s.closing ≠ some c) ∧ RunOk p s u ∧ Holds s u known ∧ ∀ t, clk = some t → t ≤ s.now

structure Ok (p : CProg R X V L O) (s : S R D X V L O) : Prop where
  batch : Batch s
  info : s.info.length = s.segs.length
  gens : s.ends.length = s.gen
  endsLe : ∀ e ∈ s.ends, e ≤ s.dur
  /-- a version differs from the one before it only in what its change has noted -/
  vals : ∀ (j : Nat) (g g' : Seg R D L O) i, s.segs[j]? = some g → s.segs[j + 1]? = some g' → s.info[j + 1]? = some i →
    ∀ x, x ∉ i.1 → Tables.get g'.d x = Tables.get g.d x
  made : ∀ (j : Nat) (g : Seg R D L O), s.segs[j]? = some g → (∀ e, g.made = some e → e.t = s.time j) ∧ (0 < j → g.made.isSome)
  first : s.time 0 = 0
  reads : ∀ (j : Nat) (g : Seg R D L O), s.segs[j]? = some g → ∀ e ∈ g.reads, e.t ≤ max (s.time j) s.gaveMax
  gave : s.gaveMax ≤ s.now
  conns : ∀ (c : Nat) x, s.conns[c]? = some x → x.worker < s.gave.length ∧ PhaseOk p s c x.phase

/-! ## What follows from it -/

/-- A thing whose stamp is not after `v` is still what it was there. -/
theorem Ok.same {s : S R D X V L O} (i : Ok p s) {v : Nat} {g g' : Seg R D L O} (hg : s.segs[v]? = some g) (hg' : s.segs[s.last]? = some g') {x : X}
    (h : s.stamp x ≤ v) : Tables.get g'.d x = Tables.get g.d x := by
  have : ∀ n g', s.segs[v + n]? = some g' → Tables.get g'.d x = Tables.get g.d x := by
    intro n
    induction n with
    | zero => intro g' h; rw [Nat.add_zero, hg] at h; cases h; rfl
    | succ n ih =>
      intro g' h'
      have hl : v + (n + 1) < s.segs.length := by grind
      have h1 := List.getElem?_eq_getElem (l := s.segs) (i := v + n) (by omega)
      have h2 := List.getElem?_eq_getElem (l := s.info) (i := v + n + 1) (by rw [i.info]; omega)
      rw [i.vals (v + n) _ _ _ h1 h' h2 x ?_]
      · exact ih _ h1
      · intro hx
        have := le_stamp s h2 hx
        omega
  have hl : v < s.segs.length := by grind
  have := this (s.last - v) g'
  rw [show v + (s.last - v) = s.last by simp only [S.last]; omega] at this
  exact this hg'

/-- Sections of an earlier version stand before those of a later one. -/
theorem sorted_segs {l : List (Seg R D L O)} (h : (flat l).Pairwise fun a b => a.t ≤ b.t) {i j : Nat} {g g' : Seg R D L O} (hi : l[i]? = some g) (hj : l[j]? = some g')
    (hij : i < j) : ∀ e ∈ g.execs, ∀ e' ∈ g'.execs, e.t ≤ e'.t := by
  have := (List.pairwise_flatMap.mp h).2
  rw [List.pairwise_iff_getElem] at this
  obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨h2, rfl⟩ := List.getElem?_eq_some_iff.mp hj
  exact this i j h1 h2 hij

theorem Ok.upTo_le {s : S R D X V L O} (i : Ok p s) (h : (s.abs p).order.Pairwise fun a b => a.t ≤ b.t) {v : Nat} (hv : v ≤ s.last) :
    ∀ e ∈ (s.abs p).upTo v, e.t ≤ max (s.time v) s.gaveMax := by
  intro e he'
  obtain ⟨g, hg, he⟩ := List.mem_flatMap.mp he'
  clear he'
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hg
  rw [List.getElem?_take] at hj
  split at hj <;> try contradiction
  rename_i hjv
  have hj : s.segs[j]? = some g := hj
  by_cases hjv' : j = v
  · subst hjv'
    simp only [Seg.execs, List.mem_append, Option.mem_toList] at he
    rcases he with he | he
    · have := (i.made j g hj).1 e he; omega
    · exact i.reads j g hj e he
  · have hl : v < s.segs.length := by have := i.batch.ne; simp only [S.last] at hv; omega
    have hg' := List.getElem?_eq_getElem hl
    obtain ⟨h1, h2⟩ := i.made v _ hg'
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (h2 (by omega))
    have := sorted_segs h hj hg' (by omega) e he m (by simp [Seg.execs, hm])
    have := h1 m hm
    omega

theorem Ok.order_le {s : S R D X V L O} (i : Ok p s) (h : (s.abs p).order.Pairwise fun a b => a.t ≤ b.t) : Closed p s s.gaveMax :=
  ⟨Nat.le_refl _, fun e he => i.upTo_le h (Nat.le_refl _) e (by rwa [upTo_last (s.abs p) (k := s.last) (Nat.le_refl _)])⟩

/-- The time of a version never goes down. -/
theorem Ok.time_mono {s : S R D X V L O} (i : Ok p s) (h : (s.abs p).order.Pairwise fun a b => a.t ≤ b.t) {v w : Nat} (hvw : v ≤ w) (hw : w ≤ s.last := by exact Nat.le_refl _) :
    s.time v ≤ s.time w := by
  have ne := i.batch.ne
  rcases Nat.eq_or_lt_of_le hvw with rfl | hlt
  · exact Nat.le_refl _
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · rw [i.first]; exact Nat.zero_le _
  have h1 := List.getElem?_eq_getElem (l := s.segs) (i := v) (by simp only [S.last] at hw; omega)
  have h2 := List.getElem?_eq_getElem (l := s.segs) (i := w) (by simp only [S.last] at hw; omega)
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp ((i.made v _ h1).2 hv)
  obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp ((i.made w _ h2).2 (by omega))
  rw [← (i.made v _ h1).1 e he, ← (i.made w _ h2).1 e' he']
  exact sorted_segs h h1 h2 hlt e (by simp [Seg.execs, he]) e' (by simp [Seg.execs, he'])

/-- It is the clock of a change, so it is not ahead. -/
theorem Ok.time_now {s : S R D X V L O} (i : Ok p s) {d₀ : D} {todo : List (List R)} (a : Inv p.toProg d₀ todo (s.abs p)) : s.time s.last ≤ s.now := by
  have ne := i.batch.ne
  rcases Nat.eq_zero_or_pos s.last with h | h
  · rw [h, i.first]; exact Nat.zero_le _
  have h1 := List.getElem?_eq_getElem (l := s.segs) (i := s.last) (by simp only [S.last]; omega)
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp ((i.made _ _ h1).2 h)
  rw [← (i.made _ _ h1).1 e he]
  exact (a.ahead e (order_sub s.last e (at_upTo (s := s.abs p) (j := s.last) h1 e (by simp [Seg.execs, he])))).1

theorem time_le_point (s : S R D X V L O) (v : Nat) (ids : List Id) : s.time v ≤ s.point v ids := (foldl_max_le (f := fun e : Exec R L O => e.t)).1

theorem le_point (s : S R D X V L O) {v : Nat} {ids : List Id} : ∀ e ∈ (s.abs p).upTo v, e.id ∈ ids → e.t ≤ s.point v ids :=
  fun e he hi => (foldl_max_le (f := fun e : Exec R L O => e.t)).2 e (List.mem_filter.mpr ⟨he, by simpa using hi⟩)

theorem point_le {s : S R D X V L O} {v b : Nat} {ids : List Id} (h0 : s.time v ≤ b) (h : ∀ e ∈ (s.abs p).upTo v, e.id ∈ ids → e.t ≤ b) : s.point v ids ≤ b :=
  foldl_le h0 fun e he => by obtain ⟨h1, h2⟩ := List.mem_filter.mp he; exact h e h1 (by simpa using h2)

theorem foldl_max_mem {l : List α} {f : α → Nat} {m : Nat} : l.foldl (fun m a => max m (f a)) m = m ∨ ∃ a ∈ l, l.foldl (fun m a => max m (f a)) m = f a := by
  induction l generalizing m with
  | nil => exact .inl rfl
  | cons a l ih =>
    simp only [List.foldl_cons]
    rcases ih (m := max m (f a)) with h | ⟨b, h1, h2⟩
    · rw [h]
      rcases Nat.le_total m (f a) with h3 | h3
      · exact .inr ⟨a, by simp, Nat.max_eq_right h3⟩
      · exact .inl (Nat.max_eq_left h3)
    · exact .inr ⟨b, by simp [h1], h2⟩

theorem point_mem (s : S R D X V L O) (v : Nat) (ids : List Id) : s.point v ids = s.time v ∨ ∃ e ∈ (s.abs p).upTo v, e.id ∈ ids ∧ s.point v ids = e.t := by
  rcases foldl_max_mem (l := (((s.segs.take (v + 1)).flatMap Seg.execs).filter fun e => ids.contains e.id)) (f := fun e : Exec R L O => e.t) (m := s.time v) with h | ⟨e, h1, h2⟩
  · exact .inl h
  · obtain ⟨h3, h4⟩ := List.mem_filter.mp h1
    exact .inr ⟨e, h3, by simpa using h4, h2⟩

/-- Nothing that a run stands on is gone, as long as it is not `lost`. -/
theorem Ok.lost_le {s : S R D X V L O} (i : Ok p s) {v g : Nat} (hg : g ≤ s.gen) (h : s.lost v g = false) (h' : g ≠ s.gen) : v ≤ s.dur := by
  simp only [S.lost, Bool.and_eq_false_iff, bne_eq_false_iff_eq, h', false_or, decide_eq_false_iff_not, Nat.not_lt] at h
  have hl : g < s.ends.length := by have := i.gens; omega
  have : s.ends.getD g 0 ∈ s.ends := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  exact Nat.le_trans h (i.endsLe _ this)

end Cores.Commit
