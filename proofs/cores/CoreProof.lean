import Core
/-!
# The core keeps its promises

For every program, any number of connections and requests, and any sequence of moves.
-/
namespace Cores
variable {R D L O : Type} {p : Prog R D L O}

theorem flat_append (a b : List (Seg R D L O)) : flat (a ++ b) = flat a ++ flat b := by simp [flat]

theorem upTo_mono (s : C R D L O) {j k : Nat} (h : j ≤ k) : ∃ m, s.upTo k = s.upTo j ++ m := by
  refine ⟨flat ((s.segs.drop (j + 1)).take (k - j)), ?_⟩
  rw [C.upTo, C.upTo, ← flat_append]
  congr 1
  rw [show k + 1 = (j + 1) + (k - j) by omega, List.take_add]

theorem upTo_last (s : C R D L O) {k : Nat} (h : s.last ≤ k) : s.upTo k = s.order := by
  rw [C.upTo, List.take_of_length_le (by simp only [C.last] at h; omega)]; rfl

theorem order_sub {s : C R D L O} (j : Nat) : ∀ e ∈ s.upTo j, e ∈ s.order := by
  intro e he
  rcases Nat.le_total j s.last with h | h
  · obtain ⟨m, hm⟩ := upTo_mono s h
    rw [upTo_last s (Nat.le_refl _)] at hm
    rw [hm]; exact List.mem_append_left _ he
  · rwa [upTo_last s h] at he

theorem upTo_sub {s : C R D L O} {j k : Nat} (h : j ≤ k) : ∀ e ∈ s.upTo j, e ∈ s.upTo k := by
  obtain ⟨m, hm⟩ := upTo_mono s h
  intro e he; rw [hm]; exact List.mem_append_left _ he

theorem at_upTo {s : C R D L O} {j : Nat} {g : Seg R D L O} (h : s.segs[j]? = some g) : ∀ e ∈ g.execs, e ∈ s.upTo j := by
  intro e he
  have : g ∈ s.segs.take (j + 1) := List.mem_of_getElem? (i := j) (by rw [List.getElem?_take]; simp [h])
  exact List.mem_flatMap.mpr ⟨g, this, he⟩

theorem upTo_front {s : C R D L O} {k g pre post} (hg : s.segs[k]? = some g) (hs : g.reads = pre ++ post) : s.upTo k = s.front k g pre ++ post := by
  rw [C.upTo, List.take_add_one, hg]; simp [flat, C.front, Seg.execs, hs]

theorem order_front {s : C R D L O} {k g pre post} (hg : s.segs[k]? = some g) (hs : g.reads = pre ++ post) :
    s.order = s.front k g pre ++ s.behind k post := by
  have : s.order = s.upTo k ++ flat (s.segs.drop (k + 1)) := by rw [C.upTo, ← flat_append, List.take_append_drop]; rfl
  rw [this, upTo_front hg hs, C.behind, List.append_assoc]

/-- A section `e` that changes nothing has got a place in segment `k`. -/
theorem upTo_saw {s s' : C R D L O} {k g pre post e} (hg : s.segs[k]? = some g) (hs : g.reads = pre ++ post)
    (h : s'.segs = modifyAt s.segs k fun g => { g with reads := pre ++ e :: post }) (j : Nat) :
    (j < k ∧ s'.upTo j = s.upTo j) ∨ (k ≤ j ∧ ∃ m, s.upTo j = s.front k g pre ++ (post ++ m) ∧ s'.upTo j = s.front k g pre ++ e :: (post ++ m)) := by
  have hl := getElem?_modifyAt s.segs k
  by_cases hj : j < k
  · refine .inl ⟨hj, ?_⟩
    rw [C.upTo, C.upTo, h]
    congr 1
    apply List.ext_getElem?
    intro i
    simp only [List.getElem?_take, hl]
    grind
  · refine .inr ⟨by omega, flat ((s.segs.drop (k + 1)).take (j - k)), ?_, ?_⟩
    · rw [C.upTo, show j + 1 = (k + 1) + (j - k) by omega, List.take_add, flat_append, ← List.append_assoc, ← upTo_front hg hs]; rfl
    · have hk : k < s.segs.length := by grind
      have h1 : (s.segs.take k ++ [{ g with reads := pre ++ e :: post }]).length = k + 1 := by simp; omega
      have h2 : s'.segs = (s.segs.take k ++ [{ g with reads := pre ++ e :: post }]) ++ s.segs.drop (k + 1) := by rw [h, modifyAt_eq hg]; simp
      rw [C.upTo, show j + 1 = (k + 1) + (j - k) by omega, List.take_add, flat_append, h2, List.take_left' h1, List.drop_left' h1]
      simp [flat, C.front, Seg.execs]

theorem upTo_snoc {s s' : C R D L O} {g} (ne : 0 < s.segs.length) (h : s'.segs = s.segs ++ [g]) (j : Nat) :
    (j ≤ s.last ∧ s'.upTo j = s.upTo j) ∨ (s.last < j ∧ s'.upTo j = s.order ++ g.execs) := by
  have hl : s.segs.length = s.last + 1 := by simp only [C.last]; omega
  by_cases hj : j ≤ s.last
  · exact .inl ⟨hj, by rw [C.upTo, h, List.take_append_of_le_length (by omega)]; rfl⟩
  · refine .inr ⟨by omega, ?_⟩
    rw [C.upTo, h, List.take_of_length_le (by simp; omega), flat_append]
    simp [flat, C.order]

theorem upTo_cut {s s' : C R D L O} {m} (h : s'.segs = s.segs.take (m + 1)) (j : Nat) : s'.upTo j = s.upTo (min j m) := by
  rw [C.upTo, h, List.take_take, C.upTo]
  congr 2; omega

/-! ## Numbers, one after another, the clock -/

structure Nums (s : C R D L O) : Prop where
  ne : 0 < s.segs.length
  cur : s.cur ≤ s.last
  gens : s.ends.length = s.gen
  endsLe : ∀ e ∈ s.ends, e ≤ s.cur

theorem Nums.move {s s' : C R D L O} (n : Nums s) (h : Move p s s') : Nums s' := by
  obtain ⟨ne, cur, gens, endsLe⟩ := n
  cases h
  case saw => constructor <;> simp_all [C.last, length_modifyAt, C.setConn]
  case commit => constructor <;> simp_all [C.last, C.setConn]; omega
  case stored h => constructor <;> simp_all [C.last]; grind
  case back => constructor <;> simp_all [C.last] <;> grind
  case restart h => refine ⟨?_, ?_, rfl, by simp⟩ <;> simp only [C.last, List.length_take] at * <;> omega
  all_goals (constructor <;> simp_all [C.last, C.setConn])

theorem Serial.append {a b : List (Exec R L O)} {d d' : D} : Serial p d (a ++ b) d' ↔ ∃ m, Serial p d a m ∧ Serial p m b d' := by
  induction a generalizing d with
  | nil => simp [Serial]
  | cons e a ih => simp only [List.cons_append, Serial, ih]; grind

theorem Serial.eq {a : List (Exec R L O)} {d m m' : D} (h : Serial p d a m) (h' : Serial p d a m') : m = m' := by
  induction a generalizing d with
  | nil => exact h.symm.trans h'
  | cons e a ih => exact ih h.2.2.2 h'.2.2.2

theorem Serial.still {a : List (Exec R L O)} {d m : D} (h : Serial p d a m) (hc : ∀ e ∈ a, e.changed = false) : d = m := by
  induction a generalizing d with
  | nil => exact h
  | cons e a ih =>
    obtain ⟨_, _, h3, h4⟩ := h
    have h5 : (p.sect e.r e.l d e.clk).new = none := by have := hc e (by simp); rw [this] at h3; simpa using h3
    rw [h5] at h4
    exact ih h4 fun e' he' => hc e' (by simp [he'])

/-- The tables after `k` changes are what the sections up to there leave. -/
structure SerialOk (p : Prog R D L O) (d₀ : D) (s : C R D L O) : Prop where
  at_ : ∀ k g, s.segs[k]? = some g → Serial p d₀ (s.upTo k) g.d
  still : ∀ g ∈ s.segs, ∀ e ∈ g.reads, e.changed = false

theorem SerialOk.front {d₀ : D} {s : C R D L O} (i : SerialOk p d₀ s) {k g pre post} (hg : s.segs[k]? = some g) (hs : g.reads = pre ++ post) :
    Serial p d₀ (s.front k g pre) g.d ∧ Serial p g.d post g.d := by
  have := i.at_ k g hg
  rw [upTo_front hg hs, Serial.append] at this
  obtain ⟨m, h1, h2⟩ := this
  have := h2.still fun e he => i.still g (List.mem_of_getElem? hg) e (by rw [hs]; simp [he])
  subst this
  exact ⟨h1, h2⟩

theorem SerialOk.move {d₀ : D} {s s' : C R D L O} (n : Nums s) (i : SerialOk p d₀ s) (h : Move p s s') : SerialOk p d₀ s' := by
  have cut : ∀ (s' : C R D L O) m, s'.segs = s.segs.take (m + 1) → SerialOk p d₀ s' := by
    intro s' m hs
    constructor
    · intro k g hg
      rw [hs, List.getElem?_take] at hg
      rw [upTo_cut hs]
      split at hg
      · rw [Nat.min_eq_left (by omega)]; exact i.at_ k g hg
      · simp at hg
    · rw [hs]; exact fun g hg => i.still g (List.mem_of_mem_take hg)
  cases h
  case saw c x r l sec k₀ b k g t late pre post o nx free must hx hp hg hs hb h1 h2 h3' h4' ha hf =>
    obtain ⟨h3, h4⟩ := i.front hg hs
    constructor
    · intro j g' hg'
      simp only [getElem?_modifyAt] at hg'
      obtain ⟨g₀, hg₀, hd⟩ : ∃ g₀, s.segs[j]? = some g₀ ∧ g₀.d = g'.d := by split at hg' <;> grind
      rw [← hd]
      rcases upTo_saw (s' := { s.setConn c (x.went ⟨(c, x.req, sec), o, free, k, s.gen, false⟩ r sec must nx) with
        segs := modifyAt s.segs k fun g => { g with reads := pre ++ ⟨(c, x.req, sec), r, l, t, false, o, nx, b, late⟩ :: post } }) hg hs rfl j with ⟨_, hu⟩ | ⟨_, m, hm, hu⟩
      · rw [hu]; exact i.at_ j g₀ hg₀
      · have h5 := i.at_ j g₀ hg₀
        rw [hm, Serial.append] at h5
        obtain ⟨d, h6, h7⟩ := h5
        have : d = g.d := h6.eq h3
        subst this
        rw [hu, Serial.append]
        exact ⟨g.d, h3, by simp [Serial, ha, h7]⟩
    · intro g' hg' e he
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hg'
      simp only [getElem?_modifyAt] at hj
      split at hj
      · rename_i h; subst h
        rw [hg] at hj; cases hj
        have := i.still g (List.mem_of_getElem? hg)
        simp only [List.mem_append, List.mem_cons] at he
        rw [hs] at this
        rcases he with he | he | he
        · exact this e (by simp [he])
        · subst he; rfl
        · exact this e (by simp [he])
      · exact i.still g' (List.mem_of_getElem? hj) e he
  case commit c x r l sec k₀ b g t late d o nx must hx hp hg h1 h2' h4' ha =>
    have hl : s.segs.length = s.last + 1 := by have := n.ne; simp only [C.last]; omega
    constructor
    · intro j g' hg'
      rcases upTo_snoc (s' := { s.setConn c (x.went ⟨(c, x.req, sec), o, false, s.last + 1, s.gen, false⟩ r sec must nx) with
        segs := s.segs ++ [⟨d, some ⟨(c, x.req, sec), r, l, t, true, o, nx, b, late⟩, [], none⟩] }) n.ne rfl j with ⟨hj, hu⟩ | ⟨hj, hu⟩
      · rw [hu]; simp only [List.getElem?_append_left (show j < s.segs.length by omega)] at hg'
        exact i.at_ j g' hg'
      · simp only [List.getElem?_append_right (show s.segs.length ≤ j by omega)] at hg'
        have : g' = ⟨d, some ⟨(c, x.req, sec), r, l, t, true, o, nx, b, late⟩, [], none⟩ := by grind
        subst this
        rw [hu, Serial.append]
        have := i.at_ _ g hg
        rw [upTo_last s (Nat.le_refl _)] at this
        exact ⟨g.d, this, by simp [Seg.execs, Serial, ha]⟩
    · intro g' hg'
      simp only [List.mem_append, List.mem_singleton] at hg'
      rcases hg' with hg' | hg'
      · exact i.still g' hg'
      · subst hg'; simp
  case back => exact cut _ s.cur rfl
  case restart m h => exact cut _ m rfl
  all_goals exact ⟨i.at_, i.still⟩

theorem clock_move {s s' : C R D L O} (i : s.order.Pairwise fun a b => a.t ≤ b.t) (h : Move p s s') :
    s'.order.Pairwise fun a b => a.t ≤ b.t := by
  have cut : ∀ (s' : C R D L O) m, s'.segs = s.segs.take (m + 1) → s'.order.Pairwise fun a b => a.t ≤ b.t := by
    intro s' m hs
    have : s.order = s'.order ++ flat (s.segs.drop (m + 1)) := by
      have := flat_append (s.segs.take (m + 1)) (s.segs.drop (m + 1))
      rw [List.take_append_drop, ← hs] at this; exact this
    rw [this, List.pairwise_append] at i
    exact i.1
  cases h
  case saw c x r l sec k₀ b k g t late pre post o nx free must hx hp hg hs hb h1 h2 h3' h4' ha hf =>
    rw [order_front hg hs] at i
    rcases upTo_saw (s' := { s.setConn c (x.went ⟨(c, x.req, sec), o, free, k, s.gen, false⟩ r sec must nx) with
        segs := modifyAt s.segs k fun g => { g with reads := pre ++ ⟨(c, x.req, sec), r, l, t, false, o, nx, b, late⟩ :: post } }) hg hs rfl
        (max k s.last) with ⟨_, _⟩ | ⟨_, m, hm, hu⟩
    · omega
    · rw [upTo_last s (by omega), order_front hg hs, List.append_cancel_left_eq] at hm
      rw [upTo_last _ (by simp only [C.last, length_modifyAt]; omega), ← hm] at hu
      rw [hu]
      simp only [List.pairwise_append, List.pairwise_cons] at i ⊢
      grind
  case commit c x r l sec k₀ b g t late d o nx must hx hp hg h1 h2' h4' ha =>
    show (flat (_ ++ _)).Pairwise _
    rw [flat_append, List.pairwise_append]
    refine ⟨i, by simp [flat, Seg.execs], ?_⟩
    intro a ha' b' hb'
    simp only [flat, List.flatMap_cons, List.flatMap_nil, Seg.execs, Option.toList_some, List.append_nil, List.mem_singleton] at hb'
    subst hb'
    exact h1 a ha'
  case back => exact cut _ s.cur rfl
  case restart m h => exact cut _ m rfl
  all_goals exact i

/-- A step takes sections away from the end, or puts one in. -/
theorem Move.order {s s' : C R D L O} (h : Move p s s') : (∀ e ∈ s'.order, e ∈ s.order) ∨
    ∃ (c : Nat) (x : Conn R L O) (r : R) (l : L) (sec k : Nat) (b : List Id) (e : Exec R L O), s.conns[c]? = some x ∧ x.phase = .snap r l sec k b ∧ e.id = (c, x.req, sec) ∧ e.r = r ∧ e.before = b ∧ (e.t ≤ s.now ∧ e.clk ≤ s.now) ∧ s'.now = s.now ∧
      ∀ a ∈ s'.order, a ∈ s.order ∨ a = e := by
  have cut : ∀ (s' : C R D L O) m, s'.segs = s.segs.take (m + 1) → ∀ e ∈ s'.order, e ∈ s.order := by
    intro s' m hs e he
    have := upTo_cut hs s'.last
    rw [upTo_last s' (Nat.le_refl _)] at this
    rw [this] at he
    exact order_sub _ e he
  cases h
  case saw c x r l sec k₀ b k g t late pre post o nx free must hx hp hg hs hb h1 h2 h3 h4' ha hf =>
    refine .inr ⟨c, x, r, l, sec, k₀, b, ⟨(c, x.req, sec), r, l, t, false, o, nx, b, late⟩, hx, hp, rfl, rfl, rfl, ⟨h3, h4'⟩, rfl, ?_⟩
    rcases upTo_saw (s' := { s.setConn c (x.went ⟨(c, x.req, sec), o, free, k, s.gen, false⟩ r sec must nx) with
        segs := modifyAt s.segs k fun g => { g with reads := pre ++ ⟨(c, x.req, sec), r, l, t, false, o, nx, b, late⟩ :: post } }) hg hs rfl
        (max k s.last) with ⟨_, _⟩ | ⟨_, m, hm, hu⟩
    · omega
    · rw [upTo_last s (by omega)] at hm
      rw [upTo_last _ (by simp only [C.last, length_modifyAt]; omega)] at hu
      intro a ha
      rw [hu] at ha
      rw [hm]
      simp only [List.mem_append, List.mem_cons] at ha ⊢
      grind
  case commit c x r l sec k₀ b g t late d o nx must hx hp hg h1 h2 h4' ha =>
    refine .inr ⟨c, x, r, l, sec, k₀, b, ⟨(c, x.req, sec), r, l, t, true, o, nx, b, late⟩, hx, hp, rfl, rfl, rfl, ⟨h2, h4'⟩, rfl, ?_⟩
    intro a ha
    change a ∈ flat (_ ++ _) at ha
    rw [flat_append] at ha
    simpa [flat, Seg.execs, C.order] using ha
  case back => exact .inl (cut _ s.cur rfl)
  case restart m h => exact .inl (cut _ m rfl)
  all_goals exact .inl fun _ h => h

theorem ahead_move {s s' : C R D L O} (i : ∀ e ∈ s.order, e.t ≤ s.now ∧ e.clk ≤ s.now) (h : Move p s s') : ∀ e ∈ s'.order, e.t ≤ s'.now ∧ e.clk ≤ s'.now := by
  rcases h.order with h1 | ⟨c, x, r, l, sec, k, b, e, _, _, _, _, _, h2, h3, h4⟩
  · have : s.now ≤ s'.now := by cases h <;> simp [C.setConn, *]
    exact fun e he => ⟨Nat.le_trans (i e (h1 e he)).1 this, Nat.le_trans (i e (h1 e he)).2 this⟩
  · intro a ha
    rw [h3]
    rcases h4 a ha with h | h
    · exact i a h
    · exact h ▸ h2

end Cores
