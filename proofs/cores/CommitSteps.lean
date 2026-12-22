import CommitInv
/-!
# Every step keeps what holds
-/
namespace Cores.Commit
open Cores
set_option linter.unusedSectionVars false
variable {R D X V L O : Type} [BEq X] [LawfulBEq X] [Tables D X V] [Lawful D X V] [Inhabited V] {p : CProg R X V L O}

/-! ## What a step does to connections that have no part in it -/

/-- What every step leaves alone, except for what is lost by it. -/
structure Keep (p : CProg R X V L O) (s s' : S R D X V L O) : Prop where
  now : s.now ≤ s'.now
  words : s.gave.length = s'.gave.length ∧ s.gaveMax ≤ s'.gaveMax
  gen : s.gen ≤ s'.gen
  lost : ∀ v g, g ≤ s.gen → s'.lost v g = false → s.lost v g = false
  safe : ∀ v g, g ≤ s.gen → s.lost v g = false → (g = s.gen → v ≤ s.dur) → s'.lost v g = false ∧ (g = s'.gen → v ≤ s'.dur)
  segs : ∀ v g (a : Seg R D L O), g ≤ s.gen → s'.lost v g = false → s.segs[v]? = some a → ∃ a', s'.segs[v]? = some a' ∧ a'.d = a.d
  upTo : ∀ v g, g ≤ s.gen → s'.lost v g = false → ∀ e ∈ (s.abs p).upTo v, e ∈ (s'.abs p).upTo v

/-- What a step may not do to what connection `c` holds. -/
structure Mine (p : CProg R X V L O) (s s' : S R D X V L O) (c : Nat) : Prop where
  right : s'.right = some c ↔ s.right = some c
  closing : s'.closing = some c ↔ s.closing = some c
  closed : s.closing = some c → ∀ g, Closed p s g → Closed p s' g
  holds : s.right = some c → ∀ u known, u.gen ≤ s.gen → Holds s u known → Holds s' u known
  late : s.closing = some c → s'.time s'.last = s.time s.last

theorem lost_mono {s : S R D X V L O} {j k g : Nat} (h : j ≤ k) (hl : s.lost k g = false) : s.lost j g = false := by
  simp only [S.lost, Bool.and_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not] at *
  omega

theorem Keep.run {s s' : S R D X V L O} (k : Keep p s s') {u : Run R L} (i : RunOk p s u) : RunOk p s' u :=
  ⟨i.l, Nat.le_trans i.gen k.gen, fun h => k.safe _ _ i.gen (i.sec h).1 (i.sec h).2⟩

theorem Keep.behind {s s' : S R D X V L O} (k : Keep p s s') {u : Run R L} {t : Nat} (hu : u.gen ≤ s.gen) (i : Behind p s u t) : Behind p s' u t := by
  intro h j hj
  obtain ⟨e, h1, h2⟩ := i (k.lost _ _ hu h) j hj
  exact ⟨e, k.upTo _ _ hu h e h1, h2⟩

theorem Keep.knows {s s' : S R D X V L O} (k : Keep p s s') {v g : Nat} {known : List (X × V)} (hg : g ≤ s.gen) (hl : s'.lost v g = false) (i : Knows s v known) : Knows s' v known := by
  obtain ⟨a, h1, h2⟩ := i
  obtain ⟨a', h3, h4⟩ := k.segs v g a hg hl h1
  exact ⟨a', h3, by rw [h4]; exact h2⟩

theorem not_lost {s : S R D X V L O} (v : Nat) : s.lost v s.gen = false := by simp [S.lost]

theorem Keep.phase {s s' : S R D X V L O} (k : Keep p s s') {c : Nat} (m : Mine p s s' c) {ph : CPhase R D X V L} (i : PhaseOk p s c ph) : PhaseOk p s' c ph := by
  have hr := m.right; have hc := m.closing
  have hn := k.now; have hw := k.words.2
  cases ph with
  | idle => simpa only [PhaseOk, ne_eq, hr, hc] using i
  | ready r l sec chg => simpa only [PhaseOk, ne_eq, hr, hc] using i
  | runs u v d known chg clk =>
    simp only [PhaseOk, ne_eq, hr, hc] at i ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := i
    refine ⟨h1, k.run h2, h3, fun hl => ?_, h5, fun t ht => ⟨Nat.le_trans (h6.1 t ht).1 hn, k.behind h2.gen (h6.1 t ht).2⟩, h6.2⟩
    obtain ⟨g, h7, h8⟩ := h4 (k.lost _ _ h2.gen hl)
    obtain ⟨g', h9, h10⟩ := k.segs v _ g h2.gen hl h7
    exact ⟨g', h9, h10.trans h8⟩
  | asks u v known t =>
    simp only [PhaseOk, ne_eq, hr, hc] at i ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := i
    exact ⟨h1, k.run h2, h3, fun hl => k.knows h2.gen hl (h4 (k.lost _ _ h2.gen hl)), h5, h6, Nat.le_trans h7 hn, Nat.le_trans h8 hw, k.behind h2.gen h9.1, h9.2⟩
  | commits u v known clk gave =>
    simp only [PhaseOk, ne_eq, hr, hc] at i ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h10, h11⟩ := i
    refine ⟨h1, k.run h2, m.closed h1 _ h3, fun t ht => Nat.le_trans (h4 t ht) hn, h5, fun h => m.holds h u known h2.gen (h6 h), fun h hg => ?_, h10, by rw [m.late h1]; exact h11⟩
    have := h2.gen; have := k.gen
    obtain ⟨h8, h9⟩ := h7 h (by omega)
    exact ⟨k.knows h2.gen (by rw [hg]; exact not_lost v) h8, h9⟩
  | way u known clk =>
    simp only [PhaseOk, ne_eq, hr, hc] at i ⊢
    obtain ⟨h1, h2, h3, h4, h5⟩ := i
    refine ⟨h1, k.run h2, m.holds h1 u known h2.gen h3, h4, fun t g h => ?_⟩
    obtain ⟨h6, h7, h8, h9⟩ := h5 t g h
    exact ⟨h6, Nat.le_trans h7 hn, m.closed h6 g h8, by rw [m.late h6]; exact h9⟩

/-- One connection takes a step, the others look on. -/
theorem conns_step {s s' : S R D X V L O} (i : Ok p s) (k : Keep p s s') {c : Nat} {x y : CConn R D X V L O} (hx : s.conns[c]? = some x)
    (hs : s'.conns = s.conns.set c y) (hw : y.worker = x.worker) (hy : PhaseOk p s' c y.phase) (m : ∀ c', c' ≠ c → Mine p s s' c') :
    ∀ (c : Nat) x, s'.conns[c]? = some x → x.worker < s'.gave.length ∧ PhaseOk p s' c x.phase := by
  intro c' z hz
  rw [hs] at hz
  by_cases hc : c = c'
  · subst hc
    have : c < s.conns.length := by grind
    rw [List.getElem?_set] at hz; simp only [this, ite_true, Option.some.injEq] at hz; subst hz
    exact ⟨by rw [hw, ← k.words.1]; exact (i.conns c x hx).1, hy⟩
  · rw [List.getElem?_set_ne hc] at hz
    have := i.conns c' z hz
    exact ⟨by rw [← k.words.1]; exact this.1, k.phase (m c' (Ne.symm hc)) this.2⟩

/-- Steps that leave the history alone. -/
theorem Keep.still {s s' : S R D X V L O} (h1 : s'.segs = s.segs) (h3 : s'.gen = s.gen ∧ s'.ends = s.ends) (h4 : s.dur ≤ s'.dur)
    (h5 : s.now ≤ s'.now) (h6 : s.gave.length = s'.gave.length ∧ s.gaveMax ≤ s'.gaveMax) : Keep p s s' := by
  have hl : ∀ v g, s'.lost v g = s.lost v g := by simp [S.lost, h3]
  refine ⟨h5, h6, by omega, fun v g _ h => by rwa [hl] at h, fun v g _ h h' => ⟨by rwa [hl], fun h => ?_⟩, fun v g a _ _ h => ⟨a, by rwa [h1], rfl⟩, fun v g _ _ e he => ?_⟩
  · have := h' (by omega); omega
  · simpa only [C.upTo, S.abs, h1] using he

theorem last_same {s s' : S R D X V L O} (h1 : s'.segs = s.segs) : s'.last = s.last := by simp [S.last, h1]
theorem time_same {s s' : S R D X V L O} (h1 : s'.info = s.info) (v : Nat) : s'.time v = s.time v := by simp [S.time, h1]

theorem Mine.still {s s' : S R D X V L O} (h1 : s'.segs = s.segs ∧ s'.info = s.info ∧ s'.gen = s.gen) (h2 : s.gaveMax ≤ s'.gaveMax) {c : Nat}
    (hr : s'.right = some c ↔ s.right = some c) (hc : s'.closing = some c ↔ s.closing = some c) (hs : s.right = some c → ∀ y ∈ s.reserved, y ∈ s'.reserved) : Mine p s s' c := by
  refine ⟨hr, hc, fun _ g ⟨h3, h4⟩ => ⟨by omega, ?_⟩, fun h u known hu ⟨h3, h4⟩ => ⟨fun k hk => hs h _ (h3 k hk), fun h5 => ?_⟩, fun _ => by rw [last_same h1.1, time_same h1.2.1]⟩
  · simpa only [C.order, S.abs, h1, last_same h1.1, time_same h1.2.1] using h4
  · obtain ⟨g, h6, h7⟩ := h4 (by omega)
    exact ⟨g, by rwa [h1.1, last_same h1.1], h7⟩

/-- The same for the rest of what holds. -/
theorem Ok.still {s s' : S R D X V L O} (i : Ok p s) (hb : Batch s') (h1 : s'.segs = s.segs ∧ s'.info = s.info) (h3 : s'.gen = s.gen ∧ s'.ends = s.ends) (h4 : s.dur ≤ s'.dur)
    (h6 : s.gaveMax ≤ s'.gaveMax) (h7 : s'.gaveMax ≤ s'.now)
    (hc : ∀ (c : Nat) x, s'.conns[c]? = some x → x.worker < s'.gave.length ∧ PhaseOk p s' c x.phase) : Ok p s' where
  batch := hb
  info := by rw [h1.1, h1.2, i.info]
  gens := by rw [h3.1, h3.2, i.gens]
  endsLe := by rw [h3.2]; exact fun e he => Nat.le_trans (i.endsLe e he) h4
  vals := by rw [h1.1, h1.2]; exact i.vals
  made := by simpa only [h1.1, time_same h1.2] using i.made
  first := by rw [time_same h1.2]; exact i.first
  reads := by
    intro j g hj e he
    have := i.reads j g (h1.1 ▸ hj) e he
    rw [time_same h1.2]; omega
  gave := h7
  conns := hc

/-- A step that only concerns one connection, the lock, the right of way and the words of the workers. -/
theorem Ok.quiet {s s' : S R D X V L O} (i : Ok p s) (h1 : s'.segs = s.segs ∧ s'.info = s.info) (h3 : s'.gen = s.gen ∧ s'.ends = s.ends)
    (h4 : s'.dur = s.dur ∧ s'.synced = s.synced ∧ s'.batch = s.batch) (h5 : s'.now = s.now) (h6 : s.gave.length = s'.gave.length ∧ s.gaveMax ≤ s'.gaveMax ∧ s'.gaveMax ≤ s'.now)
    {c : Nat} {x y : CConn R D X V L O} (hx : s.conns[c]? = some x) (hs : s'.conns = s.conns.set c y) (hw : y.worker = x.worker) (hy : PhaseOk p s' c y.phase)
    (m : ∀ c', c' ≠ c → (s'.right = some c' ↔ s.right = some c') ∧ (s'.closing = some c' ↔ s.closing = some c') ∧ (s.right = some c' → ∀ y ∈ s.reserved, y ∈ s'.reserved)) : Ok p s' := by
  have k : Keep p s s' := .still h1.1 h3 (by omega) (by omega) ⟨h6.1, h6.2.1⟩
  refine i.still ?_ h1 h3 (by omega) h6.2.1 h6.2.2 (conns_step i k hx hs hw hy fun c' hc => .still ⟨h1.1, h1.2, h3.1⟩ h6.2.1 (m c' hc).1 (m c' hc).2.1 (m c' hc).2.2)
  obtain ⟨b1, b2, b3, b4⟩ := i.batch
  exact ⟨by rwa [h1.1], by rw [h4.1, h4.2.1, b2], by rw [h4.1, h4.2.2, last_same h1.1]; exact b3, by rw [h4.1, last_same h1.1]; exact b4⟩

theorem mem_flat {l : List (Seg R D L O)} {k : Nat} {e : Exec R L O} : e ∈ flat (l.take k) ↔ ∃ (j : Nat) (g : Seg R D L O), j < k ∧ l[j]? = some g ∧ e ∈ g.execs := by
  constructor
  · intro h
    obtain ⟨g, hg, he⟩ := List.mem_flatMap.mp h
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hg
    rw [List.getElem?_take] at hj
    split at hj <;> try contradiction
    exact ⟨j, g, ‹_›, hj, he⟩
  · rintro ⟨j, g, h1, h2, h3⟩
    exact List.mem_flatMap.mpr ⟨g, List.mem_iff_getElem?.mpr ⟨j, by rw [List.getElem?_take]; simp [h1, h2]⟩, h3⟩

theorem mem_upTo {s : S R D X V L O} {k : Nat} {e : Exec R L O} : e ∈ (s.abs p).upTo k ↔ ∃ (j : Nat) (g : Seg R D L O), j ≤ k ∧ s.segs[j]? = some g ∧ e ∈ g.execs := by
  simp only [C.upTo, S.abs, mem_flat, Nat.lt_succ_iff]

theorem mem_order {s : S R D X V L O} {e : Exec R L O} : e ∈ (s.abs p).order ↔ ∃ (j : Nat) (g : Seg R D L O), s.segs[j]? = some g ∧ e ∈ g.execs := by
  have : (s.abs p).order = flat (s.segs.take s.segs.length) := by rw [List.take_length]; rfl
  rw [this, mem_flat]
  constructor
  · rintro ⟨j, g, _, h⟩; exact ⟨j, g, h⟩
  · rintro ⟨j, g, h⟩; exact ⟨j, g, by grind, h⟩

theorem mem_insertRead {g : Seg R D L O} {e a : Exec R L O} : a ∈ (insertRead g e).execs ↔ a = e ∨ a ∈ g.execs := by
  have := insertRead_split g e
  have h : a ∈ g.reads ↔ a ∈ g.reads.takeWhile (·.t ≤ e.t) ∨ a ∈ g.reads.dropWhile (·.t ≤ e.t) := by rw [← List.mem_append, ← this]
  simp only [insertRead, Seg.execs, List.mem_append, List.mem_cons, h]
  grind

/-! ## A section that changes nothing gets its place -/

theorem Keep.add {s s' : S R D X V L O} {v : Nat} {e : Exec R L O} (h1 : s'.segs = modifyAt s.segs v (insertRead · e)) (h3 : s'.gen = s.gen ∧ s'.ends = s.ends) (h4 : s'.dur = s.dur)
    (h5 : s'.now = s.now) (h6 : s.gave.length = s'.gave.length ∧ s.gaveMax ≤ s'.gaveMax) : Keep p s s' := by
  have hl : ∀ v g, s'.lost v g = s.lost v g := by simp [S.lost, h3]
  refine ⟨by omega, h6, by omega, fun v g _ h => by rwa [hl] at h, fun v g _ h h' => ⟨by rwa [hl], fun h => ?_⟩, fun j g a _ _ h => ?_, fun j g _ _ a ha => ?_⟩
  · have := h' (by omega); omega
  · rw [h1, getElem?_modifyAt, h]
    split
    · exact ⟨_, rfl, rfl⟩
    · exact ⟨a, rfl, rfl⟩
  · rw [mem_upTo] at ha ⊢
    obtain ⟨i, g, hi, hg, he⟩ := ha
    simp only [h1, getElem?_modifyAt]
    by_cases hv : v = i
    · exact ⟨i, insertRead g e, hi, by simp [hv, hg], mem_insertRead.mpr (.inr he)⟩
    · exact ⟨i, g, hi, by simp [hv, hg], he⟩

theorem Ok.add {s s' : S R D X V L O} (i : Ok p s) {v : Nat} {e : Exec R L O} (h1 : s'.segs = modifyAt s.segs v (insertRead · e)) (h2 : s'.info = s.info) (h3 : s'.gen = s.gen ∧ s'.ends = s.ends)
    (h4 : s'.dur = s.dur ∧ s'.synced = s.synced ∧ s'.batch = s.batch) (h5 : s'.now = s.now) (h6 : s.gave.length = s'.gave.length ∧ s.gaveMax ≤ s'.gaveMax ∧ s'.gaveMax ≤ s'.now)
    (ht : e.t ≤ max (s.time v) s'.gaveMax)
    {c : Nat} {x y : CConn R D X V L O} (hx : s.conns[c]? = some x) (hs : s'.conns = s.conns.set c y) (hw : y.worker = x.worker) (hy : PhaseOk p s' c y.phase)
    (m : ∀ c', c' ≠ c → (s'.right = some c' ↔ s.right = some c') ∧ (s'.closing = some c' ↔ s.closing = some c') ∧ (s.right = some c' → ∀ y ∈ s.reserved, y ∈ s'.reserved) ∧
      (s.closing = some c' → ∀ g, Closed p s g → e.t ≤ max (s.time s.last) g)) : Ok p s' := by
  have k : Keep p s s' := .add h1 h3 (by omega) (by omega) ⟨h6.1, h6.2.1⟩
  have hl : s'.last = s.last := by simp [S.last, h1, length_modifyAt]
  have hget : ∀ (j : Nat) (g : Seg R D L O), s'.segs[j]? = some g → ∃ g', s.segs[j]? = some g' ∧ g.d = g'.d ∧ g.made = g'.made ∧ ∀ a ∈ g.reads, (a = e ∧ j = v) ∨ a ∈ g'.reads := by
    intro j g hj
    rw [h1, getElem?_modifyAt] at hj
    split at hj
    · rename_i hv
      obtain ⟨g', h7, rfl⟩ := Option.map_eq_some_iff.mp hj
      refine ⟨g', h7, rfl, rfl, fun a ha => ?_⟩
      have := insertRead_split g' e
      simp only [insertRead, List.mem_append, List.mem_cons] at ha
      rw [this, List.mem_append]
      grind
    · exact ⟨g, hj, rfl, rfl, fun a ha => .inr ha⟩
  constructor
  · obtain ⟨b1, b2, b3, b4⟩ := i.batch
    exact ⟨by rwa [h1, length_modifyAt], by rw [h4.1, h4.2.1, b2], by rw [h4.1, h4.2.2, hl]; exact b3, by rw [h4.1, hl]; exact b4⟩
  · rw [h1, h2, length_modifyAt, i.info]
  · rw [h3.1, h3.2, i.gens]
  · rw [h3.2, h4.1]; exact i.endsLe
  · intro j g g' f hg hg' hf
    obtain ⟨a, h7, h8, _⟩ := hget j g hg
    obtain ⟨a', h9, h10, _⟩ := hget _ g' hg'
    rw [h8, h10]; exact i.vals j a a' f h7 h9 (h2 ▸ hf)
  · intro j g hg
    obtain ⟨a, h7, _, h8, _⟩ := hget j g hg
    rw [h8, time_same h2]; exact i.made j a h7
  · rw [time_same h2]; exact i.first
  · intro j g hg a ha
    obtain ⟨g', h7, _, _, h8⟩ := hget j g hg
    rw [time_same h2]
    rcases h8 a ha with ⟨rfl, rfl⟩ | h8
    · exact ht
    · have := i.reads j g' h7 a h8; omega
  · exact h6.2.2
  · refine conns_step i k hx hs hw hy fun c' hc => ⟨(m c' hc).1, (m c' hc).2.1, fun hc' g hg => ⟨by have := hg.1; omega, fun a ha => ?_⟩, fun hr u known hu hh => ⟨fun k hk => (m c' hc).2.2.1 hr _ (hh.1 k hk), fun hg => ?_⟩, fun _ => by rw [hl, time_same h2]⟩
    · rw [hl, time_same h2]
      obtain ⟨j, g', hg', h7⟩ := mem_order.mp ha
      obtain ⟨g'', h8, h9, h10, h11⟩ := hget j g' hg'
      simp only [Seg.execs, List.mem_append, Option.mem_toList, h10] at h7
      rcases h7 with h7 | h7
      · exact hg.2 a (mem_order.mpr ⟨j, g'', h8, by simp [Seg.execs, h7]⟩)
      · rcases h11 a h7 with ⟨rfl, _⟩ | h11
        · exact (m c' hc).2.2.2 hc' g hg
        · exact hg.2 a (mem_order.mpr ⟨j, g'', h8, by simp [Seg.execs, h11]⟩)
    · obtain ⟨a, h7, h8⟩ := hh.2 (by omega)
      obtain ⟨a', h9, h10⟩ := k.segs s.last s.gen a (Nat.le_refl _) (by simp [S.lost, h3]) h7
      exact ⟨a', by rw [hl]; exact h9, by rw [h10]; exact h8⟩

end Cores.Commit
