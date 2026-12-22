import CommitSteps
/-!
# Every step keeps what holds, continued: changes, losses, and all together
-/
namespace Cores.Commit
open Cores
set_option linter.unusedSectionVars false
variable {R D X V L O : Type} [BEq X] [LawfulBEq X] [Tables D X V] [Lawful D X V] [Inhabited V] {p : CProg R X V L O}

/-! ## A change becomes the next version -/

theorem Keep.append {s s' : S R D X V L O} {n : Seg R D L O} (h1 : s'.segs = s.segs ++ [n]) (h3 : s'.gen = s.gen ∧ s'.ends = s.ends) (h4 : s'.dur = s.dur)
    (h5 : s'.now = s.now) (h6 : s.gave.length = s'.gave.length ∧ s.gaveMax ≤ s'.gaveMax) : Keep p s s' := by
  have hl : ∀ v g, s'.lost v g = s.lost v g := by simp [S.lost, h3]
  have hg : ∀ (j : Nat) (g : Seg R D L O), s.segs[j]? = some g → s'.segs[j]? = some g := by
    intro j g h; rw [h1, List.getElem?_append_left (by grind)]; exact h
  refine ⟨by omega, h6, by omega, fun v g _ h => by rwa [hl] at h, fun v g _ h h' => ⟨by rwa [hl], fun h => ?_⟩, fun j g a _ _ h => ⟨a, hg j a h, rfl⟩, fun j g _ _ a ha => ?_⟩
  · have := h' (by omega); omega
  · rw [mem_upTo] at ha ⊢
    obtain ⟨i, g, hi, h7, he⟩ := ha
    exact ⟨i, g, hi, hg i g h7, he⟩

theorem Ok.append {s s' : S R D X V L O} (i : Ok p s) {n g : Seg R D L O} {e : Exec R L O} {ws : List X} (h1 : s'.segs = s.segs ++ [n]) (h2 : s'.info = s.info ++ [(ws, e.t)])
    (h3 : s'.gen = s.gen ∧ s'.ends = s.ends) (h4 : s'.dur = s.dur ∧ s'.synced = s.synced ∧ s'.batch = s.batch) (h5 : s'.now = s.now) (h6 : s'.gave = s.gave)
    (hn : n.made = some e ∧ n.reads = []) (hg : s.segs[s.last]? = some g) (hd : ∀ x, x ∉ ws → Tables.get n.d x = Tables.get g.d x)
    {c : Nat} {x y : CConn R D X V L O} (hx : s.conns[c]? = some x) (hs : s'.conns = s.conns.set c y) (hw : y.worker = x.worker) (hy : PhaseOk p s' c y.phase)
    (m : ∀ c', c' ≠ c → (s'.right = some c' ↔ s.right = some c') ∧ (s'.closing = some c' ↔ s.closing = some c') ∧ s.closing ≠ some c' ∧
      (s.right = some c' → (∀ y ∈ s.reserved, y ∈ s'.reserved) ∧ ∀ y ∈ s.reserved, y ∉ ws)) : Ok p s' := by
  have hm : s'.gaveMax = s.gaveMax := by simp [S.gaveMax, h6]
  have k : Keep p s s' := .append h1 h3 (by omega) (by omega) ⟨by rw [h6], by omega⟩
  have ne := i.batch.ne
  have hl : s'.last = s.last + 1 ∧ s.last + 1 = s.segs.length := by constructor <;> simp [S.last, h1] <;> omega
  have hget : ∀ (j : Nat) (g : Seg R D L O), s'.segs[j]? = some g → s.segs[j]? = some g ∧ j ≤ s.last ∨ j = s.last + 1 ∧ g = n := by
    intro j g hj; rw [h1] at hj; grind
  have htime : ∀ j, j ≤ s.last → s'.time j = s.time j := by
    intro j hj; simp only [S.time, h2]; rw [List.getElem?_append_left (by rw [i.info]; omega)]
  have htime' : s'.time (s.last + 1) = e.t := by
    simp only [S.time, h2]; rw [List.getElem?_append_right (by rw [i.info]; omega), i.info, hl.2]; simp
  constructor
  · obtain ⟨b1, b2, b3, b4⟩ := i.batch
    exact ⟨by simp [h1], by rw [h4.1, h4.2.1, b2], by rw [h4.1, h4.2.2, hl.1]; exact fun a st h => ⟨(b3 a st h).1, Nat.le_succ_of_le (b3 a st h).2⟩, by rw [h4.1, hl.1]; omega⟩
  · simp [h1, h2, i.info]
  · rw [h3.1, h3.2, i.gens]
  · rw [h3.2, h4.1]; exact i.endsLe
  · intro j a a' f ha ha' hf z hz
    rcases hget _ _ ha' with ⟨h7, h8⟩ | ⟨h7, h8⟩
    · have ha := (hget _ _ ha).elim (·.1) (fun h => by omega)
      rw [h2, List.getElem?_append_left (by rw [i.info]; omega)] at hf
      exact i.vals j a a' f ha h7 hf z hz
    · have hj : j = s.last := by omega
      subst hj; subst h8
      have ha := (hget _ _ ha).elim (·.1) (fun h => by omega)
      rw [hg] at ha; cases ha
      rw [h2, List.getElem?_append_right (by rw [i.info]; omega), i.info, hl.2] at hf
      simp at hf; subst hf
      exact hd z hz
  · intro j a ha
    rcases hget _ _ ha with ⟨h7, h8⟩ | ⟨h7, h8⟩
    · rw [htime j h8]; exact i.made j a h7
    · subst h7; subst h8
      rw [htime', hn.1]; simp
  · rw [htime 0 (Nat.zero_le _)]; exact i.first
  · intro j a ha b hb
    rcases hget _ _ ha with ⟨h7, h8⟩ | ⟨h7, h8⟩
    · rw [htime j h8, hm]; exact i.reads j a h7 b hb
    · subst h8; simp [hn.2] at hb
  · rw [hm, h5]; exact i.gave
  · refine conns_step i k hx hs hw hy fun c' hc => ⟨(m c' hc).1, (m c' hc).2.1, fun hc' => absurd hc' (m c' hc).2.2.1, fun hr u known hu hh => ?_⟩
    obtain ⟨h7, h8⟩ := (m c' hc).2.2.2 hr
    refine ⟨fun k hk => h7 _ (hh.1 k hk), fun hgen => ?_⟩
    obtain ⟨a, h9, h10⟩ := hh.2 (by omega)
    rw [hg] at h9; cases h9
    refine ⟨n, by rw [h1, hl.1, hl.2]; simp, fun k hk => ?_⟩
    rw [hd _ (h8 _ (hh.1 k hk))]; exact h10 k hk

/-! ## Something is lost -/

theorem Batch.cut {s s' : S R D X V L O} (b : Batch s) {m : Nat} (hm : m ≤ s.last) (h1 : s'.segs = s.segs.take (m + 1)) (h4 : s'.dur = m ∧ s'.synced = m ∧ s'.batch = none) : Batch s' ∧ s'.last = m := by
  have ne := b.ne
  have hl : s'.last = m := by simp only [S.last, h1, List.length_take] at *; omega
  exact ⟨⟨by rw [h1, List.length_take]; omega, by omega, by simp [h4.2.2], by omega⟩, hl⟩

theorem Ok.cut {s s' : S R D X V L O} (i : Ok p s) {m : Nat} (hm : m ≤ s.last) (h1 : s'.segs = s.segs.take (m + 1)) (h2 : s'.info = s.info.take (m + 1))
    (h4 : s'.dur = m ∧ s'.synced = m ∧ s'.batch = none) (h5 : s'.now = s.now) (h6 : s'.gave = s.gave) (h3 : s'.ends.length = s'.gen) (h3' : ∀ e ∈ s'.ends, e ≤ m)
    (hc : ∀ (c : Nat) x, s'.conns[c]? = some x → x.worker < s'.gave.length ∧ PhaseOk p s' c x.phase) : Ok p s' := by
  have hget : ∀ (j : Nat) (g : Seg R D L O), s'.segs[j]? = some g → s.segs[j]? = some g ∧ j ≤ m := by
    intro j g hj; rw [h1, List.getElem?_take] at hj; split at hj <;> simp_all; omega
  have htime : ∀ j, j ≤ m → s'.time j = s.time j := by
    intro j hj; simp only [S.time, h2, List.getElem?_take]; rw [ite_eq_left (by omega)]
  have hw : s'.gaveMax = s.gaveMax := by simp [S.gaveMax, h6]
  refine ⟨(i.batch.cut hm h1 h4).1, by rw [h1, h2, List.length_take, List.length_take, i.info], h3, by rw [h4.1]; exact h3', ?_, ?_, by rw [htime 0 (Nat.zero_le _)]; exact i.first, ?_, by rw [hw, h5]; exact i.gave, hc⟩
  · intro j g g' f hg hg' hf
    refine i.vals j g g' f (hget _ _ hg).1 (hget _ _ hg').1 ?_
    rw [h2, List.getElem?_take] at hf
    split at hf <;> simp_all
  · intro j g hg
    obtain ⟨h7, h8⟩ := hget j g hg
    rw [htime j h8]; exact i.made j g h7
  · intro j g hg
    obtain ⟨h7, h8⟩ := hget j g hg
    rw [htime j h8, hw]; exact i.reads j g h7

/-! ## Every step -/

theorem Mine.same {s s' : S R D X V L O} (h1 : s'.segs = s.segs ∧ s'.info = s.info ∧ s'.gen = s.gen) (h2 : s'.gave = s.gave)
    (h3 : s'.right = s.right ∧ s'.closing = s.closing ∧ s'.reserved = s.reserved) {c : Nat} : Mine p s s' c :=
  .still h1 (by simp [S.gaveMax, h2]) (by rw [h3.1]) (by rw [h3.2.1]) (by rw [h3.2.2]; exact fun _ _ h => h)

/-- For a step that changes none of these fields. -/
local macro "same" : tactic => `(tactic| (refine Mine.same ?_ ?_ ?_ <;> first | rfl | exact ⟨rfl, rfl, rfl⟩))

/-- The next section of the route, or the end. -/
theorem after_phase {s : S R D X V L O} {c : Nat} {r : R} {sec : Nat} {n : Option L} (h : s.right ≠ some c ∧ s.closing ≠ some c) :
    PhaseOk p s c (match n with | some l => .ready r l (sec + 1) (!p.reads r) | none => .idle : CPhase R D X V L) := by
  cases n with
  | none => exact h
  | some l => exact ⟨h, by simp, fun _ => rfl⟩

/-- The connection as the core sees it. -/
theorem at_ {s : S R D X V L O} {c : Nat} {x : CConn R D X V L O} (h : s.conns[c]? = some x) : (s.abs p).conns[c]? = some (absConn p s x) := by simp [S.abs, h]

/-- What had left when a run began stands before it. -/
theorem behind_now {d₀ : D} {todo : List (List R)} {s : S R D X V L O} (i : Inv p.toProg d₀ todo (s.abs p)) {c : Nat} {x : CConn R D X V L O} (hx : s.conns[c]? = some x) {u : Run R L}
    (hp : absPhase p s x.phase = if s.lost u.k u.gen then .ready u.r (p.start u.r) 0 false none else .snap u.r u.l u.sec u.k u.before) : Behind p s u s.now := by
  intro hl j hj
  have hp : (absConn p s x).phase = .snap u.r u.l u.sec u.k u.before := by simpa [absConn, hl] using hp
  obtain ⟨_, h1, _⟩ := (i.told.conns c _ (at_ hx)).snap _ _ _ _ _ hp
  obtain ⟨a, h2, h3⟩ := h1 j hj
  exact ⟨a, h2, h3, (i.ahead a (order_sub _ a h2)).1⟩

theorem ne_some {α : Type} {a b : α} {o : Option α} (h : o = some a) (hb : b ≠ a) : (none = some b ↔ o = some b) := by
  subst h; simp [Ne.symm hb]

theorem PhaseOk.right {s : S R D X V L O} {c : Nat} {ph : CPhase R D X V L} (i : PhaseOk p s c ph) (h : s.right = some c) :
    (∃ u known clk, ph = .way u known clk) ∨ ∃ u v known clk gave, ph = .commits u v known clk gave := by
  cases ph <;> simp_all [PhaseOk]

theorem Ok.step (hp' : Honest p) {d₀ : D} {todo : List (List R)} {s s' : S R D X V L O} (i : Ok p s) (a : Inv p.toProg d₀ todo (s.abs p)) (h : CMove p s s') : Ok p s' := by
  have hord := i.order_le a.clock
  have still : ∀ c', (s.right = some c' ↔ s.right = some c') ∧ (s.closing = some c' ↔ s.closing = some c') ∧ (s.right = some c' → ∀ y ∈ s.reserved, y ∈ s.reserved) :=
    fun c' => ⟨.rfl, .rfl, fun _ _ h => h⟩
  have ig := i.gave
  have nb := i.batch.batch
  have nd := i.batch.dur
  have hpt : ∀ {v : Nat}, v ≤ s.last → ∀ ids, s.point v ids ≤ max (s.time v) s.gaveMax := fun hv ids => point_le (p := p) (Nat.le_max_left _ _) fun e he _ => i.upTo_le a.clock hv e he
  have hpc : ∀ {v : Nat}, v ≤ s.last → ∀ ids g, Closed p s g → s.point v ids ≤ max (s.time s.last) g := fun hv ids g hg =>
    point_le (p := p) (Nat.le_trans (i.time_mono a.clock hv) (Nat.le_max_left _ _)) fun e he _ => hg.2 e (order_sub _ e he)
  cases h
  case tick n =>
    have k : Keep p s { s with now := s.now + n } := .still rfl ⟨rfl, rfl⟩ (Nat.le_refl _) (Nat.le_add_right _ _) ⟨rfl, Nat.le_refl _⟩
    refine i.still ⟨i.batch.ne, i.batch.synced, i.batch.batch, i.batch.dur⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (Nat.le_refl _) (Nat.le_refl _) (Nat.le_trans i.gave (Nat.le_add_right _ _)) fun c x hx => ⟨(i.conns c x hx).1, ?_⟩
    have m : Mine p s { s with now := s.now + n } c := by same
    exact k.phase m (i.conns c x hx).2
  case start c x r rest hx hp ht =>
    have h := (i.conns c x hx).2
    simp only [hp, PhaseOk] at h
    exact i.quiet ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl ⟨rfl, Nat.le_refl _, i.gave⟩ hx rfl rfl ⟨h, fun _ => rfl, fun h => absurd h (Nat.lt_irrefl _)⟩ fun c' _ => still c'
  case begin c x r l sec chg v g hx hp hs hw hv hg =>
    have h := (i.conns c x hx).2
    simp only [hp, PhaseOk] at h
    obtain ⟨h1, h2, h3⟩ := h
    refine i.quiet ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl ⟨rfl, Nat.le_refl _, i.gave⟩ hx rfl rfl ⟨h1, ⟨h2, Nat.le_refl _, fun h => ⟨not_lost v, fun _ => ?_⟩⟩, Nat.le_refl _, fun _ => ⟨g, hg, rfl⟩, by simp, by simp, fun h => ⟨(hs h).2, by rw [h3 h, (hs h).2]; rfl⟩⟩ fun c' _ => still c'
    obtain ⟨h4, h5⟩ := hs h
    have := h3 h
    simp only [this, h5, h4, Bool.not_true, Bool.false_eq_true, ite_false, List.foldl_nil] at hv
    exact Nat.le_of_eq (hv.trans (Nat.max_zero _))
  case clockRun c x u v d known chg hx hp =>
    have h := (i.conns c x hx).2
    simp only [hp, PhaseOk] at h
    obtain ⟨h1, h2, h3, h4, h5, _, h6⟩ := h
    refine i.quiet ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl ⟨rfl, Nat.le_refl _, i.gave⟩ hx rfl rfl ⟨h1, ⟨h2.1, h2.2, h2.3⟩, h3, h4, h5, fun t ht => ?_, h6⟩ fun c' _ => still c'
    cases ht
    exact ⟨Nat.le_refl _, behind_now a hx (by rw [hp]; rfl)⟩
  case clockWay c x u known hx hp =>
    have h := (i.conns c x hx).2
    simp only [hp, PhaseOk] at h
    obtain ⟨h1, h2, h3, _⟩ := h
    exact i.quiet ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl ⟨rfl, Nat.le_refl _, i.gave⟩ hx rfl rfl ⟨h1, ⟨h2.1, h2.2, h2.3⟩, h3, fun t h => by cases h; exact Nat.le_refl _⟩ fun c' _ => still c'
  case forward c x u v d known clk n g hx hp hg hu hv hn hs =>
    have h := (i.conns c x hx).2
    simp only [hp, PhaseOk] at h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    obtain ⟨g₀, h7, h8⟩ := h4 (by rw [hu]; exact not_lost v)
    have he := on_same h5
    refine i.quiet ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl ⟨rfl, Nat.le_refl _, i.gave⟩ hx rfl rfl ⟨h1, ⟨h2.1, h2.2, h2.3⟩, Nat.le_trans h3 (Nat.le_of_lt hv), fun _ => ⟨g, hg, rfl⟩, fun k hk => ?_, h6⟩ fun c' _ => still c'
    rw [seen_same he] at hk
    have h9 := seen_val k hk
    have h10 := hs _ (seen_key k hk)
    rw [h9, i.same h7 hg h10, h8]
  case anew c x u chg s'' hx hs hs' =>
    have h := (i.conns c x hx).2
    rcases hs' with ⟨rfl, ⟨v, d, known, chg', clk, hp⟩ | ⟨v, known, t, hp⟩⟩ | ⟨v, known, clk, gave, hp, hr, rfl⟩
    · simp only [hp, PhaseOk] at h
      exact i.quiet ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl ⟨rfl, Nat.le_refl _, i.gave⟩ hx rfl rfl ⟨h.1, fun _ => h.2.1.l hs, by simp⟩ fun c' _ => still c'
    · simp only [hp, PhaseOk] at h
      exact i.quiet ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl ⟨rfl, Nat.le_refl _, i.gave⟩ hx rfl rfl ⟨h.1, fun _ => h.2.1.l hs, by simp⟩ fun c' _ => still c'
    · simp only [hp, PhaseOk] at h
      exact i.quiet ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl ⟨rfl, Nat.le_refl _, i.gave⟩ hx rfl rfl ⟨⟨hr, by simp [S.setConn]⟩, fun _ => h.2.1.l hs, by simp⟩ fun c' hn => ⟨.rfl, ne_some h.1 hn, fun _ _ h => h⟩
  case toCommit c x u v d known chg clk b hx hp hc hs hb _ _ =>
    have h := (i.conns c x hx).2
    simp only [hp, PhaseOk] at h
    obtain ⟨h1, h2, h3, h4, h5, h6, h6'⟩ := h
    have he := on_same h5
    rw [seen_same he]
    rw [he] at hb
    subst hb
    have hn := only_seen hp' (r := u.r) (l := u.l) (f := Tables.get d) (t := clk.getD 0)
    refine i.quiet ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl ⟨rfl, Nat.le_refl _, i.gave⟩ hx rfl rfl
      ⟨rfl, ⟨h2.1, h2.2, h2.3⟩, hord, ?_, fun y hy => ?_, fun h => absurd h h1.1, fun _ hg => ⟨?_, fun k hk => ?_⟩, fun _ h => (h6' h).1⟩
      fun c' hn => ⟨.rfl, by simp [hc, Ne.symm hn], fun _ _ h => h⟩
    · cases clk with
      | none => exact Nat.zero_le _
      | some t => exact (h6 t rfl).1
    · rw [hn] at hy; exact seen_has hy
    · obtain ⟨g, h7, h8⟩ := h4 (by rw [show u.gen = s.gen from hg]; exact not_lost v)
      exact ⟨g, h7, by rw [h8]; exact seen_val⟩
    · rw [hn]; exact seen_key k hk
  case ask c x u v d known chg t b hx hp hl hb hw =>
    have hcx := i.conns c x hx
    have h := hcx.2
    simp only [hp, PhaseOk] at h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    have he := on_same h5
    rw [seen_same he]
    rw [he] at hb
    subst hb
    obtain ⟨h7, h8⟩ := h6.1 t rfl
    have hn := only_seen hp' (r := u.r) (l := u.l) (f := Tables.get d) (t := t)
    have hle := block_le (p.run u.r u.l (Tables.get d) t).clock t
    have hg := foldl_max_modify (a := 0) (t := block (p.run u.r u.l (Tables.get d) t).clock t) hcx.1
    have hg' : (s.gave.modify x.worker (max (block (p.run u.r u.l (Tables.get d) t).clock t))).foldl max 0 ≤ s.now := by rw [hg]; exact Nat.max_le.mpr ⟨ig, Nat.le_trans hle h7⟩
    refine i.quiet ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl ⟨by simp, by simp only [S.gaveMax] at hg ⊢; omega, hg'⟩ hx rfl rfl
      ⟨h1, ⟨h2.1, h2.2, h2.3⟩, h3, fun hl => ?_, fun y hy => ?_, by rw [hn]; exact hw, h7, by rw [hn]; simp only [S.gaveMax] at hg ⊢; omega, h8, fun h => (h6.2 h).1⟩ fun c' _ => still c'
    · obtain ⟨g, h9, h10⟩ := h4 hl
      exact ⟨g, h9, by rw [h10]; exact seen_val⟩
    · rw [hn] at hy; exact seen_has hy
  case wayOver c x u known clk hx hp hc hl _ =>
    have h := (i.conns c x hx).2
    simp only [hp, PhaseOk] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine i.quiet ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl ⟨rfl, Nat.le_refl _, i.gave⟩ hx rfl rfl
      ⟨rfl, ⟨h2.1, h2.2, h2.3⟩, hord, ?_, hl, fun _ => h3, fun h => absurd h1.1 h, fun h => absurd h1.1 h⟩
      fun c' hn => ⟨.rfl, by simp [hc, Ne.symm hn], fun _ _ h => h⟩
    cases clk with
    | none => exact Nat.zero_le _
    | some t => exact h4 t rfl
  case onceMore c x u v known t g hx hp hl hg =>
    have h := (i.conns c x hx).2
    simp only [hp, PhaseOk] at h
    obtain ⟨h1, h2, h3, h4, _, _, _, _, _, h8⟩ := h
    obtain ⟨g', h5, _⟩ := h4 hl
    refine i.quiet ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl ⟨rfl, Nat.le_refl _, i.gave⟩ hx rfl rfl
      ⟨h1, ⟨h2.1, Nat.le_refl _, fun h => ⟨not_lost _, fun _ => ?_⟩⟩, ?_, fun _ => ⟨g, hg, rfl⟩, by simp, by simp, fun h => ⟨h8 h, by rw [h8 h]; rfl⟩⟩ fun c' _ => still c'
    · obtain ⟨h6, h7⟩ := h2.sec h
      by_cases hg : u.gen = s.gen
      · exact h7 hg
      · exact i.lost_le h2.gen h6 hg
    · have : v < s.segs.length := by grind
      show u.k ≤ s.last
      simp only [S.last]; omega
  case giveUp c x u hx hp _ =>
    have h := (i.conns c x hx).2
    rcases hp with ⟨v, d, known, chg', clk, hp⟩ | ⟨v, known, t, hp⟩
    · simp only [hp, PhaseOk] at h
      exact i.quiet ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl ⟨rfl, Nat.le_refl _, i.gave⟩ hx rfl rfl ⟨h.1, h.2.1.1, h.2.1.2, h.2.1.3⟩ fun c' _ => still c'
    · simp only [hp, PhaseOk] at h
      exact i.quiet ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl ⟨rfl, Nat.le_refl _, i.gave⟩ hx rfl rfl ⟨h.1, h.2.1.1, h.2.1.2, h.2.1.3⟩ fun c' _ => still c'
  case wayLost c x u known clk hx hp hc _ =>
    have h := (i.conns c x hx).2
    simp only [hp, PhaseOk] at h
    exact i.quiet ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl ⟨rfl, Nat.le_refl _, i.gave⟩ hx rfl rfl ⟨by simp [S.setConn, S.opens], h.2.1.1, h.2.1.2, h.2.1.3⟩
      fun c' hn => ⟨ne_some h.1.1 hn, by simp [S.setConn, S.opens, hc], fun h' => by rw [h.1.1] at h'; cases h'; exact absurd rfl hn⟩
  case refuse c x u hx hp hq =>
    have h := (i.conns c x hx).2
    simp only [hp, PhaseOk] at h
    exact i.quiet ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl ⟨rfl, Nat.le_refl _, i.gave⟩ hx rfl rfl h.1 fun c' _ => still c'
  case noCommit c x u v known clk gave b hx hp hb _ =>
    have h := (i.conns c x hx).2
    simp only [hp, PhaseOk] at h
    have hc := h.1
    by_cases hr : s.right = some c
    · simp only [S.opens, hr, beq_self_eq_true, ite_true]
      exact i.quiet ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl ⟨rfl, Nat.le_refl _, i.gave⟩ hx rfl rfl ⟨⟨by simp [S.setConn], by simp [S.setConn]⟩, h.2.1.1, h.2.1.2, h.2.1.3⟩
        fun c' hn => ⟨ne_some hr hn, ne_some hc hn, fun h => by rw [hr] at h; cases h; exact absurd rfl hn⟩
    · simp only [S.opens, beq_eq_false_iff_ne.mpr hr, Bool.false_eq_true, ite_false]
      exact i.quiet ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl ⟨rfl, Nat.le_refl _, i.gave⟩ hx rfl rfl ⟨⟨hr, by simp [S.setConn]⟩, h.2.1.1, h.2.1.2, h.2.1.3⟩ fun c' hn => ⟨.rfl, ne_some hc hn, fun _ _ h => h⟩
  case right c x r l sec chg hx hp hr hs hw =>
    have h := (i.conns c x hx).2
    simp only [hp, PhaseOk] at h
    obtain ⟨h1, h2, h3⟩ := h
    have hg := List.getElem?_eq_getElem (l := s.segs) (i := s.last) (by have := i.batch.ne; simp only [S.last]; omega)
    refine i.quiet ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl ⟨rfl, Nat.le_refl _, i.gave⟩ hx rfl rfl
      ⟨⟨rfl, h1.2⟩, ⟨h2, Nat.le_refl _, fun h => ⟨not_lost _, fun _ => ?_⟩⟩, ⟨by simp, fun _ => ⟨_, hg, by simp⟩⟩, by simp⟩
      fun c' hn => ⟨by simp [hr, Ne.symm hn], .rfl, fun h => by simp [hr] at h⟩
    simp only [show sec ≠ 0 from Nat.pos_iff_ne_zero.mp h, ite_false]; exact Nat.le_refl _
  case reserve c x u known clk y g hx hp hc hu hg =>
    have h := (i.conns c x hx).2
    simp only [hp, PhaseOk] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine i.quiet ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl ⟨rfl, Nat.le_refl _, i.gave⟩ hx rfl rfl
      ⟨h1, ⟨h2.1, h2.2, h2.3⟩, ⟨fun k hk => ?_, fun hgen => ⟨g, hg, fun k hk => ?_⟩⟩, h4⟩ fun c' hn => ⟨.rfl, .rfl, fun h => by rw [h1.1] at h; cases h; exact absurd rfl hn⟩
    · rcases List.mem_append.mp hk with hk | hk
      · exact List.mem_cons_of_mem _ (h3.1 k hk)
      · simp only [List.mem_singleton] at hk; subst hk; exact List.mem_cons_self
    · rcases List.mem_append.mp hk with hk | hk
      · obtain ⟨g', h6, h7⟩ := h3.2 hu
        rw [hg] at h6; cases h6; exact h7 k hk
      · simp only [List.mem_singleton] at hk; subst hk; rfl
  case leave c x w rest hx hq hv =>
    have k : Keep p s { s.setConn c { x with queue := rest } with delivered := s.delivered ++ [(w.id, w.out)] } := .still rfl ⟨rfl, rfl⟩ (Nat.le_refl _) (Nat.le_refl _) ⟨rfl, Nat.le_refl _⟩
    have m : Mine p s { s.setConn c { x with queue := rest } with delivered := s.delivered ++ [(w.id, w.out)] } c := by same
    exact i.quiet ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl ⟨rfl, Nat.le_refl _, i.gave⟩ hx rfl rfl (k.phase m (i.conns c x hx).2) fun c' _ => still c'
  case lost c x w rest hx hq hv =>
    have k : Keep p s { s.setConn c { x with queue := rest, phase := if w.more then .idle else x.phase } with refused := s.refused ++ [w.id] } :=
      .still rfl ⟨rfl, rfl⟩ (Nat.le_refl _) (Nat.le_refl _) ⟨rfl, Nat.le_refl _⟩
    have m : Mine p s { s.setConn c { x with queue := rest, phase := if w.more then .idle else x.phase } with refused := s.refused ++ [w.id] } c :=
      by same
    refine i.quiet ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl ⟨rfl, Nat.le_refl _, i.gave⟩ hx rfl rfl ?_ fun c' _ => still c'
    have h := (i.conns c x hx).2
    by_cases hm : w.more = true
    · refine Eq.mpr (congrArg (PhaseOk p _ c) (show (if w.more then .idle else x.phase) = .idle by simp [hm])) ?_
      obtain ⟨r, l, n, must, clk, h1, _⟩ := (a.told.conns c _ (at_ hx)).more w (by simp [absConn, hq]) hm
      cases hph : x.phase with
      | ready r l sec chg => rw [hph] at h; exact h.1
      | idle => simp [absConn, hph, absPhase] at h1
      | _ => simp only [absConn, hph, absPhase] at h1; split at h1 <;> simp at h1
    · exact Eq.mpr (congrArg (PhaseOk p _ c) (show (if w.more then .idle else x.phase) = x.phase by simp [hm])) (k.phase m h)
  case batch b hb hn _ =>
    refine i.still ⟨i.batch.ne, i.batch.synced, fun k st h => ?_, i.batch.dur⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (Nat.le_refl _) (Nat.le_refl _) i.gave fun c x hx => ⟨(i.conns c x hx).1, ?_⟩
    · rcases hb k st h with ⟨_, h1, h2⟩ | ⟨st', h1⟩
      · subst h1; exact ⟨h2, Nat.le_refl _⟩
      · exact nb k st' h1
    · have k : Keep p s { s with batch := b } := .still rfl ⟨rfl, rfl⟩ (Nat.le_refl _) (Nat.le_refl _) ⟨rfl, Nat.le_refl _⟩
      have m : Mine p s { s with batch := b } c := by same
      exact k.phase m (i.conns c x hx).2
  case stored n st hb =>
    obtain ⟨h1, h2⟩ := nb n st hb
    refine i.still ⟨i.batch.ne, rfl, by simp, h2⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (Nat.le_of_lt h1) (Nat.le_refl _) i.gave fun c x hx => ⟨(i.conns c x hx).1, ?_⟩
    have k : Keep p s { s with batch := none, synced := n, dur := n } := .still rfl ⟨rfl, rfl⟩ (Nat.le_of_lt h1) (Nat.le_refl _) ⟨rfl, Nat.le_refl _⟩
    have m : Mine p s { s with batch := none, synced := n, dur := n } c := by same
    exact k.phase m (i.conns c x hx).2
  case free c x u v d known chg clk b hx hp hl hb hw hk =>
    have h := (i.conns c x hx).2
    simp only [hp, PhaseOk] at h
    obtain ⟨h1, _, _, h4, _⟩ := h
    obtain ⟨g, h5, _⟩ := h4 hl
    have hv : v ≤ s.last := by simp only [S.last]; grind
    rw [S.placed, after_good]
    exact i.add (v := v) rfl rfl ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl ⟨rfl, Nat.le_refl _, ig⟩ (hpt hv _) hx rfl rfl (after_phase h1)
      fun c' _ => ⟨.rfl, .rfl, fun _ _ h => h, fun _ g hg => hpc hv _ g hg⟩
  case place c x u v known t b hx hp hl hc hb h1' h2' =>
    have h := (i.conns c x hx).2
    simp only [hp, PhaseOk] at h
    obtain ⟨h1, _, _, h4, _, _, _, h8, _⟩ := h
    obtain ⟨g, h5, _⟩ := h4 hl
    have hv : v ≤ s.last := by simp only [S.last]; grind
    rw [hb] at h8
    rw [S.placed, after_good]
    exact i.add (v := v) rfl rfl ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl ⟨rfl, Nat.le_refl _, ig⟩ (Nat.max_le.mpr ⟨Nat.le_trans h8 (Nat.le_max_right _ _), hpt hv _⟩) hx rfl rfl (after_phase h1)
      fun c' _ => ⟨.rfl, .rfl, fun _ _ h => h, fun h => by simp [hc] at h⟩
  case placeLate c x u v known t b hx hp hl hc hb =>
    have h := (i.conns c x hx).2
    simp only [hp, PhaseOk] at h
    obtain ⟨h1, _, _, h4, _⟩ := h
    obtain ⟨g, h5, _⟩ := h4 hl
    have hv : v ≤ s.last := by simp only [S.last]; grind
    rw [S.placed, after_good]
    exact i.add (v := v) rfl rfl ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl ⟨rfl, Nat.le_refl _, ig⟩ (hpt hv _) hx rfl rfl (after_phase h1)
      fun c' _ => ⟨.rfl, .rfl, fun _ _ h => h, fun h => by simp [hc] at h⟩
  case readOver c x u v known clk gave g b T late ex hx hp hg hu hb h1' hT hl hw =>
    have hcx := i.conns c x hx
    have h := hcx.2
    simp only [hp, PhaseOk] at h
    obtain ⟨hc, _, h3, h4, _⟩ := h
    have hword : let w := s.gave.modify x.worker (max (block b.clock clk))
        s.gave.length = w.length ∧ s.gaveMax ≤ w.foldl max 0 ∧ w.foldl max 0 ≤ s.now ∧ T ≤ max (s.time s.last) (w.foldl max 0) := by
      have h5 := foldl_max_modify (a := 0) (t := block b.clock clk) hcx.1
      have h6 := block_le b.clock clk
      have h7 := h3.1
      simp only [S.gaveMax, List.length_modify, true_and] at *
      omega
    generalize s.gave.modify x.worker (max (block b.clock clk)) = W at *
    rw [S.placed, after_good]
    by_cases hr : s.right = some c
    · simp only [S.opens, hr, beq_self_eq_true, ite_true]
      exact i.add (v := s.last) rfl rfl ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl ⟨hword.1, hword.2.1, hword.2.2.1⟩ hword.2.2.2 hx rfl rfl (after_phase ⟨by simp [S.setConn], by simp [S.setConn]⟩)
        fun c' hn => ⟨ne_some hr hn, ne_some hc hn, fun h => by rw [hr] at h; cases h; exact absurd rfl hn, fun h => by rw [hc] at h; cases h; exact absurd rfl hn⟩
    · simp only [S.opens, beq_eq_false_iff_ne.mpr hr, Bool.false_eq_true, ite_false]
      exact i.add (v := s.last) rfl rfl ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl ⟨hword.1, hword.2.1, hword.2.2.1⟩ hword.2.2.2 hx rfl rfl (after_phase ⟨hr, by simp [S.setConn]⟩)
        fun c' hn => ⟨.rfl, ne_some hc hn, fun _ _ h => h, fun h => by rw [hc] at h; cases h; exact absurd rfl hn⟩
  case publish c x u v known clk gave g b T late ex hx hp hg hu hb h1' hT hl hw =>
    have h := (i.conns c x hx).2
    simp only [hp, PhaseOk] at h
    have hc := h.1
    have hd : ∀ x, x ∉ b.writes.map (·.1) → Tables.get (Tables.put g.d b.writes) x = Tables.get g.d x := Lawful.keep _ _
    rw [after_good]
    by_cases hr : s.right = some c
    · simp only [S.opens, hr, beq_self_eq_true, ite_true]
      exact i.append rfl rfl ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl rfl ⟨rfl, rfl⟩ hg hd hx rfl rfl (after_phase ⟨by simp [S.setConn], by simp [S.setConn]⟩)
        fun c' hn => ⟨ne_some hr hn, ne_some hc hn, by rw [hc]; simpa using Ne.symm hn, fun h => by rw [hr] at h; cases h; exact absurd rfl hn⟩
    · simp only [S.opens, beq_eq_false_iff_ne.mpr hr, Bool.false_eq_true, ite_false]
      refine i.append rfl rfl ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl rfl ⟨rfl, rfl⟩ hg hd hx rfl rfl (after_phase ⟨hr, by simp [S.setConn]⟩)
        fun c' hn => ⟨.rfl, ne_some hc hn, by rw [hc]; simpa using Ne.symm hn, fun _ => ⟨fun _ h => h, fun y hy hy' => ?_⟩⟩
      obtain ⟨q, h5, rfl⟩ := List.mem_map.mp hy'
      exact (h1' hr).2 q h5 hy
  case back n st hb hc =>
    have hl : ∀ v g, g ≤ s.gen → ({ s with segs := s.segs.take (s.dur + 1), info := s.info.take (s.dur + 1), gen := s.gen + 1, ends := s.ends ++ [s.dur], batch := none } : S R D X V L O).lost v g =
        if g = s.gen then decide (s.dur < v) else s.lost v g := by
      intro v g hg
      have h1 : (g != s.gen + 1) = true := by simp; omega
      simp only [S.lost, h1, Bool.true_and, getD_snoc, i.gens]
      by_cases h : g = s.gen
      · simp [h]
      · have : g < s.gen := by omega
        simp [h, this]
    have hv : ∀ v g, g ≤ s.gen → ({ s with segs := s.segs.take (s.dur + 1), info := s.info.take (s.dur + 1), gen := s.gen + 1, ends := s.ends ++ [s.dur], batch := none } : S R D X V L O).lost v g = false →
        v ≤ s.dur ∧ s.lost v g = false := by
      intro v g hg h
      rw [hl v g hg] at h
      split at h
      · rename_i h'; subst h'; simp only [decide_eq_false_iff_not, Nat.not_lt] at h; exact ⟨h, not_lost v⟩
      · rename_i h'; exact ⟨i.lost_le hg h h', h⟩
    have k : Keep p s { s with segs := s.segs.take (s.dur + 1), info := s.info.take (s.dur + 1), gen := s.gen + 1, ends := s.ends ++ [s.dur], batch := none } := by
      refine ⟨Nat.le_refl _, ⟨rfl, Nat.le_refl _⟩, Nat.le_succ _, fun v g hg h => (hv v g hg h).2, fun v g hg h h' => ⟨?_, fun h => ?_⟩, fun v g b hg h h' => ⟨b, ?_, rfl⟩, fun v g hg h e he => ?_⟩
      · rw [hl v g hg]; split
        · rename_i h''; simpa using h' h''
        · exact h
      · exact absurd h (by show g ≠ s.gen + 1; omega)
      · have := (hv v g hg h).1
        show (s.segs.take (s.dur + 1))[v]? = _
        rw [List.getElem?_take, ite_eq_left (by omega)]; exact h'
      · have := (hv v g hg h).1
        rw [mem_upTo] at he ⊢
        obtain ⟨j, a, h1, h2, h3⟩ := he
        refine ⟨j, a, h1, ?_, h3⟩
        show (s.segs.take (s.dur + 1))[j]? = _
        rw [List.getElem?_take, ite_eq_left (by omega)]; exact h2
    refine i.cut nd rfl rfl ⟨rfl, i.batch.synced, rfl⟩ rfl rfl (by simp [i.gens]) (fun e he => ?_) fun c x hx => ⟨(i.conns c x hx).1, ?_⟩
    · rcases List.mem_append.mp he with he | he
      · exact i.endsLe e he
      · simp only [List.mem_singleton] at he; omega
    · refine k.phase ⟨.rfl, .rfl, fun h => by simp [hc] at h, fun _ u known hu hh => ⟨hh.1, fun h => ?_⟩⟩ (i.conns c x hx).2
      exact absurd h (by show u.gen ≠ s.gen + 1; omega)
  case die w cl ri re _ hc hr =>
    have k : Keep p s { s with closing := cl, right := ri, reserved := re, conns := s.conns.map fun x => if x.worker == w then { x with phase := .idle, queue := [] } else x } :=
      .still rfl ⟨rfl, rfl⟩ (Nat.le_refl _) (Nat.le_refl _) ⟨rfl, Nat.le_refl _⟩
    refine i.still ⟨i.batch.ne, i.batch.synced, nb, nd⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (Nat.le_refl _) (Nat.le_refl _) ig fun c y hy => ?_
    obtain ⟨x, hx, rfl⟩ : ∃ x, s.conns[c]? = some x ∧ (if x.worker == w then { x with phase := .idle, queue := [] } else x) = y := by simpa using hy
    have h := i.conns c x hx
    split
    · rename_i hw
      have hw : x.worker = w := by simpa using hw
      refine ⟨h.1, ?_, ?_⟩
      · rcases hr with ⟨⟨h1, _⟩, h2⟩ | ⟨h1, _⟩
        · intro h3; exact h2 c x (h1 ▸ h3) hx hw
        · simp [h1]
      · rcases hc with ⟨h1, h2⟩ | ⟨h1, _⟩
        · intro h3; exact h2 c x (h1 ▸ h3) hx hw
        · simp [h1]
    · rename_i hw
      have hw : x.worker ≠ w := by simpa using hw
      refine ⟨h.1, k.phase ?_ h.2⟩
      refine .still ?_ ?_ ?_ ?_ ?_
      · exact ⟨rfl, rfl, rfl⟩
      · exact Nat.le_refl _
      · show ri = some c ↔ _
        rcases hr with ⟨⟨h1, _⟩, _⟩ | ⟨h1, _, h2⟩
        · rw [h1]
        · exact ⟨fun h3 => by simp [h1] at h3, fun h3 => absurd (h2 c x h3 hx) hw⟩
      · show cl = some c ↔ _
        rcases hc with ⟨h1, _⟩ | ⟨h1, h2⟩
        · rw [h1]
        · exact ⟨fun h3 => by simp [h1] at h3, fun h3 => absurd (h2 c x h3 hx) hw⟩
      · intro h3
        rcases hr with ⟨⟨_, h1⟩, _⟩ | ⟨_, _, h2⟩
        · rw [show re = s.reserved from h1]; exact fun _ h => h
        · exact absurd (h2 c x h3 hx) hw
  case restart m _ hm =>
    refine i.cut hm.2 rfl rfl ⟨rfl, rfl, rfl⟩ rfl rfl rfl (by simp [S.restart]) fun c y hy => ?_
    obtain ⟨x, hx, rfl⟩ : ∃ x, s.conns[c]? = some x ∧ { x with phase := .idle, queue := [] } = y := by simpa [S.restart] using hy
    exact ⟨(i.conns c x hx).1, by simp [S.restart], by simp [S.restart]⟩

end Cores.Commit
