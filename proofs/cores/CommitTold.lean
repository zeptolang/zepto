import CommitRight
/-!
# The design that will be built: what a client can observe, and which clock a section has read
-/
namespace Cores.Commit
open Cores
set_option linter.unusedSectionVars false
variable {R D X V L O : Type} [BEq X] [LawfulBEq X] [Tables D X V] [Lawful D X V] [Inhabited V] {p : CProg R X V L O}

/-- Any number of steps. -/
inductive Steps (p : CProg R X V L O) (rules : CRules) : S R D X V L O → S R D X V L O → Prop
  | refl {s} : Steps p rules s s
  | step {s s' s''} (a : CAct) : Steps p rules s s' → step p rules s' a = some s'' → Steps p rules s s''

variable {d₀ : D} {workers : Nat} {todo : List (Nat × List R)}

theorem Steps.reach {rules : CRules} {s s' : S R D X V L O} (h : Reach p rules d₀ workers todo s) (h' : Steps p rules s s') : Reach p rules d₀ workers todo s' := by
  induction h' with
  | refl => exact h
  | step a _ hs ih => exact .step a ih hs

theorem Steps.moves (hp : Honest p) (hw : ∀ t ∈ todo, t.1 < workers) {s s' : S R D X V L O} (h : Reach p good d₀ workers todo s) (h' : Steps p good s s') :
    Moves p.toProg (s.abs p) (s'.abs p) := by
  induction h' with
  | refl => exact .refl
  | step a h1 hs ih => exact ih.trans (commit_moves hp hw (h1.reach h) hs)

theorem Reach.moves (hp : Honest p) (hw : ∀ t ∈ todo, t.1 < workers) {s : S R D X V L O} (h : Reach p good d₀ workers todo s) :
    Moves p.toProg (C.init d₀ (todo.map (·.2))) (s.abs p) := by
  induction h with
  | init =>
    have : (Commit.init d₀ workers todo : S R D X V L O).abs p = C.init d₀ (todo.map (·.2)) := by simp [Commit.init, S.abs, C.init, absConn, absPhase]
    rw [this]; exact .refl
  | step a h hs ih => exact ih.trans (commit_moves hp hw h hs)

/-- The number of the next section of the route that has not begun. -/
def CPhase.next? : CPhase R D X V L → Option Nat
  | .idle | .fails _ => none
  | .ready _ _ sec _ => some sec
  | .runs u _ _ _ _ _ | .asks u _ _ _ | .commits u _ _ _ _ | .way u _ _ => some (u.sec + 1)

/-- Section `i` has not begun: its request was not taken yet, or its route has not come so far. -/
def S.yet (s : S R D X V L O) (i : Id) : Prop :=
  ∃ x, s.conns[i.1]? = some x ∧ (x.req < i.2.1 ∨ x.req = i.2.1 ∧ ∃ n, x.phase.next? = some n ∧ n ≤ i.2.2)

theorem S.yet.abs {s : S R D X V L O} {i : Id} (h : s.yet i) : (s.abs p).yet i := by
  obtain ⟨x, h1, h2⟩ := h
  refine ⟨_, at_ h1, h2.imp_right fun ⟨h3, n, h4, h5⟩ => ⟨h3, ?_⟩⟩
  cases hp : x.phase <;> simp only [hp, CPhase.next?, Option.some.injEq, reduceCtorEq] at h4 <;> subst h4 <;> simp only [absConn, hp, absPhase]
  case ready => exact ⟨_, rfl, h5⟩
  all_goals split <;> refine ⟨_, rfl, ?_⟩ <;> omega

/-- **A client cannot tell it from one thread**, for this design: `real_time`. If section `i` (an answer, an event, a request to another service) had left in
state `s₁`, and section `e` had not begun then, `i` stands before `e` in the order of `commit_right`. -/
theorem commit_real_time (hp : Honest p) (hw : ∀ t ∈ todo, t.1 < workers) {s₁ s₂ : S R D X V L O} (h₁ : Reach p good d₀ workers todo s₁) (h₂ : Steps p good s₁ s₂)
    {i : Id} (hi : i ∈ s₁.delivered.map (·.1)) {e : Exec R L O} (he : e ∈ (s₂.abs p).order) (hy : s₁.yet e.id) :
    ∃ before after a, (s₂.abs p).order = before ++ e :: after ∧ a ∈ before ∧ a.id = i :=
  real_time (h₁.moves hp hw) (h₂.moves hp hw h₁) hi he hy.abs

/-- Requests that are sent on one connection without waiting for the answers take effect in their order: `same_connection`. -/
theorem commit_same_connection (hp : Honest p) (hw : ∀ t ∈ todo, t.1 < workers) {s : S R D X V L O} (h : Reach p good d₀ workers todo s) {i : Id} (hi : i ∈ s.delivered.map (·.1))
    {e : Exec R L O} (he : e ∈ (s.abs p).order) (hc : i.1 = e.id.1) (hq : i.2.1 < e.id.2.1) : ∃ before after a, (s.abs p).order = before ++ e :: after ∧ a ∈ before ∧ a.id = i :=
  same_connection (h.moves hp hw) hi he hc hq

/-- The answers of a connection leave in the order of its requests, 500 too: `in_order`. -/
theorem commit_in_order (hp : Honest p) (hw : ∀ t ∈ todo, t.1 < workers) {s₁ s₂ : S R D X V L O} (h₁ : Reach p good d₀ workers todo s₁) (h₂ : Steps p good s₁ s₂)
    {i j : Id} (hj : j ∈ (s₁.abs p).answered) (hi : i ∈ (s₂.abs p).answered) (hn : i ∉ (s₁.abs p).answered) (hc : j.1 = i.1) : j.lt i :=
  in_order (h₁.moves hp hw) (h₂.moves hp hw h₁) hj hi hn hc

/-! ## The clock that a section has read -/

/-- Section `e` stands on the tables `d`. -/
def Stands (s : S R D X V L O) (e : Exec R L O) (d : D) : Prop :=
  ∃ (j : Nat) (g : Seg R D L O), s.segs[j]? = some g ∧ (e ∈ g.reads ∧ d = g.d ∨ g.made = some e ∧ ∃ i g₀, j = i + 1 ∧ s.segs[i]? = some g₀ ∧ d = g₀.d)

theorem Stands.cut {s s' : S R D X V L O} {m : Nat} (h1 : s'.segs = s.segs.take m) {e : Exec R L O} {d : D} (h : Stands s' e d) : Stands s e d := by
  have hget : ∀ (j : Nat) (g : Seg R D L O), s'.segs[j]? = some g → s.segs[j]? = some g := by
    intro j g hj; rw [h1, List.getElem?_take] at hj; split at hj <;> simp_all
  obtain ⟨j, g, hg, h | ⟨h, i, g₀, h2, h3, h4⟩⟩ := h
  · exact ⟨j, g, hget j g hg, .inl h⟩
  · exact ⟨j, g, hget j g hg, .inr ⟨h, i, g₀, h2, hget i g₀ h3, h4⟩⟩

theorem Stands.add {s s' : S R D X V L O} {v : Nat} {n : Exec R L O} {g : Seg R D L O} (h1 : s'.segs = modifyAt s.segs v (insertRead · n)) (hg : s.segs[v]? = some g)
    {e : Exec R L O} {d : D} (h : Stands s' e d) : Stands s e d ∨ e = n ∧ d = g.d := by
  have hget : ∀ (j : Nat) (a : Seg R D L O), s'.segs[j]? = some a → ∃ a', s.segs[j]? = some a' ∧ a.d = a'.d ∧ a.made = a'.made ∧ (e ∈ a.reads → e ∈ a'.reads ∨ e = n ∧ j = v) := by
    intro j a hj
    rw [h1, getElem?_modifyAt] at hj
    split at hj
    · rename_i hv
      obtain ⟨a', h7, rfl⟩ := Option.map_eq_some_iff.mp hj
      refine ⟨a', h7, rfl, rfl, fun ha => ?_⟩
      have := insertRead_split a' n
      simp only [insertRead, List.mem_append, List.mem_cons] at ha
      rw [this, List.mem_append]
      grind
    · exact ⟨a, hj, rfl, rfl, .inl⟩
  obtain ⟨j, a, ha, h | ⟨h, i, g₀, h2, h3, h4⟩⟩ := h
  · obtain ⟨a', h5, h6, _, h7⟩ := hget j a ha
    rcases h7 h.1 with h8 | ⟨h8, rfl⟩
    · exact .inl ⟨j, a', h5, .inl ⟨h8, h.2.trans h6⟩⟩
    · rw [hg] at h5; cases h5; exact .inr ⟨h8, h.2.trans h6⟩
  · obtain ⟨a', h5, _, h6, _⟩ := hget j a ha
    obtain ⟨b', h7, h8, _⟩ := hget i g₀ h3
    exact .inl ⟨j, a', h5, .inr ⟨h6 ▸ h, i, b', h2, h7, h4.trans h8⟩⟩

theorem Stands.snoc {s s' : S R D X V L O} {n : Exec R L O} {g g' : Seg R D L O} (h1 : s'.segs = s.segs ++ [g']) (hn : g'.made = some n ∧ g'.reads = []) (hg : s.segs[s.last]? = some g)
    {e : Exec R L O} {d : D} (h : Stands s' e d) : Stands s e d ∨ e = n ∧ d = g.d := by
  have hget : ∀ (j : Nat) (a : Seg R D L O), s'.segs[j]? = some a → s.segs[j]? = some a ∨ j = s.segs.length ∧ a = g' := by
    intro j a hj; rw [h1, List.getElem?_append] at hj; grind
  have hl : s.segs.length = s.last + 1 := by simp only [S.last] at hg ⊢; grind
  obtain ⟨j, a, ha, h | ⟨h, i, g₀, h2, h3, h4⟩⟩ := h
  · rcases hget j a ha with h5 | ⟨_, rfl⟩
    · exact .inl ⟨j, a, h5, .inl h⟩
    · rw [hn.2] at h; simp at h
  · have h6 : s.segs[i]? = some g₀ := by
      rcases hget i g₀ h3 with h6 | ⟨h6, _⟩
      · exact h6
      · have : s'.segs.length = s.segs.length + 1 := by simp [h1]
        grind
    rcases hget j a ha with h5 | ⟨h5, rfl⟩
    · exact .inl ⟨j, a, h5, .inr ⟨h, i, g₀, h2, h6, h4⟩⟩
    · rw [hn.1] at h; cases h
      have : i = s.last := by omega
      rw [this, hg] at h6; cases h6
      exact .inr ⟨rfl, h4⟩

/-- The section that runs. -/
def CPhase.runs? : CPhase R D X V L → Option Nat
  | .runs u _ _ _ _ _ | .asks u _ _ _ | .commits u _ _ _ _ | .way u _ _ => some u.sec
  | _ => none

/-- What it has read of the clock, it has read at `t₁` or later. -/
def CPhase.after (p : CProg R X V L O) (t₁ : Nat) : CPhase R D X V L → Prop
  | .runs _ _ _ _ _ clk | .way _ _ clk => ∀ t, clk = some t → t₁ ≤ t
  | .asks _ _ _ t => t₁ ≤ t
  | .commits u _ known clk _ => (only p u.r u.l known clk).clock = 0 ∨ t₁ ≤ clk
  | _ => True

/-- For sections that had not begun in state `s₁`. -/
structure Fresh (p : CProg R X V L O) (s₁ s : S R D X V L O) : Prop where
  now : s₁.now ≤ s.now
  conns : ∀ (c : Nat) x, s.conns[c]? = some x → ∀ n, x.phase.runs? = some n → s₁.yet (c, x.req, n) → x.phase.after p s₁.now
  order : ∀ e d, Stands s e d → s₁.yet e.id → ∃ t, s₁.now ≤ t ∧ t ≤ s.now ∧ p.run e.r e.l (Tables.get d) t = p.run e.r e.l (Tables.get d) e.clk

theorem cconn_set {l : List (CConn R D X V L O)} {P : Nat → CConn R D X V L O → Prop} {c : Nat} {y : CConn R D X V L O} (hy : P c y)
    (h : ∀ (c' : Nat) x, l[c']? = some x → P c' x) : ∀ (c' : Nat) x, (l.set c y)[c']? = some x → P c' x := by
  intro c' z hz
  by_cases hc : c = c'
  · subst hc
    have : c < l.length := by grind
    rw [List.getElem?_set] at hz; simp only [this, ite_true, Option.some.injEq] at hz; subst hz; exact hy
  · rw [List.getElem?_set_ne hc] at hz; exact h c' z hz

theorem after_none (x : CConn R D X V L O) (w : Wait O) (r : R) (sec : Nat) (b : Bool) (n : Option L) : (x.after good w r sec b n).phase.runs? = none := by
  rw [after_good]; cases n <;> rfl

theorem Fresh.step (hp' : Honest p) {todo : List (List R)} {s₁ s s' : S R D X V L O} (f : Fresh p s₁ s) (i : Ok p s) (a : Inv p.toProg d₀ todo (s.abs p)) (h : CMove p s s') :
    Fresh p s₁ s' := by
  -- a step that leaves the history alone
  have still : ∀ {s' : S R D X V L O} {c : Nat} {y : CConn R D X V L O}, s'.segs = s.segs → s'.now = s.now → s'.conns = s.conns.set c y →
      (∀ n, y.phase.runs? = some n → s₁.yet (c, y.req, n) → y.phase.after p s₁.now) → Fresh p s₁ s' := by
    intro s' c y h1 h2 h3 hy
    refine ⟨by rw [h2]; exact f.now, by rw [h3]; exact cconn_set hy f.conns, ?_⟩
    rintro e d ⟨j, g, h4, h5⟩
    rw [h2]; rw [h1] at h4 h5
    exact f.order e d ⟨j, g, h4, h5⟩
  -- a section gets its place
  have put : ∀ {s' : S R D X V L O} {c : Nat} {x : CConn R D X V L O} {u : Run R L} {n : Exec R L O} {g : Seg R D L O} {w r sec b nx}, s.conns[c]? = some x → x.phase.runs? = some u.sec →
      (∀ e d, Stands s' e d → Stands s e d ∨ e = n ∧ d = g.d) → s'.now = s.now → s'.conns = s.conns.set c (x.after good w r sec b nx) → n.id = (c, x.req, u.sec) → n.r = u.r ∧ n.l = u.l →
      (x.phase.after p s₁.now → ∃ t, s₁.now ≤ t ∧ t ≤ s.now ∧ p.run u.r u.l (Tables.get g.d) t = p.run u.r u.l (Tables.get g.d) n.clk) → Fresh p s₁ s' := by
    intro s' c x u n g w r sec b nx hx hu h1 h2 h3 h4 h5 h6
    refine ⟨by rw [h2]; exact f.now, by rw [h3]; exact cconn_set (by rw [after_none]; simp) f.conns, ?_⟩
    intro e d h7 hy
    rw [h2]
    rcases h1 e d h7 with h8 | ⟨rfl, rfl⟩
    · exact f.order e d h8 hy
    · rw [h5.1, h5.2]
      rw [h4] at hy
      exact h6 (f.conns c x hx _ hu hy)
  have opens : ∀ ex b, (S.opens { s with excused := ex } b).segs = s.segs ∧ (S.opens { s with excused := ex } b).now = s.now ∧ (S.opens { s with excused := ex } b).conns = s.conns := by
    intro ex b; simp only [S.opens]; split <;> exact ⟨rfl, rfl, rfl⟩
  cases h
  case tick n => exact ⟨Nat.le_trans f.now (Nat.le_add_right _ _), f.conns, fun e d h hy => by obtain ⟨t, h1, h2, h3⟩ := f.order e d h hy; exact ⟨t, h1, Nat.le_trans h2 (Nat.le_add_right _ _), h3⟩⟩
  case start hx hp ht => exact still rfl rfl rfl (by simp [CPhase.runs?])
  case begin hx hp hs hw hv hg => exact still rfl rfl rfl (by simp [CPhase.after])
  case clockRun hx hp => exact still rfl rfl rfl (by intro _ _ _ t h; cases h; exact f.now)
  case clockWay hx hp => exact still rfl rfl rfl (by intro _ _ _ t h; cases h; exact f.now)
  case forward c x u v d known clk n g hx hp hg hu hv hn hs =>
    have h := f.conns c x hx
    rw [hp] at h
    exact still rfl rfl rfl h
  case anew c x u chg s'' hx hs hs' => rcases hs' with ⟨rfl, _⟩ | ⟨_, _, _, _, _, _, rfl⟩ <;> exact still rfl rfl rfl (by simp [CPhase.runs?])
  case toCommit c x u v d known chg clk b hx hp hc hs hb hk _ =>
    have h := f.conns c x hx
    rw [hp] at h
    have hi := (i.conns c x hx).2
    simp only [hp, PhaseOk] at hi
    have he := on_same hi.2.2.2.2.1
    refine still rfl rfl rfl fun n h1 h2 => ?_
    show (only p u.r u.l (seen known (Tables.get d) b.looked) (clk.getD 0)).clock = 0 ∨ _
    rw [seen_same he]
    rw [he] at hb
    subst hb
    rw [only_seen hp']
    cases clk with
    | none => exact .inl (hk rfl)
    | some t => exact .inr (h n h1 h2 t rfl)
  case ask c x u v d known chg t b hx hp hl hb hw =>
    have h := f.conns c x hx
    rw [hp] at h
    exact still rfl rfl rfl fun n h1 h2 => h n h1 h2 t rfl
  case wayOver c x u known clk hx hp hc hl hk =>
    have h := f.conns c x hx
    rw [hp] at h
    refine still rfl rfl rfl fun n h1 h2 => ?_
    cases clk with
    | none => exact .inl (hk rfl)
    | some t => exact .inr (h n h1 h2 t rfl)
  case onceMore hx hp hl hg => exact still rfl rfl rfl (by simp [CPhase.after])
  case giveUp hx hp _ => exact still rfl rfl rfl (by simp [CPhase.runs?])
  case wayLost hx hp hc _ => exact still rfl rfl rfl (by simp [CPhase.runs?])
  case noCommit c x u v known clk gave b hx hp hb _ =>
    have h := opens s.excused (s.right == some c)
    exact still h.1 h.2.1 (by show (s.opens (s.right == some c)).conns.set _ _ = _; rw [show (s.opens (s.right == some c)).conns = s.conns from h.2.2]) (by simp [CPhase.runs?])
  case refuse hx hp hq => exact still rfl rfl rfl (by simp [CPhase.runs?])
  case right hx hp hr hs hw => exact still rfl rfl rfl (by simp [CPhase.after])
  case reserve c x u known clk y g hx hp hc hu hg =>
    have h := f.conns c x hx
    rw [hp] at h
    exact still rfl rfl rfl h
  case leave c x w rest hx hq hv => exact still rfl rfl rfl (f.conns c x hx)
  case lost c x w rest hx hq hv =>
    refine still rfl rfl rfl fun n h1 => ?_
    simp only at h1 ⊢
    split at h1
    · simp [CPhase.runs?] at h1
    · rename_i hm; simp only [hm]; exact f.conns c x hx n h1
  case batch => exact ⟨f.now, f.conns, f.order⟩
  case stored hb => exact ⟨f.now, f.conns, f.order⟩
  case back => exact ⟨f.now, f.conns, fun e d h => f.order e d (h.cut rfl)⟩
  case die =>
    refine ⟨f.now, fun c y hy => ?_, f.order⟩
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp ((List.getElem?_map ..).symm.trans hy)
    split
    · simp [CPhase.runs?]
    · exact f.conns c x hx
  case restart m _ hm =>
    refine ⟨f.now, fun c y hy => ?_, fun e d h => f.order e d (h.cut rfl)⟩
    obtain ⟨x, hx, rfl⟩ : ∃ x, s.conns[c]? = some x ∧ { x with phase := .idle, queue := [] } = y := by simpa [S.restart] using hy
    simp [CPhase.runs?]
  case free c x u v d known chg clk b hx hp hl hb hw hk =>
    have h := (i.conns c x hx).2
    simp only [hp, PhaseOk] at h
    obtain ⟨_, _, h3, h4, h5, _⟩ := h
    obtain ⟨g, hg, rfl⟩ := h4 hl
    rw [on_same h5] at hb
    refine put (u := u) hx (by rw [hp]; rfl) (fun e d h => h.add rfl hg) rfl rfl rfl ⟨rfl, rfl⟩ fun _ => ⟨s.now, f.now, Nat.le_refl _, ?_⟩
    rw [told_place hp' hb (by rw [hk]; simp), told_place hp' hb (by rw [hk]; simp)]
  case place c x u v known t b hx hp hl hc hb h1 h2 =>
    have h := (i.conns c x hx).2
    simp only [hp, PhaseOk] at h
    obtain ⟨_, _, h3, h4, h5, h6, h7, _, h8, _⟩ := h
    obtain ⟨g, hg, h9⟩ := h4 hl
    have hb' := (only_eq hp' h9 h5).trans hb
    have hblock : s.point v u.before / b.clock ≤ t / b.clock := by
      rcases point_mem (p := p) s v u.before with h | ⟨e, h10, h11, h12⟩
      · rw [h]; exact h2
      · obtain ⟨e', h13, h14, h15⟩ := h8 (lost_mono h3 hl) e.id h11
        rw [h12, eq_of_id a.told.nodup (order_sub _ e h10) (order_sub _ e' h13) h14.symm]
        exact Nat.div_le_div_right h15
    refine put (u := u) hx (by rw [hp]; rfl) (fun e d h => h.add rfl hg) rfl rfl rfl ⟨rfl, rfl⟩ fun hf => ⟨t, by rw [hp] at hf; exact hf, h7, ?_⟩
    exact hb'.trans (told_place hp' hb' (in_block hblock)).symm
  case placeLate c x u v known t b hx hp hl hc hb =>
    have h := (i.conns c x hx).2
    simp only [hp, PhaseOk] at h
    obtain ⟨_, _, h3, h4, h5, h6, h7, _⟩ := h
    obtain ⟨g, hg, h9⟩ := h4 hl
    exact put (u := u) hx (by rw [hp]; rfl) (fun e d h => h.add rfl hg) rfl rfl rfl ⟨rfl, rfl⟩ fun hf => ⟨t, by rw [hp] at hf; exact hf, h7, rfl⟩
  case readOver c x u v known clk gave g b T late ex hx hp hg hu hb h1 hT hl hw =>
    have h := (i.conns c x hx).2
    rw [hp] at h
    have hk := knows_newest i h hg hu (by rw [hb]; exact h1)
    obtain ⟨_, _, hC, h4, hW, _⟩ := h
    have hb' := (only_eq hp' hk hW).trans hb
    obtain ⟨_, _, h7⟩ := commit_place hp' i a hb' h4 hC.1 hT (hl.imp (fun h => ⟨h.1, h.2.2⟩) (·.1))
    obtain ⟨o1, o2, o3⟩ := opens ex (s.right == some c)
    refine put (u := u) (g := g) (n := ⟨(c, x.req, u.sec), u.r, u.l, T, false, b.out, b.next, u.before, late⟩) hx (by rw [hp]; rfl) (fun e d h => h.add ?_ hg) o2 (by simp only [S.placed, S.setConn, o3]; rfl) rfl ⟨rfl, rfl⟩ fun hf => ?_
    · simp only [S.placed, S.setConn, o1]
    · rw [hp] at hf
      rcases hf with hf | hf
      · rw [hb] at hf
        exact ⟨s.now, f.now, Nat.le_refl _, (told_place hp' hb' (by rw [hf]; simp)).trans h7.symm⟩
      · exact ⟨clk, hf, h4, hb'.trans h7.symm⟩
  case publish c x u v known clk gave g b T late ex hx hp hg hu hb h1 hT hl hw =>
    have h := (i.conns c x hx).2
    rw [hp] at h
    have hk := knows_newest i h hg hu (by rw [hb]; exact fun hr => (h1 hr).1)
    obtain ⟨_, _, hC, h4, hW, _⟩ := h
    have hb' := (only_eq hp' hk hW).trans hb
    obtain ⟨_, _, h7⟩ := commit_place hp' i a hb' h4 hC.1 hT (hl.imp (fun h => ⟨h.1, h.2.2⟩) (·.1))
    obtain ⟨o1, o2, o3⟩ := opens ex (s.right == some c)
    refine put (u := u) (g := g) (n := ⟨(c, x.req, u.sec), u.r, u.l, T, true, b.out, b.next, u.before, late⟩) hx (by rw [hp]; rfl) (fun e d h => h.snoc rfl ⟨rfl, rfl⟩ hg) o2 (by simp only [S.setConn, o3]; rfl) rfl ⟨rfl, rfl⟩ fun hf => ?_
    rw [hp] at hf
    rcases hf with hf | hf
    · rw [hb] at hf
      exact ⟨s.now, f.now, Nat.le_refl _, (told_place hp' hb' (by rw [hf]; simp)).trans h7.symm⟩
    · exact ⟨clk, hf, h4, hb'.trans h7.symm⟩

theorem Fresh.start {todo : List (List R)} {s : S R D X V L O} (a : Inv p.toProg d₀ todo (s.abs p)) : Fresh p s s := by
  have none : ∀ e ∈ (s.abs p).order, ¬ s.yet e.id := fun e he hy => a.told.begun he hy.abs
  refine ⟨Nat.le_refl _, ?_, ?_⟩
  · rintro c x hx n hn ⟨z, h1, h2⟩
    rw [hx] at h1; cases h1
    exfalso
    cases hp : x.phase <;> simp only [hp, CPhase.runs?, CPhase.next?, Option.some.injEq, reduceCtorEq] at hn h2
    all_goals subst hn; rcases h2 with h2 | ⟨_, m, h3, h4⟩ <;> omega
  · rintro e d ⟨j, g, hg, h⟩ hy
    refine absurd hy (none e (mem_order.mpr ⟨j, g, hg, ?_⟩))
    rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [Seg.execs, h]

theorem CMove.made {s s' : S R D X V L O} (h : CMove p s s') (ne : 0 < s.segs.length) : ∀ g, s'.segs[0]? = some g → ∃ g', s.segs[0]? = some g' ∧ g.made = g'.made := by
  have put : ∀ {v : Nat} {n : Exec R L O}, ∀ g, (modifyAt s.segs v (insertRead · n))[0]? = some g → ∃ g', s.segs[0]? = some g' ∧ g.made = g'.made := by
    intro v n g hg
    rw [getElem?_modifyAt] at hg
    split at hg
    · obtain ⟨g', h3, rfl⟩ := Option.map_eq_some_iff.mp hg; exact ⟨g', h3, rfl⟩
    · exact ⟨g, hg, rfl⟩
  have cut : ∀ m, ∀ g, (s.segs.take m)[0]? = some g → ∃ g', s.segs[0]? = some g' ∧ g.made = g'.made := by
    intro m g hg; rw [List.getElem?_take] at hg; split at hg <;> simp_all
  have opens : ∀ ex b, (S.opens { s with excused := ex } b).segs = s.segs := by intro ex b; simp only [S.opens]; split <;> rfl
  have same : ∀ g, s.segs[0]? = some g → ∃ g', s.segs[0]? = some g' ∧ g.made = g'.made := fun g hg => ⟨g, hg, rfl⟩
  cases h
  case anew hs' => rcases hs' with ⟨rfl, _⟩ | ⟨_, _, _, _, _, _, rfl⟩ <;> exact same
  case noCommit => intro g hg; exact same g (by rw [← opens s.excused]; exact hg)
  case free => exact put
  case place => exact put
  case placeLate => exact put
  case readOver => intro g hg; simp only [S.placed, S.setConn, opens] at hg; exact put g hg
  case publish => intro g hg; simp only [List.getElem?_append_left ne] at hg; exact same g hg
  case back => exact cut _
  case restart => exact cut _
  all_goals exact same

/-- Nothing has made the first tables. -/
theorem made_first (hp : Honest p) (hw : ∀ t ∈ todo, t.1 < workers) {s : S R D X V L O} (h : Reach p good d₀ workers todo s) : ∀ g, s.segs[0]? = some g → g.made = none := by
  induction h with
  | init => intro g h; simp only [Commit.init, List.getElem?_cons_zero, Option.some.injEq] at h; subst h; rfl
  | step a h hs ih =>
    have i := (reach_ok hp hw h).1.batch
    intro g hg
    obtain ⟨g', h1, h2⟩ := (cmoves p i hs).made i.ne g hg
    rw [h2, ih g' h1]

/-- **Which clock a section has read.** If section `e` had not begun in state `s₁`, everything that it did in the order (`e.clk`: what it stored, what it told, how it
went on) is what it does with a clock that is read at a time `t` after `s₁`, also if it is one of the late ones (E1): the time that a route stores or tells is never
older than its section. `A`, `d`: what stands before it, and the tables that this leaves. -/
theorem clock_read (hp : Honest p) (hw : ∀ t ∈ todo, t.1 < workers) {s₁ s₂ : S R D X V L O} (h₁ : Reach p good d₀ workers todo s₁) (h₂ : Steps p good s₁ s₂)
    {e : Exec R L O} (he : e ∈ (s₂.abs p).order) (hy : s₁.yet e.id) :
    ∃ A B d t, (s₂.abs p).order = A ++ e :: B ∧ Serial p.toProg d₀ A d ∧ s₁.now ≤ t ∧ t ≤ s₂.now ∧
      p.run e.r e.l (Tables.get d) t = p.run e.r e.l (Tables.get d) e.clk ∧ (p.run e.r e.l (Tables.get d) t).out = e.out ∧ (p.run e.r e.l (Tables.get d) t).next = e.next := by
  have f : Fresh p s₁ s₂ := by
    clear he
    induction h₂ with
    | refl => exact .start (reach_ok hp hw h₁).2
    | step a h hs ih => have i := reach_ok hp hw (h.reach h₁); exact ih.step hp i.1 i.2 (cmoves p i.1.batch hs)
  have h := h₂.reach h₁
  have i := (reach_ok hp hw h).2
  obtain ⟨j, g, hg, he'⟩ := mem_order.mp he
  -- what stands before it
  have : ∃ A B d, (s₂.abs p).order = A ++ e :: B ∧ Serial p.toProg d₀ A d ∧ Stands s₂ e d := by
    simp only [Seg.execs, List.mem_append, Option.mem_toList] at he'
    rcases he' with h1 | h1
    · cases j with
      | zero => rw [made_first hp hw h g hg] at h1; cases h1
      | succ j =>
        have hj : j < s₂.segs.length := by grind
        have hg₀ := List.getElem?_eq_getElem hj
        refine ⟨(s₂.abs p).upTo j, g.reads ++ flat (s₂.segs.drop (j + 1 + 1)), _, ?_, i.serial.at_ j _ hg₀, j + 1, g, hg, .inr ⟨h1, j, _, rfl, hg₀, rfl⟩⟩
        rw [order_front (s := s₂.abs p) (k := j + 1) (pre := []) (post := g.reads) hg (by simp)]
        simp only [C.front, C.behind, h1, Option.toList_some, List.append_nil, List.append_assoc, List.singleton_append]; rfl
    · obtain ⟨pre, post, h2⟩ := List.append_of_mem h1
      refine ⟨(s₂.abs p).front j g pre, (s₂.abs p).behind j post, g.d, ?_, (i.serial.front hg h2).1, j, g, hg, .inl ⟨h1, rfl⟩⟩
      rw [order_front (s := s₂.abs p) hg h2]; simp [C.behind]
  obtain ⟨A, B, d, h1, h2, h3⟩ := this
  obtain ⟨t, h4, h5, h6⟩ := f.order e d h3 hy
  obtain ⟨d', _, h7⟩ := i.right.serial
  rw [h1, Serial.append] at h7
  obtain ⟨m, h8, h9⟩ := h7
  cases h8.eq h2
  exact ⟨A, B, d, t, h1, h2, h4, h5, h6, by rw [h6]; exact h9.1, by rw [h6]; exact h9.2.1⟩

end Cores.Commit

#print axioms Cores.Commit.commit_real_time
#print axioms Cores.Commit.commit_same_connection
#print axioms Cores.Commit.commit_in_order
#print axioms Cores.Commit.clock_read
