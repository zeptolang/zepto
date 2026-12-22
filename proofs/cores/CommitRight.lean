import CommitKept
/-!
# The design that will be built is right

Every step of `Commit.lean` under the good rules is one or more moves of the core, or none.
-/
namespace Cores.Commit
open Cores
set_option linter.unusedSectionVars false
variable {R D X V L O : Type} [BEq X] [LawfulBEq X] [Tables D X V] [Lawful D X V] [Inhabited V] {p : CProg R X V L O}

theorem _root_.Cores.Moves.trans {q : Prog R D L O} {a b c : C R D L O} (h : Moves q a b) (h' : Moves q b c) : Moves q a c := by
  induction h' with
  | refl => exact h
  | step _ m ih => exact .step ih m

theorem _root_.Cores.Moves.one {q : Prog R D L O} {a b c : C R D L O} (h : Move q a b) (hc : b = c) : Moves q a c := hc ▸ .step .refl h

/-- Every connection takes a move of its own, or none. -/
theorem _root_.Cores.Moves.each {q : Prog R D L O} (s : C R D L O) : ∀ (a b b' : List (Conn R L O)), b.length = b'.length →
    (∀ (j : Nat) x y, b[j]? = some x → b'[j]? = some y → x = y ∨ ∀ l : List (Conn R L O), l[a.length + j]? = some x →
      Move q { s with conns := l } { s with conns := l.set (a.length + j) y }) → Moves q { s with conns := a ++ b } { s with conns := a ++ b' } := by
  intro a b
  induction b generalizing a with
  | nil => intro b' h _; rw [List.length_eq_zero_iff.mp h.symm]; exact .refl
  | cons x b ih =>
    intro b' h hm
    obtain ⟨y, b', rfl⟩ : ∃ y c, b' = y :: c := by cases b' <;> simp_all
    have h1 : Moves q { s with conns := a ++ x :: b } { s with conns := a ++ y :: b } := by
      rcases hm 0 x y rfl rfl with h2 | h2
      · rw [h2]; exact .refl
      · exact Moves.one (h2 (a ++ x :: b) (by simp)) (by simp)
    refine h1.trans ?_
    have := ih (a ++ [y]) b' (by simpa using h) fun j x' y' h3 h4 => by
      rcases hm (j + 1) x' y' (by simpa using h3) (by simpa using h4) with h5 | h5
      · exact .inl h5
      · exact .inr (by simpa [Nat.add_assoc, Nat.add_comm 1] using h5)
    simpa using this

theorem set_same {l : List α} {c : Nat} {x : α} (h : l[c]? = some x) : l.set c x = l := by
  apply List.ext_getElem?; intro j; rw [List.getElem?_set]; split <;> grind

/-- A step that the core does not see. -/
theorem abs_same {s s' : S R D X V L O} (h1 : s'.now = s.now ∧ s'.segs = s.segs ∧ s'.dur = s.dur ∧ s'.gen = s.gen ∧ s'.ends = s.ends ∧ s'.delivered = s.delivered ∧ s'.refused = s.refused)
    {c : Nat} {x y : CConn R D X V L O} (hx : s.conns[c]? = some x) (hs : s'.conns = s.conns.set c y) (hy : absConn p s y = absConn p s x) : s'.abs p = s.abs p := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h1
  have hl : absConn p s' = absConn p s := by
    funext z
    have : ∀ v g, s'.lost v g = s.lost v g := by simp [S.lost, h4, h5]
    simp only [absConn, Conn.mk.injEq, true_and, and_true]
    cases z.phase <;> simp only [absPhase, this]
  simp only [S.abs, h1, h2, h3, h4, h5, h6, h7, hl, hs, List.map_set, hy, C.mk.injEq, true_and, and_true]
  exact set_same (by simp [hx])

theorem segs_eq (s : C R D L O) {l l' : List (Seg R D L O)} (h : l = l') : { s with segs := l } = { s with segs := l' } := by rw [h]

theorem dropWhile_lt {l : List (Exec R L O)} {t : Nat} (h : l.Pairwise fun a b => a.t ≤ b.t) : ∀ e ∈ l.dropWhile (·.t ≤ t), t < e.t := by
  induction l with
  | nil => simp
  | cons a l ih =>
    intro e he
    rw [List.dropWhile_cons] at he
    split at he
    · exact ih (List.pairwise_cons.mp h).2 e he
    · rename_i ha
      have ha : t < a.t := by simpa using ha
      rcases List.mem_cons.mp he with rfl | he
      · exact ha
      · exact Nat.lt_of_lt_of_le ha ((List.pairwise_cons.mp h).1 e he)

/-- A section that changes nothing gets its place in version `v`, at a time `t` between the changes before and after it. -/
theorem place_sim {d₀ : D} {todo : List (List R)} {s : S R D X V L O} (i : Ok p s) (a : Inv p.toProg d₀ todo (s.abs p)) {c : Nat} {x : CConn R D X V L O} (hx : s.conns[c]? = some x)
    {u : Run R L} (hph : (absConn p s x).phase = .snap u.r u.l u.sec u.k u.before) {v t : Nat} {late : Option Nat} {g : Seg R D L O} (hg : s.segs[v]? = some g)
    (hb : ∀ j ∈ u.before, ∃ e ∈ (s.abs p).upTo v, e.id = j ∧ e.t ≤ t) (h1 : ∀ e, g.made = some e → e.t ≤ t) (h2 : ∀ g' e, s.segs[v + 1]? = some g' → g'.made = some e → t ≤ e.t) (h3 : t ≤ s.now)
    (h4 : late.getD t ≤ s.now) {o : O} {n : Option L} (ha : p.toProg.sect u.r u.l g.d (late.getD t) = ⟨none, o, n⟩) :
    Moves p.toProg (s.abs p) { (s.abs p).setConn c ((absConn p s x).went ⟨(c, x.req, u.sec), o, false, v, s.gen, false⟩ u.r u.sec false n) with
      segs := modifyAt s.segs v (insertRead · ⟨(c, x.req, u.sec), u.r, u.l, t, false, o, n, u.before, late⟩) } := by
  have hsort := a.clock
  have hs := insertRead_split g (⟨(c, x.req, u.sec), u.r, u.l, t, false, o, n, u.before, late⟩ : Exec R L O)
  have hin : g.execs.Pairwise fun a b => a.t ≤ b.t := (List.pairwise_flatMap.mp hsort).1 g (List.mem_of_getElem? hg)
  have hreads : g.reads.Pairwise fun a b => a.t ≤ b.t := (List.pairwise_append.mp hin).2.1
  have hpost := dropWhile_lt (t := t) hreads
  have hg' : (s.abs p).segs[v]? = some g := hg
  have hfront : ∀ e ∈ (s.abs p).front v g (g.reads.takeWhile (·.t ≤ t)), e.t ≤ t := by
    intro e he
    simp only [C.front, List.mem_append, Option.mem_toList] at he
    rcases he with (he | he) | he
    · obtain ⟨j, g', hj, hg'', he⟩ := mem_flat.mp he
      obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp ((i.made v g hg).2 (by omega))
      exact Nat.le_trans (sorted_segs hsort hg'' hg' hj e he m (by simp [Seg.execs, hm])) (h1 m hm)
    · exact h1 e he
    · have := List.all_takeWhile (l := g.reads) (p := fun a => decide (a.t ≤ t))
      simpa using List.all_eq_true.mp this e he
  refine Moves.one (.saw (c := c) (x := absConn p s x) (k := v) (g := g) (t := t) (late := late) (o := o) (n := n) (free := false) (must := false) (at_ hx) hph hg' hs ?_ hfront ?_ h3 h4 ha (by simp)) ?_
  · intro j hj
    obtain ⟨e, h4, h5, h6⟩ := hb j hj
    rw [upTo_front hg' hs, List.mem_append] at h4
    rcases h4 with h4 | h4
    · exact ⟨e, h4, h5⟩
    · have := hpost e h4; omega
  · intro e he
    simp only [C.behind, List.mem_append] at he
    rcases he with he | he
    · exact Nat.le_of_lt (hpost e he)
    · obtain ⟨g', hg'', he⟩ := List.mem_flatMap.mp he
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hg''
      rw [List.getElem?_drop] at hj
      have hl : v + 1 < s.segs.length := by have : v + 1 + j < s.segs.length := (List.getElem?_eq_some_iff.mp hj).1; omega
      have h7 := List.getElem?_eq_getElem hl
      obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp ((i.made (v + 1) _ h7).2 (by omega))
      have h8 := h2 _ m h7 hm
      by_cases hj0 : j = 0
      · subst hj0
        have hj : s.segs[v + 1]? = some g' := hj
        rw [h7] at hj; cases hj
        have h9 := (List.pairwise_flatMap.mp hsort).1 _ (List.mem_of_getElem? h7)
        simp only [Seg.execs, hm, Option.toList_some, List.singleton_append, List.pairwise_cons, List.mem_cons] at h9 he
        rcases he with rfl | he
        · exact h8
        · exact Nat.le_trans h8 (h9.1 e he)
      · exact Nat.le_trans h8 (sorted_segs hsort h7 hj (by omega) m (by simp [Seg.execs, hm]) e he)
  · refine segs_eq ((s.abs p).setConn c ((absConn p s x).went ⟨(c, x.req, u.sec), o, false, v, s.gen, false⟩ u.r u.sec false n)) ?_
    apply List.ext_getElem?
    intro j
    show (modifyAt s.segs v _)[j]? = _
    rw [getElem?_modifyAt, getElem?_modifyAt]
    split
    · rename_i h; subst h; simp [hg, insertRead]; rfl
    · rfl

theorem quiet {s s' : S R D X V L O} (h1 : s'.now = s.now ∧ s'.segs = s.segs ∧ s'.dur = s.dur ∧ s'.gen = s.gen ∧ s'.ends = s.ends ∧ s'.delivered = s.delivered ∧ s'.refused = s.refused)
    {c : Nat} {x y : CConn R D X V L O} (hx : s.conns[c]? = some x) (hs : s'.conns = s.conns.set c y) (hy : absConn p s y = absConn p s x) : Moves p.toProg (s.abs p) (s'.abs p) := by
  rw [abs_same h1 hx hs hy]; exact .refl

theorem absConn_same {s s' : S R D X V L O} (h : s'.gen = s.gen ∧ s'.ends = s.ends) : absConn p s' = absConn p s := by
  funext z
  have : ∀ v g, s'.lost v g = s.lost v g := by simp [S.lost, h]
  simp only [absConn, Conn.mk.injEq, true_and, and_true]
  cases z.phase <;> simp only [absPhase, this]

/-- The connection after a section, as the core sees it. -/
theorem abs_after (s : S R D X V L O) (x : CConn R D X V L O) (w : Wait O) (r : R) (sec : Nat) (b : Bool) (n : Option L) :
    absConn p s (x.after good w r sec b n) = (absConn p s x).went w r sec false n := by
  rw [after_good]; cases n <;> rfl

theorem sect_none {r : R} {l : L} {d : D} {t : Nat} {b : Did X V L O} (h : p.run r l (Tables.get d) t = b) (hw : b.writes = []) :
    p.toProg.sect r l d t = ⟨none, b.out, b.next⟩ := by simp [CProg.toProg, h, hw]

theorem sect_some {r : R} {l : L} {d : D} {t : Nat} {b : Did X V L O} (h : p.run r l (Tables.get d) t = b) (hw : b.writes ≠ []) :
    p.toProg.sect r l d t = ⟨some (Tables.put d b.writes), b.out, b.next⟩ := by simp [CProg.toProg, h, hw]

/-- The run of a connection as the core sees it, if nothing that it stands on is lost. -/
theorem abs_snap {s : S R D X V L O} {x : CConn R D X V L O} {u : Run R L} (h : absPhase p s x.phase = if s.lost u.k u.gen then .ready u.r (p.start u.r) 0 false none else .snap u.r u.l u.sec u.k u.before)
    (hl : s.lost u.k u.gen = false) : (absConn p s x).phase = .snap u.r u.l u.sec u.k u.before := by simpa [absConn, hl] using h

theorem abs_placed (s : S R D X V L O) (b : Bool) (c : Nat) (x : CConn R D X V L O) (u : Run R L) (v t : Nat) (late : Option Nat) (a : Did X V L O) :
    (S.placed good b s c x u v t late a).abs p = { (s.abs p).setConn c ((absConn p s x).went ⟨(c, x.req, u.sec), a.out, false, v, s.gen, false⟩ u.r u.sec false a.next) with
      segs := modifyAt s.segs v (insertRead · ⟨(c, x.req, u.sec), u.r, u.l, t, false, a.out, a.next, u.before, late⟩) } := by
  simp only [S.placed, S.abs, S.setConn, C.setConn, List.map_set, ← abs_after (p := p) s x _ u.r u.sec b a.next]; rfl

/-- What a run knows that may be published is so in the newest version. -/
theorem knows_newest {s : S R D X V L O} (i : Ok p s) {c : Nat} {u : Run R L} {v : Nat} {known : List (X × V)} {clk gave : Nat} {g : Seg R D L O}
    (h : PhaseOk p s c (.commits u v known clk gave)) (hg : s.segs[s.last]? = some g) (hu : u.gen = s.gen)
    (h1 : s.right ≠ some c → ∀ y ∈ (only p u.r u.l known clk).looked, s.stamp y ≤ v) : ∀ k ∈ known, k.2 = Tables.get g.d k.1 := by
  obtain ⟨_, _, _, _, _, h2, h3, _⟩ := h
  intro k hk
  by_cases hr : s.right = some c
  · obtain ⟨g', h4, h5⟩ := (h2 hr).2 hu
    rw [hg] at h4; cases h4; exact h5 k hk
  · obtain ⟨⟨g', h4, h5⟩, h6⟩ := h3 hr hu
    rw [h5 k hk, i.same h4 hg (h1 hr _ (h6 k hk))]

/-- A run that is told the time of its place does what it did, if that lies in the block that it has read. -/
theorem told_place (hp : Honest p) {r : R} {l : L} {f : X → V} {t T : Nat} {b : Did X V L O} (h : p.run r l f t = b) (hT : T / b.clock = t / b.clock) : p.run r l f T = b := by
  subst h; exact hp.clock _ _ _ _ _ hT

/-- The place of a commit is not ahead, and neither is its clock; with the clock that it is told there it does what it did. -/
theorem commit_place (hp : Honest p) {d₀ : D} {todo : List (List R)} {s : S R D X V L O} (i : Ok p s) (a : Inv p.toProg d₀ todo (s.abs p)) {f : X → V} {r : R} {l : L} {clk gave T : Nat} {b : Did X V L O}
    {late : Option Nat} (hb : p.run r l f clk = b) (hc : clk ≤ s.now) (hg : gave ≤ s.gaveMax) (hT : T = max (block b.clock clk) (max (s.time s.last) gave))
    (hl : late = none ∧ max (s.time s.last) gave / b.clock ≤ clk / b.clock ∨ late = some clk) : T ≤ s.now ∧ late.getD T ≤ s.now ∧ p.run r l f (late.getD T) = b := by
  have h1 := block_le b.clock clk
  have h2 := i.gave
  have h3 : s.time s.last ≤ s.now := Nat.le_trans (time_le_point s s.last []) (point_le (p := p) (i.time_now a) (by simp))
  have h4 : T ≤ s.now := by omega
  rcases hl with ⟨rfl, hl⟩ | rfl
  · exact ⟨h4, h4, told_place hp hb (by rw [hT]; exact in_block hl)⟩
  · exact ⟨h4, hc, hb⟩

theorem CMove.sim (hp' : Honest p) {d₀ : D} {todo : List (List R)} {s s' : S R D X V L O} (i : Ok p s) (a : Inv p.toProg d₀ todo (s.abs p)) (h : CMove p s s') :
    Moves p.toProg (s.abs p) (s'.abs p) := by
  have hord := i.order_le a.clock
  have ig := i.gave
  have nb := i.batch.batch
  have nd := i.batch.dur
  -- the place of a section that changes nothing: behind the change before it and all that it must follow, before the next change, and not ahead
  have hpn : ∀ {v : Nat}, v ≤ s.last → ∀ ids, s.point v ids ≤ s.now := fun hv ids =>
    point_le (p := p) (Nat.le_trans (i.time_mono a.clock hv) (i.time_now a)) fun e he _ => (a.ahead e (order_sub _ e he)).1
  have hpl : ∀ {v : Nat} {g : Seg R D L O}, s.segs[v + 1]? = some g → ∀ ids, s.point v ids ≤ s.time (v + 1) := fun {v g} hg ids => by
    have hv : v + 1 ≤ s.last := by simp only [S.last]; grind
    refine point_le (p := p) (i.time_mono a.clock (Nat.le_succ v) hv) fun e he _ => ?_
    obtain ⟨j, g', h1, h2, h3⟩ := mem_upTo.mp he
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp ((i.made _ g hg).2 (Nat.succ_pos v))
    rw [← (i.made _ g hg).1 m hm]
    exact sorted_segs a.clock h2 hg (by omega) e h3 m (by simp [Seg.execs, hm])
  have hpb : ∀ {c : Nat} {x : CConn R D X V L O} {u : Run R L} {v T : Nat}, u.k ≤ v → s.conns[c]? = some x →
      absPhase p s x.phase = (if s.lost u.k u.gen then .ready u.r (p.start u.r) 0 false none else .snap u.r u.l u.sec u.k u.before) → s.lost v u.gen = false →
      s.point v u.before ≤ T → ∀ j ∈ u.before, ∃ e ∈ (s.abs p).upTo v, e.id = j ∧ e.t ≤ T := by
    intro c x u v T h3 hx hph hl hT j hj
    obtain ⟨_, h6, _⟩ := (a.told.conns c _ (at_ hx)).snap _ _ _ _ _ (abs_snap (p := p) hph (lost_mono h3 hl))
    obtain ⟨e, h7, h8⟩ := h6 j hj
    have := upTo_sub h3 e h7
    exact ⟨e, this, h8, Nat.le_trans (le_point (p := p) s e this (h8 ▸ hj)) hT⟩
  cases h
  case tick n => exact .one (.tick (n := s.now + n) (Nat.le_add_right _ _)) rfl
  case start c x r rest hx hp ht =>
    refine .one (.start (c := c) (x := absConn p s x) (r := r) (rest := rest) (at_ hx) (by simp only [absConn, hp, absPhase]) ht false) ?_
    simp only [S.abs, C.setConn, S.setConn, List.map_set]; rfl
  case begin c x r l sec chg v g hx hp hs hw hv hg =>
    have hvl : v ≤ s.last := by simp only [S.last]; grind
    refine .one (.begin (c := c) (x := absConn p s x) (r := r) (l := l) (sec := sec) (must := false) (clk := none) (k := v) (at_ hx) (by simp only [absConn, hp, absPhase]) ⟨?_, hvl⟩ (fun h => (hs h).1) fun w hq => ?_) ?_
    · show s.dur ≤ v
      subst hv; split
      · exact nd
      · exact Nat.le_max_left _ _
    · obtain ⟨h1, h2⟩ := hw w hq
      have h3 : w.alive (s.abs p) := by
        simp only [S.verdict] at h1
        simp only [Wait.alive, S.abs]
        grind
      refine ⟨h3, ?_⟩
      subst hv; split
      · obtain ⟨g', e, h4, _⟩ := ((a.told.conns c _ (at_ hx)).waits w hq).2.there h3
        have h4 : s.segs[w.k]? = some g' := h4
        simp only [S.last]; grind
      · exact Nat.le_trans h2 (Nat.le_max_right _ _)
    · simp only [S.abs, C.setConn, S.setConn, List.map_set, absConn, absPhase, not_lost, Bool.false_eq_true, ite_false]; rfl
  case clockRun c x u v d known chg hx hp =>
    exact quiet ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hx rfl (by simp only [absConn, hp, absPhase])
  case clockWay c x u known hx hp =>
    exact quiet ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hx rfl (by simp only [absConn, hp, absPhase])
  case forward c x u v d known clk n g hx hp hg hu hv hn hs =>
    exact quiet ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hx rfl (by simp only [absConn, hp, absPhase])
  case giveUp c x u hx hp _ =>
    exact quiet ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hx rfl (by rcases hp with ⟨_, _, _, _, _, hp⟩ | ⟨_, _, _, hp⟩ <;> simp only [absConn, hp, absPhase])
  case wayLost c x u known clk hx hp hc _ =>
    exact quiet ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hx rfl (by simp only [absConn, hp, absPhase])
  case noCommit c x u v known clk gave b hx hp hb _ =>
    have h : (s.opens (s.right == some c)).now = s.now ∧ (s.opens (s.right == some c)).segs = s.segs ∧ (s.opens (s.right == some c)).dur = s.dur ∧ (s.opens (s.right == some c)).gen = s.gen ∧
        (s.opens (s.right == some c)).ends = s.ends ∧ (s.opens (s.right == some c)).delivered = s.delivered ∧ (s.opens (s.right == some c)).refused = s.refused ∧
        (s.opens (s.right == some c)).conns = s.conns := by simp only [S.opens]; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact quiet ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩ hx (by simp only [S.setConn, h.2.2.2.2.2.2.2]; rfl) (by simp only [absConn, hp, absPhase])
  case toCommit c x u v d known chg clk b hx hp hc hs hb _ _ =>
    exact quiet ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hx rfl (by simp only [absConn, hp, absPhase])
  case ask c x u v d known chg t b hx hp hl hb hw =>
    exact quiet ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hx rfl (by simp only [absConn, hp, absPhase])
  case wayOver c x u known clk hx hp hc hl _ =>
    exact quiet ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hx rfl (by simp only [absConn, hp, absPhase])
  case reserve c x u known clk y g hx hp hc hu hg =>
    exact quiet ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hx rfl (by simp only [absConn, hp, absPhase])
  case batch b hb hn _ => exact .refl
  case stored n st hb =>
    obtain ⟨h1, h2⟩ := nb n st hb
    exact .one (.stored (m := n) ⟨Nat.le_of_lt h1, h2⟩) rfl
  case leave c x w rest hx hq hv =>
    refine .one (.leave (c := c) (x := absConn p s x) (w := w) (rest := rest) (at_ hx) hq ?_) ?_
    · simp only [S.verdict] at hv; simp only [S.abs]; grind
    · simp only [S.abs, C.setConn, S.setConn, List.map_set]; rfl
  case lost c x w rest hx hq hv =>
    refine .one (.lost (c := c) (x := absConn p s x) (w := w) (rest := rest) (at_ hx) hq ?_) ?_
    · simp only [S.verdict] at hv; simp only [S.abs]; grind
    · have : absConn p s { x with queue := rest, phase := if w.more then .idle else x.phase } = { absConn p s x with queue := rest, phase := if w.more then .idle else (absConn p s x).phase } := by
        simp only [absConn]; split <;> rfl
      simp only [S.abs, C.setConn, S.setConn, List.map_set, ← this]; rfl
  case restart m _ hm =>
    refine .one (.restart (m := m) hm) ?_
    simp only [S.abs, S.restart, List.map_map]; rfl
  case anew c x u chg s'' hx hs hs' =>
    have h := (i.conns c x hx).2
    have key : ∀ (hph : absPhase p s x.phase = if s.lost u.k u.gen then .ready u.r (p.start u.r) 0 false none else .snap u.r u.l u.sec u.k u.before) (hl : u.l = p.start u.r),
        Moves p.toProg (s.abs p) ((s.setConn c { x with phase := .ready u.r u.l 0 chg }).abs p) := by
      intro hph hl
      cases hlost : s.lost u.k u.gen with
      | true =>
        rw [hlost, ite_eq_left rfl] at hph
        refine quiet ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hx rfl ?_
        show Conn.mk _ _ (Phase.ready u.r u.l 0 false none) _ = Conn.mk _ _ (absPhase p s x.phase) _
        rw [hph, hl]
      | false =>
        have h1 := abs_snap hph hlost
        rw [hs] at h1
        refine .one (.again (c := c) (x := absConn p s x) (r := u.r) (l := u.l) (k := u.k) (b := u.before) (at_ hx) h1 false) ?_
        simp only [S.abs, C.setConn, S.setConn, List.map_set, absConn, absPhase, hl]; rfl
    rcases hs' with ⟨rfl, ⟨v, d, known, chg', clk, hp⟩ | ⟨v, known, t, hp⟩⟩ | ⟨v, known, clk, gave, hp, hr, rfl⟩
    · rw [hp] at h; exact key (by rw [hp]; rfl) (h.2.1.l hs)
    · rw [hp] at h; exact key (by rw [hp]; rfl) (h.2.1.l hs)
    · rw [hp] at h; exact key (by rw [hp]; rfl) (h.2.1.l hs)
  case free c x u v d known chg clk b hx hp hl hb hw hk =>
    have h := (i.conns c x hx).2
    rw [hp] at h
    obtain ⟨_, _, h3, h4, h5, _⟩ := h
    obtain ⟨g, hg, rfl⟩ := h4 hl
    rw [on_same h5] at hb
    have hv : v ≤ s.last := by simp only [S.last]; grind
    have hn := hpn hv u.before
    rw [abs_placed]
    exact place_sim (late := none) i a hx (abs_snap (p := p) (by rw [hp]; rfl) (lost_mono h3 hl)) hg (hpb h3 hx (by rw [hp]; rfl) hl (Nat.le_refl _))
      (fun e he => by rw [(i.made v g hg).1 e he]; exact time_le_point _ _ _) (fun g' e hg' he => by rw [(i.made _ g' hg').1 e he]; exact hpl hg' _) hn hn
      (sect_none (told_place hp' hb (by rw [hk]; simp)) hw)
  case place c x u v known t b hx hp hl hc hb h1 h2 =>
    have h := (i.conns c x hx).2
    rw [hp] at h
    obtain ⟨_, _, h3, h4, h5, h6, h7, _, h8, _⟩ := h
    obtain ⟨g, hg, h9⟩ := h4 hl
    have hv : v ≤ s.last := by simp only [S.last]; grind
    have hb' := (only_eq hp' h9 h5).trans hb
    have hw : b.writes = [] := by rw [← hb]; exact h6
    have hn : max (block b.clock t) (s.point v u.before) ≤ s.now := Nat.max_le.mpr ⟨Nat.le_trans (block_le _ _) h7, hpn hv _⟩
    -- all that it must follow had left when it read the clock
    have hblock : s.point v u.before / b.clock ≤ t / b.clock := by
      rcases point_mem (p := p) s v u.before with h | ⟨e, h10, h11, h12⟩
      · rw [h]; exact h2
      · obtain ⟨e', h13, h14, h15⟩ := h8 (lost_mono h3 hl) e.id h11
        rw [h12, eq_of_id a.told.nodup (order_sub _ e h10) (order_sub _ e' h13) h14.symm]
        exact Nat.div_le_div_right h15
    rw [abs_placed]
    refine place_sim (late := none) i a hx (abs_snap (p := p) (by rw [hp]; rfl) (lost_mono h3 hl)) hg (hpb h3 hx (by rw [hp]; rfl) hl (Nat.le_max_right _ _))
      (fun e he => by rw [(i.made v g hg).1 e he]; exact Nat.le_trans (time_le_point _ _ _) (Nat.le_max_right _ _)) (fun g' e hg' he => ?_) hn hn
      (sect_none (told_place hp' hb' (in_block hblock)) hw)
    rw [(i.made _ g' hg').1 e he]
    refine Nat.max_le.mpr ⟨?_, hpl hg' _⟩
    rcases h1 with h1 | h1
    · subst h1; simp only [S.last] at hg'; grind
    · exact h1
  case placeLate c x u v known t b hx hp hl hc hb =>
    have h := (i.conns c x hx).2
    rw [hp] at h
    obtain ⟨_, _, h3, h4, h5, h6, h7, _⟩ := h
    obtain ⟨g, hg, h9⟩ := h4 hl
    have hv : v ≤ s.last := by simp only [S.last]; grind
    have hw : b.writes = [] := by rw [← hb]; exact h6
    have hab := abs_placed (p := p) s (p.reads u.r) c x u v (s.point v u.before) (some t) b
    refine Eq.mpr (congrArg (Moves p.toProg (s.abs p)) hab) ?_
    exact place_sim (late := some t) i a hx (abs_snap (p := p) (by rw [hp]; rfl) (lost_mono h3 hl)) hg (hpb h3 hx (by rw [hp]; rfl) hl (Nat.le_refl _))
      (fun e he => by rw [(i.made v g hg).1 e he]; exact time_le_point _ _ _) (fun g' e hg' he => by rw [(i.made _ g' hg').1 e he]; exact hpl hg' _) (hpn hv _) h7
      (sect_none ((only_eq hp' h9 h5).trans hb) hw)
  case onceMore c x u v known t g hx hp hl hg =>
    have h := (i.conns c x hx).2
    rw [hp] at h
    exact quiet ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hx rfl (by simp only [absConn, hp, absPhase, not_lost, lost_mono h.2.2.1 hl])
  case refuse c x u hx hp hq =>
    have h := (i.conns c x hx).2
    rw [hp] at h
    have hsec : (absConn p s x).phase.sec? = some u.sec := by
      simp only [absConn, hp, absPhase]
      cases hl : s.lost u.k u.gen with
      | false => simp [Phase.sec?]
      | true =>
        have : u.sec = 0 := by
          rcases Nat.eq_zero_or_pos u.sec with h' | h'
          · exact h'
          · have := (h.2.sec h').1; simp [hl] at this
        simp [Phase.sec?, this]
    refine .one (.refuse (c := c) (x := absConn p s x) (sec := u.sec) (at_ hx) hsec hq) ?_
    simp only [S.abs, C.setConn, S.setConn, List.map_set]; rfl
  case readOver c x u v known clk gave g b T late ex hx hp hg hu hb h1 hT hl hw =>
    have h := (i.conns c x hx).2
    rw [hp] at h
    have hk := knows_newest i h hg hu (by rw [hb]; exact h1)
    obtain ⟨_, _, hC, h4, hW, _⟩ := h
    obtain ⟨h5, h6, h7⟩ := commit_place hp' i a ((only_eq hp' hk hW).trans hb) h4 hC.1 hT (hl.imp (fun h => ⟨h.1, h.2.2⟩) (·.1))
    have hall : ∀ e ∈ (s.abs p).order, e.t ≤ T := fun e he => Nat.le_trans (hC.2 e he) (by omega)
    have hs : (s.placed good (p.reads u.r) c x u s.last T late b).abs p =
        ({ (S.opens { s with excused := ex } (s.right == some c)).placed good (p.reads u.r) c x u s.last T late b with gave := s.gave.modify x.worker (max (block b.clock clk)) } : S R D X V L O).abs p := by
      simp only [S.opens]; split <;> rfl
    have hph := abs_snap (p := p) (s := s) (x := x) (u := u) (by rw [hp]; rfl) (by rw [hu]; exact not_lost _)
    obtain ⟨_, h8, _⟩ := (a.told.conns c _ (at_ hx)).snap _ _ _ _ _ hph
    rw [← hs, abs_placed]
    refine place_sim i a hx hph hg (fun j hj => ?_) (fun e he => hall e (mem_order.mpr ⟨_, g, hg, by simp [Seg.execs, he]⟩)) (fun g' e hg' he => ?_) h5 h6 (sect_none h7 hw)
    · obtain ⟨e, h9, h10⟩ := h8 j hj
      have := order_sub _ e h9
      exact ⟨e, by rw [upTo_last (s.abs p) (k := s.last) (Nat.le_refl _)]; exact this, h10, hall e this⟩
    · simp only [S.last] at hg'; grind
  case publish c x u v known clk gave g b T late ex hx hp hg hu hb h1 hT hl hw =>
    have h := (i.conns c x hx).2
    rw [hp] at h
    have hk := knows_newest i h hg hu (by rw [hb]; exact fun hr => (h1 hr).1)
    obtain ⟨_, _, hC, h4, hW, _⟩ := h
    obtain ⟨h5, h6, h7⟩ := commit_place hp' i a ((only_eq hp' hk hW).trans hb) h4 hC.1 hT (hl.imp (fun h => ⟨h.1, h.2.2⟩) (·.1))
    have hall : ∀ e ∈ (s.abs p).order, e.t ≤ T := fun e he => Nat.le_trans (hC.2 e he) (by omega)
    have hph := abs_snap (p := p) (s := s) (x := x) (u := u) (by rw [hp]; rfl) (by rw [hu]; exact not_lost _)
    refine .one (.commit (c := c) (x := absConn p s x) (g := g) (t := T) (late := late) (must := false) (at_ hx) hph hg hall h5 h6 (sect_some h7 hw)) ?_
    rw [show (s.abs p).last = s.last from rfl, show (s.abs p).gen = s.gen from rfl, show (absConn p s x).req = x.req from rfl, ← abs_after (p := p) s x _ u.r u.sec (p.reads u.r)]
    simp only [S.abs, C.setConn, S.setConn, List.map_set, S.opens]; split <;> rfl
  case right c x r l sec chg hx hp hr hs hw =>
    refine .one (.begin (c := c) (x := absConn p s x) (r := r) (l := l) (sec := sec) (must := false) (clk := none) (k := if sec = 0 then s.last else s.dur) (at_ hx) (by simp only [absConn, hp, absPhase]) ?_ hs fun w hq => ?_) ?_
    · show s.dur ≤ _ ∧ _ ≤ s.last
      split <;> omega
    · have h1 := hw w hq
      have h3 : w.alive (s.abs p) := by
        simp only [S.verdict] at h1
        simp only [Wait.alive, S.abs]
        grind
      refine ⟨h3, ?_⟩
      have : sec = 0 := by
        rcases Nat.eq_zero_or_pos sec with h | h
        · exact h
        · have hq : w ∈ x.queue := hq
          rw [hs h] at hq; simp at hq
      obtain ⟨g', e, h4, _⟩ := ((a.told.conns c _ (at_ hx)).waits w hq).2.there h3
      have h4 : s.segs[w.k]? = some g' := h4
      simp only [this, ite_true, S.last]; grind
    · simp only [S.abs, C.setConn, S.setConn, List.map_set, absConn, absPhase, not_lost, Bool.false_eq_true, ite_false]; rfl
  case back n st hb hc =>
    generalize hs' : ({ s with segs := s.segs.take (s.dur + 1), info := s.info.take (s.dur + 1), gen := s.gen + 1, ends := s.ends ++ [s.dur], batch := none } : S R D X V L O) = s'
    -- a run stands on something that is lost now, or on nothing that ever was
    have hl : ∀ (u : Run R L), u.gen ≤ s.gen → s'.lost u.k u.gen = if u.gen = s.gen then decide (s.dur < u.k) else s.lost u.k u.gen := by
      intro u hg
      subst hs'
      have h1 : (u.gen != s.gen + 1) = true := by simp; omega
      simp only [S.lost, h1, Bool.true_and, getD_snoc, i.gens]
      by_cases h : u.gen = s.gen
      · simp [h]
      · have : u.gen < s.gen := by omega
        simp [h, this]
    -- every run on something that is lost begins again
    have h1 : Moves p.toProg (s.abs p) { s.abs p with conns := s.conns.map (absConn p s') } := by
      refine Moves.each (q := p.toProg) (s.abs p) [] (s.conns.map (absConn p s)) (s.conns.map (absConn p s')) (by simp) fun j y y' hy hy' => ?_
      obtain ⟨x, hx, rfl⟩ : ∃ x, s.conns[j]? = some x ∧ absConn p s x = y := by simpa using hy
      have hy' : absConn p s' x = y' := by simpa [hx] using hy'
      subst hy'
      have h := (i.conns j x hx).2
      have run : ∀ u : Run R L, RunOk p s u → absPhase p s x.phase = (if s.lost u.k u.gen then .ready u.r (p.start u.r) 0 false none else .snap u.r u.l u.sec u.k u.before) →
          absPhase p s' x.phase = (if s'.lost u.k u.gen then .ready u.r (p.start u.r) 0 false none else .snap u.r u.l u.sec u.k u.before) →
          absConn p s x = absConn p s' x ∨ ∀ l : List (Conn R L O), l[([] : List (Conn R L O)).length + j]? = some (absConn p s x) →
            Move p.toProg { s.abs p with conns := l } { s.abs p with conns := l.set (([] : List (Conn R L O)).length + j) (absConn p s' x) } := by
        intro u hu h2 h3
        have h4 := hl u hu.gen
        by_cases hsame : s'.lost u.k u.gen = s.lost u.k u.gen
        · left; simp only [absConn, h2, h3, hsame]
        · right
          intro l hlj
          split at h4
          · rename_i hg
            have h5 : s.lost u.k u.gen = false := by rw [hg]; exact not_lost _
            have h6 : s'.lost u.k u.gen = true := by simpa [h5] using hsame
            rw [h6] at h4 h3
            have hd : s.dur < u.k := by simpa using h4.symm
            have hsec : u.sec = 0 := by
              rcases Nat.eq_zero_or_pos u.sec with h' | h'
              · exact h'
              · have := (hu.sec h').2 hg; omega
            have h7 := abs_snap h2 h5
            rw [hsec] at h7
            have h8 : absConn p s' x = { absConn p s x with phase := .ready u.r (p.start u.r) 0 false none } := by simp only [absConn, h3, ite_true]
            rw [h8]
            exact .again hlj h7 false
          · exact absurd h4 hsame
      cases hp : x.phase with
      | idle => left; simp only [absConn, hp, absPhase]
      | ready r l sec chg => left; simp only [absConn, hp, absPhase]
      | runs u _ _ _ _ _ => rw [hp] at h; exact run u h.2.1 (by rw [hp]; rfl) (by rw [hp]; rfl)
      | asks u _ _ _ => rw [hp] at h; exact run u h.2.1 (by rw [hp]; rfl) (by rw [hp]; rfl)
      | commits u _ _ _ _ => rw [hp] at h; exact run u h.2.1 (by rw [hp]; rfl) (by rw [hp]; rfl)
      | way u _ _ => rw [hp] at h; exact run u h.2.1 (by rw [hp]; rfl) (by rw [hp]; rfl)
      | fails u => rw [hp] at h; exact run u h.2 (by rw [hp]; rfl) (by rw [hp]; rfl)
    refine h1.trans (.one (.back fun c y r l sec k b hy hph => ?_) (by subst hs'; rfl))
    obtain ⟨x, hx, rfl⟩ : ∃ x, s.conns[c]? = some x ∧ absConn p s' x = y := by simpa using hy
    have h := (i.conns c x hx).2
    have run : ∀ u : Run R L, RunOk p s u → absPhase p s' x.phase = (if s'.lost u.k u.gen then .ready u.r (p.start u.r) 0 false none else .snap u.r u.l u.sec u.k u.before) → k ≤ s.dur := by
      intro u hu h2
      have h3 : absPhase p s' x.phase = .snap r l sec k b := hph
      rw [h3] at h2
      have h4 := hl u hu.gen
      split at h2
      · simp at h2
      · rename_i hn
        have hn : s'.lost u.k u.gen = false := by simpa using hn
        cases h2
        rw [hn] at h4
        split at h4
        · simpa using h4.symm
        · exact i.lost_le hu.gen h4.symm ‹_›
    cases hp : x.phase with
    | idle => simp only [absConn, hp, absPhase] at hph; cases hph
    | ready r l sec chg => simp only [absConn, hp, absPhase] at hph; cases hph
    | runs u _ _ _ _ _ => rw [hp] at h; exact run u h.2.1 (by rw [hp]; rfl)
    | asks u _ _ _ => rw [hp] at h; exact run u h.2.1 (by rw [hp]; rfl)
    | commits u _ _ _ _ => rw [hp] at h; exact run u h.2.1 (by rw [hp]; rfl)
    | way u _ _ => rw [hp] at h; exact run u h.2.1 (by rw [hp]; rfl)
    | fails u => rw [hp] at h; exact run u h.2 (by rw [hp]; rfl)
  case die w cl ri re _ hc hr =>
    have h1 : Moves p.toProg (s.abs p) { s.abs p with conns := (s.conns.map fun x => if x.worker == w then { x with phase := .idle, queue := [] } else x).map (absConn p s) } := by
      refine Moves.each (q := p.toProg) (s.abs p) [] (s.conns.map (absConn p s)) _ (by simp) fun j y y' hy hy' => ?_
      obtain ⟨x, hx, rfl⟩ : ∃ x, s.conns[j]? = some x ∧ absConn p s x = y := by simpa using hy
      have hy' : absConn p s (if x.worker == w then ({ x with phase := .idle, queue := [] } : CConn R D X V L O) else x) = y' := by simpa [hx] using hy'
      subst hy'
      split
      · right
        intro l hl
        exact Move.hangup (p := p.toProg) (s := { s.abs p with conns := l }) hl
      · exact .inl rfl
    exact h1

/-! ## The theorem -/

inductive Reach (p : CProg R X V L O) (rules : CRules) (d : D) (workers : Nat) (todo : List (Nat × List R)) : S R D X V L O → Prop
  | init : Reach p rules d workers todo (init d workers todo)
  | step {s s'} (a : CAct) : Reach p rules d workers todo s → step p rules s a = some s' → Reach p rules d workers todo s'

theorem Ok.init {d₀ : D} {workers : Nat} {todo : List (Nat × List R)} (hw : ∀ t ∈ todo, t.1 < workers) : Ok p (init d₀ workers todo : S R D X V L O) where
  batch := by constructor <;> simp [Commit.init, S.last]
  info := by simp [Commit.init]
  gens := by simp [Commit.init]
  endsLe := by simp [Commit.init]
  vals := by intro j g g' i _ h; simp [Commit.init] at h
  made := by intro j g h; cases j <;> simp_all [Commit.init]; subst h; simp
  first := by simp [Commit.init, S.time]
  reads := by intro j g h; cases j <;> simp_all [Commit.init]; subst h; simp
  gave := by
    have : ∀ n, (List.replicate n 0).foldl max 0 = 0 := by intro n; induction n <;> simp_all [List.replicate_succ]
    simp [Commit.init, S.gaveMax, this]
  conns := by
    intro c x h
    obtain ⟨w, t, h1, rfl⟩ : ∃ w t, todo[c]? = some (w, t) ∧ (⟨w, t, 0, .idle, []⟩ : CConn R D X V L O) = x := by simpa [Commit.init] using h
    exact ⟨by simpa [Commit.init] using hw _ (List.mem_of_getElem? h1), by simp [Commit.init], by simp [Commit.init]⟩

theorem reach_ok (hp : Honest p) {d₀ : D} {workers : Nat} {todo : List (Nat × List R)} (hw : ∀ t ∈ todo, t.1 < workers) {s : S R D X V L O} (h : Reach p good d₀ workers todo s) :
    Ok p s ∧ Inv p.toProg d₀ (todo.map (·.2)) (s.abs p) := by
  induction h with
  | init =>
    refine ⟨.init hw, ?_⟩
    have : (init d₀ workers todo : S R D X V L O).abs p = C.init d₀ (todo.map (·.2)) := by simp [Commit.init, S.abs, C.init, absConn, absPhase]
    rw [this]; exact .init d₀ _
  | step a _ hs ih =>
    have m := cmoves p ih.1.batch hs
    exact ⟨ih.1.step hp ih.2 m, ih.2.moves (m.sim hp ih.1 ih.2)⟩

/-- **The design that will be built is right.** For every program whose runs are noted as they are (`Honest`), tables that change only where a change
says so (`Lawful`), any number of workers and connections with any requests, and every sequence of steps, dead workers, crashes, power losses
and failed fsyncs. -/
theorem commit_right (hp : Honest p) {d₀ : D} {workers : Nat} {todo : List (Nat × List R)} (hw : ∀ t ∈ todo, t.1 < workers) {s : S R D X V L O} (h : Reach p good d₀ workers todo s) :
    Right p.toProg d₀ (todo.map (·.2)) (s.abs p) := (reach_ok hp hw h).2.right

/-- One state after another is moves of the core, so `real_time` and `same_connection` hold as they stand. -/
theorem commit_moves (hp : Honest p) {d₀ : D} {workers : Nat} {todo : List (Nat × List R)} (hw : ∀ t ∈ todo, t.1 < workers) {s s' : S R D X V L O} {a : CAct}
    (h : Reach p good d₀ workers todo s) (hs : step p good s a = some s') : Moves p.toProg (s.abs p) (s'.abs p) :=
  have i := reach_ok hp hw h
  (cmoves p i.1.batch hs).sim hp i.1 i.2

/-! ## Who has the right of way gets through -/

theorem CMove.blamed {s s' : S R D X V L O} (i : Ok p s) (h : CMove p s s') (hb : s.blamed = false) : s'.blamed = false := by
  have opens : ∀ b ex, (S.opens { s with excused := ex } b).blamed = false := by intro b ex; simp only [S.opens]; split <;> exact hb
  cases h
  case anew hs' => rcases hs' with ⟨rfl, _⟩ | ⟨_, _, _, _, _, _, rfl⟩ <;> exact hb
  case noCommit c x u v known clk gave b hx hp hb' _ =>
    cases b with
    | false => rfl
    | true =>
      have h := (i.conns c x hx).2
      rw [hp] at h
      rcases hb' rfl with h3 | ⟨h3, h4, h5⟩
      · rw [hb] at h3; cases h3
      · have := h.2.2.2.2.2.2.2 h3 h4; rw [h5] at this; cases this
  case readOver => exact opens _ _
  case publish => exact opens _ _
  all_goals exact hb

/-- **Nobody waits forever for a lucky moment, and nothing is given up half way.** `blamed` is set when a run with the right of way, or a section after a
pause whose route may change something (`reads` is false; it has sent something already), is refused although no failed fsync has taken away what it stands on. Under the good rules
that never happens. (That it is never stuck: `CommitAlive.lean`. That it gets the right of way is a matter of the queue in rule 9, which is not in this model.) -/
theorem way_wins (hp : Honest p) {d₀ : D} {workers : Nat} {todo : List (Nat × List R)} (hw : ∀ t ∈ todo, t.1 < workers) {s : S R D X V L O} (h : Reach p good d₀ workers todo s) :
    s.blamed = false := by
  induction h with
  | init => rfl
  | step a h hs ih => have i := reach_ok hp hw h; exact (cmoves p i.1.batch hs).blamed i.1 ih

/-! ## The exception E1: whose clock need not fit -/

/-- No step takes an excuse back, and it adds only sections with an excuse. -/
theorem CMove.late {s s' : S R D X V L O} (h : CMove p s s') (i : ∀ e ∈ (s.abs p).order, e.late.isSome → e.id ∈ s.excused) :
    ∀ e ∈ (s'.abs p).order, e.late.isSome → e.id ∈ s'.excused := by
  have cut : ∀ (l : List (Seg R D L O)) (m : Nat), l = s.segs.take m → ∀ e ∈ l.flatMap Seg.execs, e ∈ (s.abs p).order := by
    rintro l m rfl e he
    obtain ⟨g, h1, h2⟩ := List.mem_flatMap.mp he
    exact List.mem_flatMap.mpr ⟨g, List.mem_of_mem_take h1, h2⟩
  have put : ∀ (v : Nat) (n : Exec R L O), ∀ e ∈ (modifyAt s.segs v (insertRead · n)).flatMap Seg.execs, e = n ∨ e ∈ (s.abs p).order := by
    intro v n e he
    obtain ⟨g, h1, h2⟩ := List.mem_flatMap.mp he
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp h1
    rw [getElem?_modifyAt] at hj
    split at hj
    · obtain ⟨g', h3, rfl⟩ := Option.map_eq_some_iff.mp hj
      exact (mem_insertRead.mp h2).imp_right fun h => mem_order.mpr ⟨j, g', h3, h⟩
    · exact .inr (mem_order.mpr ⟨j, g, hj, h2⟩)
  have opens : ∀ ex b, (S.opens { s with excused := ex } b).segs = s.segs ∧ (S.opens { s with excused := ex } b).excused = ex := by intro ex b; simp only [S.opens]; split <;> exact ⟨rfl, rfl⟩
  have opens' : ∀ b, (s.opens b).segs = s.segs ∧ (s.opens b).excused = s.excused := by intro b; simp only [S.opens]; split <;> exact ⟨rfl, rfl⟩
  cases h
  case anew hs' => rcases hs' with ⟨rfl, _⟩ | ⟨_, _, _, _, _, _, rfl⟩ <;> exact i
  case free =>
    intro e he hl
    rcases put _ _ e he with rfl | h
    · simp at hl
    · exact i e h hl
  case place =>
    intro e he hl
    rcases put _ _ e he with rfl | h
    · simp at hl
    · exact i e h hl
  case placeLate =>
    intro e he hl
    rcases put _ _ e he with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (i e h hl)
  case noCommit c x u v known clk gave b hx hp hb _ =>
    intro e he hl
    show e.id ∈ (s.opens _).excused
    rw [(opens' _).2]
    exact i e (by have : e ∈ (s.opens (s.right == some c)).segs.flatMap Seg.execs := he
                  rw [(opens' _).1] at this; exact this) hl
  case readOver c x u v known clk gave g b T late ex hx hp hg hu hb h1 hT hl hw =>
    intro e he hlate
    show e.id ∈ (S.opens { s with excused := ex } _).excused
    rw [(opens _ _).2]
    have he : e ∈ (modifyAt (S.opens { s with excused := ex } (s.right == some c)).segs s.last (insertRead · ⟨(c, x.req, u.sec), u.r, u.l, T, false, b.out, b.next, u.before, late⟩)).flatMap Seg.execs := he
    rw [(opens _ _).1] at he
    rcases put _ _ e he with rfl | h <;> rcases hl with ⟨h2, h3, _⟩ | ⟨h2, h3⟩
    · subst h2; simp at hlate
    · rw [h3]; exact List.mem_cons_self
    · rw [h3]; exact i e h hlate
    · rw [h3]; exact List.mem_cons_of_mem _ (i e h hlate)
  case publish c x u v known clk gave g b T late ex hx hp hg hu hb h1 hT hl hw =>
    intro e he hlate
    show e.id ∈ (S.opens { s with excused := ex } _).excused
    rw [(opens _ _).2]
    have he : e ∈ (s.abs p).order ∨ e = ⟨(c, x.req, u.sec), u.r, u.l, T, true, b.out, b.next, u.before, late⟩ := by
      have he : e ∈ (s.segs ++ [(⟨Tables.put g.d b.writes, some ⟨(c, x.req, u.sec), u.r, u.l, T, true, b.out, b.next, u.before, late⟩, [], none⟩ : Seg R D L O)]).flatMap Seg.execs := he
      simpa [List.flatMap_append, Seg.execs, C.order, S.abs] using he
    rcases he with h | h <;> rcases hl with ⟨h2, h3, _⟩ | ⟨h2, h3⟩
    · rw [h3]; exact i e h hlate
    · rw [h3]; exact List.mem_cons_of_mem _ (i e h hlate)
    · rw [h, h2] at hlate; simp at hlate
    · rw [h3, h]; exact List.mem_cons_self
  case back => intro e he; exact i e (cut _ _ rfl e he)
  case restart => intro e he; exact i e (cut _ _ rfl e he)
  all_goals exact i

/-- **Every section has read the clock of its place, but for those with an excuse**; `excused_by` says who gets one. -/
theorem late_only (hp : Honest p) {d₀ : D} {workers : Nat} {todo : List (Nat × List R)} (hw : ∀ t ∈ todo, t.1 < workers) {s : S R D X V L O} (h : Reach p good d₀ workers todo s) :
    ∀ e ∈ (s.abs p).order, e.late.isSome → e.id ∈ s.excused := by
  induction h with
  | init => simp [Commit.init, S.abs, C.order, Seg.execs]
  | step a h hs ih => have i := reach_ok hp hw h; exact (cmoves p i.1.batch hs).late ih

/-- Only a section that had the right of way, or had begun 5 ms before, is excused. -/
theorem excused_by {s s' : S R D X V L O} {a : CAct} (h : step p good s a = some s') :
    s'.excused = s.excused ∨ ∃ (c : Nat) (x : CConn R D X V L O) (u : Run R L), s.conns[c]? = some x ∧ s'.excused = (c, x.req, u.sec) :: s.excused ∧
      ((∃ v known t, x.phase = .asks u v known t) ∨ ∃ v known clk gave, x.phase = .commits u v known clk gave) ∧ (s.right = some c ∨ u.since + 5 ≤ s.now) := by
  have opens : ∀ ex b, (S.opens { s with excused := ex } b).excused = ex := by intro ex b; simp only [S.opens]; split <;> rfl
  have opens' : ∀ b, (s.opens b).excused = s.excused := by intro b; simp only [S.opens]; split <;> rfl
  cases a
  case place c slow =>
    simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, h⟩ := h
    repeat' split at h
    all_goals first | (simp only [Option.bind_eq_some_iff] at h; obtain ⟨_, _, h⟩ := h; cases h; exact .inl rfl) | (cases h; done) | (cases h; exact .inl rfl) | skip
    all_goals cases h; exact .inr ⟨c, x, _, hx, rfl, .inl ⟨_, _, _, ‹_›⟩, .inr (by simp_all)⟩
  case publish c slow =>
    simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, h⟩ := h
    split at h <;> try contradiction
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨g, hg, h⟩ := h
    split at h
    · left; split at h <;> cases h <;> exact opens' _
    · rename_i hh
      split at h <;> cases h <;> (
        simp only [S.setConn, S.placed, opens]
        split
        · exact .inl rfl
        · refine .inr ⟨c, x, _, hx, rfl, .inr ⟨_, _, _, _, ‹_›⟩, ?_⟩
          refine (Classical.em (s.right = some c)).imp_right fun hr => ?_
          cases slow <;> simp_all)
  case reserve c =>
    simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, h⟩ := h
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h
    · cases h; exact .inl rfl
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, _, h⟩ := h
    cases h; exact .inl rfl
  all_goals
    left
    simp only [step, Option.bind_eq_bind] at h
    repeat' first | split at h | (simp only [Option.bind_eq_some_iff] at h; obtain ⟨_, _, h⟩ := h)
    all_goals first | (cases h; done) | (cases h; rfl)

end Cores.Commit

#print axioms Cores.Commit.commit_right
#print axioms Cores.Commit.commit_moves
#print axioms Cores.Commit.way_wins
#print axioms Cores.Commit.late_only
#print axioms Cores.Commit.excused_by
