import Steps
/-!
# Several cores: what holds for every program, any number of connections and requests, and every interleaving

`right` is the theorem; `README.md` says which code and which paragraph of the design each part is about, and which test
ties it to them. The only assumption about the program is `hreads`: a route that the compiler marks as reading
(ROUTE_READS) changes nothing.
-/
namespace Cores
variable {R D L O : Type} {p : Prog R D L O}

theorem gone_after_cut {s : St R D L O} (hn : (s.order.map (·.id)).Nodup) {m k : Nat} (hmk : m < k) {g : Seg R D L O} (hg : s.segs[k]? = some g)
    {e} (he : e ∈ g.execs) : ∀ e' ∈ s.upTo m, e'.id ≠ e.id := by
  intro e' he' heq
  have hk : k ≤ s.last := by have : k < s.segs.length := by grind
                             simp only [St.last]; omega
  obtain ⟨r1, h1⟩ := upTo_mono s hk
  rw [upTo_last s (Nat.le_refl _)] at h1
  have h2 : s.upTo k = s.upTo (k - 1) ++ g.execs := by
    rw [St.upTo, St.upTo, show k - 1 + 1 = k by omega, List.take_add_one, hg, flat_append]; simp [flat]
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

theorem snoc_at {l : List α} {i : Nat} (f : α → α) (a : α) (h : l.length = i + 1) : (modifyAt l i f ++ [a])[i + 1]? = some a := by
  rw [List.getElem?_append_right (by rw [length_modifyAt]; omega), length_modifyAt, h]; simp

theorem Told.restart {s : St R D L O} (i : Told p s) (n : Nums s) {m x : Nat} (hm : s.cur ≤ m ∧ m ≤ s.last) : Told p (s.restart (s.segs.take (m + 1)) x) := by
  have hl : (s.segs.take (m + 1)).length - 1 = m := by have := n.ne; simp only [St.last, List.length_take] at *; omega
  have hs : (s.restart (s.segs.take (m + 1)) x).segs = modifyAt (s.segs.take (m + 1)) m ({ · with cap := none }) := by simp only [St.restart, hl]
  have hlast : (s.restart (s.segs.take (m + 1)) x).last = m := by rw [St.last, hs, length_modifyAt, hl]
  have hup := upTo_cut (s := s) hs
  refine i.cut hup ?_ ?_ rfl rfl ?_ ?_
  · obtain ⟨r, hr⟩ := upTo_mono s hm.2
    rw [upTo_last s (Nat.le_refl _)] at hr
    refine ⟨r, ?_⟩
    rw [← upTo_last (s.restart (s.segs.take (m + 1)) x) (Nat.le_refl _), hlast, hup, Nat.min_self]; exact hr
  · simp only [St.restart, hl]; omega
  · intro j ⟨y, hy, hd⟩
    refine ⟨{ y with phase := .idle, queue := [] }, by simp [St.restart, hy], ?_⟩
    simp only [Conn.did] at hd ⊢; grind
  · intro c y hy
    obtain ⟨z, _, rfl⟩ : ∃ z, s.conns[c]? = some z ∧ { z with phase := .idle, queue := [] } = y := by simpa [St.restart] using hy
    exact ⟨by simp, by simp, by simp, by simp, by simp⟩

theorem Told.move (hreads : ∀ r l d t, p.reads r = true → (p.sect r l d t).new = none) {s s' : St R D L O} (n : Nums s) (lk : Locks s)
    (i : Told p s) (h : Move p s s') : Told p s' := by
  have nb := n.batch
  cases h
  case start c x r rest hx hp ht hq =>
    refine i.begin hx rfl rfl rfl ⟨rfl, rfl⟩ rfl rfl ?_ ?_
    · intro q m h; simp only [Conn.did, hp] at h ⊢; omega
    · refine ⟨by simp [hq], by simp [hq], ?_, by simp, by simp⟩
      intro r' l' sec' must clk hp'
      cases hp'
      exact ⟨by omega, fun _ => rfl, by simp [hq]⟩
  case snap c x r l sec clk hx hp hq =>
    obtain ⟨h1, h2, h3⟩ := (i.conns c x hx).ready _ _ _ _ _ hp
    refine i.begin hx rfl rfl rfl ⟨rfl, rfl⟩ rfl rfl ?_ ?_
    · intro q m h; simpa only [Conn.did, hp] using h
    · refine ⟨by simp [hq], by simp [hq], by simp, ?_, by simp⟩
      intro r' l' sec' k b hp'
      cases hp'
      refine ⟨hq, Nat.le_refl _, ?_, h2 hq, fun h => by have := h1 h; simpa using this⟩
      intro j hj
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hj
      obtain ⟨e, h4, h5, _⟩ := i.delivered d hd
      exact ⟨e, h4, h5⟩
  case lock c x r l sec must clk hx hp hq hl =>
    obtain ⟨h1, h2, h3⟩ := (i.conns c x hx).ready _ _ _ _ _ hp
    refine i.begin hx rfl rfl rfl ⟨rfl, rfl⟩ rfl rfl ?_ ?_
    · intro q m h; simpa only [Conn.did, hp] using h
    · refine ⟨by simp [hq], by simp [hq], by simp, by simp, ?_⟩
      intro r' l' sec' t0 clk' b hp'
      cases hp'
      refine ⟨hq, ?_, (h2 hq).mono (order_sub _)⟩
      intro j hj
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hj
      obtain ⟨e, h4, h5, _⟩ := i.delivered d hd
      exact ⟨e, order_sub _ e h4, h5⟩
  case again c x r l sec k before g hx hp hg ha =>
    obtain ⟨h1, _, _, _, h2⟩ := (i.conns c x hx).snap _ _ _ _ _ hp
    have hr : p.reads r = false := by
      rcases ha with ha | ha
      · cases hr : p.reads r with
        | false => rfl
        | true => rw [hreads r l _ _ hr] at ha; simp at ha
      · exact ha
    have hs : sec = 0 := by
      rcases Nat.eq_zero_or_pos sec with h | h
      · exact h
      · have := h2 h; simp_all
    subst hs
    refine i.begin hx rfl rfl rfl ⟨rfl, rfl⟩ rfl rfl ?_ ?_
    · intro q m h; simpa only [Conn.did, hp] using h
    · refine ⟨by simp [h1], by simp [h1], ?_, by simp, by simp⟩
      intro r' l' sec' must clk hp'
      cases hp'
      exact ⟨by omega, fun _ => rfl, by simp [h1]⟩
  case saw c x r l sec k before g o nx hx hp hg ha =>
    obtain ⟨h1, h2, h3, h4, _⟩ := (i.conns c x hx).snap _ _ _ _ _ hp
    obtain ⟨M, hM⟩ := upTo_mono s (show k ≤ s.last by have : k < s.segs.length := by grind
                                                      simp only [St.last]; omega)
    rw [upTo_last s (Nat.le_refl _)] at hM
    refine i.add (e := ⟨(c, x.req, sec), r, l, s.readClock good k, false, o, nx, before⟩) (U := s.upTo k) (M := M) hx h1
      (by intro q m; simp only [Conn.did, hp]) rfl ⟨rfl, rfl, rfl, rfl⟩ hM ?_ h3 h4 ⟨rfl, rfl, rfl, fun _ => h2⟩ ?_ rfl ⟨rfl, rfl⟩ rfl rfl ?_ ?_
    · have := flat_addRead hg ⟨(c, x.req, sec), r, l, s.readClock good k, false, o, nx, before⟩
      have hrest : M = flat (s.segs.drop (k + 1)) := by
        have : s.order = s.upTo k ++ flat (s.segs.drop (k + 1)) := by rw [St.upTo, ← flat_append, List.take_append_drop]; rfl
        rw [hM] at this; exact List.append_cancel_left this
      rw [hrest]; exact this
    · refine ⟨_, by rw [getElem?_modifyAt]; simp [hg]; rfl, by simp [Seg.execs]⟩
    · intro j a ha'
      rcases upTo_addRead (s' := { s with segs := addRead s.segs k ⟨(c, x.req, sec), r, l, s.readClock good k, false, o, nx, before⟩ }) hg rfl j with ⟨_, h⟩ | ⟨_, m, h5, h6⟩
      · exact h.symm ▸ ha'
      · refine h6.symm ▸ ?_
        rw [h5] at ha'; simp only [List.mem_append, List.mem_cons] at ha' ⊢; grind
    · intro j g₀ hj
      by_cases hjk : k = j
      · subst hjk
        exact ⟨_, by rw [getElem?_modifyAt]; simp [hj]; rfl, by simp only [Seg.execs]; grind⟩
      · exact ⟨g₀, by rw [getElem?_modifyAt]; simp [hjk, hj], fun _ h => h⟩
  case keep c x r l sec t0 clk before g o nx hx hp hg ha =>
    obtain ⟨h1, h3, h4⟩ := (i.conns c x hx).locked _ _ _ _ _ _ hp
    have hord : s.order = s.upTo s.last := (upTo_last s (Nat.le_refl _)).symm
    refine i.add (e := ⟨(c, x.req, sec), r, l, clk.getD s.now, false, o, nx, before⟩) (U := s.order) (M := []) hx h1
      (by intro q m; simp only [Conn.did, hp]) rfl ⟨rfl, rfl, rfl, rfl⟩ (by simp) ?_ h3 h4 ⟨rfl, rfl, rfl, by simp⟩ ?_ rfl ⟨rfl, rfl⟩ rfl rfl ?_ ?_
    · have := flat_addRead hg ⟨(c, x.req, sec), r, l, clk.getD s.now, false, o, nx, before⟩
      have hd : s.segs.drop (s.last + 1) = [] := by have := n.ne; simp only [St.last]; rw [List.drop_eq_nil_iff]; omega
      rw [hd] at this
      rw [hord]; exact this
    · refine ⟨_, by rw [getElem?_modifyAt]; simp [hg]; rfl, by simp [Seg.execs]⟩
    · intro j a ha'
      rcases upTo_addRead (s' := { s with segs := addRead s.segs s.last ⟨(c, x.req, sec), r, l, clk.getD s.now, false, o, nx, before⟩ }) hg rfl j with ⟨_, h⟩ | ⟨_, m, h5, h6⟩
      · exact h.symm ▸ ha'
      · refine h6.symm ▸ ?_
        rw [h5] at ha'; simp only [List.mem_append, List.mem_cons] at ha' ⊢; grind
    · intro j g₀ hj
      by_cases hjk : s.last = j
      · subst hjk
        exact ⟨_, by rw [getElem?_modifyAt]; simp [hj]; rfl, by simp only [Seg.execs]; grind⟩
      · exact ⟨g₀, by rw [getElem?_modifyAt]; simp [hjk, hj], fun _ h => h⟩
  case commit c x r l sec t0 clk before g d o nx hx hp hg ha =>
    obtain ⟨h1, h3, h4⟩ := (i.conns c x hx).locked _ _ _ _ _ _ hp
    have ne := n.ne
    have hlen : s.segs.length = s.last + 1 := by simp only [St.last]; omega
    refine i.add (e := ⟨(c, x.req, sec), r, l, clk.getD s.now, true, o, nx, before⟩) (U := s.order) (M := []) hx h1
      (by intro q m; simp only [Conn.did, hp]) rfl ⟨rfl, rfl, rfl, rfl⟩ (by simp) ?_ h3 h4 ⟨rfl, rfl, rfl, by simp⟩ ?_ rfl ⟨rfl, rfl⟩ rfl rfl ?_ ?_
    · show flat (_ ++ _) = _
      rw [flat_append, flat_cap]; simp [flat, St.order, Seg.execs]
    · exact ⟨_, snoc_at _ _ hlen, by simp [Seg.execs]⟩
    · intro j a ha'
      rcases upTo_commit (s' := { s with segs := modifyAt s.segs s.last ({ · with cap := some t0 }) ++
          [⟨d, some ⟨(c, x.req, sec), r, l, clk.getD s.now, true, o, nx, before⟩, [], none⟩] }) ne rfl j with ⟨_, h⟩ | ⟨_, h⟩
      · exact h.symm ▸ ha'
      · exact h.symm ▸ List.mem_append_left _ (order_sub j a ha')
    · intro j g₀ hj
      have hjl : j < s.segs.length := by grind
      refine ⟨if s.last = j then { g₀ with cap := some t0 } else g₀, ?_, ?_⟩
      · rw [List.getElem?_append_left (by rwa [length_modifyAt]), getElem?_modifyAt, hj]; split <;> simp
      · intro a ha'; split <;> simpa [Seg.execs] using ha'
  case leave c x w rest hx hq hv =>
    have hwo := ((i.conns c x hx).waits w (by simp [hq])).2
    refine i.queue hx hq rfl ⟨rfl, rfl, .inl rfl⟩ rfl rfl ⟨rfl, rfl⟩ (.inl ⟨?_, ?_, rfl, rfl, rfl⟩)
    · rcases hv with h | h | h
      · exact .inl h
      · exact .inr (.inl h.1)
      · exact .inr (.inr h.2)
    · have hcd : s.dur ≤ s.cur := by grind
      rcases hv with h | h | h
      · exact hwo.free h
      · omega
      · have h1 : w.gen < s.ends.length := by rw [n.gens]; have := hwo.gen; omega
        have h2 := n.endsLe (s.ends.getD w.gen 0) (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]; simp)
        omega
  case lost c x w rest hx hq hv =>
    refine i.queue hx hq rfl ⟨rfl, rfl, ?_⟩ rfl rfl ⟨rfl, rfl⟩ (.inr ⟨?_, rfl, rfl, by intro h; simp [h]⟩)
    · cases w.more <;> simp
    · simp only [Wait.alive, not_or]
      refine ⟨by simp [hv.1], hv.2.1, by omega⟩
  case rollback k hb hl =>
    have hdl : s.dur < k ∧ k ≤ s.last ∧ s.cur = s.dur := by grind
    have hup : ∀ j, ({ s with batch := none, segs := modifyAt (s.segs.take (s.dur + 1)) s.dur ({ · with cap := none }), tail := []
                              gen := s.gen + 1, ends := s.ends ++ [s.dur] } : St R D L O).upTo j = s.upTo (min j s.dur) := upTo_cut rfl
    have hlast : ({ s with batch := none, segs := modifyAt (s.segs.take (s.dur + 1)) s.dur ({ · with cap := none }), tail := []
                           gen := s.gen + 1, ends := s.ends ++ [s.dur] } : St R D L O).last = s.dur := by
      simp only [St.last, length_modifyAt, List.length_take] at *; omega
    have hord := upTo_last { s with batch := none, segs := modifyAt (s.segs.take (s.dur + 1)) s.dur ({ · with cap := none }), tail := []
                                    gen := s.gen + 1, ends := s.ends ++ [s.dur] } (Nat.le_refl _)
    rw [hlast, hup, Nat.min_self] at hord
    have hget : ∀ (j : Nat) (g : Seg R D L O), s.segs[j]? = some g → j ≤ s.dur →
        ∃ g', (modifyAt (s.segs.take (s.dur + 1)) s.dur ({ · with cap := none }))[j]? = some g' ∧ g'.execs = g.execs := by
      intro j g hg hj
      refine ⟨if s.dur = j then { g with cap := none } else g, ?_, by split <;> rfl⟩
      rw [getElem?_modifyAt, List.getElem?_take]
      split <;> simp [hg] <;> omega
    generalize hs' : ({ s with batch := none, segs := modifyAt (s.segs.take (s.dur + 1)) s.dur ({ · with cap := none }), tail := []
                               gen := s.gen + 1, ends := s.ends ++ [s.dur] } : St R D L O) = s' at *
    have e1 : s'.conns = s.conns ∧ s'.cur = s.cur ∧ s'.gen = s.gen + 1 ∧ s'.ends = s.ends ++ [s.dur] ∧ s'.delivered = s.delivered ∧
      s'.refused = s.refused ∧ s'.segs = modifyAt (s.segs.take (s.dur + 1)) s.dur ({ · with cap := none }) := by rw [← hs']; simp
    clear hs'
    obtain ⟨hcon, hcur, hgen, hends, hdel, href, hsegs⟩ := e1
    have hpast : ∀ j, Past s j → Past s' j := Past.same hcon
    refine i.cut hup ?_ (by omega) hdel href hpast ?_
    · obtain ⟨m, hm⟩ := upTo_mono s (show s.dur ≤ s.last by omega)
      rw [upTo_last s (Nat.le_refl _)] at hm
      exact ⟨m, by rw [← hord]; exact hm⟩
    · intro c y hy
      rw [hcon] at hy
      have iy := i.conns c y hy
      have halive : ∀ w ∈ y.queue, w.alive s' → w.alive s ∧ w.k ≤ s.dur := by
        intro w hw ha
        have hwo := (iy.waits w hw).2
        rcases ha with h | h | h
        · exact ⟨.inl h, by have := hwo.free h; omega⟩
        · have := hwo.gen; omega
        · rw [hends] at h
          by_cases h1 : w.gen = s.gen
          · rw [h1, ← n.gens, getD_snoc] at h
            simp at h
            exact ⟨.inr (.inl h1), h⟩
          · have h2 : w.gen < s.ends.length := by rw [n.gens]; have := hwo.gen; omega
            rw [getD_snoc, ite_eq_left h2] at h
            have h3 := n.endsLe (s.ends.getD w.gen 0) (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]; simp)
            exact ⟨.inr (.inr h), by omega⟩
      refine ⟨iy.one, fun w hw => ?_, ?_, ?_, ?_⟩
      · obtain ⟨h1, hwo⟩ := iy.waits w hw
        refine ⟨h1, hpast _ hwo.past, by have := hwo.gen; omega, by rw [hcur]; exact hwo.free, by rw [hdel]; exact hwo.fresh, ?_, ?_⟩
        · intro ha
          obtain ⟨h2, h3⟩ := halive w hw ha
          obtain ⟨g, e, h4, h5, h6⟩ := hwo.there h2
          obtain ⟨g', h7, h8⟩ := hget _ _ h4 h3
          exact ⟨g', e, by rw [hsegs]; exact h7, h8 ▸ h5, h6⟩
        · intro ha e he
          rw [← hord] at he
          by_cases h2 : w.alive s
          · have h3 : s.dur < w.k := by
              refine Nat.lt_of_not_le fun h3 => ha ?_
              rcases h2 with h | h | h
              · exact .inl h
              · refine .inr (.inr ?_)
                rw [hends, h, ← n.gens, getD_snoc]; simpa using h3
              · by_cases h4 : w.gen < s.ends.length
                · refine .inr (.inr ?_); rw [hends, getD_snoc, ite_eq_left h4]; exact h
                · have := hwo.gen; have := n.gens
                  refine .inr (.inr ?_)
                  rw [hends, show w.gen = s.ends.length by omega, getD_snoc]; simpa using h3
            obtain ⟨g, a, h4, h5, h6, _⟩ := hwo.there h2
            rw [← h6]
            exact gone_after_cut i.nodup h3 h4 h5 e he
          · exact hwo.gone h2 e (order_sub _ e he)
      · intro r l sec must clk hp
        obtain ⟨h1, h2, h3⟩ := iy.ready r l sec must clk hp
        refine ⟨h1, fun h => by rw [hup, hcur, Nat.min_eq_left (by omega)]; exact h2 h, fun w hw => ?_⟩
        obtain ⟨h4, h5, h6⟩ := h3 w hw
        refine ⟨h4, h5, fun ha => ?_⟩
        obtain ⟨h7, h8⟩ := halive w hw ha
        obtain ⟨g, h9, h10⟩ := h6 h7
        obtain ⟨g', h11, h12⟩ := hget _ _ h9 h8
        exact ⟨g', by rw [hsegs]; exact h11, by rw [h12]; exact h10⟩
      · intro r l sec k' b hp
        obtain ⟨h1, h2, h3, h4, h5⟩ := iy.snap r l sec k' b hp
        rw [hup, hcur, Nat.min_eq_left (by omega)]
        exact ⟨h1, h2, h3, h4, h5⟩
      · intro r l sec t0 clk b hp
        have := (lk.held c y r l sec t0 clk b hy hp).1
        simp [hl] at this
  case kill m h =>
    have hm : s.cur ≤ m ∧ m ≤ s.last := by simp only [St.inFile] at h; grind
    exact i.restart n hm
  case power m j h hj =>
    have hm : s.cur ≤ m ∧ m ≤ s.last := by grind
    have ht : s.tail.take j = [] := by simp [n.tail]
    rw [ht, List.append_nil]
    exact i.restart n hm
  all_goals
    refine i.grow (.sameSegs ?_ ⟨rfl, rfl⟩ rfl (Past.same rfl)) rfl rfl (fun _ h => .inl h) (fun _ _ h => .inl h)
    first | exact Nat.le_refl _ | (simp only; grind)

/-! ## The theorem -/

/-- Everything that is promised of a state of the service. -/
structure Right (p : Prog R D L O) (d₀ : D) (s : St R D L O) : Prop where
  /-- one after another: the sections in `order` run on one thread from the first tables, give exactly what clients got,
  and leave the tables that the service has -/
  serial : ∃ d, (s.segs[s.last]?).map (·.d) = some d ∧ Serial p d₀ s.order d
  /-- the order is one that clients can observe: what had left the service when a section began stands before it, and a
  route goes on where it was -/
  orderly : Orderly p [] s.order
  /-- the clock never goes back along the order -/
  clock : s.order.Pairwise fun a b => a.t ≤ b.t
  /-- whatever has left the service (answers, events, requests to others) is in the order, with that content: no crash, no
  power loss and no failed fsync has taken back anything that somebody saw -/
  told : ∀ d ∈ s.delivered, ∃ e ∈ s.order, e.id = d.1 ∧ e.out = d.2
  /-- nothing leaves twice, and nothing has run twice -/
  once : (s.delivered.map (·.1)).Nodup ∧ (s.order.map (·.id)).Nodup
  /-- what was told that it did not happen (500, 503) did not happen, also after a crash -/
  refused : ∀ i ∈ s.refused, ∀ e ∈ s.order, e.id ≠ i

structure Inv (p : Prog R D L O) (d₀ : D) (s : St R D L O) : Prop where
  nums : Nums s
  locks : Locks s
  serial : SerialOk p d₀ s
  clock : Clock s
  told : Told p s

theorem Inv.init (d₀ : D) (todo : List (List R)) : Inv p d₀ (init d₀ todo) where
  nums := by constructor <;> simp [Cores.init, St.last]
  locks := by constructor <;> simp [Cores.init] <;> grind
  serial := by
    intro k g h
    cases k with
    | zero => simp only [Cores.init, List.getElem?_cons_zero, Option.some.injEq] at h; subst h; simp [Cores.init, St.upTo, flat, Seg.execs, Serial]
    | succ k => simp [Cores.init] at h
  clock := by
    constructor <;> simp [Cores.init, St.order, Seg.execs, St.last]
    · intro j k g g' c c' h1 h2 h3 h4
      cases j <;> simp_all
      subst h1; simp at h4
    · grind
  told := by
    constructor <;> simp [Cores.init, St.order, Seg.execs, Orderly]
    intro c x _
    exact ⟨by simp, by simp, by simp, by simp, by simp⟩

theorem Inv.step {d₀ : D} (hreads : ∀ r l d t, p.reads r = true → (p.sect r l d t).new = none) {s s' : St R D L O} {a : Act}
    (i : Inv p d₀ s) (h : step p good s a = some s') : Inv p d₀ s' :=
  have m := moves p h
  ⟨i.nums.move p m, i.locks.move m, i.serial.move i.nums (m.change p i.nums), i.clock.move i.nums i.locks m, i.told.move hreads i.nums i.locks m⟩

theorem Inv.right {d₀ : D} {s : St R D L O} (i : Inv p d₀ s) : Right p d₀ s where
  serial := by
    have hl : s.last < s.segs.length := by have := i.nums.ne; simp only [St.last]; omega
    have hg := List.getElem?_eq_getElem hl
    refine ⟨_, by rw [hg]; rfl, ?_⟩
    have := i.serial _ _ hg
    rwa [upTo_last s (Nat.le_refl _)] at this
  orderly := i.told.orderly
  clock := i.clock.sorted
  told d hd := by
    obtain ⟨e, h1, h2⟩ := i.told.delivered d hd
    exact ⟨e, order_sub _ e h1, h2⟩
  once := ⟨i.told.once, i.told.nodup⟩
  refused := i.told.refused

/-- **Several cores behave as one.** For every program whose reading routes change nothing, any number of connections with any
requests, and every sequence of steps, crashes, power losses and failed fsyncs among them: each state is right. -/
theorem right (hreads : ∀ r l d t, p.reads r = true → (p.sect r l d t).new = none) {d₀ : D} {todo : List (List R)} {s : St R D L O}
    (h : Reach p good d₀ todo s) : Right p d₀ s := by
  refine Inv.right ?_
  induction h with
  | init => exact .init d₀ todo
  | step a _ hs ih => exact ih.step hreads hs

/-- Readers never wait for the disk or the lock: a route that is marked as reading can take its snapshot whenever its
connection is free, and then run to its end. -/
theorem reader_never_waits {s : St R D L O} {c x r l sec clk} (hx : s.conns[c]? = some x) (hp : x.phase = .ready r l sec false clk) (hq : x.queue = []) :
    ∃ s', step p good s (.snap c) = some s' := by
  simp [step, St.conn?, hx, hp, goesOn, hq]

end Cores

#print axioms Cores.right
#print axioms Cores.reader_never_waits
