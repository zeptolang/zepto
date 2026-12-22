import Zepto.SimpProof
import Zepto.Walk
/-! What `walk` accepts is right: from places that match, both programs come to the same end, or to places that match again. -/
namespace Zepto
open Std (HashMap)

variable {E : Env}

/-! ## Values stay as they are when a stretch grows -/

structure Rho.Le (ρ ρ' : Rho E) : Prop where
  regs : ρ'.regs = ρ.regs
  res : ∃ l, ρ'.res = ρ.res ++ l
  worlds : ∃ l, ρ'.worlds = ρ.worlds ++ l

theorem get_append {α} {l : List α} {k : Nat} {v : α} (m : List α) (h : l[k]? = some v) : (l ++ m)[k]? = some v := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h

theorem eval_mono {ρ ρ' : Rho E} (h : ρ.Le ρ') : ∀ {t : Term} {v : W}, t.eval ρ = some v → t.eval ρ' = some v := by
  obtain ⟨hr, ⟨l, hl⟩, ⟨m, hm⟩⟩ := h
  intro t
  induction t with
  | reg r => intro v h; simpa [Term.eval, hr] using h
  | res k => intro v h; simp only [Term.eval, hl] at h ⊢; exact get_append l h
  | cst _ | sym _ _ | page _ _ => intro v h; exact h
  | lo s o t ih =>
    intro v h; simp only [Term.eval, Option.map_eq_some_iff] at h ⊢
    obtain ⟨a, ha, rfl⟩ := h; exact ⟨a, ih ha, rfl⟩
  | op1 o a ih =>
    intro v h; simp only [Term.eval, Option.map_eq_some_iff] at h ⊢
    obtain ⟨a, ha, rfl⟩ := h; exact ⟨a, ih ha, rfl⟩
  | op2 o a b iha ihb =>
    intro v h; simp only [Term.eval, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨a, ha, b, hb, rfl⟩ := h; exact ⟨a, iha ha, b, ihb hb, rfl⟩
  | op3 o a b c iha ihb ihc =>
    intro v h; simp only [Term.eval, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := h; exact ⟨a, iha ha, b, ihb hb, c, ihc hc, rfl⟩
  | load e size a ih =>
    intro v h; simp only [Term.eval, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨w, hw, a, ha, rfl⟩ := h; exact ⟨w, by rw [hm]; exact get_append m hw, a, ih ha, rfl⟩
  | hdr e a ih =>
    intro v h; simp only [Term.eval, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨w, hw, a, ha, rfl⟩ := h; exact ⟨w, by rw [hm]; exact get_append m hw, a, ih ha, rfl⟩
  | find e a b iha ihb =>
    intro v h; simp only [Term.eval, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨w, hw, a, ha, b, hb, rfl⟩ := h; exact ⟨w, by rw [hm]; exact get_append m hw, a, iha ha, b, ihb hb, rfl⟩

/-! ## What is known is true -/

/-- The active tries are the same in both programs, and the blocks that catch stand at the same place. -/
def TriesOk (E : Env) (cut : Nat → Option (Nat × Nat)) : List (Int × Nat) → List (W × Nat) → List (W × Nat) → Prop
  | [], [], [] => True
  | (o, h) :: r, (a, hs) :: rs, (b, ht) :: rt =>
    a = E.symAddr frameSym + BitVec.ofInt 64 o ∧ b = a ∧ ht = h ∧ cut h = some (hs, 0) ∧ TriesOk E cut r rs rt
  | _, _, _ => False

structure Inv (cut : Nat → Option (Nat × Nat)) (y : Sym) (ρ : Rho E) (ss ts : State E) : Prop where
  world : ts.world = ss.world
  now : ρ.worlds[y.ew]? = some ss.world
  len : ρ.worlds.length = y.ew + 1
  hdr : ∃ w, ρ.worlds[y.eh]? = some w ∧ ∀ x, E.hdr w x = E.hdr ss.world x
  res : ρ.res.length = y.nr
  src : ∀ r t, y.getS r = some t → t.eval ρ = some (ss.loc r)
  tgt : ∀ l t, y.getT l = some t → t.eval ρ = some (ts.loc l)
  facts : ∀ u b, (u, b) ∈ y.facts → ∃ v, u.eval ρ = some v ∧ decide (v ≠ 0) = b
  tries : TriesOk E cut y.tries ss.tries ts.tries

variable {cut : Nat → Option (Nat × Nat)} {y : Sym} {ρ : Rho E} {ss ts : State E}

theorem Inv.ofS (I : Inv cut y ρ ss ts) {t t' : Term} (h : y.ofS t = some t') : t'.eval ρ = some (ss.val t) := by
  obtain ⟨w, hw, hh⟩ := I.hdr
  exact subst_eval I.src I.now hw hh h

theorem Inv.ofT (I : Inv cut y ρ ss ts) {t t' : Term} (h : y.ofT t = some t') : t'.eval ρ = some (ts.val t) := by
  obtain ⟨w, hw, hh⟩ := I.hdr
  unfold State.val; rw [I.world]
  exact subst_eval I.tgt I.now hw hh h

theorem Inv.same (I : Inv cut y ρ ss ts) {a b : Term} (h : (y.ofS a).isSome) (h' : y.ofS a = y.ofT b) : ts.val b = ss.val a := by
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 h
  have h1 := I.ofS ht; have h2 := I.ofT (h' ▸ ht)
  rw [h1] at h2; exact (Option.some.inj h2).symm

theorem mapM_vals {f : Term → Option Term} {g : Term → W} (hf : ∀ t t', f t = some t' → t'.eval ρ = some (g t)) :
    ∀ {l l' : List Term}, l.mapM f = some l' → l'.map (Term.eval ρ) = (l.map g).map some := by
  intro l
  induction l with
  | nil => intro l' h; simp at h; subst h; rfl
  | cons a l ih =>
    intro l' h
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a', ha, r, hr, rfl⟩ := h
    simp [hf a a' ha, ih hr]

theorem Inv.sames (I : Inv cut y ρ ss ts) {a b : List Term} (h : (a.mapM y.ofS).isSome) (h' : a.mapM y.ofS = b.mapM y.ofT) :
    b.map ts.val = a.map ss.val := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 h
  have h1 := mapM_vals (g := ss.val) (fun t t' => I.ofS) hl
  have h2 := mapM_vals (g := ts.val) (fun t t' => I.ofT) (h' ▸ hl)
  rw [h1] at h2
  exact ((List.map_inj_right (fun _ _ => Option.some.inj)).1 h2).symm

theorem foldl_inv {α β} (P : β → Prop) {f : β → α → β} {l : List α} (hf : ∀ b a, a ∈ l → P b → P (f b a)) : ∀ {b}, P b → P (l.foldl f b) := by
  induction l with
  | nil => intro b h; exact h
  | cons a l ih =>
    intro b h
    exact ih (fun b a' h' => hf b a' (List.mem_cons_of_mem _ h')) (hf b a (by simp) h)

theorem Inv.fact (I : Inv cut y ρ ss ts) {u : Term} {b : Bool} {v : W} (h : (u, b) ∈ y.facts) (hv : u.eval ρ = some v) : decide (v ≠ 0) = b := by
  obtain ⟨v', h1, h2⟩ := I.facts u b h
  rw [hv] at h1; cases h1; exact h2

theorem Inv.ways (I : Inv cut y ρ ss ts) {a b : Term} {u v : W} (ha : a.eval ρ = some u) (hb : b.eval ρ = some v) :
    y.ways a b &&& (E.frel u v).bit = (E.frel u v).bit := by
  refine foldl_inv (fun (r : Mask) => r &&& (E.frel u v).bit = (E.frel u v).bit) ?_ (by cases E.frel u v <;> decide)
  intro r (t, k) hm hP
  split
  · rename_i m a' b' k' he
    cases he
    split
    · rename_i h; obtain ⟨rfl, rfl⟩ := h
      have := I.fact hm (eval_op2.2 ⟨u, v, ha, hb, rfl⟩)
      simp only [Env.e2, b2w_ne] at this
      revert hP this
      cases E.frel u v <;> cases k <;> simp only [FRel.bit, ite_true, ite_false, Bool.false_eq_true] <;> bv_decide
    · exact hP
  · exact hP

/-- How the values compare is one of the ways that `rel` gives. -/
theorem Inv.rel (I : Inv cut y ρ ss ts) {a b : Term} {u v : W} (ha : a.eval ρ = some u) (hb : b.eval ρ = some v) :
    y.rel a b &&& (E.frel u v).bit = (E.frel u v).bit := by
  unfold Sym.rel
  split
  · rename_i h; subst h
    rw [ha] at hb; cases hb
    have := I.ways ha ha
    revert this
    generalize y.ways a a = m
    rcases rel_self (E := E) u with h | h <;> rw [h] <;> simp only [FRel.bit] <;> bv_decide
  · split
    · have := I.ways hb ha
      revert this
      generalize y.ways b a = m
      rw [E.frel_swap u v]
      cases E.frel u v <;> simp only [FRel.bit, FRel.swap, swapMask] <;> bv_decide
    · exact I.ways ha hb

theorem small_eval {d : Term} {v : W} (h : d.eval ρ = some v) : (small d).eval ρ = some (b2w ((1 : W).ult (v + 1))) :=
  mkOp2_eval rfl (mkOp2_eval h rfl)

theorem Inv.knows (I : Inv cut y ρ ss ts) {u : Term} {b : Bool} {v : W} (h : y.knows u b = true) (hv : u.eval ρ = some v) :
    decide (v ≠ 0) = b := by
  unfold Sym.knows at h
  split at h
  · simp only [Term.eval, Option.some.injEq] at hv
    subst hv
    simp only [beq_iff_eq] at h
    rw [← h]; simp [bne, BEq.beq]
  · rename_i m p q
    obtain ⟨p', q', hp, hq, rfl⟩ := eval_op2.1 hv
    have := I.rel hp hq
    simp only [Env.e2, b2w_ne, beq_iff_eq] at h ⊢
    revert h this
    generalize y.rel p q = r
    cases E.frel p' q' <;> cases b <;> simp only [FRel.bit, Bool.false_eq_true, ite_true, ite_false] <;> bv_decide
  · rename_i hi lo d
    simp only [Bool.or_eq_true, List.contains_iff_mem, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
    rcases h with h | ⟨⟨rfl, h1⟩, h2⟩
    · exact I.fact h hv
    · obtain ⟨hi', lo', d', hh, hl, hd, rfl⟩ := eval_op3.1 hv
      have e : (mkOp2 .sar lo (.cst 63)).eval ρ = some (E.e2 .sar lo' 63) := mkOp2_eval hl rfl
      rw [← h1, hh] at e; cases e
      have := I.fact h2 (small_eval hd)
      simp only [b2w_ne, decide_eq_true_iff] at this
      have : divBad (lo'.sshiftRight 63) lo' d' = false := idiv_runs _ _ (by rintro rfl; simp at this) (by rintro rfl; revert this; decide)
      show decide (b2w (divBad (lo'.sshiftRight 63) lo' d') ≠ 0) = false
      rw [this]; decide
  · exact I.fact (by simpa using h) hv

theorem Inv.isMin (I : Inv cut y ρ ss ts) {n : Term} {n' : W} {b : Bool} (hn : n.eval ρ = some n') (h : y.knows (isMin n) b = true) :
    decide (n' = minInt) = b := by
  have : (Zepto.isMin n).eval ρ = some (b2w (n'.ssubOverflow 1)) := mkOp2_eval hn rfl
  rw [← I.knows h this]
  simp only [b2w_ne, minInt]; bv_decide

theorem Inv.round (I : Inv cut y ρ ss ts) {r : FRel} {o : Op2} {a t : Term} {x : W} (ho : ∀ x y, E.e2 o x y = E.f2 o x y) (ha : a.eval ρ = some x)
    (h : y.round r o a = some t) : t.eval ρ = some (E.round r o x) := by
  have hn : (Term.op1 .cvtt a).eval ρ = some (E.f1 .cvtt x) := eval_op1.2 ⟨x, ha, rfl⟩
  have hw : (Term.op1 .itof (.op1 .cvtt a)).eval ρ = some (E.f1 .itof (E.f1 .cvtt x)) := eval_op1.2 ⟨_, hn, rfl⟩
  have hs : (mkOp2 .shl (mkOp2 .shr a (.cst 63)) (.cst 63)).eval ρ = some (x &&& minInt) := by
    have e : E.e2 .shl (E.e2 .shr x 63) 63 = x &&& minInt := by simp only [Env.e2, minInt]; bv_decide
    rw [← e]; exact mkOp2_eval (mkOp2_eval ha rfl) rfl
  have hm := I.rel hw ha
  unfold Sym.round at h
  unfold Env.round
  dsimp only at h ⊢
  generalize y.rel (Term.op1 .itof (.op1 .cvtt a)) a = m at h hm
  split at h
  · rename_i hk; cases h
    rw [ite_eq_left (of_decide_eq_true (I.isMin hn hk)), ha]
  · split at h
    · simp at h
    · rename_i hk
      rw [ite_eq_right (of_decide_eq_false (I.isMin hn (by simpa using hk)))]
      generalize E.frel (E.f1 .itof (E.f1 .cvtt x)) x = q at hm ⊢
      split at h
      · rename_i h0; cases h
        have : q ≠ r := by rintro rfl; revert hm h0; cases q <;> simp only [FRel.bit] <;> bv_decide
        rw [mkOp2_eval hs hw, ite_eq_right this]; rfl
      · split at h
        · rename_i h0; cases h
          have : q = r := by
            clear hw hs hn ha
            cases q <;> cases r <;> first | rfl | (exfalso; simp only [FRel.bit] at hm h0; bv_decide)
          rw [mkOp2_eval hs (mkOp2_eval hw rfl), ho, ite_eq_left this]; rfl
        · simp at h

/-- What `reduce` makes of a term has its value. -/
theorem Inv.reduce (I : Inv cut y ρ ss ts) {t : Term} {v : W} (h : t.eval ρ = some v) : (y.reduce t).eval ρ = some v := by
  unfold Sym.reduce
  split
  · split
    · rename_i a d hk
      obtain ⟨a', d', ha, hd, rfl⟩ := eval_op2.1 h
      have := I.knows hk (small_eval hd)
      simp only [b2w_ne, decide_eq_false_iff_not] at this
      rw [mkOp2_eval ha hd]; simp only [Env.e2, small_ok a' d' this]
    · exact h
  · rename_i a b
    obtain ⟨a', b', ha, hb, rfl⟩ := eval_op2.1 h
    have hm := I.rel ha hb
    dsimp only
    generalize y.rel a b = m at hm ⊢
    split
    · rw [mk3_eval (mkRel_eval 1 ha hb) ha hb]; simp only [Env.e2, Env.e3, b2w_ne]; congr 1
      generalize E.frel a' b' = q at hm ⊢; cases q <;> simp only [FRel.bit] at hm ⊢ <;> first | rfl | (exfalso; bv_decide)
    · split
      · rw [mkOp2_eval ha hb]; simp only [Env.e2]; congr 1
        generalize E.frel a' b' = q at hm ⊢; cases q <;> simp only [FRel.bit] at hm ⊢ <;> (exfalso; bv_decide)
      · split
        · rw [mkOp2_eval ha hb]; simp only [Env.e2]; congr 1
          generalize E.frel a' b' = q at hm ⊢; cases q <;> simp only [FRel.bit] at hm ⊢ <;> (exfalso; bv_decide)
        · exact h
  · rename_i a b
    obtain ⟨a', b', ha, hb, rfl⟩ := eval_op2.1 h
    have hm := I.rel ha hb
    dsimp only
    generalize y.rel a b = m at hm ⊢
    split
    · rw [mk3_eval (mkRel_eval 4 ha hb) ha hb]; simp only [Env.e2, Env.e3, b2w_ne]; congr 1
      generalize E.frel a' b' = q at hm ⊢; cases q <;> simp only [FRel.bit] at hm ⊢ <;> first | rfl | (exfalso; bv_decide)
    · split
      · rw [mkOp2_eval ha hb]; simp only [Env.e2]; congr 1
        generalize E.frel a' b' = q at hm ⊢; cases q <;> simp only [FRel.bit] at hm ⊢ <;> (exfalso; bv_decide)
      · split
        · rw [mkOp2_eval ha hb]; simp only [Env.e2]; congr 1
          generalize E.frel a' b' = q at hm ⊢; cases q <;> simp only [FRel.bit] at hm ⊢ <;> (exfalso; bv_decide)
        · exact h
  · rename_i a
    obtain ⟨a', ha, rfl⟩ := eval_op1.1 h
    have hn : (Term.op1 .cvtt a).eval ρ = some (E.f1 .cvtt a') := eval_op1.2 ⟨a', ha, rfl⟩
    have hm := I.rel ha (show (Term.cst 0).eval ρ = some 0 from rfl)
    dsimp only
    generalize y.rel a (.cst 0) = m at hm ⊢
    split
    · rename_i hk; rw [hn]; simp only [Env.e1]; rw [ite_eq_left (of_decide_eq_false (I.isMin hn hk))]
    · split
      · exact h
      · rename_i hk
        have hk := of_decide_eq_true (I.isMin hn (by simpa using hk))
        have he : E.e1 .ftoi a' = match E.frel a' 0 with | .un => 0 | .gt => maxInt | _ => minInt := by
          simp only [Env.e1]; rw [ite_eq_right (Decidable.not_not.2 hk)]; cases E.frel a' 0 <;> rfl
        rw [he] at h ⊢
        rw [hk] at hn
        split
        · generalize E.frel a' 0 = q at hm ⊢; cases q <;> simp only [FRel.bit] at hm ⊢ <;> first | rfl | (exfalso; bv_decide)
        · split
          · refine eval_op1.2 ⟨_, hn, ?_⟩
            generalize E.frel a' 0 = q at hm ⊢; cases q <;> simp only [FRel.bit] at hm ⊢ <;> first | (exfalso; bv_decide) | rfl
          · split
            · rw [hn]
              generalize E.frel a' 0 = q at hm ⊢; cases q <;> simp only [FRel.bit] at hm ⊢ <;> first | rfl | (exfalso; bv_decide)
            · exact h
  · rename_i a
    obtain ⟨a', ha, rfl⟩ := eval_op1.1 h
    cases hr : y.round .gt .fsub a with
    | none => exact h
    | some t => exact I.round (fun _ _ => rfl) ha hr
  · rename_i a
    obtain ⟨a', ha, rfl⟩ := eval_op1.1 h
    cases hr : y.round .lt .fadd a with
    | none => exact h
    | some t => exact I.round (fun _ _ => rfl) ha hr
  · exact h

/-- A condition of the source whose normal form is known. -/
theorem Inv.condS (I : Inv cut y ρ ss ts) {c u : Term} {b k : Bool} (h : (y.ofS c).map normCond = some (u, b)) (hk : y.knows u k = true) :
    ss.val c ≠ 0 ↔ k = b := by
  obtain ⟨t, ht, hn⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨v', h1, h2⟩ := normCond_eval t (I.ofS ht)
  rw [hn] at h1 h2
  rw [h2, I.knows hk h1]

theorem Inv.condT (I : Inv cut y ρ ss ts) {c u : Term} {b k : Bool} (h : (y.ofT c).map normCond = some (u, b)) (hk : y.knows u k = true) :
    ts.val c ≠ 0 ↔ k = b := by
  obtain ⟨t, ht, hn⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨v', h1, h2⟩ := normCond_eval t (I.ofT ht)
  rw [hn] at h1 h2
  rw [h2, I.knows hk h1]

theorem Inv.found (I : Inv cut y ρ ss ts) {m k : Term} {b : Bool} {vm vk : W} (h : y.found m k b = true)
    (hm : m.eval ρ = some vm) (hk : k.eval ρ = some vk) : E.find ss.world vm vk ≠ 0 ↔ b = true := by
  have := I.knows h (v := E.e2 (.cmp .eq) (E.find ss.world vm vk) 0) (by simp [Term.eval, hm, hk, I.now])
  simp only [Env.e2, b2w_ne, Cond.eval] at this
  cases b <;> simp_all

/-! ## Changes of the source alone -/

theorem Inv.setS (I : Inv cut y ρ ss ts) {d : Nat} {v : Term} {x : W} (h : v.eval ρ = some x) :
    Inv cut { y with s := y.s.insert d v } ρ { ss with loc := setLoc ss.loc d x } ts :=
  { I with
    src := by
      intro r t hr
      simp only [Sym.getS, Option.some.injEq, Std.HashMap.getD_insert] at hr
      simp only [setLoc]
      by_cases hd : d = r
      · subst hd; simp at hr; subst hr; simpa using h
      · have : ¬ r = d := fun h => hd h.symm
        simp [hd] at hr; simp only [this, ite_false]
        exact I.src r t (by simp [Sym.getS, hr]) }

theorem Inv.setT (I : Inv cut y ρ ss ts) {d : Nat} {v : Option Term} {x : W} (h : ∀ t, v = some t → t.eval ρ = some x) :
    Inv cut { y with t := match (generalizing := false) v with | some v => y.t.insert d v | none => y.t.erase d } ρ ss { ts with loc := setLoc ts.loc d x } :=
  { I with
    tgt := by
      intro r t hr
      simp only [setLoc]
      cases v with
      | some v =>
        simp only [Sym.getT, Std.HashMap.getElem?_insert] at hr
        by_cases hd : d = r
        · subst hd; simp at hr; subst hr; simpa using h v rfl
        · have : ¬ r = d := fun h => hd h.symm
          simp [hd] at hr; simp only [this, ite_false]
          exact I.tgt r t hr
      | none =>
        simp only [Sym.getT, Std.HashMap.getElem?_erase] at hr
        by_cases hd : d = r
        · simp [hd] at hr
        · have : ¬ r = d := fun h => hd h.symm
          simp [hd] at hr; simp only [this, ite_false]
          exact I.tgt r t hr }

theorem kill_nil (w : E.World) (f : Nat → W) : killLocs w [] f = f := by funext x; simp [killLocs]

theorem mapM_cons' {f : Term → Option Term} {args : List Term} {m : Term} {l : List Term} (h : args.mapM f = some (m :: l)) :
    ∃ a r, args = a :: r ∧ f a = some m ∧ r.mapM f = some l := by
  cases args with
  | nil => simp at h
  | cons a r =>
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, List.cons.injEq] at h
    obtain ⟨a', ha, r', hr, rfl, rfl⟩ := h
    exact ⟨a, r, rfl, ha, hr⟩

theorem mapM_nil' {f : Term → Option Term} {args : List Term} (h : args.mapM f = some []) : args = [] := by
  cases args with
  | nil => rfl
  | cons a r => simp [Option.bind_eq_some_iff] at h

theorem mapM2 {f : Term → Option Term} {args : List Term} {m k : Term} (h : args.mapM f = some [m, k]) :
    ∃ a b, args = [a, b] ∧ f a = some m ∧ f b = some k := by
  obtain ⟨a, r, rfl, ha, h⟩ := mapM_cons' h
  obtain ⟨b, r, rfl, hb, h⟩ := mapM_cons' h
  obtain rfl := mapM_nil' h
  exact ⟨a, b, rfl, ha, hb⟩

theorem mapM3 {f : Term → Option Term} {args : List Term} {m k d : Term} (h : args.mapM f = some [m, k, d]) :
    ∃ a b c, args = [a, b, c] ∧ f a = some m ∧ f b = some k ∧ f c = some d := by
  obtain ⟨a, r, rfl, ha, h⟩ := mapM_cons' h
  obtain ⟨b, c, rfl, hb, hc⟩ := mapM2 h
  exact ⟨a, b, c, rfl, ha, hb, hc⟩

/-- A call of the source that gives v and leaves the world as it is. -/
theorem call_pure {S : Prog} (hk : S.killed = []) {f : String} {args : List Term} {r : Nat} {pos : Pos} {v : W}
    (hf : f ≠ "rt_try_leave") (h : E.call ss.world (some f) (args.map ss.val) pos = .ret v ss.world) :
    stepOp S (.call (some f) args (some r) pos) ss = .go { ss with loc := setLoc ss.loc r v } := by
  simp [stepOp, h, triesAfter, hf, hk, kill_nil, setDst]

theorem sMove_go (S : Prog) (hk : S.killed = []) (I : Inv cut y ρ ss ts) {op : Op} {y' : Sym} (h : sMove y op = .go y') :
    ∃ ss', stepOp S op ss = .go ss' ∧ Inv cut y' ρ ss' ts := by
  cases op with
  | set d e =>
    simp only [sMove] at h
    split at h
    · rename_i v hv; simp only [SMove.go.injEq] at h; subst h
      exact ⟨_, rfl, I.setS (I.ofS hv)⟩
    · simp at h
  | store n a v => simp [sMove] at h
  | guard c sym args pos =>
    simp only [sMove] at h
    split at h
    · rename_i u b hu
      split at h
      · rename_i hk; simp only [SMove.go.injEq] at h; subst h
        have := I.condS hu hk
        have h0 : ss.val c = 0 := by
          by_cases h0 : ss.val c = 0
          · exact h0
          · have := this.1 h0; cases b <;> simp at this
        exact ⟨ss, by simp [stepOp, h0], I⟩
      · split at h <;> simp at h
    · simp at h
  | call f args dst pos =>
    cases dst with
    | none => simp [sMove] at h
    | some r =>
      simp only [sMove] at h
      split at h
      · rename_i m k d ha
        obtain ⟨a, b, c, rfl, hm, hk', hd⟩ := mapM3 ha
        have hm := I.ofS hm; have hk' := I.ofS hk'; have hd := I.ofS hd
        split at h
        · rename_i hf; simp only [SMove.go.injEq] at h; subst h
          have hf := (I.found hf hm hk').2 rfl
          refine ⟨_, call_pure hk (by decide) (E.getOr_hit _ _ _ _ _ hf), I.setS ?_⟩
          simp [Term.eval, I.now, hm, hk']
        · split at h
          · rename_i hf; simp only [SMove.go.injEq] at h; subst h
            have hf : E.find ss.world (ss.val a) (ss.val b) = 0 := by
              by_cases h0 : E.find ss.world (ss.val a) (ss.val b) = 0
              · exact h0
              · exact absurd ((I.found hf hm hk').1 h0) (by decide)
            exact ⟨_, call_pure hk (by decide) (E.getOr_miss _ _ _ _ _ hf), I.setS hd⟩
          · simp at h
      · rename_i m k ha
        obtain ⟨a, b, rfl, hm, hk'⟩ := mapM2 ha
        have hm := I.ofS hm; have hk' := I.ofS hk'
        split at h
        · rename_i hf; simp only [SMove.go.injEq] at h; subst h
          have hf := (I.found hf hm hk').2 rfl
          refine ⟨_, call_pure hk (by decide) (E.at_hit _ _ _ _ hf), I.setS ?_⟩
          simp [Term.eval, I.now, hm, hk']
        · simp at h
      · simp at h

theorem sMove_fails (I : Inv cut y ρ ss ts) {op : Op} {sym : String} {args : List Term} {pos : Pos} (h : sMove y op = .fails sym args pos) :
    ∃ c, op = .guard c sym args pos ∧ ss.val c ≠ 0 ∧ noret sym = true := by
  cases op with
  | set d e => simp only [sMove] at h; split at h <;> simp at h
  | store n a v => simp [sMove] at h
  | guard c sym' args' pos' =>
    simp only [sMove] at h
    split at h
    · rename_i u b hu
      split at h
      · simp at h
      · split at h
        · rename_i hk; simp only [SMove.fails.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          simp only [Bool.and_eq_true] at hk
          exact ⟨c, rfl, (I.condS hu hk.1).2 rfl, hk.2⟩
        · simp at h
    · simp at h
  | call f args dst pos =>
    cases dst with
    | none => simp [sMove] at h
    | some r =>
      simp only [sMove] at h
      split at h <;> (try split at h) <;> (try split at h) <;> simp at h

/-! ## Steps of a program -/

abbrev Conf (E : Env) := List Op × Exit × State E

def at_ (P : Prog) (j : Nat) (s : State E) : Conf E := (P.blocks[j]!.ops, P.blocks[j]!.exit, s)

/-- From c the program is in c' after a steps. -/
def Steps (P : Prog) (a : Nat) (c c' : Conf E) : Prop := ∀ k, run P (k + a) c.1 c.2.1 c.2.2 = run P k c'.1 c'.2.1 c'.2.2

/-- From c the program ends with r. -/
def Finishes (P : Prog) (c : Conf E) (r : Result E) : Prop := ∃ a, ∀ k, run P (k + a) c.1 c.2.1 c.2.2 = some r

theorem Steps.trans {P : Prog} {a b : Nat} {c c' c'' : Conf E} (h : Steps P a c c') (h' : Steps P b c' c'') : Steps P (b + a) c c'' := by
  intro k; rw [← Nat.add_assoc, h, h']

theorem Steps.finishes {P : Prog} {a : Nat} {c c' : Conf E} {r : Result E} (h : Steps P a c c') (h' : Finishes P c' r) : Finishes P c r := by
  obtain ⟨b, hb⟩ := h'
  exact ⟨b + a, fun k => by rw [← Nat.add_assoc, h, hb]⟩

theorem Steps.refl {P : Prog} (c : Conf E) : Steps P 0 c c := fun _ => rfl

theorem step_go {P : Prog} {op : Op} {ops : List Op} {x : Exit} {s s' : State E} (h : stepOp P op s = .go s') :
    Steps P 1 (op :: ops, x, s) (ops, x, s') := by intro k; simp [run, h]

theorem step_done {P : Prog} {op : Op} {ops : List Op} {x : Exit} {s : State E} {r : Result E} (h : stepOp P op s = .done r) :
    Finishes P (op :: ops, x, s) r := ⟨1, by intro k; simp [run, h]⟩

theorem step_catch {P : Prog} {op : Op} {ops : List Op} {x : Exit} {s s' : State E} {j : Nat} (h : stepOp P op s = .catch_ j s') :
    Steps P 1 (op :: ops, x, s) (at_ P j s') := by intro k; simp [run, h, at_]

theorem step_jmp {P : Prog} {j : Nat} {s : State E} : Steps P 1 ([], .jmp j, s) (at_ P j s) := by intro k; simp [run, at_]

theorem step_br {P : Prog} {e : Term} {t f : Nat} {s : State E} : Steps P 1 ([], .br e t f, s) (at_ P (if s.val e ≠ 0 then t else f) s) := by
  intro k; simp only [run, at_]; split <;> rfl

/-- A guard that fails is the call of a function that does not return. -/
theorem guard_fails {P : Prog} {c : Term} {sym : String} {args : List Term} {pos : Pos} {ops : List Op} {x : Exit} {s : State E}
    (h : s.val c ≠ 0) (hn : noret sym = true) : Steps P 0 (.guard c sym args pos :: ops, x, s) ([.call (some sym) args none pos], .trap, s) := by
  intro k
  cases k with
  | zero => rfl
  | succ k =>
    have := E.noret_call sym s.world (args.map s.val) pos hn
    simp only [run, stepOp, h, ite_false]
    revert this
    cases E.call s.world (some sym) (args.map s.val) pos with
    | ret v w => simp [Outcome.returns]
    | stop w => simp
    | thrown v w => intro _; simp only [throw_]; cases s.tries <;> simp

/-! ## The source goes on alone -/

/-- c stands in the program, or nowhere, before a call that does not return. -/
def Src.Valid (S : Prog) (c : Src) : Prop :=
  (c.ops = S.blocks[c.i]!.ops.drop c.p ∧ c.x = S.blocks[c.i]!.exit) ∨
  (c.moved = false ∧ c.x = .trap ∧ ∃ sym args pos, noret sym = true ∧ c.ops = [.call (some sym) args none pos])

theorem at_valid (S : Prog) (i : Nat) : (Src.at_ S i).Valid S := .inl ⟨rfl, rfl⟩

theorem next_valid {S : Prog} {c : Src} {op : Op} {r : List Op} (h : c.Valid S) (ho : c.ops = op :: r)
    (hn : ∀ sym args pos, op ≠ .call (some sym) args none pos ∨ noret sym = false) : (⟨true, c.i, c.p + 1, r, c.x⟩ : Src).Valid S := by
  rcases h with ⟨h1, h2⟩ | ⟨_, _, sym, args, pos, h3, h4⟩
  · left
    refine ⟨?_, h2⟩
    show r = _
    rw [← List.drop_drop, ← h1, ho]; rfl
  · rw [ho] at h4
    simp only [List.cons.injEq] at h4
    rcases hn sym args pos with h | h
    · exact absurd h4.1 h
    · simp [h] at h3

theorem alone_sound {S : Prog} (hk : S.killed = []) (I : Inv cut y ρ ss ts) {c c' : Src} {y' : Sym} (hv : c.Valid S)
    (h : alone S y c = some (y', c')) :
    ∃ a ss', Steps S a (c.ops, c.x, ss) (c'.ops, c'.x, ss') ∧ (c'.moved = true → a ≥ 1) ∧ Inv cut y' ρ ss' ts ∧ c'.Valid S := by
  obtain ⟨m, i, p, ops, x⟩ := c
  unfold alone at h
  split at h
  · rename_i op r ho
    simp only at ho; subst ho
    split at h
    · simp at h
    · rename_i y'' hs
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨ss', h1, h2⟩ := sMove_go S hk I hs
      refine ⟨1, ss', step_go h1, fun _ => Nat.le_refl _, h2, next_valid hv rfl ?_⟩
      intro sym args pos
      left; intro he; subst he; simp [sMove] at hs
    · rename_i sym args pos hs
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨c, rfl, hc, hn⟩ := sMove_fails I hs
      exact ⟨0, ss, guard_fails hc hn, by simp, I, .inr ⟨rfl, rfl, sym, args, pos, hn, rfl⟩⟩
  · rename_i ho
    simp only at ho; subst ho
    split at h
    · rename_i t hx
      simp only at hx; subst hx
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨1, ss, step_jmp, fun _ => Nat.le_refl _, I, at_valid S t⟩
    · rename_i e t f hx
      simp only at hx; subst hx
      split at h
      · rename_i u b hu
        split at h
        · rename_i hk; simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨1, ss, ?_, fun _ => Nat.le_refl _, I, at_valid S t⟩
          have := step_br (P := S) (e := e) (t := t) (f := f) (s := ss)
          rwa [ite_eq_left ((I.condS hu hk).2 rfl)] at this
        · split at h
          · rename_i hk; simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            refine ⟨1, ss, ?_, fun _ => Nat.le_refl _, I, at_valid S f⟩
            have := step_br (P := S) (e := e) (t := t) (f := f) (s := ss)
            rwa [ite_eq_right (fun h => by have := (I.condS hu hk).1 h; cases b <;> simp at this)] at this
          · simp at h
      · simp at h
    · simp at h

/-! ## Events: both programs do the same to the world -/

theorem eraseAll_get {ks : List Nat} : ∀ {m : HashMap Nat Term} {l : Nat} {t : Term}, (eraseAll m ks)[l]? = some t → m[l]? = some t ∧ l ∉ ks := by
  induction ks with
  | nil => intro m l t h; exact ⟨h, by simp⟩
  | cons k ks ih =>
    intro m l t h
    obtain ⟨h1, h2⟩ := ih (m := m.erase k) h
    rw [Std.HashMap.getElem?_erase] at h1
    split at h1
    · simp at h1
    · rename_i hk; exact ⟨h1, by simp only [List.mem_cons, not_or]; exact ⟨fun h => hk (by simp [h]), h2⟩⟩

/-- The stretch with one more memory and one more result. -/
def Rho.next (ρ : Rho E) (w : E.World) (l : List W) : Rho E := ⟨ρ.regs, ρ.res ++ l, ρ.worlds ++ [w]⟩

theorem Rho.le_next (ρ : Rho E) (w : E.World) (l : List W) : ρ.Le (ρ.next w l) := ⟨rfl, ⟨l, rfl⟩, ⟨[w], rfl⟩⟩

theorem next_now {ρ : Rho E} {n : Nat} {w : E.World} {l : List W} (h : ρ.worlds.length = n) : (ρ.next w l).worlds[n]? = some w := by
  subst h; simp [Rho.next]

theorem next_res {ρ : Rho E} {n : Nat} {w : E.World} {v : W} (h : ρ.res.length = n) : (Term.res n).eval (ρ.next w [v]) = some v := by
  subst h; simp [Rho.next, Term.eval]

/-- After a call that gave v and left the world w. -/
theorem Inv.called (I : Inv cut y ρ ss ts) (w : E.World) (v : W) (killed : List Nat) (dst dst' : Option Nat) {fs : List (Term × Bool)}
    {tr : List (Int × Nat)} {trs trt : List (W × Nat)} (htr : TriesOk E cut tr trs trt)
    (hfs : ∀ u b, (u, b) ∈ fs → ∃ x, u.eval (ρ.next w [v]) = some x ∧ decide (x ≠ 0) = b) :
    Inv cut { y with s := putDst y.s dst (.res y.nr), t := putDst (eraseAll y.t killed) dst' (.res y.nr)
                     ew := y.ew + 1, eh := y.ew + 1, nr := y.nr + 1, facts := fs, tries := tr }
      (ρ.next w [v]) ⟨setDst ss.loc dst v, w, trs⟩ ⟨setDst (killLocs w killed ts.loc) dst' v, w, trt⟩ where
  world := rfl
  now := next_now I.len
  len := by simp [Rho.next, I.len]
  hdr := ⟨w, next_now I.len, fun _ => rfl⟩
  res := by simp [Rho.next, I.res]
  src := by
    intro r t hr
    cases dst with
    | none => exact eval_mono (ρ.le_next w [v]) (I.src r t hr)
    | some d =>
      simp only [Sym.getS, putDst, Option.some.injEq, Std.HashMap.getD_insert] at hr
      simp only [setDst, setLoc]
      by_cases hd : d = r
      · subst hd; simp at hr; subst hr; simpa using next_res I.res
      · have : ¬ r = d := fun h => hd h.symm
        simp [hd] at hr; simp only [this, ite_false]
        exact eval_mono (ρ.le_next w [v]) (I.src r t (by simp [Sym.getS, hr]))
  tgt := by
    intro r t hr
    have old : (eraseAll y.t killed)[r]? = some t → t.eval (ρ.next w [v]) = some (killLocs w killed ts.loc r) := by
      intro h
      obtain ⟨h1, h2⟩ := eraseAll_get h
      simp only [killLocs, h2, ite_false]
      exact eval_mono (ρ.le_next w [v]) (I.tgt r t h1)
    cases dst' with
    | none => exact old hr
    | some d =>
      simp only [Sym.getT, putDst, Std.HashMap.getElem?_insert] at hr
      simp only [setDst, setLoc]
      by_cases hd : d = r
      · subst hd; simp at hr; subst hr; simpa using next_res I.res
      · have : ¬ r = d := fun h => hd h.symm
        simp [hd] at hr; simp only [this, ite_false]
        exact old hr
  facts := hfs
  tries := htr

/-- After `rt_try_enter`, which left the world w. -/
theorem Inv.entered (I : Inv cut y ρ ss ts) (w : E.World) (killed : List Nat)
    {tr : List (Int × Nat)} {trs trt : List (W × Nat)} (htr : TriesOk E cut tr trs trt) :
    Inv cut { y with t := eraseAll y.t killed, ew := y.ew + 1, eh := y.ew + 1, tries := tr }
      (ρ.next w []) ⟨ss.loc, w, trs⟩ ⟨killLocs w killed ts.loc, w, trt⟩ where
  world := rfl
  now := next_now I.len
  len := by simp [Rho.next, I.len]
  hdr := ⟨w, next_now I.len, fun _ => rfl⟩
  res := by simp [Rho.next, I.res]
  src := fun r t h => eval_mono (ρ.le_next w []) (I.src r t h)
  tgt := by
    intro r t h
    obtain ⟨h1, h2⟩ := eraseAll_get h
    simp only [killLocs, h2, ite_false]
    exact eval_mono (ρ.le_next w []) (I.tgt r t h1)
  facts := by
    intro u b h
    obtain ⟨x, h1, h2⟩ := I.facts u b h
    exact ⟨x, eval_mono (ρ.le_next w []) h1, h2⟩
  tries := htr

theorem Inv.facts_mono (I : Inv cut y ρ ss ts) (w : E.World) (l : List W) :
    ∀ u b, (u, b) ∈ y.facts → ∃ x, u.eval (ρ.next w l) = some x ∧ decide (x ≠ 0) = b := by
  intro u b h
  obtain ⟨x, h1, h2⟩ := I.facts u b h
  exact ⟨x, eval_mono (ρ.le_next w l) h1, h2⟩

/-- What one event of both leads to. -/
def Event (S T : Prog) (cut : Nat → Option (Nat × Nat)) (y : Sym) (o : Option Sym) (sop op : Op) (ss ts : State E) : Prop :=
  (∃ r, r ≠ .wrong ∧ stepOp S sop ss = .done r ∧ stepOp T op ts = .done r) ∨
  (∃ i j y' ρ' ss' ts', (j, y') ∈ y.thrown T.killed ∧ op.throws = true ∧ cut j = some (i, 0) ∧
    stepOp S sop ss = .catch_ i ss' ∧ stepOp T op ts = .catch_ j ts' ∧ Inv cut y' ρ' ss' ts') ∨
  (∃ y' ρ' ss' ts', o = some y' ∧ stepOp S sop ss = .go ss' ∧ stepOp T op ts = .go ts' ∧ Inv cut y' ρ' ss' ts')

theorem thrown_sound {S T : Prog} (hk : S.killed = []) (I : Inv cut y ρ ss ts) {v : W} {w : E.World} (hv : v ≠ 0) {o : Option Sym}
    {sop op : Op} (h1 : stepOp S sop ss = throw_ S v w ss) (h2 : stepOp T op ts = throw_ T v w ts) (ht : op.throws = true) :
    Event S T cut y o sop op ss ts := by
  have htr := I.tries
  unfold throw_ at h1 h2
  revert h1 h2
  generalize hs : ss.tries = ls at htr
  generalize ht' : ts.tries = lt at htr
  generalize hy : y.tries = ly at htr
  match ly, ls, lt, htr with
  | [], [], [], _ => intro h1 h2; exact .inl ⟨_, by simp, h1, h2⟩
  | (o', h) :: r, (a, hs') :: rs, (b, ht'') :: rt, ⟨_, _, hj, hc, hr⟩ =>
    subst hj
    intro h1 h2
    have hI : Inv cut { y with
        s := putDst y.s (some excLoc) (.res y.nr), t := putDst (eraseAll y.t T.killed) (some excLoc) (.res y.nr), ew := y.ew + 1, eh := y.ew + 1
        nr := y.nr + 1, facts := (.op2 (.cmp .eq) (.res y.nr) (.cst 0), false) :: y.facts, tries := r }
        (ρ.next w [v]) ⟨setDst ss.loc (some excLoc) v, w, rs⟩ ⟨setDst (killLocs w T.killed ts.loc) (some excLoc) v, w, rt⟩ := by
      refine I.called w v T.killed (some excLoc) (some excLoc) hr ?_
      intro u b hm
      simp only [List.mem_cons, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | hm
      · refine ⟨_, eval_op2.2 ⟨v, 0, next_res I.res, rfl, rfl⟩, ?_⟩
        simp only [Env.e2, b2w_ne, Cond.eval]; simp; exact hv
      · exact I.facts_mono w [v] u b hm
    refine .inr (.inl ⟨hs', ht'', _, _, _, _, ?_, ht, hc, ?_, h2, hI⟩)
    · simp only [Sym.thrown, hy, List.mem_singleton]; rfl
    · rw [h1, hk, kill_nil]; rfl

theorem leave_go (a : Int) : ∀ {ly : List (Int × Nat)} {ls lt : List (W × Nat)} {tr : List (Int × Nat)}, TriesOk E cut ly ls lt →
    Sym.leave.go a ly = some tr → ∃ trs trt, leave (E.symAddr frameSym + BitVec.ofInt 64 a) ls = some trs ∧
      leave (E.symAddr frameSym + BitVec.ofInt 64 a) lt = some trt ∧ TriesOk E cut tr trs trt := by
  intro ly
  induction ly with
  | nil => intro ls lt tr _ h; simp [Sym.leave.go] at h
  | cons x ly ih =>
    obtain ⟨o, h⟩ := x
    intro ls lt tr htr hg
    match ls, lt, htr with
    | (a', hs) :: rs, (b, ht) :: rt, ⟨h1, h2, _, _, hr⟩ =>
      subst h2 h1
      simp only [Sym.leave.go, sameOffset] at hg
      simp only [leave, BitVec.add_right_inj]
      by_cases he : BitVec.ofInt 64 a = BitVec.ofInt 64 o
      · simp only [he, BEq.rfl, ite_true, Option.some.injEq] at hg; subst hg
        exact ⟨rs, rt, by simp [he], by simp [he], hr⟩
      · simp only [beq_iff_eq, he, ite_false] at hg ⊢
        exact ih hr hg

theorem leave_sound (I : Inv cut y ρ ss ts) {f : Option String} {args : List Term} {tr : List (Int × Nat)}
    (h : y.leave f (args.mapM y.ofS) = some tr) : ∃ trs trt, triesAfter f (args.map ss.val) ss.tries = some trs ∧
      triesAfter f (args.map ss.val) ts.tries = some trt ∧ TriesOk E cut tr trs trt := by
  unfold Sym.leave at h
  unfold triesAfter
  split at h
  · rename_i hf
    simp only [hf, ite_true]
    split at h
    · rename_i s a ha
      split at h
      · rename_i hs; subst hs
        obtain ⟨t, r, rfl, ht, hr⟩ := mapM_cons' ha
        obtain rfl := mapM_nil' hr
        have := I.ofS ht
        simp only [Term.eval, Option.some.injEq] at this
        simp only [List.map_cons, List.map_nil, ← this]
        exact leave_go a I.tries h
      · simp at h
    · simp at h
  · rename_i hf
    simp only [Option.some.injEq] at h; subst h
    simp only [hf, ite_false]
    exact ⟨_, _, rfl, rfl, I.tries⟩

/-- After a store: the headers of lists and strings are as before. -/
theorem Inv.stored (I : Inv cut y ρ ss ts) (n : Nat) (a v : W) :
    Inv cut { y with ew := y.ew + 1 } (ρ.next (E.store ss.world n a v) [])
      { ss with world := E.store ss.world n a v } { ts with world := E.store ss.world n a v } where
  world := rfl
  now := next_now I.len
  len := by simp [Rho.next, I.len]
  hdr := by
    obtain ⟨w, h1, h2⟩ := I.hdr
    exact ⟨w, get_append _ h1, fun x => by rw [h2, E.hdr_store]⟩
  res := by simp [Rho.next, I.res]
  src := fun r t h => eval_mono (ρ.le_next _ _) (I.src r t h)
  tgt := fun r t h => eval_mono (ρ.le_next _ _) (I.tgt r t h)
  facts := I.facts_mono _ _
  tries := I.tries

theorem stops_sound (I : Inv cut y ρ ss ts) {f : Option String} {args : List Term} {pos : Pos} (h : y.stops f (args.mapM y.ofS) = true) :
    (E.call ss.world f (args.map ss.val) pos).returns = false := by
  unfold Sym.stops at h
  split at h
  · rename_i m k hm
    obtain ⟨a, b, rfl, hm, hk'⟩ := mapM2 hm
    refine E.at_miss ss.world (ss.val a) (ss.val b) pos ?_
    by_cases h0 : E.find ss.world (ss.val a) (ss.val b) = 0
    · exact h0
    · exact absurd ((I.found h (I.ofS hm) (I.ofS hk')).1 h0) (by decide)
  · exact E.noret_call _ ss.world (args.map ss.val) pos h
  · simp at h

theorem sameEvent_sound {S T : Prog} (hk : S.killed = []) (I : Inv cut y ρ ss ts) {sop op : Op} {o : Option Sym}
    (h : sameEvent T.killed y sop op = .ok o) : Event S T cut y o sop op ss ts := by
  unfold sameEvent at h
  split at h
  · -- store
    split at h
    · rename_i n a v n' a' v' hc
      obtain ⟨rfl, ha, ha', hv, hv'⟩ := hc
      simp only [Except.ok.injEq] at h; subst h
      refine .inr (.inr ⟨_, _, _, _, rfl, rfl, ?_, I.stored n (ss.val a) (ss.val v)⟩)
      simp only [stepOp, I.same ha ha', I.same hv hv', I.world]
    · simp at h
  · -- map_set against the store of a fused update
    split at h
    · rename_i m k v pos n' a' v' _ _ _ vm vk vv hm hk' hv
      split at h
      · rename_i hc
        obtain ⟨rfl, hf, ha', hv'⟩ := hc
        simp only [Except.ok.injEq] at h; subst h
        have hm := I.ofS hm; have hk' := I.ofS hk'; have hv := I.ofS hv
        have hf := (I.found hf hm hk').2 rfl
        obtain ⟨x, hx⟩ := E.set_hit ss.world (ss.val m) (ss.val k) (ss.val v) pos hf
        have h1 := I.ofT ha'; have h2 := I.ofT hv'
        simp only [Term.eval, I.now, hm, hk', Option.bind_some, Option.map_some, Option.some.injEq] at h1
        rw [hv] at h2; simp only [Option.some.injEq] at h2
        refine .inr (.inr ⟨_, _, _, _, rfl, ?_, ?_, I.stored 8 (ts.val a') (ts.val v')⟩)
        · rw [← h1, ← h2]; simp [stepOp, hx, triesAfter, hk, kill_nil, setDst]
        · simp only [stepOp, I.world]
      · simp at h
    · simp at h
  · -- guard
    rename_i c sym args pos c' sym' args' pos'
    split at h
    · rename_i v v' hv hv'
      generalize hnv : normCond v = nv at h
      obtain ⟨u, b⟩ := nv
      simp only at h
      split at h
      · rename_i hc
        obtain ⟨hn, rfl, rfl, ha, ha'⟩ := hc
        simp only [Except.ok.injEq] at h; subst h
        have e1 := I.ofS hv; have e2 := I.ofT hv'
        obtain ⟨x, h1, h2⟩ := normCond_eval v e1
        obtain ⟨x', h3, h4⟩ := normCond_eval v' e2
        rw [hn] at h3 h4
        rw [hnv] at h1 h2
        rw [h1] at h3; cases h3
        by_cases h0 : ss.val c = 0
        · have h0' : ts.val c' = 0 := by
            by_cases h0' : ts.val c' = 0
            · exact h0'
            · exact absurd h0 (h2.2 (h4.1 h0'))
          refine .inr (.inr ⟨_, ρ, ss, ts, rfl, by simp [stepOp, h0], by simp [stepOp, h0'], { I with facts := ?_ }⟩)
          intro u b hm
          simp only [List.mem_cons, Prod.mk.injEq] at hm
          rcases hm with ⟨rfl, rfl⟩ | hm
          · refine ⟨x, h1, ?_⟩
            have : ¬ decide (x ≠ 0) = b := fun h => (h2.2 h) h0
            exact (not_eq_bool _ _).1 this
          · exact I.facts u b hm
        · have h0' : ts.val c' ≠ 0 := h4.2 (h2.1 h0)
          have hs := I.sames ha ha'
          cases hr : E.call ss.world (some sym) (args.map ss.val) pos with
          | thrown v w =>
            refine thrown_sound hk I (E.thrown_ne _ _ _ _ _ _ hr) (w := w) ?_ ?_ rfl
            · simp only [stepOp, h0, ite_false, hr]
            · simp only [stepOp, h0', ite_false, hs, I.world, hr]
          | stop w =>
            exact .inl ⟨.stopped w, by simp, by simp only [stepOp, h0, ite_false, hr], by simp only [stepOp, h0', ite_false, hs, I.world, hr]⟩
          | ret v w =>
            exact .inl ⟨.trap w, by simp, by simp only [stepOp, h0, ite_false, hr], by simp only [stepOp, h0', ite_false, hs, I.world, hr]⟩
      · simp at h
    · simp at h
  · -- call
    rename_i f args dst pos f' args' dst' pos'
    split at h
    · rename_i hc
      obtain ⟨rfl, rfl, ha, ha'⟩ := hc
      have hs := I.sames ha ha'
      cases hr : E.call ss.world f (args.map ss.val) pos with
      | thrown v w =>
        refine thrown_sound hk I (E.thrown_ne _ _ _ _ _ _ hr) (w := w) ?_ ?_ rfl
        · simp [stepOp, hr]
        · simp [stepOp, hs, I.world, hr]
      | stop w => exact .inl ⟨.stopped w, by simp, by simp [stepOp, hr], by simp [stepOp, hs, I.world, hr]⟩
      | ret v w =>
        split at h
        · rename_i hstop
          have h' := stops_sound I hstop (pos := pos)
          rw [hr] at h'; simp [Outcome.returns] at h'
        · split at h
          · simp at h
          · rename_i tr hl
            simp only [Except.ok.injEq] at h; subst h
            obtain ⟨trs, trt, h1, h2, h3⟩ := leave_sound I hl
            refine .inr (.inr ⟨_, _, _, _, rfl, ?_, ?_, I.called w v T.killed dst dst' h3 (I.facts_mono w [v])⟩)
            · simp [stepOp, hr, h1, hk, kill_nil]
            · simp [stepOp, hs, I.world, hr, h2]
    · simp at h
  · simp at h

/-! ## The walk -/

/-- The programs come to the same end, which is no `wrong`, or to places that `es` names and that match; the source made a step on the way if it had not (`m`). -/
def Meet (S T : Prog) (cut : Nat → Option (Nat × Nat)) (es : List (Nat × Sym)) (m : Bool) (cs ct : Conf E) : Prop :=
  (∃ r, r ≠ .wrong ∧ Finishes S cs r ∧ Finishes T ct r) ∨
  (∃ j y i p ρ ss ts a b, (j, y) ∈ es ∧ cut j = some (i, p) ∧ Inv cut y ρ ss ts ∧
    Steps S a cs (S.blocks[i]!.ops.drop p, S.blocks[i]!.exit, ss) ∧ (m = true ∨ a ≥ 1) ∧ Steps T b ct (at_ T j ts) ∧ b ≥ 1)

theorem Meet.stepS {S T : Prog} {es m m' a} {cs cs' ct : Conf E} (h : Steps S a cs cs') (hm : m' = true → m = true ∨ a ≥ 1)
    (M : Meet S T cut es m' cs' ct) : Meet S T cut es m cs ct := by
  rcases M with ⟨r, h0, h1, h2⟩ | ⟨j, y, i, p, ρ, ss, ts, a', b, h1, h2, h3, h4, h5, h6, h7⟩
  · exact .inl ⟨r, h0, h.finishes h1, h2⟩
  · refine .inr ⟨j, y, i, p, ρ, ss, ts, a' + a, b, h1, h2, h3, h.trans h4, ?_, h6, h7⟩
    rcases h5 with h5 | h5
    · rcases hm h5 with h | h
      · exact .inl h
      · exact .inr (by omega)
    · exact .inr (by omega)

theorem Meet.stepT {S T : Prog} {es m a} {cs ct ct' : Conf E} (h : Steps T a ct ct') (M : Meet S T cut es m cs ct') : Meet S T cut es m cs ct := by
  rcases M with ⟨r, h0, h1, h2⟩ | ⟨j, y, i, p, ρ, ss, ts, a', b, h1, h2, h3, h4, h5, h6, h7⟩
  · exact .inl ⟨r, h0, h1, h.finishes h2⟩
  · exact .inr ⟨j, y, i, p, ρ, ss, ts, a', b + a, h1, h2, h3, h4, h5, h.trans h6, by omega⟩

theorem Meet.mono {S T : Prog} {es es' : List (Nat × Sym)} {m} {cs ct : Conf E} (h : ∀ x ∈ es, x ∈ es') (M : Meet S T cut es m cs ct) :
    Meet S T cut es' m cs ct := by
  rcases M with h1 | ⟨j, y, i, p, ρ, ss, ts, a', b, h1, h2⟩
  · exact .inl h1
  · exact .inr ⟨j, y, i, p, ρ, ss, ts, a', b, h _ h1, h2⟩

theorem both_ok {a b : Ends} {es : List (Nat × Sym)} (h : both a b = .ok es) : ∃ l l', a = .ok l ∧ b = .ok l' ∧ es = l ++ l' := by
  unfold both at h
  split at h
  · simp only [Except.ok.injEq] at h; exact ⟨_, _, rfl, rfl, h.symm⟩
  · simp at h
  · simp at h

theorem tGuard_sound {T : Prog} (I : Inv cut y ρ ss ts) {op : Op} {b : Bool} {ops : List Op} {x : Exit} (h : tGuard y op = some b) :
    if b then Steps T 0 (op :: ops, x, ts) ([op.failing], .trap, ts) else Steps T 1 (op :: ops, x, ts) (ops, x, ts) := by
  cases op with
  | guard c sym args pos =>
    simp only [tGuard] at h
    split at h
    · rename_i u k hu
      split at h
      · rename_i hk
        simp only [Option.some.injEq] at h; subst h
        have h0 : ts.val c = 0 := by
          by_cases h0 : ts.val c = 0
          · exact h0
          · have := (I.condT hu hk).1 h0; cases k <;> simp at this
        exact step_go (by simp [stepOp, h0])
      · split at h
        · rename_i hk
          simp only [Option.some.injEq] at h; subst h
          simp only [Bool.and_eq_true] at hk
          exact guard_fails ((I.condT hu hk.1).2 rfl) hk.2
        · simp at h
    · simp at h
  | _ => simp [tGuard] at h

/-- A condition of both programs in the same normal form. -/
theorem Inv.conds (I : Inv cut y ρ ss ts) {e e' u : Term} {b b' : Bool} (h : (y.ofT e).map normCond = some (u, b))
    (h' : (y.ofS e').map normCond = some (u, b')) : ss.val e' ≠ 0 ↔ ((ts.val e ≠ 0) ↔ b = b') := by
  obtain ⟨t, ht, hn⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨t', ht', hn'⟩ := Option.map_eq_some_iff.1 h'
  obtain ⟨v, h1, h2⟩ := normCond_eval t (I.ofT ht)
  obtain ⟨v', h3, h4⟩ := normCond_eval t' (I.ofS ht')
  rw [hn] at h1 h2; rw [hn'] at h3 h4
  rw [h1] at h3; cases h3
  rw [h2, h4]
  cases b <;> cases b' <;> cases decide (v ≠ 0) <;> simp

theorem walk_sound {S T : Prog} {stay : Nat × Nat → Bool} (hk : S.killed = []) : ∀ n {y : Sym} {ρ : Rho E} {ss ts : State E} {c : Src} {tops : List Op} {tx : Exit}
    {es : List (Nat × Sym)}, walk S T cut stay n y c tops tx = .ok es → Inv cut y ρ ss ts → c.Valid S →
    Meet S T cut es c.moved (c.ops, c.x, ss) (tops, tx, ts) := by
  intro n
  induction n with
  | zero => intro y ρ ss ts c tops tx es h; simp [walk] at h
  | succ n ih =>
    intro y ρ ss ts c tops tx es h I hv
    have al {y' : Sym} {c' : Src} {ops : List Op} {x : Exit} {es : List (Nat × Sym)} (ha : alone S y c = some (y', c'))
        (h : walk S T cut stay n y' c' ops x = .ok es) : Meet S T cut es c.moved (c.ops, c.x, ss) (ops, x, ts) := by
      obtain ⟨a, ss', h1, h2, h3, h4⟩ := alone_sound hk I hv ha
      exact (ih h h3 h4).stepS h1 (fun hm => .inr (h2 hm))
    have endS {op : Op} (hn : ∀ sym args pos, op ≠ .call (some sym) args none pos ∨ noret sym = false) {r : List Op} (ho : c.ops = op :: r) := next_valid hv ho hn
    cases tops with
    | cons op r =>
      by_cases hset : ∃ d e, op = .set d e
      · obtain ⟨d, e, rfl⟩ := hset
        rw [walk] at h
        refine Meet.stepT (step_go rfl) (ih h (I.setT (x := ts.val e) ?_) hv)
        intro t ht; exact I.ofT ht
      · rw [walk] at h
        rotate_left; · exact fun d e he => hset ⟨d, e, he⟩
        split at h
        · rename_i hg; exact (ih h I hv).stepT (by simpa using tGuard_sound I hg)
        · rename_i hg; exact (ih h I hv).stepT (by simpa using tGuard_sound I hg)
        · split at h
          · rename_i ha; exact al ha h
          · split at h
            · simp at h
            · rename_i sop sr ho
              split at h
              · simp at h
              · rename_i he
                simp only [Except.ok.injEq] at h; subst h
                rcases sameEvent_sound hk I he with ⟨r, h0, h1, h2⟩ | ⟨i, j, y', ρ', ss', ts', h1, h2, h3, h4, h5, h6⟩ | ⟨y', ρ', ss', ts', h1, _⟩
                · rw [ho]; exact .inl ⟨r, h0, step_done h1, step_done h2⟩
                · rw [ho]; exact .inr ⟨j, y', i, 0, ρ', ss', ts', 1, 1, h1, h3, h6, step_catch h4, .inr (Nat.le_refl _), step_catch h5, Nat.le_refl _⟩
                · simp at h1
              · rename_i ys he
                obtain ⟨l, l', hl, hw, rfl⟩ := both_ok h
                simp only [Except.ok.injEq] at hl
                rcases sameEvent_sound hk I he with ⟨r, h0, h1, h2⟩ | ⟨i, j, y', ρ', ss', ts', h1, h2, h3, h4, h5, h6⟩ | ⟨y', ρ', ss', ts', h1, h2, h3, h4⟩
                · rw [ho]; exact .inl ⟨r, h0, step_done h1, step_done h2⟩
                · rw [h2] at hl; simp only [ite_true] at hl; subst hl
                  rw [ho]; exact .inr ⟨j, y', i, 0, ρ', ss', ts', 1, 1, List.mem_append_left _ h1, h3, h6, step_catch h4, .inr (Nat.le_refl _), step_catch h5, Nat.le_refl _⟩
                · simp only [Option.some.injEq] at h1; subst h1
                  refine Meet.mono (es := l') (fun x hx => List.mem_append_right _ hx) ((Meet.stepS (step_go (ops := sr) (x := c.x) h2) (fun _ => .inr (Nat.le_refl _)) (m' := true) ?_).stepT (step_go h3)) |> (by rw [ho]; exact ·)
                  refine ih hw h4 (endS ?_ ho)
                  intro sym args pos
                  by_cases hn : noret sym = true
                  · left; intro hs; subst hs
                    have := E.noret_call sym ss.world (args.map ss.val) pos hn
                    simp only [stepOp] at h2
                    split at h2
                    · simp only [throw_] at h2; split at h2 <;> simp at h2
                    · simp at h2
                    · rename_i hr; simp [hr, Outcome.returns] at this
                  · right; simpa using hn
    | nil =>
      cases tx with
      | jmp j =>
        rw [walk] at h
        split at h
        · exact (ih h I hv).stepT step_jmp
        · rename_i q hq
          split at h
          · rename_i hm
            simp only [Except.ok.injEq] at h; subst h
            rcases hv with ⟨h1, h2⟩ | ⟨h1, _⟩
            · refine .inr ⟨_, y, c.i, c.p, ρ, ss, ts, 0, 1, List.mem_singleton.2 rfl, by rw [hq, hm.2], I, ?_, .inl hm.1, step_jmp, Nat.le_refl _⟩
              rw [h1, h2]; exact Steps.refl _
            · rw [hm.1] at h1; simp at h1
          · split at h
            · rename_i ha; exact al ha h
            · simp at h
      | br e t f =>
        -- the target takes one way
        have way {y' c' ss' j es} (hv' : c'.Valid S) (I' : Inv cut y' ρ ss' ts) (hj : (if ts.val e ≠ 0 then t else f) = j)
            (h : walk S T cut stay n y' c' [] (.jmp j) = .ok es) : Meet S T cut es c'.moved (c'.ops, c'.x, ss') ([], .br e t f, ts) := by
          refine (ih h I' hv').stepT (a := 0) ?_
          intro k
          cases k with
          | zero => rfl
          | succ k =>
            have := step_br (P := T) (e := e) (t := t) (f := f) (s := ts) k
            rw [hj] at this
            exact this.trans (step_jmp k).symm
        rw [walk] at h
        split at h
        · simp at h
        · rename_i u b hu
          dsimp only at h
          -- only the target branches
          have alone_ {es} (h : both (walk S T cut stay n { y with facts := (u, b) :: y.facts } c [] (.jmp t))
              (walk S T cut stay n { y with facts := (u, !b) :: y.facts } c [] (.jmp f)) = .ok es) : Meet S T cut es c.moved (c.ops, c.x, ss) ([], .br e t f, ts) := by
            obtain ⟨tt, htt, hn⟩ := Option.map_eq_some_iff.1 hu
            obtain ⟨v, h1, h2⟩ := normCond_eval tt (I.ofT htt)
            rw [hn] at h1 h2
            obtain ⟨l, l', hl, hl', rfl⟩ := both_ok h
            have fact (k : Bool) (hk : decide (v ≠ 0) = k) : Inv cut { y with facts := (u, k) :: y.facts } ρ ss ts := by
              refine { I with facts := ?_ }
              intro u' b' hm
              simp only [List.mem_cons, Prod.mk.injEq] at hm
              rcases hm with ⟨rfl, rfl⟩ | hm
              · exact ⟨v, h1, hk⟩
              · exact I.facts u' b' hm
            by_cases ht : ts.val e ≠ 0
            · exact (way hv (fact b (h2.1 ht)) (by rw [ite_eq_left ht]) hl).mono (fun x hx => List.mem_append_left _ hx)
            · refine (way hv (fact (!b) ((not_eq_bool _ _).1 (fun h => ht (h2.2 h)))) (by rw [ite_eq_right ht]) hl').mono (fun x hx => List.mem_append_right _ hx)
          split at h
          · rename_i hk'; exact way hv I (by rw [ite_eq_left ((I.condT hu hk').2 rfl)]) h
          · split at h
            · rename_i hk'
              refine way hv I (by rw [ite_eq_right]; intro hc; have := (I.condT hu hk').1 hc; cases b <;> simp at this) h
            · split at h
              · exact alone_ h
              · split at h
                · rename_i ha; exact al ha h
                · split at h
                  · rename_i e' t' f' ho hx
                    split at h
                    · simp at h
                    · rename_i u' b' hu'
                      split at h
                      · rename_i hu2; subst hu2
                        have hc := I.conds hu hu'
                        obtain ⟨l, l', hl, hl', rfl⟩ := both_ok h
                        rw [ho, hx]
                        by_cases ht : ts.val e ≠ 0
                        · refine Meet.mono (fun x hx => List.mem_append_left _ hx) (Meet.stepS step_br (fun _ => .inr (Nat.le_refl _)) (m' := true) ?_)
                          have : (if ss.val e' ≠ 0 then t' else f') = (if b = b' then t' else f') := by
                            by_cases hb : b = b' <;> simp_all
                          rw [this]
                          exact way (at_valid S _) I (by rw [ite_eq_left ht]) hl
                        · refine Meet.mono (fun x hx => List.mem_append_right _ hx) (Meet.stepS step_br (fun _ => .inr (Nat.le_refl _)) (m' := true) ?_)
                          have : (if ss.val e' ≠ 0 then t' else f') = (if b = b' then f' else t') := by
                            by_cases hb : b = b' <;> simp_all
                          rw [this]
                          exact way (at_valid S _) I (by rw [ite_eq_right ht]) hl'
                      · exact alone_ h
                  · exact alone_ h
      | ret vs =>
        rw [walk.eq_def] at h
        dsimp only at h
        split at h
        · rename_i ha; exact al ha h
        · split at h
          · rename_i vs' _ ho hx he
            cases he
            split at h
            · simp at h
            · rename_i ht
              split at h
              · rename_i hc
                have htr := I.tries
                have hy : y.tries = [] := by simpa using ht
                rw [hy] at htr
                have hs : ss.tries = [] ∧ ts.tries = [] := by
                  revert htr; cases ss.tries <;> cases ts.tries <;> simp [TriesOk]
                refine .inl ⟨.ret (vs'.map ss.val) ss.world, by simp, ⟨1, fun k => ?_⟩, ⟨1, fun k => ?_⟩⟩
                · simp [ho, hx, run, hs.1]
                · simp [run, hs.2, I.sames (hc.2 ▸ hc.1) hc.2, I.world]
              · simp at h
          · simp_all
          · simp_all
          · simp at h
      | trap =>
        rw [walk.eq_def] at h
        dsimp only at h
        split at h
        · rename_i ha; exact al ha h
        · split at h
          · simp_all
          · rename_i ho hx _
            exact .inl ⟨.trap ss.world, by simp, ⟨1, fun k => by simp [ho, hx, run]⟩, ⟨1, fun k => by simp [run, I.world]⟩⟩
          · simp_all
          · simp at h
      | enter a pos t h' =>
        rw [walk.eq_def] at h
        dsimp only at h
        split at h
        · rename_i ha; exact al ha h
        · split at h
          · simp_all
          · simp_all
          · rename_i a' pos' t' hh _ _ _ _ ho hx he
            cases he
            split at h
            · rename_i s o hs
              split at h
              · rename_i hc
                obtain ⟨rfl, ha', rfl, hcut, _⟩ := hc
                have e1 := I.ofT hs; have e2 := I.ofS ha'
                simp only [Term.eval, Option.some.injEq] at e1 e2
                rw [ho, hx]
                cases hr : E.call ss.world (some "rt_try_enter") [ss.val a'] pos' with
                | thrown v w =>
                  exact .inl ⟨.thrown v w, by simp, ⟨1, fun k => by simp [run, hr]⟩, ⟨1, fun k => by simp [run, I.world, ← e1, e2, hr]⟩⟩
                | stop w =>
                  exact .inl ⟨.stopped w, by simp, ⟨1, fun k => by simp [run, hr]⟩, ⟨1, fun k => by simp [run, I.world, ← e1, e2, hr]⟩⟩
                | ret v w =>
                  have I' := I.entered w T.killed (tr := (o, h') :: y.tries) (trs := (ss.val a', hh) :: ss.tries)
                    (trt := (ts.val a, h') :: ts.tries) ⟨e2.symm, by rw [← e1, e2], rfl, hcut, I.tries⟩
                  have M : Meet S T cut es true (at_ S t' ⟨ss.loc, w, (ss.val a', hh) :: ss.tries⟩)
                      ([], .jmp t, ⟨killLocs w T.killed ts.loc, w, (ts.val a, h') :: ts.tries⟩) := ih h I' (at_valid S t')
                  refine Meet.stepS (a := 1) ?_ (fun _ => .inr (Nat.le_refl _)) (M.stepT (a := 0) ?_)
                  · intro k; simp [run, hr, hk, kill_nil, at_]
                  · intro k
                    cases k with
                    | zero => rfl
                    | succ k => simp [run, I.world, ← e1, e2, hr]
              · simp at h
            · simp at h
          · simp at h

/-! ## From one cut point to the next, and so to the end -/

/-- What a cut point claims is so in these states. -/
structure Cut.True (cut : Nat → Option (Nat × Nat)) (c : Cut) (ss ts : State E) : Prop where
  world : ts.world = ss.world
  facts : ∀ r t, (r, t) ∈ c.facts → ss.loc r = ss.val t
  rel : ∀ l t, (l, t) ∈ c.rel → ts.loc l = ss.val t
  catches : c.catches = true → ss.loc excLoc ≠ 0
  tries : TriesOk E cut c.tries ss.tries ts.tries

theorem Cut.True.start {c : Cut} (h : c.True cut ss ts) : Inv cut c.start ⟨ss.loc, [], [ss.world]⟩ ss ts := by
  let ρ : Rho E := ⟨ss.loc, [], [ss.world]⟩
  -- first what is known of the source, then the locations of the target
  have hs : ∀ (r : Nat) (t : Term), (c.facts.foldl (fun (m : HashMap Nat Term) (r, t) =>
      match subst (fun r => some (.reg r)) 0 0 t with | some t => m.insert r t | none => m) {})[r]? = some t → t.eval ρ = some (ss.loc r) := by
    refine foldl_inv (fun (m : HashMap Nat Term) => ∀ (r : Nat) (t : Term), m[r]? = some t → t.eval ρ = some (ss.loc r)) ?_ (by simp)
    intro m (r', t') hm hP r t
    dsimp only
    split
    · rename_i u hu
      rw [Std.HashMap.getElem?_insert]
      split
      · rename_i he
        simp only [beq_iff_eq] at he; subst he
        intro h'; simp only [Option.some.injEq] at h'; subst h'
        rw [h.facts _ _ hm]
        exact subst_eval (loc := ss.loc) (w := ss.world) (wh := ss.world) (by intro r t h; simp at h; subst h; rfl) rfl rfl (fun _ => rfl) hu
      · exact hP r t
    · exact hP r t
  let y0 : Sym := { s := c.facts.foldl (fun (m : HashMap Nat Term) (r, t) =>
      match subst (fun r => some (.reg r)) 0 0 t with | some t => m.insert r t | none => m) {}, tries := c.tries
                    facts := if c.catches then [(.op2 (.cmp .eq) (.reg excLoc) (.cst 0), false)] else [] }
  have I0 : Inv cut y0 ρ ss ts :=
    { world := h.world, now := rfl, len := rfl, hdr := ⟨_, rfl, fun _ => rfl⟩, res := rfl
      src := by
        intro r t hr
        simp only [Sym.getS, Option.some.injEq] at hr
        rw [Std.HashMap.getD_eq_getD_getElem?] at hr
        cases hm : y0.s[r]? with
        | none => rw [hm] at hr; subst hr; rfl
        | some t' => rw [hm] at hr; subst hr; exact hs r t' hm
      tgt := by intro l t hl; simp [y0, Sym.getT] at hl
      facts := by
        intro u b hm
        simp only [y0] at hm
        split at hm
        · rename_i hc
          simp only [List.mem_singleton, Prod.mk.injEq] at hm
          obtain ⟨rfl, rfl⟩ := hm
          refine ⟨_, eval_op2.2 ⟨ss.loc excLoc, 0, rfl, rfl, rfl⟩, ?_⟩
          simp only [Env.e2, b2w_ne, Cond.eval]; simp; exact h.catches hc
        · simp at hm
      tries := h.tries }
  refine { I0 with tgt := ?_ }
  show ∀ (l : Nat) (t : Term), (c.rel.foldl (fun (m : HashMap Nat Term) (l, t) =>
      match y0.ofS t with | some v => m.insert l v | none => m) {})[l]? = some t → t.eval ρ = some (ts.loc l)
  refine foldl_inv (fun (m : HashMap Nat Term) => ∀ (l : Nat) (t : Term), m[l]? = some t → t.eval ρ = some (ts.loc l)) ?_ (by simp)
  intro m (l', t') hm hP l t
  dsimp only
  split
  · rename_i u hu
    rw [Std.HashMap.getElem?_insert]
    split
    · rename_i he
      simp only [beq_iff_eq] at he; subst he
      intro h'; simp only [Option.some.injEq] at h'; subst h'
      rw [h.rel _ _ hm]
      exact I0.ofS hu
    · exact hP l t
  · exact hP l t

theorem Cut.holds_true {c : Cut} (h : c.holds y = true) (I : Inv cut y ρ ss ts) : c.True cut ss ts := by
  simp only [Cut.holds, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine { world := I.world, tries := h1 ▸ I.tries, facts := ?_, rel := ?_, catches := ?_ }
  · intro r t hm
    have h := h3 _ hm
    have e := I.ofS (h.trans rfl)
    have e' := I.src r _ rfl
    rw [e] at e'; exact (Option.some.inj e').symm
  · intro l t hm
    obtain ⟨h, h'⟩ := h4 _ hm
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 h
    have e := I.ofS hu
    rcases h' with h' | h'
    · have e' := I.tgt l u (h' ▸ hu)
      rw [e] at e'; exact (Option.some.inj e').symm
    · rw [hu] at h'
      have e' := I.tgt l _ h'.symm
      rw [I.reduce e] at e'; exact (Option.some.inj e').symm
  · intro hc
    rcases h2 with h2 | h2
    · rw [hc] at h2; simp at h2
    · simp only [Sym.getS, Option.any_some] at h2
      have e := I.src excLoc _ rfl
      have := I.knows h2 (eval_op2.2 ⟨_, 0, e, rfl, rfl⟩)
      simp only [Env.e2, b2w_ne, Cond.eval] at this
      simpa using this

theorem run_mono {P : Prog} : ∀ {n : Nat} {ops : List Op} {x : Exit} {s : State E} {r : Result E}, run P n ops x s = some r →
    ∀ k, run P (n + k) ops x s = some r := by
  intro n
  induction n with
  | zero => intro ops x s r h; simp [run] at h
  | succ n ih =>
    intro ops x s r h k
    rw [Nat.add_right_comm]
    cases ops with
    | cons op ops =>
      simp only [run] at h ⊢
      split at h <;> simp_all
    | nil =>
      cases x with
      | jmp t => simp only [run] at h ⊢; exact ih h k
      | br c t e => simp only [run] at h ⊢; split at h <;> simp_all
      | ret vs => simpa [run] using h
      | trap => simpa [run] using h
      | enter a pos t h' => simp only [run] at h ⊢; split at h <;> simp_all

/-- The program ends with r. -/
def EndsWith (P : Prog) (c : Conf E) (r : Result E) : Prop := ∃ n, run P n c.1 c.2.1 c.2.2 = some r

theorem run_det {P : Prog} {c : Conf E} {n m : Nat} {r r' : Result E} (h : run P n c.1 c.2.1 c.2.2 = some r)
    (h' : run P m c.1 c.2.1 c.2.2 = some r') : r = r' := by
  have h1 := run_mono h m; have h2 := run_mono h' n
  rw [Nat.add_comm] at h2; rw [h1] at h2; exact Option.some.inj h2

/-- A run that ends does so behind any place it comes through. -/
theorem Steps.rest {P : Prog} {a n : Nat} {c c' : Conf E} {r : Result E} (h : Steps P a c c') (hr : run P n c.1 c.2.1 c.2.2 = some r) (ha : a ≥ 1) :
    ∃ k, k < n ∧ run P k c'.1 c'.2.1 c'.2.2 = some r := by
  by_cases hn : n < a
  · have h1 := run_mono hr (a - n)
    rw [show n + (a - n) = 0 + a by omega, h 0] at h1
    simp [run] at h1
  · refine ⟨n - a, by omega, ?_⟩
    rw [← h (n - a), Nat.sub_add_cancel (by omega)]; exact hr

/-- The source at the place of a cut point. -/
def Cut.conf (S : Prog) (c : Cut) (s : State E) : Conf E := (S.blocks[c.at_.1]!.ops.drop c.at_.2, S.blocks[c.at_.1]!.exit, s)

/-- Every cut point was checked. -/
def Checked (S T : Prog) (cs : Cuts) (stay : Nat × Nat → Bool) : Prop :=
  S.killed = [] ∧ ∀ j c, cs[j]? = some (some c) → ∃ u, checkCut S T cs stay j c = .ok u

theorem checkCut_meet {S T : Prog} {cs : Cuts} {stay : Nat × Nat → Bool} (hk : S.killed = []) {j : Nat} {c : Cut} {u : Unit} (h : checkCut S T cs stay j c = .ok u)
    (ht : c.True cs.pos ss ts) :
    (∃ r, r ≠ .wrong ∧ Finishes S (c.conf S ss) r ∧ Finishes T (at_ T j ts) r) ∨
    (∃ j' c' ss' ts' a b, cs[j']? = some (some c') ∧ c'.True cs.pos ss' ts' ∧ a ≥ 1 ∧ b ≥ 1 ∧
      Steps S a (c.conf S ss) (c'.conf S ss') ∧ Steps T b (at_ T j ts) (at_ T j' ts')) := by
  unfold checkCut at h
  simp only [bind, Except.bind] at h
  split at h
  · simp at h
  · rename_i es hw
    split at h
    · rename_i hes
      rcases walk_sound hk fuel hw ht.start (.inl ⟨rfl, rfl⟩) with hf | ⟨j', y, i, p, ρ, ss', ts', a, b, h1, h2, h3, h4, h5, h6, h7⟩
      · exact .inl hf
      · have hh := List.all_eq_true.1 hes _ h1
        simp only at hh
        split at hh
        · rename_i c' hc'
          have : c'.at_ = (i, p) := by
            simp only [Cuts.pos, hc', Option.some.injEq] at h2; exact h2
          refine .inr ⟨j', c', ss', ts', a, b, hc', Cut.holds_true hh h3, ?_, h7, ?_, h6⟩
          · rcases h5 with h5 | h5
            · simp [Cut.src] at h5
            · exact h5
          · unfold Cut.conf; rw [this]; exact h4
        · simp at hh
    · simp [throw, throwThe, MonadExceptOf.throw] at h

/-- **The checker is right.** If every cut point was checked, then from states in which the claims of one of them hold the source ends
with a result if and only if the target ends with it: the same values and the same world, the same error, the same crash. -/
theorem checked_sound {S T : Prog} {cs : Cuts} {stay : Nat × Nat → Bool} (h : Checked S T cs stay) {j : Nat} {c : Cut} (hc : cs[j]? = some (some c))
    (ht : c.True cs.pos ss ts) (r : Result E) : EndsWith S (c.conf S ss) r ↔ EndsWith T (at_ T j ts) r := by
  constructor
  · rintro ⟨n, hn⟩
    induction n using Nat.strongRecOn generalizing j c ss ts with
    | ind n ih =>
      obtain ⟨u, hu⟩ := h.2 j c hc
      rcases checkCut_meet h.1 hu ht with ⟨r', _, ⟨a, h1⟩, ⟨b, h2⟩⟩ | ⟨j', c', ss', ts', a, b, h1, h2, h3, h4, h5, h6⟩
      · obtain rfl := run_det hn (h1 0); exact ⟨_, h2 0⟩
      · obtain ⟨k, hk, hr⟩ := h5.rest hn h3
        obtain ⟨m, hm⟩ := ih k hk h1 h2 hr
        exact ⟨m + b, by rw [h6 m]; exact hm⟩
  · rintro ⟨n, hn⟩
    induction n using Nat.strongRecOn generalizing j c ss ts with
    | ind n ih =>
      obtain ⟨u, hu⟩ := h.2 j c hc
      rcases checkCut_meet h.1 hu ht with ⟨r', _, ⟨a, h1⟩, ⟨b, h2⟩⟩ | ⟨j', c', ss', ts', a, b, h1, h2, h3, h4, h5, h6⟩
      · obtain rfl := run_det hn (h2 0); exact ⟨_, h1 0⟩
      · obtain ⟨k, hk, hr⟩ := h6.rest hn h4
        obtain ⟨m, hm⟩ := ih k hk h1 h2 hr
        exact ⟨m + a, by rw [h5 m]; exact hm⟩

/-- It never ends `wrong`: no return inside a try, and no try is left that is not active. -/
theorem checked_ends {S T : Prog} {cs : Cuts} {stay : Nat × Nat → Bool} (h : Checked S T cs stay) {j : Nat} {c : Cut} (hc : cs[j]? = some (some c))
    (ht : c.True cs.pos ss ts) : ¬ EndsWith S (c.conf S ss) .wrong := by
  rintro ⟨n, hn⟩
  induction n using Nat.strongRecOn generalizing j c ss ts with
  | ind n ih =>
    obtain ⟨u, hu⟩ := h.2 j c hc
    rcases checkCut_meet h.1 hu ht with ⟨r', h0, ⟨a, h1⟩, _⟩ | ⟨j', c', ss', ts', a, b, h1, h2, h3, h4, h5, h6⟩
    · exact h0 (run_det hn (h1 0)).symm
    · obtain ⟨k, hk, hr⟩ := h5.rest hn h3
      exact ih k hk h1 h2 hr

end Zepto
