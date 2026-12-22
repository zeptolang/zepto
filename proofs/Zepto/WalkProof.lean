import Zepto.SimpProof
import Zepto.Walk
import Zepto.Statement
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
  touched : ∀ a ∈ y.touched, ∃ v, a.mapM (Term.eval ρ) = some v ∧ E.canRead ss.world v = true

variable {cut : Nat → Option (Nat × Nat)} {y : Sym} {ρ : Rho E} {ss ts : State E}

theorem Inv.ofS (I : Inv cut y ρ ss ts) {t t' : Term} (h : y.ofS t = some t') : t'.eval ρ = some (ss.val t) := by
  obtain ⟨w, hw, hh⟩ := I.hdr
  exact subst_eval I.src I.now hw hh h

theorem Inv.ofT (I : Inv cut y ρ ss ts) {t t' : Term} (h : y.ofT t = some t') : t'.eval ρ = some (ts.val t) := by
  obtain ⟨w, hw, hh⟩ := I.hdr
  unfold State.val; rw [I.world]
  exact subst_eval I.tgt I.now hw hh h

theorem mapM_val {f : Term → Option Term} {g : Term → W} (hf : ∀ t t', f t = some t' → t'.eval ρ = some (g t)) {a a' : Access Term}
    (h : a.mapM f = some a') : a'.mapM (Term.eval ρ) = some (a.map g) := by
  cases a with
  | bytes n a => simp only [Access.mapM, Option.map_eq_some_iff] at h; obtain ⟨t, h, rfl⟩ := h; simp only [Access.mapM, hf _ _ h]; rfl
  | header a => simp only [Access.mapM, Option.map_eq_some_iff] at h; obtain ⟨t, h, rfl⟩ := h; simp only [Access.mapM, hf _ _ h]; rfl
  | key m k =>
    simp only [Access.mapM, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
    obtain ⟨m', h, k', h', rfl⟩ := h; simp only [Access.mapM, hf _ _ h, hf _ _ h']; rfl

theorem Access.mapM_mono {f g : Term → Option W} (h : ∀ {t v}, f t = some v → g t = some v) {a : Access Term} {v : Access W} (ha : a.mapM f = some v) :
    a.mapM g = some v := by
  cases a with
  | bytes n a => simp only [Access.mapM, Option.map_eq_some_iff] at ha ⊢; obtain ⟨t, ha, rfl⟩ := ha; exact ⟨t, h ha, rfl⟩
  | header a => simp only [Access.mapM, Option.map_eq_some_iff] at ha ⊢; obtain ⟨t, ha, rfl⟩ := ha; exact ⟨t, h ha, rfl⟩
  | key m k =>
    simp only [Access.mapM, Option.map_eq_some_iff, Option.bind_eq_some_iff] at ha ⊢
    obtain ⟨m', h1, k', h2, rfl⟩ := ha; exact ⟨m', h h1, k', h h2, rfl⟩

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
      clear hm; revert hP this
      cases E.frel u v <;> cases k <;> revert r <;> revert m <;> decide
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
    rcases rel_self (E := E) u with h | h <;> rw [h] <;> revert m <;> decide
  · split
    · have := I.ways hb ha
      revert this
      generalize y.ways b a = m
      rw [E.frel_swap u v]
      cases E.frel u v <;> revert m <;> decide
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
    clear hv; revert h this
    generalize y.rel p q = r
    cases E.frel p' q' <;> cases b <;> revert r <;> revert m <;> decide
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
  simp only [b2w_ne, BitVec.ssubOverflow, toInt_cases, ← BitVec.toNat_inj, minInt, show BitVec.toNat (1 : W) = 1 from rfl,
    show BitVec.toNat (0x8000000000000000 : W) = 9223372036854775808 from rfl, ← Bool.decide_or, Bool.decide_eq_true, decide_eq_decide]
  have := n'.isLt
  split <;> omega

theorem Inv.round (I : Inv cut y ρ ss ts) {r : FRel} {o : Op2} {a t : Term} {x : W} (ho : ∀ x y, E.e2 o x y = E.f2 o x y) (ha : a.eval ρ = some x)
    (h : y.round r o a = some t) : t.eval ρ = some (E.round r o x) := by
  have hn : (Term.op1 .cvtt a).eval ρ = some (E.f1 .cvtt x) := eval_op1.2 ⟨x, ha, rfl⟩
  have hw : (Term.op1 .itof (.op1 .cvtt a)).eval ρ = some (E.f1 .itof (E.f1 .cvtt x)) := eval_op1.2 ⟨_, hn, rfl⟩
  have hs : (mkOp2 .shl (mkOp2 .shr a (.cst 63)) (.cst 63)).eval ρ = some (x &&& minInt) := by
    have e : E.e2 .shl (E.e2 .shr x 63) 63 = x &&& minInt := by exact BitVec.shiftLeft_ushiftRight.trans (by rfl)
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
        have : q ≠ r := by rintro rfl; revert hm h0; cases q <;> revert m <;> decide
        rw [mkOp2_eval hs hw, ite_eq_right this]; rfl
      · split at h
        · rename_i h0; cases h
          have : q = r := by
            clear hw hs hn ha
            cases q <;> cases r <;> first | rfl | (exfalso; revert m; decide)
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
      generalize E.frel a' b' = q at hm ⊢; cases q <;> first | rfl | (exfalso; revert m; decide)
    · split
      · rw [mkOp2_eval ha hb]; simp only [Env.e2]; congr 1
        generalize E.frel a' b' = q at hm ⊢; cases q <;> first | rfl | (exfalso; revert m; decide)
      · split
        · rw [mkOp2_eval ha hb]; simp only [Env.e2]; congr 1
          generalize E.frel a' b' = q at hm ⊢; cases q <;> first | rfl | (exfalso; revert m; decide)
        · exact h
  · rename_i a b
    obtain ⟨a', b', ha, hb, rfl⟩ := eval_op2.1 h
    have hm := I.rel ha hb
    dsimp only
    generalize y.rel a b = m at hm ⊢
    split
    · rw [mk3_eval (mkRel_eval 4 ha hb) ha hb]; simp only [Env.e2, Env.e3, b2w_ne]; congr 1
      generalize E.frel a' b' = q at hm ⊢; cases q <;> first | rfl | (exfalso; revert m; decide)
    · split
      · rw [mkOp2_eval ha hb]; simp only [Env.e2]; congr 1
        generalize E.frel a' b' = q at hm ⊢; cases q <;> first | rfl | (exfalso; revert m; decide)
      · split
        · rw [mkOp2_eval ha hb]; simp only [Env.e2]; congr 1
          generalize E.frel a' b' = q at hm ⊢; cases q <;> first | rfl | (exfalso; revert m; decide)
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
        · generalize E.frel a' 0 = q at hm ⊢; cases q <;> first | rfl | (exfalso; revert m; decide)
        · split
          · refine eval_op1.2 ⟨_, hn, ?_⟩
            generalize E.frel a' 0 = q at hm ⊢; cases q <;> first | (exfalso; revert m; decide) | rfl
          · split
            · rw [hn]
              generalize E.frel a' 0 = q at hm ⊢; cases q <;> first | rfl | (exfalso; revert m; decide)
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

theorem kill_nil (s : State E) (w : E.World) : s.kill w [] = s.loc := by funext x; simp [State.kill]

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

/-- A key that was found: the map can be read there, and its slot. -/
theorem Inv.slot (I : Inv cut y ρ ss ts) {m k : Term} {a b : W} (hm : m.eval ρ = some a) (hk : k.eval ρ = some b)
    (hr : E.canRead ss.world (.key a b) = true) :
    (∀ t ∈ Access.key m k :: y.touched, ∃ v, t.mapM (Term.eval ρ) = some v ∧ E.canRead ss.world v = true) ∧
    (E.find ss.world a b ≠ 0 → ∀ t ∈ Access.bytes 8 (Term.find y.ew m k) :: .key m k :: y.touched,
      ∃ v, t.mapM (Term.eval ρ) = some v ∧ E.canRead ss.world v = true) := by
  have h1 : ∀ t ∈ Access.key m k :: y.touched, ∃ v, t.mapM (Term.eval ρ) = some v ∧ E.canRead ss.world v = true := by
    intro t h
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, by simp only [Access.mapM, hm, hk]; rfl, hr⟩
    · exact I.touched t h
  refine ⟨h1, fun hf t h => ?_⟩
  rcases List.mem_cons.1 h with rfl | h
  · exact ⟨_, by simp only [Access.mapM, Term.eval, I.now, hm, hk, Option.bind_some, Option.map_some], (E.find_slot _ _ _ hr hf).1⟩
  · exact h1 t h

/-! ## Steps of a program -/

/-- From c the program is in c' after a steps. -/
def Steps (P : Prog) (a : Nat) (c c' : Conf E) : Prop := ∀ k, run P (k + a) c = run P k c'

/-- From c the program ends with r. -/
def Finishes (P : Prog) (c : Conf E) (r : Result E) : Prop := ∃ a, ∀ k, run P (k + a) c = some r

theorem Steps.trans {P : Prog} {a b : Nat} {c c' c'' : Conf E} (h : Steps P a c c') (h' : Steps P b c' c'') : Steps P (b + a) c c'' := by
  intro k; rw [← Nat.add_assoc, h, h']

theorem Steps.finishes {P : Prog} {a : Nat} {c c' : Conf E} {r : Result E} (h : Steps P a c c') (h' : Finishes P c' r) : Finishes P c r := by
  obtain ⟨b, hb⟩ := h'
  exact ⟨b + a, fun k => by rw [← Nat.add_assoc, h, hb]⟩

theorem Steps.refl {P : Prog} (c : Conf E) : Steps P 0 c c := fun _ => rfl

theorem step_ok {P : Prog} {c c' : Conf E} (h : step P c = .ok c') : Steps P 1 c c' := by intro k; simp [run, h]

theorem step_end {P : Prog} {c : Conf E} {r : Result E} (h : step P c = .error r) : Finishes P c r := ⟨1, by intro k; simp [run, h]⟩

theorem step_same {P : Prog} {c c' : Conf E} (h : step P c = step P c') : Steps P 0 c c' := by intro k; cases k <;> simp [run, h]

theorem step_act {P : Prog} {c : Conf E} (h : c.2.2.fine (nextReads c.1 c.2.1) = true) : step P c = act P c := by simp [step, h]

theorem step_fault {P : Prog} {c : Conf E} (h : ¬ c.2.2.fine (nextReads c.1 c.2.1) = true) : step P c = .error .fault := by simp [step, h]

theorem fine_append (s : State E) (l l' : List (Access Term)) : s.fine (l ++ l') = (s.fine l && s.fine l') := List.all_append

theorem mapReads_noret {sym : String} (h : noret sym = true) (args : List Term) : mapReads (some sym) args = [] := by
  simp only [noret, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | rfl <;> rfl

/-- A guard that fails is the call of a function that does not return. -/
theorem guard_fails {P : Prog} {c : Term} {sym : String} {args : List Term} {pos : Site} {ops : List Op} {x : Exit} {s : State E}
    (h : s.val c ≠ 0) (hn : noret sym = true) (hf : s.fine (Op.guard c sym args pos).reads = true) :
    step P (.guard c sym args pos :: ops, x, s) = step P ([.call (some sym) args none pos []], .trap, s) ∧
      s.fine (Op.call (some sym) args none pos []).reads = true := by
  have hf' : s.fine (Op.call (some sym) args none pos []).reads = true := by
    simp only [Op.reads, mapReads_noret hn, List.nil_append, fine_append, Bool.and_eq_true] at hf ⊢; exact hf.2
  refine ⟨?_, hf'⟩
  rw [step_act hf, step_act hf']
  have := E.noret_call sym s.world (args.map s.val) pos (s.finds P []) hn
  simp only [act, h, ite_false]
  revert this
  cases E.call s.world (some sym) (args.map s.val) pos (s.finds P []) <;> simp [Outcome.returns]

theorem guard_goes {P : Prog} {c : Term} {sym : String} {args : List Term} {pos : Site} {ops : List Op} {x : Exit} {s : State E} {c' : Conf E} {i : Nat}
    (h : s.val c ≠ 0) (hn : noret sym = true) (hf : s.fine (Op.call (some sym) args none pos []).reads = true)
    (hs : step P ([.call (some sym) args none pos []], .trap, s) = .ok c') :
    goes P i (.guard c sym args pos :: ops, x, s) = goes P i ([.call (some sym) args none pos []], .trap, s) := by
  have hr := E.noret_call sym s.world (args.map s.val) pos (s.finds P []) hn
  rw [step_act hf] at hs
  simp only [goes, h, ite_false, act] at hs ⊢
  revert hr hs
  cases E.call s.world (some sym) (args.map s.val) pos (s.finds P []) <;> simp [Outcome.returns]

/-! ## The source goes on alone -/

/-- `map_find` and `fma` are what `Op.pure` makes of them. -/
theorem step_pure {S : Prog} (hk : S.killed = []) (op : Op) (r : List Op) (x : Exit) (s : State E) :
    step S (op.pure :: r, x, s) = step S (op :: r, x, s) ∧ s.fine op.pure.reads = s.fine op.reads := by
  unfold Op.pure
  split
  · rename_i m k d pos seen
    split
    · rename_i hp
      have hr : s.fine (Op.set d (.find 0 m k)).reads = s.fine (Op.call (some "map_find") [m, k] (some d) pos seen).reads := by
        simp [Op.reads, mapReads, Term.reads]
      refine ⟨?_, hr⟩
      by_cases h : s.fine (Op.call (some "map_find") [m, k] (some d) pos seen).reads = true
      · rw [step_act (by exact hr.trans h), step_act (by exact h)]
        have hc : E.canRead s.world (.key (s.val m) (s.val k)) = true := (List.all_eq_true.1 h) (.key m k) (by simp [Op.reads, mapReads])
        have he := E.find_call _ _ _ _ (s.finds S seen) hp hc
        simp only [act, List.map_cons, List.map_nil, he]
        simp [triesAfter, hk, kill_nil, setDst, State.val, Term.val] <;> rfl
      · rw [step_fault (by exact fun h' => h (hr.symm.trans h')), step_fault (by exact h)]
    · exact ⟨rfl, rfl⟩
  · split
    · rename_i hp
      refine ⟨?_, by simp [Op.reads, mapReads, Term.reads]⟩
      simp [step, nextReads, Op.reads, mapReads, Term.reads, act, E.fma_call _ _ _ _ _ _ hp, triesAfter, hk, kill_nil, setDst, State.val, Term.val, Env.e3]
    · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

theorem pure_guard {op : Op} {c : Term} {sym : String} {args : List Term} {pos : Site} (h : op.pure = .guard c sym args pos) : op = .guard c sym args pos := by
  unfold Op.pure at h; split at h
  · split at h <;> simp at h
  · split at h <;> simp at h
  · exact h

theorem pure_none (f : Option String) (args : List Term) (pos : Site) (seen : List Nat) : (Op.call f args none pos seen).pure = .call f args none pos seen := by
  unfold Op.pure; split <;> simp_all

theorem Inv.touch (I : Inv cut y ρ ss ts) {l : List (Access Term)} (h : ss.fine l = true) :
    ∀ a ∈ y.touch l, ∃ v, a.mapM (Term.eval ρ) = some v ∧ E.canRead ss.world v = true := by
  intro a hm
  simp only [Sym.touch, List.mem_append, List.mem_filterMap] at hm
  rcases hm with ⟨a', hl, he⟩ | hm
  · exact ⟨_, mapM_val (fun _ _ => I.ofS) he, (List.all_eq_true.1 h) _ hl⟩
  · exact I.touched a hm

/-- A call of the source that gives v and leaves the world as it is. -/
theorem call_pure {S : Prog} (hk : S.killed = []) {f : String} {args : List Term} {r : Nat} {pos : Site} {seen : List Nat} {v : W} {o : List Op}
    {x : Exit} (hs : ss.fine (Op.call (some f) args (some r) pos seen).reads = true) (hf : f ≠ "rt_try_leave")
    (h : E.call ss.world (some f) (args.map ss.val) pos (ss.finds S seen) = .ret v ss.world) :
    step S (.call (some f) args (some r) pos seen :: o, x, ss) = .ok (o, x, { ss with loc := setLoc ss.loc r v }) := by
  rw [step_act hs]
  simp [act, h, triesAfter, hf, hk, kill_nil, setDst]

theorem sMove_go {S : Prog} (hk : S.killed = []) (I : Inv cut y ρ ss ts) {op : Op} {y' : Sym} (hs : ss.fine op.reads = true) (h : sMove y op = .go y') :
    ∃ ss', (∀ r x, step S (op :: r, x, ss) = .ok (r, x, ss')) ∧ Inv cut y' ρ ss' ts := by
  cases op with
  | set d e =>
    simp only [sMove] at h
    split at h
    · rename_i v hv; simp only [SMove.go.injEq] at h; subst h
      exact ⟨_, fun r x => step_act hs, { I.setS (I.ofS hv) with touched := I.touch hs }⟩
    · simp at h
  | any d => simp [sMove] at h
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
        exact ⟨ss, fun r x => by rw [step_act hs]; simp [act, h0], I⟩
      · split at h <;> simp at h
    · simp at h
  | call f args dst pos seen =>
    cases dst with
    | none => simp [sMove] at h
    | some r =>
      simp only [sMove] at h
      split at h
      · rename_i m k d ha
        obtain ⟨a, b, c, rfl, hm, hk', hd⟩ := mapM3 ha
        have hm := I.ofS hm; have hk' := I.ofS hk'; have hd := I.ofS hd
        have hr : E.canRead ss.world (.key (ss.val a) (ss.val b)) = true := (List.all_eq_true.1 hs) (.key a b) (by simp [Op.reads, mapReads])
        split at h
        · simp at h
        rename_i hw
        have hw : pos.words 3 = true := by simpa using hw
        split at h
        · rename_i hf; simp only [SMove.go.injEq] at h; subst h
          have hf := (I.found hf hm hk').2 rfl
          refine ⟨_, fun _ _ => call_pure hk hs (by decide) (E.getOr_hit _ _ _ _ _ _ hw hr hf), { I.setS ?_ with touched := (I.slot hm hk' hr).2 hf }⟩
          simp [Term.eval, I.now, hm, hk']
        · split at h
          · rename_i hf; simp only [SMove.go.injEq] at h; subst h
            have hf : E.find ss.world (ss.val a) (ss.val b) = 0 := by
              by_cases h0 : E.find ss.world (ss.val a) (ss.val b) = 0
              · exact h0
              · exact absurd ((I.found hf hm hk').1 h0) (by decide)
            exact ⟨_, fun _ _ => call_pure hk hs (by decide) (E.getOr_miss _ _ _ _ _ _ hw hr hf), { I.setS hd with touched := (I.slot hm hk' hr).1 }⟩
          · simp at h
      · rename_i m k ha
        obtain ⟨a, b, rfl, hm, hk'⟩ := mapM2 ha
        have hm := I.ofS hm; have hk' := I.ofS hk'
        have hr : E.canRead ss.world (.key (ss.val a) (ss.val b)) = true := (List.all_eq_true.1 hs) (.key a b) (by simp [Op.reads, mapReads])
        split at h
        · rename_i hf; simp only [SMove.go.injEq] at h; subst h
          simp only [Bool.and_eq_true] at hf
          obtain ⟨hw, hf⟩ := hf
          have hf := (I.found hf hm hk').2 rfl
          refine ⟨_, fun _ _ => call_pure hk hs (by decide) (E.at_hit _ _ _ _ _ hw hr hf), { I.setS ?_ with touched := (I.slot hm hk' hr).2 hf }⟩
          simp [Term.eval, I.now, hm, hk']
        · simp at h
      · simp at h

theorem sMove_fails (I : Inv cut y ρ ss ts) {op : Op} {sym : String} {args : List Term} {pos : Site} (h : sMove y op = .fails sym args pos) :
    ∃ c, op = .guard c sym args pos ∧ ss.val c ≠ 0 ∧ noret sym = true := by
  cases op with
  | set d e => simp only [sMove] at h; split at h <;> simp at h
  | any d => simp [sMove] at h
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
  | call f args dst pos seen =>
    cases dst with
    | none => simp [sMove] at h
    | some r =>
      simp only [sMove] at h
      split at h <;> (repeat' split at h) <;> simp at h

/-- What is true of the pair besides the claims. -/
structure Pair.Ok (w : Pair) (c0 : Conf E) : Prop where
  killed : w.S.killed = []
  heads : ∀ h, w.heads = some h → headsOk w.S h = true ∧ HeadersOk w.S c0

/-- c stands in the program, and the run came there; or c stands nowhere, before a call that does not return. -/
def Src.Valid (S : Prog) (c0 : Conf E) (c : Src) (ss : State E) : Prop :=
  (c.ops = S.blocks[c.i]!.ops.drop c.p ∧ c.x = S.blocks[c.i]!.exit ∧ Reach S c0 c.i (c.ops, c.x, ss)) ∨
  (c.moved = false ∧ c.x = .trap ∧ ∃ sym args pos, noret sym = true ∧ c.ops = [.call (some sym) args none pos []] ∧
    ss.fine (Op.call (some sym) args none pos []).reads = true ∧ ∀ c', step S (c.ops, c.x, ss) = .ok c' → Reach S c0 (goes S c.i (c.ops, c.x, ss)) c')

/-- Where the source goes from there, the run comes. -/
theorem Src.Valid.step {S : Prog} {c0 c' : Conf E} {c : Src} (h : c.Valid S c0 ss) (hs : step S (c.ops, c.x, ss) = .ok c') :
    Reach S c0 (goes S c.i (c.ops, c.x, ss)) c' := by
  rcases h with ⟨_, _, h⟩ | ⟨_, _, _, _, _, _, _, _, h⟩
  · exact h.step hs
  · exact h _ hs

variable {w : Pair} {c0 : Conf E} {c : Src}

theorem at_valid {S : Prog} {i : Nat} (h : Reach S c0 i (at_ S i ss)) : (Src.at_ S i).Valid S c0 ss := .inl ⟨rfl, rfl, h⟩

/-- An operation behind which the program goes on in the text: the block stays the same. -/
theorem goes_on {S : Prog} {ss' : State E} {op : Op} (h : ∀ r x, step S (op :: r, x, ss) = .ok (r, x, ss')) (i : Nat) (r : List Op) (x : Exit) :
    goes S i (op :: r, x, ss) = i := by
  have no {v w} (hs : ∀ r x, step S (op :: r, x, ss) = throw_ S v w ss) : False := by
    unfold throw_ at hs
    split at hs
    · have := (h [] .trap).symm.trans (hs [] .trap); simp at this
    · rename_i a j _ _
      have := (h (op :: S.blocks[j]!.ops) .trap).symm.trans (hs _ _)
      simp only [at_, Except.ok.injEq, Prod.mk.injEq] at this
      have := congrArg List.length this.1; simp at this
  have hf : ss.fine op.reads = true := by
    by_cases hf : ss.fine op.reads = true
    · exact hf
    · have := (h [] .trap).symm.trans (step_fault (by exact hf)); simp at this
  cases op with
  | guard c sym args pos =>
    simp only [goes]
    split
    · rfl
    · rename_i h0
      exfalso
      cases hr : E.call ss.world (some sym) (args.map ss.val) pos (ss.finds S []) with
      | thrown v w => exact no (v := v) (w := w) fun r x => by rw [step_act (by exact hf)]; simp only [act, h0, ite_false, hr]
      | _ => have := (h [] .trap).symm.trans (step_act (by exact hf)); simp only [act, h0, ite_false, hr] at this; cases this
  | call f args dst pos seen =>
    simp only [goes]
    split
    · rename_i v w hr; exact (no (v := v) (w := w) fun r x => by rw [step_act (by exact hf)]; simp only [act, hr]).elim
    · rfl
  | _ => rfl

theorem next_valid {S : Prog} {ss' : State E} {op : Op} {r : List Op} (h : c.Valid S c0 ss) (ho : c.ops = op :: r)
    (hs : ∀ r x, step S (op :: r, x, ss) = .ok (r, x, ss'))
    (hn : ∀ sym args pos seen, op ≠ .call (some sym) args none pos seen ∨ noret sym = false) : (⟨true, c.i, c.p + 1, r, c.x⟩ : Src).Valid S c0 ss' := by
  have hr := h.step (by rw [ho]; exact hs _ _)
  rw [ho, goes_on hs] at hr
  rcases h with ⟨h1, h2, h3⟩ | ⟨_, _, sym, args, pos, h3, h4, _⟩
  · left
    refine ⟨?_, h2, hr⟩
    show r = _
    rw [← List.drop_drop, ← h1, ho]; rfl
  · rw [ho] at h4
    simp only [List.cons.injEq] at h4
    rcases hn sym args pos [] with h | h
    · exact absurd h4.1 h
    · simp [h] at h3

/-- Where the source still may read a header there is one. -/
theorem Src.Valid.header {S : Prog} (h : c.Valid S c0 ss) (H : HeadersOk S c0) {b : Term} (ha : Ahead S b { S.blocks[c.i]! with exit := c.x } c.ops) :
    E.canRead ss.world (.header (ss.val b)) = true := by
  rcases h with ⟨ho, hx, h⟩ | ⟨_, hx, sym, args, pos, _, ho, hf, _⟩
  · rw [hx] at ha
    exact H b _ _ h ha
  · rw [ho, hx] at ha
    cases ha with
    | here h => exact (List.all_eq_true.1 hf) _ h
    | over _ h => cases h with | into _ h _ _ => simp [Exit.ahead] at h

/-- What stands behind the operation at the address a stands before it at the address `op.back a`. -/
theorem back_ahead {S : Prog} {op : Op} {a a' : Term} {b : Block} {r : List Op} (h : op.back a = some a') (ha : Ahead S a b r) : Ahead S a' b (op :: r) := by
  unfold Op.back at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; exact .copy ha
  · split at h
    · simp at h
    · rename_i hn
      simp only [Option.some.injEq] at h; subst h
      exact .over (fun r hr he => hn (List.any_eq_true.2 ⟨r, hr, by simp [he]⟩)) ha

/-- What `from_` finds from a place on, if it is right for the blocks with smaller numbers. -/
theorem from_ahead {S : Prog} {hs : Heads} {b : Block} : ∀ {ops : List Op} {a : Term} {n : Nat}, (a, n) ∈ hs.from_ b ops →
    (∀ m < n, ∀ (t : Nat) (a : Term), (a, m) ∈ hs[t]?.getD [] → Ahead S a S.blocks[t]! S.blocks[t]!.ops) → Ahead S a b ops := by
  intro ops
  induction ops with
  | nil =>
    intro a n h H
    simp only [Heads.from_, List.mem_filter, List.mem_flatMap] at h
    obtain ⟨⟨t, ht, h⟩, hp⟩ := h
    split at h
    · rename_i hah
      simp only [List.mem_map, Prod.mk.injEq, Prod.exists] at h
      obtain ⟨a', m, hb, rfl, rfl⟩ := h
      refine .into ht (List.contains_iff_mem.1 hah) (fun r hr hu => ?_) (H m (Nat.lt_succ_self m) t _ hb)
      simp only [Exit.passes, Bool.not_eq_true', List.any_eq_false, List.contains_iff_mem] at hp
      exact hp r hr hu
    · simp at h
  | cons op r ih =>
    intro a n h H
    simp only [Heads.from_, List.mem_append, List.mem_filterMap, Prod.exists] at h
    rcases h with ⟨b, hb, h⟩ | ⟨b, m, hb, h⟩
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, _⟩ := h
        exact .here hb
      · simp at h
    · obtain ⟨c, hc, h⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact back_ahead hc (ih hb H)

/-- `headsOk` accepts only what is there: by the numbers no way through the blocks comes back to where it was. -/
theorem headsOk_sound {S : Prog} {hs : Heads} (h : headsOk S hs = true) : ∀ (n i : Nat) (a : Term), (a, n) ∈ hs[i]?.getD [] →
    Ahead S a S.blocks[i]! S.blocks[i]!.ops := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro i a hm
    have hi : i < hs.size := by
      rcases Nat.lt_or_ge i hs.size with h | h
      · exact h
      · rw [Array.getElem?_eq_none h] at hm; simp at hm
    simp only [headsOk, List.all_eq_true, List.mem_range, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨b, m⟩, hb, rfl, hle⟩ := h i hi _ hm
    exact from_ahead hb fun k hk t b hb => ih k (Nat.lt_of_lt_of_le hk hle) t b hb

/-- What the target may read can be read, if the source can go on. -/
theorem mayRead_sound (H : w.Ok c0) (I : Inv cut y ρ ss ts) (hv : c.Valid w.S c0 ss) (hf : ss.fine (nextReads c.ops c.x) = true)
    {l : List (Access Term)} (h : w.mayRead y c l = true) : ts.fine l = true := by
  refine List.all_eq_true.2 fun a hm => ?_
  have h := (List.all_eq_true.1 h) _ hm
  dsimp only at h
  split at h
  · simp at h
  · rename_i a' ha
    have ea := mapM_val (fun _ _ => I.ofT) ha
    rw [I.world]
    simp only [Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true, beq_iff_eq] at h
    rcases h with (h | ⟨b, hb, he⟩) | h
    · obtain ⟨v, h1, h2⟩ := I.touched _ h
      rw [ea] at h1; cases h1; exact h2
    · have e := mapM_val (fun _ _ => I.ofS) he
      rw [ea] at e; rw [Option.some.inj e]; exact (List.all_eq_true.1 hf) _ hb
    · split at h
      · rename_i t
        cases a with
        | header a =>
          simp only [Access.mapM, Option.map_eq_some_iff, Access.header.injEq] at ha
          obtain ⟨t', ha, rfl⟩ := ha
          have ea := I.ofT ha
          cases hw : w.heads with
          | none => simp [hw] at h
          | some hs =>
            rw [hw] at h
            simp only [Option.any_some, List.any_eq_true, beq_iff_eq, Prod.exists] at h
            obtain ⟨b, n, hb, he⟩ := h
            have hA := from_ahead (S := w.S) hb fun m _ t b hb => headsOk_sound (H.heads hs hw).1 m t b hb
            have := hv.header (H.heads hs hw).2 hA
            have e := I.ofS he
            rw [ea] at e; simp only [Access.map]; rw [Option.some.inj e]; exact this
        | bytes n a => simp [Access.mapM] at ha
        | key m k => simp [Access.mapM, Option.bind_eq_some_iff] at ha
      · simp at h

theorem alone_sound (H : w.Ok c0) (I : Inv cut y ρ ss ts) {c' : Src} {y' : Sym} (hv : c.Valid w.S c0 ss) (hf : ss.fine (nextReads c.ops c.x) = true)
    (h : alone w y c = some (y', c')) :
    ∃ a ss', Steps w.S a (c.ops, c.x, ss) (c'.ops, c'.x, ss') ∧ (c'.moved = true → a ≥ 1) ∧ Inv cut y' ρ ss' ts ∧ c'.Valid w.S c0 ss' := by
  obtain ⟨m, i, p, ops, x⟩ := c
  unfold alone at h
  split at h
  · rename_i op r ho
    simp only at ho; subst ho
    -- the operation, or what `Op.pure` makes of it
    obtain ⟨op', hop, hs, hf'⟩ : ∃ op', op' = (if w.pure then op.pure else op) ∧ (∀ r x, step w.S (op' :: r, x, ss) = step w.S (op :: r, x, ss)) ∧
        ss.fine op'.reads = true := by
      refine ⟨_, rfl, ?_, ?_⟩ <;> split
      · exact fun r x => (step_pure H.killed op r x ss).1
      · exact fun _ _ => rfl
      · rw [(step_pure H.killed op r x ss).2]; exact hf
      · exact hf
    rw [← hop] at h
    split at h
    · simp at h
    · rename_i y'' hm
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨ss', h1, h2⟩ := sMove_go H.killed I hf' hm
      have h1' (r x) : step w.S (op :: r, x, ss) = .ok (r, x, ss') := (hs r x).symm.trans (h1 r x)
      refine ⟨1, ss', step_ok (h1' r x), fun _ => Nat.le_refl _, h2, next_valid hv rfl h1' ?_⟩
      intro sym args pos seen
      left; intro he; subst he
      have : op' = .call (some sym) args none pos seen := by rw [hop, pure_none]; simp
      rw [this] at hm; simp [sMove] at hm
    · rename_i sym args pos hm
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨c, rfl, hc, hn⟩ := sMove_fails I hm
      obtain ⟨h1, h2⟩ := guard_fails (P := w.S) (ops := r) (x := x) hc hn hf'
      have h3 := (hs r x).symm.trans h1
      refine ⟨0, ss, step_same h3, by simp, I, .inr ⟨rfl, rfl, sym, args, pos, hn, rfl, h2, fun c' h => ?_⟩⟩
      have he : op = .guard c sym args pos := by
        revert hop; split
        · exact fun e => (pure_guard e.symm)
        · exact fun e => e.symm
      subst he
      have := hv.step (h3.trans h)
      rwa [show goes w.S i (Op.guard c sym args pos :: r, x, ss) = goes w.S i ([Op.call (some sym) args none pos []], .trap, ss) from
        guard_goes hc hn h2 (by exact h)] at this
  · rename_i ho
    simp only at ho; subst ho
    split at h
    · rename_i t hx
      simp only at hx; subst hx
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := step_act (P := w.S) (c := ([], .jmp t, ss)) hf
      exact ⟨1, ss, step_ok this, fun _ => Nat.le_refl _, I, at_valid (hv.step this)⟩
    · rename_i e t f hx
      simp only at hx; subst hx
      have hb : step w.S ([], .br e t f, ss) = .ok (at_ w.S (if ss.val e ≠ 0 then t else f) ss) := step_act (c := ([], .br e t f, ss)) hf
      split at h
      · rename_i u b hu
        split at h
        · rename_i hk; simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have h0 := (I.condS hu hk).2 rfl
          rw [ite_eq_left h0] at hb
          have := hv.step hb; simp only [goes, ite_eq_left h0] at this
          exact ⟨1, ss, step_ok hb, fun _ => Nat.le_refl _, I, at_valid this⟩
        · split at h
          · rename_i hk; simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have h0 : ¬ ss.val e ≠ 0 := fun h => by have := (I.condS hu hk).1 h; cases b <;> simp at this
            rw [ite_eq_right h0] at hb
            have := hv.step hb; simp only [goes, ite_eq_right h0] at this
            exact ⟨1, ss, step_ok hb, fun _ => Nat.le_refl _, I, at_valid this⟩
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
theorem Inv.called (I : Inv cut y ρ ss ts) (w : E.World) (v : W) (killed : List Nat) (dst dst' : Option Nat) (n n' : Nat) {fs : List (Term × Bool)}
    {tr : List (Int × Nat)} {trs trt : List (W × Nat)} (htr : TriesOk E cut tr trs trt)
    (hfs : ∀ u b, (u, b) ∈ fs → ∃ x, u.eval (ρ.next w [v]) = some x ∧ decide (x ≠ 0) = b) :
    Inv cut { y with s := putDst y.s dst (.res y.nr), t := putDst (eraseAll y.t killed) dst' (.res y.nr)
                     ew := y.ew + 1, eh := y.ew + 1, nr := y.nr + 1, facts := fs, tries := tr, touched := [] }
      (ρ.next w [v]) ⟨setDst ss.loc dst v, w, trs, n⟩ ⟨setDst (ts.kill w killed) dst' v, w, trt, n'⟩ where
  world := rfl
  now := next_now I.len
  len := by simp [Rho.next, I.len]
  hdr := ⟨w, next_now I.len, fun _ => rfl⟩
  res := by simp [Rho.next, I.res]
  touched := by simp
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
    have old : (eraseAll y.t killed)[r]? = some t → t.eval (ρ.next w [v]) = some (ts.kill w killed r) := by
      intro h
      obtain ⟨h1, h2⟩ := eraseAll_get h
      simp only [State.kill, h2, ite_false]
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
theorem Inv.entered (I : Inv cut y ρ ss ts) (w : E.World) (killed : List Nat) (n n' : Nat)
    {tr : List (Int × Nat)} {trs trt : List (W × Nat)} (htr : TriesOk E cut tr trs trt) :
    Inv cut { y with t := eraseAll y.t killed, ew := y.ew + 1, eh := y.ew + 1, tries := tr, touched := [] }
      (ρ.next w []) ⟨ss.loc, w, trs, n⟩ ⟨ts.kill w killed, w, trt, n'⟩ where
  world := rfl
  now := next_now I.len
  len := by simp [Rho.next, I.len]
  hdr := ⟨w, next_now I.len, fun _ => rfl⟩
  res := by simp [Rho.next, I.res]
  touched := by simp
  src := fun r t h => eval_mono (ρ.le_next w []) (I.src r t h)
  tgt := by
    intro r t h
    obtain ⟨h1, h2⟩ := eraseAll_get h
    simp only [State.kill, h2, ite_false]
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

/-- What one event of both leads to: the source reads or writes where nothing is; both end; both go to the block that catches; both go on. -/
def Event (S T : Prog) (cut : Nat → Option (Nat × Nat)) (y : Sym) (o : Option Sym) (sop op : Op) (ss ts : State E) : Prop :=
  (∀ r x, step S (sop :: r, x, ss) = .error .fault) ∨
  (∃ q, q ≠ .wrong ∧ (∀ r x, step S (sop :: r, x, ss) = .error q) ∧ ∀ r x, step T (op :: r, x, ts) = .error q) ∨
  (∃ i j y' ρ' ss' ts', (j, y') ∈ y.thrown T.killed ∧ op.throws = true ∧ cut j = some (i, 0) ∧
    (∀ r x, step S (sop :: r, x, ss) = .ok (at_ S i ss') ∧ ∀ k, goes S k (sop :: r, x, ss) = i) ∧ (∀ r x, step T (op :: r, x, ts) = .ok (at_ T j ts')) ∧ Inv cut y' ρ' ss' ts') ∨
  (∃ y' ρ' ss' ts', o = some y' ∧ (∀ sym args pos seen, sop ≠ .call (some sym) args none pos seen ∨ noret sym = false) ∧
    (∀ r x, step S (sop :: r, x, ss) = .ok (r, x, ss')) ∧ (∀ r x, step T (op :: r, x, ts) = .ok (r, x, ts')) ∧ Inv cut y' ρ' ss' ts')

theorem thrown_sound {S T : Prog} (hk : S.killed = []) (I : Inv cut y ρ ss ts) {v : W} {w : E.World} (hv : v ≠ 0) {o : Option Sym}
    {sop op : Op} (h1 : ∀ r x, step S (sop :: r, x, ss) = throw_ S v w ss) (h2 : ∀ r x, step T (op :: r, x, ts) = throw_ T v w ts)
    (hg : ∀ r x k, goes S k (sop :: r, x, ss) = (ss.tries.map (·.2)).headD k) (ht : op.throws = true) : Event S T cut y o sop op ss ts := by
  have htr := I.tries
  unfold throw_ at h1 h2
  revert h2 h1 hg
  generalize hs : ss.tries = ls at htr
  generalize ht' : ts.tries = lt at htr
  generalize hy : y.tries = ly at htr
  match ly, ls, lt, htr with
  | [], [], [], _ => intro h1 h2 _; exact .inr (.inl ⟨_, by simp, h1, h2⟩)
  | (o', h) :: r, (a, hs') :: rs, (b, ht'') :: rt, ⟨_, _, hj, hc, hr⟩ =>
    subst hj
    intro h1 h2 hg
    have hI : Inv cut { y with
        s := putDst y.s (some excLoc) (.res y.nr), t := putDst (eraseAll y.t T.killed) (some excLoc) (.res y.nr), ew := y.ew + 1, eh := y.ew + 1
        nr := y.nr + 1, facts := (.op2 (.cmp .eq) (.res y.nr) (.cst 0), false) :: y.facts, tries := r, touched := [] }
        (ρ.next w [v]) ⟨setDst ss.loc (some excLoc) v, w, rs, ss.clock + S.killed.length⟩
        ⟨setDst (ts.kill w T.killed) (some excLoc) v, w, rt, ts.clock + T.killed.length⟩ := by
      refine I.called w v T.killed (some excLoc) (some excLoc) _ _ hr ?_
      intro u b hm
      simp only [List.mem_cons, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | hm
      · refine ⟨_, eval_op2.2 ⟨v, 0, next_res I.res, rfl, rfl⟩, ?_⟩
        simp only [Env.e2, b2w_ne, Cond.eval]; simp; exact hv
      · exact I.facts_mono w [v] u b hm
    refine .inr (.inr (.inl ⟨hs', ht'', _, _, _, _, ?_, ht, hc, ?_, h2, hI⟩))
    · simp only [Sym.thrown, hy, List.mem_singleton]; rfl
    · intro r x; exact ⟨by rw [h1 r x, hk, kill_nil]; rfl, hg r x⟩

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
  touched := by
    intro t h
    obtain ⟨x, h1, h2⟩ := I.touched t h
    exact ⟨x, Access.mapM_mono (eval_mono (ρ.le_next _ _)) h1, by rw [E.read_store]; exact h2⟩

theorem stops_sound (I : Inv cut y ρ ss ts) {f : Option String} {args : List Term} {dst : Option Nat} {pos : Site} {seen : List Nat} (l : List W)
    (hr : ss.fine (Op.call f args dst pos seen).reads = true) (h : y.stops f (args.mapM y.ofS) pos = true) :
    (E.call ss.world f (args.map ss.val) pos l).returns = false := by
  unfold Sym.stops at h
  split at h
  · rename_i m k hm
    obtain ⟨a, b, rfl, hm, hk'⟩ := mapM2 hm
    simp only [Bool.and_eq_true] at h
    obtain ⟨hw, h⟩ := h
    refine E.at_miss ss.world (ss.val a) (ss.val b) pos l hw ((List.all_eq_true.1 hr) (.key a b) (by simp [Op.reads, mapReads])) ?_
    by_cases h0 : E.find ss.world (ss.val a) (ss.val b) = 0
    · exact h0
    · exact absurd ((I.found h (I.ofS hm) (I.ofS hk')).1 h0) (by decide)
  · exact E.noret_call _ ss.world (args.map ss.val) pos l h
  · simp at h

/-- The collector finds the same at both. -/
theorem Inv.finds {w : Pair} (I : Inv w.cut y ρ ss ts) {seen seen' : List Nat} (h : y.sameFinds w seen seen' = true) :
    ts.finds w.T seen' = ss.finds w.S seen := by
  have locs {l l' : List Nat} (h : y.sameLocs l l' = true) : l'.map ts.loc = l.map ss.loc := by
    simp only [Sym.sameLocs, beq_iff_eq] at h
    induction l generalizing l' with
    | nil => cases l' with | nil => rfl | cons a r => simp at h
    | cons a r ih => cases l' with
      | nil => simp at h
      | cons b r' =>
        simp only [List.map_cons, List.cons.injEq] at h
        have e := I.tgt b _ (h.1.symm.trans rfl)
        have e' := I.src a _ rfl
        rw [e] at e'
        simp only [List.map_cons, ih h.2, Option.some.inj e']
  simp only [Sym.sameFinds, Bool.and_eq_true] at h
  simp only [State.finds, List.map_append, locs h.1, List.append_cancel_left_eq]
  have ht := h.2; have htr := I.tries
  revert ht htr
  generalize y.tries = ly; generalize ss.tries = ls; generalize ts.tries = lt
  induction ly generalizing ls lt with
  | nil => intro _ htr; cases ls <;> cases lt <;> simp_all [TriesOk]
  | cons x ly ih =>
    obtain ⟨o, h⟩ := x
    intro ha htr
    match ls, lt, htr with
    | (a, hs) :: rs, (b, ht) :: rt, ⟨_, _, h3, h4, hr⟩ =>
      subst h3
      simp only [List.all_cons, h4, Option.all_some, Bool.and_eq_true] at ha
      simp only [List.flatMap_cons, List.map_append, locs ha.1, ih rs rt ha.2 hr]

/-- The same call, or one whose value the target does not take. -/
theorem same_call {w : E.World} {f : Option String} {args : List W} {pos pos' : Site} {d : Option Nat} (l : List W)
    (h : pos = pos' ∨ d = none ∧ { pos with dst := none } = pos') : match E.call w f args pos l with
      | .thrown v w' => E.call w f args pos' l = .thrown v w'
      | .stop w' => E.call w f args pos' l = .stop w'
      | .ret v w' => ∃ v', E.call w f args pos' l = .ret v' w' ∧ ∀ g : Nat → W, setDst g d v' = setDst g d v := by
  rcases h with rfl | ⟨rfl, rfl⟩
  · split <;> rename_i h <;> try exact h
    exact ⟨_, h, fun _ => rfl⟩
  · have h := E.call_drop w f args pos l
    split <;> rename_i h' <;> rw [h'] at h <;>
      cases h'' : E.call w f args { pos with dst := none } l <;> rw [h''] at h <;> simp_all [Outcome.dropped, setDst]

theorem sameEvent_sound {w : Pair} (hk : w.S.killed = []) (I : Inv w.cut y ρ ss ts) {sop op : Op} {o : Option Sym}
    (hfs : ss.fine sop.reads = true) (hft : ts.fine op.reads = true) (h : sameEvent w y sop op = .ok o) : Event w.S w.T w.cut y o sop op ss ts := by
  have aS (r : List Op) (x : Exit) := step_act (P := w.S) (c := (sop :: r, x, ss)) hfs
  have aT (r : List Op) (x : Exit) := step_act (P := w.T) (c := (op :: r, x, ts)) hft
  unfold sameEvent at h
  split at h
  · -- store
    split at h
    · rename_i n a v n' a' v' hc
      obtain ⟨rfl, ha, ha', hv, hv'⟩ := hc
      simp only [Except.ok.injEq] at h; subst h
      by_cases hw : E.canWrite ss.world n (ss.val a) = true
      · refine .inr (.inr (.inr ⟨_, _, _, _, rfl, by simp, fun r x => ?_, fun r x => ?_, I.stored n (ss.val a) (ss.val v)⟩))
        · rw [aS]; simp only [act, hw, ite_true]
        · rw [aT]; simp only [act, I.same ha ha', I.same hv hv', I.world, hw, ite_true]
      · exact .inl fun r x => by rw [aS]; simp only [act]; rw [ite_eq_right hw]
    · simp at h
  · -- map_set against the store of a fused update
    split at h
    · rename_i m k v pos seen n' a' v' _ _ _ vm vk vv hm hk' hv
      split at h
      · rename_i hc
        obtain ⟨rfl, hp, hf, ha', hv'⟩ := hc
        simp only [Except.ok.injEq] at h; subst h
        have hr : E.canRead ss.world (.key (ss.val m) (ss.val k)) = true := (List.all_eq_true.1 hfs) (.key m k) (by simp [Op.reads, mapReads])
        have hm := I.ofS hm; have hk' := I.ofS hk'; have hv := I.ofS hv
        have hf := (I.found hf hm hk').2 rfl
        obtain ⟨x, hx⟩ := E.set_hit ss.world (ss.val m) (ss.val k) (ss.val v) pos (ss.finds w.S seen) hp hr hf
        have hw := (E.find_slot _ _ _ hr hf).2
        have h1 := I.ofT ha'; have h2 := I.ofT hv'
        simp only [Term.eval, I.now, hm, hk', Option.bind_some, Option.map_some, Option.some.injEq] at h1
        rw [hv] at h2; simp only [Option.some.injEq] at h2
        rw [h1] at hw hx
        refine .inr (.inr (.inr ⟨_, _, _, _, rfl, ?_, fun r x => ?_, fun r x => ?_, I.stored 8 (ts.val a') (ts.val v')⟩))
        · intro sym args pos' seen'
          by_cases hs : sym = "map_set"
          · right; subst hs; rfl
          · left; intro he; injection he with he; injection he with he; exact hs he.symm
        · rw [aS]; rw [← h2]; simp [act, hx, triesAfter, hk, kill_nil, setDst]
        · rw [aT]; simp only [act, I.world, hw, ite_true]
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
      · simp at h
      rename_i hfi
      have hfi := I.finds (by simpa using hfi : y.sameFinds w [] [] = true)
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
          refine .inr (.inr (.inr ⟨_, ρ, ss, ts, rfl, by simp, fun r x => by rw [aS]; simp [act, h0], fun r x => by rw [aT]; simp [act, h0'],
            { I with facts := ?_ }⟩))
          intro u b hm
          simp only [List.mem_cons, Prod.mk.injEq] at hm
          rcases hm with ⟨rfl, rfl⟩ | hm
          · refine ⟨x, h1, ?_⟩
            have : ¬ decide (x ≠ 0) = b := fun h => (h2.2 h) h0
            exact (not_eq_bool _ _).1 this
          · exact I.facts u b hm
        · have h0' : ts.val c' ≠ 0 := h4.2 (h2.1 h0)
          have hs := I.sames ha ha'
          cases hr : E.call ss.world (some sym) (args.map ss.val) pos (ss.finds w.S []) with
          | thrown v wd =>
            refine thrown_sound hk I (E.thrown_ne _ _ _ _ _ _ _ hr) (w := wd) (fun r x => ?_) (fun r x => ?_) (fun r x k => ?_) rfl
            · rw [aS]; simp only [act, h0, ite_false, hr]
            · rw [aT]; simp only [act, h0', ite_false, hs, I.world, hfi, hr]
            · simp only [goes, h0, ite_false]
          | stop wd =>
            exact .inr (.inl ⟨.stopped wd, by simp, fun r x => by rw [aS]; simp only [act, h0, ite_false, hr],
              fun r x => by rw [aT]; simp only [act, h0', ite_false, hs, I.world, hfi, hr]⟩)
          | ret v wd =>
            exact .inr (.inl ⟨.trap wd, by simp, fun r x => by rw [aS]; simp only [act, h0, ite_false, hr],
              fun r x => by rw [aT]; simp only [act, h0', ite_false, hs, I.world, hfi, hr]⟩)
      · simp at h
    · simp at h
  · -- call
    rename_i f args dst pos seen f' args' dst' pos' seen'
    split at h
    · simp at h
    rename_i hfi
    have hfi := I.finds (by simpa using hfi : y.sameFinds w seen seen' = true)
    split at h
    · rename_i hc
      obtain ⟨rfl, hpos, ha, ha'⟩ := hc
      have hs := I.sames ha ha'
      have hsame := same_call (w := ss.world) (f := f) (args := args.map ss.val) (ss.finds w.S seen) hpos
      cases hr : E.call ss.world f (args.map ss.val) pos (ss.finds w.S seen) with
      | thrown v wd =>
        rw [hr] at hsame; dsimp only at hsame
        refine thrown_sound hk I (E.thrown_ne _ _ _ _ _ _ _ hr) (w := wd) (fun r x => ?_) (fun r x => ?_) (fun r x k => ?_) rfl
        · rw [aS]; simp [act, hr]
        · rw [aT]; simp [act, hs, I.world, hfi, hsame]
        · simp only [goes, hr]
      | stop wd =>
        rw [hr] at hsame; dsimp only at hsame
        exact .inr (.inl ⟨.stopped wd, by simp, fun r x => by rw [aS]; simp [act, hr], fun r x => by rw [aT]; simp [act, hs, I.world, hfi, hsame]⟩)
      | ret v wd =>
        rw [hr] at hsame; dsimp only at hsame
        obtain ⟨v', hr', hv'⟩ := hsame
        split at h
        · rename_i hstop
          have h' := stops_sound I (ss.finds w.S seen) hfs hstop
          rw [hr] at h'; simp [Outcome.returns] at h'
        · split at h
          · simp at h
          · rename_i tr hl
            simp only [Except.ok.injEq] at h; subst h
            obtain ⟨trs, trt, h1, h2, h3⟩ := leave_sound I hl
            refine .inr (.inr (.inr ⟨_, _, _, _, rfl, ?_, fun r x => ?_, fun r x => ?_,
              I.called wd v w.T.killed dst dst' (ss.clock + w.S.killed.length) (ts.clock + w.T.killed.length) h3 (I.facts_mono wd [v])⟩))
            · intro sym a p s
              by_cases hn : noret sym = true
              · left; intro he
                injection he with he; subst he
                have := E.noret_call sym ss.world (args.map ss.val) pos (ss.finds w.S seen) hn
                rw [hr] at this; simp [Outcome.returns] at this
              · right; simpa using hn
            · rw [aS]; simp only [act, hr, h1, hk, kill_nil]
            · rw [aT]; simp only [act, hs, I.world, hfi, hr', h2, hv']
    · simp at h
  · simp at h

/-! ## The walk -/

/-- The source reads or writes where nothing is; or the programs come to the same end, which is no `wrong`; or to places that `es` names and
that match, and the source made a step on the way if it had not (`m`). -/
def Meet (w : Pair) (c0 : Conf E) (es : List (Nat × Sym)) (m : Bool) (cs ct : Conf E) : Prop :=
  Finishes w.S cs .fault ∨ (∃ r, r ≠ .wrong ∧ Finishes w.S cs r ∧ Finishes w.T ct r) ∨
  (∃ j y i p ρ ss ts a b, (j, y) ∈ es ∧ w.cut j = some (i, p) ∧ Inv w.cut y ρ ss ts ∧
    Steps w.S a cs (w.S.blocks[i]!.ops.drop p, w.S.blocks[i]!.exit, ss) ∧ (m = true ∨ a ≥ 1) ∧ Steps w.T b ct (at_ w.T j ts) ∧ b ≥ 1 ∧
    Reach w.S c0 i (w.S.blocks[i]!.ops.drop p, w.S.blocks[i]!.exit, ss))

theorem Meet.stepS {es m m' a} {cs cs' ct : Conf E} (h : Steps w.S a cs cs') (hm : m' = true → m = true ∨ a ≥ 1)
    (M : Meet w c0 es m' cs' ct) : Meet w c0 es m cs ct := by
  rcases M with h0 | ⟨r, h0, h1, h2⟩ | ⟨j, y, i, p, ρ, ss, ts, a', b, h1, h2, h3, h4, h5, h6, h7, h8⟩
  · exact .inl (h.finishes h0)
  · exact .inr (.inl ⟨r, h0, h.finishes h1, h2⟩)
  · refine .inr (.inr ⟨j, y, i, p, ρ, ss, ts, a' + a, b, h1, h2, h3, h.trans h4, ?_, h6, h7, h8⟩)
    rcases h5 with h5 | h5
    · rcases hm h5 with h | h
      · exact .inl h
      · exact .inr (by omega)
    · exact .inr (by omega)

theorem Meet.stepT {es m a} {cs ct ct' : Conf E} (h : Steps w.T a ct ct') (M : Meet w c0 es m cs ct') : Meet w c0 es m cs ct := by
  rcases M with h0 | ⟨r, h0, h1, h2⟩ | ⟨j, y, i, p, ρ, ss, ts, a', b, h1, h2, h3, h4, h5, h6, h7, h8⟩
  · exact .inl h0
  · exact .inr (.inl ⟨r, h0, h1, h.finishes h2⟩)
  · exact .inr (.inr ⟨j, y, i, p, ρ, ss, ts, a', b + a, h1, h2, h3, h4, h5, h.trans h6, by omega, h8⟩)

theorem Meet.mono {es es' : List (Nat × Sym)} {m} {cs ct : Conf E} (h : ∀ x ∈ es, x ∈ es') (M : Meet w c0 es m cs ct) :
    Meet w c0 es' m cs ct := by
  rcases M with h1 | h1 | ⟨j, y, i, p, ρ, ss, ts, a', b, h1, h2⟩
  · exact .inl h1
  · exact .inr (.inl h1)
  · exact .inr (.inr ⟨j, y, i, p, ρ, ss, ts, a', b, h _ h1, h2⟩)

theorem both_ok {a b : Ends} {es : List (Nat × Sym)} (h : both a b = .ok es) : ∃ l l', a = .ok l ∧ b = .ok l' ∧ es = l ++ l' := by
  unfold both at h
  split at h
  · simp only [Except.ok.injEq] at h; exact ⟨_, _, rfl, rfl, h.symm⟩
  · simp at h
  · simp at h

theorem tGuard_sound {T : Prog} (I : Inv cut y ρ ss ts) {op : Op} {b : Bool} {ops : List Op} {x : Exit} (hf : ts.fine op.reads = true)
    (h : tGuard y op = some b) :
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
        exact step_ok (by rw [step_act hf]; simp [act, h0])
      · split at h
        · rename_i hk
          simp only [Option.some.injEq] at h; subst h
          simp only [Bool.and_eq_true] at hk
          exact step_same (guard_fails ((I.condT hu hk.1).2 rfl) hk.2 hf).1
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

/-- What `walk` promises, here of what goes on after a step. -/
def Sound (w : Pair) (c0 : Conf E) (go : Sym → Src → List Op → Exit → Ends) : Prop :=
  ∀ ⦃y : Sym⦄ ⦃ρ : Rho E⦄ ⦃ss ts : State E⦄ ⦃c : Src⦄ ⦃tops : List Op⦄ ⦃tx : Exit⦄ ⦃es : List (Nat × Sym)⦄, go y c tops tx = .ok es →
    Inv w.cut y ρ ss ts → c.Valid w.S c0 ss → Meet w c0 es c.moved (c.ops, c.x, ss) (tops, tx, ts)

variable {go : Sym → Src → List Op → Exit → Ends}

/-- The source goes on alone. -/
theorem alone_meet (H : w.Ok c0) (ih : Sound w c0 go) (I : Inv w.cut y ρ ss ts) (hv : c.Valid w.S c0 ss) {tops : List Op} {tx : Exit}
    {y' : Sym} {c' : Src} {es : List (Nat × Sym)} (ha : alone w y c = some (y', c')) (h : go y' c' tops tx = .ok es) :
    Meet w c0 es c.moved (c.ops, c.x, ss) (tops, tx, ts) := by
  by_cases hf : ss.fine (nextReads c.ops c.x) = true
  · obtain ⟨a, ss', h1, h2, h3, h4⟩ := alone_sound H I hv hf ha
    exact (ih h h3 h4).stepS h1 (fun hm => .inr (h2 hm))
  · exact .inl (step_end (step_fault hf))

/-- A try with another frame and another block that catches is not active. -/
theorem TriesOk.fresh {o : Int} {h h' : Nat} (hc : cut h = some (h', 0)) : ∀ {ly : List (Int × Nat)} {ls lt : List (W × Nat)}, TriesOk E cut ly ls lt →
    ly.all (fun (b, g) => !sameOffset o b && cut g != cut h) = true →
    ls.any (fun (b, g) => b == E.symAddr frameSym + BitVec.ofInt 64 o || g == h') = false ∧
    lt.any (fun (b, g) => b == E.symAddr frameSym + BitVec.ofInt 64 o || g == h) = false := by
  intro ly
  induction ly with
  | nil => intro ls lt h _; cases ls <;> cases lt <;> simp_all [TriesOk]
  | cons x ly ih =>
    obtain ⟨b, g⟩ := x
    intro ls lt htr ha
    match ls, lt, htr with
    | (a, hs) :: rs, (a', ht) :: rt, ⟨h1, h2, h3, h4, hr⟩ =>
      subst h2 h1 h3
      simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true', sameOffset, beq_eq_false_iff_ne, bne_iff_ne, ne_eq] at ha
      obtain ⟨⟨a1, a3⟩, a4⟩ := ha
      have a2 : ¬ ht = h := fun he => a3 (he ▸ rfl)
      obtain ⟨i1, i2⟩ := ih hr a4
      have a5 : ¬ hs = h' := by intro he; subst he; exact a3 (h4.trans hc.symm)
      have a1' : ¬ BitVec.ofInt 64 b = BitVec.ofInt 64 o := fun he => a1 he.symm
      constructor
      · simp only [List.any_cons, i1, Bool.or_false, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq, BitVec.add_right_inj]; exact ⟨a1', a5⟩
      · simp only [List.any_cons, i2, Bool.or_false, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq, BitVec.add_right_inj]; exact ⟨a1', a2⟩

/-- One operation of the target. -/
theorem op_sound (H : w.Ok c0) (ih : Sound w c0 go) (I : Inv w.cut y ρ ss ts) (hv : c.Valid w.S c0 ss) {op : Op} {r : List Op} {tx : Exit}
    {es : List (Nat × Sym)} (hft : ts.fine op.reads = true) (h : walkOne w go y c (op :: r) tx = .ok es) :
    Meet w c0 es c.moved (c.ops, c.x, ss) (op :: r, tx, ts) := by
  have aT := step_act (P := w.T) (c := (op :: r, tx, ts)) hft
  by_cases hset : ∃ d e, op = .set d e
  · obtain ⟨d, e, rfl⟩ := hset
    exact Meet.stepT (step_ok aT) (ih h (I.setT (x := ts.val e) fun t ht => I.ofT ht) hv)
  by_cases hany : ∃ d, op = .any d
  · obtain ⟨d, rfl⟩ := hany
    have I' := I.setT (d := d) (v := none) (x := E.junk ts.clock ts.world d) (by simp)
    exact Meet.stepT (step_ok aT) (ih (ts := { ts with loc := setLoc ts.loc d (E.junk ts.clock ts.world d), clock := ts.clock + 1 }) h { I' with } hv)
  rw [walkOne.eq_3] at h
  rotate_left; · exact fun d e he => hset ⟨d, e, he⟩
  · exact fun d he => hany ⟨d, he⟩
  split at h
  · rename_i hg; exact (ih h I hv).stepT (by simpa using tGuard_sound I hft hg)
  · rename_i hg; exact (ih h I hv).stepT (by simpa using tGuard_sound I hft hg)
  split at h
  · rename_i ha; exact alone_meet H ih I hv ha h
  split at h
  · simp at h
  rename_i sop sr ho
  by_cases hf : ss.fine sop.reads = true
  rotate_left
  · exact .inl (step_end (step_fault (by rw [ho]; exact hf)))
  split at h
  · simp at h
  · rename_i he
    simp only [Except.ok.injEq] at h; subst h
    rcases sameEvent_sound H.killed I hf hft he with h1 | ⟨q, h0, h1, h2⟩ | ⟨i, j, y', ρ', ss', ts', h1, _, h3, h4, h5, h6⟩ | ⟨y', ρ', ss', ts', h1, _⟩
    · rw [ho]; exact .inl (step_end (h1 _ _))
    · rw [ho]; exact .inr (.inl ⟨q, h0, step_end (h1 _ _), step_end (h2 _ _)⟩)
    · have hr := hv.step (by rw [ho]; exact (h4 _ _).1)
      rw [ho, (h4 _ _).2] at hr
      rw [ho]; exact .inr (.inr ⟨j, y', i, 0, ρ', ss', ts', 1, 1, h1, h3, h6, step_ok (h4 _ _).1, .inr (Nat.le_refl _), step_ok (h5 _ _), Nat.le_refl _, hr⟩)
    · simp at h1
  · rename_i ys he
    obtain ⟨l, l', hl, hw, rfl⟩ := both_ok h
    simp only [Except.ok.injEq] at hl
    rcases sameEvent_sound H.killed I hf hft he with h1 | ⟨q, h0, h1, h2⟩ | ⟨i, j, y', ρ', ss', ts', h1, h2, h3, h4, h5, h6⟩ | ⟨y', ρ', ss', ts', h1, hn, h2, h3, h4⟩
    · rw [ho]; exact .inl (step_end (h1 _ _))
    · rw [ho]; exact .inr (.inl ⟨q, h0, step_end (h1 _ _), step_end (h2 _ _)⟩)
    · have hr := hv.step (by rw [ho]; exact (h4 _ _).1)
      rw [ho, (h4 _ _).2] at hr
      rw [h2] at hl; simp only [ite_true] at hl; subst hl
      rw [ho]; exact .inr (.inr ⟨j, y', i, 0, ρ', ss', ts', 1, 1, List.mem_append_left _ h1, h3, h6, step_ok (h4 _ _).1, .inr (Nat.le_refl _), step_ok (h5 _ _), Nat.le_refl _, hr⟩)
    · simp only [Option.some.injEq] at h1; subst h1
      have M := ih hw h4 (next_valid hv ho h2 hn)
      have M' := (M.stepS (step_ok (h2 sr c.x)) (m := c.moved) (fun _ => .inr (Nat.le_refl _))).stepT (step_ok (h3 r tx))
      rw [ho]; exact M'.mono (fun x hx => List.mem_append_right _ hx)

/-- The end of a block of the target. -/
theorem exit_sound (H : w.Ok c0) (ih : Sound w c0 go) (I : Inv w.cut y ρ ss ts) (hv : c.Valid w.S c0 ss) {tx : Exit}
    {es : List (Nat × Sym)} (hft : ts.fine tx.reads = true) (h : walkOne w go y c [] tx = .ok es) :
    Meet w c0 es c.moved (c.ops, c.x, ss) ([], tx, ts) := by
  have aT := step_act (P := w.T) (c := ([], tx, ts)) hft
  have aJ (j : Nat) (ts : State E) : step w.T ([], .jmp j, ts) = .ok (at_ w.T j ts) := step_act (c := ([], .jmp j, ts)) rfl
  -- where the source ends its block too
  have aS (ho : c.ops = []) : step w.S (c.ops, c.x, ss) = .error .fault ∨ step w.S (c.ops, c.x, ss) = act w.S ([], c.x, ss) := by
    by_cases hf : ss.fine (nextReads c.ops c.x) = true
    · exact .inr (by rw [step_act hf, ho])
    · exact .inl (step_fault hf)
  cases tx with
  | nowhere =>
    rw [walkOne.eq_def] at h
    dsimp only at h
    split at h
    · rename_i ha; exact alone_meet H ih I hv ha h
    · split at h <;> simp_all
  | jmp j =>
    rw [walkOne] at h
    split at h
    · exact (ih h I hv).stepT (step_ok (aJ j ts))
    · rename_i q hq
      split at h
      · rename_i hm
        simp only [Except.ok.injEq] at h; subst h
        rcases hv with ⟨h1, h2, h3⟩ | ⟨h1, _⟩
        · refine .inr (.inr ⟨_, y, c.i, c.p, ρ, ss, ts, 0, 1, List.mem_singleton.2 rfl, by rw [hq, hm.2], I, ?_, .inl hm.1, step_ok (aJ j ts), Nat.le_refl _, ?_⟩)
          · rw [h1, h2]; exact Steps.refl _
          · rw [← h1, ← h2]; exact h3
        · rw [hm.1] at h1; simp at h1
      · split at h
        · rename_i ha; exact alone_meet H ih I hv ha h
        · simp at h
  | br e t f =>
    -- the target takes one way
    have way {y' : Sym} {c' : Src} {ss' : State E} {j : Nat} {es} (hv' : c'.Valid w.S c0 ss') (I' : Inv w.cut y' ρ ss' ts)
        (hj : (if ts.val e ≠ 0 then t else f) = j) (h : go y' c' [] (.jmp j) = .ok es) :
        Meet w c0 es c'.moved (c'.ops, c'.x, ss') ([], .br e t f, ts) := by
      refine (ih h I' hv').stepT (a := 0) (step_same ?_)
      rw [aT, aJ, ← hj]; rfl
    rw [walkOne] at h
    split at h
    · simp at h
    rename_i u b hu
    dsimp only at h
    -- what each way tells
    have fact (k : Bool) (hk : k = if ts.val e ≠ 0 then b else !b) : Inv w.cut { y with facts := (u, k) :: y.facts } ρ ss ts := by
      obtain ⟨tt, htt, hn⟩ := Option.map_eq_some_iff.1 hu
      obtain ⟨v, h1, h2⟩ := normCond_eval tt (I.ofT htt)
      rw [hn] at h1 h2
      have hk : decide (v ≠ 0) = k := by
        by_cases ht : ts.val e ≠ 0
        · rw [hk, ite_eq_left ht]; exact h2.1 ht
        · rw [hk, ite_eq_right ht]; exact (not_eq_bool _ _).1 (fun h => ht (h2.2 h))
      refine { I with facts := ?_ }
      intro u' b' hm
      simp only [List.mem_cons, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | hm
      · exact ⟨v, h1, hk⟩
      · exact I.facts u' b' hm
    -- only the target branches
    have alone_ {es} (h : both (go { y with facts := (u, b) :: y.facts } c [] (.jmp t))
        (go { y with facts := (u, !b) :: y.facts } c [] (.jmp f)) = .ok es) : Meet w c0 es c.moved (c.ops, c.x, ss) ([], .br e t f, ts) := by
      obtain ⟨l, l', hl, hl', rfl⟩ := both_ok h
      by_cases ht : ts.val e ≠ 0
      · exact (way hv (fact b (by rw [ite_eq_left ht])) (by rw [ite_eq_left ht]) hl).mono (fun x hx => List.mem_append_left _ hx)
      · exact (way hv (fact (!b) (by rw [ite_eq_right ht])) (by rw [ite_eq_right ht]) hl').mono (fun x hx => List.mem_append_right _ hx)
    split at h
    · rename_i hk'; exact way hv I (by rw [ite_eq_left ((I.condT hu hk').2 rfl)]) h
    split at h
    · rename_i hk'
      exact way hv I (by rw [ite_eq_right]; intro hc; have := (I.condT hu hk').1 hc; cases b <;> simp at this) h
    split at h
    · exact alone_ h
    split at h
    · rename_i ha; exact alone_meet H ih I hv ha h
    split at h
    · rename_i e' t' f' ho hx
      split at h
      · simp at h
      rename_i u' b' hu'
      split at h
      · rename_i hu2; subst hu2
        have hc := I.conds hu hu'
        obtain ⟨l, l', hl, hl', rfl⟩ := both_ok h
        rcases aS ho with hs | hs
        · exact .inl (step_end hs)
        rw [hx] at hs
        have hs : step w.S (c.ops, c.x, ss) = .ok (at_ w.S (if ss.val e' ≠ 0 then t' else f') ss) := by rw [hx]; exact hs
        have hv := hv.step hs
        rw [ho, hx] at hv; simp only [goes] at hv
        by_cases ht : ts.val e ≠ 0
        · have : (if ss.val e' ≠ 0 then t' else f') = (if b = b' then t' else f') := by
            by_cases hb : b = b' <;> simp_all
          rw [this] at hs hv
          exact ((way (at_valid hv) (fact b (by rw [ite_eq_left ht])) (by rw [ite_eq_left ht]) hl).stepS (step_ok hs) (fun _ => .inr (Nat.le_refl _))).mono
            (fun x hx => List.mem_append_left _ hx)
        · have : (if ss.val e' ≠ 0 then t' else f') = (if b = b' then f' else t') := by
            by_cases hb : b = b' <;> simp_all
          rw [this] at hs hv
          exact ((way (at_valid hv) (fact (!b) (by rw [ite_eq_right ht])) (by rw [ite_eq_right ht]) hl').stepS (step_ok hs) (fun _ => .inr (Nat.le_refl _))).mono
            (fun x hx => List.mem_append_right _ hx)
      · exact alone_ h
    · exact alone_ h
  | ret k vs =>
    rw [walkOne.eq_def] at h
    dsimp only at h
    split at h
    · rename_i ha; exact alone_meet H ih I hv ha h
    split at h
    · rename_i k' vs' _ _ ho hx he
      cases he
      split at h
      · simp at h
      rename_i ht
      split at h
      · rename_i hc
        obtain ⟨rfl, hc1, hc2⟩ := hc
        have htr := I.tries
        have hy : y.tries = [] := by simpa using ht
        rw [hy] at htr
        have hs : ss.tries = [] ∧ ts.tries = [] := by
          revert htr; cases ss.tries <;> cases ts.tries <;> simp [TriesOk]
        rcases aS ho with h' | h'
        · exact .inl (step_end h')
        · refine .inr (.inl ⟨.ret k' (vs'.map ss.val) ss.world, by simp, step_end (h'.trans ?_), step_end (aT.trans ?_)⟩)
          · simp [hx, act, hs.1]
          · simp [act, hs.2, I.sames (hc2 ▸ hc1) hc2, I.world]
      · simp at h
    · simp_all
    · simp_all
    · simp at h
  | trap =>
    rw [walkOne.eq_def] at h
    dsimp only at h
    split at h
    · rename_i ha; exact alone_meet H ih I hv ha h
    split at h
    · simp_all
    · rename_i ho hx _
      rcases aS ho with h' | h'
      · exact .inl (step_end h')
      · refine .inr (.inl ⟨.trap ss.world, by simp, step_end (h'.trans ?_), step_end (aT.trans ?_)⟩)
        · simp [hx, act]
        · simp [act, I.world]
    · simp_all
    · simp at h
  | enter a pos t h' =>
    rw [walkOne.eq_def] at h
    dsimp only at h
    split at h
    · rename_i ha; exact alone_meet H ih I hv ha h
    split at h
    · simp_all
    · simp_all
    · rename_i a' pos' t' hh _ _ _ _ ho hx he
      cases he
      split at h
      · rename_i s o hs
        split at h
        · rename_i hc
          obtain ⟨rfl, ha', rfl, hcut, hall⟩ := hc
          have e1 := I.ofT hs; have e2 := I.ofS ha'
          simp only [Term.eval, Option.some.injEq] at e1 e2
          obtain ⟨n1, n2⟩ := I.tries.fresh hcut hall
          rw [e2] at n1; rw [e1] at n2
          rcases aS ho with h'' | h''
          · exact .inl (step_end h'')
          rw [hx] at h''
          simp only [act, n1] at h''
          simp only [act, n2] at aT
          rw [← e1, e2, I.world] at aT
          rw [← hx] at h''
          cases hr : E.call ss.world (some "rt_try_enter") [ss.val a'] pos' [] with
          | thrown v w =>
            rw [hr] at h'' aT; exact .inr (.inl ⟨.thrown v w, by simp, step_end h'', step_end aT⟩)
          | stop w =>
            rw [hr] at h'' aT; exact .inr (.inl ⟨.stopped w, by simp, step_end h'', step_end aT⟩)
          | ret v wd =>
            rw [hr] at h'' aT
            simp only [kill_nil, H.killed, Bool.false_eq_true, ite_false] at h''
            have I' := I.entered wd w.T.killed (ss.clock + ([] : List Nat).length) (ts.clock + w.T.killed.length) (tr := (o, h') :: y.tries)
              (trs := (ss.val a', hh) :: ss.tries) (trt := (ss.val a', h') :: ts.tries) ⟨e2.symm, rfl, rfl, hcut, I.tries⟩
            have hv := hv.step h''
            rw [ho, hx] at hv
            refine ((ih h I' (at_valid hv)).stepT (step_same ?_)).stepS (step_ok h'') (fun _ => .inr (Nat.le_refl _))
            rw [aT, aJ]; rfl
        · simp at h
      · simp at h
    · simp at h

theorem walk_sound (H : w.Ok c0) : ∀ n, Sound w c0 (walk w n)
  | 0 => by intro y ρ ss ts c tops tx es h; simp [walk] at h
  | n + 1 => by
    intro y ρ ss ts c tops tx es h I hv
    rw [walk] at h
    split at h
    · rename_i hm
      by_cases hs : ss.fine (nextReads c.ops c.x) = true
      rotate_left
      · exact .inl (step_end (step_fault hs))
      have hf := mayRead_sound H I hv hs hm
      cases tops with
      | cons op r => exact op_sound H (walk_sound H n) I hv hf h
      | nil => exact exit_sound H (walk_sound H n) I hv hf h
    · split at h
      · rename_i ha; exact alone_meet H (walk_sound H n) I hv ha h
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
      tries := h.tries
      touched := by simp [y0] }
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

theorem run_mono {P : Prog} : ∀ {n : Nat} {c : Conf E} {r : Result E}, run P n c = some r → ∀ k, run P (n + k) c = some r := by
  intro n
  induction n with
  | zero => intro c r h; simp [run] at h
  | succ n ih =>
    intro c r h k
    rw [Nat.add_right_comm]
    simp only [run] at h ⊢
    split at h
    · exact h
    · exact ih h k

theorem run_det {P : Prog} {c : Conf E} {n m : Nat} {r r' : Result E} (h : run P n c = some r) (h' : run P m c = some r') : r = r' := by
  have h1 := run_mono h m; have h2 := run_mono h' n
  rw [Nat.add_comm] at h2; rw [h1] at h2; exact Option.some.inj h2

/-- A run that ends does so behind any place it comes through. -/
theorem Steps.rest {P : Prog} {a n : Nat} {c c' : Conf E} {r : Result E} (h : Steps P a c c') (hr : run P n c = some r) (ha : a ≥ 1) :
    ∃ k, k < n ∧ run P k c' = some r := by
  by_cases hn : n < a
  · have h1 := run_mono hr (a - n)
    rw [show n + (a - n) = 0 + a by omega, h 0] at h1
    simp [run] at h1
  · refine ⟨n - a, by omega, ?_⟩
    rw [← h (n - a), Nat.sub_add_cancel (by omega)]; exact hr

theorem Steps.ends {P : Prog} {a : Nat} {c c' : Conf E} {r : Result E} (h : Steps P a c c') : EndsWith P c' r → EndsWith P c r :=
  fun ⟨n, hn⟩ => ⟨n + a, by rw [h n]; exact hn⟩

theorem Finishes.ends {P : Prog} {c : Conf E} {r r' : Result E} (h : Finishes P c r) : EndsWith P c r' ↔ r' = r := by
  obtain ⟨a, h⟩ := h
  exact ⟨fun ⟨_, hn⟩ => run_det hn (h 0), fun e => ⟨_, e ▸ h 0⟩⟩

/-- The source at the place of a cut point. -/
def Cut.conf (S : Prog) (c : Cut) (s : State E) : Conf E := (S.blocks[c.at_.1]!.ops.drop c.at_.2, S.blocks[c.at_.1]!.exit, s)

/-- Every cut point was checked. -/
structure Checked (w : Pair) (cs : Cuts) : Prop where
  killed : w.S.killed = []
  cut : w.cut = cs.pos
  heads : ∀ h, w.heads = some h → headsOk w.S h = true
  cuts : ∀ j c, cs[j]? = some (some c) → ∃ u, checkCut w cs j c = .ok u

variable {cs : Cuts} {j : Nat} {k : Cut}

theorem checkCut_meet (h : Checked w cs) (hh : w.heads ≠ none → HeadersOk w.S c0) (hc : cs[j]? = some (some k)) (ht : k.True cs.pos ss ts)
    (hr : Reach w.S c0 k.at_.1 (k.conf w.S ss)) :
    Finishes w.S (k.conf w.S ss) .fault ∨
    (∃ r, r ≠ .wrong ∧ Finishes w.S (k.conf w.S ss) r ∧ Finishes w.T (at_ w.T j ts) r) ∨
    (∃ j' k' ss' ts' a b, cs[j']? = some (some k') ∧ k'.True cs.pos ss' ts' ∧ a ≥ 1 ∧ b ≥ 1 ∧
      Steps w.S a (k.conf w.S ss) (k'.conf w.S ss') ∧ Steps w.T b (at_ w.T j ts) (at_ w.T j' ts') ∧ Reach w.S c0 k'.at_.1 (k'.conf w.S ss')) := by
  have H : w.Ok c0 := ⟨h.killed, fun hs e => ⟨h.heads hs e, hh (by rw [e]; simp)⟩⟩
  obtain ⟨u, h'⟩ := h.cuts j k hc
  unfold checkCut at h'
  simp only [bind, Except.bind] at h'
  split at h'
  · simp at h'
  rename_i es hw
  replace hw : walk w fuel k.start (k.src w.S) w.T.blocks[j]!.ops w.T.blocks[j]!.exit = .ok es := by
    revert hw; cases walk w fuel k.start (k.src w.S) w.T.blocks[j]!.ops w.T.blocks[j]!.exit <;> simp [Except.mapError]
  split at h'
  · rename_i hes
    rcases walk_sound H fuel hw (h.cut ▸ ht.start) (.inl ⟨rfl, rfl, hr⟩) with hf | hf | ⟨j', y, i, p, ρ, ss', ts', a, b, h1, h2, h3, h4, h5, h6, h7, h8⟩
    · exact .inl hf
    · exact .inr (.inl hf)
    · have hh := List.all_eq_true.1 hes _ h1
      simp only at hh
      split at hh
      · rename_i k' hk'
        rw [h.cut] at h2 h3
        have : k'.at_ = (i, p) := by
          simp only [Cuts.pos, hk', Option.some.injEq] at h2; exact h2
        refine .inr (.inr ⟨j', k', ss', ts', a, b, hk', Cut.holds_true hh h3, ?_, h7, ?_, h6, ?_⟩)
        · rcases h5 with h5 | h5
          · simp [Cut.src] at h5
          · exact h5
        · unfold Cut.conf; rw [this]; exact h4
        · unfold Cut.conf; rw [this]; exact h8
      · simp at hh
  · simp [throw, throwThe, MonadExceptOf.throw] at h'

/-- **The checker is right.** Every cut point was checked. Then from states in which the claims of one of them hold, if the source does not
read or write where nothing is, it ends with a result if and only if the target ends with it: the same values and the same world, the same
error, the same crash. -/
theorem checked_sound (h : Checked w cs) (hh : w.heads ≠ none → HeadersOk w.S c0) (hc : cs[j]? = some (some k)) (ht : k.True cs.pos ss ts)
    (hr : Reach w.S c0 k.at_.1 (k.conf w.S ss)) (hf : ¬ EndsWith w.S (k.conf w.S ss) .fault) (r : Result E) :
    EndsWith w.S (k.conf w.S ss) r ↔ EndsWith w.T (at_ w.T j ts) r := by
  constructor
  · rintro ⟨n, hn⟩
    induction n using Nat.strongRecOn generalizing j k ss ts with
    | ind n ih =>
      rcases checkCut_meet h hh hc ht hr with h0 | ⟨r', _, h1, h2⟩ | ⟨j', k', ss', ts', a, b, h1, h2, h3, h4, h5, h6, h7⟩
      · exact absurd (h0.ends.2 rfl) hf
      · exact h2.ends.2 (h1.ends.1 ⟨_, hn⟩)
      · obtain ⟨m, hm, e⟩ := h5.rest hn h3
        exact h6.ends (ih m hm h1 h2 h7 (fun x => hf (h5.ends x)) e)
  · rintro ⟨n, hn⟩
    induction n using Nat.strongRecOn generalizing j k ss ts with
    | ind n ih =>
      rcases checkCut_meet h hh hc ht hr with h0 | ⟨r', _, h1, h2⟩ | ⟨j', k', ss', ts', a, b, h1, h2, h3, h4, h5, h6, h7⟩
      · exact absurd (h0.ends.2 rfl) hf
      · exact h1.ends.2 (h2.ends.1 ⟨_, hn⟩)
      · obtain ⟨m, hm, e⟩ := h6.rest hn h4
        exact h5.ends (ih m hm h1 h2 h7 (fun x => hf (h5.ends x)) e)

/-- It never ends `wrong`: no place behind the end, no return inside a try, no try that is left without being active or entered twice. -/
theorem checked_ends (h : Checked w cs) (hh : w.heads ≠ none → HeadersOk w.S c0) (hc : cs[j]? = some (some k)) (ht : k.True cs.pos ss ts)
    (hr : Reach w.S c0 k.at_.1 (k.conf w.S ss)) : ¬ EndsWith w.S (k.conf w.S ss) .wrong := by
  rintro ⟨n, hn⟩
  induction n using Nat.strongRecOn generalizing j k ss ts with
  | ind n ih =>
    rcases checkCut_meet h hh hc ht hr with h0 | ⟨r', h0, h1, _⟩ | ⟨j', k', ss', ts', a, b, h1, h2, h3, h4, h5, h6, h7⟩
    · exact absurd (h0.ends.1 ⟨_, hn⟩) (by simp)
    · exact h0 (h1.ends.1 ⟨_, hn⟩).symm
    · obtain ⟨m, hm, e⟩ := h5.rest hn h3
      exact ih m hm h1 h2 h7 e

end Zepto
