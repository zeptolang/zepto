import Zepto.Simp
/-! Every rule of `Simp.lean` keeps the value of a term. The facts about words hold for all values; `omega` proves them. -/
namespace Zepto
open Term

variable {E : Env}

/-! ## Facts about words -/

theorem b2w_ne (b : Bool) : (b2w b ≠ 0) ↔ b = true := by cases b <;> simp [b2w]

/-! ### Flags and overflow, over the unsigned values of the words -/

theorem and63 (v : W) : (v &&& 63 : W) &&& 63 = v &&& 63 := by rw [BitVec.and_assoc]; rfl

theorem cond_neg (c : Cond) (a b : W) : c.neg.eval a b = !c.eval a b := by
  cases c <;> simp only [Cond.neg, Cond.eval, bne, Bool.not_not] <;>
    simp only [BitVec.slt, BitVec.sle, BitVec.ult, BitVec.ule, ← decide_not, decide_eq_decide] <;> omega

theorem flags_bits (n z c v : Bool) : (mkFlags n z c v).getLsbD 3 = n ∧ (mkFlags n z c v).getLsbD 2 = z ∧
    (mkFlags n z c v).getLsbD 1 = c ∧ (mkFlags n z c v).getLsbD 0 = v := by
  cases n <;> cases z <;> cases c <;> cases v <;> decide

theorem toInt_cases (a : W) : a.toInt = if a.toNat < 9223372036854775808 then (a.toNat : Int) else (a.toNat : Int) - 18446744073709551616 := by
  have := a.isLt; rw [BitVec.toInt_eq_toNat_cond]; split <;> split <;> omega

theorem msb_dec (a : W) : a.msb = decide (9223372036854775808 ≤ a.toNat) := BitVec.msb_eq_decide a

theorem carry_sub (a b : W) : ((a.zeroExtend 65 + (~~~b).zeroExtend 65 + 1).msb) = decide (b.toNat ≤ a.toNat) := by
  have := a.isLt; have := b.isLt
  rw [BitVec.msb_eq_decide, decide_eq_decide]
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.truncate_eq_setWidth, show BitVec.toNat (1 : BitVec 65) = 1 from rfl]
  omega

theorem carry_add (a b : W) : ((a.zeroExtend 65 + b.zeroExtend 65).msb) = decide (18446744073709551616 ≤ a.toNat + b.toNat) := by
  have := a.isLt; have := b.isLt
  rw [BitVec.msb_eq_decide, decide_eq_decide]
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth]
  omega

theorem toNat_sub' (a b : W) : (a - b).toNat = if b.toNat ≤ a.toNat then a.toNat - b.toNat else a.toNat + 18446744073709551616 - b.toNat := by
  have := a.isLt; have := b.isLt
  rw [BitVec.toNat_sub]; split <;> omega

theorem toNat_add' (a b : W) : (a + b).toNat = if a.toNat + b.toNat < 18446744073709551616 then a.toNat + b.toNat else a.toNat + b.toNat - 18446744073709551616 := by
  have := a.isLt; have := b.isLt
  rw [BitVec.toNat_add]; split <;> omega

theorem toNat_neg' (b : W) : (-b).toNat = if b.toNat = 0 then 0 else 18446744073709551616 - b.toNat := by
  have := b.isLt
  rw [BitVec.toNat_neg]; split <;> omega

theorem beq_dec (a b : W) : (a == b) = decide (a.toNat = b.toNat) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, BitVec.toNat_eq]

/-- n, z, c, v of a subtraction and an addition, and the signed comparison, all as statements about the unsigned values. -/
theorem slt_dec (a b : W) : a.slt b = decide (if 9223372036854775808 ≤ a.toNat then (9223372036854775808 ≤ b.toNat → a.toNat < b.toNat)
    else (b.toNat < 9223372036854775808 ∧ a.toNat < b.toNat)) := by
  have := a.isLt; have := b.isLt
  simp only [BitVec.slt, decide_eq_decide, toInt_cases]
  split <;> split <;> split <;> omega

theorem sle_dec (a b : W) : a.sle b = !b.slt a := by
  simp only [BitVec.sle, BitVec.slt, ← decide_not, decide_eq_decide]; omega

theorem flag_sub_cmp (n : Nat) (c : Cond) (h : intCond n = some c) (a b : W) : condHolds n (subFlags a b) = c.eval a b := by
  have := a.isLt; have := b.isLt
  have hs := toNat_sub' a b
  have hr := (a - b).isLt
  unfold intCond at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp only [condHolds, subFlags, flags_bits, carry_sub, msb_dec, beq_dec, bne, Cond.eval, sle_dec, slt_dec, BitVec.ult, BitVec.ule,
      show BitVec.toNat (0 : W) = 0 from rfl] <;> generalize (a - b).toNat = r at hs hr ⊢ <;>
    by_cases hA : 9223372036854775808 ≤ a.toNat <;> by_cases hB : 9223372036854775808 ≤ b.toNat <;>
    by_cases hR : 9223372036854775808 ≤ r <;> by_cases hL : b.toNat ≤ a.toNat <;> simp [hA, hB, hR, hL] at hs ⊢ <;> try (first | omega | (rw [Bool.eq_iff_iff]; simp; omega))

theorem flag_add_cmp (n : Nat) (c : Cond) (h : intCond n = some c) (a v : W) (h0 : ¬ (v = 0 ∨ v = 0x8000000000000000)) :
    condHolds n (addFlags a v) = c.eval a (-v) := by
  have := a.isLt; have := v.isLt
  have h1 : v.toNat ≠ 0 := fun e => h0 (.inl (BitVec.eq_of_toNat_eq e))
  have h2 : v.toNat ≠ 9223372036854775808 := fun e => h0 (.inr (BitVec.eq_of_toNat_eq e))
  have hs := toNat_add' a v
  have hr := (a + v).isLt
  have hn := toNat_neg' v
  unfold intCond at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp only [condHolds, addFlags, flags_bits, carry_add, msb_dec, beq_dec, bne, Cond.eval, sle_dec, slt_dec, BitVec.ult, BitVec.ule,
      show BitVec.toNat (0 : W) = 0 from rfl] <;> generalize (a + v).toNat = r at hs hr ⊢ <;> generalize (-v).toNat = m at hn ⊢ <;>
    by_cases hA : 9223372036854775808 ≤ a.toNat <;> by_cases hB : 9223372036854775808 ≤ v.toNat <;>
    by_cases hR : 9223372036854775808 ≤ r <;> by_cases hL : a.toNat + v.toNat < 18446744073709551616 <;> simp [hA, hB, hR, hL, h1] at hs hn ⊢ <;> try (first | omega | (rw [Bool.eq_iff_iff]; simp; omega) | (split <;> omega) | (rw [Bool.eq_iff_iff]; simp; split <;> omega))

theorem flag_add_ovf (a b : W) : condHolds 6 (addFlags a b) = a.saddOverflow b := by
  have := a.isLt; have := b.isLt
  have hs := toNat_add' a b
  have hr := (a + b).isLt
  simp only [condHolds, addFlags, flags_bits, msb_dec, bne, BitVec.saddOverflow, toInt_cases]
  generalize (a + b).toNat = r at hs hr ⊢
  by_cases hA : 9223372036854775808 ≤ a.toNat <;> by_cases hB : 9223372036854775808 ≤ b.toNat <;>
    by_cases hR : 9223372036854775808 ≤ r <;> by_cases hL : a.toNat + b.toNat < 18446744073709551616 <;>
    simp [hA, hB, hR, hL, Nat.not_lt.2, Nat.lt_of_not_le] at hs ⊢ <;> omega

theorem flag_sub_ovf (a b : W) : condHolds 6 (subFlags a b) = a.ssubOverflow b := by
  have := a.isLt; have := b.isLt
  have hs := toNat_sub' a b
  have hr := (a - b).isLt
  simp only [condHolds, subFlags, flags_bits, msb_dec, bne, BitVec.ssubOverflow, toInt_cases]
  generalize (a - b).toNat = r at hs hr ⊢
  by_cases hA : 9223372036854775808 ≤ a.toNat <;> by_cases hB : 9223372036854775808 ≤ b.toNat <;>
    by_cases hR : 9223372036854775808 ≤ r <;> by_cases hL : b.toNat ≤ a.toNat <;>
    simp [hA, hB, hR, hL, Nat.not_lt.2, Nat.lt_of_not_le] at hs ⊢ <;> omega

theorem ovf_sub_add (a v : W) (h : v ≠ 0x8000000000000000) : a.ssubOverflow v = a.saddOverflow (-v) := by
  have h1 : v.toNat ≠ 9223372036854775808 := fun e => h (BitVec.eq_of_toNat_eq e)
  have := v.isLt
  have hn := toNat_neg' v
  simp only [BitVec.ssubOverflow, BitVec.saddOverflow, toInt_cases, ← Bool.decide_or, decide_eq_decide]
  repeat' split
  all_goals (repeat' split at hn) <;> omega

theorem flag_flt (n : Nat) (c : Cond) (h : fltCond n = some c) (r : FRel) : condHolds n (relFlags r) = c.evalF r := by
  unfold fltCond at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;> cases r <;> decide

/-- The product fits into 64 bits if its high half is the sign of its low half (`mul`, `smulh`, `cmp x9, x8, asr #63`). -/
theorem ovf_mul (a b : W) : a.smulOverflow b = Cond.ne.eval (smulh a b) ((a * b).sshiftRight 63) := by
  have ha := a.toInt_lt; have ha' := a.le_toInt; have hb := b.toInt_lt; have hb' := b.le_toInt
  have hP : (a.toInt * b.toInt).natAbs ≤ 2 ^ 63 * 2 ^ 63 := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul (by omega) (by omega)
  have hw : (a.signExtend 128 * b.signExtend 128).toInt = a.toInt * b.toInt := by
    rw [BitVec.toInt_mul, BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_signExtend_of_le (by omega)]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have hh : (smulh a b).toInt = a.toInt * b.toInt / 2 ^ 64 := by
    unfold smulh
    have hs : ((a.signExtend 128 * b.signExtend 128).sshiftRight 64).toInt = a.toInt * b.toInt / 2 ^ 64 := by
      rw [BitVec.toInt_sshiftRight, hw, Int.shiftRight_eq_div_pow]; rfl
    generalize (a.signExtend 128 * b.signExtend 128).sshiftRight 64 = X at hs
    generalize a.toInt * b.toInt = P at *
    rw [BitVec.toInt_setWidth, Int.bmod_def]
    rw [BitVec.toInt_eq_toNat_cond] at hs
    have := X.isLt
    split at hs <;> split <;> omega
  have hl : ((a * b).sshiftRight 63).toInt = (a.toInt * b.toInt).bmod (2 ^ 64) / 2 ^ 63 := by
    rw [BitVec.toInt_sshiftRight, BitVec.toInt_mul, Int.shiftRight_eq_div_pow]; rfl
  have hne : Cond.ne.eval (smulh a b) ((a * b).sshiftRight 63) = decide ((smulh a b).toInt ≠ ((a * b).sshiftRight 63).toInt) := by
    simp only [Cond.eval, bne, BitVec.toInt_inj, ne_eq, decide_not]; rfl
  rw [hne, hh, hl, BitVec.smulOverflow]
  generalize a.toInt * b.toInt = P at *
  have hm := Int.bmod_def P (2 ^ 64)
  generalize P.bmod (2 ^ 64) = M at *
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq, ge_iff_le, ne_eq]
  split at hm <;> omega

/-! ## The rules -/

theorem eval_op1 {ρ : Rho E} {o a v} : (Term.op1 o a).eval ρ = some v ↔ ∃ x, a.eval ρ = some x ∧ E.e1 o x = v := by
  simp [Term.eval]

theorem eval_op2 {ρ : Rho E} {o a b v} :
    (Term.op2 o a b).eval ρ = some v ↔ ∃ x y, a.eval ρ = some x ∧ b.eval ρ = some y ∧ E.e2 o x y = v := by
  simp [Term.eval, Option.bind_eq_some_iff]

theorem fold2_eq {o : Op2} {a b r : W} (h : fold2 o a b = some r) : r = E.e2 o a b := by
  cases o <;> simp_all [fold2, Env.e2]

theorem mkAdd_eval {ρ : Rho E} {a : Term} {v : W} (c : W) (h : a.eval ρ = some v) : (mkAdd a c).eval ρ = some (v + c) := by
  unfold mkAdd
  split
  · simp_all [Term.eval]
  · split
    · simp_all
    · simp only [Term.eval, Option.some.injEq] at h ⊢
      rw [← h, BitVec.ofInt_add, BitVec.ofInt_toInt, BitVec.add_assoc]
  · rename_i x w
    obtain ⟨x', y', hx, hy, rfl⟩ := eval_op2.1 h
    simp only [Term.eval, Option.some.injEq] at hy
    subst hy
    split
    · rename_i h0
      simpa [Env.e2, BitVec.add_assoc, h0] using hx
    · exact eval_op2.2 ⟨x', w + c, hx, rfl, by simp [Env.e2, BitVec.add_assoc]⟩
  · split
    · simp_all
    · exact eval_op2.2 ⟨v, c, h, rfl, rfl⟩

theorem mk1_eval {ρ : Rho E} {o : Op1} {a : Term} {v : W} (h : a.eval ρ = some v) : (mk1 o a).eval ρ = some (E.e1 o v) := by
  unfold mk1
  split
  · simp_all [Term.eval, Env.e1]
  · simp_all [Term.eval, Env.e1]
  · obtain ⟨x, y, hx, hy, rfl⟩ := eval_op2.1 h
    exact eval_op2.2 ⟨x, y, hx, hy, by simp only [Env.e1, Env.e2, flag_add_ovf]⟩
  · obtain ⟨x, y, hx, hy, rfl⟩ := eval_op2.1 h
    simp only [Term.eval, Option.some.injEq] at hy
    subst hy
    split
    · rename_i h0; subst h0
      exact eval_op2.2 ⟨x, _, hx, rfl, by simp only [Env.e1, Env.e2, flag_sub_ovf]⟩
    · rename_i w h0
      exact eval_op2.2 ⟨x, _, hx, rfl, by simp only [Env.e1, Env.e2, flag_sub_ovf, ovf_sub_add x w h0]⟩
  · obtain ⟨x, y, hx, hy, rfl⟩ := eval_op2.1 h
    exact eval_op2.2 ⟨x, y, hx, hy, by simp only [Env.e1, Env.e2, flag_sub_ovf]⟩
  · split
    · rename_i c hc
      obtain ⟨x, y, hx, hy, rfl⟩ := eval_op2.1 h
      exact eval_op2.2 ⟨x, y, hx, hy, by simp only [Env.e1, Env.e2, flag_sub_cmp _ c hc]⟩
    · exact eval_op1.2 ⟨v, h, rfl⟩
  · split
    · rename_i c hc
      split
      · exact eval_op1.2 ⟨v, h, rfl⟩
      · rename_i w _ _ h0
        obtain ⟨x, y, hx, hy, rfl⟩ := eval_op2.1 h
        simp only [Term.eval, Option.some.injEq] at hy
        subst hy
        exact eval_op2.2 ⟨x, _, hx, rfl, by simp only [Env.e1, Env.e2, flag_add_cmp _ c hc x _ h0]⟩
    · exact eval_op1.2 ⟨v, h, rfl⟩
  · split
    · rename_i c hc
      obtain ⟨x, y, hx, hy, rfl⟩ := eval_op2.1 h
      exact eval_op2.2 ⟨x, y, hx, hy, by simp only [Env.e1, Env.e2, flag_flt _ c hc]⟩
    · exact eval_op1.2 ⟨v, h, rfl⟩
  · exact eval_op1.2 ⟨v, h, rfl⟩

theorem mk2c_eval {ρ : Rho E} {o : Op2} {a : Term} {u : W} (v : W) (h : a.eval ρ = some u) : (mk2c o a v).eval ρ = some (E.e2 o u v) := by
  unfold mk2c
  split
  · exact mkAdd_eval v h
  · rw [mkAdd_eval _ h]; simp only [Env.e2, BitVec.sub_eq_add_neg]
  all_goals first
    | exact eval_op2.2 ⟨u, v, h, rfl, rfl⟩
    | skip
  · split
    · rename_i h0; simp only [Env.e2, h0]; simpa using h
    · exact eval_op2.2 ⟨u, _, h, rfl, by simp only [Env.e2, and63]⟩
  · split
    · rename_i h0; simp only [Env.e2, h0]; simpa using h
    · exact eval_op2.2 ⟨u, _, h, rfl, by simp only [Env.e2, and63]⟩
  · split
    · rename_i h0; simp only [Env.e2, h0]; simpa [BitVec.sshiftRight'] using h
    · exact eval_op2.2 ⟨u, _, h, rfl, by simp only [Env.e2, and63]⟩
  · split
    · rename_i h0; exact eval_op2.2 ⟨u, v, h, rfl, rfl⟩
    · rename_i h0; exact eval_op2.2 ⟨u, _, h, rfl, by simp only [Env.e2, ovf_sub_add u v h0]⟩
  · refine eval_op2.2 ⟨smulh u v, (u * v).sshiftRight 63, eval_op2.2 ⟨u, v, h, rfl, rfl⟩, eval_op2.2 ⟨u * v, 63, eval_op2.2 ⟨u, v, h, rfl, rfl⟩, rfl, ?_⟩, ?_⟩
    · rfl
    · simp only [Env.e2, ovf_mul]

theorem mk2_eval {ρ : Rho E} {o : Op2} {a b : Term} {u v : W} (ha : a.eval ρ = some u) (hb : b.eval ρ = some v) :
    (mk2 o a b).eval ρ = some (E.e2 o u v) := by
  unfold mk2
  split
  · simp only [Term.eval, Option.some.injEq] at ha hb
    subst ha hb
    split
    · rename_i r hr; simp only [Term.eval, fold2_eq (E := E) hr]
    · exact mk2c_eval _ rfl
  · simp only [Term.eval, Option.some.injEq] at hb
    subst hb
    exact mk2c_eval _ ha
  · split
    · refine eval_op2.2 ⟨smulh u v, (u * v).sshiftRight 63, eval_op2.2 ⟨u, v, ha, hb, rfl⟩, eval_op2.2 ⟨u * v, 63, eval_op2.2 ⟨u, v, ha, hb, rfl⟩, rfl, ?_⟩, ?_⟩
      · rfl
      · simp only [Env.e2, ovf_mul]
    · exact eval_op2.2 ⟨u, v, ha, hb, rfl⟩

theorem mkLo_eval {ρ : Rho E} {s : String} {o : Int} {t : Term} {v : W} (h : t.eval ρ = some v) :
    (mkLo s o t).eval ρ = some (v - E.pageAddr s o + (E.symAddr s + BitVec.ofInt 64 o)) := by
  unfold mkLo
  split
  · rename_i h0; subst h0
    simp only [Term.eval, Option.some.injEq] at h ⊢
    rw [← h, BitVec.sub_self, BitVec.zero_add]
  · simp [Term.eval, h]

/-- What `subst` gives has in ρ the value that t has in the present state. -/
theorem subst_eval {ρ : Rho E} {f : Nat → Option Term} {ew eh : Nat} {loc : Nat → W} {w wh : E.World}
    (hf : ∀ r t, f r = some t → t.eval ρ = some (loc r)) (hw : ρ.worlds[ew]? = some w)
    (hwh : ρ.worlds[eh]? = some wh) (hh : ∀ x, E.hdr wh x = E.hdr w x) :
    ∀ {t t' : Term}, subst f ew eh t = some t' → t'.eval ρ = some (t.val E loc w) := by
  intro t
  induction t with
  | reg r => intro t' h; exact hf r t' h
  | res k => intro t' h; simp [subst] at h
  | cst v => intro t' h; simp only [subst, Option.some.injEq] at h; subst h; rfl
  | sym s o => intro t' h; simp only [subst, Option.some.injEq] at h; subst h; rfl
  | page s o => intro t' h; simp only [subst, Option.some.injEq] at h; subst h; rfl
  | lo s o t ih =>
    intro t' h
    simp only [subst, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, ha, rfl⟩ := h
    exact mkLo_eval (ih ha)
  | op1 o a ih =>
    intro t' h
    simp only [subst, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a', ha, rfl⟩ := h
    exact mk1_eval (ih ha)
  | op2 o a b iha ihb =>
    intro t' h
    simp only [subst, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    exact mk2_eval (iha ha) (ihb hb)
  | op3 o a b c iha ihb ihc =>
    intro t' h
    simp only [subst, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a', ha, b', hb, c', hc, rfl⟩ := h
    simp [Term.eval, Term.val, iha ha, ihb hb, ihc hc]
  | load e size a ih =>
    intro t' h
    simp only [subst, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a', ha, rfl⟩ := h
    simp [Term.eval, Term.val, ih ha, hw]
  | hdr e a ih =>
    intro t' h
    simp only [subst, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a', ha, rfl⟩ := h
    simp [Term.eval, Term.val, ih ha, hwh, hh]
  | find e m k ihm ihk =>
    intro t' h
    simp only [subst, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨m', hm, k', hk, rfl⟩ := h
    simp [Term.eval, Term.val, ihm hm, ihk hk, hw]

theorem ne0 (x : W) : b2w (Cond.ne.eval x 0) ≠ 0 ↔ x ≠ 0 := by rw [b2w_ne]; simp [Cond.eval]
theorem eq0 (x : W) : b2w (Cond.eq.eval x 0) ≠ 0 ↔ ¬ x ≠ 0 := by rw [b2w_ne]; simp [Cond.eval]

theorem not_eq_bool : ∀ p q : Bool, (¬ p = q) ↔ p = !q := by decide

theorem eval_cmp0 {ρ : Rho E} {c : Cond} {x : Term} {v : W} (h : (Term.op2 (.cmp c) x (.cst 0)).eval ρ = some v) :
    ∃ y, x.eval ρ = some y ∧ b2w (c.eval y 0) = v := by
  obtain ⟨y, z, hy, hz, rfl⟩ := eval_op2.1 h
  simp only [Term.eval, Option.some.injEq] at hz
  subst hz
  exact ⟨y, hy, rfl⟩

/-- `normCond t = (u, b)`: t is not 0 exactly if "u is not 0" is b. -/
theorem normCond_eval {ρ : Rho E} (t : Term) : ∀ {v : W}, t.eval ρ = some v →
    ∃ v', (normCond t).1.eval ρ = some v' ∧ (v ≠ 0 ↔ decide (v' ≠ 0) = (normCond t).2) := by
  have neg {c : Cond} {a b : Term} {v : W} (h : (Term.op2 (.cmp c) a b).eval ρ = some v) :
      ∃ v', (Term.op2 (.cmp c.neg) a b).eval ρ = some v' ∧ (v ≠ 0 ↔ decide (v' ≠ 0) = false) := by
    obtain ⟨x, y, hx, hy, rfl⟩ := eval_op2.1 h
    refine ⟨_, eval_op2.2 ⟨x, y, hx, hy, rfl⟩, ?_⟩
    simp only [Env.e2, cond_neg, decide_eq_false_iff_not, b2w_ne]; cases c.eval x y <;> simp
  fun_induction normCond t <;> intro v h
  case case1 ih | case2 ih =>
    obtain ⟨y, hy, rfl⟩ := eval_cmp0 h
    rw [ne0]; exact ih hy
  case case3 =>
    obtain ⟨y, hy, rfl⟩ := eval_cmp0 h
    refine ⟨_, eval_op2.2 ⟨y, 0, hy, rfl, rfl⟩, ?_⟩
    simp only [Env.e2, ne0, decide_eq_false_iff_not, eq0]; simp
  case case4 ih | case5 ih =>
    obtain ⟨y, hy, rfl⟩ := eval_cmp0 h
    obtain ⟨v', h1, h2⟩ := ih hy
    refine ⟨v', h1, ?_⟩
    rw [eq0, h2]
    exact not_eq_bool _ _
  case case6 =>
    exact ⟨v, h, by simp⟩
  case case7 | case8 | case9 | case10 => exact neg h
  all_goals exact ⟨v, h, by simp⟩

end Zepto
