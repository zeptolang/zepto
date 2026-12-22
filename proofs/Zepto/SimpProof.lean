import Zepto.Div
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
  have hh := smulh_toInt a b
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
  · exact eval_op2.2 ⟨u, v, ha, hb, rfl⟩

/-! ### Flags and comparisons of x86-64 -/

theorem mkX_bits (cf pf zf sf of : Bool) : (mkX cf pf zf sf of).getLsbD 0 = cf ∧ (mkX cf pf zf sf of).getLsbD 6 = zf ∧
    (mkX cf pf zf sf of).getLsbD 7 = sf ∧ (mkX cf pf zf sf of).getLsbD 11 = of := by
  cases cf <;> cases pf <;> cases zf <;> cases sf <;> cases of <;> decide

theorem xflag_sub (n : Nat) (c : Cond) (w : Bool) (h : xCond n = some (c, w)) (j a b : W) :
    xHolds n (xSubFlags j a b) = if w then c.eval b a else c.eval a b := by
  have := a.isLt; have := b.isLt
  have hs := toNat_sub' a b
  have hr := (a - b).isLt
  unfold xCond at h
  split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
    simp only [xHolds, xSubFlags, mkX_bits, Cond.eval, Bool.false_eq_true, ite_true, ite_false, msb_dec, beq_dec, bne, sle_dec, slt_dec, BitVec.ssubOverflow,
      toInt_cases, BitVec.ult, BitVec.ule, show BitVec.toNat (0 : W) = 0 from rfl] <;> generalize (a - b).toNat = r at hs hr ⊢ <;>
    by_cases hA : 9223372036854775808 ≤ a.toNat <;> by_cases hB : 9223372036854775808 ≤ b.toNat <;>
    by_cases hR : 9223372036854775808 ≤ r <;> by_cases hL : b.toNat ≤ a.toNat <;>
    simp [hA, hB, hR, hL, Nat.not_lt.2, Nat.lt_of_not_le] at hs ⊢ <;> try (first | omega | (rw [Bool.eq_iff_iff]; simp; omega))

theorem xflag_ovf (a b j : W) : xHolds 0 (xAddFlags j a b) = a.saddOverflow b ∧ xHolds 0 (xSubFlags j a b) = a.ssubOverflow b ∧
    xHolds 0 (xMulFlags j a b) = a.smulOverflow b ∧ xHolds 1 (xSubFlags j a b) = !a.ssubOverflow b := by
  simp only [xHolds, xAddFlags, xSubFlags, xMulFlags, mkX_bits, and_self]

theorem xflag_rel (n : Nat) (m : Mask) (h : xMask n = some m) (r : FRel) : xHolds n (xRelFlags r) = (m &&& r.bit != 0) := by
  unfold xMask at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;> cases r <;> decide

theorem mask_cond (c : Cond) (r : FRel) : c.evalF r = (c.mask &&& r.bit != 0) := by cases c <;> cases r <;> decide

theorem mask_swap (m : Mask) (r : FRel) : (swapMask m &&& r.swap.bit != 0) = (m &&& r.bit != 0) := by
  revert m; cases r <;> decide

theorem mask_not (m : Mask) (r : FRel) : (~~~m &&& r.bit != 0) = !(m &&& r.bit != 0) := by
  revert m; cases r <;> decide

theorem rel_self (a : W) : E.frel a a = .eq ∨ E.frel a a = .un := by
  have := E.frel_swap a a
  cases h : E.frel a a <;> rw [h] at this <;> simp [FRel.swap] at this ⊢

theorem mkRel_eval {ρ : Rho E} (m : Mask) {a b : Term} {u v : W} (ha : a.eval ρ = some u) (hb : b.eval ρ = some v) :
    (mkRel m a b).eval ρ = some (b2w (m &&& (E.frel u v).bit != 0)) := by
  unfold mkRel
  split
  · rename_i h; subst h
    rw [ha] at hb; cases hb
    have hs := rel_self (E := E) u
    split
    · rename_i h
      have : (m &&& (E.frel u u).bit != 0) = false := by
        rcases hs with h' | h' <;> rw [h'] <;> revert m <;> decide
      rw [this]; rfl
    · split
      · rename_i h
        have : (m &&& (E.frel u u).bit != 0) = true := by
          rcases hs with h' | h' <;> rw [h'] <;> revert m <;> decide
        rw [this]; rfl
      · refine eval_op2.2 ⟨u, u, ha, ha, ?_⟩
        have : (m &&& 10 &&& (E.frel u u).bit != 0) = (m &&& (E.frel u u).bit != 0) := by
          rcases hs with h' | h' <;> rw [h'] <;> revert m <;> decide
        simp only [Env.e2, this]
  · split
    · exact eval_op2.2 ⟨v, u, hb, ha, by simp only [Env.e2, E.frel_swap u v, mask_swap]⟩
    · exact eval_op2.2 ⟨u, v, ha, hb, rfl⟩

/-! ### Quotients -/

theorem log2_ok {v : W} {n : Nat} (h : log2? v = some n) : v = 1#64 <<< n ∧ n < 63 := by
  simp only [log2?, Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨⟨h1, h2⟩, rfl⟩ := h; exact ⟨h1, h2⟩

theorem and63_small (n : Nat) (h : n < 64) : ((BitVec.ofNat 64 n : W) &&& 63).toNat = n := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (63 : W).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem shift_small {s : W} (h : s.toNat < 63) : (s &&& 63).toNat = s.toNat := by
  rw [BitVec.toNat_and, show (63 : W).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega

theorem pow_ne {n : Nat} (h : n < 63) : 1#64 <<< n ≠ 0 := by
  intro h0
  have e := congrArg BitVec.toNat h0
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (1#64).toNat = 1 from rfl, Nat.one_mul,
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))] at e
  have := Nat.pow_pos (n := n) (show 0 < 2 by decide); simp at *

theorem magic_ne {m d : W} {s : Nat} (h : magic? m s = some d) : d ≠ 0 := by
  intro h0; subst h0
  simp only [magic?, Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨⟨_, _, h3, h4, _⟩, h5⟩ := h
  have := congrArg BitVec.toNat h5
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  rw [this] at h4; simp at h4

theorem byMagic_eval {ρ : Rho E} {x h t : Term} {s x' h' : W} (hh : byMagic x h s = some t) (hx : x.eval ρ = some x') (h1 : h.eval ρ = some h') :
    t.eval ρ = some ((h' + x').sshiftRight' (s &&& 63) - x'.sshiftRight 63) := by
  unfold byMagic at hh
  split at hh
  · rename_i y m
    rw [Option.ite_none_right_eq_some] at hh
    obtain ⟨⟨rfl, hs⟩, hh⟩ := hh
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 hh
    obtain ⟨_, _, hy, hm, rfl⟩ := eval_op2.1 h1
    rw [hx] at hy; cases hy
    simp only [Term.eval, Option.some.injEq] at hm; subst hm
    refine eval_op2.2 ⟨x', d, hx, rfl, ?_⟩
    simp only [Env.e2, sdiv64, ite_eq_right (magic_ne hd), BitVec.sshiftRight', shift_small hs]
    exact (magic_ok hd x').symm
  · simp at hh

theorem mkSub_eval {ρ : Rho E} {a b t : Term} {u v : W} (h : mkSub a b = some t) (ha : a.eval ρ = some u) (hb : b.eval ρ = some v) :
    t.eval ρ = some (u - v) := by
  unfold mkSub at h
  split at h
  · rename_i p q s x w
    obtain ⟨_, _, hpq, hs, rfl⟩ := eval_op2.1 ha
    obtain ⟨p', q', hp, hq, rfl⟩ := eval_op2.1 hpq
    obtain ⟨x', _, hx, hw, rfl⟩ := eval_op2.1 hb
    simp only [Term.eval, Option.some.injEq] at hs hw
    subst hs hw
    split at h
    · simp at h
    · rename_i hw; have hw := Decidable.not_not.1 hw; subst hw
      split at h
      · rename_i hqx; subst hqx
        rw [hx] at hq; cases hq
        exact byMagic_eval h hx hp
      · split at h
        · rename_i hpx; subst hpx
          rw [hx] at hp; cases hp
          rw [byMagic_eval h hx hq]; simp only [Env.e2, BitVec.add_comm]; rfl
        · simp at h
  · simp at h

theorem isRem_eval {ρ : Rho E} {l r : Term} {c x y : W} (h : isRem l c r = true) (hc : c ≠ 0) (hl : l.eval ρ = some x) (hr : r.eval ρ = some y) :
    y = x - x.sdiv c * c := by
  simp only [isRem, beq_iff_eq] at h; subst h
  obtain ⟨_, _, h1, h2, rfl⟩ := eval_op2.1 hr
  obtain ⟨_, _, h3, h4, rfl⟩ := eval_op2.1 h2
  obtain ⟨_, _, h5, h6, rfl⟩ := eval_op2.1 h3
  rw [hl] at h1 h5; cases h1; cases h5
  simp only [Term.eval, Option.some.injEq] at h4 h6; subst h4 h6
  simp only [Env.e2, sdiv64, ite_eq_right hc]

theorem mkFloor_eval {ρ : Rho E} {a b t : Term} {u v : W} (h : mkFloor a b = some t) (ha : a.eval ρ = some u) (hb : b.eval ρ = some v) :
    t.eval ρ = some (u + v) := by
  unfold mkFloor at h
  split at h
  · rename_i l c r
    split at h
    · rename_i hr
      obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨rfl, h63⟩ := log2_ok hn
      obtain ⟨x, _, hx, h1, rfl⟩ := eval_op2.1 ha
      obtain ⟨y, _, hy, h2, rfl⟩ := eval_op2.1 hb
      simp only [Term.eval, Option.some.injEq] at h1 h2; subst h1 h2
      have e := isRem_eval hr (pow_ne h63) hx hy
      refine eval_op2.2 ⟨x, _, hx, rfl, ?_⟩
      simp only [Env.e2, sdiv64, ite_eq_right (pow_ne h63), BitVec.sshiftRight', and63_small n (by omega), e]
      exact ((floor_ok x h63).1).symm
    · simp at h
  · rename_i l x r c
    split at h
    · rename_i hr
      obtain ⟨h1, h2, h3⟩ := hr
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 h3
      obtain ⟨rfl, h63⟩ := log2_ok hn
      obtain ⟨m, _, hm, h4, rfl⟩ := eval_op2.1 hb
      obtain ⟨y, _, hy, h5, rfl⟩ := eval_op2.1 hm
      simp only [Term.eval, Option.some.injEq] at h4 h5; subst h4 h5
      rw [h1, ha] at hy; cases hy
      obtain ⟨x', _, hx, _, rfl⟩ := eval_op2.1 ha
      have e := isRem_eval h2 (pow_ne h63) hx (h1 ▸ ha)
      refine eval_op2.2 ⟨x', _, hx, rfl, ?_⟩
      rw [e]
      simp only [Env.e2]
      exact ((floor_ok x' h63).2).symm
    · simp at h
  · simp at h

theorem isRound_eval {ρ : Rho E} {x h : Term} {s x' h' : W} (hh : isRound x h s = true) (hx : x.eval ρ = some x') (h1 : h.eval ρ = some h') :
    (Term.op2 .sdiv x (.cst (1#64 <<< s.toNat))).eval ρ = some ((x' + h').sshiftRight' (s &&& 63)) := by
  unfold isRound at hh
  split at hh
  · rename_i y k
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hh
    obtain ⟨⟨⟨rfl, h2⟩, h3⟩, h4⟩ := hh
    obtain ⟨y', _, hy, hk, rfl⟩ := eval_op2.1 h1
    simp only [Term.eval, Option.some.injEq] at hk; subst hk
    have hs2 : ((64 - s) &&& 63).toNat = 64 - s.toNat := by
      have e : (64 - s).toNat = 64 - s.toNat := by rw [BitVec.toNat_sub, show (64 : W).toNat = 64 from rfl]; omega
      rw [BitVec.toNat_and, show (63 : W).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, e]; omega
    have hy' : y' >>> (64 - s.toNat) = x'.sshiftRight 63 >>> (64 - s.toNat) := by
      rcases h4 with rfl | ⟨rfl, rfl⟩
      · obtain ⟨_, _, h3, h4, rfl⟩ := eval_op2.1 hy
        rw [hx] at h3; cases h3
        simp only [Term.eval, Option.some.injEq] at h4; subst h4; rfl
      · rw [hx] at hy; cases hy
        apply BitVec.eq_of_toNat_eq
        have := x'.isLt
        show (x' >>> 63).toNat = (x'.sshiftRight 63 >>> 63).toNat
        rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, sign_toNat, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]; split <;> omega
    refine eval_op2.2 ⟨x', _, hx, rfl, ?_⟩
    simp only [Env.e2, sdiv64, BitVec.ushiftRight_eq', BitVec.sshiftRight', shift_small h3, hs2, hy']
    rw [shift_ok x' h2 h3]; exact ite_eq_right (pow_ne h3)
  · simp at hh

theorem mkSar_eval {ρ : Rho E} {a t : Term} {s u : W} (h : mkSar a s = some t) (ha : a.eval ρ = some u) :
    t.eval ρ = some (u.sshiftRight' (s &&& 63)) := by
  unfold mkSar at h
  split at h
  · obtain ⟨p', q', hp, hq, rfl⟩ := eval_op2.1 ha
    split at h
    · rename_i h1; cases h; exact isRound_eval h1 hp hq
    · split at h
      · rename_i h1; cases h
        rw [isRound_eval h1 hq hp]; simp only [Env.e2, BitVec.add_comm]
      · simp at h
  · simp at h

theorem mkLo_eval {ρ : Rho E} {s : String} {o : Int} {t : Term} {v : W} (h : t.eval ρ = some v) :
    (mkLo s o t).eval ρ = some (v - E.pageAddr s o + (E.symAddr s + BitVec.ofInt 64 o)) := by
  unfold mkLo
  split
  · rename_i h0; subst h0
    simp only [Term.eval, Option.some.injEq] at h ⊢
    rw [← h, BitVec.sub_self, BitVec.zero_add]
  · simp [Term.eval, h]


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
  case case1 ih | case2 ih | case3 ih | case4 ih | case5 ih =>
    obtain ⟨y, hy, rfl⟩ := eval_cmp0 h
    rw [ne0]; exact ih hy
  case case6 =>
    obtain ⟨y, hy, rfl⟩ := eval_cmp0 h
    refine ⟨_, eval_op2.2 ⟨y, 0, hy, rfl, rfl⟩, ?_⟩
    simp only [Env.e2, ne0, decide_eq_false_iff_not, eq0]; simp
  case case7 ih | case8 ih | case9 ih | case10 ih | case11 ih =>
    obtain ⟨y, hy, rfl⟩ := eval_cmp0 h
    obtain ⟨v', h1, h2⟩ := ih hy
    refine ⟨v', h1, ?_⟩
    rw [eq0, h2]
    exact not_eq_bool _ _
  case case12 =>
    exact ⟨v, h, by simp⟩
  case case13 | case14 | case15 | case16 => exact neg h
  case case18 m a b _ =>
    obtain ⟨x, y, hx, hy, rfl⟩ := eval_op2.1 h
    refine ⟨_, eval_op2.2 ⟨x, y, hx, hy, rfl⟩, ?_⟩
    simp only [Env.e2, mask_not, decide_eq_false_iff_not, b2w_ne]; cases m &&& (E.frel x y).bit != 0 <;> simp
  all_goals exact ⟨v, h, by simp⟩

/-! ### The operations with the rules for x86-64 -/

theorem e2_comm {o : Op2} (h : o.commutes = true) (a b : W) : E.e2 o a b = E.e2 o b a := by
  have ov : ∀ a b : W, a.smulOverflow b = b.smulOverflow a := fun a b => by simp only [BitVec.smulOverflow, Int.mul_comm]
  unfold Op2.commutes at h
  split at h <;> simp only [Env.e2, BitVec.add_comm, BitVec.mul_comm, smulh, BitVec.and_comm, BitVec.or_comm, BitVec.xor_comm, Cond.eval, ov a b] at h ⊢
  · exact E.fadd_comm a b
  · exact E.fmul_comm a b
  · simp only [BitVec.saddOverflow, Int.add_comm]
  · simp only [beq_dec, eq_comm]
  · simp only [bne, beq_dec, eq_comm]
  · simp at h

theorem ruled_eval {ρ : Rho E} {o : Op2} {a b : Term} {u v : W} (ha : a.eval ρ = some u) (hb : b.eval ρ = some v) :
    (ruled o a b).eval ρ = some (E.e2 o u v) := by
  have cst {w : W} (h : (Term.cst w).eval ρ = some v) : v = w := by simp only [Term.eval, Option.some.injEq] at h; exact h.symm
  unfold ruled
  split
  · rw [mkRel_eval _ ha hb]; simp only [Env.e2, mask_cond]
  · exact mkRel_eval _ ha hb
  · cases cst hb
    split
    · rename_i h; subst h; simp [Term.eval, Env.e2]
    · split
      · rename_i m x y
        split
        · rename_i h; subst h
          obtain ⟨z, w, hz, hw, rfl⟩ := eval_op2.1 ha
          simp only [Term.eval, Option.some.injEq] at hz; subst hz
          obtain ⟨x', y', hx, hy, rfl⟩ := eval_op2.1 hw
          refine eval_op2.2 ⟨x', y', hx, hy, ?_⟩
          simp only [Env.e2]; cases m &&& (E.frel x' y').bit != 0 <;> decide
        · exact mk2_eval ha hb
      · exact mk2_eval ha hb
  · split
    · rename_i h; subst h; rw [ha] at hb; cases hb; rw [ha]; simp [Env.e2]
    · exact mk2_eval ha hb
  · cases cst hb
    split
    · rename_i h; subst h; simp [Term.eval, Env.e2]
    · split
      · rename_i h; subst h; rw [ha]; simp only [Env.e2]; congr 1; exact (BitVec.mul_one u).symm
      · exact mk2_eval ha hb
  · cases cst hb
    split
    · rename_i h; subst h; simp [Term.eval, Env.e2, sdiv64]
    · split
      · rename_i h; subst h; rw [ha]; simp only [Env.e2, sdiv64]; congr 1
        rw [ite_eq_right (by decide)]; apply BitVec.eq_of_toInt_eq
        rw [sdiv_toInt _ _ (by decide), show (1 : W).toInt = 1 by decide, Int.tdiv_one]
      · split
        · rename_i h; subst h; rw [mk2_eval ha hb]; simp only [Env.e2]; congr 1; exact small_ok u _ (by decide)
        · exact mk2_eval ha hb
  · cases cst hb
    cases h : mkSar a _ with
    | none => exact mk2_eval (o := .sar) ha hb
    | some t => exact mkSar_eval h ha
  · split
    · rename_i h; subst h; rw [ha] at hb; cases hb; simp [Term.eval, Env.e2]
    · cases h : mkSub a b with
      | none => exact mk2_eval (o := .sub) ha hb
      | some t => exact mkSub_eval h ha hb
  · split
    · rename_i h; exact mkFloor_eval h ha hb
    · rename_i h _; rw [mkFloor_eval h hb ha]; simp only [Env.e2, BitVec.add_comm]
    · exact mk2_eval ha hb
  · exact mk2_eval ha hb

theorem mkOrd_eval {ρ : Rho E} {o : Op2} {a b : Term} {u v : W} (ha : a.eval ρ = some u) (hb : b.eval ρ = some v) :
    (mkOrd o a b).eval ρ = some (E.e2 o u v) := by
  unfold mkOrd
  split
  · rename_i h; rw [ruled_eval hb ha, e2_comm (Bool.and_eq_true_iff.1 h).1]
  · exact ruled_eval ha hb

theorem mkOp2_eval {ρ : Rho E} {o : Op2} {a b : Term} {u v : W} (ha : a.eval ρ = some u) (hb : b.eval ρ = some v) :
    (mkOp2 o a b).eval ρ = some (E.e2 o u v) := by
  unfold mkOp2
  split
  · simp only [Term.eval, Option.some.injEq] at ha hb; subst ha hb; rfl
  · rw [mkOrd_eval (mkOrd_eval ha hb) (mkOrd_eval (mkOrd_eval ha hb) (v := 63) rfl)]
    simp only [Env.e2, ovf_mul]; rfl
  · exact mkOrd_eval ha hb

theorem mkFlag_eval {ρ : Rho E} {cc : Nat} {f : Term} {v : W} (h : f.eval ρ = some v) : (mkFlag cc f).eval ρ = some (b2w (xHolds cc v)) := by
  have rest : (Term.op1 (.xflag cc) f).eval ρ = some (b2w (xHolds cc v)) := eval_op1.2 ⟨v, h, rfl⟩
  unfold mkFlag
  split
  · obtain ⟨x, y, hx, hy, rfl⟩ := eval_op2.1 h
    have ho := xflag_ovf x y (E.f2 .xfSub x y)
    split
    · rw [mkOp2_eval hx hy]; simp only [Env.e2, ho.2.1]
    · refine eval_op2.2 ⟨_, 0, mkOp2_eval hx hy, rfl, ?_⟩
      simp only [Env.e2, ho.2.2.2]; cases x.ssubOverflow y <;> decide
    · split
      · rename_i hc; rw [mkOp2_eval hx hy]; simp only [Env.e2, xflag_sub _ _ _ hc]; rfl
      · rename_i hc; rw [mkOp2_eval hy hx]; simp only [Env.e2, xflag_sub _ _ _ hc]; rfl
      · exact rest
  · split
    · rename_i h0; subst h0
      obtain ⟨x, y, hx, hy, rfl⟩ := eval_op2.1 h
      rw [mkOp2_eval hx hy]; simp only [Env.e2, (xflag_ovf x y _).1]
    · exact rest
  · split
    · rename_i h0; subst h0
      obtain ⟨x, y, hx, hy, rfl⟩ := eval_op2.1 h
      rw [mkOp2_eval hx hy]; simp only [Env.e2, (xflag_ovf x y _).2.2.1]
    · exact rest
  · split
    · rename_i hm
      obtain ⟨x, y, hx, hy, rfl⟩ := eval_op2.1 h
      rw [mkRel_eval _ hx hy]; simp only [Env.e2, xflag_rel _ _ hm]
    · exact rest
  · exact rest

theorem mkOp1_eval {ρ : Rho E} {o : Op1} {a : Term} {v : W} (h : a.eval ρ = some v) : (mkOp1 o a).eval ρ = some (E.e1 o v) := by
  unfold mkOp1
  split
  · exact h
  · exact mkFlag_eval h
  · exact mkOp2_eval h rfl
  · exact mkOp2_eval h rfl
  · have h1 := mk1_eval (o := o) h
    split
    · rename_i h2; rw [h2] at h1
      obtain ⟨x, y, hx, hy, h3⟩ := eval_op2.1 h1
      rw [mkOp2_eval hx hy, h3]
    · exact h1

theorem eval_op3 {ρ : Rho E} {o a b c v} :
    (Term.op3 o a b c).eval ρ = some v ↔ ∃ x y z, a.eval ρ = some x ∧ b.eval ρ = some y ∧ c.eval ρ = some z ∧ E.e3 o x y z = v := by
  simp [Term.eval, Option.bind_eq_some_iff]

local macro "words" : tactic => `(tactic|
  (apply BitVec.eq_of_toNat_eq; simp only [Cond.eval, sle_dec, slt_dec, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]; (repeat' split) <;> omega))

theorem selNorm_eval {ρ : Rho E} {u a b : Term} {u' a' b' : W} (hu : u.eval ρ = some u') (ha : a.eval ρ = some a') (hb : b.eval ρ = some b') :
    (selNorm u a b).eval ρ = some (if u' ≠ 0 then a' else b') := by
  have rest : (Term.op3 .sel u a b).eval ρ = some (if u' ≠ 0 then a' else b') := eval_op3.2 ⟨_, _, _, hu, ha, hb, rfl⟩
  have pick {p q r s : Term} {p' q' r' s' : W} (hp : p.eval ρ = some p') (hq : q.eval ρ = some q') (hr : r.eval ρ = some r') (hs : s.eval ρ = some s') :
      (Term.op3 .sel (.op2 (.cmp .lt) p q) r s).eval ρ = some (if p'.slt q' then r' else s') := by
    refine eval_op3.2 ⟨_, _, _, eval_op2.2 ⟨_, _, hp, hq, rfl⟩, hr, hs, ?_⟩
    simp only [Env.e3, Env.e2, b2w_ne, Cond.eval]
  unfold selNorm
  split
  · simp only [Term.eval, Option.some.injEq] at hu; subst hu
    split
    · exact ha
    · exact hb
  · rename_i r x y
    obtain ⟨x', y', hx, hy, rfl⟩ := eval_op2.1 hu
    split
    · rename_i hr
      split
      · rename_i h; obtain ⟨rfl, rfl⟩ := h
        rw [hx] at ha; cases ha; rw [hy] at hb; cases hb
        split
        · rw [pick hy hx hy hx]; simp only [Env.e2, b2w_ne]; congr 1; rcases hr with rfl | rfl <;> words
        · rw [pick hx hy hx hy]; simp only [Env.e2, b2w_ne]; congr 1; rcases hr with rfl | rfl <;> first | rfl | words
      · split
        · rename_i h; obtain ⟨rfl, rfl⟩ := h
          rw [hy] at ha; cases ha; rw [hx] at hb; cases hb
          split
          · rw [pick hy hx hx hy]; simp only [Env.e2, b2w_ne]; congr 1; rcases hr with rfl | rfl <;> words
          · rw [pick hx hy hy hx]; simp only [Env.e2, b2w_ne]; congr 1; rcases hr with rfl | rfl <;> first | rfl | words
        · exact rest
    · exact rest
  · exact rest

theorem mkSel_eval {ρ : Rho E} {c a b : Term} {c' a' b' : W} (hc : c.eval ρ = some c') (ha : a.eval ρ = some a') (hb : b.eval ρ = some b') :
    (mkSel c a b).eval ρ = some (if c' ≠ 0 then a' else b') := by
  obtain ⟨u, hu, h⟩ := normCond_eval c hc
  unfold mkSel
  split
  · rename_i h1; rw [selNorm_eval hu ha hb]; rw [h1, decide_eq_true_iff] at h; simp only [h]
  · rename_i h1; rw [selNorm_eval hu hb ha]; rw [Bool.not_eq_true] at h1; rw [h1, decide_eq_false_iff_not] at h
    by_cases h0 : u = 0 <;> simp_all

theorem mk3_eval {ρ : Rho E} {o : Op3} {a b c : Term} {x y z : W} (ha : a.eval ρ = some x) (hb : b.eval ρ = some y) (hc : c.eval ρ = some z) :
    (mk3 o a b c).eval ρ = some (E.e3 o x y z) := by
  have neg {t : Term} {v : W} (h : t.eval ρ = some v) : (mkOp2 .xor t (.cst minInt)).eval ρ = some (v ^^^ minInt) := mkOp2_eval h rfl
  have rest (o : Op3) : (Term.op3 o a b c).eval ρ = some (E.e3 o x y z) := eval_op3.2 ⟨_, _, _, ha, hb, hc, rfl⟩
  have sign (h : a = mkOp2 .sar b (.cst 63)) : x = y.sshiftRight 63 := by
    have : (mkOp2 .sar b (.cst 63)).eval ρ = some (E.e2 .sar y 63) := mkOp2_eval hb rfl
    rw [← h, ha] at this; cases this; rfl
  unfold mk3
  split
  · exact mkSel_eval ha hb hc
  · exact eval_op3.2 ⟨_, _, _, neg ha, hb, hc, rfl⟩
  · exact eval_op3.2 ⟨_, _, _, ha, hb, neg hc, rfl⟩
  · exact eval_op3.2 ⟨_, _, _, neg ha, hb, neg hc, rfl⟩
  · split
    · rename_i h; rw [mkOp2_eval hb hc, sign h]; simp only [Env.e2, Env.e3, idiv_ok]
    · exact rest _
  · split
    · rename_i v
      simp only [Term.eval, Option.some.injEq] at hc; subst hc
      split
      · rename_i h; rw [sign h.1]; simp only [Term.eval, Env.e3, idiv_runs y v h.2.1 h.2.2]; rfl
      · exact rest _
    · exact rest _
  · exact rest _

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
    exact mkOp1_eval (ih ha)
  | op2 o a b iha ihb =>
    intro t' h
    simp only [subst, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    exact mkOp2_eval (iha ha) (ihb hb)
  | op3 o a b c iha ihb ihc =>
    intro t' h
    simp only [subst, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a', ha, b', hb, c', hc, rfl⟩ := h
    exact mk3_eval (iha ha) (ihb hb) (ihc hc)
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

end Zepto
