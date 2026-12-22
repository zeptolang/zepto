import Zepto.Simp
/-! Division on x86-64: a multiplication or a shift instead of `idiv`, and what `idiv` itself does. All for every value of 64 bits. -/
namespace Zepto

theorem tdiv_cases (x d : Int) : x.tdiv d = if 0 ≤ x then x / d else -(-x / d) := by
  split
  · rename_i h; exact Int.tdiv_eq_ediv_of_nonneg h
  · rename_i h
    rw [← Int.tdiv_eq_ediv_of_nonneg (by omega : 0 ≤ -x), Int.neg_tdiv, Int.neg_neg]

/-- The multiplication with M, a little more than p / D, and the division by p that shifts do. -/
theorem magic_int {X M D p e : Int} (hD : 0 < D) (hM : 0 < M) (hp : 0 < p) (h1 : p < M * D) (h2 : M * D ≤ p + e) (he : 2 ^ 63 * e ≤ p)
    (h0 : 0 ≤ e) (hX : -2 ^ 63 ≤ X) (hX' : X < 2 ^ 63) : X * M / p - X / 2 ^ 63 = X.tdiv D := by
  rw [tdiv_cases]
  split
  · rename_i h
    have hq := Int.ediv_mul_le X (Int.ne_of_gt hD)
    have hr := Int.lt_ediv_add_one_mul_self X hD
    have h3 : 0 ≤ X / D := Int.ediv_nonneg h (Int.le_of_lt hD)
    generalize X / D = q at *
    have : X * M / p = q := by
      rw [Int.ediv_eq_iff_of_pos hp]
      constructor
      · -- q * p ≤ q * (M * D) ≤ X * M
        have a := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt h1) h3
        have b := Int.mul_le_mul_of_nonneg_right hq (Int.le_of_lt hM)
        have c : q * (M * D) = q * D * M := by rw [Int.mul_assoc, Int.mul_comm M D]
        omega
      · -- X * (M * D) ≤ X * p + X * e < (X + 1) * p ≤ (q + 1) * D * p
        have a := Int.mul_le_mul_of_nonneg_left h2 h
        have b : X * e < p := by
          rcases Int.lt_or_eq_of_le h0 with h0 | h0
          · exact Int.lt_of_lt_of_le (Int.mul_lt_mul_of_pos_right hX' h0) he
          · rw [← h0]; simpa using hp
        have c := Int.mul_le_mul_of_nonneg_right (Int.add_one_le_of_lt hr) (Int.le_of_lt hp)
        rw [Int.mul_add] at a
        rw [Int.add_mul, Int.one_mul] at c
        have d : (X * M) * D < (q * p + p) * D := by
          have e1 : (X * M) * D = X * (M * D) := Int.mul_assoc ..
          have e2 : (q * p + p) * D = (q + 1) * D * p := by
            rw [Int.mul_right_comm, Int.add_mul q 1 p, Int.one_mul]
          omega
        exact Int.lt_of_mul_lt_mul_right d (Int.le_of_lt hD)
    omega
  · rename_i h
    obtain ⟨n, rfl⟩ : ∃ n, X = -n := ⟨-X, by omega⟩
    rw [Int.neg_neg]
    have hq := Int.ediv_mul_le n (Int.ne_of_gt hD)
    have hr := Int.lt_ediv_add_one_mul_self n hD
    have h3 : 0 ≤ n / D := Int.ediv_nonneg (by omega) (Int.le_of_lt hD)
    generalize n / D = q at *
    have hn : 0 < n := by omega
    have : -n * M / p = -q - 1 := by
      rw [Int.ediv_eq_iff_of_pos hp, Int.neg_mul]
      constructor
      · -- n * (M * D) ≤ n * p + n * e ≤ (n + 1) * p ≤ (q + 1) * D * p
        have a := Int.mul_le_mul_of_nonneg_left h2 (Int.le_of_lt hn)
        have b : n * e ≤ p := Int.le_trans (Int.mul_le_mul_of_nonneg_right (by omega) h0) he
        have c := Int.mul_le_mul_of_nonneg_right (Int.add_one_le_of_lt hr) (Int.le_of_lt hp)
        rw [Int.mul_add] at a
        rw [Int.add_mul, Int.one_mul] at c
        have d : (n * M) * D ≤ (q * p + p) * D := by
          have e1 : (n * M) * D = n * (M * D) := Int.mul_assoc ..
          have e2 : (q * p + p) * D = (q + 1) * D * p := by
            rw [Int.mul_right_comm, Int.add_mul q 1 p, Int.one_mul]
          omega
        have := Int.le_of_mul_le_mul_right d hD
        have e3 : (-q - 1) * p = -(q * p + p) := by rw [Int.sub_mul, Int.neg_mul]; omega
        omega
      · -- q * p < n * M
        have : q * p < n * M := by
          rcases Int.lt_or_eq_of_le h3 with h3 | h3
          · have a := Int.mul_lt_mul_of_pos_left h1 h3
            have b := Int.mul_le_mul_of_nonneg_right hq (Int.le_of_lt hM)
            have c : q * (M * D) = q * D * M := by rw [Int.mul_assoc, Int.mul_comm M D]
            omega
          · rw [← h3, Int.zero_mul]; exact Int.mul_pos hn hM
        have e3 : (-q - 1) * p = -(q * p + p) := by rw [Int.sub_mul, Int.neg_mul]; omega
        omega
    omega

theorem smulh_toInt (a b : W) : (smulh a b).toInt = a.toInt * b.toInt / 2 ^ 64 := by
  have ha := a.toInt_lt; have ha' := a.le_toInt; have hb := b.toInt_lt; have hb' := b.le_toInt
  have hP : (a.toInt * b.toInt).natAbs ≤ 2 ^ 63 * 2 ^ 63 := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul (by omega) (by omega)
  have hw : (a.signExtend 128 * b.signExtend 128).toInt = a.toInt * b.toInt := by
    rw [BitVec.toInt_mul, BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_signExtend_of_le (by omega)]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have hs : ((a.signExtend 128 * b.signExtend 128).sshiftRight 64).toInt = a.toInt * b.toInt / 2 ^ 64 := by
    rw [BitVec.toInt_sshiftRight, hw, Int.shiftRight_eq_div_pow]; rfl
  unfold smulh
  generalize (a.signExtend 128 * b.signExtend 128).sshiftRight 64 = X at hs
  generalize a.toInt * b.toInt = P at *
  rw [BitVec.toInt_setWidth, Int.bmod_def]
  rw [BitVec.toInt_eq_toNat_cond] at hs
  have := X.isLt
  split at hs <;> split <;> omega

theorem sar_toInt (x : W) (n : Nat) : (x.sshiftRight n).toInt = x.toInt / 2 ^ n := by
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]; rfl

theorem sdiv_toInt (x d : W) (h : d ≠ -1) : (x.sdiv d).toInt = x.toInt.tdiv d.toInt := BitVec.toInt_sdiv_of_ne_or_ne x d (.inr h)

theorem pow_pos' (n : Nat) : (0 : Int) < 2 ^ n := Int.pow_pos (by decide)

/-- `x86_magic`: the high half of a product instead of a division by d. -/
theorem magic_ok {m d : W} {s : Nat} (h : magic? m s = some d) (x : W) : ((smulh x m + x).sshiftRight s) - x.sshiftRight 63 = x.sdiv d := by
  simp only [magic?, Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨⟨hs, hm, hd, h1, h2⟩, rfl⟩ := h
  generalize (2 ^ (64 + s) + m.toNat - 1) / m.toNat = D at *
  have hx := x.toInt_lt; have hx' := x.le_toInt
  have hml := m.isLt
  have hdn : (BitVec.ofNat 64 D).toNat = D := by rw [BitVec.toNat_ofNat]; omega
  have hdi : (BitVec.ofNat 64 D).toInt = D := by rw [BitVec.toInt_eq_toNat_of_lt (by omega), hdn]
  have hne : BitVec.ofNat 64 D ≠ -1 := by
    intro h; rw [h] at hdi; have : (-1 : W).toInt = -1 := by decide
    omega
  have hmi : m.toInt = m.toNat - 2 ^ 64 := by rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  have hD : 0 < D := by
    rcases Nat.eq_zero_or_pos D with h0 | h0
    · subst h0; simp at h1
    · exact h0
  -- the product without its low half
  have hM : (0 : Int) < m.toNat := by omega
  have hq : (smulh x m + x).toInt = x.toInt * m.toNat / 2 ^ 64 := by
    rw [BitVec.toInt_add, smulh_toInt, hmi, Int.mul_sub]
    have e : x.toInt * m.toNat - x.toInt * 2 ^ 64 = x.toInt * m.toNat + (-x.toInt) * 2 ^ 64 := by rw [Int.neg_mul]; omega
    rw [e, Int.add_mul_ediv_right _ _ (by decide)]
    have b1 : -(2 ^ 63 * 2 ^ 64 : Int) ≤ x.toInt * m.toNat := by
      have := Int.mul_le_mul_of_nonneg_right hx' (Int.le_of_lt hM)
      have h' : (-2 ^ 63 : Int) * 2 ^ 64 ≤ -2 ^ 63 * m.toNat := by omega
      omega
    have b2 : x.toInt * m.toNat < 2 ^ 63 * 2 ^ 64 := by
      have := Int.mul_lt_mul_of_pos_right hx hM
      omega
    generalize x.toInt * m.toNat = P at *
    have : P / 2 ^ 64 + -x.toInt + x.toInt = P / 2 ^ 64 := by omega
    rw [this]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have hp : (2 : Int) ^ 64 * 2 ^ s = ((2 ^ (64 + s) : Nat) : Int) := by
    rw [Int.natCast_pow, Int.pow_add]; rfl
  have main := magic_int (X := x.toInt) (M := m.toNat) (D := D) (p := ((2 ^ (64 + s) : Nat) : Int)) (e := ((2 ^ (s + 1) : Nat) : Int))
    (by omega) hM (by have := Nat.pow_pos (n := 64 + s) (show 0 < 2 by decide); omega) (by exact_mod_cast h1) (by exact_mod_cast h2)
    (by have : 2 ^ 63 * 2 ^ (s + 1) = 2 ^ (64 + s) := by rw [← Nat.pow_add]; congr 1; omega
        exact_mod_cast Nat.le_of_eq this) (by omega) hx' hx
  apply BitVec.eq_of_toInt_eq
  rw [sdiv_toInt _ _ hne, hdi, ← main, BitVec.toInt_sub, sar_toInt, sar_toInt, hq, Int.ediv_ediv_of_nonneg (by decide), hp]
  rw [main]
  have b : (x.toInt.tdiv D).natAbs ≤ x.toInt.natAbs := by rw [Int.natAbs_tdiv]; exact Nat.div_le_self ..
  have : (x.toInt.tdiv D) ≠ 2 ^ 63 := by
    intro h; rw [tdiv_cases] at h
    split at h
    · have := Int.ediv_le_self (D : Int) (show 0 ≤ x.toInt by assumption); omega
    · have := Int.ediv_nonneg (a := -x.toInt) (b := D) (by omega) (by omega); omega
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-- The quotient by 2^s: 2^s - 1 is added to a negative number, then the shift. -/
theorem shift_ok (x : W) {s : Nat} (h0 : 0 < s) (h : s < 63) :
    (x + x.sshiftRight 63 >>> (64 - s)).sshiftRight s = x.sdiv (1#64 <<< s) := by
  have hx := x.toInt_lt; have hx' := x.le_toInt
  have hlt : 2 ^ s < 2 ^ 63 := Nat.pow_lt_pow_right (by decide) h
  have hd : (1#64 <<< s).toNat = 2 ^ s := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (1#64).toNat = 1 from rfl, Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
  have hdi : (1#64 <<< s).toInt = (2 : Int) ^ s := by rw [BitVec.toInt_eq_toNat_of_lt (by omega), hd, Int.natCast_pow]; rfl
  have hp : (2 : Int) ^ s = ((2 ^ s : Nat) : Int) := by rw [Int.natCast_pow]; rfl
  have hne : 1#64 <<< s ≠ -1 := by
    intro h; rw [h] at hdi; have : (-1 : W).toInt = -1 := by decide
    omega
  have h1 : 0 < 2 ^ s := Nat.pow_pos (by decide)
  apply BitVec.eq_of_toInt_eq
  rw [sdiv_toInt _ _ hne, hdi, sar_toInt, tdiv_cases]
  by_cases hn : 0 ≤ x.toInt
  · have e : x.sshiftRight 63 = 0 := by
      apply BitVec.eq_of_toInt_eq; rw [sar_toInt]; show _ = (0 : Int); omega
    rw [ite_eq_left hn, e, show x + (0 : W) >>> (64 - s) = x by simp]
  · have e : x.sshiftRight 63 = -1 := by
      apply BitVec.eq_of_toInt_eq; rw [sar_toInt]; show _ = (-1 : Int); omega
    have e1 : ((-1 : W) >>> (64 - s)).toNat = 2 ^ s - 1 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show (-1 : W).toNat = 2 ^ 64 - 1 from rfl]
      have : 2 ^ 64 = 2 ^ s * 2 ^ (64 - s) := by rw [← Nat.pow_add]; congr 1; omega
      rw [this]
      have h2 : 0 < 2 ^ (64 - s) := Nat.pow_pos (by decide)
      rw [Nat.mul_comm, Nat.mul_sub_div _ _ _ (by rw [Nat.mul_comm]; omega)]; simp
    have e2 : ((-1 : W) >>> (64 - s)).toInt = 2 ^ s - 1 := by rw [BitVec.toInt_eq_toNat_of_lt (by omega), e1]; omega
    rw [ite_eq_right hn, e, BitVec.toInt_add, e2, Int.bmod_eq_of_le (by omega) (by omega), hp]
    generalize 2 ^ s = p at *
    rw [Int.ediv_eq_iff_of_pos (by omega)]
    have a := Int.ediv_mul_le (-x.toInt) (b := (p : Int)) (by omega)
    have b := Int.lt_ediv_add_one_mul_self (-x.toInt) (b := (p : Int)) (by omega)
    rw [Int.add_mul] at b
    rw [Int.neg_mul]
    omega

/-- `l // c` for c = 2^n: the quotient toward zero, less one if the rest is negative. -/
theorem floor_ok (l : W) {n : Nat} (h : n < 63) :
    l.sdiv (1#64 <<< n) + (l - l.sdiv (1#64 <<< n) * (1#64 <<< n)).sshiftRight 63 = l.sshiftRight n ∧
    (l - l.sdiv (1#64 <<< n) * (1#64 <<< n)) + ((l - l.sdiv (1#64 <<< n) * (1#64 <<< n)).sshiftRight 63 &&& (1#64 <<< n)) = l &&& (1#64 <<< n - 1) := by
  have hx := l.toInt_lt; have hx' := l.le_toInt
  have hlt : 2 ^ n < 2 ^ 63 := Nat.pow_lt_pow_right (by decide) h
  have hd : (1#64 <<< n).toNat = 2 ^ n := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (1#64).toNat = 1 from rfl, Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
  have h1 : 0 < 2 ^ n := Nat.pow_pos (by decide)
  have hdi : (1#64 <<< n).toInt = ((2 ^ n : Nat) : Int) := by rw [BitVec.toInt_eq_toNat_of_lt (by omega), hd]
  have hne : 1#64 <<< n ≠ -1 := by
    intro h; rw [h] at hdi; have : (-1 : W).toInt = -1 := by decide
    omega
  have hs : (l.sshiftRight n).toInt = l.toInt / ((2 ^ n : Nat) : Int) := by rw [sar_toInt, Int.natCast_pow]; rfl
  have ha : (l &&& (1#64 <<< n - 1)).toNat = l.toNat % 2 ^ n := by
    rw [BitVec.toNat_and, show (1#64 <<< n - 1).toNat = 2 ^ n - 1 by rw [BitVec.toNat_sub, hd]; simp; omega, Nat.and_two_pow_sub_one_eq_mod]
  have hq : (l.sdiv (1#64 <<< n)).toInt = l.toInt.tdiv ((2 ^ n : Nat) : Int) := by rw [sdiv_toInt _ _ hne, hdi]
  have hdvd : 2 ^ n ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
  have hr : l.toInt % ((2 ^ n : Nat) : Int) = ((l.toNat % 2 ^ n : Nat) : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]; split
    · rfl
    · rw [Int.sub_emod, Int.emod_eq_zero_of_dvd (Int.natCast_dvd_natCast.2 hdvd)]; simp
  generalize l.sdiv (1#64 <<< n) = Q at *
  generalize 1#64 <<< n = C at *
  generalize 2 ^ n = p at *
  have hp : (0 : Int) < p := by omega
  -- the rest R has the sign of l and is smaller than p
  have hR : (l - Q * C).toInt = l.toInt - l.toInt.tdiv p * p ∧ l.toInt.tdiv p + (if l.toInt - l.toInt.tdiv p * p < 0 then -1 else 0) = l.toInt / p ∧
      -p < l.toInt - l.toInt.tdiv p * p ∧ l.toInt - l.toInt.tdiv p * p < p ∧
      l.toInt - l.toInt.tdiv p * p + (if l.toInt - l.toInt.tdiv p * p < 0 then (p : Int) else 0) = l.toInt % p := by
    rw [BitVec.toInt_sub, BitVec.toInt_mul, hq, hdi, Int.sub_bmod_bmod]
    have e := Int.emod_def l.toInt p
    have e' := Int.mul_comm (p : Int) (l.toInt / p)
    have a := Int.ediv_mul_le l.toInt (Int.ne_of_gt hp)
    have b := Int.lt_ediv_add_one_mul_self l.toInt hp
    have a' := Int.ediv_mul_le (-l.toInt) (Int.ne_of_gt hp)
    have b' := Int.lt_ediv_add_one_mul_self (-l.toInt) hp
    rw [Int.add_mul, Int.one_mul] at b b'
    rw [tdiv_cases]
    split
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      exact ⟨Int.bmod_eq_of_le (by omega) (by omega), by omega, by omega, by omega, by omega⟩
    · rename_i hn
      rw [Int.neg_mul]
      refine ⟨Int.bmod_eq_of_le (by omega) (by omega), ?_, by omega, by omega, ?_⟩
      · split
        · symm; rw [Int.ediv_eq_iff_of_pos hp, Int.add_mul, Int.neg_mul]; omega
        · symm; rw [Int.ediv_eq_iff_of_pos hp, Int.add_mul, Int.neg_mul]; omega
      · have hm := Int.emod_nonneg l.toInt (Int.ne_of_gt hp)
        have hm' := Int.emod_lt_of_pos l.toInt hp
        split
        · have : l.toInt / p = -(-l.toInt / p) - 1 := by rw [Int.ediv_eq_iff_of_pos hp, Int.sub_mul, Int.neg_mul]; omega
          rw [e, e', this, Int.sub_mul, Int.neg_mul]; omega
        · have : l.toInt / p = -(-l.toInt / p) := by rw [Int.ediv_eq_iff_of_pos hp, Int.neg_mul]; omega
          rw [e, e', this, Int.neg_mul]; omega
  obtain ⟨h2, h3, h4, h5, h6⟩ := hR
  rw [← h2] at h3 h4 h5 h6
  generalize l - Q * C = R at *
  have hs63 : R.sshiftRight 63 = if R.toInt < 0 then -1 else 0 := by
    apply BitVec.eq_of_toInt_eq; rw [sar_toInt]; split
    · show _ = (-1 : Int); omega
    · show _ = (0 : Int); omega
  have hC := C.toInt_lt
  constructor
  · apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_add, hq, hs, ← h3, hs63]
    have : (if R.toInt < 0 then -1 else 0 : W).toInt = if R.toInt < 0 then -1 else 0 := by split <;> rfl
    rw [this, h3]
    have b1 : -2 ^ 63 ≤ l.toInt / p := Int.le_ediv_of_mul_le hp (by omega)
    have b2 : l.toInt / p < 2 ^ 63 := Int.ediv_lt_of_lt_mul hp (by omega)
    exact Int.bmod_eq_of_le (by omega) (by omega)
  · apply BitVec.eq_of_toInt_eq
    have hm := Int.emod_nonneg l.toInt (Int.ne_of_gt hp)
    have hm' := Int.emod_lt_of_pos l.toInt hp
    have e1 : (l &&& (C - 1)).toInt = l.toInt % p := by rw [BitVec.toInt_eq_toNat_of_lt (by omega), ha, hr]
    have e2 : (R.sshiftRight 63 &&& C).toInt = if R.toInt < 0 then (p : Int) else 0 := by
      rw [hs63]; split
      · rw [show (-1 : W) = BitVec.allOnes 64 from rfl, BitVec.allOnes_and, hdi]
      · rw [show (0 : W) = 0#64 from rfl, BitVec.zero_and]; rfl
    rw [BitVec.toInt_add, e1, e2, h6]
    exact Int.bmod_eq_of_le (by omega) (by omega)

theorem sign_toNat (x : W) : (x.sshiftRight 63).toNat = if 2 ^ 63 ≤ x.toNat then 2 ^ 64 - 1 else 0 := by
  have h := sar_toInt x 63
  have := x.isLt; have := (x.sshiftRight 63).isLt
  simp only [BitVec.toInt_eq_toNat_cond] at h
  split <;> split at h <;> split at h <;> omega

/-- `idiv` after `cqo`, which makes rdx the sign of rax. -/
theorem quot_sign (x d : W) : quot (x.sshiftRight 63) x d = x.toInt.tdiv d.toInt := by
  have : x.sshiftRight 63 ++ x = x.signExtend 128 := by
    apply BitVec.eq_of_toNat_eq
    have := x.isLt
    rw [BitVec.toNat_append, BitVec.toNat_signExtend, sign_toNat, BitVec.msb_eq_decide x]
    simp only [decide_eq_true_eq, BitVec.toNat_setWidth]
    rw [← Nat.shiftLeft_add_eq_or_of_lt this, Nat.shiftLeft_eq]
    split <;> omega
  rw [quot, this, BitVec.toInt_signExtend_of_le (by omega)]

theorem idiv_ok (x d : W) : BitVec.ofInt 64 (quot (x.sshiftRight 63) x d) = sdiv64 x d := by
  rw [quot_sign, sdiv64]
  split
  · rename_i h; subst h; simp
  · apply BitVec.eq_of_toInt_eq; rw [BitVec.toInt_ofInt, BitVec.toInt_sdiv]

theorem idiv_runs (x d : W) (h : d ≠ 0) (h' : d ≠ -1) : divBad (x.sshiftRight 63) x d = false := by
  have hx := x.toInt_lt; have hx' := x.le_toInt
  have h2 := sdiv_toInt x d h'
  have a := (x.sdiv d).toInt_lt; have b := (x.sdiv d).le_toInt
  simp only [divBad, quot_sign, Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
  exact ⟨⟨h, by omega⟩, by omega⟩

theorem sdiv_neg_one (x : W) : x.sdiv (-1#64) = -x := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sdiv, show (-1#64).toInt = -1 by decide, Int.tdiv_neg, Int.tdiv_one, BitVec.toInt_neg]

/-- For the divisors 0 and -1 the generator multiplies. -/
theorem small_ok (x d : W) (h : ¬ (1 : W).ult (d + 1)) : x * d = sdiv64 x d := by
  have : d = 0 ∨ d = -1 := by
    have := d.isLt
    simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_add, show BitVec.toNat (1 : W) = 1 from rfl] at h
    by_cases h0 : d.toNat = 0
    · exact .inl (BitVec.eq_of_toNat_eq h0)
    · exact .inr (BitVec.eq_of_toNat_eq (by show d.toNat = 18446744073709551615; omega))
  rcases this with rfl | rfl
  · simp [sdiv64]
  · rw [sdiv64, ite_eq_right (by decide), show (-1 : W) = -1#64 from rfl, _root_.Zepto.sdiv_neg_one, BitVec.mul_neg, BitVec.mul_one]

end Zepto
