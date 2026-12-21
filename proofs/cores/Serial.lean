import Hist
/-!
# The sections run as if one after another
-/
namespace Cores
variable {R D L O : Type}

/-- The one-thread server: the sections run one after another from the tables `d` and leave `d'`; each gives what is written
in it. -/
def Serial (p : Prog R D L O) (d : D) : List (Exec R L O) → D → Prop
  | [], d' => d = d'
  | e :: es, d' =>
    (p.sect e.r e.l d e.t).out = e.out ∧ (p.sect e.r e.l d e.t).next = e.next ∧ (p.sect e.r e.l d e.t).new.isSome = e.changed ∧
      Serial p ((p.sect e.r e.l d e.t).new.getD d) es d'

variable {p : Prog R D L O}

theorem Serial.append {a b : List (Exec R L O)} {d d' : D} : Serial p d (a ++ b) d' ↔ ∃ m, Serial p d a m ∧ Serial p m b d' := by
  induction a generalizing d with
  | nil => simp [Serial]
  | cons e a ih => simp only [List.cons_append, Serial, ih]; grind

theorem Serial.eq {a : List (Exec R L O)} {d m m' : D} (h : Serial p d a m) (h' : Serial p d a m') : m = m' := by
  induction a generalizing d with
  | nil => simp_all [Serial]
  | cons e a ih => simp only [Serial] at h h'; exact ih h.2.2.2 h'.2.2.2

/-- The tables after `k` changes are what the sections up to there leave. -/
def SerialOk (p : Prog R D L O) (d₀ : D) (s : St R D L O) : Prop := ∀ k g, s.segs[k]? = some g → Serial p d₀ (s.upTo k) g.d

theorem upTo_addRead {s s' : St R D L O} {k e g} (hg : s.segs[k]? = some g) (h : s'.segs = addRead s.segs k e) (j : Nat) :
    (j < k ∧ s'.upTo j = s.upTo j) ∨ (k ≤ j ∧ ∃ m, s.upTo j = s.upTo k ++ m ∧ s'.upTo j = s.upTo k ++ e :: m) := by
  by_cases hj : j < k
  · exact .inl ⟨hj, by rw [St.upTo, h, take_addRead _ (by omega)]; rfl⟩
  · refine .inr ⟨by omega, flat ((s.segs.take (j + 1)).drop (k + 1)), ?_, ?_⟩
    · rw [St.upTo, St.upTo, ← flat_append]
      congr 1
      have := List.take_append_drop (k + 1) (s.segs.take (j + 1))
      rw [List.take_take, Nat.min_eq_left (by omega)] at this
      exact this.symm
    · rw [St.upTo, h, take_addRead' _ (by omega), flat_addRead (g := g) (by rw [List.getElem?_take]; grind), List.take_take, Nat.min_eq_left (by omega)]
      rfl

theorem upTo_commit {s s' : St R D L O} {c g} (ne : 0 < s.segs.length) (h : s'.segs = modifyAt s.segs s.last ({ · with cap := c }) ++ [g]) (j : Nat) :
    (j ≤ s.last ∧ s'.upTo j = s.upTo j) ∨ (s.last < j ∧ s'.upTo j = s.order ++ g.execs) := by
  have hl : s.segs.length = s.last + 1 := by simp only [St.last]; omega
  by_cases hj : j ≤ s.last
  · refine .inl ⟨hj, ?_⟩
    rw [St.upTo, h, List.take_append_of_le_length (by rw [length_modifyAt]; omega), take_modifyAt, flat_cap]; rfl
  · refine .inr ⟨by omega, ?_⟩
    rw [St.upTo, h, List.take_of_length_le (by simp [length_modifyAt]; omega), flat_append, flat_cap]
    simp [flat, St.order]

theorem upTo_cut {s s' : St R D L O} {m} (h : s'.segs = modifyAt (s.segs.take (m + 1)) m ({ · with cap := none })) (j : Nat) :
    s'.upTo j = s.upTo (min j m) := by
  rw [St.upTo, h, take_modifyAt, flat_cap, List.take_take, St.upTo]
  congr 2; omega

theorem SerialOk.move {d₀ : D} {s s' : St R D L O} (n : Nums s) (i : SerialOk p d₀ s) (h : Change p s s') : SerialOk p d₀ s' := by
  intro j g' hg'
  cases h with
  | same h => simp only [St.upTo, h] at *; exact i j g' hg'
  | read k g e hg h _ _ hs =>
    have ⟨h1, h2⟩ := hs
    rw [h, addRead, getElem?_modifyAt] at hg'
    obtain ⟨g₀, hg₀, hd⟩ : ∃ g₀, s.segs[j]? = some g₀ ∧ g₀.d = g'.d := by split at hg' <;> grind
    rw [← hd]
    have ij := i j g₀ hg₀
    rcases upTo_addRead hg h j with ⟨_, hu⟩ | ⟨_, m, hm, hu⟩
    · rwa [hu]
    · rw [hm, Serial.append] at ij
      obtain ⟨d, h3, h4⟩ := ij
      cases h3.eq (i k g hg)
      rw [hu, Serial.append]
      exact ⟨g.d, h3, by simp [Serial, h1, h2, h4]⟩
  | commit g e d c hg h _ _ hs =>
    have ⟨h1, h2⟩ := hs
    have hl : s.segs.length = s.last + 1 := by have := n.ne; simp only [St.last]; omega
    rcases upTo_commit n.ne h j with ⟨hj, hu⟩ | ⟨hj, hu⟩
    · rw [h, List.getElem?_append_left (by rw [length_modifyAt]; omega), getElem?_modifyAt] at hg'
      obtain ⟨g₀, hg₀, hd⟩ : ∃ g₀, s.segs[j]? = some g₀ ∧ g₀.d = g'.d := by split at hg' <;> grind
      rw [← hd, hu]
      exact i j g₀ hg₀
    · rw [h, List.getElem?_append_right (by rw [length_modifyAt]; omega), length_modifyAt] at hg'
      have : g' = ⟨d, some e, [], none⟩ := by grind
      subst this
      rw [hu, Serial.append]
      have := i _ g hg
      rw [upTo_last s (Nat.le_refl _)] at this
      exact ⟨g.d, this, by simp [Seg.execs, Serial, h1, h2]⟩
  | cut m hm h =>
    rw [h, getElem?_modifyAt] at hg'
    obtain ⟨g₀, hg₀, hd, hj⟩ : ∃ g₀, s.segs[j]? = some g₀ ∧ g₀.d = g'.d ∧ j ≤ m := by
      rw [List.getElem?_take] at hg'
      split at hg' <;> grind
    rw [upTo_cut h, ← hd, Nat.min_eq_left hj]
    exact i j g₀ hg₀

end Cores
