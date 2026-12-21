import Moves
/-!
# The history: numbers of the batch, and one order that explains all answers
-/
namespace Cores
variable {R D L O : Type}

/-! ## Lists -/

theorem length_modifyAt (l : List α) (i : Nat) (f : α → α) : (modifyAt l i f).length = l.length := by
  induction l generalizing i with
  | nil => cases i <;> rfl
  | cons a l ih => cases i <;> simp [modifyAt, ih]

theorem getElem?_modifyAt (l : List α) (i j : Nat) (f : α → α) :
    (modifyAt l i f)[j]? = if i = j then l[j]?.map f else l[j]? := by
  induction l generalizing i j with
  | nil => cases i <;> simp [modifyAt]
  | cons a l ih => cases i <;> cases j <;> simp [modifyAt, ih]

theorem modifyAt_eq {l : List α} {k : Nat} {g : α} (h : l[k]? = some g) (f : α → α) :
    modifyAt l k f = l.take k ++ f g :: l.drop (k + 1) := by
  induction l generalizing k with
  | nil => simp at h
  | cons a l ih => cases k with
    | zero => simp_all [modifyAt]
    | succ k => simp only [List.getElem?_cons_succ] at h; simp [modifyAt, ih h]

/-- All sections of some segments, in their order. -/
def flat (l : List (Seg R D L O)) : List (Exec R L O) := l.flatMap Seg.execs

theorem flat_append (a b : List (Seg R D L O)) : flat (a ++ b) = flat a ++ flat b := by simp [flat]

/-- The sections up to the tables after `k` changes. -/
def St.upTo (s : St R D L O) (k : Nat) : List (Exec R L O) := flat (s.segs.take (k + 1))

theorem upTo_mono (s : St R D L O) {j k : Nat} (h : j ≤ k) : ∃ m, s.upTo k = s.upTo j ++ m := by
  refine ⟨flat ((s.segs.drop (j + 1)).take (k - j)), ?_⟩
  rw [St.upTo, St.upTo, ← flat_append]
  congr 1
  rw [show k + 1 = (j + 1) + (k - j) by omega, List.take_add]

theorem upTo_last (s : St R D L O) {k : Nat} (h : s.last ≤ k) : s.upTo k = s.order := by
  rw [St.upTo, List.take_of_length_le (by simp only [St.last] at h; omega)]; rfl

/-- A section `e` that changes nothing is added behind the others that have seen the tables after `k` changes. -/
def addRead (l : List (Seg R D L O)) (k : Nat) (e : Exec R L O) := modifyAt l k fun g => { g with reads := g.reads ++ [e] }

theorem flat_addRead {l : List (Seg R D L O)} {k : Nat} {g} (h : l[k]? = some g) (e : Exec R L O) :
    flat (addRead l k e) = flat (l.take (k + 1)) ++ e :: flat (l.drop (k + 1)) := by
  rw [addRead, modifyAt_eq h, List.take_add_one, h]
  simp [flat, Seg.execs]

theorem take_addRead {l : List (Seg R D L O)} {k j : Nat} (e : Exec R L O) (h : j ≤ k) : (addRead l k e).take j = l.take j := by
  apply List.ext_getElem?
  intro i
  simp only [addRead, List.getElem?_take, getElem?_modifyAt]
  grind

theorem take_addRead' {l : List (Seg R D L O)} {k j : Nat} (e : Exec R L O) (h : k < j) : (addRead l k e).take j = addRead (l.take j) k e := by
  apply List.ext_getElem?
  intro i
  simp only [addRead, List.getElem?_take, getElem?_modifyAt]
  grind

theorem flat_cap (l : List (Seg R D L O)) (k : Nat) (c : Option Nat) : flat (modifyAt l k ({ · with cap := c })) = flat l := by
  induction l generalizing k with
  | nil => cases k <;> rfl
  | cons a l ih => cases k <;> simp_all [modifyAt, flat, Seg.execs]

theorem take_modifyAt (l : List α) (k j : Nat) (f : α → α) : (modifyAt l k f).take j = modifyAt (l.take j) k f := by
  induction l generalizing k j with
  | nil => cases k <;> cases j <;> simp [modifyAt]
  | cons a l ih => cases k <;> cases j <;> simp [modifyAt, ih]

/-! ## What a step does to the history -/

variable (p : Prog R D L O)

/-- The numbers of the journal process fit together. -/
structure Nums (s : St R D L O) : Prop where
  ne : 0 < s.segs.length
  gens : s.ends.length = s.gen
  endsLe : ∀ e ∈ s.ends, e ≤ s.dur
  tail : s.tail = []
  batch : match s.batch with
    | none => s.cur = s.dur ∧ s.synced = s.dur ∧ s.dur ≤ s.last
    | some (k, .synced) => s.cur = s.dur ∧ s.synced = k ∧ s.dur < k ∧ k ≤ s.last
    | some (k, .half) => s.cur = k ∧ s.synced = k ∧ s.dur < k ∧ k ≤ s.last
    | some (k, _) => s.cur = s.dur ∧ s.synced = s.dur ∧ s.dur < k ∧ k ≤ s.last

/-- What a step does to the segments; everything else about the history follows from these five cases. -/
inductive Change (s s' : St R D L O) : Prop
  | same (h : s'.segs = s.segs) (hc : s.cur ≤ s'.cur) (hd : s.delivered = s'.delivered ∨ s.cur = s'.cur)
  | read (k g e) (hg : s.segs[k]? = some g) (h : s'.segs = addRead s.segs k e) (hc : s.cur = s'.cur) (hd : s'.delivered = s.delivered)
      (hs : p.sect e.r e.l g.d e.t = ⟨none, e.out, e.next⟩ ∧ e.changed = false)
  | commit (g e d c) (hg : s.segs[s.last]? = some g) (h : s'.segs = modifyAt s.segs s.last ({ · with cap := c }) ++ [⟨d, some e, [], none⟩])
      (hc : s.cur = s'.cur) (hd : s'.delivered = s.delivered) (hs : p.sect e.r e.l g.d e.t = ⟨some d, e.out, e.next⟩ ∧ e.changed = true)
  | cut (m) (hm : s.cur ≤ m ∧ m ≤ s.last) (h : s'.segs = modifyAt (s.segs.take (m + 1)) m ({ · with cap := none })) (hc : s.cur ≤ s'.cur ∧ s'.cur ≤ m)
      (hd : s'.delivered = s.delivered)

theorem Move.change {s s' : St R D L O} (n : Nums s) (h : Move p s s') : Change p s s' := by
  have nb := n.batch
  have ne := n.ne
  cases h
  case saw => exact .read _ _ _ ‹_› rfl rfl rfl ⟨‹_›, rfl⟩
  case keep => exact .read _ _ _ ‹_› rfl rfl rfl ⟨‹_›, rfl⟩
  case commit => exact .commit _ _ _ _ ‹_› rfl rfl rfl ⟨‹_›, rfl⟩
  case rollback => refine .cut s.dur ?_ rfl ?_ rfl <;> grind
  case kill m h =>
    have : s.cur ≤ m ∧ m ≤ s.last := by simp only [St.inFile] at h; grind
    have hl : (s.segs.take (m + 1)).length - 1 = m := by simp only [St.last, List.length_take] at *; omega
    refine .cut m this ?_ ?_ rfl <;> simp only [St.restart, hl]
    omega
  case power m j h hj =>
    have hm : s.cur ≤ m ∧ m ≤ s.last := by grind
    have hl : (s.segs.take (m + 1)).length - 1 = m := by simp only [St.last, List.length_take] at *; omega
    have ht : s.tail.take j = [] := by simp [n.tail]
    refine .cut m hm ?_ ?_ rfl <;> simp only [St.restart, ht, List.append_nil, hl]
    omega
  case leave => exact .same rfl (Nat.le_refl _) (.inr rfl)
  all_goals first
    | exact .same rfl (Nat.le_refl _) (.inl rfl)
    | (refine .same rfl ?_ (.inl rfl); grind)

theorem Nums.move {s s' : St R D L O} (n : Nums s) (h : Move p s s') : Nums s' := by
  obtain ⟨ne, gens, endsLe, tail, nb⟩ := n
  cases h
  case saw hg _ => constructor <;> simp_all [St.last, length_modifyAt, St.setConn]
  case keep => constructor <;> simp_all [St.last, length_modifyAt, St.setConn]
  case commit =>
    constructor <;> simp_all [St.last, length_modifyAt, St.setConn]
    split <;> simp_all <;> omega
  case rollback k hb hl =>
    constructor <;> simp_all [St.last, length_modifyAt]
    · omega
    · grind
    · omega
  case kill m h =>
    have : s.cur ≤ m ∧ m ≤ s.last := by simp only [St.inFile] at h; grind
    have hl : (s.segs.take (m + 1)).length - 1 = m := by simp only [St.last, List.length_take] at *; omega
    constructor <;> simp_all [St.last, length_modifyAt, St.restart] <;> omega
  case power m j h hj =>
    have hm : s.cur ≤ m ∧ m ≤ s.last := by grind
    have hl : (s.segs.take (m + 1)).length - 1 = m := by simp only [St.last, List.length_take] at *; omega
    constructor <;> simp_all [St.last, length_modifyAt, St.restart] <;> omega
  all_goals (constructor <;> simp_all [St.last, St.setConn] <;> grind)

end Cores
