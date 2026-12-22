import Walk
/-!
# Old versions are freed only when nobody reads them

The lock-free step that every design has (`mc_begin`, `mc_reclaim`, `mc_batch` of `mc_store.h`): a reader takes the newest version
without a lock, the writer frees what no reader can reach. One action here is one atomic access of the code; the accesses
to `cur` and to the announcements are all `__ATOMIC_SEQ_CST` there, so an order of them as it is written here exists. That
the contents of a version are visible to who has loaded its number is a question of the memory order of the processor:
explored elsewhere, see README.md.
-/
namespace Cores.Reclaim

inductive Reader
  | idle
  /-- it has loaded `cur` -/
  | loaded (v : Nat)
  /-- it has stored its announcement -/
  | announced (v : Nat)
  /-- it has looked at `cur` again and found the same: it reads version `v` -/
  | reading (v : Nat)
  deriving Repr, BEq, DecidableEq, Hashable

/-- `freed`: what version `freed` has replaced is gone, so all versions before it are broken. `scan`: the writer is looking for the
oldest announcement; it has seen those of the first `i` readers, and `m` is the smallest number so far. -/
structure St where
  cur : Nat
  freed : Nat
  scan : Option (Nat × Nat)
  readers : List (Reader × Option Nat)
  deriving Repr, BEq, DecidableEq, Hashable

inductive Act
  | publish
  | load (w : Nat) | announce (w : Nat) | check (w : Nat) | done (w : Nat)
  | scan | look | free
  deriving Repr, BEq, DecidableEq, Hashable

instance : Inhabited Act := ⟨.publish⟩

def init (n : Nat) : St := ⟨0, 0, none, List.replicate n (.idle, none)⟩

def step (s : St) : Act → Option St
  | .publish => some { s with cur := s.cur + 1 }
  | .load w => match s.readers[w]? with
    | some (.idle, a) => some { s with readers := s.readers.set w (.loaded s.cur, a) }
    | _ => none
  | .announce w => match s.readers[w]? with
    | some (.loaded v, _) => some { s with readers := s.readers.set w (.announced v, some v) }
    | _ => none
  | .check w => match s.readers[w]? with -- the newest is another one by now: once more
    | some (.announced v, a) => some { s with readers := s.readers.set w (if s.cur = v then .reading v else .loaded s.cur, a) }
    | _ => none
  | .done w => match s.readers[w]? with
    | some (.reading _, _) => some { s with readers := s.readers.set w (.idle, none) }
    | _ => none
  | .scan => if s.scan.isNone then some { s with scan := some (0, s.cur) } else none
  | .look => match s.scan with
    | some (i, m) => match s.readers[i]? with
      | some (_, a) => some { s with scan := some (i + 1, min m (a.getD m)) }
      | none => none
    | none => none
  | .free => match s.scan with
    | some (i, m) => if i = s.readers.length then some { s with scan := none, freed := max s.freed m } else none
    | none => none

inductive Reach (n : Nat) : St → Prop
  | init : Reach n (init n)
  | step {s s'} (a : Act) : Reach n s → step s a = some s' → Reach n s'

structure Inv (s : St) : Prop where
  freed : s.freed ≤ s.cur
  scan : ∀ i m, s.scan = some (i, m) → m ≤ s.cur
  /-- a reader that has checked is announced, nothing of its version is freed, and a scan has seen it or will see it -/
  reading : ∀ (w v : Nat) a, s.readers[w]? = some (.reading v, a) → a = some v ∧ s.freed ≤ v ∧ v ≤ s.cur ∧ ∀ i m, s.scan = some (i, m) → w < i → m ≤ v
  announced : ∀ (w v : Nat) a, s.readers[w]? = some (.announced v, a) → a = some v

theorem Inv.step {s s' : St} {a : Act} (i : Inv s) (h : step s a = some s') : Inv s' := by
  obtain ⟨h1, h2, h3, h4⟩ := i
  cases a <;> simp only [Reclaim.step] at h
  case publish => cases h; constructor <;> grind
  case scan => split at h <;> cases h; constructor <;> grind
  case free =>
    split at h <;> try contradiction
    split at h <;> cases h
    constructor <;> grind
  case look =>
    split at h <;> try contradiction
    split at h <;> cases h
    constructor
    · exact h1
    · grind
    · intro w v a hw
      obtain ⟨h5, h6, h7, h8⟩ := h3 w v a hw
      refine ⟨h5, h6, h7, fun i m hs hi => ?_⟩
      grind
    · exact h4
  all_goals
    split at h <;> cases h
    constructor <;> simp only [List.getElem?_set] <;> grind

/-- **No reader ever stands on a version of which something is freed,** for any number of readers and any order of the accesses. -/
theorem safe {n : Nat} {s : St} (h : Reach n s) : ∀ (w v : Nat) a, s.readers[w]? = some (.reading v, a) → s.freed ≤ v := by
  have : Inv s := by
    induction h with
    | init => constructor <;> simp [Reclaim.init, List.getElem?_replicate]
    | step a _ hs ih => exact ih.step hs
  exact fun w v a hw => (this.reading w v a hw).2.1

/-! ## The prototype's way: the number stands in the version itself -/

/-- `mc_begin` loads the address of the newest version and reads its number out of it, before it has announced anything. Then the
block may be free already: its first word is a link of the free list or 0, and it may become the newest version again. Two
blocks are enough to show it: `mem` has the number in each block, 0 if it is free. -/
structure Proto where
  cur : Nat                      -- the block of the newest version
  mem : List Nat                 -- the number that stands in each block
  next : Nat                     -- the next number
  addr : Option Nat              -- the reader has loaded this address
  number : Option Nat            -- the number that it has read there
  ann : Option Nat               -- its announcement; `some 0` means "reads nothing", as in the code
  reads : Bool                   -- it has checked and reads
  deriving Repr, BEq, DecidableEq, Hashable

inductive PAct | publish | free (b : Nat) | load | number | announce | check
  deriving Repr, BEq, DecidableEq, Hashable

instance : Inhabited PAct := ⟨.publish⟩

/-- `twice`: the remedy, a second look at the number after the second look at `cur`. -/
def pstep (twice : Bool) (s : Proto) : PAct → Option Proto
  | .publish => -- a free block becomes the newest version
    match s.mem.findIdx? (· == 0) with
    | some b => some { s with mem := s.mem.set b s.next, cur := b, next := s.next + 1 }
    | none => none
  | .free b => -- an old version, if no announcement is as old as it
    match s.mem[b]? with
    | some n => if n ≠ 0 ∧ b ≠ s.cur ∧ (s.ann.getD 0 = 0 ∨ n < s.ann.getD 0) then some { s with mem := s.mem.set b 0 } else none
    | none => none
  | .load => if s.addr.isNone then some { s with addr := some s.cur } else none
  | .number => match s.addr, s.number with
    | some b, none => some { s with number := s.mem[b]? }
    | _, _ => none
  | .announce => if s.number.isSome ∧ s.ann.isNone then some { s with ann := s.number } else none
  | .check => match s.addr, s.ann with
    | some b, some a =>
      if s.reads then none
      else if s.cur = b ∧ (!twice ∨ s.mem[b]? = some a) then some { s with reads := true }
      else some { s with addr := none, number := none, ann := none }
    | _, _ => none

def pinit : Proto := ⟨0, [1, 0], 2, none, none, none, false⟩

/-- It reads a block that is free, or that has become another version. -/
def broken (s : Proto) : Option String :=
  match s.reads, s.addr, s.number with
  | true, some b, some _ => if s.mem[b]? = some 0 then some "FREED: the reader stands on a block that is free" else none
  | _, _, _ => none

def pnext (twice : Bool) (max : Nat) (s : Proto) : List (PAct × Proto) :=
  ([.publish, .free 0, .free 1, .load, .number, .announce, .check] : List PAct).filterMap fun a =>
    match pstep twice s a with
    | some s' => if s'.next ≤ max then some (a, s') else none
    | none => none

/-- Loaded; the block is freed; its number is read: 0; it becomes the newest version; announced: "reads nothing"; the second look at `cur`
finds the same address. Then the version is replaced and freed, and the reader stands on it. -/
theorem prototype_wrong : ∃ s, ([.load, .publish, .free 0, .number, .publish, .announce, .check, .free 1, .publish, .free 0] : List PAct).foldlM (pstep false) pinit = some s ∧
    broken s = some "FREED: the reader stands on a block that is free" := by
  exact ⟨⟨1, [0, 4], 5, some 0, some 0, some 0, true⟩, by decide, by decide⟩

end Cores.Reclaim

#print axioms Cores.Reclaim.safe
#print axioms Cores.Reclaim.prototype_wrong
