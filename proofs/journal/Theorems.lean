import Model
/-!
# The journal of one thread keeps its promises

For any changes, any results of the system calls, a kill after any of them, and any number of power losses, one after
another. `Fixes` = `fixed`: what holds for today's code without them is shown in `Today.lean`.
-/
namespace Journal
variable {T : Type}

/-! ## Files -/

def File.now (base : List (Cell T)) (pend : List (FOp T)) : List (Cell T) := pend.foldl FOp.on base

/-- Lines, and at most one piece of a line at the end. -/
def tidy (l : List (Cell T)) : Prop := ∃ m : List T, l = m.map .line ∨ l = m.map .line ++ [.half]

/-- Every write went behind whole lines, so a file that is stored from front to back can be read. -/
def Tidy : List (Cell T) → List (FOp T) → Prop
  | l, [] => tidy l
  | l, .app c :: os => (∃ m : List T, l = m.map .line) ∧ Tidy (l ++ [c]) os
  | l, .cut n :: os => tidy l ∧ Tidy (l.take n) os

theorem tidy_take {l : List (Cell T)} (h : tidy l) (n : Nat) : tidy (l.take n) := by
  obtain ⟨m, h | h⟩ := h
  · exact ⟨m.take n, .inl (by rw [h, List.map_take])⟩
  · by_cases hn : n ≤ m.length
    · exact ⟨m.take n, .inl (by rw [h, List.take_append_of_le_length (by simpa using hn), List.map_take])⟩
    · exact ⟨m, .inr (by rw [List.take_of_length_le (by rw [h]; simp; omega), h])⟩

theorem Tidy.start {l : List (Cell T)} {os : List (FOp T)} (h : Tidy l os) : tidy l := by
  cases os with
  | nil => exact h
  | cons o os => cases o with
    | app c => obtain ⟨⟨m, h⟩, _⟩ := h; exact ⟨m, .inl h⟩
    | cut n => exact h.1

theorem Tidy.last {l : List (Cell T)} {os : List (FOp T)} (h : Tidy l os) : tidy (File.now l os) := by
  induction os generalizing l with
  | nil => exact h
  | cons o os ih => cases o with
    | app c => exact ih h.2
    | cut n => exact ih h.2

theorem Tidy.app {l : List (Cell T)} {os : List (FOp T)} {c : Cell T} (h : Tidy l os) (hl : ∃ m : List T, File.now l os = m.map .line) :
    Tidy l (os ++ [.app c]) := by
  induction os generalizing l with
  | nil =>
    refine ⟨hl, ?_⟩
    obtain ⟨m, hm⟩ := hl
    simp only [File.now, List.foldl_nil] at hm
    subst hm
    cases c with
    | line t => exact ⟨m ++ [t], .inl (by simp)⟩
    | half => exact ⟨m, .inr rfl⟩
  | cons o os ih => cases o with
    | app c' => exact ⟨h.1, ih h.2 hl⟩
    | cut n => exact ⟨h.1, ih h.2 hl⟩

theorem Tidy.cut {l : List (Cell T)} {os : List (FOp T)} {n : Nat} (h : Tidy l os) : Tidy l (os ++ [.cut n]) := by
  induction os generalizing l with
  | nil => exact ⟨h, tidy_take h n⟩
  | cons o os ih => cases o with
    | app c' => exact ⟨h.1, ih h.2⟩
    | cut n => exact ⟨h.1, ih h.2⟩

theorem read_lines (m : List T) : read (m.map .line) = some m := by
  induction m with
  | nil => rfl
  | cons t m ih => simp [read, ih]

theorem read_tidy {l : List (Cell T)} (h : tidy l) : ∃ m, read l = some m := by
  obtain ⟨m, h | h⟩ := h
  · exact ⟨m, by rw [h, read_lines]⟩
  · refine ⟨m, ?_⟩
    rw [h]; clear h
    induction m with
    | nil => rfl
    | cons t m ih => simp only [List.map_cons, List.cons_append, read, ih, Option.map_some]

/-- What is read are the lines that the file begins with. -/
theorem read_take {l : List (Cell T)} {m : List T} (h : read l = some m) : l.take m.length = m.map .line := by
  induction l generalizing m with
  | nil => simp [read] at h; subst h; rfl
  | cons c l ih => cases c with
    | line t =>
      simp only [read, Option.map_eq_some_iff] at h
      obtain ⟨m', h1, h2⟩ := h
      subst h2
      simp [ih h1]
    | half => simp only [read] at h; split at h <;> simp at h; subst h; rfl

/-- If a file begins with these lines, reading it gives them and perhaps more. -/
theorem read_prefix {l : List (Cell T)} {m m' : List T} (h : read l = some m') (hm : l.take m.length = m.map .line) : m <+: m' := by
  induction m generalizing l m' with
  | nil => simp
  | cons t m ih =>
    cases l with
    | nil => simp at hm
    | cons c l =>
      simp only [List.length_cons, List.take_succ_cons, List.map_cons, List.cons.injEq] at hm
      obtain ⟨rfl, hm⟩ := hm
      simp only [read, Option.map_eq_some_iff] at h
      obtain ⟨m'', h1, h2⟩ := h
      subst h2
      simpa using ih h1 hm

/-- What a file promises: it begins with `start ++ m` whatever happens to it, so with all that anybody was told, and holds nothing
that was refused. `ord`: writes reach the disk in their order. -/
structure FileOk (ord : Prop) (f : File T) (m : List T) (told : List (List T)) (refused used : List T) : Prop where
  safe : f.safe = true
  cells : f.cells = File.now f.base f.pend
  tidy : ord → Tidy f.base f.pend
  must : f.base.take m.length = m.map .line
  cuts : ∀ n, .cut n ∈ f.pend → m.length ≤ n
  told : ∀ t ∈ told, t <+: f.start ++ m
  known : ∀ t, t ∈ f.start ∨ .line t ∈ f.base ∨ .app (.line t) ∈ f.pend → t ∈ used ∧ t ∉ refused

theorem length_of_take {l : List (Cell T)} {m : List T} (h : l.take m.length = m.map .line) : m.length ≤ l.length := by
  have := congrArg List.length h; simp at this; omega

theorem now_must {base : List (Cell T)} {pend : List (FOp T)} {m : List T} (h : base.take m.length = m.map .line) (hc : ∀ n, .cut n ∈ pend → m.length ≤ n) :
    (File.now base pend).take m.length = m.map .line := by
  induction pend generalizing base with
  | nil => exact h
  | cons o os ih =>
    refine ih ?_ (fun n hn => hc n (by simp [hn]))
    cases o with
    | app c => simp only [FOp.on]; rw [List.take_append_of_le_length (length_of_take h)]; exact h
    | cut n => simp only [FOp.on, List.take_take]; rw [Nat.min_eq_left (hc n (by simp))]; exact h

theorem power_must {base : List (Cell T)} {pend : List (FOp T)} {m : List T} (h : base.take m.length = m.map .line) (hc : ∀ n, .cut n ∈ pend → m.length ≤ n)
    (fs : List Fate) : (power base pend fs).take m.length = m.map .line := by
  induction pend generalizing base fs with
  | nil => cases fs <;> simpa [power] using h
  | cons o os ih =>
    have hc' : ∀ n, .cut n ∈ os → m.length ≤ n := fun n hn => hc n (by simp [hn])
    cases fs with
    | nil => simpa [power] using h
    | cons f fs =>
      cases o with
      | app c =>
        have : ∀ x : Cell T, (base ++ [x]).take m.length = m.map .line := fun x => by rw [List.take_append_of_le_length (length_of_take h)]; exact h
        cases f with
        | done => simp only [power, FOp.on]; exact ih (this c) hc' fs
        | torn => simp only [power]; exact ih (this .half) hc' fs
      | cut n =>
        have : (base.take n).take m.length = m.map .line := by rw [List.take_take, Nat.min_eq_left (hc n (by simp))]; exact h
        cases f <;> simp only [power, FOp.on] <;> exact ih this hc' fs

theorem power_known {base : List (Cell T)} {pend : List (FOp T)} {t : T} (fs : List Fate) (h : .line t ∈ power base pend fs) :
    .line t ∈ base ∨ .app (.line t) ∈ pend := by
  induction pend generalizing base fs with
  | nil => cases fs <;> exact .inl (by simpa [power] using h)
  | cons o os ih =>
    cases fs with
    | nil => exact .inl (by simpa [power] using h)
    | cons f fs =>
      cases o with
      | app c =>
        cases f with
        | done =>
          rcases ih fs h with h | h
          · simp only [FOp.on, List.mem_append, List.mem_singleton] at h
            rcases h with h | h
            · exact .inl h
            · exact .inr (by simp [h])
          · exact .inr (by simp [h])
        | torn =>
          rcases ih fs h with h | h
          · exact .inl (by simpa using h)
          · exact .inr (by simp [h])
      | cut n =>
        cases f <;>
        · rcases ih fs h with h | h
          · exact .inl (List.mem_of_mem_take h)
          · exact .inr (by simp [h])

theorem now_known {base : List (Cell T)} {pend : List (FOp T)} {t : T} (h : .line t ∈ File.now base pend) : .line t ∈ base ∨ .app (.line t) ∈ pend := by
  have : File.now base pend = power base pend (pend.map fun _ => .done) := by
    clear h
    induction pend generalizing base with
    | nil => rfl
    | cons o os ih => exact ih
  rw [this] at h
  exact power_known _ h

theorem power_tidy {base : List (Cell T)} {pend : List (FOp T)} (h : Tidy base pend) (fs : List Fate) (ho : inOrder fs = true) : tidy (power base pend fs) := by
  induction pend generalizing base fs with
  | nil => cases fs <;> simpa [power] using h.start
  | cons o os ih =>
    cases fs with
    | nil => simpa [power] using h.start
    | cons f fs =>
      cases o with
      | app c =>
        cases f with
        | done => exact ih h.2 fs ho
        | torn =>
          have : fs = [] := by simpa [inOrder] using ho
          subst this
          obtain ⟨⟨m, hm⟩, _⟩ := h
          exact ⟨m, .inr (by cases os <;> simp [power, hm])⟩
      | cut n =>
        cases f with
        | done => exact ih h.2 fs ho
        | torn =>
          have : fs = [] := by simpa [inOrder] using ho
          subst this
          have := h.2.start
          cases os <;> simpa [power] using this

theorem FileOk.power {ord : Prop} {f : File T} {m told refused used} (h : FileOk ord f m told refused used) (fs : List Fate) (ho : ord → inOrder fs = true) :
    FileOk ord (f.afterPower fs) m told refused used := by
  simp only [File.afterPower, h.safe, ite_true]
  refine ⟨rfl, rfl, fun o => power_tidy (h.tidy o) fs (ho o), power_must h.must h.cuts fs, by simp, h.told, ?_⟩
  intro t ht
  refine h.known t ?_
  rcases ht with ht | ht | ht
  · exact .inl ht
  · exact .inr (power_known fs ht)
  · simp at ht

theorem FileOk.used {ord : Prop} {f : File T} {m told refused refused' used used'} (h : FileOk ord f m told refused used) (hu : ∀ t ∈ used, t ∈ used')
    (hr : ∀ t ∈ refused', t ∈ refused ∨ t ∉ used) : FileOk ord f m told refused' used' :=
  ⟨h.safe, h.cells, h.tidy, h.must, h.cuts, h.told, fun t ht => ⟨hu t (h.known t ht).1, fun h' => by
    have := h.known t ht
    rcases hr t h' with h'' | h''
    · exact this.2 h''
    · exact h'' this.1⟩⟩

/-- The lines that the running system shows. -/
theorem FileOk.shown {ord : Prop} {f : File T} {m told refused used} (h : FileOk ord f m told refused used) {t} (ht : .line t ∈ f.cells) : t ∈ used ∧ t ∉ refused := by
  rw [h.cells] at ht; exact h.known t (.inr (now_known ht))

theorem FileOk.app {ord : Prop} {f : File T} {m told refused used} (h : FileOk ord f m told refused used) {c : Cell T} (hl : ∃ l : List T, f.cells = l.map .line)
    (hc : ∀ t, c = .line t → t ∈ used ∧ t ∉ refused) :
    FileOk ord { f with cells := f.cells ++ [c], pend := f.pend ++ [.app c] } m told refused used := by
  refine ⟨h.safe, by simp only [File.now, List.foldl_append, h.cells]; rfl, fun o => (h.tidy o).app (h.cells ▸ hl), h.must, ?_, h.told, ?_⟩
  · intro n hn; simp only [List.mem_append, List.mem_singleton] at hn
    rcases hn with hn | hn
    · exact h.cuts n hn
    · simp at hn
  · intro t ht
    simp only [List.mem_append, List.mem_singleton, FOp.app.injEq] at ht
    rcases ht with ht | ht | ht | ht
    · exact h.known t (.inl ht)
    · exact h.known t (.inr (.inl ht))
    · exact h.known t (.inr (.inr ht))
    · exact hc t ht.symm

theorem FileOk.cut {ord : Prop} {f : File T} {m told refused used} (h : FileOk ord f m told refused used) {n : Nat} (hn : m.length ≤ n) (b : Bool) :
    FileOk ord { f with cells := f.cells.take n, pend := f.pend ++ [.cut n], lies := b } m told refused used := by
  refine ⟨h.safe, by simp only [File.now, List.foldl_append, h.cells]; rfl, fun o => (h.tidy o).cut, h.must, ?_, h.told, ?_⟩
  · intro k hk; simp only [List.mem_append, List.mem_singleton, FOp.cut.injEq] at hk
    rcases hk with hk | hk
    · exact h.cuts k hk
    · omega
  · intro t ht
    simp only [List.mem_append, List.mem_singleton] at ht
    rcases ht with ht | ht | ht | ht
    · exact h.known t (.inl ht)
    · exact h.known t (.inr (.inl ht))
    · exact h.known t (.inr (.inr ht))
    · simp at ht

/-- An fsync that did what it said: the file must hold all that the system shows. -/
theorem FileOk.sync {ord : Prop} {f : File T} {m told refused used} (h : FileOk ord f m told refused used) {m'} (hl : f.lies = false)
    (hm : f.cells.take m'.length = m'.map .line) (hp : m <+: m') : FileOk ord f.fsyncOk m' told refused used := by
  simp only [File.fsyncOk, hl, Bool.false_eq_true, ite_false]
  refine ⟨rfl, rfl, fun o => ?_, hm, by simp, fun t ht => (h.told t ht).trans ?_, ?_⟩
  · have := (h.tidy o).last; rw [← h.cells] at this; exact this
  · obtain ⟨r, rfl⟩ := hp; exact ⟨r, by simp⟩
  · intro t ht
    rcases ht with ht | ht | ht
    · exact h.known t (.inl ht)
    · exact h.shown ht
    · simp at ht

theorem FileOk.same {ord : Prop} {f : File T} {m told refused used} (h : FileOk ord f m told refused used) (b : Bool) :
    FileOk ord { f with lies := b } m told refused used := ⟨h.safe, h.cells, h.tidy, h.must, h.cuts, h.told, h.known⟩

theorem FileOk.syncAny {ord : Prop} {f : File T} {m told refused used} (h : FileOk ord f m told refused used) : FileOk ord f.fsyncOk m told refused used := by
  cases hl : f.lies with
  | true => simpa only [File.fsyncOk, hl, ite_true] using h
  | false =>
    refine h.sync hl ?_ (List.prefix_refl _)
    rw [h.cells]; exact now_must h.must h.cuts

/-! ## Code -/

/-- `M` holds wherever the code can be killed, `E` where it ends. -/
def Code.Holds : Code T α → Disk T → (Disk T → Prop) → (Disk T → α → Prop) → Prop
  | .ret a, d, _, E => E d a
  | .sys s k, d, M, E => M d ∧ ∀ r, (k (r == .ok)).Holds (s.on d r) M E

theorem Code.Holds.run {c : Code T α} {d : Disk T} {M E} (h : c.Holds d M E) (rs : List Res) :
    match c.run d rs with | (d', none) => M d' | (d', some a) => E d' a := by
  induction c generalizing d rs with
  | ret a => exact h
  | sys s k ih =>
    cases rs with
    | nil => exact h.1
    | cons r rs => exact ih _ (h.2 r) rs

theorem Code.Holds.imp {c : Code T α} {d : Disk T} {M M' : Disk T → Prop} {E E' : Disk T → α → Prop} (h : c.Holds d M E) (hm : ∀ d, M d → M' d) (he : ∀ d a, E d a → E' d a) :
    c.Holds d M' E' := by
  induction c generalizing d with
  | ret a => exact he _ _ h
  | sys s k ih => exact ⟨hm _ h.1, fun r => ih _ (h.2 r)⟩

/-- What is left when the program is killed. -/
def Rest (ord : Prop) (told : List (List T)) (refused used : List T) (d : Disk T) : Prop :=
  (∃ m, FileOk ord d.main m told refused used) ∧ ∀ f, d.old = some f → ∃ m, FileOk ord f m told refused used

/-- The program runs: `h` are the changes in the tables, `l` those of them that are lines of the file. -/
structure Live (ord : Prop) (s : S T) (h l : List T) : Prop where
  mem : s.mem = some h
  split : h = s.disk.main.start ++ l
  size : l.length = s.j.size
  cells : s.disk.main.cells.take s.j.size = l.map .line
  whole : s.j.broken = false → s.disk.main.cells = l.map .line
  file : FileOk ord s.disk.main (l.take s.j.doneSize) s.told s.refused s.used
  doneLe : s.j.doneSize ≤ s.j.size
  old : s.disk.old = none
  lies : s.disk.main.lies = true → s.j.broken = true ∧ s.j.size = s.j.doneSize ∧ s.j.done = s.j.seq
  seq : s.j.done ≤ s.j.seq ∧ (s.j.done = s.j.seq → s.j.doneSize = s.j.size)
  waiting : ∀ w ∈ s.waiting, w.no ≤ s.j.seq ∧ w.seen <+: h ∧ (w.no ≤ s.j.done → w.seen <+: s.disk.main.start ++ l.take s.j.doneSize) ∧
    ∀ t, w.own = some t → t ∈ s.used ∧ (s.j.done < w.no → t ∉ s.disk.main.start ++ l.take s.j.doneSize)
  clean : ∀ t ∈ h, t ∈ s.used ∧ t ∉ s.refused ∧ t ∉ s.doubt
  doubt : s.j.broken = false → s.doubt = []
  sub : ∀ t, t ∈ s.refused ∨ t ∈ s.doubt → t ∈ s.used

structure Dead (ord : Prop) (s : S T) : Prop where
  mem : s.mem = none
  rest : Rest ord s.told s.refused s.used s.disk
  lies : s.disk.main.lies = false
  idle : s.waiting = [] ∧ s.doubt = []
  sub : ∀ t, t ∈ s.refused → t ∈ s.used

theorem Live.rest {ord : Prop} {s : S T} {h l} (i : Live ord s h l) : Rest ord s.told s.refused s.used s.disk :=
  ⟨⟨_, i.file⟩, by simp [i.old]⟩

theorem Live.durLen {ord : Prop} {s : S T} {h l} (i : Live ord s h l) : (l.take s.j.doneSize).length = s.j.doneSize := by
  rw [List.length_take, i.size]; have := i.doneLe; omega

theorem Live.durable {ord : Prop} {s : S T} {h l} (i : Live ord s h l) : s.disk.main.start ++ l.take s.j.doneSize <+: h := by
  rw [i.split]; exact ⟨l.drop s.j.doneSize, by simp⟩

/-! ## `journal_write` -/

theorem Rest.used {ord : Prop} {told : List (List T)} {refused refused' used used' : List T} {d : Disk T} (h : Rest ord told refused used d) (hu : ∀ t ∈ used, t ∈ used')
    (hr : ∀ t ∈ refused', t ∈ refused ∨ t ∉ used) : Rest ord told refused' used' d :=
  ⟨let ⟨m, h1⟩ := h.1; ⟨m, h1.used hu hr⟩, fun f hf => let ⟨m, h1⟩ := h.2 f hf; ⟨m, h1.used hu hr⟩⟩

theorem S.settle_eq {s : S T} (h : s.j.broken = false → s.doubt = []) : s.settle = s := by
  unfold S.settle
  cases hb : s.j.broken with
  | true => rfl
  | false => have := h hb; cases s; simp_all

theorem Live.settle {ord : Prop} {s : S T} {h l} (i : Live ord s h l) : s.settle = s := S.settle_eq i.doubt

/-- Only what is in the lists matters, not their order. -/
theorem Live.lists {ord : Prop} {s : S T} {h l refused'} (i : Live ord s h l) (hr : ∀ t, t ∈ refused' ↔ t ∈ s.refused) : Live ord { s with refused := refused' } h l :=
  { i with
    file := i.file.used (fun _ h => h) (fun t ht => .inl ((hr t).mp ht))
    clean := fun t ht => ⟨(i.clean t ht).1, fun h' => (i.clean t ht).2.1 ((hr t).mp h'), (i.clean t ht).2.2⟩
    sub := fun t ht => i.sub t (ht.imp (hr t).mp id) }

theorem not_mem_append {a b : List T} {t : T} (h : t ∉ a) (h' : t ∉ b) : t ∉ a ++ b := by simp [h, h']

/-- Whether what was cut off is counted as refused already or as doubtful makes no difference for what is there. -/
theorem Live.settled {ord : Prop} {s : S T} {h l refused'} (i : Live ord { s with refused := refused', doubt := [] } h l)
    (hr : ∀ t, t ∈ refused' ↔ t ∈ s.refused ∨ t ∈ s.doubt) : Live ord s.settle h l := by
  cases hb : s.j.broken with
  | false =>
    have : s.settle = { s with refused := s.doubt ++ s.refused, doubt := [] } := by simp [S.settle, hb]
    rw [this]
    exact i.lists fun t => by rw [List.mem_append, hr, Or.comm]
  | true =>
    have : s.settle = s := by simp [S.settle, hb]
    rw [this]
    exact { i with
      split := i.split, cells := i.cells, whole := i.whole, old := i.old, lies := i.lies, waiting := i.waiting
      file := i.file.used (fun _ h => h) (fun t ht => .inl ((hr t).mpr (.inl ht)))
      clean := fun t ht => ⟨(i.clean t ht).1, fun h' => (i.clean t ht).2.1 ((hr t).mpr (.inl h')), fun h' => (i.clean t ht).2.1 ((hr t).mpr (.inr h'))⟩
      doubt := fun hb' => by simp [hb] at hb'
      sub := fun t ht => i.sub t (.inl ((hr t).mpr ht)) }

/-- The part of `journal_write` that writes. -/
def writeCode (j : J) (t : T) : Code T (J × Int) :=
  .sys (.write t) fun ok =>
    if ok then .ret ({ j with size := j.size + 1, seq := j.seq + 1 }, j.seq + 1)
    else .sys (.cut j.size) fun ok => .ret ({ j with broken := !ok }, -1)

theorem journalWrite_eq (j : J) (t : T) :
    journalWrite fixed j t = if j.broken then if j.done ≠ j.seq then .ret (j, -2) else repair j (fun j => if j.broken then .ret (j, -2) else writeCode j t) else writeCode j t := by
  obtain ⟨size, seq, done, doneSize, lf, lt, broken, losses⟩ := j
  cases broken <;> simp [journalWrite, writeCode, fixed]

/-- After `tx_commit`: refused and undone, or one more change. -/
def Committed (ord : Prop) (s : S T) (h l : List T) (t : T) (d : Disk T) (a : J × Int) : Prop :=
  (a.2 < 0 ∧ Live ord { s with j := a.1, disk := d, used := t :: s.used, refused := t :: s.refused, waiting := s.waiting ++ [⟨a.1.seq, h, none⟩] } h l) ∨
  (a.2 = a.1.seq ∧ Live ord { s with j := a.1, disk := d, used := t :: s.used, mem := some (h ++ [t]), waiting := s.waiting ++ [⟨a.1.seq, h ++ [t], some t⟩] } (h ++ [t]) (l ++ [t]))

theorem Live.waitRead {ord : Prop} {s : S T} {h l} (i : Live ord s h l) : ∀ w ∈ s.waiting ++ [⟨s.j.seq, h, none⟩],
    w.no ≤ s.j.seq ∧ w.seen <+: h ∧ (w.no ≤ s.j.done → w.seen <+: s.disk.main.start ++ l.take s.j.doneSize) ∧
    ∀ t, w.own = some t → t ∈ s.used ∧ (s.j.done < w.no → t ∉ s.disk.main.start ++ l.take s.j.doneSize) := by
  intro w hw
  rcases List.mem_append.mp hw with hw | hw
  · exact i.waiting w hw
  · simp only [List.mem_singleton] at hw; subst hw
    refine ⟨Nat.le_refl _, List.prefix_refl _, fun hd => ?_, by simp⟩
    have := i.seq.2 (Nat.le_antisymm i.seq.1 hd)
    rw [this, ← i.size, List.take_length, ← i.split]; exact List.prefix_refl _

theorem Live.write {ord : Prop} {s : S T} {h l t} (i : Live ord s h l) (hb : s.j.broken = false) (ht : t ∉ s.used) :
    (writeCode s.j t).Holds s.disk (Rest ord s.told s.refused (t :: s.used)) (Committed ord s h l t) := by
  have hcells := i.whole hb
  have hlies : s.disk.main.lies = false := by
    cases hl : s.disk.main.lies with
    | false => rfl
    | true => have := (i.lies hl).1; simp [hb] at this
  have hu : ∀ x ∈ s.used, x ∈ t :: s.used := fun x h => List.mem_cons_of_mem _ h
  have hr : ∀ x ∈ s.refused, x ∈ s.refused ∨ x ∉ s.used := fun x h => .inl h
  have hr' : ∀ x ∈ t :: s.refused, x ∈ s.refused ∨ x ∉ s.used := by
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx
    · exact .inr ht
    · exact .inl hx
  have htr : t ∉ s.refused := fun h => ht (i.sub t (.inl h))
  have hsub : ∀ x, x ∈ t :: s.refused ∨ x ∈ s.doubt → x ∈ t :: s.used := by
    intro x hx
    rcases hx with hx | hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · simp
      · exact hu x (i.sub x (.inl hx))
    · exact hu x (i.sub x (.inr hx))
  have hclean : ∀ x ∈ h, x ∈ t :: s.used ∧ x ∉ t :: s.refused ∧ x ∉ s.doubt := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := i.clean x hx
    refine ⟨hu x h1, ?_, h3⟩
    simp only [List.mem_cons, not_or]; exact ⟨fun h => ht (h ▸ h1), h2⟩
  have hwait := i.waitRead
  have hdl := i.durLen
  have hds : s.j.doneSize ≤ s.j.size := i.doneLe
  -- a write that failed: `d` shows the lines and perhaps a piece behind them
  have failed : ∀ f : File T, FileOk ord f (l.take s.j.doneSize) s.told s.refused s.used → f.start = s.disk.main.start → f.lies = false →
      f.cells.take s.j.size = l.map .line → f.cells.take s.j.size = f.cells ∨ True →
      (Code.sys (.cut s.j.size) fun ok => Code.ret ({ s.j with broken := !ok }, (-1 : Int))).Holds { s.disk with main := f }
        (Rest ord s.told s.refused (t :: s.used)) (Committed ord s h l t) := by
    intro f hf hs hfl hc _
    refine ⟨⟨⟨_, hf.used hu hr⟩, by simp [i.old]⟩, fun r => ?_⟩
    have hsz : (l.take s.j.doneSize).length ≤ s.j.size := by rw [hdl]; exact hds
    cases r with
    | ok =>
      refine .inl ⟨by simp, ?_⟩
      refine ⟨i.mem, by rw [i.split]; simp only [Sys.on, hs], i.size, ?_, ?_, ?_, hds, i.old, by simp [Sys.on, hfl], i.seq, ?_, hclean, fun _ => i.doubt hb, hsub⟩
      · simp only [Sys.on, hc]
        exact List.take_of_length_le (by simp [i.size])
      · simp only [Sys.on, hc]; exact fun _ => trivial
      · exact (hf.used hu hr').cut hsz _
      · intro w hw
        obtain ⟨h1, h2, h3, h4⟩ := hwait w hw
        exact ⟨h1, h2, by simpa only [Sys.on, hs] using h3, fun x hx => ⟨hu x (h4 x hx).1, by simpa only [Sys.on, hs] using (h4 x hx).2⟩⟩
    | no b =>
      have e : (Sys.cut s.j.size).on { s.disk with main := f } (.no b) = { s.disk with main := f } := rfl
      have e' : (Res.no b == Res.ok) = false := rfl
      rw [e, e']
      refine .inl ⟨by simp, ?_⟩
      refine ⟨i.mem, by rw [i.split, hs], i.size, hc, by simp, hf.used hu hr', hds, i.old, by simp [hfl], i.seq, ?_, hclean, by simp, hsub⟩
      intro w hw
      obtain ⟨h1, h2, h3, h4⟩ := hwait w hw
      exact ⟨h1, h2, by simpa only [Sys.on, hs] using h3, fun x hx => ⟨hu x (h4 x hx).1, by simpa only [Sys.on, hs] using (h4 x hx).2⟩⟩
  refine ⟨⟨⟨_, i.file.used hu hr⟩, by simp [i.old]⟩, fun r => ?_⟩
  cases r with
  | ok =>
    refine .inr ⟨by simp, ?_⟩
    have hlen : (l ++ [t]).length = s.j.size + 1 := by simp [i.size]
    have htake : (l ++ [t]).take s.j.doneSize = l.take s.j.doneSize := List.take_append_of_le_length (by rw [i.size]; exact hds)
    have hth : t ∉ h := fun hh => ht (i.clean t hh).1
    refine ⟨rfl, ?_, hlen, ?_, ?_, ?_, by simp only; omega, i.old, by simp [Sys.on, hlies], ⟨by have := i.seq.1; simp only; omega, by have := i.seq.1; simp only; omega⟩, ?_, ?_, fun _ => i.doubt hb, fun x hx => hu x (i.sub x hx)⟩
    · simp only [Sys.on, i.split, List.append_assoc]
    · simp only [Sys.on, hcells]; rw [List.take_of_length_le (by simp [i.size])]; simp
    · intro _; simp only [Sys.on, hcells]; simp
    · simp only [htake]
      exact (i.file.used hu hr).app ⟨l, hcells⟩ (by intro x hx; cases hx; exact ⟨by simp, htr⟩)
    · intro w hw
      simp only [htake]
      rcases List.mem_append.mp hw with hw | hw
      · obtain ⟨h1, h2, h3, h4⟩ := i.waiting w hw
        exact ⟨by omega, h2.trans ⟨[t], rfl⟩, h3, fun x hx => ⟨hu x (h4 x hx).1, (h4 x hx).2⟩⟩
      · simp only [List.mem_singleton] at hw; subst hw
        refine ⟨Nat.le_refl _, List.prefix_refl _, fun hd => ?_, fun x hx => ?_⟩
        · have := i.seq.1; simp only at hd; omega
        · cases hx
          exact ⟨by simp, fun _ hh => hth (i.durable.subset hh)⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨h1, h2, h3⟩ := i.clean x hx; exact ⟨hu x h1, h2, h3⟩
      · simp only [List.mem_singleton] at hx; subst hx
        exact ⟨by simp, htr, fun h => ht (i.sub _ (.inr h))⟩
  | no b =>
    cases b with
    | false => exact failed s.disk.main i.file rfl hlies i.cells (.inr trivial)
    | true =>
      refine failed { s.disk.main with cells := s.disk.main.cells ++ [.half], pend := s.disk.main.pend ++ [.app .half] } (i.file.app ⟨l, hcells⟩ (by simp)) rfl hlies ?_ (.inr trivial)
      simp only
      rw [List.take_append_of_le_length (by rw [hcells]; simp [i.size])]; exact i.cells

/-! ## After a failure -/

/-- The cut and the fsync behind it: either all is well again, or the disk still refuses. -/
theorem Live.repair {ord : Prop} {s : S T} {h l} (i : Live ord s h l) (hb : s.j.broken = true) (hd : s.j.done = s.j.seq) {k : J → Code T α} {M E} (hM : ∀ d, Rest ord s.told s.refused s.used d → M d)
    (hbad : ∀ d, Live ord { s with disk := d } h l → (k s.j).Holds d M E)
    (hgood : ∀ d, Live ord { s with disk := d, j := { s.j with broken := false }, refused := s.doubt ++ s.refused, doubt := [] } h l →
      (k { s.j with broken := false }).Holds d M E) : (Journal.repair s.j k).Holds s.disk M E := by
  have hj : ({ s.j with broken := true } : J) = s.j := by rw [← hb]
  have hdl := i.durLen
  have hds := i.doneLe
  refine ⟨hM _ i.rest, fun r => ?_⟩
  cases r with
  | no b =>
    have e' : (Res.no b == Res.ok) = false := rfl
    rw [e']
    simp only [Bool.not_false, ite_true, hj]
    exact hbad s.disk i
  | ok =>
    have e' : (Res.ok == Res.ok) = true := rfl
    rw [e']
    simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    -- behind the cut: whole lines, and the system knows which of them are not stored
    have hlies : (s.disk.main.lies && decide (s.disk.main.base.length < s.j.size)) = false := by
      cases hl : s.disk.main.lies with
      | false => rfl
      | true =>
        have h1 := (i.lies hl).2.1
        have h2 := length_of_take i.file.must
        simp only [Bool.true_and, decide_eq_false_iff_not]; omega
    have hf := i.file.cut (n := s.j.size) (by rw [hdl]; exact hds) (s.disk.main.lies && decide (s.disk.main.base.length < s.j.size))
    refine ⟨hM _ ⟨⟨_, hf⟩, by simp [Sys.on, i.old]⟩, fun r => ?_⟩
    have hc : s.disk.main.cells.take s.j.size = l.map .line := i.cells
    have hc' : (s.disk.main.cells.take s.j.size).take s.j.size = l.map .line := by rw [hc]; exact List.take_of_length_le (by simp [i.size])
    cases r with
    | no b =>
      have e' : (Res.no b == Res.ok) = false := rfl
      rw [e']
      simp only [Bool.not_false, hj]
      refine hbad _ ?_
      exact { i with
        split := i.split, cells := hc', whole := by simp [hb], file := hf.same _, old := i.old, waiting := i.waiting
        lies := fun _ => ⟨hb, (i.seq.2 hd).symm, hd⟩ }
    | ok =>
      have e' : (Res.ok == Res.ok) = true := rfl
      rw [e']
      simp only [Bool.not_true]
      refine hgood _ ?_
      have hs := hf.sync hlies (m' := l.take s.j.doneSize) (by rw [hdl]; show (s.disk.main.cells.take s.j.size).take _ = _; rw [hc, List.map_take]) (List.prefix_refl _)
      have e : (Sys.sync.on ((Sys.cut s.j.size).on s.disk .ok) .ok) = { s.disk with main := File.fsyncOk { s.disk.main with cells := s.disk.main.cells.take s.j.size, pend := s.disk.main.pend ++ [.cut s.j.size], lies := s.disk.main.lies && decide (s.disk.main.base.length < s.j.size) } } := rfl
      rw [e]
      have hfs : File.fsyncOk { s.disk.main with cells := s.disk.main.cells.take s.j.size, pend := s.disk.main.pend ++ [.cut s.j.size], lies := s.disk.main.lies && decide (s.disk.main.base.length < s.j.size) } = ⟨s.disk.main.start, true, l.map .line, l.map .line, [], false⟩ := by
        simp only [File.fsyncOk, hlies, Bool.false_eq_true, ite_false, hc]
      rw [hfs] at hs ⊢
      refine { i with split := i.split, cells := ?_, whole := fun _ => rfl, file := ?_, old := i.old, lies := by simp, waiting := i.waiting, clean := ?_, doubt := fun _ => rfl, sub := ?_ }
      · exact List.take_of_length_le (by simp [i.size])
      · refine ⟨hs.safe, hs.cells, hs.tidy, hs.must, hs.cuts, hs.told, fun t ht => ⟨(hs.known t ht).1, ?_⟩⟩
        have : t ∈ h := by
          rw [i.split]
          rcases ht with ht | ht | ht
          · exact List.mem_append_left _ ht
          · exact List.mem_append_right _ (by simpa using ht)
          · simp at ht
        exact not_mem_append (i.clean t this).2.2 (i.clean t this).2.1
      · exact fun t ht => ⟨(i.clean t ht).1, not_mem_append (i.clean t ht).2.2 (i.clean t ht).2.1, by simp⟩
      · intro t ht; refine i.sub t ?_; simp only [List.mem_append] at ht; grind

theorem Live.commit {ord : Prop} {s : S T} {h l t} (i : Live ord s h l) (ht : t ∉ s.used) :
    (journalWrite fixed s.j t).Holds s.disk (Rest ord s.told s.refused (t :: s.used)) fun d (j, no) =>
      if no < 0 then Live ord (S.settle { s with j, disk := d, used := t :: s.used, refused := t :: s.refused, waiting := s.waiting ++ [⟨j.seq, h, none⟩] }) h l
      else Live ord (S.settle { s with j, disk := d, used := t :: s.used, mem := some (h ++ [t]), waiting := s.waiting ++ [⟨no.toNat, h ++ [t], some t⟩] }) (h ++ [t]) (l ++ [t]) := by
  rw [journalWrite_eq]
  have hu : ∀ x ∈ s.used, x ∈ t :: s.used := fun x h => List.mem_cons_of_mem _ h
  have hr' : ∀ x ∈ t :: s.refused, x ∈ s.refused ∨ x ∉ s.used := by
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx
    · exact .inr ht
    · exact .inl hx
  -- 503: nothing has changed but what the request was told
  have refuse : ∀ d, Live ord { s with disk := d } h l → s.j.broken = true →
      Live ord (S.settle { s with disk := d, used := t :: s.used, refused := t :: s.refused, waiting := s.waiting ++ [⟨s.j.seq, h, none⟩] }) h l := by
    intro d i' hb
    have : Live ord { s with disk := d, used := t :: s.used, refused := t :: s.refused, waiting := s.waiting ++ [⟨s.j.seq, h, none⟩] } h l :=
      { i' with
        split := i'.split, cells := i'.cells, whole := i'.whole, old := i'.old, lies := i'.lies
        file := i'.file.used hu hr'
        waiting := fun w hw => have h1 := i'.waitRead w hw; ⟨h1.1, h1.2.1, h1.2.2.1, fun x hx => ⟨hu x (h1.2.2.2 x hx).1, (h1.2.2.2 x hx).2⟩⟩
        clean := fun x hx => ⟨hu x (i'.clean x hx).1, List.not_mem_cons_of_ne_of_not_mem (fun e => ht (e ▸ (i'.clean x hx).1)) (i'.clean x hx).2.1, (i'.clean x hx).2.2⟩
        doubt := fun hb' => by simp [hb] at hb'
        sub := fun x hx => by
          rcases hx with hx | hx
          · rcases List.mem_cons.mp hx with rfl | hx
            · simp
            · exact hu x (i'.sub x (.inl hx))
          · exact hu x (i'.sub x (.inr hx)) }
    rw [this.settle]; exact this
  -- the write itself, from a state that is not broken
  have wrote : ∀ d (s₂ : S T), s₂ = { s with disk := d, j := { s.j with broken := false }, refused := s.doubt ++ s.refused, doubt := [] } → Live ord s₂ h l →
      (writeCode { s.j with broken := false } t).Holds d (Rest ord s.told s.refused (t :: s.used)) fun d (j, no) =>
        if no < 0 then Live ord (S.settle { s with j, disk := d, used := t :: s.used, refused := t :: s.refused, waiting := s.waiting ++ [⟨j.seq, h, none⟩] }) h l
        else Live ord (S.settle { s with j, disk := d, used := t :: s.used, mem := some (h ++ [t]), waiting := s.waiting ++ [⟨no.toNat, h ++ [t], some t⟩] }) (h ++ [t]) (l ++ [t]) := by
    intro d s₂ hs₂ i₂
    subst hs₂
    refine (i₂.write rfl ht).imp (fun d h => h.used (fun _ h => h) fun x hx => .inl (List.mem_append_right _ hx)) ?_
    rintro d ⟨j, no⟩ (⟨h1, i₃⟩ | ⟨h1, i₃⟩)
    · simp only at h1 i₃ ⊢
      rw [ite_eq_left h1]
      exact Live.settled (refused' := t :: (s.doubt ++ s.refused)) i₃ fun x => by simp only [List.mem_cons, List.mem_append]; grind
    · simp only at h1 i₃ ⊢
      rw [ite_eq_right (by omega)]
      have : no.toNat = j.seq := by omega
      rw [this]
      exact Live.settled (refused' := s.doubt ++ s.refused) i₃ fun x => by simp only [List.mem_append]; grind
  cases hb : s.j.broken with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    have hd := i.doubt hb
    have hj : ({ s.j with broken := false } : J) = s.j := by rw [← hb]
    have this_ : Live ord { s with doubt := [] } h l := by have : { s with doubt := [] } = s := by cases s; simp_all
                                                           rw [this]; exact i
    have := wrote s.disk _ rfl (by rw [hd, hj]; simp only [List.nil_append]; exact this_)
    rwa [hj] at this
  | true =>
    simp only [ite_true]
    split
    · show ite _ _ _
      rw [ite_eq_left (by simp)]
      exact refuse s.disk i hb
    · rename_i hd
      have hd : s.j.done = s.j.seq := by simpa using hd
      refine i.repair hb hd (fun d h => h.used hu fun x hx => .inl hx) ?_ ?_
      · intro d i'
        simp only [hb, ite_true]
        show ite _ _ _
        rw [ite_eq_left (by simp)]
        exact refuse d i' hb
      · intro d i'
        simp only [Bool.false_eq_true, ite_false]
        exact wrote d _ rfl i'

/-! ## `data_sync` -/

theorem FileOk.tell {ord : Prop} {f : File T} {m told told' refused used} (h : FileOk ord f m told refused used) (ht : ∀ t ∈ told', t <+: f.start ++ m) :
    FileOk ord f m told' refused used := { h with told := ht }

/-- After a failed fsync the tables hold what the disk holds. -/
theorem Live.mem_eq {ord : Prop} {s : S T} {h l} (i : Live ord s h l) : (read (s.disk.main.cells.take s.j.size)).map (s.disk.main.start ++ ·) = some h := by
  rw [i.cells, read_lines, i.split]; rfl

theorem Live.sync {ord : Prop} {s : S T} {h l} (i : Live ord s h l) :
    (dataSync fixed s.j).Holds s.disk (Rest ord s.told s.refused s.used) fun d (j, no) =>
      let lost (w : Wait T) := decide (j.lostFrom < w.no ∧ w.no ≤ j.lostTo)
      if no < 0 then
        Live ord (S.settle { s with
          j, disk := d, waiting := []
          mem := (read (d.main.cells.take j.size)).map (d.main.start ++ ·)
          told := s.told ++ (s.waiting.filter (!lost ·)).map (·.seen)
          refused := s.refused, doubt := (s.waiting.filter lost).filterMap (·.own) ++ s.doubt }) (s.disk.main.start ++ l.take s.j.doneSize) (l.take s.j.doneSize) ∧
        j.lostFrom = s.j.done ∧ j.lostTo = s.j.seq
      else Live ord { s with j, disk := d, waiting := [], told := s.told ++ s.waiting.map (·.seen), mem := some h } h l := by
  unfold dataSync
  have hdl := i.durLen
  have hds := i.doneLe
  split
  · rename_i hd
    have hsz := i.seq.2 hd
    show ite _ _ _
    rw [ite_eq_right (by simp)]
    exact { i with
      mem := rfl, split := i.split, cells := i.cells, whole := i.whole, old := i.old, lies := i.lies, waiting := by simp
      file := i.file.tell fun t ht => by
        rcases List.mem_append.mp ht with ht | ht
        · exact i.file.told t ht
        · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ht
          exact (i.waiting w hw).2.2.1 (by have := (i.waiting w hw).1; omega) }
  · rename_i hd
    have hlies : s.disk.main.lies = false := by
      cases hl : s.disk.main.lies with
      | false => rfl
      | true => exact absurd (i.lies hl).2.2 hd
    refine ⟨i.rest, fun r => ?_⟩
    cases r with
    | ok =>
      show ite _ _ _
      rw [ite_eq_right (by simp)]
      have hlen : l.take s.j.size = l := List.take_of_length_le (by rw [i.size]; exact Nat.le_refl _)
      have hf := i.file.sync hlies (m' := l) (by rw [i.size]; exact i.cells) (List.take_prefix _ _)
      have hfs : s.disk.main.fsyncOk = { s.disk.main with safe := true, base := s.disk.main.cells, pend := [] } := by simp only [File.fsyncOk, hlies, Bool.false_eq_true, ite_false]
      refine { i with
        mem := rfl, split := ?_, cells := ?_, whole := ?_, old := i.old, lies := ?_, waiting := by simp, file := ?_
        doneLe := Nat.le_refl _, seq := ⟨Nat.le_refl _, fun _ => rfl⟩ }
      · simp only [Sys.on, hfs]; exact i.split
      · simp only [Sys.on, hfs]; exact i.cells
      · simp only [Sys.on, hfs]; exact i.whole
      · simp only [Sys.on, hlen]
        refine hf.tell fun t ht => ?_
        have hst : s.disk.main.fsyncOk.start = s.disk.main.start := by rw [hfs]
        rw [hst, ← i.split]
        rcases List.mem_append.mp ht with ht | ht
        · exact (i.file.told t ht).trans i.durable
        · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ht
          exact (i.waiting w hw).2.1
      · simp only [Sys.on, hfs, hlies]; simp
    | no b =>
      have e' : (Res.no b == Res.ok) = false := rfl
      rw [e']
      simp only [Bool.false_eq_true, ite_false, fixed, ite_true]
      -- the state that is left, before the cut
      let D := (s.waiting.filter fun w => decide (s.j.done < w.no ∧ w.no ≤ s.j.seq)).filterMap (·.own) ++ s.doubt
      have x : Live ord { s with
          j := { s.j with size := s.j.doneSize, lostFrom := s.j.done, lostTo := s.j.seq, seq := s.j.seq + 1, done := s.j.seq + 1, broken := true, losses := s.j.losses + 1 }
          disk := Sys.sync.on s.disk (.no b), waiting := [], mem := some (s.disk.main.start ++ l.take s.j.doneSize)
          told := s.told ++ (s.waiting.filter fun w => !decide (s.j.done < w.no ∧ w.no ≤ s.j.seq)).map (·.seen), doubt := D }
          (s.disk.main.start ++ l.take s.j.doneSize) (l.take s.j.doneSize) := by
        have htt : (l.take s.j.doneSize).take s.j.doneSize = l.take s.j.doneSize := by rw [List.take_take, Nat.min_self]
        refine ⟨rfl, rfl, hdl, ?_, by simp, ?_, Nat.le_refl _, i.old, fun _ => ⟨rfl, rfl, rfl⟩, ⟨Nat.le_refl _, fun _ => rfl⟩, by simp, ?_, by simp, ?_⟩
        · show s.disk.main.cells.take s.j.doneSize = _
          rw [← Nat.min_eq_left hds, ← List.take_take, i.cells, Nat.min_eq_left hds, List.map_take]
        · simp only [htt]
          refine (i.file.same _).tell fun t ht => ?_
          rcases List.mem_append.mp ht with ht | ht
          · exact i.file.told t ht
          · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ht
            obtain ⟨hw, hl⟩ := List.mem_filter.mp hw
            have h1 := i.waiting w hw
            simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hl
            exact h1.2.2.1 (by have := h1.1; omega)
        · intro t ht
          have hh := i.clean t (i.durable.subset ht)
          refine ⟨hh.1, hh.2.1, not_mem_append (fun hm => ?_) hh.2.2⟩
          obtain ⟨w, hw, ho⟩ := List.mem_filterMap.mp hm
          obtain ⟨hw, hl⟩ := List.mem_filter.mp hw
          simp only [decide_eq_true_eq] at hl
          exact ((i.waiting w hw).2.2.2 t ho).2 hl.1 ht
        · intro t ht
          rcases ht with ht | ht
          · exact i.sub t (.inl ht)
          · rcases List.mem_append.mp ht with ht | ht
            · obtain ⟨w, hw, ho⟩ := List.mem_filterMap.mp ht
              exact ((i.waiting w (List.mem_filter.mp hw).1).2.2.2 t ho).1
            · exact i.sub t (.inr ht)
      refine x.repair rfl rfl ?_ ?_ ?_
      · intro d hr
        refine ⟨let ⟨m, h1⟩ := hr.1; ⟨m, h1.tell fun t ht => h1.told t (List.mem_append_left _ ht)⟩,
          fun f hf => let ⟨m, h1⟩ := hr.2 f hf; ⟨m, h1.tell fun t ht => h1.told t (List.mem_append_left _ ht)⟩⟩
      · intro d y
        show ite _ _ _
        rw [ite_eq_left (by simp)]
        have hm := y.mem_eq
        simp only at hm ⊢
        rw [hm]
        exact ⟨y, by simp, by simp⟩
      · intro d y
        show ite _ _ _
        rw [ite_eq_left (by simp)]
        have hm := y.mem_eq
        simp only at hm ⊢
        rw [hm]
        exact ⟨y, by simp, by simp⟩

/-! ## The file written anew, the start -/

theorem Rest.new {ord : Prop} {told : List (List T)} {refused used : List T} {d : Disk T} (h : Rest ord told refused used d) (n) :
    Rest ord told refused used { d with new := n } := h

theorem Live.new {ord : Prop} {s : S T} {h l} (i : Live ord s h l) (n) : Live ord { s with disk := { s.disk with new := n } } h l := { i with }

theorem Live.compact {ord : Prop} {s : S T} {h l} (i : Live ord s h l) :
    (compact fixed s.j h).Holds s.disk (Rest ord s.told s.refused s.used) fun d a =>
      match a with | some j => ∃ l', Live ord { s with j, disk := d } h l' | none => Rest ord s.told s.refused s.used d := by
  have stay : ∀ n, (Code.sys .newDrop fun _ => Code.ret (some s.j) : Code T (Option J)).Holds { s.disk with new := n } (Rest ord s.told s.refused s.used) fun d a =>
      match a with | some j => ∃ l', Live ord { s with j, disk := d } h l' | none => Rest ord s.told s.refused s.used d := by
    intro n
    refine ⟨i.rest.new n, fun r => ?_⟩
    have e : Sys.newDrop.on { s.disk with new := n } r = { s.disk with new := none } := by cases r <;> rfl
    rw [e]
    exact ⟨l, i.new none⟩
  have hd0 : ({ s.disk with new := s.disk.new } : Disk T) = s.disk := rfl
  refine ⟨i.rest, fun r => ?_⟩
  cases r with
  | no b => exact stay s.disk.new
  | ok =>
  refine ⟨i.rest.new _, fun r => ?_⟩
  cases r with
  | no b => exact stay _
  | ok =>
  refine ⟨i.rest.new _, fun r => ?_⟩
  cases r with
  | no b => exact stay _
  | ok =>
  refine ⟨i.rest.new _, fun r => ?_⟩
  cases r with
  | no b => exact stay _
  | ok =>
  -- the new file has the name now; the old one is back after a power loss
  have e : Sys.rename.on (Sys.newSync.on ((Sys.newWrite h).on (Sys.newOpen.on s.disk .ok) .ok) .ok) .ok =
      { main := ⟨h, true, [], [], [], false⟩, new := none, old := some s.disk.main } := by simp [Sys.on, i.old]
  have hf : FileOk ord ⟨h, true, [], [], [], false⟩ [] s.told s.refused s.used :=
    ⟨rfl, rfl, fun _ => ⟨[], .inl rfl⟩, rfl, by simp, fun t ht => by simpa using (i.file.told t ht).trans i.durable, fun t ht => by
      have : t ∈ h := by simpa using ht
      exact ⟨(i.clean t this).1, (i.clean t this).2.1⟩⟩
  have hr : Rest ord s.told s.refused s.used { main := ⟨h, true, [], [], [], false⟩, new := none, old := some s.disk.main } :=
    ⟨⟨_, hf⟩, fun f hf => by cases hf; exact ⟨_, i.file⟩⟩
  rw [e]
  refine ⟨hr, fun r => ?_⟩
  cases r with
  | no b => exact hr
  | ok =>
  refine ⟨⟨⟨_, hf⟩, by simp [Sys.on]⟩, fun r => ?_⟩
  cases r with
  | no b => exact ⟨⟨_, hf⟩, by simp [Sys.on]⟩
  | ok =>
    refine ⟨[], ?_⟩
    exact { i with
      split := by simp [Sys.on], size := rfl, cells := rfl, whole := fun _ => rfl, file := hf, doneLe := Nat.le_refl _, old := rfl, lies := by simp [Sys.on]
      seq := ⟨Nat.le_refl _, fun _ => rfl⟩
      waiting := fun w hw => have h1 := i.waiting w hw
        ⟨h1.1, h1.2.1, fun _ => by simpa [Sys.on] using h1.2.1, fun t ht => ⟨(h1.2.2.2 t ht).1, fun hlt => by have := h1.1; simp only at hlt; omega⟩⟩ }

theorem Dead.start {ord : Prop} {s : S T} (i : Dead ord s) {l : List T} (hl : read s.disk.main.cells = some l) :
    (dataOpen fixed l.length).Holds { s.disk with new := none } (Rest ord s.told s.refused s.used) fun d a =>
      match a with | some j => Live ord { s with j, disk := d, mem := some (d.main.start ++ l) } (d.main.start ++ l) l | none => Rest ord s.told s.refused s.used d := by
  obtain ⟨⟨m, hf⟩, ho⟩ := i.rest
  have hm : m <+: l := read_prefix hl (by rw [hf.cells]; exact now_must hf.must hf.cuts)
  have ht := read_take hl
  refine ⟨⟨⟨m, hf⟩, ho⟩, fun r => ?_⟩
  cases r with
  | no b => exact ⟨⟨m, hf⟩, ho⟩
  | ok =>
  have hc := hf.cut (n := l.length) hm.length_le false
  have e : (Sys.cut l.length).on { s.disk with new := none } .ok =
      { s.disk with new := none, main := { s.disk.main with cells := s.disk.main.cells.take l.length, pend := s.disk.main.pend ++ [.cut l.length], lies := false } } := by
    simp [Sys.on, i.lies]
  rw [e]
  refine ⟨⟨⟨m, hc⟩, ho⟩, fun r => ?_⟩
  cases r with
  | no b => exact ⟨⟨m, hc.same _⟩, ho⟩
  | ok =>
  have hs := hc.sync rfl (m' := l) (by simp only; rw [List.take_take, Nat.min_self, ht]) hm
  refine ⟨⟨⟨l, hs⟩, ho⟩, fun r => ?_⟩
  cases r with
  | no b => exact ⟨⟨l, hs⟩, ho⟩
  | ok =>
    have hcells : ∀ n, (s.disk.main.cells.take l.length).take n = (l.map Cell.line).take n := fun n => by rw [ht]
    have hsame : l.take l.length = l := List.take_length
    refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, Nat.le_refl _, rfl, ?_, ⟨Nat.le_refl _, fun _ => rfl⟩, by simp [i.idle.1], ?_, fun _ => i.idle.2, ?_⟩
    · show (s.disk.main.cells.take l.length).take l.length = _
      rw [List.take_take, Nat.min_self, ht]
    · exact fun _ => ht
    · simp only [hsame]; exact hs
    · intro h; simp [Sys.on, File.fsyncOk] at h
    · intro t h
      have : t ∈ s.used ∧ t ∉ s.refused := by
        refine hs.known t ?_
        rcases List.mem_append.mp h with h | h
        · exact .inl h
        · exact .inr (.inl (by show Cell.line t ∈ s.disk.main.cells.take l.length; rw [ht]; exact List.mem_map_of_mem h))
      exact ⟨this.1, this.2, by simp [i.idle.2]⟩
    · intro t h; rcases h with h | h
      · exact i.sub t h
      · simp [i.idle.2] at h

/-! ## The theorems -/

/-- What is assumed of the world. (1) After a failed fsync the program is not killed, and does not end, before the lines that were
not stored have been cut off: some systems (Linux) forget that these lines are not on the disk, so the next start would
read them and believe an fsync that says they are. (2) Only with `ord`: a power loss does not keep a later write of the same
file without the ones before it. -/
def Fair [DecidableEq T] (ord : Prop) (s : S T) (a : Act T) : Prop :=
  (∀ s', step fixed s a = some s' → s'.mem = none → s'.disk.main.lies = false) ∧ (ord → ∀ fs o, a = .power fs o → inOrder fs = true)

theorem over_dead {ord : Prop} {s : S T} {d : Disk T} (h : Rest ord s.told s.refused s.used d) (hl : d.main.lies = false) (hs : ∀ t, t ∈ s.refused → t ∈ s.used) :
    Dead ord (s.over d) := ⟨rfl, h, hl, ⟨rfl, rfl⟩, hs⟩

variable [DecidableEq T]

theorem steps {ord : Prop} {s s' : S T} {a : Act T} (i : (∃ h l, Live ord s h l) ∨ Dead ord s) (hf : Fair ord s a) (hs : step fixed s a = some s') :
    (∃ h l, Live ord s' h l) ∨ Dead ord s' := by
  have hfair := hf.1 s' hs
  cases a with
  | commit t rs =>
    rcases i with ⟨h, l, i⟩ | i
    · obtain ⟨j₀, disk₀, mem₀, waiting₀, told₀, refused₀, doubt₀, used₀⟩ := s
      obtain rfl : mem₀ = some h := i.mem
      simp only [step, Option.bind_eq_bind, Option.bind_some] at hs
      split at hs
      · simp at hs
      · rename_i ht
        have := (i.commit ht).run rs
        split at hs
        · rename_i d hd
          simp only [hd] at this
          cases hs
          exact .inr (over_dead (s := ⟨j₀, disk₀, some h, waiting₀, told₀, refused₀, doubt₀, t :: used₀⟩) this (hfair rfl) fun x hx => List.mem_cons_of_mem _ (i.sub x (.inl hx)))
        · rename_i d j no hd
          simp only [hd] at this
          split at hs <;> cases hs
          · rename_i hn; rw [ite_eq_left hn] at this; exact .inl ⟨_, _, this⟩
          · rename_i hn; rw [ite_eq_right hn] at this; exact .inl ⟨_, _, this⟩
    · simp [step, i.mem] at hs
  | compact rs =>
    rcases i with ⟨h, l, i⟩ | i
    · obtain ⟨j₀, disk₀, mem₀, waiting₀, told₀, refused₀, doubt₀, used₀⟩ := s
      obtain rfl : mem₀ = some h := i.mem
      simp only [step, Option.bind_eq_bind, Option.bind_some] at hs
      split at hs
      · simp at hs
      · have := i.compact.run rs
        split at hs
        · rename_i d j hd
          simp only [hd] at this
          cases hs
          obtain ⟨l', h1⟩ := this
          exact .inl ⟨h, l', h1⟩
        · rename_i d a hne hd
          cases hs
          have h1 : Rest ord told₀ refused₀ used₀ d := by
            simp only [hd] at this
            cases a with
            | none => exact this
            | some a => cases a with
              | none => exact this
              | some j => exact absurd rfl (hne j)
          exact .inr (over_dead h1 (hfair rfl) fun x hx => i.sub x (.inl hx))
    · simp [step, i.mem] at hs
  | sync rs =>
    rcases i with ⟨h, l, i⟩ | i
    · obtain ⟨j₀, disk₀, mem₀, waiting₀, told₀, refused₀, doubt₀, used₀⟩ := s
      obtain rfl : mem₀ = some h := i.mem
      simp only [step, Option.bind_eq_bind, Option.bind_some] at hs
      have := i.sync.run rs
      split at hs
      · rename_i d hd
        simp only [hd] at this
        cases hs
        exact .inr (over_dead this (hfair rfl) fun x hx => i.sub x (.inl hx))
      · rename_i d j no hd
        simp only [hd] at this
        split at hs <;> cases hs
        · rename_i hn; rw [ite_eq_left hn] at this; exact .inl ⟨_, _, this.1⟩
        · rename_i hn; rw [ite_eq_right hn] at this; exact .inl ⟨_, _, this⟩
    · simp [step, i.mem] at hs
  | read =>
    rcases i with ⟨h, l, i⟩ | i
    · obtain ⟨j₀, disk₀, mem₀, waiting₀, told₀, refused₀, doubt₀, used₀⟩ := s
      obtain rfl : mem₀ = some h := i.mem
      simp only [step, Option.bind_eq_bind, Option.bind_some] at hs
      cases hs
      exact .inl ⟨h, l, { i with waiting := i.waitRead }⟩
    · simp [step, i.mem] at hs
  | fetch =>
    rcases i with ⟨h, l, i⟩ | i
    · obtain ⟨j₀, disk₀, mem₀, waiting₀, told₀, refused₀, doubt₀, used₀⟩ := s
      obtain rfl : mem₀ = some h := i.mem
      simp only [step, Option.bind_eq_bind, Option.bind_some, fixed, Bool.true_and] at hs
      split at hs
      · simp at hs
      · rename_i hd
        cases hs
        have hd : j₀.done = j₀.seq := by simpa using hd
        refine .inl ⟨h, l, { i with file := i.file.tell fun t ht => ?_ }⟩
        rcases List.mem_append.mp ht with ht | ht
        · exact i.file.told t ht
        · simp only [List.mem_singleton] at ht; subst ht
          have h1 := i.seq.2 hd
          have h2 := i.size
          have h3 := i.split
          simp only at h1 h2 h3 ⊢
          rw [h1, ← h2, List.take_length, ← h3]; exact List.prefix_refl _
    · simp [step, i.mem] at hs
  | kill =>
    rcases i with ⟨h, l, i⟩ | i
    · obtain ⟨j₀, disk₀, mem₀, waiting₀, told₀, refused₀, doubt₀, used₀⟩ := s
      obtain rfl : mem₀ = some h := i.mem
      simp only [step, Option.bind_eq_bind, Option.bind_some] at hs
      cases hs
      exact .inr (over_dead i.rest (hfair rfl) fun x hx => i.sub x (.inl hx))
    · simp [step, i.mem] at hs
  | power fs o =>
    simp only [step] at hs
    cases hs
    have hr : Rest ord s.told s.refused s.used s.disk ∧ ∀ t, t ∈ s.refused → t ∈ s.used := by
      rcases i with ⟨h, l, i⟩ | i
      · exact ⟨i.rest, fun t h => i.sub t (.inl h)⟩
      · exact ⟨i.rest, i.sub⟩
    refine .inr (over_dead ⟨?_, by simp⟩ (hfair rfl) hr.2)
    have : ∃ m, FileOk ord (if o then s.disk.old.getD s.disk.main else s.disk.main) m s.told s.refused s.used := by
      split
      · cases ho : s.disk.old with
        | none => exact hr.1.1
        | some f => exact hr.1.2 f ho
      · exact hr.1.1
    obtain ⟨m, h1⟩ := this
    exact ⟨m, h1.power fs fun hord => hf.2 hord fs o rfl⟩
  | start rs =>
    rcases i with ⟨h, l, i⟩ | i
    · simp [step, i.mem] at hs
    · obtain ⟨j₀, disk₀, mem₀, waiting₀, told₀, refused₀, doubt₀, used₀⟩ := s
      obtain rfl : mem₀ = none := i.mem
      simp only [step, Option.isSome_none, Bool.false_eq_true, ite_false, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
      obtain ⟨l, hl, hs⟩ := hs
      have := (i.start hl).run rs
      split at hs
      · rename_i d j hd
        simp only [hd] at this
        cases hs
        exact .inl ⟨_, _, this⟩
      · rename_i d a hne hd
        cases hs
        have h1 : Rest ord told₀ refused₀ used₀ d := by
          simp only [hd] at this
          cases a with
          | none => exact this
          | some a => cases a with
            | none => exact this
            | some j => exact absurd rfl (hne j)
        exact .inr ⟨rfl, h1, hfair rfl, i.idle, i.sub⟩

theorem reached {ord : Prop} {s : S T} (h : Reach fixed (Fair ord) s) : (∃ h l, Live ord s h l) ∨ Dead ord s := by
  induction h with
  | init =>
    refine .inl ⟨[], [], ?_⟩
    refine ⟨rfl, rfl, rfl, rfl, fun _ => rfl, ⟨rfl, rfl, fun _ => ⟨[], .inl rfl⟩, rfl, ?_, ?_, ?_⟩, Nat.le_refl _, rfl, ?_, ⟨Nat.le_refl _, fun _ => rfl⟩, ?_, ?_, fun _ => rfl, ?_⟩ <;> simp [init]
  | step a _ hf hs ih => exact steps ih hf hs

/-- **What was answered survives, and nobody has seen what a crash takes back.** Whatever was told to anybody (`told`: for each
answer and each `fetch` all changes that it could know of) is still in the tables, in the same order, whenever the program
runs: after kills, power losses with torn and lost writes, failed writes and fsyncs, and while or after the file is
written anew. -/
theorem told_stays {s : S T} (h : Reach fixed (Fair False) s) {m : List T} (hm : s.mem = some m) : ∀ t ∈ s.told, t <+: m := by
  rcases reached h with ⟨h', l, i⟩ | i
  · rw [i.mem] at hm; cases hm
    exact fun t ht => (i.file.told t ht).trans i.durable
  · simp [i.mem] at hm

/-- **500 and 503 mean: it did not happen,** also after a power loss, for all requests that were told so, as soon as the disk
has taken an fsync after the failure (until then they are in `doubt`). -/
theorem refused_stays {s : S T} (h : Reach fixed (Fair False) s) {m : List T} (hm : s.mem = some m) : ∀ t ∈ s.refused, t ∉ m := by
  rcases reached h with ⟨h', l, i⟩ | i
  · rw [i.mem] at hm; cases hm
    exact fun t ht h' => (i.clean t h').2.1 ht
  · simp [i.mem] at hm

/-- **It starts again,** if writes of one file reach the disk in their order: the file can be read, holds everything that was told, and
if the disk works, the program runs with exactly what it has read. -/
theorem starts_again {s : S T} (h : Reach fixed (Fair True) s) (hm : s.mem = none) :
    ∃ l, read s.disk.main.cells = some l ∧ (∀ t ∈ s.told, t <+: s.disk.main.start ++ l) ∧
      ∃ s', step fixed s (.start [.ok, .ok, .ok]) = some s' ∧ s'.mem = some (s.disk.main.start ++ l) := by
  rcases reached h with ⟨h', l, i⟩ | i
  · simp [i.mem] at hm
  · obtain ⟨⟨m, hf⟩, _⟩ := i.rest
    have ht := (hf.tidy trivial).last
    rw [← hf.cells] at ht
    obtain ⟨l, hl⟩ := read_tidy ht
    refine ⟨l, hl, fun t ht => (hf.told t ht).trans ?_, ?_⟩
    · obtain ⟨r, hr⟩ := read_prefix hl (by rw [hf.cells]; exact now_must hf.must hf.cuts)
      exact ⟨r, by rw [List.append_assoc, hr]⟩
    · refine ⟨_, by simp only [step, hm, Option.isSome_none, Bool.false_eq_true, ite_false, hl, Option.bind_eq_bind, Option.bind_some, dataOpen, fixed, Code.run]; rfl, ?_⟩
      simp [Sys.on, File.fsyncOk, i.lies]

omit [DecidableEq T] in
theorem S.settle_same (s : S T) : s.settle.waiting = s.waiting ∧ s.settle.told = s.told ∧ ∀ t ∈ s.doubt, t ∈ s.settle.refused ∨ t ∈ s.settle.doubt := by
  unfold S.settle
  cases s.j.broken with
  | true => exact ⟨rfl, rfl, fun _ h => .inr h⟩
  | false => exact ⟨rfl, rfl, fun _ h => .inl (List.mem_append_left _ h)⟩

/-- **A failed fsync leads to the state that SPEC-ops.md promises:** the tables hold what the disk holds; every answer that waited has
either known nothing of what is lost, and was sent, or its own change is not in the tables; nobody waits any more. -/
theorem after_loss {ord : Prop} {s s' : S T} {b : Bool} {rs : List Res} (h : Reach fixed (Fair ord) s) {m : List T} (hm : s.mem = some m) (hd : s.j.done ≠ s.j.seq)
    (hs : step fixed s (.sync (.no b :: rs)) = some s') (ha : s'.mem ≠ none) :
    ∃ m', s'.mem = some m' ∧ m' <+: m ∧ (∀ t ∈ s.told, t <+: m') ∧ s'.waiting = [] ∧
      ∀ w ∈ s.waiting, (w.seen ∈ s'.told ∧ w.seen <+: m') ∨ (∀ t, w.own = some t → t ∉ m' ∧ (t ∈ s'.refused ∨ t ∈ s'.doubt)) := by
  rcases reached h with ⟨h', l, i⟩ | i
  · rw [i.mem] at hm; cases hm
    simp only [step, i.mem, Option.bind_eq_bind, Option.bind_some] at hs
    have hr := i.sync.run (.no b :: rs)
    have hneg : ∀ d j no, (dataSync fixed s.j).run s.disk (.no b :: rs) = (d, some (j, no)) → no < 0 := by
      intro d j no hd'
      have e' : (Res.no b == Res.ok) = false := rfl
      simp only [dataSync, ite_eq_right hd, Code.run, e', Bool.false_eq_true, ite_false, fixed, ite_true, repair] at hd'
      rcases rs with _ | ⟨r1, rs⟩
      · simp [Code.run] at hd'
      · cases h1 : (r1 == Res.ok) with
        | false => simp only [Code.run, h1, Bool.not_false, ite_true, Prod.mk.injEq, Option.some.injEq] at hd'; omega
        | true =>
          rcases rs with _ | ⟨r2, rs⟩
          · simp [Code.run, h1] at hd'
          · simp only [Code.run, h1, Bool.not_true, Bool.false_eq_true, ite_false, Prod.mk.injEq, Option.some.injEq] at hd'; omega
    split at hs
    · cases hs; simp [S.over] at ha
    · rename_i d j no hd'
      have hn := hneg d j no hd'
      simp only [hd'] at hr
      rw [ite_eq_left hn] at hs hr
      cases hs
      obtain ⟨x, h1, h2⟩ := hr
      refine ⟨_, x.mem, i.durable, fun t ht => i.file.told t ht, ?_, ?_⟩
      · exact (S.settle_same _).1
      · intro w hw
        have hw' := i.waiting w hw
        by_cases hlost : s.j.done < w.no
        · refine .inr fun t ht => ⟨(hw'.2.2.2 t ht).2 hlost, ?_⟩
          have : t ∈ (s.waiting.filter fun w => decide (j.lostFrom < w.no ∧ w.no ≤ j.lostTo)).filterMap (·.own) :=
            List.mem_filterMap.mpr ⟨w, List.mem_filter.mpr ⟨hw, by simp only [h1, h2, decide_eq_true_eq]; exact ⟨hlost, hw'.1⟩⟩, ht⟩
          exact (S.settle_same _).2.2 t (List.mem_append_left _ this)
        · refine .inl ⟨?_, hw'.2.2.1 (by omega)⟩
          have : w.seen ∈ (s.waiting.filter fun w => !decide (j.lostFrom < w.no ∧ w.no ≤ j.lostTo)).map (·.seen) :=
            List.mem_map_of_mem (List.mem_filter.mpr ⟨hw, by simp only [h1, h2, Bool.not_eq_true', decide_eq_false_iff_not]; omega⟩)
          rw [(S.settle_same _).2.1]; exact List.mem_append_right _ this
  · simp [i.mem] at hm

end Journal

#print axioms Journal.told_stays
#print axioms Journal.refused_stays
#print axioms Journal.starts_again
#print axioms Journal.after_loss
