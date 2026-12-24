import Model
/-!
# The journal of one thread keeps its promises

For any changes, any results of the system calls, a kill after any of them, and any number of power losses, one after
another. `Fixes` = `fixed`: what holds for today's code without them is shown in `Today.lean`.
-/
namespace Journal
set_option linter.unusedSectionVars false
variable {T : Type} [DecidableEq T]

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

theorem Tidy.app {l : List (Cell T)} {os : List (FOp T)} {c : Cell T} (hc : c ≠ .bad) (h : Tidy l os) (hl : ∃ m : List T, File.now l os = m.map .line) :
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
    | bad => exact absurd rfl hc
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
    | bad => simp [read] at h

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
structure FileOk (ord : Prop) (f : File T) (m : List T) (told : List (List T)) (refused used : List T) (was : List (List T)) : Prop where
  safe : f.safe = true
  cells : f.cells = File.now f.base f.pend
  tidy : ord → Tidy f.base f.pend
  must : f.base.take m.length = m.map .line
  cuts : ∀ n, .cut n ∈ f.pend → m.length ≤ n
  told : ∀ t ∈ told, t <+: f.start ++ m
  known : ∀ t, t ∈ f.start ∨ .line t ∈ f.base ∨ .app (.line t) ∈ f.pend → t ∈ used ∧ t ∉ refused
  /-- every beginning that the file ever had since its last fsync is one of a state that a request had made -/
  had : ∀ (n : Nat) (k : List T), (File.now f.base (f.pend.take n)).take k.length = k.map .line → ∃ h ∈ was, f.start ++ k <+: h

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
        | bad => simp only [power]; exact ih (this .bad) hc' fs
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
        | bad =>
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
        | bad => simp [inOrder] at ho
      | cut n =>
        cases f with
        | done => exact ih h.2 fs ho
        | torn =>
          have : fs = [] := by simpa [inOrder] using ho
          subst this
          have := h.2.start
          cases os <;> simpa [power] using this
        | bad => simp [inOrder] at ho

/-- What is left after a power loss is what was there at some moment, with some lines spoiled. -/
theorem power_had {base x : List (Cell T)} {pend : List (FOp T)} (hx : x.length = base.length ∧ ∀ (i : Nat) (t : T), x[i]? = some (.line t) → base[i]? = some (.line t)) (fs : List Fate) :
    ∃ n, (power x pend fs).length = (File.now base (pend.take n)).length ∧
      ∀ (i : Nat) (t : T), (power x pend fs)[i]? = some (.line t) → (File.now base (pend.take n))[i]? = some (.line t) := by
  induction pend generalizing base x fs with
  | nil => refine ⟨0, ?_⟩; cases fs <;> simpa [power, File.now] using hx
  | cons o os ih =>
    cases fs with
    | nil => exact ⟨0, by simpa [power, File.now] using hx⟩
    | cons f fs =>
      obtain ⟨h1, h2⟩ := hx
      cases o with
      | app c =>
        have : ∀ y : Cell T, (y = c ∨ ∀ t, y ≠ .line t) → (x ++ [y]).length = (base ++ [c]).length ∧
            ∀ (i : Nat) (t : T), (x ++ [y])[i]? = some (.line t) → (base ++ [c])[i]? = some (.line t) := by
          intro y hy
          refine ⟨by simp [h1], fun i t hi => ?_⟩
          rw [List.getElem?_append] at hi ⊢
          rw [← h1]
          split at hi
          · rename_i hlt; rw [ite_eq_left hlt]; exact h2 i t hi
          · rename_i hlt; rw [ite_eq_right hlt]; grind
        cases f with
        | done => obtain ⟨n, hn⟩ := ih (this c (.inl rfl)) fs; exact ⟨n + 1, by simpa [power, FOp.on, File.now] using hn⟩
        | torn => obtain ⟨n, hn⟩ := ih (this .half (.inr (by simp))) fs; exact ⟨n + 1, by simpa [power, FOp.on, File.now] using hn⟩
        | bad => obtain ⟨n, hn⟩ := ih (this .bad (.inr (by simp))) fs; exact ⟨n + 1, by simpa [power, FOp.on, File.now] using hn⟩
      | cut k =>
        have : (x.take k).length = (base.take k).length ∧ ∀ (i : Nat) (t : T), (x.take k)[i]? = some (.line t) → (base.take k)[i]? = some (.line t) := by
          refine ⟨by simp [h1], fun i t hi => ?_⟩
          rw [List.getElem?_take] at hi ⊢
          split at hi
          · rename_i hlt; rw [ite_eq_left hlt]; exact h2 i t hi
          · simp at hi
        obtain ⟨n, hn⟩ := ih this fs
        cases f <;> exact ⟨n + 1, by simpa [power, FOp.on, File.now] using hn⟩

theorem lines_of {x y : List (Cell T)} (h : ∀ (i : Nat) (t : T), x[i]? = some (.line t) → y[i]? = some (.line t)) {k : List T}
    (hk : x.take k.length = k.map .line) : y.take k.length = k.map .line := by
  apply List.ext_getElem?
  intro i
  have h1 := congrArg (·[i]?) hk
  simp only [List.getElem?_take, List.getElem?_map] at h1 ⊢
  split
  · rename_i hi
    rw [ite_eq_left hi] at h1
    rw [List.getElem?_eq_getElem hi] at h1 ⊢
    exact h i _ h1
  · rename_i hi; rw [List.getElem?_eq_none (by omega)]; rfl

theorem FileOk.power {ord : Prop} {f : File T} {m told refused used was} (h : FileOk ord f m told refused used was) (fs : List Fate) (ho : ord → inOrder fs = true) :
    FileOk ord (f.afterPower fs) m told refused used was := by
  simp only [File.afterPower, h.safe, ite_true]
  refine ⟨rfl, rfl, fun o => power_tidy (h.tidy o) fs (ho o), power_must h.must h.cuts fs, by simp, h.told, ?_, ?_⟩
  rotate_left
  · intro n k hk
    obtain ⟨n', _, h2⟩ := power_had (x := f.base) (base := f.base) (pend := f.pend) ⟨rfl, fun _ _ h => h⟩ fs
    simp only [List.take_nil] at hk
    exact h.had n' k (lines_of h2 hk)
  intro t ht
  refine h.known t ?_
  rcases ht with ht | ht | ht
  · exact .inl ht
  · exact .inr (power_known fs ht)
  · simp at ht

theorem FileOk.used {ord : Prop} {f : File T} {m told refused refused' used used' was was'} (h : FileOk ord f m told refused used was) (hu : ∀ t ∈ used, t ∈ used')
    (hr : ∀ t ∈ refused', t ∈ refused ∨ t ∉ used) (hw : ∀ h ∈ was, h ∈ was') : FileOk ord f m told refused' used' was' :=
  ⟨h.safe, h.cells, h.tidy, h.must, h.cuts, h.told, fun t ht => ⟨hu t (h.known t ht).1, fun h' => by
    have := h.known t ht
    rcases hr t h' with h'' | h''
    · exact this.2 h''
    · exact h'' this.1⟩, fun n k hk => let ⟨x, h1, h2⟩ := h.had n k hk; ⟨x, hw x h1, h2⟩⟩

/-- The lines that the running system shows. -/
theorem FileOk.shown {ord : Prop} {f : File T} {m told refused used was} (h : FileOk ord f m told refused used was) {t} (ht : .line t ∈ f.cells) : t ∈ used ∧ t ∉ refused := by
  rw [h.cells] at ht; exact h.known t (.inr (now_known ht))

theorem FileOk.app {ord : Prop} {f : File T} {m told refused used was} (h : FileOk ord f m told refused used was) {c : Cell T} (hb : c ≠ .bad) (hl : ∃ l : List T, f.cells = l.map .line)
    (hc : ∀ t, c = .line t → t ∈ used ∧ t ∉ refused) (hw : ∀ t l, c = .line t → f.cells = l.map .line → ∃ h ∈ was, f.start ++ (l ++ [t]) <+: h) :
    FileOk ord { f with cells := f.cells ++ [c], pend := f.pend ++ [.app c] } m told refused used was := by
  refine ⟨h.safe, by simp only [File.now, List.foldl_append, h.cells]; rfl, fun o => (h.tidy o).app hb (h.cells ▸ hl), h.must, ?_, h.told, ?_, ?_⟩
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
  · intro n k hk
    by_cases hn : n ≤ f.pend.length
    · rw [List.take_append_of_le_length hn] at hk; exact h.had n k hk
    · have htn : (f.pend ++ [FOp.app c]).take n = f.pend ++ [.app c] := List.take_of_length_le (by simp; omega)
      have e : File.now f.base (f.pend ++ [.app c]) = f.cells ++ [c] := by simp only [File.now, List.foldl_append, h.cells]; rfl
      simp only [htn, e] at hk
      by_cases hk' : k.length ≤ f.cells.length
      · rw [List.take_append_of_le_length hk', h.cells] at hk
        exact h.had f.pend.length k (by rwa [List.take_length])
      · obtain ⟨l, hl⟩ := hl
        rw [List.take_of_length_le (by simp; omega)] at hk
        rcases List.eq_nil_or_concat k with rfl | ⟨k, t, rfl⟩
        · simp at hk'
        · simp only [List.concat_eq_append, List.map_append, List.map_cons, List.map_nil] at hk
          obtain ⟨h1, h2⟩ := List.append_inj' hk rfl
          simpa only [List.concat_eq_append] using hw t k (by simpa using h2) h1

theorem FileOk.cut {ord : Prop} {f : File T} {m told refused used was} (h : FileOk ord f m told refused used was) {n : Nat} (hn : m.length ≤ n) (b : Bool) :
    FileOk ord { f with cells := f.cells.take n, pend := f.pend ++ [.cut n], lies := b } m told refused used was := by
  refine ⟨h.safe, by simp only [File.now, List.foldl_append, h.cells]; rfl, fun o => (h.tidy o).cut, h.must, ?_, h.told, ?_, ?_⟩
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
  · intro j k hk
    by_cases hj : j ≤ f.pend.length
    · rw [List.take_append_of_le_length hj] at hk; exact h.had j k hk
    · have htn : (f.pend ++ [FOp.cut (T := T) n]).take j = f.pend ++ [.cut n] := List.take_of_length_le (by simp; omega)
      have e : File.now f.base (f.pend ++ [.cut n]) = f.cells.take n := by simp only [File.now, List.foldl_append, h.cells]; rfl
      simp only [htn, e] at hk
      refine h.had f.pend.length k ?_
      rw [List.take_length, ← h.cells]
      have h1 := length_of_take hk
      rw [List.length_take] at h1
      rwa [List.take_take, Nat.min_eq_left (by omega)] at hk

/-- An fsync that did what it said: the file must hold all that the system shows. -/
theorem FileOk.sync {ord : Prop} {f : File T} {m told refused used was} (h : FileOk ord f m told refused used was) {m'} (hl : f.lies = false)
    (hm : f.cells.take m'.length = m'.map .line) (hp : m <+: m') : FileOk ord f.fsyncOk m' told refused used was := by
  simp only [File.fsyncOk, hl, Bool.false_eq_true, ite_false]
  refine ⟨rfl, rfl, fun o => ?_, hm, by simp, fun t ht => (h.told t ht).trans ?_, ?_, fun n k hk => ?_⟩
  · have := (h.tidy o).last; rw [← h.cells] at this; exact this
  · obtain ⟨r, rfl⟩ := hp; exact ⟨r, by simp⟩
  · intro t ht
    rcases ht with ht | ht | ht
    · exact h.known t (.inl ht)
    · exact h.shown ht
    · simp at ht
  · refine h.had f.pend.length k ?_
    rw [List.take_length, ← h.cells]; simpa [File.now] using hk

theorem FileOk.same {ord : Prop} {f : File T} {m told refused used was} (h : FileOk ord f m told refused used was) (b : Bool) :
    FileOk ord { f with lies := b } m told refused used was := ⟨h.safe, h.cells, h.tidy, h.must, h.cuts, h.told, h.known, h.had⟩

theorem FileOk.syncAny {ord : Prop} {f : File T} {m told refused used was} (h : FileOk ord f m told refused used was) : FileOk ord f.fsyncOk m told refused used was := by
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
def Rest (ord : Prop) (told : List (List T)) (refused used : List T) (was : List (List T)) (d : Disk T) : Prop :=
  (∃ m, FileOk ord d.main m told refused used was) ∧ ∀ f ∈ d.old, ∃ m, FileOk ord f m told refused used was

/-- The program runs: `h` are the changes in the tables, `l` those of them that are lines of the file or will be: the last ones may be kept
until the end of the turn. -/
structure Live (ord : Prop) (s : S T) (h l : List T) : Prop where
  mem : s.mem = some h
  split : h = s.disk.main.start ++ l
  size : l.length = s.j.size
  /-- the file holds what is not kept -/
  well : s.j.broken = false → s.j.keptLost = false → ∃ w, l = w ++ s.j.kept ∧ s.disk.main.cells = w.map .line
  bad : s.j.broken = true → s.j.kept = [] ∧ s.j.keptLost = false ∧ s.disk.main.cells.take s.j.size = l.map .line
  /-- who is kept is waited for: a `data_sync` that has nothing to do forgets nobody -/
  keptDone : s.j.done = s.j.seq → s.j.kept = [] ∧ s.j.keptLost = false
  newest : ∃ x ∈ s.was, h <+: x
  file : FileOk ord s.disk.main (l.take s.j.doneSize) s.told s.refused s.used s.was
  doneLe : s.j.doneSize ≤ s.j.size
  old : s.disk.old = []
  lies : s.disk.main.lies = true → s.j.broken = true ∧ s.j.size = s.j.doneSize ∧ s.j.done = s.j.seq
  seq : s.j.done ≤ s.j.seq ∧ (s.j.done = s.j.seq ↔ s.j.doneSize = s.j.size)
  waiting : ∀ w ∈ s.waiting, w.no ≤ s.j.seq ∧ w.seen <+: h ∧ (w.no ≤ s.j.done ↔ w.seen <+: s.disk.main.start ++ l.take s.j.doneSize) ∧
    ∀ t, w.own = some t → t ∈ s.used ∧ (s.j.done < w.no → t ∉ s.disk.main.start ++ l.take s.j.doneSize)
  clean : ∀ t ∈ h, t ∈ s.used ∧ t ∉ s.refused ∧ t ∉ s.doubt
  doubt : s.j.broken = false → s.doubt = []
  sub : ∀ t, t ∈ s.refused ∨ t ∈ s.doubt → t ∈ s.used

structure Dead (ord : Prop) (s : S T) : Prop where
  mem : s.mem = none
  rest : Rest ord s.told s.refused s.used s.was s.disk
  lies : s.disk.main.lies = false
  idle : s.waiting = [] ∧ s.doubt = []
  sub : ∀ t, t ∈ s.refused → t ∈ s.used

theorem Live.rest {ord : Prop} {s : S T} {h l} (i : Live ord s h l) : Rest ord s.told s.refused s.used s.was s.disk :=
  ⟨⟨_, i.file⟩, by simp [i.old]⟩

theorem Live.durLen {ord : Prop} {s : S T} {h l} (i : Live ord s h l) : (l.take s.j.doneSize).length = s.j.doneSize := by
  rw [List.length_take, i.size]; have := i.doneLe; omega

theorem Live.durable {ord : Prop} {s : S T} {h l} (i : Live ord s h l) : s.disk.main.start ++ l.take s.j.doneSize <+: h := by
  rw [i.split]; exact ⟨l.drop s.j.doneSize, by simp⟩

theorem Live.cells {ord : Prop} {s : S T} {h l} (i : Live ord s h l) (hk : s.j.kept = []) (hn : s.j.keptLost = false) : s.disk.main.cells.take s.j.size = l.map .line := by
  cases hb : s.j.broken with
  | true => exact (i.bad hb).2.2
  | false =>
    obtain ⟨w, h1, h2⟩ := i.well hb hn
    rw [hk, List.append_nil] at h1
    subst h1
    rw [h2]; exact List.take_of_length_le (by simp [i.size])

theorem Live.unlied {ord : Prop} {s : S T} {h l} (i : Live ord s h l) (hb : s.j.broken = false) : s.disk.main.lies = false := by
  cases hl : s.disk.main.lies with
  | false => rfl
  | true => have := (i.lies hl).1; simp [hb] at this

/-! ## `jproc_write`: the lines of the turn -/

/-- Killed after any of the lines, or in the middle of one; or all are there; or it fails, and then nothing is told to anybody before
`data_sync` has seen it (`keptLost`). -/
theorem Live.writeLines {ord : Prop} {s : S T} {h l} (i : Live ord s h l) (hb : s.j.broken = false) (hn : s.j.keptLost = false) {k : J T → Code T α} {M E}
    (hM : ∀ d, Rest ord s.told s.refused s.used s.was d → M d)
    (hgood : ∀ d, Live ord { s with disk := d, j := { s.j with kept := [] } } h l → (k { s.j with kept := [] }).Holds d M E)
    (hbad : ∀ d, s.j.done ≠ s.j.seq → Live ord { s with disk := d, j := { s.j with keptLost := true } } h l → (k { s.j with keptLost := true }).Holds d M E)
    (r w : List T) (d : Disk T) (hl : l = w ++ r) (hr : r ≠ [] → s.j.done ≠ s.j.seq) (hc : d.main.cells = w.map .line) (hs : d.main.start = s.disk.main.start)
    (hold : d.old = []) (hlies : d.main.lies = false) (hf : FileOk ord d.main (l.take s.j.doneSize) s.told s.refused s.used s.was) :
    (Journal.writeLines s.j k r).Holds d M E := by
  induction r generalizing w d with
  | nil =>
    refine hgood d { i with
      split := by simp only [hs]; exact i.split
      well := fun _ _ => ⟨w, hl, hc⟩, bad := fun h => by simp [hb] at h, keptDone := fun _ => ⟨rfl, hn⟩, file := hf, old := hold, lies := fun h => by simp [hlies] at h
      waiting := by simp only [hs]; exact i.waiting }
  | cons t r ih =>
    have lost : ∀ f : File T, f.start = s.disk.main.start → f.lies = false → FileOk ord f (l.take s.j.doneSize) s.told s.refused s.used s.was →
        (k { s.j with keptLost := true }).Holds { d with main := f } M E := fun f h1 h2 h3 =>
      hbad _ (hr (by simp)) { i with
        split := by simp only [h1]; exact i.split
        well := by simp, bad := fun h => by simp [hb] at h, keptDone := fun h => absurd h (hr (by simp)), file := h3, old := hold, lies := fun h => by simp [h2] at h
        waiting := by simp only [h1]; exact i.waiting }
    refine ⟨hM _ ⟨⟨_, hf⟩, by simp [hold]⟩, fun a => ?_⟩
    cases a with
    | ok =>
      have ht : t ∈ h := by rw [i.split, hl]; simp
      refine ih (w ++ [t]) _ (by simp [hl]) (fun _ => hr (by simp)) (by simp [Sys.on, hc]) hs hold hlies ?_
      refine hf.app (by simp) ⟨w, hc⟩ (by intro x hx; cases hx; exact ⟨(i.clean t ht).1, (i.clean t ht).2.1⟩) ?_
      intro x l' hx hl'
      cases hx
      have : l' = w := by rw [hc] at hl'; exact (List.map_inj_right (by intro a b hab; cases hab; rfl)).mp hl'.symm
      subst this
      obtain ⟨x, h1, h2⟩ := i.newest
      exact ⟨x, h1, (show _ <+: h from ⟨r, by rw [i.split, hl, hs]; simp⟩).trans h2⟩
    | no b =>
      cases b with
      | false => exact lost d.main hs hlies hf
      | true => exact lost { d.main with cells := d.main.cells ++ [.half], pend := d.main.pend ++ [.app .half] } hs hlies (hf.app (by simp) ⟨w, hc⟩ (by simp) (by simp))

theorem Live.writeKept {ord : Prop} {s : S T} {h l} (i : Live ord s h l) {k : J T → Code T α} {M E} (hM : ∀ d, Rest ord s.told s.refused s.used s.was d → M d)
    (hgood : ∀ d, s.j.keptLost = false → Live ord { s with disk := d, j := { s.j with kept := [] } } h l → (k { s.j with kept := [] }).Holds d M E)
    (hbad : ∀ d, s.j.done ≠ s.j.seq → Live ord { s with disk := d, j := { s.j with keptLost := true } } h l → (k { s.j with keptLost := true }).Holds d M E) :
    (Journal.writeKept s.j k).Holds s.disk M E := by
  unfold Journal.writeKept
  cases hn : s.j.keptLost with
  | true =>
    have hj : ({ s.j with keptLost := true } : J T) = s.j := by rw [← hn]
    have := hbad s.disk (fun hd => by simp [(i.keptDone hd).2] at hn) (by rw [hj]; exact i)
    rw [hj] at this
    simpa using this
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    cases hb : s.j.broken with
    | true =>
      have hk := (i.bad hb).1
      have hj : ({ s.j with kept := [] } : J T) = s.j := by rw [← hk]
      rw [hk]
      exact hgood s.disk hn (by rw [hj]; exact i)
    | false =>
      obtain ⟨w, h1, h2⟩ := i.well hb hn
      exact i.writeLines hb hn hM (fun d => hgood d hn) hbad _ w s.disk h1 (fun hk hd => hk (i.keptDone hd).1) h2 rfl i.old (i.unlied hb) i.file

/-! ## `journal_write` -/

theorem Rest.used {ord : Prop} {told : List (List T)} {refused refused' used used' : List T} {was was' : List (List T)} {d : Disk T} (h : Rest ord told refused used was d)
    (hu : ∀ t ∈ used, t ∈ used') (hr : ∀ t ∈ refused', t ∈ refused ∨ t ∉ used) (hw : ∀ h ∈ was, h ∈ was') : Rest ord told refused' used' was' d :=
  ⟨let ⟨m, h1⟩ := h.1; ⟨m, h1.used hu hr hw⟩, fun f hf => let ⟨m, h1⟩ := h.2 f hf; ⟨m, h1.used hu hr hw⟩⟩

theorem S.settle_eq {s : S T} (h : s.j.broken = false → s.doubt = []) : s.settle = s := by
  unfold S.settle
  cases hb : s.j.broken with
  | true => rfl
  | false => have := h hb; cases s; simp_all

theorem Live.settle {ord : Prop} {s : S T} {h l} (i : Live ord s h l) : s.settle = s := S.settle_eq i.doubt

/-- Only what is in the lists matters, not their order. -/
theorem Live.lists {ord : Prop} {s : S T} {h l refused'} (i : Live ord s h l) (hr : ∀ t, t ∈ refused' ↔ t ∈ s.refused) : Live ord { s with refused := refused' } h l :=
  { i with
    file := i.file.used (fun _ h => h) (fun t ht => .inl ((hr t).mp ht)) (fun _ h => h)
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
      split := i.split, well := i.well, bad := i.bad, old := i.old, lies := i.lies, waiting := i.waiting
      file := i.file.used (fun _ h => h) (fun t ht => .inl ((hr t).mpr (.inl ht))) (fun _ h => h)
      clean := fun t ht => ⟨(i.clean t ht).1, fun h' => (i.clean t ht).2.1 ((hr t).mpr (.inl h')), fun h' => (i.clean t ht).2.1 ((hr t).mpr (.inr h'))⟩
      doubt := fun hb' => by simp [hb] at hb'
      sub := fun t ht => i.sub t (.inl ((hr t).mpr ht)) }

theorem journalWrite_eq (j : J T) (t : T) (way : Way) :
    journalWrite fixed j t way = if j.broken then if j.done ≠ j.seq then .ret (j, -2) else repair j (fun j => if j.broken then .ret (j, -2) else putLine j t way) else putLine j t way := by
  cases h : j.broken <;> simp [journalWrite, h, fixed]

/-- After `tx_commit`: refused and undone, or one more change. -/
def Committed (ord : Prop) (s : S T) (h l : List T) (t : T) (d : Disk T) (a : J T × Int) : Prop :=
  (a.2 < 0 ∧ Live ord { s with j := a.1, disk := d, used := t :: s.used, was := (h ++ [t]) :: s.was, refused := t :: s.refused, waiting := s.waiting ++ [⟨a.1.seq, h, none⟩] } h l) ∨
  (a.2 = a.1.seq ∧ Live ord { s with j := a.1, disk := d, used := t :: s.used, was := (h ++ [t]) :: s.was, mem := some (h ++ [t]), waiting := s.waiting ++ [⟨a.1.seq, h ++ [t], some t⟩] } (h ++ [t]) (l ++ [t]))

theorem Live.waitRead {ord : Prop} {s : S T} {h l} (i : Live ord s h l) : ∀ w ∈ s.waiting ++ [⟨s.j.seq, h, none⟩],
    w.no ≤ s.j.seq ∧ w.seen <+: h ∧ (w.no ≤ s.j.done ↔ w.seen <+: s.disk.main.start ++ l.take s.j.doneSize) ∧
    ∀ t, w.own = some t → t ∈ s.used ∧ (s.j.done < w.no → t ∉ s.disk.main.start ++ l.take s.j.doneSize) := by
  intro w hw
  rcases List.mem_append.mp hw with hw | hw
  · exact i.waiting w hw
  · simp only [List.mem_singleton] at hw; subst hw
    refine ⟨Nat.le_refl _, List.prefix_refl _, ⟨fun hd => ?_, fun hp => ?_⟩, by simp⟩
    · have := i.seq.2.mp (Nat.le_antisymm i.seq.1 hd)
      rw [this, ← i.size, List.take_length, ← i.split]; exact List.prefix_refl _
    · have h1 := hp.length_le
      rw [i.split] at h1
      have h2 := i.durLen
      have h3 := i.size
      have h4 := i.doneLe
      simp only [List.length_append] at h1
      exact Nat.le_of_eq (i.seq.2.mpr (by omega)).symm

/-- 500 or 503: nothing has changed but what the request was told. -/
theorem Live.refuse {ord : Prop} {s : S T} {h l t} (i : Live ord s h l) (ht : t ∉ s.used) :
    Live ord { s with used := t :: s.used, was := (h ++ [t]) :: s.was, refused := t :: s.refused, waiting := s.waiting ++ [⟨s.j.seq, h, none⟩] } h l := by
  have hu : ∀ x ∈ s.used, x ∈ t :: s.used := fun x h => List.mem_cons_of_mem _ h
  exact { i with
    split := i.split, well := i.well, bad := i.bad, old := i.old, lies := i.lies
    newest := let ⟨x, h1, h2⟩ := i.newest; ⟨x, List.mem_cons_of_mem _ h1, h2⟩
    file := i.file.used hu (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact .inr ht
      · exact .inl hx) fun x h => List.mem_cons_of_mem _ h
    waiting := fun w hw => have h1 := i.waitRead w hw; ⟨h1.1, h1.2.1, h1.2.2.1, fun x hx => ⟨hu x (h1.2.2.2 x hx).1, (h1.2.2.2 x hx).2⟩⟩
    clean := fun x hx => ⟨hu x (i.clean x hx).1, List.not_mem_cons_of_ne_of_not_mem (fun e => ht (e ▸ (i.clean x hx).1)) (i.clean x hx).2.1, (i.clean x hx).2.2⟩
    sub := fun x hx => by
      rcases hx with hx | hx
      · rcases List.mem_cons.mp hx with rfl | hx
        · simp
        · exact hu x (i.sub x (.inl hx))
      · exact hu x (i.sub x (.inr hx)) }

/-- One more change, whose line is in the file already (`d`, `kept`), or is kept. -/
theorem Live.more {ord : Prop} {s : S T} {h l t} (i : Live ord s h l) (hb : s.j.broken = false) (ht : t ∉ s.used) {d : Disk T} {kept : List T}
    (hs : d.main.start = s.disk.main.start) (hold : d.old = []) (hlies : d.main.lies = false) (hw : s.j.keptLost = false → ∃ w, l ++ [t] = w ++ kept ∧ d.main.cells = w.map .line)
    (hf : FileOk ord d.main (l.take s.j.doneSize) s.told s.refused (t :: s.used) ((h ++ [t]) :: s.was)) :
    Live ord { s with j := { s.j with size := s.j.size + 1, seq := s.j.seq + 1, kept := kept }, disk := d, used := t :: s.used, was := (h ++ [t]) :: s.was
                      mem := some (h ++ [t]), waiting := s.waiting ++ [⟨s.j.seq + 1, h ++ [t], some t⟩] } (h ++ [t]) (l ++ [t]) := by
  have hu : ∀ x ∈ s.used, x ∈ t :: s.used := fun x h => List.mem_cons_of_mem _ h
  have hds := i.doneLe
  have hq := i.seq
  have htake : (l ++ [t]).take s.j.doneSize = l.take s.j.doneSize := List.take_append_of_le_length (by rw [i.size]; exact hds)
  have hth : t ∉ h := fun hh => ht (i.clean t hh).1
  refine ⟨rfl, by simp only [hs, i.split, List.append_assoc], by simp [i.size], fun _ => hw, fun h => by simp [hb] at h, fun hd => by simp only at hd; omega, ⟨_, by simp, List.prefix_refl _⟩,
    by simp only [htake]; exact hf, by simp only; omega, hold, fun h => by simp [hlies] at h, ⟨by simp only; omega, by simp only; omega⟩, ?_, ?_, fun _ => i.doubt hb, fun x hx => hu x (i.sub x hx)⟩
  · intro w hw
    simp only [htake, hs]
    rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨h1, h2, h3, h4⟩ := i.waiting w hw
      exact ⟨by omega, h2.trans ⟨[t], rfl⟩, h3, fun x hx => ⟨hu x (h4 x hx).1, (h4 x hx).2⟩⟩
    · simp only [List.mem_singleton] at hw; subst hw
      refine ⟨Nat.le_refl _, List.prefix_refl _, ⟨fun hd => ?_, fun hp => ?_⟩, fun x hx => ?_⟩
      · simp only at hd; omega
      · have h1 : (h ++ [t]).length ≤ h.length := (hp.trans i.durable).length_le
        simp only [List.length_append, List.length_cons, List.length_nil] at h1; omega
      · cases hx
        exact ⟨by simp, fun _ hh => hth (i.durable.subset hh)⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨h1, h2, h3⟩ := i.clean x hx; exact ⟨hu x h1, h2, h3⟩
    · simp only [List.mem_singleton] at hx; subst hx
      exact ⟨by simp, fun h => ht (i.sub _ (.inl h)), fun h => ht (i.sub _ (.inr h))⟩

/-- The line is written at once, behind all the others. -/
theorem Live.write {ord : Prop} {s : S T} {h l t} (i : Live ord s h l) (hb : s.j.broken = false) (hk : s.j.kept = []) (hn : s.j.keptLost = false) (ht : t ∉ s.used) :
    (Code.sys (.write t) fun ok =>
      if ok then Code.ret ({ s.j with size := s.j.size + 1, seq := s.j.seq + 1 }, (s.j.seq : Int) + 1)
      else .sys (.cut s.j.size) fun ok => .ret ({ s.j with broken := !ok }, -1)).Holds s.disk (Rest ord s.told s.refused (t :: s.used) ((h ++ [t]) :: s.was)) (Committed ord s h l t) := by
  have hcells : s.disk.main.cells = l.map .line := by
    obtain ⟨w, h1, h2⟩ := i.well hb hn
    rw [hk, List.append_nil] at h1; rw [h1]; exact h2
  have hlies := i.unlied hb
  have hu : ∀ x ∈ s.used, x ∈ t :: s.used := fun x h => List.mem_cons_of_mem _ h
  have hww : ∀ x ∈ s.was, x ∈ (h ++ [t]) :: s.was := fun x h => List.mem_cons_of_mem _ h
  have hr : ∀ x ∈ s.refused, x ∈ s.refused ∨ x ∉ s.used := fun x h => .inl h
  have htr : t ∉ s.refused := fun h => ht (i.sub t (.inl h))
  have hdl := i.durLen
  have hds : s.j.doneSize ≤ s.j.size := i.doneLe
  -- a write that failed: `f` shows the lines and perhaps a piece behind them
  have failed : ∀ f : File T, FileOk ord f (l.take s.j.doneSize) s.told s.refused s.used s.was → f.start = s.disk.main.start → f.lies = false →
      f.cells.take s.j.size = l.map .line →
      (Code.sys (.cut s.j.size) fun ok => Code.ret ({ s.j with broken := !ok }, (-1 : Int))).Holds { s.disk with main := f }
        (Rest ord s.told s.refused (t :: s.used) ((h ++ [t]) :: s.was)) (Committed ord s h l t) := by
    intro f hf hs hfl hc
    refine ⟨⟨⟨_, hf.used hu hr hww⟩, by simp [i.old]⟩, fun r => ?_⟩
    cases r with
    | ok =>
      refine .inl ⟨by simp, Live.refuse (s := { s with j := { s.j with broken := !true }, disk := Sys.on { s.disk with main := f } (.cut s.j.size) .ok }) ?_ ht⟩
      exact { i with
        split := by simp only [Sys.on, hs]; exact i.split
        well := fun _ _ => ⟨l, by simp [hk], hc⟩, bad := by simp, old := i.old, lies := by simp [Sys.on, hfl], doubt := fun _ => i.doubt hb
        file := hf.cut (by rw [hdl]; exact hds) _
        waiting := by simp only [Sys.on, hs]; exact i.waiting }
    | no b =>
      refine .inl ⟨by simp, Live.refuse (s := { s with j := { s.j with broken := !false }, disk := { s.disk with main := f } }) ?_ ht⟩
      exact { i with
        split := by simp only [hs]; exact i.split
        well := by simp, bad := fun _ => ⟨hk, hn, hc⟩, old := i.old, lies := by simp [hfl], doubt := by simp
        file := hf
        waiting := by simp only [hs]; exact i.waiting }
  refine ⟨⟨⟨_, i.file.used hu hr hww⟩, by simp [i.old]⟩, fun r => ?_⟩
  cases r with
  | ok =>
    have := i.more hb ht (d := (Sys.write t).on s.disk .ok) (kept := s.j.kept) rfl i.old hlies (fun _ => ⟨l ++ [t], by simp [hk], by simp [Sys.on, hcells]⟩) ?_
    · exact .inr ⟨by simp, this⟩
    · refine (i.file.used hu hr hww).app (by simp) ⟨l, hcells⟩ (by intro x hx; cases hx; exact ⟨by simp, htr⟩) ?_
      intro x l' hx hl'
      cases hx
      have : l' = l := by rw [hcells] at hl'; exact (List.map_inj_right (by intro a b hab; cases hab; rfl)).mp hl'.symm
      subst this
      exact ⟨h ++ [t], by simp, by rw [← List.append_assoc, ← i.split]; exact List.prefix_refl _⟩
  | no b =>
    cases b with
    | false => exact failed s.disk.main i.file rfl hlies (i.cells hk hn)
    | true =>
      refine failed { s.disk.main with cells := s.disk.main.cells ++ [.half], pend := s.disk.main.pend ++ [.app .half] } (i.file.app (by simp) ⟨l, hcells⟩ (by simp) (by simp)) rfl hlies ?_
      simp only
      rw [List.take_append_of_le_length (by rw [hcells]; simp [i.size])]; exact i.cells hk hn

theorem Live.put {ord : Prop} {s : S T} {h l t} (i : Live ord s h l) (hb : s.j.broken = false) (ht : t ∉ s.used) (way : Way) :
    (putLine s.j t way).Holds s.disk (Rest ord s.told s.refused (t :: s.used) ((h ++ [t]) :: s.was)) (Committed ord s h l t) := by
  have hu : ∀ x ∈ s.used, x ∈ t :: s.used := fun x h => List.mem_cons_of_mem _ h
  have hww : ∀ x ∈ s.was, x ∈ (h ++ [t]) :: s.was := fun x h => List.mem_cons_of_mem _ h
  have hr : ∀ x ∈ s.refused, x ∈ s.refused ∨ x ∉ s.used := fun x h => .inl h
  have hM : ∀ d, Rest ord s.told s.refused s.used s.was d → Rest ord s.told s.refused (t :: s.used) ((h ++ [t]) :: s.was) d := fun d h => h.used hu hr hww
  -- 503, because lines of others could not be written
  have lost : ∀ d (j : J T), Live ord { s with disk := d, j := j } h l → Committed ord s h l t d (j, -2) := fun d j x => .inl ⟨by simp, x.refuse ht⟩
  -- it is kept
  have keep : ∀ d (j : J T), j.broken = false → j.keptLost = false → Live ord { s with disk := d, j := j } h l →
      Committed ord s h l t d ({ j with size := j.size + 1, seq := j.seq + 1, kept := j.kept ++ [t] }, j.seq + 1) := by
    intro d j h1 h2 x
    refine .inr ⟨by simp, x.more (d := d) h1 ht rfl x.old (x.unlied h1) (fun _ => ?_) (x.file.used hu hr hww)⟩
    obtain ⟨w, h3, h4⟩ := x.well h1 h2
    exact ⟨w, by rw [h3]; simp, h4⟩
  cases way with
  | keep =>
    show Committed _ _ _ _ _ _ _
    split
    · exact lost _ _ i
    · rename_i hn; exact keep _ _ hb (by simpa using hn) i
  | flush =>
    refine i.writeKept hM (fun d hn x => ?_) (fun d _ x => lost d _ x)
    show Committed _ _ _ _ _ _ (ite _ _ _)
    rw [ite_eq_right (by simp [hn])]
    exact keep d _ hb hn x
  | direct =>
    refine i.writeKept hM (fun d hn x => ?_) (fun d _ x => lost d _ x)
    show (ite _ _ _ : Code T (J T × Int)).Holds _ _ _
    rw [ite_eq_right (by simp [hn])]
    exact x.write hb rfl hn ht

/-! ## After a failure -/

/-- The cut and the fsync behind it: either all is well again, or the disk still refuses. -/
theorem Live.repair {ord : Prop} {s : S T} {h l} (i : Live ord s h l) (hb : s.j.broken = true) (hd : s.j.done = s.j.seq) {k : J T → Code T α} {M E} (hM : ∀ d, Rest ord s.told s.refused s.used s.was d → M d)
    (hbad : ∀ d, Live ord { s with disk := d } h l → (k s.j).Holds d M E)
    (hgood : ∀ d, Live ord { s with disk := d, j := { s.j with broken := false }, refused := s.doubt ++ s.refused, doubt := [] } h l →
      (k { s.j with broken := false }).Holds d M E) : (Journal.repair s.j k).Holds s.disk M E := by
  obtain ⟨hk, hn, hcells⟩ := i.bad hb
  have hj : ({ s.j with broken := true } : J T) = s.j := by rw [← hb]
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
    have hlies : (s.disk.main.lies && !decide (s.disk.main.cells.take s.j.size <+: s.disk.main.base)) = false := by
      cases hl : s.disk.main.lies with
      | false => rfl
      | true =>
        have h1 := (i.lies hl).2.1
        have h2 := i.file.must
        have h3 : l.take s.j.doneSize = l := List.take_of_length_le (by rw [i.size, h1]; exact Nat.le_refl _)
        rw [h3] at h2
        have h4 : s.disk.main.cells.take s.j.size <+: s.disk.main.base := by rw [hcells, ← h2]; exact List.take_prefix _ _
        simp [h4]
    have hf := i.file.cut (n := s.j.size) (by rw [hdl]; exact hds) (s.disk.main.lies && !decide (s.disk.main.cells.take s.j.size <+: s.disk.main.base))
    refine ⟨hM _ ⟨⟨_, hf⟩, by simp [Sys.on, i.old]⟩, fun r => ?_⟩
    have hc : s.disk.main.cells.take s.j.size = l.map .line := hcells
    have hc' : (s.disk.main.cells.take s.j.size).take s.j.size = l.map .line := by rw [hc]; exact List.take_of_length_le (by simp [i.size])
    cases r with
    | no b =>
      have e' : (Res.no b == Res.ok) = false := rfl
      rw [e']
      simp only [Bool.not_false, hj]
      refine hbad _ ?_
      exact { i with
        split := i.split, well := by simp [hb], bad := fun _ => ⟨hk, hn, hc'⟩, file := hf.same _, old := i.old, waiting := i.waiting
        lies := fun _ => ⟨hb, (i.seq.2.mp hd).symm, hd⟩ }
    | ok =>
      have e' : (Res.ok == Res.ok) = true := rfl
      rw [e']
      simp only [Bool.not_true]
      refine hgood _ ?_
      have hs := hf.sync hlies (m' := l.take s.j.doneSize) (by rw [hdl]; show (s.disk.main.cells.take s.j.size).take _ = _; rw [hc, List.map_take]) (List.prefix_refl _)
      have e : (Sys.sync.on ((Sys.cut s.j.size).on s.disk .ok) .ok) = { s.disk with main := File.fsyncOk { s.disk.main with cells := s.disk.main.cells.take s.j.size, pend := s.disk.main.pend ++ [.cut s.j.size], lies := s.disk.main.lies && !decide (s.disk.main.cells.take s.j.size <+: s.disk.main.base) } } := rfl
      rw [e]
      have hfs : File.fsyncOk { s.disk.main with cells := s.disk.main.cells.take s.j.size, pend := s.disk.main.pend ++ [.cut s.j.size], lies := s.disk.main.lies && !decide (s.disk.main.cells.take s.j.size <+: s.disk.main.base) } = ⟨s.disk.main.start, true, l.map .line, l.map .line, [], false⟩ := by
        simp only [File.fsyncOk, hlies, Bool.false_eq_true, ite_false]
        rw [hc]
      rw [hfs] at hs ⊢
      refine { i with split := i.split, well := fun _ _ => ⟨l, by simp [hk], rfl⟩, bad := by simp, file := ?_, old := i.old, lies := by simp, waiting := i.waiting, clean := ?_, doubt := fun _ => rfl, sub := ?_ }
      · refine ⟨hs.safe, hs.cells, hs.tidy, hs.must, hs.cuts, hs.told, fun t ht => ⟨(hs.known t ht).1, ?_⟩, hs.had⟩
        have : t ∈ h := by
          rw [i.split]
          rcases ht with ht | ht | ht
          · exact List.mem_append_left _ ht
          · exact List.mem_append_right _ (by simpa using ht)
          · simp at ht
        exact not_mem_append (i.clean t this).2.2 (i.clean t this).2.1
      · exact fun t ht => ⟨(i.clean t ht).1, not_mem_append (i.clean t ht).2.2 (i.clean t ht).2.1, by simp⟩
      · intro t ht; refine i.sub t ?_; simp only [List.mem_append] at ht; grind

theorem Live.commit {ord : Prop} {s : S T} {h l t} (i : Live ord s h l) (ht : t ∉ s.used) (way : Way) :
    (journalWrite fixed s.j t way).Holds s.disk (Rest ord s.told s.refused (t :: s.used) ((h ++ [t]) :: s.was)) fun d (j, no) =>
      if no < 0 then Live ord (S.settle { s with j, disk := d, used := t :: s.used, was := (h ++ [t]) :: s.was, refused := t :: s.refused, waiting := s.waiting ++ [⟨j.seq, h, none⟩] }) h l
      else Live ord (S.settle { s with j, disk := d, used := t :: s.used, was := (h ++ [t]) :: s.was, mem := some (h ++ [t]), waiting := s.waiting ++ [⟨no.toNat, h ++ [t], some t⟩] }) (h ++ [t]) (l ++ [t]) := by
  rw [journalWrite_eq]
  have refuse : ∀ d, Live ord { s with disk := d } h l →
      Live ord (S.settle { s with disk := d, used := t :: s.used, was := (h ++ [t]) :: s.was, refused := t :: s.refused, waiting := s.waiting ++ [⟨s.j.seq, h, none⟩] }) h l := by
    intro d i'
    have := i'.refuse ht
    rw [this.settle]; exact this
  -- the line, from a state that is not broken
  have wrote : ∀ d (s₂ : S T), s₂ = { s with disk := d, j := { s.j with broken := false }, refused := s.doubt ++ s.refused, doubt := [] } → Live ord s₂ h l →
      (putLine { s.j with broken := false } t way).Holds d (Rest ord s.told s.refused (t :: s.used) ((h ++ [t]) :: s.was)) fun d (j, no) =>
        if no < 0 then Live ord (S.settle { s with j, disk := d, used := t :: s.used, was := (h ++ [t]) :: s.was, refused := t :: s.refused, waiting := s.waiting ++ [⟨j.seq, h, none⟩] }) h l
        else Live ord (S.settle { s with j, disk := d, used := t :: s.used, was := (h ++ [t]) :: s.was, mem := some (h ++ [t]), waiting := s.waiting ++ [⟨no.toNat, h ++ [t], some t⟩] }) (h ++ [t]) (l ++ [t]) := by
    intro d s₂ hs₂ i₂
    subst hs₂
    refine (i₂.put rfl ht way).imp (fun d h => h.used (fun _ h => h) (fun x hx => .inl (List.mem_append_right _ hx)) fun _ h => h) ?_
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
    have hj : ({ s.j with broken := false } : J T) = s.j := by rw [← hb]
    have this_ : Live ord { s with doubt := [] } h l := by have : { s with doubt := [] } = s := by cases s; simp_all
                                                           rw [this]; exact i
    have := wrote s.disk _ rfl (by rw [hd, hj]; simp only [List.nil_append]; exact this_)
    rwa [hj] at this
  | true =>
    simp only [ite_true]
    split
    · show ite _ _ _
      rw [ite_eq_left (by simp)]
      exact refuse s.disk i
    · rename_i hd
      have hd : s.j.done = s.j.seq := by simpa using hd
      refine i.repair hb hd (fun d h => h.used (fun x h => List.mem_cons_of_mem _ h) (fun x hx => .inl hx) fun x h => List.mem_cons_of_mem _ h) ?_ ?_
      · intro d i'
        simp only [hb, ite_true]
        show ite _ _ _
        rw [ite_eq_left (by simp)]
        exact refuse d i'
      · intro d i'
        simp only [Bool.false_eq_true, ite_false]
        exact wrote d _ rfl i'

/-! ## `data_sync` -/

theorem FileOk.tell {ord : Prop} {f : File T} {m told told' refused used was} (h : FileOk ord f m told refused used was) (ht : ∀ t ∈ told', t <+: f.start ++ m) :
    FileOk ord f m told' refused used was := { h with told := ht }

/-- After a failed fsync the tables hold what the disk holds. -/
theorem Live.mem_eq {ord : Prop} {s : S T} {h l} (i : Live ord s h l) (hk : s.j.kept = []) (hn : s.j.keptLost = false) : (read (s.disk.main.cells.take s.j.size)).map (s.disk.main.start ++ ·) = some h := by
  rw [i.cells hk hn, read_lines, i.split]; rfl

theorem start_eq {ord : Prop} {s s' : S T} {h l} (i : Live ord s h l) (x : Live ord s' h l) : s'.disk.main.start = s.disk.main.start :=
  List.append_cancel_right (x.split.symm.trans i.split)

/-- What `data_sync` leaves; `d`, `a`: the disk, the variables and the number. -/
def Synced (ord : Prop) (s : S T) (h l : List T) (d : Disk T) (a : J T × Int) : Prop :=
  let lost (w : Wait T) := decide (a.1.lostFrom < w.no ∧ w.no ≤ a.1.lostTo)
  if a.2 < 0 then
    Live ord (S.settle { s with
      j := a.1, disk := d, waiting := []
      mem := (read (d.main.cells.take a.1.size)).map (d.main.start ++ ·)
      told := s.told ++ (s.waiting.filter (!lost ·)).map (·.seen)
      refused := s.refused, doubt := (s.waiting.filter lost).filterMap (·.own) ++ s.doubt }) (s.disk.main.start ++ l.take s.j.doneSize) (l.take s.j.doneSize) ∧
    a.1.lostFrom = s.j.done ∧ a.1.lostTo = s.j.seq ∧ a.1.losses = s.j.losses + 1
  else Live ord { s with j := a.1, disk := d, waiting := [], told := s.told ++ s.waiting.map (·.seen), mem := some h } h l ∧ a.1.losses = s.j.losses

/-- A write or an fsync has failed, and left the disk `d`: back to what the last fsync covers. -/
theorem Live.lose {ord : Prop} {s : S T} {h l} (i : Live ord s h l) {d : Disk T} (hs : d.main.start = s.disk.main.start) (hold : d.old = [])
    (hf : FileOk ord d.main (l.take s.j.doneSize) s.told s.refused s.used s.was) :
    (Journal.repair { s.j with
      size := s.j.doneSize, lostFrom := s.j.done, lostTo := s.j.seq, seq := s.j.seq + 1, done := s.j.seq + 1, broken := true, losses := s.j.losses + 1
      kept := [], keptLost := false } fun j => Code.ret (j, (-1 : Int))).Holds d (Rest ord s.told s.refused s.used s.was) (Synced ord s h l) := by
  have hdl := i.durLen
  -- the state that is left, before the cut
  let D := (s.waiting.filter fun w => decide (s.j.done < w.no ∧ w.no ≤ s.j.seq)).filterMap (·.own) ++ s.doubt
  have x : Live ord { s with
      j := { s.j with
        size := s.j.doneSize, lostFrom := s.j.done, lostTo := s.j.seq, seq := s.j.seq + 1, done := s.j.seq + 1, broken := true, losses := s.j.losses + 1
        kept := [], keptLost := false }
      disk := d, waiting := [], mem := some (s.disk.main.start ++ l.take s.j.doneSize)
      told := s.told ++ (s.waiting.filter fun w => !decide (s.j.done < w.no ∧ w.no ≤ s.j.seq)).map (·.seen), doubt := D }
      (s.disk.main.start ++ l.take s.j.doneSize) (l.take s.j.doneSize) := by
    have htt : (l.take s.j.doneSize).take s.j.doneSize = l.take s.j.doneSize := by rw [List.take_take, Nat.min_self]
    refine ⟨rfl, by simp only [hs], hdl, by simp, fun _ => ⟨rfl, rfl, ?_⟩, fun _ => ⟨rfl, rfl⟩, ?_, ?_, Nat.le_refl _, hold, fun _ => ⟨rfl, rfl, rfl⟩, ⟨Nat.le_refl _, ⟨fun _ => rfl, fun _ => rfl⟩⟩, by simp, ?_, by simp, ?_⟩
    · have := now_must hf.must hf.cuts
      rw [← hf.cells, hdl] at this
      exact this
    · obtain ⟨y, h1, h2⟩ := i.newest
      exact ⟨y, h1, i.durable.trans h2⟩
    · simp only [htt]
      refine hf.tell fun t ht => ?_
      rcases List.mem_append.mp ht with ht | ht
      · exact hf.told t ht
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ht
        obtain ⟨hw, hl⟩ := List.mem_filter.mp hw
        have h1 := i.waiting w hw
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hl
        rw [hs]
        exact h1.2.2.1.mp (by have := h1.1; omega)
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
    show Synced _ _ _ _ _ _
    unfold Synced
    rw [ite_eq_left (by simp)]
    have hm := y.mem_eq rfl rfl
    simp only at hm ⊢
    rw [hm]
    exact ⟨y, by simp, by simp, by simp⟩
  · intro d y
    show Synced _ _ _ _ _ _
    unfold Synced
    rw [ite_eq_left (by simp)]
    have hm := y.mem_eq rfl rfl
    simp only at hm ⊢
    rw [hm]
    exact ⟨y, by simp, by simp, by simp⟩

theorem Live.sync {ord : Prop} {s : S T} {h l} (i : Live ord s h l) :
    (dataSync fixed s.j).Holds s.disk (Rest ord s.told s.refused s.used s.was) (Synced ord s h l) := by
  unfold dataSync
  split
  · rename_i hd
    show Synced _ _ _ _ _ _
    unfold Synced
    rw [ite_eq_right (by simp)]
    exact ⟨{ i with
      mem := rfl, split := i.split, well := i.well, bad := i.bad, old := i.old, lies := i.lies, waiting := by simp
      file := i.file.tell fun t ht => by
        rcases List.mem_append.mp ht with ht | ht
        · exact i.file.told t ht
        · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ht
          exact (i.waiting w hw).2.2.1.mp (by have := (i.waiting w hw).1; omega) }, rfl⟩
  · rename_i hd
    simp only [show fixed.cutSyncs = true from rfl, ite_true]
    refine i.writeKept (fun _ h => h) (fun d hn x => ?_) (fun d _ x => ?_)
    · -- every line of the turn is in the file
      show (ite _ _ _ : Code T (J T × Int)).Holds _ _ _
      rw [ite_eq_right (by simp [hn])]
      have hlies : d.main.lies = false := by
        cases hl : d.main.lies with
        | false => rfl
        | true => exact absurd (x.lies hl).2.2 hd
      refine ⟨x.rest, fun r => ?_⟩
      cases r with
      | ok =>
        show Synced _ _ _ _ _ _
        unfold Synced
        rw [ite_eq_right (by simp)]
        have hlen : l.take s.j.size = l := List.take_of_length_le (by rw [i.size]; exact Nat.le_refl _)
        have hf := x.file.sync hlies (m' := l) (by rw [i.size]; exact x.cells rfl hn) (List.take_prefix _ _)
        have hfs : d.main.fsyncOk = { d.main with safe := true, base := d.main.cells, pend := [] } := by simp only [File.fsyncOk, hlies, Bool.false_eq_true, ite_false]
        have hsplit := x.split
        refine ⟨{ x with
          mem := rfl, split := ?_, well := ?_, bad := ?_, keptDone := fun _ => ⟨rfl, hn⟩, old := x.old, lies := ?_, waiting := by simp, file := ?_
          doneLe := Nat.le_refl _, seq := ⟨Nat.le_refl _, ⟨fun _ => rfl, fun _ => rfl⟩⟩ }, rfl⟩
        · simp only [Sys.on, hfs]; exact x.split
        · simp only [Sys.on, hfs]; exact x.well
        · simp only [Sys.on, hfs]; exact fun hb => ⟨trivial, (x.bad hb).2⟩
        · simp only [Sys.on, hlen]
          refine hf.tell fun t ht => ?_
          have hst : d.main.fsyncOk.start = d.main.start := by rw [hfs]
          rw [hst, ← hsplit]
          rcases List.mem_append.mp ht with ht | ht
          · exact (i.file.told t ht).trans i.durable
          · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ht
            exact (i.waiting w hw).2.1
        · simp only [Sys.on, hfs, hlies]; simp
      | no b =>
        exact i.lose (d := Sys.sync.on d (.no b)) (start_eq i x) x.old (x.file.same _)
    · -- one of them is not
      simp only [ite_true]
      exact i.lose (start_eq i x) x.old x.file

/-! ## The file written anew, the start -/

theorem Rest.new {ord : Prop} {told : List (List T)} {refused used : List T} {was : List (List T)} {d : Disk T} (h : Rest ord told refused used was d) (n) :
    Rest ord told refused used was { d with new := n } := h

theorem Live.new {ord : Prop} {s : S T} {h l} (i : Live ord s h l) (n) : Live ord { s with disk := { s.disk with new := n } } h l := { i with }

/-- The file as `journal_rewrite` leaves it. -/
def File.anew (h : List T) : File T := ⟨h, true, [], [], [], false⟩

/-- `journal_rewrite`: before the rename nothing has changed, behind it both files are good, and in the end only the new one is there. -/
theorem rewrite_holds {ord : Prop} {told : List (List T)} {refused used : List T} {was : List (List T)} {d : Disk T} {h : List T} {failed gone done : Code T α} {M E}
    (hr : Rest ord told refused used was d) (hn : FileOk ord (File.anew h) [] told refused used was) (hM : ∀ d, Rest ord told refused used was d → M d)
    (hf : ∀ n, failed.Holds { d with new := n } M E) (hg : ∀ d, Rest ord told refused used was d → gone.Holds d M E)
    (hd : done.Holds { main := File.anew h, new := none, old := [] } M E) : (rewrite fixed h failed gone done).Holds d M E := by
  refine ⟨hM _ hr, fun r => ?_⟩
  cases r with
  | no b => exact hf d.new
  | ok =>
  refine ⟨hM _ (hr.new _), fun r => ?_⟩
  cases r with
  | no b => exact hf _
  | ok =>
  refine ⟨hM _ (hr.new _), fun r => ?_⟩
  cases r with
  | no b => exact hf _
  | ok =>
  refine ⟨hM _ (hr.new _), fun r => ?_⟩
  cases r with
  | no b => exact hf _
  | ok =>
  have e : Sys.rename.on (Sys.newSync.on ((Sys.newWrite h).on (Sys.newOpen.on d .ok) .ok) .ok) .ok =
      { main := File.anew h, new := none, old := d.main :: d.old } := by simp [Sys.on, File.anew]
  have hr' : Rest ord told refused used was { main := File.anew h, new := none, old := d.main :: d.old } :=
    ⟨⟨_, hn⟩, fun f hf => by
      rcases List.mem_cons.mp hf with hf | hf
      · subst hf; exact hr.1
      · exact hr.2 f hf⟩
  rw [e]
  refine ⟨hM _ hr', fun r => ?_⟩
  cases r with
  | no b => exact hg _ hr'
  | ok => exact hd

theorem Live.anew {ord : Prop} {s : S T} {h l} (i : Live ord s h l) : FileOk ord (File.anew h) [] s.told s.refused s.used s.was := by
  refine ⟨rfl, rfl, fun _ => ⟨[], .inl rfl⟩, rfl, by simp [File.anew], fun t ht => by simpa [File.anew] using (i.file.told t ht).trans i.durable, fun t ht => ?_, fun n k hk => ?_⟩
  · have : t ∈ h := by simpa [File.anew] using ht
    exact ⟨(i.clean t this).1, (i.clean t this).2.1⟩
  · have : k = [] := by cases k <;> simp [File.anew, File.now] at hk ⊢
    subst this
    obtain ⟨x, h1, h2⟩ := i.newest
    exact ⟨x, h1, by simpa [File.anew] using h2⟩

theorem Live.compact {ord : Prop} {s : S T} {h l} (i : Live ord s h l) :
    (compact fixed s.j h).Holds s.disk (Rest ord s.told s.refused s.used s.was) fun d a =>
      match a with | some j => ∃ l', Live ord { s with j, disk := d } h l' | none => Rest ord s.told s.refused s.used s.was d := by
  refine rewrite_holds i.rest i.anew (fun _ h => h) (fun n => ⟨i.rest.new n, fun r => ?_⟩) (fun _ h => h) ⟨⟨⟨_, i.anew⟩, by simp⟩, fun r => ?_⟩
  · have e : Sys.newDrop.on { s.disk with new := n } r = { s.disk with new := none } := by cases r <;> rfl
    rw [e]
    exact ⟨l, i.new none⟩
  · cases r with
    | no b => exact ⟨⟨_, i.anew⟩, by simp [Sys.on]⟩
    | ok =>
      refine ⟨[], ?_⟩
      exact { i with
        split := by simp [Sys.on, File.anew], size := rfl, well := fun _ _ => ⟨[], rfl, rfl⟩, bad := fun _ => ⟨rfl, rfl, rfl⟩, keptDone := fun _ => ⟨rfl, rfl⟩, file := i.anew, doneLe := Nat.le_refl _, old := rfl
        lies := by simp [Sys.on, File.anew]
        seq := ⟨Nat.le_refl _, ⟨fun _ => rfl, fun _ => rfl⟩⟩
        waiting := fun w hw => have h1 := i.waiting w hw
          ⟨h1.1, h1.2.1, ⟨fun _ => by simpa [Sys.on, File.anew] using h1.2.1, fun _ => h1.1⟩,
            fun t ht => ⟨(h1.2.2.2 t ht).1, fun hlt => by have := h1.1; simp only at hlt; omega⟩⟩ }

/-- `data_open` from any disk that a dead program can leave. -/
theorem Dead.opens {ord : Prop} {s : S T} (i : Dead ord s) {d : Disk T} (hr : Rest ord s.told s.refused s.used s.was d) (hlies : d.main.lies = false)
    {l : List T} (hl : read d.main.cells = some l) :
    (dataOpen fixed l.length).Holds d (Rest ord s.told s.refused s.used s.was) fun d' a =>
      match a with | some j => Live ord { s with j, disk := d', mem := some (d.main.start ++ l) } (d.main.start ++ l) l ∧ d'.main.start = d.main.start | none => Rest ord s.told s.refused s.used s.was d' := by
  obtain ⟨⟨m, hf⟩, ho⟩ := hr
  have hm : m <+: l := read_prefix hl (by rw [hf.cells]; exact now_must hf.must hf.cuts)
  have ht := read_take hl
  refine ⟨⟨⟨m, hf⟩, ho⟩, fun r => ?_⟩
  cases r with
  | no b => exact ⟨⟨m, hf⟩, ho⟩
  | ok =>
  have hc := hf.cut (n := l.length) hm.length_le false
  have e : (Sys.cut l.length).on d .ok =
      { d with main := { d.main with cells := d.main.cells.take l.length, pend := d.main.pend ++ [.cut l.length], lies := false } } := by
    simp [Sys.on, hlies]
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
    have hsame : l.take l.length = l := List.take_length
    refine ⟨⟨rfl, rfl, rfl, ?_, by simp, fun _ => ⟨rfl, rfl⟩, ?_, ?_, Nat.le_refl _, rfl, ?_, ⟨Nat.le_refl _, ⟨fun _ => rfl, fun _ => rfl⟩⟩, by simp [i.idle.1], ?_, fun _ => i.idle.2, ?_⟩, rfl⟩
    · exact fun _ _ => ⟨l, by simp, ht⟩
    · exact hs.had 0 l (by show (d.main.cells.take l.length).take l.length = _; rw [List.take_take, Nat.min_self, ht])
    · simp only [hsame]; exact hs
    · intro h; simp [Sys.on, File.fsyncOk] at h
    · intro t h
      have : t ∈ s.used ∧ t ∉ s.refused := by
        refine hs.known t ?_
        rcases List.mem_append.mp h with h | h
        · exact .inl h
        · exact .inr (.inl (by show Cell.line t ∈ d.main.cells.take l.length; rw [ht]; exact List.mem_map_of_mem h))
      exact ⟨this.1, this.2, by simp [i.idle.2]⟩
    · intro t h; rcases h with h | h
      · exact i.sub t h
      · simp [i.idle.2] at h

/-- The same when the file is written anew first. -/
theorem Dead.opensNew {ord : Prop} {s : S T} (i : Dead ord s) {l : List T} (hl : read s.disk.main.cells = some l) :
    (dataOpenNew fixed (s.disk.main.start ++ l)).Holds { s.disk with new := none } (Rest ord s.told s.refused s.used s.was) fun d' a =>
      match a with | some j => Live ord { s with j, disk := d', mem := some (s.disk.main.start ++ l) } (s.disk.main.start ++ l) [] | none => Rest ord s.told s.refused s.used s.was d' := by
  obtain ⟨m, hf⟩ := i.rest.1
  have hm : m <+: l := read_prefix hl (by rw [hf.cells]; exact now_must hf.must hf.cuts)
  have ht := read_take hl
  have hh : ∃ h ∈ s.was, s.disk.main.start ++ l <+: h := hf.had s.disk.main.pend.length l (by rw [List.take_length, ← hf.cells]; exact ht)
  have hn : FileOk ord (File.anew (s.disk.main.start ++ l)) [] s.told s.refused s.used s.was := by
    refine ⟨rfl, rfl, fun _ => ⟨[], .inl rfl⟩, rfl, by simp [File.anew], fun t htold => ?_, fun t h => ?_, fun n k hk => ?_⟩
    · obtain ⟨r, rfl⟩ := hm
      exact (hf.told t (by assumption)).trans ⟨r, by simp [File.anew]⟩
    · have h : t ∈ s.disk.main.start ++ l := by simpa [File.anew] using h
      rcases List.mem_append.mp h with h | h
      · exact hf.known t (.inl h)
      · exact hf.shown (List.mem_of_mem_take (by rw [ht]; exact List.mem_map_of_mem h : Cell.line t ∈ s.disk.main.cells.take l.length))
    · have : k = [] := by cases k <;> simp [File.anew, File.now] at hk ⊢
      subst this
      simpa [File.anew] using hh
  refine rewrite_holds (i.rest.new none) hn (fun _ h => h) (fun n => i.rest.new n) (fun _ h => h) ?_
  have := i.opens (d := { main := File.anew (s.disk.main.start ++ l), new := none, old := [] }) ⟨⟨_, hn⟩, by simp⟩ rfl (l := []) rfl
  refine this.imp (fun _ h => h) fun d a h => ?_
  cases a with
  | none => exact h
  | some j => have := h.1; simp only [File.anew, List.append_nil] at this; exact this

/-! ## Every step -/

theorem over_dead {ord : Prop} {s : S T} {d : Disk T} (h : Rest ord s.told s.refused s.used s.was d) (hl : d.main.lies = false) (hs : ∀ t, t ∈ s.refused → t ∈ s.used) :
    Dead ord (s.over d) := ⟨rfl, h, hl, ⟨rfl, rfl⟩, hs⟩

theorem steps {ord : Prop} {s s' : S T} {a : Act T} (i : (∃ h l, Live ord s h l) ∨ Dead ord s) (hf : Repaired fixed s a) (ho : ord → FrontToBack a) (hs : step fixed s a = some s') :
    (∃ h l, Live ord s' h l) ∨ Dead ord s' := by
  have hfair := hf s' hs
  cases a with
  | commit t way rs =>
    rcases i with ⟨h, l, i⟩ | i
    · obtain ⟨j₀, disk₀, mem₀, waiting₀, told₀, refused₀, doubt₀, used₀, was₀⟩ := s
      obtain rfl : mem₀ = some h := i.mem
      simp only [step, Option.bind_eq_bind, Option.bind_some] at hs
      split at hs
      · simp at hs
      · rename_i ht
        have := (i.commit ht way).run rs
        split at hs
        · rename_i d hd
          simp only [hd] at this
          cases hs
          exact .inr (over_dead (s := ⟨j₀, disk₀, some h, waiting₀, told₀, refused₀, doubt₀, t :: used₀, (h ++ [t]) :: was₀⟩) this (hfair rfl) fun x hx => List.mem_cons_of_mem _ (i.sub x (.inl hx)))
        · rename_i d j no hd
          simp only [hd] at this
          split at hs <;> cases hs
          · rename_i hn; rw [ite_eq_left hn] at this; exact .inl ⟨_, _, this⟩
          · rename_i hn; rw [ite_eq_right hn] at this; exact .inl ⟨_, _, this⟩
    · simp [step, i.mem] at hs
  | compact rs =>
    rcases i with ⟨h, l, i⟩ | i
    · obtain ⟨j₀, disk₀, mem₀, waiting₀, told₀, refused₀, doubt₀, used₀, was₀⟩ := s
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
          have h1 : Rest ord told₀ refused₀ used₀ was₀ d := by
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
    · obtain ⟨j₀, disk₀, mem₀, waiting₀, told₀, refused₀, doubt₀, used₀, was₀⟩ := s
      obtain rfl : mem₀ = some h := i.mem
      simp only [step, Option.bind_eq_bind, Option.bind_some] at hs
      have := i.sync.run rs
      split at hs
      · rename_i d hd
        simp only [hd] at this
        cases hs
        exact .inr (over_dead this (hfair rfl) fun x hx => i.sub x (.inl hx))
      · rename_i d j no hd
        simp only [hd, Synced] at this
        split at hs <;> cases hs
        · rename_i hn; rw [ite_eq_left hn] at this; exact .inl ⟨_, _, this.1⟩
        · rename_i hn; rw [ite_eq_right hn] at this; exact .inl ⟨_, _, this.1⟩
    · simp [step, i.mem] at hs
  | read =>
    rcases i with ⟨h, l, i⟩ | i
    · obtain ⟨j₀, disk₀, mem₀, waiting₀, told₀, refused₀, doubt₀, used₀, was₀⟩ := s
      obtain rfl : mem₀ = some h := i.mem
      simp only [step, Option.bind_eq_bind, Option.bind_some] at hs
      cases hs
      exact .inl ⟨h, l, { i with waiting := i.waitRead }⟩
    · simp [step, i.mem] at hs
  | fetch =>
    rcases i with ⟨h, l, i⟩ | i
    · obtain ⟨j₀, disk₀, mem₀, waiting₀, told₀, refused₀, doubt₀, used₀, was₀⟩ := s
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
          have h1 := i.seq.2.mp hd
          have h2 := i.size
          have h3 := i.split
          simp only at h1 h2 h3 ⊢
          rw [h1, ← h2, List.take_length, ← h3]; exact List.prefix_refl _
    · simp [step, i.mem] at hs
  | kill =>
    rcases i with ⟨h, l, i⟩ | i
    · obtain ⟨j₀, disk₀, mem₀, waiting₀, told₀, refused₀, doubt₀, used₀, was₀⟩ := s
      obtain rfl : mem₀ = some h := i.mem
      simp only [step, Option.bind_eq_bind, Option.bind_some] at hs
      cases hs
      exact .inr (over_dead i.rest (hfair rfl) fun x hx => i.sub x (.inl hx))
    · simp [step, i.mem] at hs
  | power fs o =>
    simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
    obtain ⟨f, hf', hs⟩ := hs
    cases hs
    have hr : Rest ord s.told s.refused s.used s.was s.disk ∧ ∀ t, t ∈ s.refused → t ∈ s.used := by
      rcases i with ⟨h, l, i⟩ | i
      · exact ⟨i.rest, fun t h => i.sub t (.inl h)⟩
      · exact ⟨i.rest, i.sub⟩
    refine .inr (over_dead ⟨?_, by simp⟩ (hfair rfl) hr.2)
    obtain ⟨m, h1⟩ : ∃ m, FileOk ord f m s.told s.refused s.used s.was := by
      rcases List.mem_cons.mp (List.mem_of_getElem? hf') with h | h
      · subst h; exact hr.1.1
      · exact hr.1.2 f h
    exact ⟨m, h1.power fs fun hord => ho hord fs o rfl⟩
  | start rs =>
    rcases i with ⟨h, l, i⟩ | i
    · simp [step, i.mem] at hs
    · obtain ⟨j₀, disk₀, mem₀, waiting₀, told₀, refused₀, doubt₀, used₀, was₀⟩ := s
      obtain rfl : mem₀ = none := i.mem
      simp only [step, Option.isSome_none, Bool.false_eq_true, ite_false, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
      obtain ⟨l, hl, hs⟩ := hs
      have := (i.opens (d := { disk₀ with new := none }) (i.rest.new none) i.lies hl).run rs
      split at hs
      · rename_i d j hd
        simp only [hd] at this
        cases hs
        exact .inl ⟨_, _, by rw [this.2]; exact this.1⟩
      · rename_i d a hne hd
        cases hs
        have h1 : Rest ord told₀ refused₀ used₀ was₀ d := by
          simp only [hd] at this
          cases a with
          | none => exact this
          | some a => cases a with
            | none => exact this
            | some j => exact absurd rfl (hne j)
        exact .inr ⟨rfl, h1, hfair rfl, i.idle, i.sub⟩
  | startNew rs =>
    rcases i with ⟨h, l, i⟩ | i
    · simp [step, i.mem] at hs
    · obtain ⟨j₀, disk₀, mem₀, waiting₀, told₀, refused₀, doubt₀, used₀, was₀⟩ := s
      obtain rfl : mem₀ = none := i.mem
      simp only [step, Option.isSome_none, Bool.false_eq_true, ite_false, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
      obtain ⟨l, hl, hs⟩ := hs
      have := (i.opensNew hl).run rs
      split at hs
      · rename_i d j hd
        simp only [hd] at this
        cases hs
        exact .inl ⟨_, _, this⟩
      · rename_i d a hne hd
        cases hs
        have h1 : Rest ord told₀ refused₀ used₀ was₀ d := by
          simp only [hd] at this
          cases a with
          | none => exact this
          | some a => cases a with
            | none => exact this
            | some j => exact absurd rfl (hne j)
        exact .inr ⟨rfl, h1, hfair rfl, i.idle, i.sub⟩

/-- Every state that the program can get into, if it never ends while the system hides that lines are not stored (`Repaired`). -/
abbrev Run : S T → Prop := Reach fixed (Repaired fixed)
/-- The same, on a disk that writes each file from front to back. -/
abbrev RunInOrder : S T → Prop := Reach fixed fun s a => Repaired fixed s a ∧ FrontToBack a

theorem reached {ord : Prop} {ok : S T → Act T → Prop} (hok : ∀ s a, ok s a → Repaired fixed s a ∧ (ord → FrontToBack a)) {s : S T} (h : Reach fixed ok s) :
    (∃ h l, Live ord s h l) ∨ Dead ord s := by
  induction h with
  | init =>
    refine .inr ⟨rfl, ⟨⟨[], ⟨rfl, rfl, fun _ => ⟨[], .inl rfl⟩, rfl, by simp [init], by simp [init], by simp [init], ?_⟩⟩, by simp [init]⟩, rfl, ⟨rfl, rfl⟩, by simp [init]⟩
    intro n k hk
    have : k = [] := by cases k <;> simp [init, File.now] at hk ⊢
    subst this
    exact ⟨[], by simp [init], by simp [init]⟩
  | step a _ hf hs ih => exact steps ih (hok _ _ hf).1 (hok _ _ hf).2 hs

theorem run_live {s : S T} (h : Run s) {m : List T} (hm : s.mem = some m) : ∃ l, Live False s m l := by
  rcases reached (ord := False) (fun _ _ h => ⟨h, False.elim⟩) h with ⟨h', l, i⟩ | i
  · rw [i.mem] at hm; cases hm; exact ⟨l, i⟩
  · simp [i.mem] at hm

/-! ## The theorems -/

/-- **What was answered survives, and nobody has seen what a crash takes back.** Whatever was told to anybody (`told`: for each answer
that has left, and each `fetch`, all changes that it could know of) is still in the tables, in the same order, whenever the
program runs: after kills, power losses with torn and lost writes, failed writes and fsyncs, and while or after the file is
written anew. -/
theorem told_stays {s : S T} (h : Run s) {m : List T} (hm : s.mem = some m) : ∀ t ∈ s.told, t <+: m := by
  obtain ⟨l, i⟩ := run_live h hm
  exact fun t ht => (i.file.told t ht).trans i.durable

/-- **500 and 503 mean: it did not happen,** also after a power loss. That is `refused`. A lost change whose cut, or the fsync behind it, has failed too is not in
`refused` but in `doubt`: a power loss may bring it back, so its request must not be told that it did not happen. The server knows which it is: `doubt` is empty unless `broken`. -/
theorem refused_stays {s : S T} (h : Run s) {m : List T} (hm : s.mem = some m) : (∀ t ∈ s.refused, t ∉ m) ∧ (s.j.broken = false → s.doubt = []) := by
  obtain ⟨l, i⟩ := run_live h hm
  exact ⟨fun t ht h' => (i.clean t h').2.1 ht, i.doubt⟩

/-- **The tables are always the beginning of a state that the service had,** also after a crash: no change is there without all that
came before it, and nothing that no request has made. -/
theorem was_there {s : S T} (h : Run s) {m : List T} (hm : s.mem = some m) : ∃ h ∈ s.was, m <+: h := by
  obtain ⟨l, i⟩ := run_live h hm
  exact i.newest

/-- **It starts again,** on a disk that writes each file from front to back: the file can be read, holds everything that was told, and
if the disk works, the program runs with exactly what it has read, whether it writes the file anew at the start or not. -/
theorem starts_again {s : S T} (h : RunInOrder s) (hm : s.mem = none) :
    ∃ l, read s.disk.main.cells = some l ∧ (∀ t ∈ s.told, t <+: s.disk.main.start ++ l) ∧
      (∃ s', step fixed s (.start [.ok, .ok, .ok]) = some s' ∧ s'.mem = some (s.disk.main.start ++ l)) ∧
      ∃ s', step fixed s (.startNew [.ok, .ok, .ok, .ok, .ok, .ok, .ok, .ok]) = some s' ∧ s'.mem = some (s.disk.main.start ++ l) := by
  rcases reached (ord := True) (fun _ _ h => ⟨h.1, fun _ => h.2⟩) h with ⟨h', l, i⟩ | i
  · simp [i.mem] at hm
  · obtain ⟨⟨m, hf⟩, _⟩ := i.rest
    have ht := (hf.tidy trivial).last
    rw [← hf.cells] at ht
    obtain ⟨l, hl⟩ := read_tidy ht
    refine ⟨l, hl, fun t ht => (hf.told t ht).trans ?_, ?_, ?_⟩
    · obtain ⟨r, hr⟩ := read_prefix hl (by rw [hf.cells]; exact now_must hf.must hf.cuts)
      exact ⟨r, by rw [List.append_assoc, hr]⟩
    · refine ⟨_, by simp only [step, hm, Option.isSome_none, Bool.false_eq_true, ite_false, hl, Option.bind_eq_bind, Option.bind_some, dataOpen, fixed, Code.run]; rfl, ?_⟩
      simp [Sys.on, File.fsyncOk, i.lies]
    · exact ⟨_, by simp only [step, hm, Option.isSome_none, Bool.false_eq_true, ite_false, hl, Option.bind_eq_bind, Option.bind_some, dataOpenNew, rewrite, dataOpen, fixed, Code.run]; rfl, rfl⟩

theorem S.settle_same (s : S T) : s.settle.waiting = s.waiting ∧ s.settle.told = s.told ∧ ∀ t ∈ s.doubt, t ∈ s.settle.refused ∨ t ∈ s.settle.doubt := by
  unfold S.settle
  cases s.j.broken with
  | true => exact ⟨rfl, rfl, fun _ h => .inr h⟩
  | false => exact ⟨rfl, rfl, fun _ h => .inl (List.mem_append_left _ h)⟩

/-- **A write or an fsync that fails at the end of a turn leads to the state that SPEC-ops.md promises:** the tables hold what the disk holds (`m'`), and nobody
waits any more. Each answer that waited, also of a request that only read, either knew nothing of what is lost, and was sent; or it knew something
of it, and was not sent, and the change that its own request made is not there. That holds for all lines of the turn, also for those that the file had taken
before the write failed. -/
theorem after_loss {s s' : S T} {rs : List Res} (h : Run s) {m : List T} (hm : s.mem = some m) (hs : step fixed s (.sync rs) = some s') (ha : s'.j.losses ≠ s.j.losses) :
    ∃ m', s'.mem = some m' ∧ m' <+: m ∧ (∀ t ∈ s.told, t <+: m') ∧ s'.waiting = [] ∧
      s'.told = s.told ++ (s.waiting.filter fun w => w.seen.isPrefixOf m').map (·.seen) ∧
      ∀ w ∈ s.waiting, ¬ w.seen <+: m' → ∀ t, w.own = some t → t ∉ m' ∧ (t ∈ s'.refused ∨ t ∈ s'.doubt) := by
  obtain ⟨l, i⟩ := run_live h hm
  simp only [step, i.mem, Option.bind_eq_bind, Option.bind_some] at hs
  have hr := i.sync.run rs
  split at hs
  · cases hs; simp [S.over] at ha
  · rename_i d j no hd'
    simp only [hd', Synced] at hr
    split at hs
    · rename_i hn
      rw [ite_eq_left hn] at hr
      cases hs
      obtain ⟨x, h1, h2, _⟩ := hr
      have hlost : ∀ w ∈ s.waiting, (!decide (j.lostFrom < w.no ∧ w.no ≤ j.lostTo)) = w.seen.isPrefixOf (s.disk.main.start ++ l.take s.j.doneSize) := by
        intro w hw
        have hw' := i.waiting w hw
        rw [h1, h2, Bool.eq_iff_iff, List.isPrefixOf_iff_prefix, ← hw'.2.2.1]
        simp only [Bool.not_eq_true', decide_eq_false_iff_not]
        have := hw'.1; omega
      refine ⟨_, x.mem, i.durable, fun t ht => i.file.told t ht, (S.settle_same _).1, ?_, ?_⟩
      · rw [(S.settle_same _).2.1]
        exact congrArg (fun a => s.told ++ List.map (·.seen) a) (List.filter_congr hlost)
      · intro w hw hp t ht
        have hw' := i.waiting w hw
        have hlt : s.j.done < w.no := Nat.lt_of_not_le fun hle => hp (hw'.2.2.1.mp hle)
        refine ⟨(hw'.2.2.2 t ht).2 hlt, (S.settle_same _).2.2 t (List.mem_append_left _ ?_)⟩
        exact List.mem_filterMap.mpr ⟨w, List.mem_filter.mpr ⟨hw, by simp only [h1, h2, decide_eq_true_eq]; exact ⟨hlt, hw'.1⟩⟩, ht⟩
    · rename_i hn
      rw [ite_eq_right hn] at hr
      cases hs
      exact absurd hr.2 ha

/-- All calls succeed. -/
def fine (n : Nat) : List Res := List.replicate n .ok

theorem writeLines_fine {j : J T} {k : J T → Code T α} (r : List T) (d : Disk T) (n : Nat) :
    ∃ d', (writeLines j k r).run d (fine (r.length + n)) = (k { j with kept := [] }).run d' (fine n) := by
  induction r generalizing d with
  | nil => exact ⟨d, by simp [writeLines]⟩
  | cons t r ih =>
    obtain ⟨d', h⟩ := ih ((Sys.write t).on d .ok)
    exact ⟨d', by rw [← h, List.length_cons, Nat.add_right_comm]; simp [fine, List.replicate_succ, writeLines, Code.run, show (Res.ok == Res.ok) = true from rfl]⟩

theorem sync_step {s : S T} {m : List T} (hm : s.mem = some m) {rs : List Res} {d : Disk T} {j : J T} {n : Nat} (h : (dataSync fixed s.j).run s.disk rs = (d, some (j, (n : Int)))) :
    step fixed s (.sync rs) = some { s with j, disk := d, waiting := [], told := s.told ++ s.waiting.map (·.seen), mem := some m } := by
  have : ¬ (n : Int) < 0 := by omega
  simp only [step, hm, Option.bind_eq_bind, Option.bind_some, h]
  rw [ite_eq_right this]

/-- A `data_sync` in which no call fails. -/
theorem sync_ok {s : S T} (h : Run s) {m : List T} (hm : s.mem = some m) : ∃ n s' m', step fixed s (.sync (fine n)) = some s' ∧ s'.mem = some m' ∧ m' <+: m ∧ s'.used = s.used ∧
    s'.j.done = s'.j.seq ∧ s'.j.kept = [] ∧ s'.j.keptLost = false ∧ (s.j.keptLost = false → m' = m ∧ s'.j.broken = s.j.broken ∧ s'.told = s.told ++ s.waiting.map (·.seen)) := by
  obtain ⟨l, i⟩ := run_live h hm
  by_cases hd : s.j.done = s.j.seq
  · exact ⟨0, _, m, sync_step hm (d := s.disk) (j := s.j) (n := s.j.seq) (by simp [dataSync, hd, Code.run]), rfl, List.prefix_refl _, rfl, hd, (i.keptDone hd).1, (i.keptDone hd).2, fun _ => ⟨rfl, rfl, rfl⟩⟩
  · cases hn : s.j.keptLost with
    | true =>
      have hr := i.sync.run (fine 2)
      have hrun : ∃ d j, (dataSync fixed s.j).run s.disk (fine 2) = (d, some (j, -1)) ∧ j.done = j.seq ∧ j.kept = [] ∧ j.keptLost = false := by
        refine ⟨_, _, by simp only [dataSync, hd, ite_false, writeKept, hn, ite_true, fixed, repair, fine, List.replicate, Code.run]; rfl, rfl, rfl, rfl⟩
      obtain ⟨d, j, h1, h2, h3, h4⟩ := hrun
      simp only [h1, Synced] at hr
      rw [ite_eq_left (by simp)] at hr
      refine ⟨2, _, _, by simp only [step, hm, Option.bind_eq_bind, Option.bind_some, h1]; rw [ite_eq_left (by simp)]; rfl, hr.1.mem, i.durable, ?_, ?_, ?_, ?_, by simp⟩ <;>
        simp only [S.settle] <;> split <;> first | rfl | assumption
    | false =>
      obtain ⟨d, hw⟩ := writeLines_fine (j := s.j) (k := fun j => if j.keptLost then
          repair { s.j with
            size := s.j.doneSize, lostFrom := s.j.done, lostTo := s.j.seq, seq := s.j.seq + 1, done := s.j.seq + 1, broken := true, losses := s.j.losses + 1
            kept := [], keptLost := false } fun j => Code.ret (j, (-1 : Int))
        else .sys .sync fun ok => if ok then .ret ({ j with done := j.seq, doneSize := j.size }, (j.seq : Int)) else
          repair { s.j with
            size := s.j.doneSize, lostFrom := s.j.done, lostTo := s.j.seq, seq := s.j.seq + 1, done := s.j.seq + 1, broken := true, losses := s.j.losses + 1
            kept := [], keptLost := false } fun j => Code.ret (j, (-1 : Int))) s.j.kept s.disk 1
      have hrun : (dataSync fixed s.j).run s.disk (fine (s.j.kept.length + 1)) =
          (Sys.sync.on d .ok, some ({ s.j with kept := [], done := s.j.seq, doneSize := s.j.size }, (s.j.seq : Int))) := by
        simp only [dataSync, hd, ite_false, writeKept, hn, Bool.false_eq_true, show fixed.cutSyncs = true from rfl, ite_true]
        refine hw.trans ?_
        simp [hn, fine, Code.run, show (Res.ok == Res.ok) = true from rfl]
      refine ⟨_, _, m, sync_step hm hrun, rfl, List.prefix_refl _, rfl, rfl, rfl, hn, fun _ => ⟨rfl, rfl, rfl⟩⟩

theorem commit_ok {s : S T} {m : List T} (hm : s.mem = some m) (hd : s.j.done = s.j.seq) (hk : s.j.kept = []) (hn : s.j.keptLost = false) {t : T} (ht : t ∉ s.used) (way : Way) :
    ∃ s', step fixed s (.commit t way (fine 3)) = some s' ∧ s'.mem = some (m ++ [t]) ∧ s'.j.broken = false ∧ s'.j.keptLost = false ∧ ∃ w ∈ s'.waiting, w.seen = m ++ [t] := by
  have h (n : Nat) : ¬ (n : Int) + 1 < 0 := by omega
  cases hb : s.j.broken <;> cases way <;>
    simp [step, hm, ht, journalWrite, putLine, writeKept, writeLines, fine, hb, hd, hk, hn, fixed, repair, Code.run, h, S.settle, show (Res.ok == Res.ok) = true from rfl]

/-- **It takes changes again as soon as the disk does:** whatever has failed before, if no call fails from now on, the next `data_sync` leaves nobody waiting, the next change is taken, and the
`data_sync` behind it answers its request (503 "until the disk takes a write again", SPEC-ops.md, and no longer). The first `data_sync` loses nothing (`m' = m`) unless
lines of the turn could not be written before it. -/
theorem takes_again {s : S T} (h : Run s) {m : List T} (hm : s.mem = some m) {t : T} (ht : t ∉ s.used) (way : Way) :
    ∃ n₁ n₂ n₃ s₁ s₂ s₃ m', step fixed s (.sync (fine n₁)) = some s₁ ∧ s₁.mem = some m' ∧ m' <+: m ∧ (s.j.keptLost = false → m' = m) ∧
      step fixed s₁ (.commit t way (fine n₂)) = some s₂ ∧ s₂.mem = some (m' ++ [t]) ∧
      step fixed s₂ (.sync (fine n₃)) = some s₃ ∧ m' ++ [t] ∈ s₃.told ∧ s₃.j.broken = false := by
  obtain ⟨n₁, s₁, m', h1, h2, h3, h4, h5, h6, h7, h8⟩ := sync_ok h hm
  have fair : ∀ {s s' : S T} {a}, step fixed s a = some s' → s'.mem ≠ none → Repaired fixed s a := fun h1 h2 s'' h3 h4 => by rw [h1] at h3; cases h3; exact absurd h4 h2
  have r₁ : Run s₁ := .step _ h (fair h1 (by simp [h2])) h1
  obtain ⟨s₂, h9, h10, h11, h12, w, h13, h14⟩ := commit_ok h2 h5 h6 h7 (h4 ▸ ht) way
  have r₂ : Run s₂ := .step _ r₁ (fair h9 (by simp [h10])) h9
  obtain ⟨n₃, s₃, m₃, h15, _, _, _, _, _, _, h16⟩ := sync_ok r₂ h10
  obtain ⟨_, h17, h18⟩ := h16 h12
  refine ⟨n₁, 3, n₃, s₁, s₂, s₃, m', h1, h2, h3, fun hn => (h8 hn).1, h9, h10, h15, ?_, h17.trans h11⟩
  rw [h18, ← h14]
  exact List.mem_append_right _ (List.mem_map_of_mem h13)

end Journal

#print axioms Journal.told_stays
#print axioms Journal.refused_stays
#print axioms Journal.was_there
#print axioms Journal.starts_again
#print axioms Journal.after_loss
#print axioms Journal.takes_again
