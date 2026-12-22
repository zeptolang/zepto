import Zepto.Core
/-! A machine to run programs on: an `Env` with a memory of bytes, a list of what was written, and the floats of the processor.
`call` says what functions do that are not known here. -/
namespace Zepto
open Std

structure Mem where
  bytes : HashMap UInt64 UInt8 := {}
  heads : HashMap UInt64 W := {}
  out : Array Int := #[]

/-- `heads`: the header words. They stand apart from the bytes, where no store finds them. -/
def Mem.load (m : Mem) (size : Nat) (a : W) : W :=
  if size = 8 ∧ (UInt64.ofBitVec a) ∈ m.heads then m.heads.getD (UInt64.ofBitVec a) 0 else
  (List.range size).foldl (fun v k => v ||| BitVec.ofNat 64 ((m.bytes.getD (UInt64.ofBitVec a + k.toUInt64) 0).toNat <<< (8 * k))) 0

def Mem.store (m : Mem) (size : Nat) (a v : W) : Mem :=
  { m with bytes := (List.range size).foldl (fun b k => b.insert (UInt64.ofBitVec a + k.toUInt64) (UInt8.ofNat (v.toNat >>> (8 * k)))) m.bytes }

/-! Floats: the operations of the processor, the fused ones by exact numbers. -/
def fl (a : W) : Float := Float.ofBits (UInt64.ofBitVec a)
def bitsOf (x : Float) : W := x.toBits.toBitVec

/-- Finite numbers: ± m * 2^e. -/
def parts (a : W) : Int × Int :=
  let e : Nat := (a.toNat >>> 52) % 2048
  let f : Nat := a.toNat % 2 ^ 52
  let (m, e) := if e = 0 then (f, (-1074 : Int)) else (f + 2 ^ 52, (e : Int) - 1075)
  (if a.msb then -m else m, e)

/-- The nearest double to s * 2^e, s ≠ 0; halfway to the even one. -/
def roundTo (s e : Int) : W :=
  let n := s.natAbs
  let q := max ((n.log2 : Int) + 1 - 53 + e) (-1074)
  let m := if q ≤ e then n <<< (e - q).toNat else
    let k := (q - e).toNat
    let (d, r) := (n >>> k, n % 2 ^ k)
    if r > 2 ^ (k - 1) ∨ (r = 2 ^ (k - 1) ∧ d % 2 = 1) then d + 1 else d
  let b := if m < 2 ^ 52 then m else min ((q + 1075).toNat <<< 52 + (m - 2 ^ 52)) (2047 <<< 52)
  BitVec.ofNat 64 b ||| (if s < 0 then 0x8000000000000000 else 0)

/-- a + n * m, rounded once. -/
def fma (n m a : W) : W :=
  let finite (x : W) := (x.toNat >>> 52) % 2048 ≠ 2047
  if ¬(finite n ∧ finite m) then bitsOf (fl n * fl m + fl a) else if ¬finite a then a else
  let (x, y, z) := (parts n, parts m, parts a)
  let e := min (x.2 + y.2) z.2
  let s := x.1 * y.1 * 2 ^ (x.2 + y.2 - e).toNat + z.1 * 2 ^ (z.2 - e).toNat
  if s ≠ 0 then roundTo s e else if a.msb ∧ (n.msb ≠ m.msb) ∧ x.1 * y.1 = 0 ∧ z.1 = 0 then 0x8000000000000000 else 0

/-- How two floats compare, by their bits: Lean proves nothing about its own `<` of floats. -/
def isNaN (a : W) : Bool := a.toNat % 2 ^ 63 > 2047 * 2 ^ 52
def order (a : W) : Int := if a.msb then -((a.toNat % 2 ^ 63 : Nat) : Int) else (a.toNat % 2 ^ 63 : Nat)
def relOf (a b : W) : FRel := if isNaN a || isNaN b then .un else if order a < order b then .lt else if order b < order a then .gt else .eq

theorem relOf_swap (a b : W) : relOf b a = (relOf a b).swap := by
  unfold relOf
  rw [Bool.or_comm]
  split
  · rfl
  · split <;> split <;> first | rfl | (split <;> rfl) | omega

/-- An operation in which the order of the operands does not matter; only a NaN shows which was first. -/
def either (f : Float → Float → Float) (a b : W) : W := if a.toNat ≤ b.toNat then bitsOf (f (fl a) (fl b)) else bitsOf (f (fl b) (fl a))

theorem either_comm (f : Float → Float → Float) (a b : W) : either f a b = either f b a := by
  unfold either
  split <;> split <;> first | rfl | omega | (rw [BitVec.eq_of_toNat_eq (x := a) (y := b) (by omega)])

/-- The int toward zero, the smallest one if it does not fit. -/
def cvtt (a : W) : W := let x := fl a; if -9223372036854775808.0 ≤ x && x < 9223372036854775808.0 then x.toInt64.toBitVec else minInt

def safe : Outcome Mem → Outcome Mem
  | .thrown v w => if v = 0 then .stop w else .thrown v w
  | r => r

theorem safe_ne {r : Outcome Mem} {v : W} {w : Mem} (h : safe r = .thrown v w) : v ≠ 0 := by
  unfold safe at h
  split at h
  · split at h
    · cases h
    · rename_i hv; injection h with h _; rw [← h]; exact hv
  · rename_i hr; exact absurd h (hr v w)

/-- The value as f makes it. -/
def taken (f : W → W) : Outcome Mem → Outcome Mem
  | .ret v w => .ret (f v) w
  | r => r

theorem taken_dropped (f : W → W) (r : Outcome Mem) : (taken f r).dropped = r.dropped := by cases r <;> rfl

theorem taken_ne {f : W → W} {r : Outcome Mem} {v : W} {w : Mem} (h : taken f (safe r) = .thrown v w) : v ≠ 0 := by
  cases hr : safe r with
  | ret a b => rw [hr] at h; cases h
  | stop a => rw [hr] at h; cases h
  | thrown a b => rw [hr] at h; cases h; exact safe_ne hr

/-- What a function that does not return may do. -/
def ended : Outcome Mem → Outcome Mem
  | .ret _ w => .stop w
  | r => safe r

theorem ended_returns (r : Outcome Mem) : (ended r).returns = false := by
  cases r with
  | ret v w => rfl
  | stop w => rfl
  | thrown v w => simp only [ended, safe]; split <;> rfl

theorem ended_ne {r : Outcome Mem} {v : W} {w : Mem} (h : ended r = .thrown v w) : v ≠ 0 := by
  cases r with
  | ret _ _ => cases h
  | stop _ => cases h
  | thrown a b => exact safe_ne (r := .thrown a b) h

theorem taken_id (r : Outcome Mem) : taken id r = r := by cases r <;> rfl

theorem words_args {p : Site} {n : Nat} (h : p.words n = true) : p.args = List.replicate n false ∧ p.dst ≠ some true := by
  simpa [Site.words] using h

theorem floats_args {p : Site} {n : Nat} (h : p.floats n = true) : p.args = List.replicate n true := by
  simp only [Site.floats, Bool.and_eq_true, beq_iff_eq] at h; exact h.1

/-- `find`: where the value of a key is, 0 if it is not there. `call`: the functions besides those of the maps; what they leave in the register
for floats is `float` of their value. -/
def Env.machine (sym : String → W) (find : W → W → W) (call : Mem → Option String → List W → Site → List W → Outcome Mem) (float : W → W := id) : Env where
  World := Mem
  symAddr := sym
  pageAddr s o := (sym s + BitVec.ofInt 64 o) &&& ~~~0xFFF
  load := Mem.load
  hdr w a := w.heads.getD (UInt64.ofBitVec a) 0
  store := Mem.store
  canRead w a := match a with | .bytes _ a => a != 0 | .header a => a != 0 && w.heads.contains (UInt64.ofBitVec a) | .key m _ => m != 0
  canWrite _ _ a := a != 0
  call w f args pos' l :=
    let pos := { pos' with dst := none }
    let as_ := taken (if pos'.dst = some true then float else id)
    let other := as_ (safe (call w f args pos l))
    match f, args with  -- with other kinds of arguments it is another function
    | some "map_find", [m, k] => if pos.args = [false, false] then as_ (.ret (find m k) w) else other
    | some "map_getOr", [m, k, d] => if pos.args = [false, false, false] then as_ (.ret (if find m k = 0 then d else w.load 8 (find m k)) w) else other
    | some "map_at", [m, k] =>
      if pos.args = [false, false] then if find m k = 0 then ended (call w f args pos l) else as_ (.ret (w.load 8 (find m k)) w) else other
    | some "map_set", [m, k, v] =>
      if pos.args = [false, false, false] then if find m k = 0 then as_ (safe (call w f args pos l)) else .ret 0 (w.store 8 (find m k) v) else other
    | some "fma", [a, b, c] => if pos.args = [true, true, true] then .ret (fma a b c) w else other
    | some "overflow", _ => ended (call w f args pos l)
    | some "badIndex", _ => ended (call w f args pos l)
    | _, _ => other
  junk n _ l := BitVec.ofNat 64 (0x1234567800000000 + 0x10000000 * n + l)  -- nobody may look at it
  -- the other operations are defined by these: `Env.e1`, `Env.e2`, `Env.e3`
  f1 o a := match o with | .fsqrt => bitsOf (fl a).sqrt | .itof => bitsOf (Int64.ofBitVec a).toFloat | .cvtt => cvtt a | _ => 0
  f2 o a b := match o with
    | .fadd => either (· + ·) a b | .fsub => bitsOf (fl a - fl b) | .fmul => either (· * ·) a b | .fdiv => bitsOf (fl a / fl b) | _ => 0
  f3 o n m a := match o with | .fmadd => fma n m a | _ => 0
  frel := relOf
  find _ := find
  frel_swap := relOf_swap
  fadd_comm := either_comm _
  fmul_comm := either_comm _
  fma_call := by intro w a b c pos _ h; simp only [floats_args h, List.replicate, ite_true]
  hdr_load := by
    intro w a h
    simp only [Bool.and_eq_true, bne_iff_ne] at h
    exact ⟨by simp only [Mem.load, HashMap.contains_iff_mem.1 h.2, and_self, ite_true], by simpa using h.1⟩
  hdr_store := by intros; rfl
  read_store := by intros; rfl
  find_slot := by intro w m k _ h; exact ⟨by simpa using h, by simpa using h⟩
  find_call := by intro w m k pos _ h _; simp only [words_args h, List.replicate, ite_true, ite_false, taken_id]
  call_drop := by
    intros; dsimp only
    split <;> (repeat' split) <;> first | rfl | contradiction | simp only [taken_dropped]
  noret_call := by
    intro s w args pos _ h
    simp only [noret, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | rfl <;> exact ended_returns _
  thrown_ne := by
    intro w f args pos _ v w' h
    dsimp only at h
    split at h <;> (repeat' split at h) <;> first | exact taken_ne h | exact ended_ne h | cases h
  getOr_hit := by intro w m k d pos _ h _ hf; simp only [words_args h, List.replicate, ite_true, ite_false, taken_id, ite_eq_right hf]
  getOr_miss := by intro w m k d pos _ h _ hf; simp only [words_args h, List.replicate, ite_true, ite_false, taken_id, hf]
  at_miss := by intro w m k pos _ h _ hf; simp only [words_args h, List.replicate, ite_true, hf]; exact ended_returns _
  at_hit := by intro w m k pos _ h _ hf; simp only [words_args h, List.replicate, ite_true, ite_false, taken_id, ite_eq_right hf]
  set_hit := by intro w m k v pos _ h _ hf; exact ⟨0, by simp only [words_args h, List.replicate, ite_true, ite_eq_right hf]⟩

instance : Inhabited (Outcome Mem) := ⟨.stop {}⟩

end Zepto
