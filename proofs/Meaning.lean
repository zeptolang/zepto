import Zepto.Check
/-! `zmean IR DUMP`: runs a module by the meaning that the proof gives to it, twice: the instructions before `optimize`, and the words of
the machine code. Prints what the module writes with `rt_out_int`, for `tests/meaning.py` to compare with the processor. -/
open Zepto Std

structure Mem where
  bytes : HashMap UInt64 UInt8 := {}
  out : Array Int := #[]

def Mem.load (m : Mem) (size : Nat) (a : W) : W :=
  (List.range size).foldl (fun v k => v ||| BitVec.ofNat 64 ((m.bytes.getD (UInt64.ofBitVec a + k.toUInt64) 0).toNat <<< (8 * k))) 0

def Mem.store (m : Mem) (size : Nat) (a v : W) : Mem :=
  { m with bytes := (List.range size).foldl (fun b k => b.insert (UInt64.ofBitVec a + k.toUInt64) (UInt8.ofNat (v.toNat >>> (8 * k)))) m.bytes }

/-! Floats: the operations of the processor, the fused ones by exact numbers. -/
def fl (a : W) : Float := Float.ofBits (UInt64.ofBitVec a)
def bitsOf (x : Float) : W := x.toBits.toBitVec
def neg (a : W) : W := a ^^^ 0x8000000000000000

/-- Finite numbers: ± m * 2^e. -/
def parts (a : W) : Int × Int :=
  let e := bits a.toNat 52 11
  let f := bits a.toNat 0 52
  let (m, e) := if e = 0 then (f, (-1074 : Int)) else (f + 2 ^ 52, (e : Int) - 1075)
  (if a.msb then -m else m, e)

/-- The nearest double to s * 2^e, s ≠ 0; halfway to the even one. -/
def round (s e : Int) : W :=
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
  let finite (x : W) := bits x.toNat 52 11 ≠ 2047
  if ¬(finite n ∧ finite m) then bitsOf (fl n * fl m + fl a) else if ¬finite a then a else
  let (x, y, z) := (parts n, parts m, parts a)
  let e := min (x.2 + y.2) z.2
  let s := x.1 * y.1 * 2 ^ (x.2 + y.2 - e).toNat + z.1 * 2 ^ (z.2 - e).toNat
  if s ≠ 0 then round s e else if a.msb ∧ (n.msb ≠ m.msb) ∧ x.1 * y.1 = 0 ∧ z.1 = 0 then 0x8000000000000000 else 0

def pick (less : Bool) (a b : W) : W :=
  let (x, y) := (fl a, fl b)
  if x.isNaN || y.isNaN then bitsOf (x + y) else if x < y then (if less then a else b) else if y < x then (if less then b else a)
  else if less then a ||| b else a &&& b  -- -0 is less than 0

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

def theEnv (sym : String → W) (call : Mem → Option String → List W → Pos → Outcome Mem) : Env where
  World := Mem
  symAddr := sym
  pageAddr s o := (sym s + BitVec.ofInt 64 o) &&& ~~~0xFFF
  load := Mem.load
  hdr _ _ := 0
  store := Mem.store
  call w f args pos := match f, args with
    | some "map_getOr", [_, _, d] => .ret d w
    | some "map_at", [_, _] => .thrown 1 w
    | some "map_find", [_, _] => .ret 0 w
    | some "overflow", _ => .thrown 1 w
    | some "badIndex", _ => .thrown 1 w
    | _, _ => safe (call w f args pos)
  junk _ l := BitVec.ofNat 64 (0x1234567800000000 + l)  -- what a call leaves: nobody may look at it
  f1 o a := match o with
    | .fneg => neg a | .fabs => a &&& 0x7FFFFFFFFFFFFFFF | .fsqrt => bitsOf (fl a).sqrt | .ffloor => bitsOf (fl a).floor | .fceil => bitsOf (fl a).ceil
    | .itof => bitsOf (Int64.ofBitVec a).toFloat | .ftoi => (fl a).toInt64.toBitVec | _ => 0
  f2 o a b := match o with
    | .fadd => bitsOf (fl a + fl b) | .fsub => bitsOf (fl a - fl b) | .fmul => bitsOf (fl a * fl b) | .fdiv => bitsOf (fl a / fl b)
    | .fmin => pick true a b | .fmax => pick false a b | _ => 0
  f3 o n m a := match o with
    | .fmadd => fma n m a | .fmsub => fma (neg n) m a | .fnmsub => fma n m (neg a) | .fnmadd => fma (neg n) m (neg a) | _ => 0
  frel a b := if fl a < fl b then .lt else if fl a == fl b then .eq else if fl a > fl b then .gt else .un
  find _ _ _ := 0
  hdr_store := by intros; rfl
  find_call := by intros; rfl
  noret_call := by
    intro s w args pos h
    simp only [noret, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | rfl <;> rfl
  thrown_ne := by
    intro w f args pos v w' h
    split at h
    · cases h
    · injection h with h _; rw [← h]; decide
    · cases h
    · injection h with h _; rw [← h]; decide
    · injection h with h _; rw [← h]; decide
    · exact safe_ne h
  getOr_hit := by intro w m k d pos h; exact absurd rfl h
  getOr_miss := by intros; rfl
  at_miss := by intros; rfl
  at_hit := by intro w m k pos h; exact absurd rfl h
  set_hit := by intro w m k v pos h; exact absurd rfl h

instance : Inhabited (Outcome Mem) := ⟨.stop {}⟩

/-- A function ready to run: its program, where it begins, the locations of its arguments, and what must hold at the end. -/
structure Ready where
  prog : Prog
  entry : Nat
  start : List Nat
  kept : List Nat

partial def callFn (fs : HashMap String Ready) (names : HashMap W String) (sym : String → W) (depth : Nat) (w : Mem) (f : Option String)
    (args : List W) : Outcome Mem :=
  let (name, args) := match f with | some s => (s, args) | none => (names.getD (args.headD 0) "?", args.tail)
  match name, args with
  | "rt_out_int", [v] => .ret 0 { w with out := w.out.push v.toInt }
  | "rt_try_enter", _ | "rt_try_leave", _ | "rt_out_str", _ => .ret 0 w
  | _, _ => match fs[name]? with
    | none => dbgTrace s!"no function {name}" fun _ => .stop w
    | some r =>
      let frame := BitVec.ofNat 64 (0x700000000000 - depth * 0x100000)
      let E := theEnv (fun s => if s == frameSym then frame else sym s) fun w f args _ => callFn fs names sym (depth + 1) w f args
      let given := HashMap.ofList (r.start.zip args)
      let s : State E := ⟨fun l => given.getD l (BitVec.ofNat 64 (0x7654321000000000 + l)), w, []⟩
      match run r.prog 100000000 r.prog.blocks[r.entry]!.ops r.prog.blocks[r.entry]!.exit s with
      | some (.ret vs w) =>
        let n := vs.length - r.kept.length
        if vs.drop n = r.kept.map s.loc then .ret ((vs.take n).headD 0) w else dbgTrace s!"{name} does not keep its registers" fun _ => .stop w
      | some (.thrown v w) => .thrown v w
      | _ => dbgTrace s!"{name} does not end as it should" fun _ => .stop w

def hexDigit (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toNat - 87

def main (args : List String) : IO UInt32 := do
  let [ir, dump] := args | IO.eprintln "usage: zmean IR DUMP"; return 2
  let fs ← match parseDump (← IO.FS.readFile dump) with | .ok fs => pure fs | .error m => IO.eprintln m; return 1
  -- the data of the module at 0x10000, zeros at 0x20000, functions from 0x100000 on
  let mut syms : HashMap String W := HashMap.ofList [("bss", 0x20000)]
  let mut names : HashMap W String := {}
  let mut mem : Mem := {}
  let mut rels : List (Nat × String × Int) := []
  for l in (← IO.FS.readFile ir).splitOn "\n" do
    if l.startsWith "func " then break
    match l.splitOn " " with
    | ["x", h] =>
      let cs := h.toList.toArray
      for k in [0:cs.size / 2] do mem := mem.store 1 (BitVec.ofNat 64 (0x10000 + k)) (BitVec.ofNat 64 (16 * hexDigit cs[2 * k]! + hexDigit cs[2 * k + 1]!))
    | ["sym", s, a] => syms := syms.insert s (BitVec.ofNat 64 (0x10000 + a.toNat!))
    | ["rel", a, s, d] => rels := (a.toNat!, s, d.toInt!) :: rels
    | _ => pure ()
  for (a, s, d) in rels do mem := mem.store 8 (BitVec.ofNat 64 (0x10000 + a)) (syms[s]! + BitVec.ofInt 64 d)
  for f in fs, k in [0:fs.size] do
    let a := BitVec.ofNat 64 (0x100000 + 64 * k)
    syms := syms.insert f.name a
    names := names.insert a f.name
  let mut asIR : HashMap String Ready := {}
  let mut asCode : HashMap String Ready := {}
  for f in fs do
    let r : Except String (Ready × Ready) := do
      let S ← f.before.prog true []
      let (T, entry, _) ← armProg f
      pure (⟨S, S.blocks.size - 1, f.params, []⟩, ⟨T, entry, (armStart f).map (·.1), keptLocs⟩)
    match r with
    | .ok (a, b) => asIR := asIR.insert f.name a; asCode := asCode.insert f.name b
    | .error m => IO.eprintln s!"{f.name}: {m}"; return 1
  for (what, m) in [("ir", asIR), ("code", asCode)] do
    match callFn m names (fun s => syms.getD s 0) 0 mem (some "f_main") [] with
    | .ret _ w => IO.println s!"{what} {" ".intercalate (w.out.toList.map toString)}"
    | _ => IO.println s!"{what} failed"
  return 0
