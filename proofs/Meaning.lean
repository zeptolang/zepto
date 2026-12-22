import Zepto.CheckX86
import Zepto.Machine
/-! `zmean IR DUMP`: runs a module by the meaning that the proof gives to it, twice: the instructions before `optimize`, and the
machine code (ARM64 or x86-64, as in the dump). Prints what the module writes with `rt_out_int`, for `tests/meaning.py` to compare with the processor. -/
open Zepto Std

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
  | "overflow", _ | "badIndex", _ => .thrown 1 w
  | "rt_try_enter", _ | "rt_try_leave", _ | "rt_out_str", _ => .ret 0 w
  | _, _ => match fs[name]? with
    | none => dbgTrace s!"no function {name}" fun _ => .stop w
    | some r =>
      let frame := BitVec.ofNat 64 (0x700000000000 - depth * 0x100000)
      let E := Env.machine (fun s => if s == frameSym then frame else sym s) (fun _ _ => 0) fun w f args _ _ => callFn fs names sym (depth + 1) w f args
      let given := HashMap.ofList (r.start.zip args)
      let s : State E := ⟨fun l => given.getD l (BitVec.ofNat 64 (0x7654321000000000 + l)), w, [], 0⟩
      match run r.prog 1000000 (at_ r.prog r.entry s) with
      | some (.ret _ vs w) =>
        let n := vs.length - r.kept.length
        if vs.drop n = r.kept.map s.loc then .ret ((vs.take n).headD 0) w else dbgTrace s!"{name} does not keep its registers" fun _ => .stop w
      | some (.thrown v w) => .thrown v w
      | _ => dbgTrace s!"{name} does not end as it should" fun _ => .stop w

def hexDigit (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toNat - 87

/-! ### The forms of the instructions for x86-64: which the decoder accepts, and which a piece of code contains -/

/-- A context in which every home and every argument is there. -/
def anywhere (code : Array Nat) (rel : HashMap Nat Rel) : XCtx := { code, rel, words := 1 <<< 32, frameAt := 0, frameEnd := 0, out := 1 <<< 32 }

/-- What names the instruction at i: prefix, size, opcode, the digit that chooses the operation, the kind of the operand; then the parts of its address and its registers. -/
def forms (c : XCtx) (i : Nat) : List String := Id.run do
  let hex (n : Nat) := String.ofList (Nat.toDigits 16 n)
  let pre := c.byte i
  let (pre, i) := if [0x66, 0xf2, 0xf3].contains pre then (hex pre ++ " ", i + 1) else ("", i)
  let rex := c.byte i
  let (rex, i) := if rex >>> 4 = 4 then (rex, i + 1) else (0, i)
  let esc := c.byte i == 0x0f
  let i := if esc then i + 1 else i
  let op := c.byte i
  let name := pre ++ (if bits rex 3 1 = 1 then "w " else "") ++ (if esc then "0f " else "") ++ hex op
  if op >>> 4 = (if esc then 8 else 7) then return [s!"jump on condition {op % 16}", if esc then "0f 8x" else "7x"]
  if !esc ∧ (op >>> 3 = 0xb8 >>> 3 ∨ [0x99, 0xeb, 0xe9, 0xe8].contains op) ∨ esc ∧ op = 0x0b then return [name]
  let .ok (r, o, j) := c.modrm (i + 1) rex 0 | return [name ++ " ?"]
  let group := if esc then op = 0x73 else [0x81, 0x83, 0xc1, 0xc7, 0xd1, 0xd3, 0xf7, 0xff].contains op
  let m := c.byte (i + 1)
  let (kind, address) := match o with
    | .reg b => ("register", [s!"operand {b}"])
    | .rbp d => (if d < 0 then "home" else "argument of the caller", [s!"rbp mod {m >>> 6}"])
    | .rsp _ => ("argument", [s!"rsp mod {m >>> 6}"])
    | .mem (.sym ..) => ("symbol", [])
    | .mem _ =>
      let mod := s!"mod {m >>> 6}"
      let base (k : Nat) := if k = 12 ∨ k = 13 then s!"base {k} {mod}" else s!"base {mod}"  -- those two need another form
      ("memory", if bits m 0 3 ≠ 4 then [base (bits m 0 3 + 8 * bits rex 0 1)] else
        let s := c.byte (i + 2)
        let b := base (bits s 0 3 + 8 * bits rex 0 1)
        if bits s 3 3 + 8 * bits rex 1 1 = 4 then [b] else [b ++ " and an index", s!"index shift {s >>> 6}", if bits s 3 3 = 4 then "index 12" else "index"])
  let more := if op = 0xc2 then s!" {c.byte j}" else if group then s!" /{r % 8}" else ""
  return (name ++ more ++ " " ++ kind) :: address ++ if group then [] else [s!"register {r}"]

/-- All forms of instructions that the decoder accepts. -/
def accepted : HashSet String := Id.run do
  let mut all : HashSet String := {}
  let look (all : HashSet String) (l : List Nat) (rel : Option Nat) : HashSet String :=
    let c := anywhere l.toArray (match rel with | some k => HashMap.ofList [(k, { at_ := k, kind := 4, sym := "s", add := 0 })] | none => {})
    match c.ins 0 with | .ok _ => all.insertMany (forms c 0) | .error _ => all
  let zeros := List.replicate 12 0
  for pre in [[], [0x66], [0xf2], [0xf3]] do for rex in [[], [0x40], [0x41], [0x48], [0x49]] do for esc in [[], [0x0f]] do for op in [0:256] do
    let start := pre ++ rex ++ esc ++ [op]
    let n := start.length
    all := look (look all (start ++ zeros) none) (start ++ zeros) (some n)
    for r in [0:8] do
      for l in [[0xc0 + 9 * r], [0xc0 + 8 * r], [0x45 + 8 * r, 0xf8], [0x45 + 8 * r, 0x10], [0x04 + 8 * r, 0x24], [0x40 + 8 * r, 8]] do for imm in [0, 1, 4] do
        all := look all (start ++ l ++ imm :: zeros) none
      all := look all (start ++ [5 + 8 * r] ++ zeros) (some (n + 1))
      all := look all (start ++ [0xc0 + r, 0x40, 0x0f, 0xb6, 0xc0 + 9 * r]) none  -- SETcc with what must follow
  for l in [[0x44, 0x24, 8], [0x84, 0x24, 8]] do all := look all ([0x48, 0x89] ++ l ++ zeros) none
  for rex in [0x48:0x50] do for mod in [0:4] do for low in [0:8] do for sib in if low = 4 then List.range 256 else [0] do
    for d in [[0xf8, 0xff, 0xff, 0xff], [8, 0, 0, 0]] do
      all := look all ([rex, 0x8b, mod <<< 6 + low] ++ (if low = 4 then [sib] else []) ++ d ++ [0, 0]) none
  for rex in [0x48, 0x4c] do for r in [0:8] do all := look all [rex, 0x8b, 0xc0 + 8 * r] none
  return all

/-- The forms in the code of a function: behind the prologue, and every block up to its end or to the epilogue. -/
def used (f : Fn) : HashSet String := Id.run do
  let c := anywhere f.code (HashMap.ofList (f.rels.toList.map fun r => (r.at_, r)))
  let start := if c.byte 5 = 0x3b then (if c.byte 11 = 0x0f then 17 else 13) else 4  -- the check of the stack
  let start := start + (f.saved.map fun r => if r ≥ 8 then 2 else 1).sum
  let start := if c.byte (start + 2) ≠ 0xec then start else if c.byte (start + 1) = 0x83 then start + 4 else start + 7
  let mut all : HashSet String := {}
  let begins := HashSet.ofList f.at_.toList
  for b in start :: f.at_.toList do
    let mut i := b
    for _ in [0:f.code.size] do
      match c.ins i with
      | .ok (_, j) => all := all.insertMany (forms c i); i := j
      | .error _ => break
      if begins.contains i then break
  return all

/-! ### What the theorems assume of the marks (`HeadersOk`) -/

/-- Where on its way the program comes for the first time to the claim that there is a header at an address: the block, the number of the
instruction before which one could read it, the address. Before `optimize`. -/
def early (f : Fn) : Except String (List (Nat × Nat × Term)) := do
  let S ← f.before.prog true []
  let hs := headsOf S
  let mut out := []
  for h : j in [0:f.before.blocks.size] do
    let b := f.before.blocks[j]
    let ahead (x : Exit) : List Term := (x.ahead.flatMap fun t => (hs[t]?.getD []).map (·.1)).filter x.passes
    let mut l := ahead S.blocks[j]!.exit ++ (b.back?.bind (·.exit? (fun _ => false) [])).elim [] ahead
    for k in (List.range (b.size - 1)).reverse do
      let i := b[k]!
      out := (l.eraseDups.filter (·.regs.any (i.dst == some ·))).map (j, k + 1, ·) ++ out
      l := (← i.ops true fun _ => false).foldr (fun op l => op.reads.filterMap (fun | .header a => some a | _ => none) ++ l.filterMap op.back) l
    out := l.eraseDups.map (j, 0, ·) ++ out
  return out

def main (args : List String) : IO UInt32 := do
  if let ["--early", path] := args then
    let fs ← match parseDump (← IO.FS.readFile path) with | .ok fs => pure fs | .error m => IO.eprintln m; return 1
    for f in fs do
      match early f with
      | .error m => IO.eprintln s!"{f.name}: {m}"; return 1
      | .ok l => for (j, k, a) in l do match a with
        | .op2 .add (.reg r) (.cst o) => IO.println s!"{f.name} {j} {k} {r} {o.toInt}"
        | a => IO.eprintln s!"{f.name}: a header at {repr a}"; return 1
    return 0
  if args = ["--forms"] then
    for s in accepted do IO.println s
    return 0
  if args.head? = some "--used" then
    let mut all : HashSet String := {}
    for path in args.tail do
      match parseDump (← IO.FS.readFile path) with
      | .ok fs => for f in fs do all := all.insertMany (used f)
      | .error m => IO.eprintln s!"{path}: {m}"; return 1
    for s in all do IO.println s
    return 0
  let [ir, dump] := args | IO.eprintln "usage: zmean IR DUMP | zmean --early DUMP | zmean --forms | zmean --used DUMP..."; return 2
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
      let S ← f.before.prog false []
      let arm := f.place2.isEmpty
      let (T, entry, _) ← if arm then armProg f else x86Prog f
      pure (⟨S, S.blocks.size - 1, f.params, []⟩, ⟨T, entry, (if arm then armStart f else x86Start f).map (·.1), if arm then keptLocs else xKept⟩)
    match r with
    | .ok (a, b) => asIR := asIR.insert f.name a; asCode := asCode.insert f.name b
    | .error m => IO.eprintln s!"{f.name}: {m}"; return 1
  for (what, m) in [("ir", asIR), ("code", asCode)] do
    match callFn m names (fun s => syms.getD s 0) 0 mem (some "f_main") [] with
    | .ret _ w => IO.println s!"{what} {" ".intercalate (w.out.toList.map toString)}"
    | _ => IO.println s!"{what} failed"
  return 0
