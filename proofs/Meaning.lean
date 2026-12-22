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
      let E := Env.machine (fun s => if s == frameSym then frame else sym s) (fun _ _ => 0) fun w f args _ => callFn fs names sym (depth + 1) w f args
      let given := HashMap.ofList (r.start.zip args)
      let s : State E := ⟨fun l => given.getD l (BitVec.ofNat 64 (0x7654321000000000 + l)), w, []⟩
      match run r.prog 1000000 r.prog.blocks[r.entry]!.ops r.prog.blocks[r.entry]!.exit s with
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
