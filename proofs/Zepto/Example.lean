import Zepto.CheckX86
import Zepto.Machine
/-! The main theorems are not empty: a function as the compiler made it (`tests/example/main.zepto`, `work`: a loop, checks of index and
overflow, calls, a try, an error that is caught and one that is not) is accepted for both processors, and here are runs of it in a world that
fulfils all laws of `Env`. In all of them the assumptions hold, something happens, and the IR and the machine code end with the same result. -/
namespace Zepto.Example
open Std

def fnOf (dump : String) : Fn := match parseDump dump with | .ok fs => fs[0]! | .error _ => default
def arm := fnOf (include_str "../tests/example/arm64.dump")
def x86 := fnOf (include_str "../tests/example/amd64.dump")

#guard (checkFn arm).toBool && (checkX86 x86).toBool

/-- `tell(n)` writes n and gives n + 1; a wrong index fails with its line; the first `tell` in a world where 6 was written fails, too. -/
def env : Env := Env.machine (fun s => if s == frameSym then 0x9000 else 0x5000) (fun _ _ => 0)
  fun w f args { line, .. } _ => match f, args with
  | some "f_tell", [v] => if v == 6 then .thrown 99 w else .ret (v + 1) { w with out := w.out.push v.toInt }
  | some "badIndex", _ | some "overflow", _ => .thrown (BitVec.ofNat 64 line) w
  | _, _ => .ret 0 w

/-- The list 5, 6, 7 at 0x1000: its length, and at 16 the address of its elements. -/
def world : Mem :=
  let words : List (W × W) := [(0x1000, 3), (0x1010, 0x2000), (0x2000, 5), (0x2008, 6), (0x2010, 7)]
  let m : Mem := words.foldl (fun m (a, v) => Mem.store m 8 a v) {}
  { m with heads := HashMap.ofList [(0x1000, 3), (0x1010, 0x2000)] }

/-- `run`, and how many marked loads there were; it stops if at some place on the way a marked load may follow at an address that is no
header, as `HeadersOk` forbids. `hs`: the marked loads that may follow the blocks of P, all of them (`headsOf`). A place is looked for in the text by
what follows it, as there. -/
def watch (P : Prog) (hs : Heads) : Nat → Nat → Conf env → Option (Result env) × Nat
  | 0, k, _ => (none, k)
  | n + 1, k, c =>
    let here (b : Block) : Bool := b.exit == c.2.1 && c.1.isSuffixOf b.ops
    if !P.blocks.all fun b => !here b || (hs.from_ b c.1).all fun (a, _) => env.canRead c.2.2.world (.header (c.2.2.val a)) then (none, k) else
    let k := k + (nextReads c.1 c.2.1).countP fun a => match a with | .header _ => true | _ => false
    match step P c with | .error r => (some r, k) | .ok c' => watch P hs n k c'

/-- How it ended, the first of the values given back (or the message), what was written, and the number of headers read. -/
def show_ : Option (Result env) × Nat → String × Int × Array Int × Nat
  | (some (.ret _ vs w), k) => ("ret", (vs.headD 0).toInt, Mem.out w, k)
  | (some (.thrown v w), k) => ("thrown", v.toInt, Mem.out w, k)
  | (_, k) => ("?", 0, #[], k)

/-- `work([5, 6, 7], k)`: the IR before `optimize`, and the machine code, begun in the places that `Runs` speaks of. -/
def runs (f : Fn) (code : Except String (Prog × Nat × List (Nat × Nat))) (start : List (Nat × Nat)) (kept : List Nat) (k : W) :
    Option (List (String × Int × Array Int × Nat)) := do
  let S ← (f.before.prog true []).toOption
  let (T, entry, _) ← code.toOption
  let given := HashMap.ofList ((start.map (·.1)).zip [0x1000, k])
  let m : State env := ⟨fun l => given.getD l (BitVec.ofNat 64 (7000 + l)), world, [], 0⟩
  let place := HashMap.ofList (start.map fun (l, r) => (r, l))
  let s : State env := { m with loc := fun r => m.loc (place.getD r 0) }
  let end_ := watch T #[] 1000 0 (at_ T entry m)
  if let (some (.ret _ vs _), _) := end_ then guard (vs.drop 1 == kept.map m.loc)
  return [show_ (watch S (headsOf S) 1000 0 (begin_ S s)), show_ end_]

/-- For k: the result of both, and how many headers the first reads. -/
def expect (k : W) (how : String) (v : Int) (out : Array Int) (h : Nat) : Bool :=
  let want := some [(how, v, out, h), (how, v, out, 0)]
  runs arm (armProg arm) (armStart arm) keptLocs k == want && runs x86 (x86Prog x86) (x86Start x86) xKept k == want

#guard expect 2 "ret" (36 + 8 + 6) #[7] 11            -- tell(7) gives 8
#guard expect 1 "ret" (18 - 1000 + 5) #[] 11          -- tell(6) fails, the error is caught
#guard expect 3 "ret" (54 - 1000 + 7) #[] 10          -- xs[3] fails inside the try
#guard expect 0 "thrown" 8 #[5] 10                    -- xs[-1] in line 8 fails outside of it
#guard expect (2 ^ 62) "thrown" 6 #[] 3               -- 5 * 2^62 overflows in line 6

/-! ## What the collector finds: the other half of the theorems -/

/-- As `env`, but `f_tell` writes only whether the collector finds the list, and nothing fails. -/
def collector : Env := Env.machine (fun s => if s == frameSym then 0x9000 else 0x5000) (fun _ _ => 0) fun w f _ _ l =>
  match f with | some "f_tell" => .ret 0 { w with out := w.out.push (if l.contains 0x1000 then 1 else 0) } | _ => .ret 0 w
/-- What the IR before `optimize` and the machine code write for `work([5, 6, 7], 2)`, both with the lists that the checker makes, and whether those of
the machine code are `Rooted`. `code`: the instructions of which the machine code was made. -/
def found (f : Fn) (code : Code) (machine : Except String (Prog × Nat × List (Nat × Nat))) (start : List (Nat × Nat)) (kept regs : List Nat)
    (homes : Prog → Prog → Homes) (steps : Except String Lists) (lists : Bool := true) : Option (Array Int × Array Int × Bool) := do
  let S ← (f.before.prog true []).toOption
  let P ← (code.prog false (kept.map fun l => .reg (keptReg l))).toOption
  let (T, entry, sites) ← machine.toOption
  let (needs, caught) := needsOf S
  let c := constantsOf S f.params
  let l := listsOf S (fun r => f.before.isFloat r || c.contains r || r == excLoc) needs caught (regs.map keptReg)
  let l' := listsOfCode P T (← steps.toOption) f.at_ sites (homes T P).of (homes T P).snap
  let given := HashMap.ofList ((start.map (·.1)).zip [0x1000, 2])
  let m : State collector := ⟨fun l => given.getD l (BitVec.ofNat 64 (7000 + l)), world, [], 0⟩
  let place := HashMap.ofList (start.map fun (l, r) => (r, l))
  let out : Option (Result collector) → Option (Array Int) := fun | some (.ret _ _ w) => some (Mem.out w) | _ => none
  let (S, T) := (S.show l, T.show (if lists then l' else {}))
  return (← out (run S 1000 (begin_ S { m with loc := fun r => m.loc (place.getD r 0) })), ← out (run T 1000 (at_ T entry m)), Rooted T regs)
def foundArm (lists : Bool := true) := found arm arm.after (armProg arm) (armStart arm) keptLocs armRoots (fun _ _ => armHomes arm) (checkOpt arm armRoots) lists
def foundX86 := found x86 x86.tidy (x86Prog x86) (x86Start x86) xKept xKept (x86Homes x86) (do checkTidy x86 (← checkOpt x86 xKept))
#guard foundArm == some (#[1], #[1], true) && foundX86 == some (#[1], #[1], true)
#guard foundArm (lists := false) == some (#[1], #[0], true)

/-- A home among the registers of floats for a value that is none. -/
def refused (f : Fn) (m : String) : Bool := match checkFn f with | .error e => e == m | .ok _ => false
#guard refused { arm with home := arm.home.map fun h => if h = 19 then 40 else h } "a list names a place where the collector does not look"

/-! ## What `armProg` and `x86Prog` refuse to read: each of these is `work` with one place changed -/

/-- The words from i on are l instead. -/
def put (f : Fn) (i : Nat) (l : List Nat) : Fn := { f with code := l.zipIdx.foldl (fun c (w, k) => c.set! (i + k) w) f.code }
def readsArm (f : Fn) : Bool := (armProg f).toBool
def readsX86 (f : Fn) : Bool := (x86Prog f).toBool

#guard readsArm (put arm 36 [0x18000000 + 19 - 36])       -- the jump at word 36 as it is: back to the head of the loop
#guard !readsArm (put arm 36 [0x14000000 + 103 - 36])     -- behind the last word
#guard !readsArm (put arm 36 [0x18000000 + 2 - 36])       -- into the prologue
#guard !readsArm (put arm 36 [0x14000000 + 89 - 36])      -- into the epilogue, between its three words
#guard !readsArm (put arm 5 [0x54000003 + 32 * (92 - 5)]) -- the check of the stack leads to another error
#guard readsX86 (put x86 13 [270 - 17, 0]) && !readsX86 (put x86 13 [(275 - 17) % 256, (275 - 17) / 256])
/-- What the check of the stack leads to is not the call, but a word that stops. -/
def lost (f : Fn) : Fn := { f with rels := f.rels.filter (·.sym != "rt_stack_overflow") }
#guard !readsArm (put (lost arm) 91 [0xD4200020])
#guard !readsX86 (put (lost x86) 270 [0x0f, 0x0b, 0x48, 0x8b, 0xc0])
-- an overflow that leads to the message about the stack: words that can be read, and code that is wrong
#guard readsArm (put arm 29 [0x540007C1]) && !(checkFn (put arm 29 [0x540007C1])).toBool
#guard readsX86 (put x86 75 [270 - 79]) && !(checkX86 (put x86 75 [270 - 79])).toBool
-- a call into the middle of a function, a stack limit from another place
#guard !readsArm { arm with rels := arm.rels.map fun r => if r.sym == "f_tell" then { r with add := 4 } else r }
#guard !readsArm { arm with rels := arm.rels.map fun r => if r.at_ == 2 then { r with add := 4096 } else r }
#guard !readsArm { arm with rels := arm.rels.map fun r => if r.at_ == 3 then { r with add := 8 } else r }

-- addresses that the linker writes where no instruction has its place for one, twice at one place, or of the frame under its name
def withRels (f : Fn) (g : List Rel → List Rel) : Fn := { f with rels := (g f.rels.toList).toArray }
def address (at_ : Nat) (sym := "f_tell") : Rel := { arm.rels[3]! with at_, sym }
#guard readsArm (withRels arm id) && !readsArm (withRels arm (· ++ [address 102])) && !readsX86 (withRels x86 (· ++ [address 321]))
#guard !readsArm (withRels arm (address 0 :: ·)) && !readsX86 (withRels x86 (address 0 :: ·))
#guard !readsArm (withRels arm fun l => l.map fun r => if r.at_ = 49 then { r with kind := 1 } else r)
#guard !readsArm (withRels arm (· ++ [arm.rels.back!])) && !readsX86 (withRels x86 (· ++ [x86.rels.back!]))
/-- `work` with the address of a symbol in the first register. -/
def addrArm (sym : String) : Fn :=
  withRels (put arm 62 [0x90000000, 0x91000000]) fun l => l.take 5 ++ [{ address 62 sym with kind := 1 }, { address 63 sym with kind := 2 }] ++ l.drop 5
def addrX86 (sym : String) : Fn := withRels (put x86 105 [0x48, 0x8d, 0x3d, 0, 0, 0, 0]) (· ++ [{ address 108 sym with kind := 4 }])
#guard readsArm (addrArm "d.0") && !readsArm (addrArm frameSym) && readsX86 (addrX86 "d.0") && !readsX86 (addrX86 frameSym)
-- the table of lines: the runtime searches it by halves
#guard !readsArm { arm with lines := arm.lines.reverse } && !readsX86 { x86 with lines := x86.lines.reverse }
-- a load by the stack pointer and an index; what the system may have put into x18
#guard readsArm (put arm 62 [0xF8617800]) && !readsArm (put arm 62 [0xF8617BE0])
#guard readsArm (put arm 62 [0xAA1103E0]) && !readsArm (put arm 62 [0xAA1203E0])
-- a call with more arguments than the frame has room for
def many : Fn := { arm with after := { arm.after with blocks := arm.after.blocks.map (·.map fun i => if i.sym == "f_tell" then { i with args := List.replicate 9 1 } else i) } }
#guard match armProg many with | .error m => m == "no room for the arguments of calls" | .ok _ => false
-- a function of C that leaves its result in the lowest 8 bits only
#guard !readsX86 { x86 with low8 := ["f_tell"] }
-- a frame of more than 512 KB; words and bytes that are none
def says (r : Except String (Prog × Nat × List (Nat × Nat))) (m : String) : Bool := match r with | .error e => e == m | .ok _ => false
#guard says (armProg { arm with frameWords := 70000 }) "a frame of more than 512 KB" && says (x86Prog { x86 with frameWords := 70000 }) "a frame of more than 512 KB"
#guard says (armProg (put arm 40 [arm.code[40]! + 2 ^ 32])) "a word of more than 32 bits" && says (x86Prog (put x86 40 [x86.code[40]! + 256])) "a byte of more than 8 bits"
-- behind the last instruction there is nothing
def ends (code : Except String (Prog × Nat × List (Nat × Nat))) (n : Nat) : Bool :=
  match code with | .ok (T, _, _) => (List.range n).any fun j => let b : Block := T.blocks[j]!; !b.ops.isEmpty && b.exit == .nowhere | .error _ => false
#guard ends (armProg arm) arm.code.size && ends (x86Prog x86) x86.code.size

/-- `work` without its check of the stack, everything else right. -/
def unchecked : Fn := { arm with
  code := (arm.code.extract 0 2 ++ arm.code.extract 6 arm.code.size).set! 87 0xD4200020, at_ := arm.at_.map (· - 4)
  rels := (arm.rels.filter fun r => r.sym != "rt_stack_limit" && r.sym != "rt_stack_overflow").map fun r => { r with at_ := r.at_ - 4 }
  lines := arm.lines.map fun (w, p) => (w - 4, p) }
#guard match armProg unchecked with | .error m => m == "no check of the stack" | .ok _ => false

/-- The IR of `work` with another jump at the end of its first block. -/
def jumps (t : Nat) : Except String Prog := { arm.before with blocks := arm.before.blocks.modify 0 fun b => b.modify (b.size - 1) ({ · with t }) }.prog true []
#guard (jumps 1).toBool && !(jumps 8).toBool && !(jumps nowhere).toBool
#guard !(({} : Code).prog true []).toBool
-- registers with the numbers of places that no instruction may name: read, written, asked for by the exit
def regs_ (g : Ins → Ins) (last : Bool) : Bool :=
  ({ arm.before with blocks := arm.before.blocks.modify 0 fun b => b.modify (if last then b.size - 1 else 0) g }.prog true []).toBool
#guard regs_ id false && regs_ id true && !regs_ ({ · with dst := some (keptReg 19) }) false && !regs_ ({ · with a := some excLoc }) false
#guard !regs_ ({ · with op := "br", a := some excLoc, e := 1 }) true && regs_ ({ · with op := "br", a := some 0, e := 1 }) true
-- a value that is known to be a list from here on: only in the reading with marks
def known (marks : Bool) : Except String (List Op) := { arm.before.blocks[0]![0]! with op := "mov", dst := some 1, a := some 0, hdr := true }.ops marks fun _ => false
#guard (known true).toOption == some [.set 1 (.op1 .known (.reg 0))] && (known false).toOption == some [.set 1 (.reg 0)]
/-- An instruction that takes the address of a symbol. -/
def named (sym : String) : Ins := { arm.before.blocks[0]![0]! with op := "addr", dst := some 0, sym }
#guard ((named "d.0").ops true fun _ => false).toBool && !((named frameSym).ops true fun _ => false).toBool

end Zepto.Example
