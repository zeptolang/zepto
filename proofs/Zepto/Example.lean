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
/-- `once` of `once.zepto`: a list that is needed only in a try, and a call there that collects and then fails. -/
def onceArm := fnOf (include_str "../tests/example/once-arm64.dump")
def onceX86 := fnOf (include_str "../tests/example/once-amd64.dump")

#guard (checkFn arm).toBool && (checkX86 x86).toBool && (checkFn onceArm).toBool && (checkX86 onceX86).toBool

/-- What the other functions do: the memory, which function, its arguments, the line, and what the collector finds. -/
abbrev Others := Mem → Option String → List W → Site → List W → Outcome Mem
def envOf (others : Others) : Env := Env.machine (fun s => if s == frameSym then 0x9000 else 0x5000) (fun _ _ => 0) others

/-- `tell(n)` writes n and gives n + 1, but fails for 6; a wrong index fails with its line. -/
def telling : Others := fun w f args { line, .. } _ => match f, args with
  | some "f_tell", [v] => if v == 6 then .thrown 99 w else .ret (v + 1) { w with out := w.out.push v.toInt }
  | some "badIndex", _ | some "overflow", _ => .thrown (BitVec.ofNat 64 line) w
  | _, _ => .ret 0 w

/-- `fill` makes a list; `work` collects, that is, frees each list whose address is not found, writes how many are left, and fails with a message. -/
def freeing : Others := fun w f _ _ l => match f with
  | some "f_fill" => .ret 0x3000 { w with heads := w.heads.insert 0x3000 2 }
  | some "f_work" =>
    let heads := w.heads.filter fun a _ => l.contains a.toBitVec
    .thrown 0x7000 ({ w with heads, out := w.out.push heads.size }.store 8 0x7000 9)
  | _ => .ret 0 w

/-- The list 5, 6, 7 at 0x1000: its length, and at 16 the address of its elements. -/
def world : Mem :=
  let words : List (W × W) := [(0x1000, 3), (0x1010, 0x2000), (0x2000, 5), (0x2008, 6), (0x2010, 7)]
  let m : Mem := words.foldl (fun m (a, v) => Mem.store m 8 a v) {}
  { m with heads := HashMap.ofList [(0x1000, 3), (0x1010, 0x2000)] }

/-- `run` from block i on, and how many marked loads there were; it stops if at some place on the way a marked load may follow at an address that is no
header, as `HeadersOk` forbids. `hs`: the marked loads that may follow the blocks of P, all of them (`headsOf`). -/
def watch {o : Others} (P : Prog) (hs : Heads) : Nat → Nat → Nat → Conf (envOf o) → Option (Result (envOf o)) × Nat
  | 0, _, k, _ => (none, k)
  | n + 1, i, k, c =>
    if !(hs.from_ P.blocks[i]! c.1).all fun (a, _) => (envOf o).canRead c.2.2.world (.header (c.2.2.val a)) then (none, k) else
    let k := k + (nextReads c.1 c.2.1).countP fun a => match a with | .header _ => true | _ => false
    match step P c with | .error r => (some r, k) | .ok c' => watch P hs n (goes P i c) k c'

/-- The list hs leaves out no address: what may be read behind the beginning of a block is in it. -/
def complete (P : Prog) (hs : Heads) : Bool :=
  (List.range P.blocks.size).all fun i => (hs.from_ P.blocks[i]! P.blocks[i]!.ops).all fun (a, _) => (hs[i]?.getD []).any (·.1 == a)

theorem put_other {d q : Nat} : ∀ {a : Term}, d ∉ a.regs → a.put d q = a := by
  intro a h
  induction a <;> simp_all [Term.put, Term.regs]
  exact fun h' => absurd h'.symm h

theorem from_all {P : Prog} {hs : Heads} (hc : complete P hs = true) {a : Term} {b : Block} {ops : List Op} (h : Ahead P a b ops) :
    ∃ n, (a, n) ∈ hs.from_ b ops := by
  induction h with
  | here h => exact ⟨0, List.mem_append_left _ (List.mem_filterMap.2 ⟨_, h, rfl⟩)⟩
  | @over a b op ops hn _ ih =>
    obtain ⟨n, ih⟩ := ih
    refine ⟨n, List.mem_append_right _ (List.mem_filterMap.2 ⟨_, ih, ?_⟩)⟩
    have : op.back a = some a := by
      unfold Op.back
      split
      · rename_i d q; rw [put_other fun hd => hn d hd rfl]
      · rw [ite_eq_right]
        intro h
        obtain ⟨r, hr, h⟩ := List.any_eq_true.1 h
        exact hn r hr (by simpa using h)
    simp [this]
  | copy _ ih => obtain ⟨n, ih⟩ := ih; exact ⟨n, List.mem_append_right _ (List.mem_filterMap.2 ⟨_, ih, rfl⟩)⟩
  | @into a b t ht hx hu h ih =>
    obtain ⟨n, ih⟩ := ih
    have hlt : t < P.blocks.size := by
      rcases Nat.lt_or_ge t P.blocks.size with h' | h'
      · exact h'
      · rw [getElem!_neg P.blocks t (by omega)] at ih
        have hd : (default : Block) = { ops := [], exit := .nowhere } := rfl
        rw [hd] at ih; simp [Heads.from_, Exit.ahead] at ih
    have hm := List.all_eq_true.1 (List.all_eq_true.1 hc t (List.mem_range.2 hlt)) _ ih
    obtain ⟨⟨a', m⟩, hm', he⟩ := List.any_eq_true.1 hm
    simp only [beq_iff_eq] at he; subst he
    refine ⟨m + 1, List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨t, ht, ?_⟩, ?_⟩⟩
    · rw [ite_eq_left (List.contains_iff_mem.2 hx)]; exact List.mem_map.2 ⟨(a', m), hm', rfl⟩
    · simp only [Exit.passes, Bool.not_eq_true', List.any_eq_false, List.contains_iff_mem]; exact hu

/-- **`watch` is the assumption of the theorems**: a run to which it gives an end fulfils `HeadersOk` as `Statement.lean` says it. -/
theorem watched {o : Others} {P : Prog} {hs : Heads} (hc : complete P hs = true) {c0 : Conf (envOf o)} {n k : Nat}
    (h : (watch P hs n (P.blocks.size - 1) k c0).1.isSome = true) : HeadersOk P c0 := by
  intro a i c hr ha
  have key : ∃ n k, (watch P hs n i k c).1.isSome = true := by
    clear ha
    induction hr with
    | start => exact ⟨n, k, h⟩
    | step _ hs ih =>
      obtain ⟨n, k, ih⟩ := ih
      cases n with
      | zero => cases ih
      | succ n =>
        rw [watch] at ih
        split at ih
        · cases ih
        · dsimp only at ih; rw [hs] at ih; exact ⟨_, _, ih⟩
  obtain ⟨n, k, h⟩ := key
  cases n with
  | zero => cases h
  | succ n =>
    rw [watch] at h
    split at h
    · cases h
    · rename_i hn
      obtain ⟨m, hm⟩ := from_all hc ha
      simp only [Bool.not_eq_true', Bool.not_eq_false] at hn
      exact List.all_eq_true.1 hn _ hm

/-- How it ended, the first of the values given back (or the message), what was written, and the number of headers read. -/
def show_ {o : Others} : Option (Result (envOf o)) × Nat → String × Int × Array Int × Nat
  | (some (.ret _ vs w), k) => ("ret", (vs.headD 0).toInt, Mem.out w, k)
  | (some (.thrown v w), k) => ("thrown", v.toInt, Mem.out w, k)
  | (_, k) => ("?", 0, #[], k)

/-- What the theorems speak of, for one function and processor: S and T with the lists for the collector that the checker makes, and the start. -/
structure Both where
  S : Prog
  T : Prog
  entry : Nat
  start : List (Nat × Nat)
  kept : List Nat

/-- `code`: the instructions of which the machine code was made; `steps`: the lists behind the steps before it. -/
def both (f : Fn) (code : Code) (machine : Except String (Prog × Nat × List (Nat × Nat))) (start : List (Nat × Nat)) (kept regs : List Nat)
    (homes : Prog → Prog → Homes) (steps : Except String Lists) : Option Both := do
  let S ← (f.before.prog true []).toOption
  let P ← (code.prog false (kept.map fun l => .reg (keptReg l))).toOption
  let (T, entry, sites) ← machine.toOption
  let (needs, caught) := needsOf S
  let c := constantsOf S f.params
  let l := listsOf S (fun r => f.before.isFloat r || c.contains r || r == excLoc) needs caught (regs.map keptReg)
  let T := T.show (listsOfCode P T (← steps.toOption) f.at_ sites (homes T P).of (homes T P).snap)
  guard (Rooted T regs)
  return { S := S.show l, T, entry, start, kept }
def onArm (f : Fn) := both f f.after (armProg f) (armStart f) keptLocs armRoots (fun _ _ => armHomes f) (checkOpt f armRoots)
def onX86 (f : Fn) := both f f.tidy (x86Prog f) (x86Start f) xKept xKept (x86Homes f) (do checkTidy f (← checkOpt f xKept))

/-- A call with these arguments: S and T, begun in the places that `Runs` speaks of. -/
def runs (o : Others) (args : List W) (b : Both) : Option (List (String × Int × Array Int × Nat)) := do
  let given := HashMap.ofList ((b.start.map (·.1)).zip args)
  let m : State (envOf o) := ⟨fun l => given.getD l (BitVec.ofNat 64 (7000 + l)), world, [], 0⟩
  let place := HashMap.ofList (b.start.map fun (l, r) => (r, l))
  let s : State (envOf o) := { m with loc := fun r => m.loc (place.getD r 0) }
  guard (complete b.S (headsOf b.S))
  let end_ := watch b.T #[] 1000 b.entry 0 (at_ b.T b.entry m)
  if let (some (.ret _ vs _), _) := end_ then guard (vs.drop 1 == b.kept.map m.loc)
  return [show_ (watch b.S (headsOf b.S) 1000 (b.S.blocks.size - 1) 0 (begin_ b.S s)), show_ end_]

/-- The result of S and T on both processors, and how many headers S reads. -/
def expect (o : Others) (arm x86 : Fn) (args : List W) (how : String) (v : Int) (out : Array Int) (h : Nat) : Bool :=
  let want := some [(how, v, out, h), (how, v, out, 0)]
  (onArm arm).bind (runs o args) == want && (onX86 x86).bind (runs o args) == want

/-! `work([5, 6, 7], k)` -/
#guard expect telling arm x86 [0x1000, 2] "ret" (36 + 8 + 6) #[7] 11           -- tell(7) gives 8
#guard expect telling arm x86 [0x1000, 1] "ret" (18 - 1000 + 5) #[] 11         -- tell(6) fails, the error is caught
#guard expect telling arm x86 [0x1000, 3] "ret" (54 - 1000 + 7) #[] 10         -- xs[3] fails inside the try
#guard expect telling arm x86 [0x1000, 0] "thrown" 8 #[5] 10                   -- xs[-1] in line 8 fails outside of it
#guard expect telling arm x86 [0x1000, 2 ^ 62] "thrown" 6 #[] 3                -- 5 * 2^62 overflows in line 6

/-! ## What the collector finds: the other half of the theorems -/

/-- `tell` writes only whether the collector finds the list. -/
def looking : Others := fun w f _ _ l => match f with | some "f_tell" => .ret 0 { w with out := w.out.push (if l.contains 0x1000 then 1 else 0) } | _ => .ret 0 w
#guard expect looking arm x86 [0x1000, 2] "ret" (36 + 0 + 6) #[1] 11
#guard ((onArm arm).bind fun b => runs looking [0x1000, 2] { b with T := b.T.show {} }) == some [("ret", 42, #[1], 11), ("ret", 42, #[0], 0)]
-- the list that `once` made is freed in its try, nothing asks for it afterwards, and the assumptions of the theorem still hold in the block that catches.
#guard expect freeing onceArm onceX86 [3] "ret" 9 #[0] 1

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
-- a register as the second operand, and a number besides
def two (imm : Int) : Except String (List Op) := { arm.before.blocks[0]![0]! with op := "add", dst := some 1, a := some 0, b := some 0, imm }.ops true fun _ => false
#guard (two 0).toBool && !(two 1).toBool
-- a dump that breaks off, at its end and between two functions
def dumps (l : List String) : Bool := (parseDump ("\n".intercalate l)).toBool
#guard dumps ["func f", "end", "func g", "end"] && !dumps ["func f", "end", "func g"] && !dumps ["func f", "func g", "end"]
/-- An instruction that takes the address of a symbol. -/
def named (sym : String) : Ins := { arm.before.blocks[0]![0]! with op := "addr", dst := some 0, sym }
#guard ((named "d.0").ops true fun _ => false).toBool && !((named frameSym).ops true fun _ => false).toBool

end Zepto.Example
