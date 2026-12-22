import Zepto.X86
/-! What the main theorems of `CheckProof.lean` say, `checkFn_sound` and `checkX86_sound`: `Runs`, `Shown`, `Rooted` and `framesOk`. What they do not
say stands at the end. To know what they claim, read this file and what it speaks of: `Term.lean` (values, operations, `Env`: the world outside and
what is assumed of it), `Core.lean` (programs and their runs), `IR.lean` (`Code.prog`: what the instructions of the
compiler mean), `Arm.lean` and `X86.lean` (`armProg`, `x86Prog`: what the machine code means). The rest, checker and proofs, need not be read: Lean has checked it. -/
namespace Zepto
open Std (HashMap)

variable {E : Env}

/-- The beginning of a program whose last block is the entry. -/
def begin_ (P : Prog) (s : State E) : Conf E := at_ P (P.blocks.size - 1) s

/-- The program ends with r. -/
def EndsWith (P : Prog) (c : Conf E) (r : Result E) : Prop := ∃ n, run P n c = some r

/-- In which block the program is after a step that it makes in block i: an error leads to the block that catches it. -/
def goes (P : Prog) (i : Nat) : Conf E → Nat
  | (.guard c _ _ _ :: _, _, s) => if s.val c = 0 then i else (s.tries.map (·.2)).headD i
  | (.call f args _ pos seen :: _, _, s) => match E.call s.world f (args.map s.val) pos (s.finds P seen) with
    | .thrown _ _ => (s.tries.map (·.2)).headD i
    | _ => i
  | (_ :: _, _, _) => i
  | ([], .jmp t, _) => t
  | ([], .br c t e, s) => if s.val c ≠ 0 then t else e
  | ([], .enter _ _ t _, _) => t
  | ([], _, _) => i

/-- The places that a run comes to, each with the number of its block. -/
inductive Reach (P : Prog) (c0 : Conf E) : Nat → Conf E → Prop
  | start : Reach P c0 (P.blocks.size - 1) c0
  | step {i c c'} : Reach P c0 i c → step P c = .ok c' → Reach P c0 (goes P i c) c'

/-- The number that register r holds behind these operations of a block, the last one first, if the text says it. `excLoc` stands for a message,
which is not null: only the first block behind an `rt_try_enter` reads it. -/
def numberIn (r : Nat) : List Op → Option W
  | [] => if r = excLoc then some 1 else none
  | .set d e :: ops => if d = r then match e with | .cst v => some v | .reg q => numberIn q ops | _ => none else numberIn r ops
  | op :: ops => if op.dst? = some r then none else numberIn r ops

/-- Where a block goes on: if it tests such a number, only there where this leads. -/
def Block.next (b : Block) : List Nat := match b.exit with
  | .br (.op2 (.cmp c) (.reg r) (.cst 0)) t e => match numberIn r b.ops.reverse with
    | some v => if c = .eq ∨ c = .ne then [if c.eval v 0 then t else e] else [t, e]
    | none => [t, e]
  | x => x.next

/-- In the text of the program, `ops` being what is left of block b, a marked load at the address that is a now may follow: `a` follows the copies
`d := q`, no register of it gets another value before the load, and no branch looks at one: it may ask whether there is a list at all. Errors are left
out: they may lead elsewhere. -/
inductive Ahead (P : Prog) : Term → Block → List Op → Prop
  | here {a b op ops} : .header a ∈ op.reads → Ahead P a b (op :: ops)
  | over {a b op ops} : (∀ r ∈ a.regs, op.dst? ≠ some r) → Ahead P a b ops → Ahead P a b (op :: ops)
  | copy {a d q b ops} : Ahead P a b ops → Ahead P (a.put d q) b (.set d (.reg q) :: ops)
  | into {a b t} : t ∈ b.next → t ∈ b.exit.ahead → (∀ r ∈ a.regs, r ∉ b.exit.uses) → Ahead P a P.blocks[t]! P.blocks[t]!.ops → Ahead P a b []

/-- The assumption on what the translator marks: wherever the program comes, a register through which a marked load may follow holds a list, a
string or a map already. Such a register is one that the program still needs (`Ahead.needs` in `Needs.lean`), so the collector finds what it holds, and
cannot make this false by freeing what it does not find. -/
def HeadersOk (P : Prog) (c0 : Conf E) : Prop :=
  ∀ a i c, Reach P c0 i c → Ahead P a P.blocks[i]! c.1 → E.canRead c.2.2.world (.header (c.2.2.val a)) = true

/-- The result with the registers that a function gives back besides. -/
def Result.with_ (l : List W) : Result E → Result E
  | .ret k vs w => .ret k (vs ++ l) w
  | r => r

/-! ## The two calling conventions -/

/-- Where the calling convention puts the parameters, and the registers that the function must leave as they were: location of the machine,
register of the source. -/
def armStart (f : Fn) : List (Nat × Nat) :=
  (argLocs inLoc (f.params.map f.before.isFloat)).zip f.params ++ keptLocs.map fun l => (l, keptReg l)

/-- The same for x86-64. -/
def x86Start (f : Fn) : List (Nat × Nat) :=
  (xArgLocs inLoc (f.params.map f.before.isFloat)).zip f.params ++ xKept.map fun l => (l, keptReg l)

/-! ## The claim -/

/-- The machine code T, entered at its block `entry`, does what S does.

`place` says for every register of the source which location of the machine holds its value at the start: for the parameters the one of the
calling convention (`start`). Other registers matter only where the source reads one before it sets it; it finds then what lies in that place.
Then for every environment and every state of the machine at the entry, if the marks are right and S does not read or write where nothing is:
S does not end `wrong`, T ends with a result if and only if S does, with the same one, and it gives back the registers `kept` as it found them.
So T does not read or write where nothing is either, nor does it run on where no instruction is (`fault` and `wrong` are results, too).

A program that runs forever has no result, but the claim speaks of it, too: `E` may be a world that writes down all calls and ends the process
at any one of them (`Env.watch` in `Env.lean` makes one of every other), and up to there T did what S did. -/
def Runs (S T : Prog) (entry : Nat) (start : List (Nat × Nat)) (kept : List Nat) : Prop :=
  ∃ place : Nat → Nat, (∀ l r, (l, r) ∈ start → place r = l) ∧
    ∀ (E : Env) (m : State E), m.tries = [] →
      let s : State E := { m with loc := fun r => m.loc (place r) }
      HeadersOk S (begin_ S s) → ¬ EndsWith S (begin_ S s) .fault →
        ¬ EndsWith S (begin_ S s) .wrong ∧
        ∀ r, EndsWith T (at_ T entry m) r ↔ ∃ r', EndsWith S (begin_ S s) r' ∧ r = r'.with_ (kept.map m.loc)

/-! ## What the collector finds

It frees what it finds no address of, in the words of the stack or in the registers that calls keep. So whatever a program still needs must stand
there at every call, as it is. The instructions S are the program: they name at each call all that they still need (`Shown`), T names locations
of the machine where the collector looks (`Rooted`), and `Runs` is about S and T with these lists (`Prog.show`). An environment sees the values that
the lists name (`State.finds`), and may do with the memory what it likes: free all that they do not lead to, or end the process at one call and show
them. As both do the same in every environment, the values that S names stand in the places that T names, at every call. -/

/-- In the text of the program, `ops` being what is left of block b, the value that register r has now may still matter: something is done with it,
or it goes into a value that matters, behind these operations or in a block that catches errors, where an error may lead at any time. Loads count as
something done, also if nobody uses what they read. A run in which the registers left out here hold anything else ends in the same way: `needs_all` in
`Needs.lean`. -/
inductive Needs (P : Prog) : Nat → Block → List Op → Prop
  | here {r b op ops} : r ∈ op.uses → (∀ d e, op = .set d e → e.reads ≠ []) → Needs P r b (op :: ops)
  | value {r b d e ops} : r ∈ e.regs → Needs P d b ops → Needs P r b (.set d e :: ops)
  | caught {r b d e ops a pos t} {i h : Nat} : r ∈ e.regs → P.blocks[i]!.exit = .enter a pos t h → Needs P d P.blocks[h]! P.blocks[h]!.ops →
      Needs P r b (.set d e :: ops)
  | over {r b op ops} : op.dst? ≠ some r → Needs P r b ops → Needs P r b (op :: ops)
  | exit {r b} : r ∈ b.exit.uses → Needs P r b []
  | into {r b t} : t ∈ b.next → Needs P r P.blocks[t]! P.blocks[t]!.ops → Needs P r b []

/-- Registers of a function that only get what stands in its instructions, a number or the address of a symbol or of a word of the frame, or copies
of each other: nothing there can be freed. -/
def Constants (P : Prog) (params : List Nat) (c : Nat → Bool) : Prop :=
  ∀ r, c r = true → r < hidden ∧ r ∉ params ∧ ∀ (i : Nat), ∀ op ∈ P.blocks[i]!.ops, op.dst? = some r →
    ∃ e, op = .set r e ∧ ((∃ v, e = .cst v) ∨ (∃ s o, e = .sym s o) ∨ ∃ q, e = .reg q ∧ c q = true)

/-- `map_at` finds its key and changes nothing (`Env.at_hit`: nothing is freed), or it does not return (`Env.at_miss`): behind it nothing is needed. -/
def looksUp (f : Option String) (pos : Site) : Bool := f == some "map_at" && pos.words 2

/-- The calls of P name what is needed behind them, and `P.wanted` what is needed where errors arrive, and with it what the caller has in the
registers `regs`: it needs that when the function comes back, also after a call that `looksUp` (then nothing was freed) or a check. If an error
leaves the function, the caller finds what it needs in words of its own frame: `Rooted`. Left out are constants, floats (`float`; if the program keeps
an address there, nobody finds it) and the place of the message of an error, which is not there yet. -/
def Shown (P : Prog) (params : List Nat) (float : Nat → Bool) (regs : List Nat) : Prop :=
  ∃ c, Constants P params c ∧
    let must (r : Nat) (needed : Prop) : Prop := (needed ∧ float r = false ∧ c r = false ∧ r ≠ excLoc) ∨ r ∈ regs.map keptReg
    (∀ (i : Nat) before f args dst pos seen after, P.blocks[i]!.ops = before ++ .call f args dst pos seen :: after →
      looksUp f pos = false → ∀ r, must r (Needs P r P.blocks[i]! after ∧ dst ≠ some r) → r ∈ seen) ∧
    ∀ (i : Nat) a pos t h, P.blocks[i]!.exit = .enter a pos t h →
      ∀ r, must r (Needs P r P.blocks[h]! P.blocks[h]!.ops) → r ∈ P.wanted[h]?.getD []

/-- The lists of T name words of the frame, but not those for the arguments of calls, which belong to the function that is called, and the
registers `regs`. Those for errors name only words of the frame, and what the `rt_try_enter` before which the block stands has kept of these registers
in the frame. -/
def Rooted (T : Prog) (regs : List Nat) : Bool :=
  let word (l : Nat) : Bool := slotLoc 0 ≤ l && l < inLoc 0 && !T.killed.contains l
  T.blocks.all fun b => b.ops.all (fun | .call _ _ _ _ seen => seen.all fun l => word l || regs.contains l && !T.killed.contains l | _ => true) &&
    match b.exit with
    | .enter _ _ _ h => (T.wanted[h]?.getD []).all fun l => word l || b.ops.any fun
      | .set d (.reg r) => d == l && snapLoc 0 0 ≤ d && regs.contains r
      | _ => false
    | _ => true

/-- The registers that calls keep and the collector looks at: x19-x28. For x86-64 `xKept`: rbx, r12-r15. -/
def armRoots : List Nat := (List.range 10).map (· + 19)

/-- Lists for the calls of a program, block by block in their order, and for the blocks that catch errors. -/
structure Lists where
  calls : Array (List (List Nat)) := #[]
  wanted : Array (List Nat) := #[]

def showOps : List Op → List (List Nat) → List Op
  | .call f args dst pos _ :: r, ls => .call f args dst pos (ls.headD []) :: showOps r ls.tail
  | op :: r, ls => op :: showOps r ls
  | [], _ => []

/-- The program with these lists, and nothing else changed. -/
def Prog.show (P : Prog) (l : Lists) : Prog :=
  { P with blocks := P.blocks.mapIdx fun i b => { b with ops := showOps b.ops (l.calls[i]?.getD []) }, wanted := l.wanted }

/-- Words of a frame that `rt_try_enter` writes (`TryFrame`, native/rt/core.c). -/
def tryWords : Nat := 22

/-- **A test of the text of f that both theorems repeat, no claim about its runs.** In the meaning of this proof the places of registers in the frame are no memory, so no store
can hit them, and neither is what `rt_try_enter` keeps. On the machine they stand beside the words that `frame` gives the address of: what is
written there directly, or by `rt_try_enter`, must stay within these words, and nothing else may use those of a try, no other try either.
(What other functions of the runtime do with such an address is not looked at.) -/
def framesOk (f : Fn) : Bool :=
  let at_ : HashMap Nat Int := f.before.blocks.foldl (init := {}) fun m b => b.foldl (init := m) fun m i =>
    match i.op, i.dst with | "frame", some d => m.insert d i.imm | _, _ => m
  let within (k n : Int) : Bool := 0 ≤ k && k + n ≤ 8 * f.frameWords
  let ofTry (i : Ins) : Bool := i.op == "call" && (i.sym == "rt_try_enter" || i.sym == "rt_try_leave")
  let all := f.before.blocks.toList.flatMap (·.toList)
  let tries := (all.filterMap fun i => if ofTry i then i.args.head?.bind (at_[·]?) else none).eraseDups  -- the words where one begins
  let free (k n : Int) : Bool := tries.all fun t => k + n ≤ 8 * t || 8 * (t + tryWords) ≤ k
  tries.all (fun t => within (8 * t) (8 * tryWords) && tries.all fun u => t == u || t + tryWords ≤ u || u + tryWords ≤ t) &&
  all.all fun i => match i.op, i.a.bind (at_[·]?) with
    | "load", some k | "store", some k => if i.b.isSome then tries.isEmpty else within (8 * k + i.imm) i.size && free (8 * k + i.imm) i.size
    | "call", _ => ofTry i || i.args.all fun a => (at_[a]?).all fun k => free (8 * k) 8
    | _, _ => true

/-! ## What the theorems do not say

About what S stands for:
* That S means what the Zepto program says is the matter of the front end. That `IR.lean`, `Arm.lean` and `X86.lean` give an instruction the meaning
  that it has is tested (`tests/meaning.py`), not proven.
* `HeadersOk` and "S does not read or write where nothing is" are hypotheses of `Runs`. Nobody proves them for a program. If they fail somewhere in a
  run, T has done what S did up to the last call before (`Env.watch`), and nothing is said from there on. That the collector does not make them
  fail by freeing what no list names is an argument with two halves that Lean has checked, `needs_all` and `Ahead.needs`, both about the block in which
  the run is, and one that it has not: that S comes to memory only through what it needs.
* A register that S reads before it sets it holds whatever lies in its place: T may then give anything back, as S does.
* If S itself keeps an address only in another form (as a sum that leads out of the object), or in a register that it calls a float, then no
  collector finds it, and `Shown` does not say so.
* What a call only passes on is in no list of S: the function that is called has to keep it where the collector looks. If it is one of ours, this theorem
  says so about it; if it is one of the runtime, it is an assumption on its C code and on the C compiler.

About one function:
* The others are `E.call`: that all functions together do what the module says is not put together here, and that a function of the runtime is
  called with the arguments that its C code expects is not compared. They keep the registers and the words of our frame that the calling convention
  says, and `rt_try_enter` and `rt_unwind` do what `armProg` and `x86Prog` write for them: assumptions.
* The stack pointer, the frame pointer and the return address are right at the end because the readers know the words that end a function, and
  read no others as a return. No theorem names them.
* The words that `frame` gives addresses of, and what `rt_try_enter` keeps, are memory; the places of registers in the frame are not. That no
  store and no function of the runtime writes from the ones into the others is only tested, for direct uses of such an address: `framesOk`
  looks whether each try has its words within the frame, none that another uses, and whether loads and stores by a number stay inside. If S
  writes beside its words in another way, the machine may do something else than T, also with the registers `kept`.
* The check of the stack at the start of a function is read and left out, as if there were always enough. A signal may end a function anywhere: it ends
  the program, or the request that a server works on, and never goes on in a block that catches.

About what is written down besides the code:
* They speak of the text that `irdump` wrote, not of the executable (`tests/meaning.py` compares the words of both). Data (`addr d.1`) is compared by
  its name; what stands there is not looked at.
* Every call and every check has its line in S and T. Not compared are the line of `rt_stack_overflow`, entries in the table of lines where no call
  is, and the name of the function in a message.

About the world:
* In the laws of `Env` stand the assumptions on the runtime. Two are simpler than the world: the store of a program never changes a length or data
  pointer (one that does has no meaning here), and `a + b` is `b + a` also for the bits of a NaN. `E` is a world in which nobody else changes
  memory between two calls: one thread.
* `map_find`, `map_getOr` and `map_at` write one word of the map all the same: a hint where the last key was (`m->last` in `map.c`), which `map_set` compares
  with its key before it uses it. The laws say that memory stays as it is: that the hint makes no difference is an assumption.
* What a call leaves in the register of its result is the value of that call. For the functions in `low8`, a list in the dump, `x86Prog` takes
  only the lowest 8 bits; that no other function leaves some bits open is an assumption, for ARM64 of all.
* The collector: that it looks where `Rooted` says, and keeps what an address inside of an object leads to, is an assumption on `gc.c`. So is that
  it does not run in `map_find`, `map_getOr`, `map_at` and `map_set` that find their key, `fma` and `rt_try_enter`: the laws say what these do, whatever the
  lists name, so no environment can show a wrong list there.
* A program that turns forever without a call: T has no result either, nothing more. How long something takes, and how much stack: nothing.

`COVERAGE.md` has the place in our code for each assumption, and the test that fails when it no longer holds. -/

end Zepto
