"""Is every rule of the checker needed, and does a line of Zepto/Cases.lean, CasesX86.lean or Example.lean show it?

usage: rules.py [--jobs 2] [WORD ...]

Each rule below is switched off in a copy of proofs/ (the text on the left is replaced by the one on the right), and one of the three must then
fail. A rule whose absence nothing notices is either not needed or not shown. Exit status 1 if there is one.
WORD: only the rules whose description contains one of them."""
import concurrent.futures, os, queue, re, shutil, subprocess, sys, tempfile

here = os.path.dirname(os.path.abspath(__file__))
proofs = os.path.dirname(here)
lake = os.path.join(os.path.abspath(os.environ.get("LEAN_BIN") or os.path.join(proofs, "..", "..", "lean", "toolchain", "bin")), "lake")
W, C, G, S, A, X, I, K = ("Zepto/" + f for f in ("Walk.lean", "Check.lean", "Gen.lean", "Statement.lean", "Arm.lean", "X86.lean", "IR.lean", "CheckX86.lean"))
RULES = [
    (W, "store: size", "if n = n' ∧ (y.ofS a)", "if (y.ofS a)"),
    (W, "store: address", "(y.ofS a).isSome ∧ y.ofS a = y.ofT a' ∧ (y.ofS v)", "(y.ofS v)"),
    (W, "store: value", "∧ (y.ofS v).isSome ∧ y.ofS v = y.ofT v' then .ok (some { y with ew := y.ew + 1 })", "then .ok (some { y with ew := y.ew + 1 })"),
    (W, "store: changes the memory", "y.ofS v = y.ofT v' then .ok (some { y with ew := y.ew + 1 })", "y.ofS v = y.ofT v' then .ok (some y)"),
    (W, "map_set as store: size", "if n' = 8 ∧ pos.words 3", 'if pos.words 3'),
    (W, "map_set as store: what the arguments are", "if n' = 8 ∧ pos.words 3 ∧", "if n' = 8 ∧"),
    (W, "map_set as store: the key is there", "∧ y.found m k true ∧ y.ofT a'", "∧ y.ofT a'"),
    (W, "map_set as store: address", "∧ y.ofT a' = some (.find y.ew m k)", ""),
    (W, "map_set as store: value", "∧ y.ofT v' = some v then .ok (some { y with ew := y.ew + 1 })", "then .ok (some { y with ew := y.ew + 1 })"),
    (W, "map_set as store: changes the memory", "∧ y.ofT v' = some v then .ok (some { y with ew := y.ew + 1 })", "∧ y.ofT v' = some v then .ok (some y)"),
    (W, "map_getOr: the key is there", "else if y.found m k true then .go { y with s := y.s.insert r (.load y.ew 8 slot)", "else if !y.found m k false then .go { y with s := y.s.insert r (.load y.ew 8 slot)"),
    (W, "map_getOr: what the arguments are", "if !pos.words 3 then .no", "if false then .no"),
    (W, "map_getOr: the key is not there", "else if y.found m k false then .go { y with s := y.s.insert r d, touched := .key m k :: y.touched } else .no", "else .go { y with s := y.s.insert r d, touched := .key m k :: y.touched }"),
    (W, "map_at: the key is there", "if pos.words 2 && y.found m k true then", "if pos.words 2 then"),
    (W, "map_at: what the arguments are", "if pos.words 2 && y.found m k true then", "if y.found m k true then"),
    (W, "map_at that fails: the key is not there", "pos.words 2 && y.found m k false", "pos.words 2"),
    (W, "map_at that fails: what the arguments are", "pos.words 2 && y.found m k false", "y.found m k false"),
    (W, "map_find as an operation: what the arguments are", "if pos.words 2 then .set d (.find 0 m k) else o", ".set d (.find 0 m k)"),
    (W, "fma as an operation: what the arguments are", "if pos.floats 3 then .set d (.op3 .fmadd a b c) else o", ".set d (.op3 .fmadd a b c)"),
    (W, "check: condition", "if normCond v' = (u, b) ∧ sym = sym'", "if sym = sym'"),
    (W, "check: function", "(u, b) ∧ sym = sym' ∧ pos", "(u, b) ∧ pos"),
    (W, "check: place", "sym = sym' ∧ pos = pos' ∧", "sym = sym' ∧"),
    (W, "check: arguments", "pos = pos' ∧ (args.mapM y.ofS).isSome ∧ args.mapM y.ofS = args'.mapM y.ofT then\n        .ok", "pos = pos' then\n        .ok"),
    (W, "check: what it tells", "facts := (u, !b) :: y.facts } )".replace("} )", "})"), "facts := (u, b) :: y.facts })"),
    (W, "check left out by the source: known", "if y.knows u (!b) then .go y else", "if true then .go y else"),
    (W, "check left out by the target: known", "if y.knows u (!b) then some false else", "if true then some false else"),
    (W, "check that fails, source: does not return", "y.knows u b && noret sym then .fails", "y.knows u b then .fails"),
    (W, "check that fails, target: does not return", "y.knows u b && noret sym then some true", "y.knows u b then some true"),
    (W, "call: function", "if f = f' ∧ (pos = pos'", "if (pos = pos'"),
    (W, "call: place, what the arguments and the result are", "(pos = pos' ∨ dst' = none ∧ { pos with dst := none } = pos') ∧ ", ""),
    (W, "call: a result of another kind, only if nobody takes it", "dst' = none ∧ { pos with dst := none } = pos'", "{ pos with dst := none } = pos'"),
    (W, "call: arguments", "(args.mapM y.ofS).isSome ∧ args.mapM y.ofS = args'.mapM y.ofT then\n      if", "true then\n      if"),
    (W, "call: registers it changes", "t := putDst (eraseAll y.t w.T.killed) dst'", "t := putDst y.t dst'"),
    (W, "call: the collector finds what is needed", "if !y.sameFinds w seen seen' then", 'if false then'),
    (W, "call: the collector finds what is needed, behind it", "y.sameLocs seen seen' && y.tries.all", 'y.tries.all'),
    (W, "call: the collector finds what is needed, in the block that catches", "(w.cut h).all fun (h', _) => y.sameLocs", "(w.cut h).all fun (h', _) => true || y.sameLocs"),
    (W, "check: the collector finds what is needed", "if !y.sameFinds w [] [] then", "if false then"),
    (W, "call: changes the memory", "ew := y.ew + 1, eh := y.ew + 1, nr := y.nr + 1, tries, touched := [] })", "eh := y.ew + 1, nr := y.nr + 1, tries, touched := [] })"),
    (W, "call: changes headers", "ew := y.ew + 1, eh := y.ew + 1, nr := y.nr + 1, tries, touched := [] })", "ew := y.ew + 1, nr := y.nr + 1, tries, touched := [] })"),
    (W, "call: each result is another", "eh := y.ew + 1, nr := y.nr + 1, tries, touched := [] })", "eh := y.ew + 1, tries, touched := [] })"),
    (W, "call: what was read before may be gone", "nr := y.nr + 1, tries, touched := [] })", "nr := y.nr + 1, tries })"),
    (W, "call: what does not come back", "| some g, _ => noret g", "| some _, _ => true"),
    (W, "leaving a try: it is active", "| [] => none\n  | (b, _) :: r => if sameOffset", "| [] => some []\n  | (b, _) :: r => if sameOffset"),
    (W, "error: anything but a store may throw", "| .store .. => false\n  | _ => true", "| _ => false"),
    (W, "error: a store does not throw", "| .store .. => false\n  | _ => true", "| _ => true"),
    (W, "error: registers a call changes", "t := (eraseAll y.t killed).insert excLoc", "t := y.t.insert excLoc"),
    (W, "error: the message is not null", "facts := (.op2 (.cmp .eq) (.res y.nr) (.cst 0), false) :: y.facts, tries := r", "tries := r"),
    (W, "error: what was read before may be gone", "tries := r, touched := [] })]", "tries := r })]"),
    (W, "cut point: the source has moved", "if c.moved ∧ q = (c.i, c.p)", "if q = (c.i, c.p)"),
    (W, "cut point: the source is there", "if c.moved ∧ q = (c.i, c.p)", "if c.moved"),
    (W, "branch: the same question", "if u = u' then both", "if true then both"),
    (W, "branch: which way, one side", "(.at_ w.S (if b = b' then t' else f')) [] (.jmp t)", "(.at_ w.S t') [] (.jmp t)"),
    (W, "branch: which way, other side", "(.at_ w.S (if b = b' then f' else t')) [] (.jmp f)", "(.at_ w.S f') [] (.jmp f)"),
    (W, "branch of the source alone: known, yes", "if y.knows u b then some (y, .at_ w.S t)", "if true then some (y, .at_ w.S t)"),
    (W, "branch of the source alone: known, no", "else if y.knows u (!b) then some (y, .at_ w.S f) else none", "else some (y, .at_ w.S f)"),
    (W, "branch of the target alone: what it tells", "{ y with facts := (u, !b) :: y.facts } c [] (.jmp f)", "{ y with facts := (u, b) :: y.facts } c [] (.jmp f)"),
    (W, "return: no active try", "if !y.tries.isEmpty then stop \"a return inside a try\"\n        else if", "if"),
    (W, "return: the same values", "if k' = k ∧ (vs.mapM y.ofT).isSome ∧ vs'.mapM y.ofS = vs.mapM y.ofT then", "if k' = k then"),
    (W, "return: a float or not", "if k' = k ∧ (vs.mapM", "if (vs.mapM"),
    (W, "entering a try: the same frame", "if s = frameSym ∧ y.ofS a' = some (.sym s o) ∧", "if s = frameSym ∧"),
    (W, "entering a try: the same place", "∧ pos' = pos ∧ w.cut h", "∧ w.cut h"),
    (W, "entering a try: the block that catches", "∧ w.cut h = some (h', 0) ∧", "∧"),
    (W, "entering a try: another frame than the active ones", "!sameOffset o b && w.cut g", "w.cut g"),
    (W, "entering a try: another block that catches than the active ones", "&& w.cut g != w.cut h) then", ") then"),
    (W, "entering a try: registers it changes", "{ y with t := eraseAll y.t w.T.killed, ew := y.ew + 1, eh", "{ y with ew := y.ew + 1, eh"),
    (W, "entering a try: changes the memory", "w.T.killed, ew := y.ew + 1, eh := y.ew + 1, tries", "w.T.killed, eh := y.ew + 1, tries"),
    (W, "entering a try: changes headers", "w.T.killed, ew := y.ew + 1, eh := y.ew + 1, tries", "w.T.killed, ew := y.ew + 1, tries"),
    (W, "entering a try: what was read before may be gone", "tries := (o, h) :: y.tries, touched := [] }", "tries := (o, h) :: y.tries }"),
    (W, "a location that holds anything", "go { y with t := y.t.erase d } c r tx\n  | op", "go y c r tx\n  | op"),
    (W, "reading: only what the source reads", "    if w.mayRead y c (nextReads tops tx) then", "    if true then"),
    (W, "reading: the same kind of access", "y.touched.contains a ||", "y.touched.any (fun b => match b, a with | .bytes _ x, .header z => x == z | x, z => x == z) ||"),
    (W, "reading: what the source reads next", "(nextReads c.ops c.x).any (fun b => b.mapM y.ofS == some a)", "(nextReads c.ops c.x).any (fun _ => true)"),
    (W, "reading early: only headers", "    | .header a => w.heads.any", "    | .header a | .bytes _ a => w.heads.any"),
    (W, "reading early: the address", "(h.from_ { w.S.blocks[c.i]! with exit := c.x } c.ops).any fun (b, _) => y.ofS b == some a", "(h.from_ { w.S.blocks[c.i]! with exit := c.x } c.ops).any fun _ => true"),
    (W, "headers ahead: not where the text says that no way leads", "| [] => (b.next.flatMap", "| [] => (b.exit.next.flatMap"),
    (W, "headers ahead: not where only an error leads", "if b.exit.ahead.contains t then", "if true then"),
    (W, "headers ahead: only marked loads", "(fun | .header a => some (a, 0) | _ => none)", "(fun | .header a | .bytes _ a => some (a, 0) | _ => none)"),
    (W, "headers ahead: no branch looks at the register", "!a.regs.any x.uses.contains", "true"),
    (W, "headers ahead: a register that changes", "if a.regs.any (op.dst? == some ·) then none else some a", "some a"),
    (W, "headers ahead: a copy", ".set d (.reg q) => some (a.put d q)", ".set _ (.reg _) => some a"),
    (W, "headers ahead: a smaller number behind each block", ".map fun (a, n) => (a, n + 1)", ".map fun (a, n) => (a, n)"),
    (W, "headers ahead: the claims are compared", "l.any fun (b, m) => b == a && m ≤ n", "l.any fun (b, m) => b == a"),
    (W, "headers ahead: the address of a claim", "l.any fun (b, m) => b == a && m ≤ n", "l.any fun (_, m) => m ≤ n"),
    (W, "claims: the active tries", "c.tries == y.tries && (!c.catches", "(!c.catches"),
    (W, "claims: a message", "(!c.catches || (y.getS excLoc).any fun m => y.knows (.op2 (.cmp .eq) m (.cst 0)) false) &&", ""),
    (W, "claims: registers of the source", "c.facts.all (fun (r, t) => y.ofS t == y.getS r) &&", ""),
    (W, "claims: locations of the target", "c.rel.all (fun (l, t) => (y.ofS t).isSome && (y.ofS t == y.getT l || (y.ofS t).map y.reduce == y.getT l))", "true"),
    (C, "start: calls change no register of the source", "if !S.killed.isEmpty then .error \"calls change locations of the source\"\n    else if", "if"),
    (C, "start: at the beginning", "c.at_ == (S.blocks.size - 1, 0) && c.tries", "c.tries"),
    (C, "start: no active try", "c.tries.isEmpty && !c.catches", "!c.catches"),
    (C, "start: no message", "&& !c.catches && start", "&& start"),
    (C, "start: parameters", "start.all (fun (l, r) => c.rel.contains (l, .reg r)) &&", ""),
    (C, "start: one name for each register", "&& c.rel.find? (·.2 == .reg r) == some (l, .reg r)", ""),
    (C, "start: only names", "== some (l, .reg r) | _ => false)", "== some (l, .reg r) | _ => true)"),
    (C, "start: a register with a value has no name", "| .reg r => !c.given r && c.rel", "| .reg r => c.rel"),
    (C, "start: a value that another register has", "== some (r, t) | _ => false)", "== some (r, t) | _ => true)"),
    (C, "start: values do not depend on each other", "| .reg r' => !c.given r' && c.facts", "| .reg r' => c.facts"),
    (C, "start: one value for each register", "&& c.facts.find? (·.1 == r) == some (r, t)", ""),
    (C, "start: the claims on headers", 'else if !(hs.all (headsOk S)) then .error "the claims on headers"', "else if false then .error \"\""),
    (C, "a step of the instructions: calls change no register", 'if !T.killed.isEmpty then throw "calls change locations of the target"', ""),
    (C, "a step of the instructions: the same registers at the start", "c.facts.isEmpty && c.rel.all fun (l, t) => t == .reg l", "true"),
    (C, "readings: header, target", "| .set d (.hdr _ a), .set d' (.load _ 8 a') => d == d' && a == a'", "| .set d (.hdr _ a), .set d' (.load _ 8 a') => a == a'"),
    (C, "readings: header, address", "| .set d (.hdr _ a), .set d' (.load _ 8 a') => d == d' && a == a'", "| .set d (.hdr _ a), .set d' (.load _ 8 a') => d == d'"),
    (C, "readings: a value known to be a list, target", "| .set d (.op1 .known a), .set d' a' => d == d' && a == a'", "| .set d (.op1 .known a), .set d' a' => a == a'"),
    (C, "readings: a value known to be a list, value", "| .set d (.op1 .known a), .set d' a' => d == d' && a == a'", "| .set d (.op1 .known a), .set d' a' => d == d'"),
    (C, "readings: other operations", "| o, o' => o == o'", '| _, _ => true'),
    (C, "readings: as many operations", "| _, _ => false\n\ndef sameExit", "| _, _ => true\n\ndef sameExit"),
    (C, "readings: results", "| .ret k vs, x => x == .ret k (vs ++ kept.map .reg)", "| .ret _ _, _ => true"),
    (C, "readings: other exits", "| x, x' => x' == x", "| _, _ => true"),
    (C, "readings: the first keeps registers over calls", "P.killed.isEmpty && Q.killed.isEmpty &&", "Q.killed.isEmpty &&"),
    (C, "readings: the second keeps registers over calls", "P.killed.isEmpty && Q.killed.isEmpty &&", "P.killed.isEmpty &&"),
    (C, "readings: the place of the message is not kept", "!kept.contains excLoc &&", ""),
    (C, "readings: as many blocks", "P.blocks.size == Q.blocks.size &&\n", "\n"),
    (C, "readings: the lists for the blocks that catch", "P.wanted == Q.wanted && ", ""),
    (C, "collector: a list names what is needed behind the call", "l.toList.all fun q => d == some q || apart q || seen.contains q", "true"),
    (C, "collector: a list names the registers of the caller", "looksUp f pos || callers.all seen.contains &&", "looksUp f pos ||"),
    (C, "collector: every call", "let ok := ok && match op with", "let ok := match op with"),
    (C, "collector: what the blocks need is claimed right", "l.toList.all needs[i]!.contains &&", ""),
    (C, "collector: the block that catches", "caught.contains q && (apart q || seen.contains q)", "caught.contains q"),
    (C, "collector: what the blocks that catch need is claimed right", "caught.contains q && (apart q || seen.contains q)", "(apart q || seen.contains q)"),
    (C, "collector: the block that catches, the registers of the caller", "callers.all seen.contains && needs[h]!", "needs[h]!"),
    (C, "collector: constants, not a register of the caller", "r < hidden && !params.contains r", "!params.contains r"),
    (C, "collector: constants, not a parameter", "r < hidden && !params.contains r", "r < hidden"),
    (C, "collector: constants, a copy", "| .set _ (.reg q) => c.contains q\n      | _ => false", "| .set _ (.reg q) => true\n      | _ => false"),
    (C, "collector: constants, anything else", "| .set _ (.reg q) => c.contains q\n      | _ => false", "| .set _ (.reg q) => c.contains q\n      | _ => true"),
    (C, "collector: constants are claimed right", "constantsOk P params c && (List", "(List"),
    (C, "collector: asked for the lists", "if !shownOk (S.show l) f.params f.before.isFloat callers needs caught c then", "if false then"),
    (C, "collector: the places that the lists name", "if !Rooted (T.show l') regs then", 'if false then'),
    (G, "needed: what the exit reads", "HashSet.ofList (b.exit.uses ++ (if loose then b.all else b.next).flatMap fun t => needs[t]!.toList)", "HashSet.ofList ((if loose then b.all else b.next).flatMap fun t => needs[t]!.toList)"),
    (G, "needed: what the next blocks need", "HashSet.ofList (b.exit.uses ++ (if loose then b.all else b.next).flatMap fun t => needs[t]!.toList)", "HashSet.ofList b.exit.uses"),
    (G, "needed: what the block reads", "| none => l).insertMany op.uses", "| none => l)"),
    (G, "needed: what goes into a value", "(l.erase d).insertMany e.regs", "l.erase d"),
    (G, "needed: the address of a load", "!loose && e.reads.isEmpty && !l.contains d", "!loose && !l.contains d"),
    (G, "needed: what goes into a value for a block that catches", "&& !caught.contains d then l", "then l"),
    (S, "needed: not behind `map_at`", 'f == some "map_at" && pos.words 2', "false"),
    (S, "needed: behind any other function", 'f == some "map_at" && pos.words 2', "pos.words 2"),
    (S, "needed: behind `map_at` with other arguments", 'f == some "map_at" && pos.words 2', 'f == some "map_at"'),
    (S, "needed: a branch whose question the text answers", "some v => if c = .eq ∨ c = .ne then [if c.eval v 0 then t else e] else [t, e]", "some _ => [t, e]"),
    (S, "needed: a branch that asks something else", "some v => if c = .eq ∨ c = .ne then [if c.eval v 0 then t else e] else [t, e]", "some v => [if c.eval v 0 then t else e]"),
    (S, "needed: a number in a copy", "| .reg q => numberIn q ops", "| .reg _ => none"),
    (S, "needed: the message is not null", "if r = excLoc then some 1 else none", "none"),
    (S, "needed: a number is lost, by a call", "if op.dst? = some r then none else numberIn r ops", "numberIn r ops"),
    (S, "needed: a number is lost, by another value", "| .reg q => numberIn q ops | _ => none else", "| .reg q => numberIn q ops | _ => numberIn r ops else"),
    (S, "roots: the registers that calls keep", "regs.contains l && !T.killed.contains l | _", "l < 40 | _"),
    (S, "roots: words of the frame", "slotLoc 0 ≤ l && l < inLoc 0 &&", "slotLoc 0 ≤ l &&"),
    (S, "roots: words of the frame, no registers", "slotLoc 0 ≤ l && l < inLoc 0 &&", "l < inLoc 0 &&"),
    (S, "roots: not the words for arguments", "l < inLoc 0 && !T.killed.contains l", "l < inLoc 0"),
    (S, "roots: every call", "b.ops.all (fun | .call _ _ _ _ seen => seen.all fun l => word l || regs.contains l && !T.killed.contains l | _ => true) &&", ""),
    (S, "roots: where errors arrive only the frame", "(T.wanted[h]?.getD []).all fun l => word l ||", "(T.wanted[h]?.getD []).all fun l => word l || regs.contains l ||"),
    (S, "roots: what a try has kept, this one", "d == l && snapLoc 0 0 ≤ d", "snapLoc 0 0 ≤ d"),
    (S, "roots: what a try has kept, nothing else", "d == l && snapLoc 0 0 ≤ d && regs", "d == l && regs"),
    (S, "roots: what a try has kept, of these registers", "snapLoc 0 0 ≤ d && regs.contains r", "snapLoc 0 0 ≤ d"),
    (S, "frame: a try has room", "within (8 * t) (8 * tryWords) && tries.all", "tries.all"),
    (S, "frame: two tries share no word", "tries.all fun u => t == u || t + tryWords ≤ u || u + tryWords ≤ t", "true"),
    (S, "frame: a store by an index", "if i.b.isSome then tries.isEmpty", "if i.b.isSome then true"),
    (S, "frame: what a function gets", "i.args.all fun a => (at_[a]?).all fun k => free (8 * k) 8", "true"),
    (S, "frame: a store stays inside", "within (8 * k + i.imm) i.size && free", "free"),
    (S, "frame: a store beside a try", "within (8 * k + i.imm) i.size && free (8 * k + i.imm) i.size", "within (8 * k + i.imm) i.size"),
    (S, "frame: from the beginning", "0 ≤ k && k + n", "k + n"),
    (A, "reading ARM64: jumps lead to where an operation begins", "if !opened.contains t then", "if false then"),
    (A, "reading ARM64: the way out when the stack is full", "if overflow.isSome && !stackCall then", "if false then"),
    (A, "reading ARM64: nothing else goes that way", "ops := .call sym [] none { line, file } [] :: ops  -- only", "ops := ops  -- only"),
    (A, "reading ARM64: the size of the frame", 'if words > maxFrame then throw', 'if false then throw'),
    (A, "reading ARM64: words of 32 bits", 'if !c.all (· < 2 ^ 32) then throw', 'if false then throw'),
    (A, "reading ARM64: the stack is checked", 'then throw "no check of the stack"', 'then throw ""'),
    (A, "reading ARM64: calls lead to the beginning", "if r.kind = 0 ∧ r.add = 0 then", "if r.kind = 0 then"),
    (A, "reading ARM64: the page of the limit", "r.kind == 1 && r.add == 0", "r.kind == 1"),
    (A, "reading ARM64: the address of the limit", "r.kind == 3 && r.add == 0", "r.kind == 3"),
    (A, "reading ARM64: addresses in order", "if !increasing (f.rels.toList.map (·.at_)) || !f.rels", "if !f.rels"),
    (A, "reading ARM64: addresses where an instruction has one", "&& addressed c[r.at_]! r.kind &&", "&&"),
    (A, "reading ARM64: the frame has no name", "&& r.sym != frameSym", ""),
    (A, "reading: the table of lines is in order", "if increasing (f.lines.toList.map (·.1)) then", "if true then"),
    (A, "reading ARM64: room for the arguments", 'then throw "no room for the arguments of calls"', 'then throw ""'),
    (A, "reading ARM64: no address by the stack pointer and an index", "let base : Except String Term := if n < 29 then", "let base : Except String Term := if true then"),
    (A, "reading ARM64: x18 is not read", ".contains 18 then throw", ".contains 180 then throw"),
    (A, "reading ARM64: nothing behind the end", "blocks := close blocks cur ops .nowhere", "blocks := close blocks cur ops .trap"),
    (X, "reading x86-64: the way out when the stack is full", "if overflow.isSome && !stackCall then", "if false then"),
    (X, "reading x86-64: nothing else goes that way", "ops := .call sym [] none { line, file } [] :: ops  -- only", "ops := ops  -- only"),
    (X, "reading x86-64: the size of the frame", 'if words > maxFrame then throw', 'if false then throw'),
    (X, "reading x86-64: bytes of 8 bits", 'if !c.all (· < 256) then throw', 'if false then throw'),
    (X, "reading x86-64: the frame has no name", "if f.rels.any (·.sym == frameSym) then", "if false then"),
    (X, "reading x86-64: addresses where an instruction has one", "if read ≠ f.rels.size then", "if false then"),
    (X, "reading x86-64: a result of 8 bits", "if behind = next && s.site.dst.isSome &&", "if false && s.site.dst.isSome &&"),
    (X, "reading x86-64: nothing behind the end", "blocks := close blocks cur ops .nowhere", "blocks := close blocks cur ops .trap"),
    (I, "reading IR: the frame has no name", "if i.sym = frameSym then", "if false then"),
    (I, "reading IR: a register or a number", "if i.b.isSome && i.imm != 0 then", "if false then"),
    (I, "reading a dump: each function is whole", 'if !whole then throw s!"no end of {f.name}"\n      whole := false', "whole := false"),
    (I, "reading a dump: the last function is whole", 'if !whole then throw s!"no end of {f.name}"\n  return out', "return out"),
    (I, "reading IR: there are blocks", "if c.blocks.isEmpty then", "if false then"),
    (I, "reading IR: a value known to be a list from here on", "if i.hdr && marks then .op1 .known a else a", "a"),
    (I, "reading IR: jumps lead to blocks", "if !there then", "if false then"),
    (I, "reading IR: registers, the exit", "if last.uses.any (· ≥ hidden) then", "if false then"),
    (I, "reading IR: registers, the operations", "if (i.dst.toList ++ i.uses).any (· ≥ hidden) then", "if false then"),
    (C, "readings: kept registers are not written", "&& p.ops.all (fun o => o.dst?.all fun d => !kept.contains d) &&\n", "&&\n"),
    (W, "floats: the first operand of the comparison", "if a' = a ∧ b' = b then r &&&", "if b' = b then r &&&"),
    (W, "floats: the second operand of the comparison", "if a' = a ∧ b' = b then r &&&", "if a' = a then r &&&"),
    (W, "floats: a comparison that did not hold", "r &&& (if k then m else ~~~m)", "r &&& m"),
    (W, "floats: a comparison that held", "r &&& (if k then m else ~~~m)", "r &&& ~~~m"),
    (W, "floats: one with itself is equal or NaN", "if a = b then y.ways a b &&& 10 else if after", "if after"),
    (W, "floats: the operands the other way round", "then swapMask (y.ways b a) else", "then y.ways b a else"),
    (W, "floats: a question is answered by what is known", "y.rel p q &&& (if b then ~~~m else m) == 0", "true"),
    (W, "floats: answered yes", "(if b then ~~~m else m) == 0", "m == 0"),
    (W, "floats: answered no", "(if b then ~~~m else m) == 0", "~~~m == 0"),
    (W, "idiv: the question asked before", "| .op3 .divBad h l d => y.facts.contains (u, b) || ", "| .op3 .divBad h l d => "),
    (W, "idiv: only that it does not fail", "(!b && h == mkOp2", "(h == mkOp2"),
    (W, "idiv: the upper half is the sign", "!b && h == mkOp2 .sar l (.cst 63) && y", "!b && y"),
    (W, "idiv: the divisor is neither 0 nor -1", "(.cst 63) && y.facts.contains (small d, true))", "(.cst 63))"),
    (W, "division by 0 or -1 as a product", "if y.knows (small d) false then mkOp2 .mul a d else t", "mkOp2 .mul a d"),
    (W, "the smallest int: how the code asks for it", "mkOp2 .ovfSub n (.cst 1)", "mkOp2 .ovfSub n (.cst 2)"),
    (W, "rounding: too large for an int, it is whole", "if y.knows (isMin n) true then some a else if", "if true then some a else if"),
    (W, "rounding: small enough for an int", "if !y.knows (isMin n) false then none", "if false then none"),
    (W, "rounding: cut off on the right side", "else if y.rel w a &&& r.bit = 0 then", "else if true then"),
    (W, "rounding: cut off on the wrong side", "else if y.rel w a &&& ~~~r.bit = 0 then", "else if true then"),
    (W, "rounding: the sign of zero", "then some (mkOp2 .or sign w)", "then some w"),
    (W, "rounding down", "y.round .gt .fsub a", "y.round .lt .fsub a"),
    (W, "rounding up", "y.round .lt .fadd a", "y.round .gt .fadd a"),
    (W, "the smaller of two floats: not equal", "if m &&& 10 = 0 then mk3 .sel (mkRel 1 a b) a b", "if m &&& 8 = 0 then mk3 .sel (mkRel 1 a b) a b"),
    (W, "the smaller of two floats: none is NaN", "if m &&& 10 = 0 then mk3 .sel (mkRel 1 a b) a b", "if m &&& 2 = 0 then mk3 .sel (mkRel 1 a b) a b"),
    (W, "the smaller of two floats as `or`: none is NaN", "if m &&& 13 = 0 then mkOp2 .or a b", "if m &&& 5 = 0 then mkOp2 .or a b"),
    (W, "the smaller of two floats as `or`: they are equal", "if m &&& 13 = 0 then mkOp2 .or a b", "if m &&& 8 = 0 then mkOp2 .or a b"),
    (W, "the smaller of two floats as a sum: one is NaN", "mkOp2 .or a b else if m &&& 7 = 0 then", "mkOp2 .or a b else if true then"),
    (W, "the larger of two floats: not equal", "if m &&& 10 = 0 then mk3 .sel (mkRel 4 a b) a b", "if m &&& 8 = 0 then mk3 .sel (mkRel 4 a b) a b"),
    (W, "the larger of two floats: none is NaN", "if m &&& 10 = 0 then mk3 .sel (mkRel 4 a b) a b", "if m &&& 2 = 0 then mk3 .sel (mkRel 4 a b) a b"),
    (W, "the larger of two floats as `and`: none is NaN", "if m &&& 13 = 0 then mkOp2 .and a b", "if m &&& 5 = 0 then mkOp2 .and a b"),
    (W, "the larger of two floats as `and`: they are equal", "if m &&& 13 = 0 then mkOp2 .and a b", "if m &&& 8 = 0 then mkOp2 .and a b"),
    (W, "the larger of two floats as a sum: one is NaN", "mkOp2 .and a b else if m &&& 7 = 0 then", "mkOp2 .and a b else if true then"),
    (W, "float to int: it fits", "if y.knows (isMin n) false then n", "if true then n"),
    (W, "float to int: it does not fit", "if !y.knows (isMin n) true then t\n", "if false then t\n"),
    (W, "float to int, 0: it is NaN", "if m &&& 7 = 0 then .cst 0", "if true then .cst 0"),
    (W, "float to int, the largest: it is not NaN", "if m &&& 11 = 0 then .op1 .not n", "if m &&& 3 = 0 then .op1 .not n"),
    (W, "float to int, the largest: it is above 0", "if m &&& 11 = 0 then .op1 .not n", "if m &&& 8 = 0 then .op1 .not n"),
    (W, "float to int, the smallest: it is not NaN", "if m &&& 12 = 0 then n", "if m &&& 4 = 0 then n"),
    (W, "float to int, the smallest: it is not above 0", "if m &&& 12 = 0 then n", "if m &&& 8 = 0 then n"),
    (W, "branch of the target alone: what it tells, yes", "{ y with facts := (u, b) :: y.facts } c [] (.jmp t)", "{ y with facts := (u, !b) :: y.facts } c [] (.jmp t)"),
    (W, "branch of the target alone: the source waits", "else if w.stay (c.i, c.p) then split ()", "else if false then split ()"),
    (K, "x86-64: optimize is checked", "checkCode f (← checkTidy f (← checkOpt f xKept))", "checkCode f (← checkTidy f {})"),
    (K, "x86-64: x86_tidy is checked", "checkCode f (← checkTidy f (← checkOpt f xKept))", "checkCode f (← checkOpt f xKept)"),
    (K, "x86-64: the code is checked", "checkCode f (← checkTidy f (← checkOpt f xKept))", "discard (checkTidy f (← checkOpt f xKept))"),
    (K, "x86-64: the frame", 'if !framesOk f then throw "a write beside the words of the frame"', 'if false then throw ""'),
    (C, "the two readings go together", "if !bridge (P.show l) (S.show l) (kept.map keptReg) then", "if false then"),
]
# Without these the theorem would still be true, but its proof takes the simpler way and uses them; no program shows them. Start: the registers
# of the source can be given the values that the claims compute. Error: the block that catches is always a cut point, which forgets the same.
# Collector: `listsOf` names all that is needed, and the proof does not trust it. Readings: `Code.prog` lets no instruction write such a register.
PROOF = {"start: values do not depend on each other", "start: one value for each register", "error: what was read before may be gone",
         "collector: asked for the lists", "the two readings go together"}


def main():
    a, jobs, words = sys.argv[1:], 2, []
    while a:
        x = a.pop(0)
        if x == "--jobs" and a: jobs = int(a.pop(0))
        elif x.startswith("-"): sys.exit(__doc__)
        else: words.append(x)
    tmp = tempfile.mkdtemp(prefix="rules-")
    places = queue.Queue()
    for k in range(jobs):
        d = os.path.join(tmp, str(k))
        shutil.copytree(proofs, d, symlinks=True)
        places.put(d)

    def one(rule):
        f, what, old, new = rule
        d = places.get()
        path = os.path.join(d, f)
        text = open(path).read()
        try:
            if text.count(old) != 1: return what, f"the rule is not in {f} any more (found {text.count(old)} times): this list must follow", True
            open(path, "w").write(text.replace(old, new))
            r = subprocess.run([lake, "build", "Zepto.CasesX86", "Zepto.Example"], cwd=d, capture_output=True, text=True)
            lines = re.findall(r"error: \S*?((?:Cases|CasesX86|Example)\.lean:\d+)", r.stdout)
            lines = sorted(set(lines), key=lambda l: (l.split(":")[0], int(l.split(":")[1])))
            if lines: return what, "shown by " + ", ".join(lines[:6]) + (" ..." if len(lines) > 6 else ""), False
            if r.returncode == 0 and what in PROOF: return what, "only the proof needs it", False
            return what, "NOTHING NOTICES" if r.returncode == 0 else "does not build: " + r.stdout[-400:], True
        finally:
            open(path, "w").write(text)
            places.put(d)

    bad = 0
    rules = [r for r in RULES if not words or any(w in r[1] for w in words)]
    with concurrent.futures.ThreadPoolExecutor(jobs) as ex:
        for what, how, wrong in ex.map(one, rules):
            print(f"{what}: {how}", flush=True); bad += wrong
    shutil.rmtree(tmp)
    print(f"{len(rules)} rules, {bad} that nothing shows, {len([r for r in rules if r[1] in PROOF])} only for the proof")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
