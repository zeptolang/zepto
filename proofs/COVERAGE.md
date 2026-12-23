# What is checked, what is assumed

`tests/laws.py` fails when a function that this page names is no longer in the file it names. `laws.zepto` runs on both processors (x86-64 by Rosetta, `laws86`).

## Every rewriting of the compiler

"Checked" means: each time it is used in a function that goes through `zcheck`, for all values of all registers (proven, `checkFn_sound`,
`checkX86_sound`). A number inside an instruction is a concrete number there, so `irgen.py --numbers` goes through all numbers at which a
generator changes its choice: -4100..4100 and 17-bit constants completely, 2^k - 2 .. 2^k + 2 for every k, all patterns of 16-bit pieces.

| Rewriting | Where | Which test makes it happen |
|---|---|---|
| second load of a length or data pointer becomes a copy; second index check goes | `opt.zepto` `local_cse` | programs, `wild` |
| loads of headers move out of a loop without calls | `opt.zepto` `hoist` | programs, `wild` (loops in loops, a call before `dead`, a second way in) |
| copies are followed to their source, small constants become operands | `opt.zepto` `simplify` | programs, `wild`, `numbers` |
| a comparison and the branch behind it become one | `opt.zepto` `simplify` | programs, `wild` |
| what nobody reads goes | `opt.zepto` `simplify` | programs, `wild` |
| `m[k] = m.get(k, d) op x`, `m[k] += x`: one search; what stood behind is not copied if it is only a jump | `opt.zepto` `find_map_pair`, `fuse_map_updates`, `pure_jmp_target` | programs, `wild` (keys that are the same or not, floats, closures between) |
| registers, places in the frame, saved registers | `regalloc.zepto` | programs, `wild` (up to 25 values at a time, tries, blocks in any order), `table` (4,300 values) |
| constants from 16-bit pieces (`movz`, `movn`, `movk`) | `arm64.zepto` `mov_imm` | `numbers` |
| operand of 12 bits, or two instructions, or a register; `add` for `sub` of the negative | `arm64.zepto` `add_imm`, `cmp`, `add`..`subv` | `numbers` |
| offsets of loads and stores, near and far | `arm64.zepto` `mem` | `numbers`, `table` |
| overflow of a product: `mul`, `smulh`, `cmp .. asr #63` | `arm64.zepto` `mulv` | `table`, `numbers`; the rule itself: `ovf_mul` for all values |
| overflow of sum and difference by the flag V; index check unsigned | `arm64.zepto` `addv`, `subv`, `negv`, `bound` | the same; `flag_add_ovf`, `flag_sub_ovf`, `flag_sub_cmp` |
| `cbz`, `cbnz`; the opposite condition when the target is next; floats never the opposite | `arm64.zepto` `br`, `branch`, `fbr` | the same; `flag_flt` |
| shifts by a number (`ubfm`, `sbfm`), by a register (its low 6 bits) | `arm64.zepto` | `table`: all 64 |
| arguments and parameters in registers and on the stack, moved all at once (`a64_moves`); one call of `overflow` per line and file | `arm64.zepto` `compile_arm64`, `call` | programs, `wild` (up to 24 arguments, two files) |
| `l // c`, `l % c` for powers of two become one instruction | `tidy.zepto` `tidy_powers` | programs, `programs86`, `numbers86`; `mkFloor_eval` for all values |
| x86-64: division by a constant becomes a multiplication | `amd64.zepto` `x86_magic`, `x86_div` | `numbers86`; `magic_ok`: right for every dividend, for every pair (m, s) that passes the test in `magic?` |
| copies, jumps, joined blocks, turned loops | `tidy.zepto` `tidy_copies`, `tidy_blocks`, `tidy_loops` | programs, `wild`, `programs86` |
| `if a and b`: who knows the answer jumps on; the comparison becomes the branch | `tidy.zepto` `tidy_tests`, `join_test` | programs, `wild`, `programs86` |
| what was computed or loaded before, also in a block that leads there alone | `tidy.zepto` `tidy_values` | programs, `wild`, `programs86` |
| in loops `while i < n`: who reads a copy of i reads i; headers and up to three constants are loaded before the loop | `tidy.zepto` `tidy_rounds` | programs, `programs86`, planted 77-81 |
| ARM64: no frame, or one made behind an early exit; an error makes a record first | `arm64.zepto` `early`, `write_block` | programs, `wild`; `Example.lean` (`soon`, `leaf`), `CasesX86.lean` (`lateFrame`) |
| x86-64: two addresses, `lea`, moves all at once, short and long jumps | `amd64.zepto` `x86_two`, `x86_sum`, `x86_moves`, `x86_finish` | `programs86`, `numbers86` |
| x86-64: `floor`, `ceil`, `min`, `max`, float to int, sign, on several ways each | `amd64.zepto` `x86_round`, `x86_minmax`, `x86_to_int`, `x86_sign` | `numbers86`, `programs86` |
| x86-64: `fma` becomes a call | `amd64.zepto` `x86_lower` | `numbers86` |

## Every assumption

`file:name` is the place in our code. The laws are the fields of `Env` in `Zepto/Term.lean`: the theorems hold in every world that fulfils them.

| Assumption | Why it holds | What fails when it no longer does |
|---|---|---|
| a store of generated code changes no length and no data pointer, and nothing that can be read becomes unreadable (`hdr_store`, `read_store`) | generated code stores to elements, new objects, boxes, globals, its frame: `gen.zepto:store`, `gen.zepto:elem_store`, `data.zepto:expr_data`; objects do not overlap. The head of a list that lies in a list is written twice (`flat.zepto:flat_store`, and where a list is taken out): nobody reads it any more | `laws.py` counts the places that write, and who calls them, for each file; `laws.zepto` `changes`, `cleared`: each method that changes a list, in a loop, with and without `optimize` |
| wherever a run comes, a register through which a marked load may follow in the text holds a list, a string or a map already (`HeadersOk`; the hypothesis about each run) | `gen.zepto:hdr` marks only loads through such registers, `gen.zepto:unbox` marks the value of an optional from the question on; the tests before a fast loop do the same: `loops.zepto:put_len` and `loops.zepto:put_data` load only through what the loop itself loads through, `loops.zepto:put_place` marks a global or an optional behind its test | `laws.py` counts who asks for a marked load, in each file; `laws.zepto` `stores` changes fields, elements, boxes and globals in loops without a call; `laws.py` puts a load at the first place where the assumption speaks of a header, 6,600 places in `check.sh`: a program that does something else, or ends there, shows it. Without the marks of `unbox` it does (tried each time) |
| the program itself reads and writes only what is there (not `.fault`; the hypothesis about each run) | every list is an object, `!= none` is asked first, indexes are checked: the front end. **`compiler/ir/loops.zepto` leaves checks out** where tests before the loop have shown that they hold; it works on the IR before `optimize`, so no theorem speaks of it, and a mistake there is a read or write outside of a list | for the front end nothing here; the language tests. For fast loops `laws.py`: each program does the same as without them (`ZEPTO_LOOPS=0`) and as with copies that look whether the checks left out would have held (`ZEPTO_LOOPS=check`); `loops.zepto` in `tests/` goes one too far on either side and changes what the tests have read. Ten mistakes planted in `compiler/ir/loops.zepto` were found so on 22 Dec 2026, none by comparing with and without `optimize` alone. If the program does, the theorem says nothing; that the machine code reads no more than the program is proven |
| a call of a map function gets a map and a key of its kind (`canRead` of `.key`; the hypothesis about each run), words where it is no float (`Site.words`) | the front end; the laws of the maps speak only of such calls | nothing here for the front end; a call with other kinds of arguments is no search for `zcheck` |
| `map_find` gives null or the address of a value, and changes nothing that a program can see (`find_slot`, `find_call`) | `map.c:map_find`; the search writes nothing (`map.c:scan`, `map.c:search_slot`), only the hash of a NaN counts up `map.c:nans`, which decides where a key lies and no program sees | `laws.zepto`: with and without `optimize`, for five kinds of keys, also after some were taken out |
| `map_getOr`, `map_at`, `map_set` mean the slot that `map_find` gives (`getOr_hit`, `getOr_miss`, `at_hit`, `at_miss`, `set_hit`) | the same search in all: `map.c:map_getOr`, `map.c:map_at`, `map.c:map_set`, `map.c:map_at_fail` | the same |
| `overflow`, `badIndex`, `rt_stack_overflow` do not return (`noret_call`) | `core.c:overflow`, `core.c:badIndex`, `core.c:rt_stack_overflow` | `laws.py`: they are `_Noreturn` where they are defined |
| whether a caller takes the result of a call changes nothing else (`call_drop`) | a function cannot see it | - (it is so by the calling convention) |
| the message of an error is not null (`thrown_ne`) | `core.c:fail` gets a `Str *` that it reads | every test with `catch` |
| no program sees the bits of a NaN: `a + b` is `b + a` (`fadd_comm`, `fmul_comm`) | a NaN is printed `nan`, equals nothing, is a new key in a map each time (`map.c:K_FLOAT`) | `laws.zepto` `nans` |
| `fma` of the runtime for x86-64 only computes, and gives what the instruction of ARM64 gives (`fma_call`) | `amd64.zepto:x86_lower` calls it | `meaning86` compares the values |
| results of runtime functions fill the whole register | the compiler names no function whose result in C is a `bool`, `int` or `char`; on x86-64 the dump lists those with 8 bits (`low8`, from the runtime's object), and the reader refuses a result of one that is taken without the `movzx` | `laws.py`: all such functions in the text of `native/rt` against all names in the text of the compiler, and against the list |
| `rt_try_enter` and `rt_unwind` keep x19-x28, d8-d15, sp, x29, x30 (x86-64: rbx, rbp, rsp, r12-r15) | `sys_arm64.h:rt_try_enter`, `sys_x86.h:rt_try_enter` | every test with `catch`; `laws.py` holds the size of the frame against it |
| other functions keep the registers that the calling convention says; the rest hold anything after a call or an error (`E.junk`) | the C compiler; for our own functions it is proven (`Runs`: the registers `kept`) | - (right code never reads them; the mistakes 14, 18, 24 in `tests/planted/` do, and are refused) |
| an error comes only out of a call or a failed check | a signal ends the program, or the request that a server works on (`core.c:overflow_signal` goes to `rt_route_frame`), and never goes on in a `catch` | - |
| the stack suffices | the check at the start calls `rt_stack_overflow`; it is read and left out | a function that calls or has a large frame and no such check, or one that leads elsewhere, is refused, and so is a frame of more than 512 KB, which the check could miss; language tests for deep recursion |
| no pointer of a program leads to the places of registers in the frame, or to what a try keeps there | `frame` gives addresses only of words that the front end asked for (`gen.zepto:frame_words`) | `framesOk` for direct writes, for tries that overlap, for calls that get such an address; nothing for how far a runtime function writes from there |
| the collector looks at every word of the frame (those for arguments belong to the function that is called) and at x19-x28 (rbx, r12-r15), and keeps an object if an address inside of it stands there | `gc.c:rt_gc_from` reads both, word for word, and moves nothing | the language tests in which the collector runs. That everything the program still needs stands there at every call is proven (`Shown`, `Rooted`, `needs_all`) |
| a function of the runtime keeps what it was given where the collector looks, as long as it uses it | the C code holds plain pointers in registers or on the stack, and the collector reads both (`gc.c:rt_gc_from`); that the C compiler does not keep only a pointer beside the object is assumed, as every collector of this kind does | nothing here; the language tests in which the collector runs |
| the collector does not run in `map_find`, `map_getOr`, `fma`, `rt_try_enter`, nor in `map_at` and `map_set` that find their key | none of them asks for memory then: `map.c:map_find`, `map.c:map_getOr`, `map.c:map_at`, `map.c:map_set` | nothing here; no environment could show a wrong list at these calls (at `map_getOr`, `map_set` and `rt_try_enter` `zcheck` compares them all the same) |
| the IR before `optimize` keeps no address in a register of floats, and none only in another form (`Shown`) | the front end gives a float register only to floats, and computes no addresses but those of elements and fields | nothing here; the language tests in which the collector runs. That neither `optimize`, `tidy` nor the generator does it is proven |
| nobody else changes the memory between two calls | one thread for each program; the planned use of several cores must keep it so for what generated code reads without a call | - (`cores/` is about it) |

## Results of the processor that no test compares

`meaning` and `meaning86` run code that the generators wrote, so they see only what this code looks at. What Lean says about the rest is either left
open or taken from the manual:

* **Left open**, so that code that relied on it would be refused: the remainder that IDIV leaves in rdx; PF behind a sum, a difference and a product, ZF and SF
  behind a product; all flags behind shifts, AND, OR, XOR; the upper bits of a result of 8 bits.
* **From the manual, not compared:** CF, ZF and SF behind an addition; OF and SF behind UCOMISD (both 0): the generators ask only for the others. MINSD and MAXSD of equal numbers (0.0 and -0.0) and of NaN: the second operand. `x86_minmax` asks before, and never comes there with one.

## Right, and refused all the same

None of the functions that we have (see below) is refused. These would be, and nothing is wrong with them. Of 3,268 functions of a random generator that
writes `if true { break }` and lengths that nobody reads, 27 were refused on 22 Dec 2026: 4 for the first of these reasons, 23 for the second.

* **Reading for nothing over a call.** `f(); let n = len(xs)`, and neither n nor xs is used again: `optimize` drops the length that nobody reads, so the
  machine code no longer keeps xs during `f()`; but the program names it, as it still reads there. The same with `m.get(k, d)` whose value nobody
  uses. To allow it, the claim would have to say less about what the collector finds.
* **A length read earlier than a branch to which the text knows the answer** (`if 0 != 0 { len(xs) }`, or what stands behind `if true { break }` in a loop): there the program does not need the list, so the
  collector may have freed it.
* **A list read only behind a condition that was asked before**, with a call in the loop (`if b { if b or ys[i] > 1 { f() } }`, and nothing else reads ys): `tidy` knows the
  answer, so the machine code never reads ys and does not keep it during the call; the program still names it (1 of 7,583 random functions).
* **A `try` that nothing can leave**, not even an error: an endless loop without a call and without a checked operation (`try { while true { x = x ^ 1 } } catch e { ... }`).
  No way leads to the block that catches, so there is nothing to claim about it (1 of 8,504 functions of random modules).
* **A check that was known before a fused map update and is asked for again behind it**: `optimize` may drop it, the checker has forgotten it. The front end reads
  the length anew there.

## Bugs found

* **None that a program in Zepto shows**, up to 22 Dec 2026. Once, by hand, 194,000 functions went through `zcheck`, about half for each processor: tests, examples,
  the compiler, 26 services and 12 programs of a benchmark, 1,102 programs written by models, 1,500 random programs, the modules of `irgen.py`. `check.sh`
  looks at 23,600 of them.
* **One in `regalloc.zepto:allocate` that the front end could not reach, as far as we know; repaired on 22 Dec 2026**: a value that lives into a block that begins with a
  call, and that is defined further down in the text, got a register that the call destroys (`tests/planted/43-value-from-below.ir`: 0 instead of 42 on both processors).
  `gen.zepto` writes the blocks in the order of the text, and in none of these functions it happened; `zcheck` refused it. `irgen.py` writes such blocks since.
