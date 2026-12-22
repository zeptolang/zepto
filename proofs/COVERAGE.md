# What is checked, what is assumed

Line numbers are those of the day of writing (22 Dec 2026); the names are what counts.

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
| jump to a jump | `opt.zepto` `pure_jmp_target` | programs, `wild` |
| `m[k] = m.get(k, d) op x`, `m[k] += x`: one search | `opt.zepto` `find_map_pair`, `fuse_map_updates` | programs, `wild` (keys that are the same or not, floats, closures between) |
| registers, places in the frame, saved registers | `regalloc.zepto` | programs, `wild` (up to 25 values at a time, tries, blocks in any order), `table` (4,300 values) |
| constants from 16-bit pieces (`movz`, `movn`, `movk`) | `arm64.zepto` `mov_imm` | `numbers` |
| operand of 12 bits, or two instructions, or a register; `add` for `sub` of the negative | `arm64.zepto` `add_imm`, `cmp`, `add`..`subv` | `numbers` |
| offsets of loads and stores, near and far | `arm64.zepto` `mem` | `numbers`, `table` |
| overflow of a product: `mul`, `smulh`, `cmp .. asr #63` | `arm64.zepto` `mulv` | `table`, `numbers`; the rule itself: `ovf_mul` for all values |
| overflow of sum and difference by the flag V; index check unsigned | `arm64.zepto` `addv`, `subv`, `negv`, `bound` | the same; `flag_add_ovf`, `flag_sub_ovf`, `flag_sub_cmp` |
| `cbz`, `cbnz`; the opposite condition when the target is next; floats never the opposite | `arm64.zepto` `br`, `branch`, `fbr` | the same; `flag_flt` |
| shifts by a number (`ubfm`, `sbfm`), by a register (its low 6 bits) | `arm64.zepto` | `table`: all 64 |
| arguments and parameters in registers and on the stack; one call of `overflow` per line and file | `arm64.zepto` `compile_arm64`, `call` | programs, `wild` (up to 24 arguments, two files) |
| x86-64: `l // c`, `l % c` for powers of two become one instruction | `tidy.zepto` `x86_powers` | `programs86`, `numbers86`; `mkFloor_eval` for all values |
| x86-64: division by a constant becomes a multiplication | `amd64.zepto` `x86_magic`, `x86_div` | `numbers86`; `magic_ok`: right for every dividend, for every pair (m, s) that passes the test in `magic?` |
| x86-64: copies, jumps, joined blocks, turned loops | `tidy.zepto` `x86_copies`, `x86_blocks`, `x86_loops` | `programs86` |
| x86-64: two addresses, `lea`, moves all at once, short and long jumps | `amd64.zepto` `x86_two`, `x86_sum`, `x86_moves`, `x86_finish` | `programs86`, `numbers86` |
| x86-64: `floor`, `ceil`, `min`, `max`, float to int, sign, on several ways each | `amd64.zepto` `x86_round`, `x86_minmax`, `x86_to_int`, `x86_sign` | `numbers86`, `programs86` |
| x86-64: `fma` becomes a call | `amd64.zepto` `x86_lower` | `programs86` |

## Every assumption

| Assumption | Why it holds | What fails when it no longer does |
|---|---|---|
| a store of generated code changes no length and no data pointer (`hdr_store`) | generated code stores to elements, new objects, boxes, globals, its frame: `gen.zepto` `store`, `elem_store`, `data.zepto:117`; objects do not overlap | `laws.py` counts the places that write; `laws.zepto` `headers` |
| a load marked `hdr` reads such a word (`HeadersOk`) | `gen.zepto` `hdr` is the only place that marks loads | `laws.py`; `basesOk` |
| `map_find` changes nothing that a program can see (`find_call`) | `map.c:523`; it writes `m->last`, a hint that every reader compares with the key again (`map.c:930`, `945`, `960`) | `laws.zepto`: with and without `optimize`, for five kinds of keys |
| `map_getOr`, `map_at`, `map_set` mean the slot that `map_find` gives (`getOr_hit`, `getOr_miss`, `at_hit`, `at_miss`, `set_hit`) | `map.c:523`, `600`, `718`, `941`: the same search in all four | the same |
| `overflow` and `badIndex` do not return (`noret_call`) | `_Noreturn`, `core.c:511`, `513` | `laws.py` |
| the message of an error is not null (`thrown_ne`) | `fail` gets a `Str *` that it reads (`core.c`) | every test with `catch` |
| no program sees the bits of a NaN: `a + b` is `b + a` (`fadd_comm`, `fmul_comm`) | a NaN is printed `nan`, equals nothing, is a new key in a map each time (`map.c:112`, `647`) | `laws.zepto` `nans` |
| `fma` of the runtime only computes (`fma_call`) | the C library or `fma` of the runtime | `meaning` (value on ARM64) |
| results of runtime functions fill the whole register | no function that generated code calls gives a `bool`, `int` or `char` in C on ARM64; on x86-64 the dump lists those that do (`low8`) | `laws.py` |
| `rt_try_enter` and `rt_unwind` keep x19-x28, d8-d15, sp, x29, x30 | `sys_arm64.h` `CPU_TRY_ASM`; x86-64: `sys_x86.h` | every test with `catch`; `laws.py` holds the size of the frame against it |
| functions of the runtime keep the registers that the calling convention says; the others hold anything after a call or an error (`E.junk`) | the C compiler | - (`meaning` cannot see it: right code never reads them; the mistakes 14, 18, 24 in `tests/planted/` do read them) |
| an error comes only out of a call or a failed check | the runtime ends a program on a signal, it does not go on in a `catch` | - |
| the stack suffices | the check at the start calls `rt_stack_overflow`, which does not return; it is read and left out | a function that calls or has a large frame and no such check, or one that leads elsewhere, is refused (`armProg`, `x86Prog`); language tests for deep recursion |
| no pointer of a program leads to the places of registers in the frame | `frame` gives addresses only of words that the front end asked for | `framesOk` for direct writes and tries; nothing for the runtime functions that get such an address |
| no load through null | every list is an object; `!= none` is asked first | `basesOk` for what `optimize` moves; nothing else |

## Bugs found

In the optimizer, the register allocator and the generators: see `wt/handoff/lean.md` for the list and the dates.
