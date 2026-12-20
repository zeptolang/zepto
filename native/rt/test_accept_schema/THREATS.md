# Independent Acceptance Threat List for `schema.c` / `schema_types.c`

Written before inspecting any files under `native/rt/test_table/`.

## 1. Silent Data Loss and Corruption
- **Unaccounted deletions / renames**: Dropped tables or columns with live rows must be refused unless explicitly `drop`ped, `was`-renamed, or read via `old` by a pending migrate.
- **Conflicting `was` targets**: `table A was B` when both `A` and `B` have rows; `a: T was b` when stored rows have both `a` and `b`; name reuse (`old: int? was n, n: str = ""`) both before and after the migration has run.
- **Inexact `int -> float` widening**: Whole numbers not exactly representable in IEEE-754 float64 (`±(2^53 + 1)`, `INT64_MAX`, `INT64_MIN` per Go's `9.2e18` bound) must be refused when widening `int -> float`, at top level and nested inside `T?`, `T??` (audit suspect: `schema_types.c:144` uses `if` instead of `while` for `?`!), `[T]`, `{T}`, `{K: V}`, tuples, structs, named/unnamed enum variants, and cyclic types. Also check depth > 100 boundary.
- **Map key widening**: `{K1: V} -> {K2: V}` must reject non-equivalent keys (e.g. `int -> float` or struct gaining a field) so distinct keys cannot collide.
- **Zepto 0.1 files (headerless)**:
  - Missing columns in a subset of rows (`have < rows`) without default or migrate assignment.
  - Type inference and unification (`int`+`float` -> `float`, `int`+`big` -> `big`, `null` -> `T?`, `[]` -> `[Json]`, heterogeneous -> `Json`, `fits` with floats like `2.0`, deep nesting, extra fields in structs, missing required struct fields).
  - Duplicate JSON keys in the same row object (last key wins).
  - Out-of-order, negative, zero, sparse, far-apart, and `INT64_MAX`/`INT64_MIN` row IDs (`Places` dense/sparse transitions and `sparse_rebuild`).
  - Deleted-only 0.1 files (`[["T", 5]]`) preserving `max` ID without spurious data-loss refusals.
- **ID monotonicity (`last`)**: Deleted rows and empty/renamed tables must preserve `max` ID so IDs are never reused.
- **Damaged / truncated files**: Truncated final line without `\n` ignored; malformed JSON, unknown table in format 2, second header, or row failing `json_conv` refused cleanly without modifying `tables.jsonl`.

## 2. Cross-Build Interoperability (C <-> Go 0.2.5)
- **Audit suspect — `Json` column header mismatch**: `journal.c:327` omits `"Json": "json"` from `"types"` in the format-2 header (`if (!d || d->kind == 'j') return;`), whereas Go 0.2.5 (`runtime/schema.go:997`) writes `"types": {"Json": "json"}` and its `carries()` returns `false` when `ea.def("Json") == nil` and `eb.def("Json") != nil`. Verify whether Go 0.2.5 refuses to open C-written files containing a `Json` column, whether C rewrites Go-written files on every start, and whether `st_spell("Json", ...)` mismatches Go's `"Json = json"`.
- **Bidirectional file exchange**: Format 0.1 and format 2 files written by C opened by Go 0.2.5 and vice versa, before and after every kind of schema change (all Zepto types, `unique`, composite `unique`, refs/cascade, migrated lists, preliminary unnamed migrated hashes).
- **Byte-for-byte message parity**: Every refusal message, edited-migrate warning, `no longer unique` note, `kept as` line, and error path/line format compared byte-for-byte against Go 0.2.5 (including JSON-escaped migrate names, singular/plural counts, `with_default` suggestions, `st_spell` definitions).

## 3. Migrate Execution Hazards & Rollback Safety
- **Mid-migrate failures**: Explicit `fail()`, `fail(status, msg)`, division by zero, OOB index, `none!`, bad `old` JSON or rule failure on `old` struct — must refuse with exit 1, leave `tables.jsonl` byte-for-byte untouched, and leave no `.before-*` backup.
- **Stack overflow / deep recursion / infinite loops**: Stack overflow inside a migrate (including inside `try`) must refuse cleanly without touching `tables.jsonl`; infinite loops killed externally leave `tables.jsonl` untouched.
- **Post-migrate validation**:
  - Single-column `unique` and composite `unique(a, b)` checked after each migrate and at final `data_check`.
  - Column rules and dangling references (both `Ref.id` and `Ref.id?`) checked at `data_check`; temporary violations fixed by a later migrate succeed.
  - Non-UTF-8 strings or `NaN`/`Inf` floats written by a migrate must fail during `journal_rewrite` before renaming over `tables.jsonl`.
- **Migrate ordering, scoping, and edit detection**:
  - Source order; per-row in ascending ID order; rows added by earlier migrates are not visited by subsequent per-row migrates; rows deleted by earlier migrates are skipped.
  - `once` migrates do not run on empty databases (0 live rows), do run if dropped tables had rows, and record as migrated either way.
  - Edited-migrate refusal vs warning: `stays()` with plain types, structs/enums, tuples, reused column names; `Table.*`, `+NewTable`, shadowed by pending migrate.
  - Check `schema.c:530` (`!any_reads(mine, to->was)`): audit suspect for an undocumented divergence from Go 0.2.5 when a renamed column changes type and a migrate reads `old.<was>` without assigning `row.<new>`.

## 4. Crash, Kill, and I/O Failure Safety
- **SIGKILL at every rewrite phase**: Kill at `planned`, `migrating`, `half-written`, `written`, `kept`, `renamed`, plus random-delay kills during large rewrites and `.before-*` copies. Every crash must leave the directory recoverable on restart with zero data loss, complete (never torn) `tables.jsonl` and `.before-*`, and automatic cleanup of `.new`/`.keep`.
- **I/O and filesystem errors**: `ENOSPC` / `RLIMIT_FSIZE` (`EFBIG`, `SIGXFSZ` ignored), read-only directory (`EACCES`), failed `fsync` (`EIO`), failed `rename`, short reads/writes, `EINTR` — original `tables.jsonl` must remain intact.
- **`.before-*` backup edge cases**:
  - Exact `PIECE` (65536) and `PIECE + 1` file sizes in `same_content`.
  - Same-second collisions (`-2`, `-3`, ...), existing directory or dangling symlink or chmod-000 file matching `tables.jsonl.before-*`.
  - Relative paths (`""`, `"."`, `"sub/dir"`), paths with spaces/Unicode, very long paths.
  - Note: directory `fsync` is performed only after final `rename(.new, path)`, not between `rename(.keep, .before-*)` and `rename(.new, path)` (same in Go).

## 5. Memory Safety, Scale, Re-entrancy, and Runtime Hygiene
- **Sanitizers & GC**: Clang ASan + UBSan on macOS, GCC + ASan/UBSan on Linux, `gc.c` real collector stress, arena mode (`rt_arena_on = true`) enabled before `data_open`, freestanding `build.sh` check (zero relocations, zero undefined symbols).
- **Scale**: 1,000,000 rows migrated/rewritten — measure wall time, peak RSS, verify row/ID/backup integrity; watch memory overhead of `Places` and extra full-file scan in `journal.c:748`.
- **Deep nesting**: Deeply nested JSON (up to 9,990+ levels) in 0.1 files hitting `st_infer` / `st_known` / `st_text` / `read_type` / `st_carries` (no depth guard in `st_infer`!).
- **Audit suspect — re-entrancy / global state corruption on unwound `fail()`**: If `data_open()` unwinds into an outer `try` on a non-`JSON:` failure (`st_empty` failure, default fn failure, `read_at`/`copy_file`/`rename` error), `f->to->row` stays replaced with `row_filling` (`fill_next`), `filling.types` is stale, `tables_migrating` stays `true`, `rt_fail_hook` stays set to `refuse_row`, `rt_arena_on` is not restored, and fds leak.
