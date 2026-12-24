# Changes after the freeze

Frozen: the first commit of this folder. No change was made only because Zepto answers so: either the sentence of SPEC.md allows both readings, or the interpreter was wrong.

## A. SPEC.md is unclear, switched to the other possible reading
The numbers are those of `UNCLEAR.md`, where both readings stand: 1, 2, 3, 4, 5, 8, 10, 12, 15, 17, 20, 24, 26, 30, 39, 42, 48, 51, 52, 53. Smaller ones: `{}` is accepted where a set is wanted; `base64_decode(url=true)` accepts padding too; a list that changes while `sort` calculates its keys is an error.

## B. Forms that SPEC.md does not mention, accepted so that programs can be compared at all
These hide a gap of SPEC.md, not a fault: `a if c else b`, `sum(x for ...)`, `//` comments, `else if`, `catch {` without a name, `p.0`, adjacent strings, bare blocks, a map after `=>`, unnamed parts of variants `Num(int)` (JSON `{"X": [1]}`), defaults in variants, alternatives that bind the same names, `let a, b =` at top level, methods without `self`, `map filter heapify capitalize log2 log10 asin acos atan`, `union update clear issubset` of sets, `split(maxsplit=)`, `Html + Html`, functions printed as `<function>`, `;` between fields, rules on `big`, sets and maps, `\Q..\E` in patterns.

## C. Faults of the interpreter
- `assert [` was read as an index.
- `f"{1e16:#}"` was wrong; `ord("")` crashed.
- Words of many run-time errors made equal to Zepto's, only to have less noise; words are not compared.
