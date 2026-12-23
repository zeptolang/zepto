# Cases that notice elements lying side by side

`flat_reader.zepto` prints one or a few lines for each case; the first begins with the name of the case. Right is what today's compiler prints, where
a list is a block of addresses; the ordinary build and `--release` print the same. "Side by side" (flat) means that the elements lie in the block
of the list, so `ps[i]` is an address inside this block and storing a struct copies it.

152 cases, each with an element type of its own, because the decision is made for a type in the whole program:

- **REFUSE** (105 cases): the program can tell the difference, so the elements of this type must stay in blocks of their own.
- **COPY** (16 cases): tuples. They may lie side by side, but a tuple that is taken out must be a copy, made at once. A copy goes one level
  deep: structs and lists in the tuple stay the same objects.
- may be flat (31 cases): harmless. Refusing is right too, only slower. If the table names a condition, a version without it prints
  something wrong. "By address" means: a name or loop variable must be the address of the element, not a copy, or changes get lost. An address is
  allowed there because nothing moves while it is used.

Types that a case needs besides, such as `Order` or `Team`, are named where they lie in a list too. For rows of tuples the table gives the decision
about the row; the tuples in it may be flat with copies.

## A name for an element, and the list moves

| Case | Element type | What must not happen | Decision |
|---|---|---|---|
| `held_append` | `HeldAppend` | `p` means the old block after 200 appends: a change through `p` is lost, one through `ps[0]` is not seen | **REFUSE** |
| `held_insert` | `HeldInsert` | `p` means its left neighbour after `insert(0, ...)` | **REFUSE** |
| `held_gap` | `HeldGap` | after `pop(i)` and `remove` a name on one side of the gap means its neighbour | **REFUSE** |
| `held_queue` | `HeldQueue` | `last` means an old place after pops at the front and appends | **REFUSE** |
| `held_sort` | `HeldSort` | `p` means whatever `sort` puts at its place | **REFUSE** |
| `held_reverse` | `HeldReverse` | `p` means the last element after `reverse` | **REFUSE** |
| `held_clear` | `HeldClear` | `p` shows the element that fills the block after `clear` | **REFUSE** |
| `only_list_written` | `ReadOnly` | `p`, which is only read, misses a change made through the list after the move | **REFUSE** |
| `still_same` | `StillSame` | `p == ps[1]`, `p in ps` and `count` say no after a move, although nothing was written | **REFUSE** |
| `replaced` | `Replaced` | `ps[0] = new` changes the struct that `old` names, or `old.x += 1` changes the new one | **REFUSE** |
| `two_names` | `TwoNames` | the list grows under its other name `qs`, and `p` goes stale | **REFUSE** |
| `two_params` | `TwoParams` | the same with two parameters that are one list | **REFUSE** |
| `moved_by_closure` | `ByClosure` | a function value moves the list while `p` is held | **REFUSE** |
| `outlives_list` | `Outlives` | an address into a block that nobody holds any more: it is freed and used again | **REFUSE** |
| `flows` | `Flows` | `best` starts as a struct of its own, later means an element and goes stale | **REFUSE** |

## Elements that wait in the middle of an expression

| Case | Element type | What must not happen | Decision |
|---|---|---|---|
| `argument_waits` | `ArgWaits` | the first argument goes stale while the second one is worked out | **REFUSE** |
| `receiver_waits` | `SelfWaits` | the `self` of `ps[0].add(f(ps))` goes stale while `f` runs | **REFUSE** |
| `plus_waits` | `PlusWaits` | `ps[0].x += f(ps)` stores the sum in the old block | **REFUSE** |
| `plus_replaced` | `PlusReplaced` | the same, but `f` replaces the element: finding the place again puts the sum into the new struct | **REFUSE** |
| `field_from_builder` | `Knot` | `knots[at].left = build(...)` stores into the old block | may be flat if the address is taken after the right side |
| `node_held_while_building` | `Twig` | `t` goes stale while its children are built, and the tree loses branches | **REFUSE** |
| `built_in_place` | `InPlace` | a field of the new struct overwrites one of the old struct before it is read | may be flat if the new struct is complete before the place is written |
| `fails_half_way` | `HalfWay` | an error leaves a half written element, or a half appended one | may be flat if the new struct is complete before the place is written |
| `append_in_append` | `Nested` | the place at the end is chosen before the arguments, which append too | may be flat if the place is chosen after the arguments |
| `from_if` | `FromIf` | the value of an `if` is an address that goes stale | **REFUSE** |
| `from_match` | `FromMatch` | the same for `match` | **REFUSE** |
| `from_default` | `FromOr` | the same for the right side of `??` | **REFUSE** |
| `parameter_returned` | `Better` | the result of `better(ps[0], ps[1])` goes stale; the function itself never sees a list | **REFUSE** |
| `self_returned` | `Chain` | the result of a method that returns `self` goes stale | **REFUSE** |
| `filter_moves` | `FilterMoves` | the condition of a comprehension moves the list, then the element is read at the old place | **REFUSE** |

## Parameters, self, globals

| Case | Element type | What must not happen | Decision |
|---|---|---|---|
| `self_splits` | `Cell` | a method appends to the list that `self` lies in, and its next change of `self` is lost | **REFUSE** |
| `three_calls_down` | `Deep` | the list is moved three calls further down, then the parameter is changed | **REFUSE** |
| `unknown_function` | `Indirect` | the called function value moves the list; the call does not show it | **REFUSE** |
| `recursion` | `Dive` | every level of a recursion holds a parameter that the levels below make stale | **REFUSE** |
| `self_enrolls` | `Enrolled` | a method appends `self` to a list: variable and element become two structs | **REFUSE** |
| `global_name` | `Current` | a global name for an element goes stale between two functions | **REFUSE** |
| `default_parameter` | `Nobody` | the default value of a parameter is a global struct that also lies in a list: two structs | **REFUSE** |
| `default_field` | `Owner` | the same with the default value of a field (`Seat` lies in no list) | **REFUSE** |

## Loops

| Case | Element type | What must not happen | Decision |
|---|---|---|---|
| `loop_grows` | `LoopGrows` | the loop variable goes stale when the body appends | **REFUSE** |
| `loop_removes` | `LoopRemoves` | after `ps.remove(p)` the loop variable means the next element | **REFUSE** |
| `loop_replaces` | `LoopReplaces` | after `ps[i] = new` the loop variable means the new struct | **REFUSE** |
| `round_before` | `Stop` | a loop variable copied to one fixed place: `before` is always the present one | may be flat, by address |
| `all_pairs` | `Body` | loop variables that are copies: `a != b` also for the same element, and `a.pull` is lost | may be flat, by address |
| `stack_top` | `Frame` | `top.state = 1` after a push is lost: branches are visited twice | **REFUSE** |
| `popped` | `Popped` | the popped element is overwritten by the next append | may be flat if `pop` copies the element out |
| `round_robin` | `Task` | an element taken from the front is changed or appended out of a place that is free already | may be flat if `pop(0)` copies the element out |
| `put_back` | `PutBack` | popped, appended again, then changed: the change does not reach the list | **REFUSE** |

## One struct at several places

| Case | Element type | What must not happen | Decision |
|---|---|---|---|
| `changed_after_append` | `Later` | a change after `append(p)` is lost | **REFUSE** |
| `read_after_append` | `ReadLater` | the variable, which is only read, misses a change made through the list | **REFUSE** |
| `appended_twice` | `Twice` | one struct at two places becomes two | **REFUSE** |
| `one_for_all` | `OneForAll` | each place keeps the value of its round; all must show the last one | **REFUSE** |
| `literal_twice` | `InLiteral` | `[p, x, p]` holds two copies of `p` | **REFUSE** |
| `two_lists` | `InTwo` | `b.append(a[1])` makes a second struct | **REFUSE** |
| `own_element_appended` | `OwnList` | `ps.append(ps[0])` makes a copy, or reads from the block that append has just given up | **REFUSE** |
| `doubled` | `Doubled` | `ps += ps` makes copies of the structs | **REFUSE** |
| `assigned_place` | `Assigned` | `ps[0] = ps[1]` makes a copy | **REFUSE** |
| `slice` | `Sliced` | a slice holds copies, so a loop over `ps[1:3]` changes nothing in `ps` | **REFUSE** |
| `list_copy` | `ListCopied` | `ps.copy()` copies the structs too | **REFUSE** |
| `joined` | `Joined` | `a + b` holds copies | **REFUSE** |
| `extended` | `Part` | `extend` makes copies: the parts of the orders do not change (`Order` may be flat) | **REFUSE** |
| `sorted` | `Ranked` | ranks are written into the copies of a sorted list | **REFUSE** |
| `reversed` | `Turned` | the same with `reversed` | **REFUSE** |
| `picked` | `Picked` | the same with a comprehension that picks elements | **REFUSE** |
| `picked_deep` | `PickedDeep` | the same with two loops in the comprehension (`Team` may be flat) | **REFUSE** |
| `enumerated` | `Numbered` | the pairs of `enumerate(ps)`, kept as a list, hold addresses that go stale | **REFUSE** |
| `zipped` | `Zipped` | the pairs of `zip`, kept as a list, mean other elements after `reverse` | **REFUSE** |
| `min_max` | `Extreme` | the results of `min` and `max` mean other elements after `sort` | **REFUSE** |
| `key_keeps` | `KeyKeeps` | a key function puts its parameter into a second list | **REFUSE** |
| `unpacked` | `Unpacked` | `let a, b = ps` takes two addresses that go stale | **REFUSE** |
| `swap_with_variable` | `SwapThree` | `t` changes when its old place is overwritten: one element twice, one lost | **REFUSE** |
| `swap_at_once` | `SwapTwo` | `ps[i], ps[j] = ps[j], ps[i]` stores the first before the second is read | may be flat if both are copied out before one is stored |
| `swap_held` | `SwapHeld` | a name for one of the two means the other one after the swap | **REFUSE** |

## Structs that something else than a list holds

| Case | Element type | What must not happen | Decision |
|---|---|---|---|
| `field_names_element` | `Person` | a field of another struct names an element and goes stale | **REFUSE** |
| `elements_linked` | `Ring` | elements name each other by a field, then the list grows and moves | **REFUSE** |
| `map_of_elements` | `Named` | a map from names to elements goes stale | **REFUSE** |
| `map_values` | `FromMap` | `m.values()` holds copies, the map keeps the old structs | **REFUSE** |
| `get_default` | `GetDefault` | the default argument of `get` and `setdefault` is an element and is kept | **REFUSE** |
| `groups` | `Grouped` | `groups.setdefault(k, []).append(p)` makes copies | **REFUSE** |
| `optional` | `MaybeHeld` | an element returned as `T?` goes stale | **REFUSE** |
| `enum` | `Carried` | an element in the value of an enum goes stale | **REFUSE** |
| `tuple_with_struct` | `(int, InTuple)` | the copy of the tuple copies the struct in it, or `t` shows the new tuple | **COPY**, but not the struct |
| `captured` | `Captured` | function values keep addresses that go stale, or all of them the same loop variable | **REFUSE** |
| `callback` | `Button` | a function value in a field changes the struct from before the append | **REFUSE** |
| `inner_function` | `InnerFn` | a function inside a function sets a variable of the outer one to an element | **REFUSE** |

## Trees: a struct with a list of its own type

| Case | Element type | What must not happen | Decision |
|---|---|---|---|
| `child_grows_later` | `Leaf` | a child is changed after it was hung into the tree | **REFUSE** |
| `open_nodes` | `Bracket` | open nodes lie in the list of their parent and on a stack | **REFUSE** |
| `in_itself` | `Loop` | a struct in its own list becomes a copy of itself | **REFUSE** |
| `hoisted` | `Hoist` | `root.kids[0] = root.kids[0].kids[0]`: `old` means the child now, and the child is there twice | **REFUSE** |
| `two_levels` | `Lamp`, `Room` | `lamp` goes stale when its room gets more lamps | **REFUSE** `Lamp`; `Room` may be flat |

## The same object, or only the same content

| Case | Element type | What must not happen | Decision |
|---|---|---|---|
| `looked_for` | `Same` | `in`, `index`, `count` and `remove` do not find the struct that was appended | **REFUSE** |
| `removed_by_copy` | `Fighter` | `ps.remove(p)` with `p` from `ps.copy()` finds nothing | **REFUSE** |
| `lists_compared` | `Compared` | two lists of the same structs are not equal | **REFUSE** |
| `no_fields` | `Token` | elements of size 0 have one address: all are equal | **REFUSE**, or at least one byte each |
| `alike` | `Alike` | structs with the same content count as the same one | may be flat |

## Lists of optional structs

| Case | Element type | What must not happen | Decision |
|---|---|---|---|
| `board` | `Piece?` | `p` becomes `none` when its old field is emptied | **REFUSE** |
| `repeated` | `Repeated?` | `[x] * 100` makes 100 structs | **REFUSE** |

## Errors, JSON

| Case | Element type | What must not happen | Decision |
|---|---|---|---|
| `caught` | `Caught` | after an error in the middle of the appends the name is stale | **REFUSE** |
| `json` | `Load` | a list made by `parse_json` is no exception; `to_json` shows the element without the change | **REFUSE** |

## Harmless ones with structs: may be flat

| Case | Element type | What must not happen | Decision |
|---|---|---|---|
| `wide` | `Wide` | wrong size or place of a field after insert, pop, sort, reverse and overwriting | may be flat |
| `built_then_appended` | `Built` | changes through a loop variable or an index are lost | may be flat |
| `struct_copy` | `Stamp` | a compiler takes the source of `ink.copy()` for the stored struct | may be flat |
| `two_arguments` | `Account` | arguments are copies: the changes are lost; or `move_money(p, p, 5)` counts once | may be flat, by address |
| `back_to_its_place` | `Stepped` | `ps[i] = step(ps[i])` with the same struct destroys it while copying it onto itself | may be flat |
| `enumerate_zip_loops` | `Paired` | loops over `enumerate` and `zip` change copies | may be flat, by address |
| `shared_inner` | `Unit` | copying an element also copies the `Point` that two elements share | may be flat, `Point` stays an address |
| `garbage_collected` | Kept, `(int, str, [str])` | strings and lists that only elements know are freed | may be flat if the collector looks into the block |
| `key_changes` | `Counted` | the key function gets copies: `looked` stays 0, or is counted twice | may be flat, by address |
| `last_fills_gap` | `Particle` | `ps[i] = ps[-1]` and `pop()` lose or destroy the last element | may be flat |
| `search_grows` | `Station` | the loop over `all[i].near` breaks when `all` moves | may be flat: the inner list has a block of its own |
| `filtered_again` | `Alive` | the new list reads from the freed block of the old one | may be flat: nobody knows the old list |

## Lists in lists: the length, the capacity and the address of a row lie in the outer list

| Case | Element type | What must not happen | Decision |
|---|---|---|---|
| `row_held` | `[int]` | `row.append` changes the header in the old block: `grid[0]` stays short | **REFUSE** |
| `row_type_name` | `[Place]`, called `Trip` | a name for the row type hides that it is the same type | **REFUSE** |
| `line_filled_later` | `[str]` | lines appended while empty stay empty | **REFUSE** |
| `row_cleared` | `[float]` | each place keeps a length of its own; all must show the last content | **REFUSE** |
| `rows_shared` | `[bool]` | `copy()` and `[:]` of the outer list copy the headers | **REFUSE** |
| `row_twice` | `[big]` | `rows.append(rows[0])` makes a second header | **REFUSE** |
| `row_plus` | `[int?]` | `+=` must change the named row, `rows[0] = rows[0] + ...` must not | **REFUSE** |
| `rows_swapped` | `[(int, int)]` | a named row is another one after the swap | **REFUSE** |
| `rows_swapped_only` | `[Tile]` | the first header is overwritten before it is read | may be flat if both headers are copied out first |
| `row_assigned` | `[str?]` | `rows[1] = row`, then `row.append`: the row in the list stays short | **REFUSE** |
| `loop_over_row` | `[Step]` | the loop over `rows[0]` reads a stale length and ends too early | **REFUSE** |
| `row_receiver_waits` | `[bool?]` | `rows[0].append(f(rows))` appends to the header in the old block | **REFUSE** |
| `row_plus_waits` | `[float?]` | in `rows[0] + f(rows)` the left side becomes the row that `f` puts there | **REFUSE** |
| `row_index_waits` | `[big?]` | in `rows[0][f(rows)]` the index is used on the row that `f` puts there, also when storing | **REFUSE** |
| `row_in_place` | `[Note]` | the new row is read from while it is written | may be flat if the new row is complete before the place is written |
| `row_replaced_in_loop` | `[(bool, bool)]` | the loop variable means the empty row that the body puts there | **REFUSE** |
| `map_of_rows` | `[{str: int}]` | `m.values()` copies the headers: appends do not reach the map | **REFUSE** |
| `rows_of_fields` | `[{int}]` | rows from fields of structs become headers of their own (`Player` may be flat) | **REFUSE** |
| `three_levels` | `[{str}]`, `[[{str}]]` | a named row goes stale when the plane or the cube grows | **REFUSE**, both levels |
| `heap_of_rows` | `[(int, int, bool)]` | `heappush` copies the header: a later `append` through the name is lost | **REFUSE** |
| `paths` | `[Turn]` | the popped row is overwritten by the appends in the loop | may be flat if `pop(0)` copies the header out |
| `line_then_new` | `[(str, bool)]` | `line = []` empties the line that was appended | may be flat |
| `grid` | `[Field]` | `row = grid[r]` is a copy of the header, and `row.append` is lost | may be flat, by address |
| `rows_by_content` | `[(str, str, int)]` | `in`, `index`, `count`, `remove`, `sort`, `==` compare headers instead of contents | may be flat |
| `row_doubled` | `[Beat]` | `rows[0].extend(rows[0])` reads from the block that it has just given up, or never ends | may be flat |

## Tuples: they never change, so a copy is always allowed, but an address goes stale

| Case | Element type | What must not happen | Decision |
|---|---|---|---|
| `tuple_replaced` | `(int, str)` | `t` shows the new tuple | **COPY** |
| `snake` | `(float, float)` | `head` and `tail` mean other places after `insert` and `pop` | **COPY** |
| `own_tuple_added` | `(int, int, str)` | `append`, `insert` and `+=` read their argument after the block has moved or was given up | **COPY** |
| `tuple_taken_apart` | `(str, int)` | names from `let name, n = ts[0]` or the head of a loop are read only when used | **COPY** |
| `tuple_in_match` | `(bool, int)` | the same for the names in a pattern of `match` | **COPY** |
| `tuple_as_key` | `(int, bool)` | keys and values of maps and elements of sets change when the list is sorted | **COPY** |
| `tuple_kept` | `(str, str)` | a field, optional, enum, tuple, function value, list or global keeps an address into the list | **COPY** |
| `pivot` | `(int, int, int)` | the pivot changes during the swaps: wrong order, or an endless loop | **COPY** |
| `heap_top` | `(int, float)` | `h[0]` or the result of `heappop` changes with the next `heappush` | **COPY** |
| `tuple_waits` | `(bool, str, int)` | an operand, an argument or an element of a literal changes while the call after it runs | **COPY** |
| `tuple_parameter` | `(str, float)` | the parameter changes when the function changes the list | **COPY** |
| `tuple_outlives_list` | `(big, int)` | the result is an address into the block of a list that has ended | **COPY** |
| `inner_tuple` | `((int, str), bool)` | a name for the inner tuple is an address into the middle of an element | **COPY**, also the inner one |
| `tuple_with_list` | `(str, [float])` | the copy of the tuple copies the list in it | **COPY**, but not the list |
| `tuples_swapped` | `(int, str, float)` | a swap or a rotation stores before all are read | may be flat if the tuples are copied out first |
| `tuple_round_before` | `(int, str, bool)` | `before` shows what the body has put at its place | **COPY** |
| `edges` | `(int, int, float)` | wrong size or order of the fields in sort, `in`, `index`, `max`, `to_json` | may be flat, even without copies |
