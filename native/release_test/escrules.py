#!/usr/bin/env python3
"""Does the table of compiler/ir/escape.zepto say of a runtime function that it only reads an argument, although it keeps it?
Compiles the runtime with clang, which finds out itself what a function does with a pointer (captures(...)), and compares.
Where clang cannot tell, somebody has read the function: READ. A new entry needs the same.      usage: escrules.py [DIR]
"""
import glob, os, re, subprocess, sys, tempfile

here = os.path.dirname(os.path.abspath(__file__)); root = os.path.dirname(os.path.dirname(here))
PLACE = 'copies a value that lies in a frame (escape.c)'
READ = {
    **{f'{n} {i}': 'only the fill and the digits are used, both as copies' for n, i in (('fmtStr', 1), ('fmtInt', 1), ('fmtBig', 0), ('fmtBig', 1), ('fmtStr_at', 1), ('fmtInt_at', 1))},
    **{f'{n} {i}': 'every result is a new number (fromnat, small, bnew)' for n, k in (('bigAbs', 1), ('bigNeg', 1), ('bigPow', 1), ('bigShl', 1), ('bigShr', 1), ('bigDiv', 2), ('bigMod', 2),
                                                                                   ('bigQuo', 2), ('bigRem', 2)) for i in range(k)},
    **{f'{n}_at {i}': 'as without a place, and the place gets a copy' for n, k in (('bigAdd', 2), ('bigSub', 2), ('bigMul', 2), ('bigDiv', 2), ('bigMod', 2), ('bigNeg', 1)) for i in range(k)},
    'fmtStr 0': 'only called with places, then as fmtStr_at',
    **{f'{n} 0': 'without a place the rule does not hold, and the argument is kept (esc_sweep)' for n in ('str_split', 'str_split_', 'str_split__')},
    **{f'{n}_at 0': 'the pieces have its bytes, not the head; a list in the heap gets text_own of it (split_far)' for n in ('str_split', 'str_split_', 'str_split__')},
    **{f'{n} {i}': 'the descriptor of the elements' for n, i in (('flat_best', 2), ('flat_bestOr', 2), ('flat_heappop', 1), ('flat_heappush', 1))},
    **{f'{n} 0': 'flat_room_grow compares its address with that of its data, and lets these begin behind it, in the same place' for n in ('flat_insert', 'flat_heappush', 'flat_heappush2')},
    **{f'{n} {i}': 'how many elements' for n, i in (('flat_for', 0), ('flat_for', 3), ('flat_for_at', 1))},
    'intBase 0': 'its message quotes the text, as a copy', 'strToInt 0': 'as intBase', 'strToIntBase 0': 'as intBase', 'showBig 0': 'divides a copy',
    **{f'{n} 2': 'the descriptor of the elements' for n in ('listCount', 'listFind', 'listHas', 'listIndex', 'listRemove')},
    **{f'{n} 1': 'a key that is looked up; add_set of map.c copies a new one' for n in ('map_at', 'map_find', 'map_getOr', 'map_has', 'map_pop', 'map_popOr', 'map_setdefault', 'map_set', 'set_add', 'set_discard', 'set_remove')},
    **{f'{n} 1': 'an element that is only compared' for n in ('listCount', 'listFind', 'listHas', 'listIndex', 'listRemove')},
    **{f'{n} 0': 'its own address is only compared with that of its data: in_place, in_frame' for n in
       ('list_clear', 'list_extend', 'list_insert', 'list_more', 'list_popFront', 'map_clear', 'map_copy', 'map_keys', 'map_pop', 'map_popOr', 'map_values', 'set_copy', 'set_discard', 'set_pop', 'set_remove', 'set_union')},
    'map_empty 1': 'the bits for the head', 'map_put 1': 'its words are copied; entries that lie in the frame are copied into the heap first (map_put_full)',
    **{x: 'a number, only used to compute sizes' for x in ('list_for 0', 'list_for 3', 'list_for_at 1', 'list_more 1', 'list_more 2')},
    **{x: 'a descriptor: it lies in the data of the program, never in a frame' for x in ('best 2', 'eqMap 2', 'heapify 1', 'heappop 1', 'heappush 2', 'map_empty 0', 'map_empty_at 0', 'rt_show 0', 'setFrom 1', 'sortByKeys 2',
                                                                                              'sortList 1', 'sorted 1', )},
    **{f'{n} {i}': 'the list or map itself: only its own words change, nothing keeps it or its data' for n, k in (('heappush', 1), ('list_push', 1), ('map_set', 1), ('map_setdefault', 1), ('map_update', 1), ('set_add', 1),
                                                                                                                  ('set_update', 1), ('sortByKeys', 2), ('sortList', 1)) for i in range(k)},
    **{x: 'two values that are only compared' for x in ('rt_eq 1', 'rt_eq 2', 'rt_cmp 1', 'rt_cmp 2')},
    'rt_show 1': 'the text is made of copies',
    **{f'grow_{n} 0': 'a variable that grows, always in a frame: it holds the address of its own first buffer, and no text lies there (grow_make copies below 256 bytes)'
       for n in ('clear', 'int', 'new', 'set', 'text')},
    **{f'{n} 0': 'flat.c: the addresses of its elements go to rt_cmp, rt_eq and memmove, which keep nothing; no list of flat.c has a place'
       for n in ('heapify', 'listCount', 'listFind', 'listHas', 'listIndex', 'listRemove', 'list_popAt', 'list_reverse')},
    'grow_word 1': 'up to 8 bytes as a number', 'strIsChar 0': 'only compared (strEq)',
    'str_next_line_at 1': 'the variable with the position',
    **{f'{n}_at {i}': PLACE for n, k in (('fmtStr', 1), ('rt_cat', 2), ('strCat', 2), ('strCatN', 1), ('strConcatN', 1), ('strRepeat', 1), ('strSlice', 1), ('strSub', 1),
                                         ('str_ljust', 1), ('str_next_line', 1), ('str_rjust', 1), ('str_strip', 1)) for i in range(k)},
}

def params(d):
    out = {}
    for f in glob.glob(d + '/*.o'):
        for head, name, rest in re.findall(r'^define ([^@]*)@([\w.]+)\((.*)$', open(f).read(), re.M):
            if 'internal' in head.split(): continue
            depth, cur, ps = 1, '', []
            for c in rest:
                depth += {'(': 1, ')': -1}.get(c, 0)
                if depth == 0: break
                if c == ',' and depth == 1: ps.append(cur.strip()); cur = ''
                else: cur += c
            out[name] = ps + [cur.strip()] if cur.strip() else ps
    return out

def main():
    text = re.search(r'let esc_rules_text = """\n(.*?)"""', open(root + '/compiler/ir/escape.zepto').read(), re.S)[1]
    rules = dict(r.split(' ') for l in text.split('\n') for r in l.split(' | ') if ' ' in r)
    with tempfile.TemporaryDirectory() as t:
        d = sys.argv[1] if len(sys.argv) > 1 else t
        if d == t: subprocess.run(['sh', here + '/rt.sh', d, '-S', '-emit-llvm'], check=True, stdout=subprocess.DEVNULL)
        ps = params(d)
    src = '\n'.join(open(f).read() for f in glob.glob(root + '/native/rt/*.c'))
    c_types = {n: [a.strip() for a in a.split(',')] for n, a in re.findall(r'(?m)^(?:\w+ )+\**(\w+)\(([^()]*)\) \{', src)}
    bad, used, seen = [], set(), 0
    for n, r in sorted(rules.items()):
        for name, off in ((n, 0), ('list_new_in' if n == 'list_new' else n + '_at', 1)):
            if name not in ps:
                if off == 0 or r[0] in 'TB': bad.append(f'{name}: the runtime has no such function')
                continue
            if off and r[0] == '-': continue
            if len(ps[name]) != len(r) - 1 + off: bad.append(f'{name}: {len(ps[name])} arguments, the table has {len(r) - 1 + off}'); continue
            for j, p in enumerate(ps[name][off:]):
                if r[j + 1] not in '.]': continue
                if not p.startswith('ptr'):  # a value of any kind is a u64 for C, and clang does not follow it
                    if j < len(c_types.get(name, [])) and c_types[name][j].startswith('u64 ') and f'{name} {j}' not in READ: bad.append(f'{name}: argument {j} is a u64 and not in READ')
                    used.add(f'{name} {j}')
                    continue
                seen += 1
                c = re.search(r'captures\(([^)]*)\)', p); c = c[1] if c else 'all'
                if c in ('none', 'address', 'address_is_null') or c.startswith('ret:') and r[0] in 'TB': continue  # a T or B is called as _at where it matters
                if f'{name} {j}' in READ: used.add(f'{name} {j}'); continue
                bad.append(f'{name}: the table says that argument {j} is only read, clang says: {p}')
    for x in sorted(set(READ) - used): print(f'READ has {x}, which clang can tell now')
    print('\n'.join(bad + [f'{seen} arguments of {len(rules)} functions: ' + (f'{len(bad)} WRONG' if bad else 'RULES OK')]))
    sys.exit(bool(bad))

if __name__ == '__main__': main()
