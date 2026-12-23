#!/usr/bin/env python3
"""Does the table of compiler/ir/owned.zepto say of a runtime function that it does not keep a list, a map or a set, although it does, or that
its result is a new one, although it is not? Compiles the runtime with clang, which finds out itself what a function does with a
pointer (captures(...)) and whether a result is new (noalias), and compares. Where clang cannot tell, somebody has read the
function: READ. A new entry needs the same.     usage: ownrules.py [DIR]     DIR: the runtime as .o files that are text for LLVM"""
import glob, os, re, subprocess, sys, tempfile

here = os.path.dirname(os.path.abspath(__file__)); root = os.path.dirname(os.path.dirname(here))
NEW = 'every way out returns the result of list_new, or a block with the header made there; nothing is kept'
READ = {
    **{f'{n} result': NEW for n in ('enumerate', 'listConcat', 'listRepeat', 'listSlice', 'list_copy', 'list_for', 'list_new', 'mapItems', 'map_keys', 'map_values', 'rangeList', 'read_lines_',
                                    'reversed', 'sorted', 'strChars', 'str_bytes', 'str_split', 'str_split_', 'str_split__', 'str_splitlines', 'zip2', 'zip3')},
    **{f'{n} 0': 'calls itself, or another one that gives the elements more room; only the header is written' for n in ('heappush', 'list_push')},
    **{f'{n} 0': 'its own address is only compared with that of its data: in_place of escape.h' for n in ('list_clear', 'list_extend', 'list_insert', 'list_more')},
    **{f'{n} result': 'every way out returns a head made there: by rt_alloc, map_copy or map_new' for n in ('map_copy', 'map_empty', 'setFrom', 'set_copy', 'set_difference', 'set_intersection', 'set_symmetric', 'set_union')},
    **{f'{n} 0': 'its own address is only compared with that of its entries (in_its_place of map.c); no function there stores the address of a map' for n in
       ('map_clear', 'map_copy', 'map_find', 'map_keys', 'map_pop', 'map_popOr', 'map_set', 'map_setdefault', 'map_update', 'map_values', 'set_add', 'set_copy', 'set_discard', 'set_pop', 'set_remove', 'set_union', 'set_update')},
    'map_empty 1': 'the bits for the head', 'map_empty_in 2': 'the bits for the head',
    'list_popFront 0': 'only the header is read and written; clang takes a volatile access (LONE) for a place that keeps the address',
    **{f'{n}': 'a number, only used to compute sizes' for n in ('list_for 0', 'list_for 3', 'list_more 1', 'list_more 2')},
    'sortList 0': 'its elements are copied and written back', 'sortByKeys 0': 'as sortList', 'sortByKeys 1': 'the keys are copied; the compiler made this list for the sort',
    'rt_alloc result': 'a new block', 'rt_alloc 0': 'a number of bytes', 'copyWords result': 'the result of rt_alloc', 'copyWords 0': 'its words are copied, its address is not',
    **{f'{n} 0': 'flat.c: the addresses of its elements go to rt_cmp, rt_eq and memmove, which keep nothing' for n in ('heapify', 'listCount', 'listFind', 'listHas', 'listIndex', 'listRemove', 'list_popAt', 'list_reverse')},
    **{f'{n}': 'reads the value along its description and keeps nothing' for n in ('json_write 1', 'rt_cmp 1', 'rt_cmp 2', 'rt_eq 1', 'rt_eq 2', 'rt_show 1')},
}


def heads(d):
    """of every function: what stands before its name, its parameters"""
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
            out[name] = head, ps + [cur.strip()] if cur.strip() else ps
    return out


def main():
    text = re.search(r'let own_rules_text = """\n(.*?)"""', open(root + '/compiler/ir/owned.zepto').read(), re.S)[1]
    rules = dict((r.split(' ') + [''])[:2] for l in text.split('\n') for r in l.split(' | ') if ' ' in r)
    with tempfile.TemporaryDirectory() as t:
        d = sys.argv[1] if len(sys.argv) > 1 else t
        if d == t: subprocess.run(['sh', here + '/rt.sh', d, '-S', '-emit-llvm'], check=True, stdout=subprocess.DEVNULL)
        fs = heads(d)
    src = '\n'.join(open(f).read() for f in glob.glob(root + '/native/rt/*.c'))
    c_types = {n: [x.strip() for x in a.split(',')] for n, a in re.findall(r'(?m)^(?:\w+ )+\**(\w+)\(([^()]*)\) \{', src)}
    bad, used, seen = [], set(), 0
    def tell(key, why):
        if key in READ: used.add(key)
        else: bad.append(f'{key}: {why}')
    for n, r in sorted(rules.items()):
        if n not in fs: bad.append(f'{n}: the runtime has no such function'); continue
        head, ps = fs[n]
        if len(ps) != len(r) - 1: bad.append(f'{n}: {len(ps)} arguments, the table has {len(r) - 1}'); continue
        if r[0] == 'N':
            seen += 1
            if 'noalias' not in head: tell(f'{n} result', 'the table says that the result is new, clang does not')
        for j, p in enumerate(ps):
            if r[j + 1] != '.': continue
            if not p.startswith('ptr'):  # a value of any kind is a u64 for C, and clang does not follow it
                if c_types.get(n, [''] * 9)[j].startswith('u64 '): tell(f'{n} {j}', 'a u64, which clang does not follow')
                continue
            seen += 1
            c = re.search(r'captures\(([^)]*)\)', p)
            if not c or c[1] not in ('none', 'address'): tell(f'{n} {j}', f'the table says that it is not kept, clang says: {p}')
    for x in sorted(set(READ) - used): print(f'READ has {x}, which clang can tell now')
    print('\n'.join(bad + [f'{seen} arguments and results of {len(rules)} functions: ' + (f'{len(bad)} WRONG' if bad else 'RULES OK')]))
    sys.exit(bool(bad))


if __name__ == '__main__': main()
