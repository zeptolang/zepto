#!/usr/bin/env python3
"""Per-thread runtime state without touching a line of the runtime (Mach-O, ARM64).

  tstate.py LINKED.first IN.lto.o OUT.o [--sym]

Every access to a changing global of the program (sections __data, __bss, __common) starts with `adrp xN, sym@PAGE`.
This rewrites that one instruction into `add xN, x28, #page, lsl #12`: x28 holds the start of the thread's copy of the
__DATA segment (page aligned), so the @PAGEOFF part of the access stays as it is. Same number of instructions, same size.
IN must be compiled with x28 reserved (-ffixed-x28). LINKED tells where the linker puts each global.
"""
import struct, subprocess, sys
linked, src, dst = sys.argv[1:4]
seg = None
for l in subprocess.run(['otool', '-l', linked], capture_output=True, text=True).stdout.split('Load command')[1:]:
    f = dict(x.split(None, 1) for x in l.splitlines() if len(x.split(None, 1)) == 2)
    if 'LC_SEGMENT_64' in l and '\n  segname __DATA\n' in l: seg = int(f['vmaddr'], 16) if False else int([x for x in l.splitlines() if 'vmaddr' in x][0].split()[1], 16); size = int([x for x in l.splitlines() if 'vmsize' in x][0].split()[1], 16)
addr = {}
dup = set()
for l in subprocess.run(['nm', '-n', linked], capture_output=True, text=True).stdout.splitlines():
    p = l.split()
    if len(p) == 3 and p[1] in 'bBdDsS':
        a = int(p[0], 16)
        if seg <= a < seg + size:
            if p[2] in addr: dup.add(p[2])
            addr[p[2]] = a
b = bytearray(open(src, 'rb').read())
u32 = lambda o: struct.unpack_from('<I', b, o)[0]
u64 = lambda o: struct.unpack_from('<Q', b, o)[0]
assert u32(0) == 0xfeedfacf
ncmds = u32(16); o = 32; secs = []; symoff = stroff = nsyms = 0
for _ in range(ncmds):
    cmd, n = u32(o), u32(o + 4)
    if cmd == 0x19:
        for k in range(u32(o + 64)):
            s = o + 72 + 80 * k
            name = b[s:s + 16].rstrip(b'\0').decode(), b[s + 16:s + 32].rstrip(b'\0').decode()
            secs.append((name[1], name[0], u64(s + 32), u64(s + 40), u32(s + 48), u32(s + 56), u32(s + 60), s))
    elif cmd == 2: symoff, nsyms, stroff = u32(o + 8), u32(o + 12), u32(o + 16)
    elif cmd == 0x2E: struct.pack_into('<I', b, o + 12, 0)  # linker optimization hints would rewrite the pairs
    o += n
def sym(i):
    s = symoff + 16 * i; x = stroff + u32(s)
    return b[x:b.index(0, x)].decode(), b[s + 4], b[s + 5]
data = {i + 1 for i, s in enumerate(secs) if s[0] == '__DATA' and s[1] in ('__data', '__bss', '__common')}
changed = kept = 0; names = {}
for segn, secn, _, _, off, reloff, nrel, s in secs:
    if segn != '__TEXT' or not nrel: continue
    out = []; addend = None
    for k in range(nrel):
        r = bytes(b[reloff + 8 * k:reloff + 8 * k + 8]); a, w = struct.unpack('<II', r)
        typ, ext, num = w >> 28, w >> 27 & 1, w & 0xffffff
        if typ == 10: addend = (r, num - (1 << 24) if num >> 23 else num); continue
        if typ == 3 and ext:
            nm, t, sect = sym(num)
            if sect in data or (t & 0xe) == 0 and nm in addr:  # defined in a data section, or a common symbol
                assert nm in addr and nm not in dup, nm
                page = (addr[nm] + (addend[1] if addend else 0) - seg) >> 12
                ins = u32(off + a); assert ins >> 24 & 0x9f == 0x90, hex(ins)
                assert 0 <= page < 4096
                struct.pack_into('<I', b, off + a, 0x91400000 | page << 10 | 28 << 5 | ins & 31)
                changed += 1; names[nm] = names.get(nm, 0) + 1; addend = None
                continue
        if typ == 3: kept += 1; assert ext
        if addend: out.append(addend[0]); addend = None
        out.append(r)
    b[reloff:reloff + 8 * len(out)] = b''.join(out)
    struct.pack_into('<I', b, s + 60, len(out))
open(dst, 'wb').write(b)
if '--sym' in sys.argv:
    for n, c in sorted(names.items(), key=lambda x: -x[1]): print(c, n, hex(addr[n] - seg))
print(f'{dst.split("/")[-1]}: {changed} of {changed + kept} page addresses now relative to x28, {len(names)} globals, segment {size} bytes', file=sys.stderr)
