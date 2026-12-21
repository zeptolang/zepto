#!/usr/bin/env python3
"""tstate.py for Linux: tstate_elf.py PROGRAM OUT. PROGRAM is linked with --emit-relocs --no-relax -e _tstart, x28 reserved.
Every `adrp xN, page of a changing global` becomes `add xN, x28, #page, lsl #12`; _tstart puts the first page into x28."""
import struct, sys
b = bytearray(open(sys.argv[1], 'rb').read()); g = struct.unpack_from
assert b[:6] == b'\x7fELF\x02\x01' and g('<H', b, 18)[0] == 183
phoff, shoff = g('<QQ', b, 32); phn = g('<H', b, 56)[0]; shn, shstr = g('<HH', b, 60)
w = [(v, v + m) for t, f, _, v, _, _, m, _ in (g('<IIQQQQQQ', b, phoff + 56 * i) for i in range(phn)) if t == 1 and f & 2]
lo, hi = min(a for a, _ in w) & ~4095, max(e for _, e in w)
S = [g('<IIQQQQIIQQ', b, shoff + 64 * i) for i in range(shn)]
name = lambda tab, o: b[tab[4] + o:b.index(0, tab[4] + o)].decode()
changed = kept = 0; names = set(); start = None
for s in S:
    if s[1] != 4: continue
    t = S[s[7]]; sy = S[s[6]]; st = S[sy[6]]
    if not t[2] & 4: continue
    for k in range(s[5] // 24):
        o, info, add = g('<QQq', b, s[4] + 24 * k); ty = info & 0xffffffff; n, _, _, _, v, _ = g('<IBBHQQ', b, sy[4] + 24 * (info >> 32)); a = v + add; f = t[4] + o - t[3]
        inside = lo <= a <= hi
        if ty in (275, 276):
            if not inside: kept += 1; continue
            ins = g('<I', b, f)[0]; assert ins >> 24 & 0x9f == 0x90, hex(ins); page = (a >> 12) - (lo >> 12); assert 0 <= page < 4096
            struct.pack_into('<I', b, f, 0x91400000 | page << 10 | 28 << 5 | ins & 31); changed += 1; names.add(a)
        else: assert not (inside and ty in (273, 274, 311, 257, 258, 260, 261) or 263 <= ty <= 272 and inside), (ty, hex(a))
tab = next(s for s in S if s[1] == 2)
for k in range(tab[5] // 24):
    n, _, _, _, v, _ = g('<IBBHQQ', b, tab[4] + 24 * k)
    if name(S[tab[6]], n) == '_tstart': start = v
t = next(s for s in S if s[2] & 4 and s[3] <= start < s[3] + s[5]); d = (lo >> 12) - (start >> 12)
struct.pack_into('<I', b, t[4] + start - t[3], 0x90000000 | (d & 3) << 29 | (d >> 2 & 0x7ffff) << 5 | 28)
assert g('<Q', b, 24)[0] == start
open(sys.argv[2], 'wb').write(b)
print(f'{changed} of {changed + kept} page addresses now relative to x28, {len(names)} places, {hi - lo} bytes from {lo:#x}')
