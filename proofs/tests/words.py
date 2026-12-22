"""Is the machine code in a dump that of the executable? What `zcheck` says about a dump holds for the executable only then: `irdump` calls the
steps of the compiler in an order of its own, and a step that only the compiler takes would never be looked at."""
import re


def differs(dump, exe, x86):
    """What is wrong with the executable, or "": it must hold the code of all functions of the dump, one behind the other in the same order. The places that
    the linker fills in are left open; for x86-64 functions begin at multiples of 16, with 0xCC between them."""
    image, fns = open(exe, "rb").read(), []
    for f in open(dump).read().split("\nend\n"):
        code = re.search(r"^code ([\d ]*)$", f, re.M)
        if not code: continue
        nums, unit = [int(w) for w in code[1].split()], 1 if x86 else 4
        code = bytes(nums) if x86 else b"".join(w.to_bytes(4, "little") for w in nums)
        opened = [int(at) * unit for at in re.findall(r"^rel (\d+) ", f, re.M)]
        fns.append((re.search(r"^func (.*)$", f, re.M)[1], code, opened))
    if not fns: return "no function in the dump"

    def same(at, code, opened):
        there = bytearray(image[at:at + len(code)])
        if len(there) != len(code): return False
        code = bytearray(code)
        for k in opened: there[k:k + 4] = code[k:k + 4] = bytes(4)
        return there == code

    begin = fns[0][1][:min(fns[0][2], default=None)]  # what stands before the first open place is looked for, then all of it
    at, most = image.find(begin), 0
    while at >= 0:
        pos = at
        for k, (name, code, opened) in enumerate(fns):
            if x86:
                while k and image[pos:pos + 1] == b"\xcc" and (pos - at) % 16: pos += 1
            if not same(pos, code, opened): break
            pos += len(code)
        else: return ""
        most = max(most, k)
        at = image.find(begin, at + 1)
    return f"{fns[most][0]} (function {most + 1} of {len(fns)})"
