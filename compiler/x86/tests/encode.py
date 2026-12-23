#!/usr/bin/env python3
"""The encoder (compiler/x86/encode.zepto) against LLVM: every instruction form that amd64.zepto writes, with every register in every
place, all sizes of displacement and immediate. LLVM assembles the text that the bytes should mean; both go through its
disassembler, and the two texts must be the same, instruction for instruction.
With programs as arguments (built for linux/amd64) it also reads their code as a whole: all of it must be instructions, and
only such whose mnemonic and kinds of operands the first part has covered.
usage: [LLVM=/opt/homebrew/opt/llvm@22/bin] encode.py ZC WORKDIR [PROGRAM...]
Exit status 1 on a difference."""
import os, re, subprocess, sys
here = os.path.dirname(os.path.abspath(__file__)); root = os.path.dirname(os.path.dirname(os.path.dirname(here)))
llvm = os.environ.get('LLVM', '/opt/homebrew/opt/llvm@22/bin')
zc, work = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2]); os.makedirs(work, exist_ok=True)
R64 = 'rax rcx rdx rbx rsp rbp rsi rdi r8 r9 r10 r11 r12 r13 r14 r15'.split()
R32 = 'eax ecx edx ebx esp ebp esi edi r8d r9d r10d r11d r12d r13d r14d r15d'.split()
R8 = 'al cl dl bl spl bpl sil dil r8b r9b r10b r11b r12b r13b r14b r15b'.split()
XMM = [f'xmm{k}' for k in range(16)]
CC = {'CC_O': 'o', 'CC_B': 'b', 'CC_AE': 'ae', 'CC_E': 'e', 'CC_NE': 'ne', 'CC_BE': 'be', 'CC_A': 'a', 'CC_P': 'p', 'CC_L': 'l', 'CC_GE': 'ge', 'CC_LE': 'le', 'CC_G': 'g'}
src = open(root + '/compiler/x86/encode.zepto').read()
CONST = {m[1]: int(m[2], 0) for m in re.finditer(r'(?m)^let (\w+) = (0x[0-9a-f]+|\d+)', src)}
NAMES = {}
# op: (text with {r} the register, {m} the other operand, {i} the immediate; registers of r; of m; size of memory; immediate bytes; forms)
def op(name, text, r, m, size, imm=0, forms='rr rm rx rip'): NAMES[name] = (text, r, m, size, imm, forms.split())
for n, t in (('ADD', 'add'), ('OR', 'or'), ('AND', 'and'), ('SUB', 'sub'), ('XOR', 'xor'), ('CMP', 'cmp'), ('IMUL', 'imul'), ('MOV', 'mov')): op('X_' + n, t + ' {r}, {m}', R64, R64, 'qword ptr')
op('X_LEA', 'lea {r}, {m}', R64, None, '', forms='rm rx rip')
op('X_MOVZB', 'movzx {r}, {m}', R32, R8, 'byte ptr')
op('X_XOR32', 'xor {r}, {m}', R32, R32, 'dword ptr')
op('X_IMUL_I8', 'imul {r}, {m}, {i}', R64, R64, 'qword ptr', 1, 'rr rm rx'); op('X_IMUL_I32', 'imul {r}, {m}, {i}', R64, R64, 'qword ptr', 4, 'rr rm rx')
for n, t in (('ADD_M', 'add'), ('SUB_M', 'sub'), ('CMP_M', 'cmp'), ('TEST', 'test'), ('MOV_M', 'mov')): op('X_' + n, t + ' {m}, {r}', R64, R64, 'qword ptr')
op('X_MOVB_M', 'mov {m}, {r}', R8, None, 'byte ptr', forms='rm rx rip')
for n, t in (('MOVSD', 'movsd {r}, {m}'), ('MOVSD_M', 'movsd {m}, {r}')): op('X_' + n, t, XMM, None, 'qword ptr', forms='rm rx rip')
op('X_MOVAPS', 'movaps {r}, {m}', XMM, XMM, '', forms='rr')
op('X_MOVQ_XR', 'movq {r}, {m}', XMM, R64, 'qword ptr'); op('X_MOVQ_RX', 'movq {m}, {r}', XMM, R64, 'qword ptr')
for t in ('add', 'mul', 'sub', 'min', 'div', 'max', 'sqrt'): op(f'X_{t.upper()}SD', t + 'sd {r}, {m}', XMM, XMM, 'qword ptr')
op('X_UCOMISD', 'ucomisd {r}, {m}', XMM, XMM, 'qword ptr')
op('X_CVTSI2SD', 'cvtsi2sd {r}, {m}', XMM, R64, 'qword ptr'); op('X_CVTTSD2SI', 'cvttsd2si {r}, {m}', R64, XMM, 'qword ptr')
op('X_CMPSD', 'cmpsd {r}, {m}, {i}', XMM, XMM, 'qword ptr', 1, 'rr rm')
for t in ('andps', 'orps', 'xorps', 'pcmpeqd'): op('X_' + t.upper(), t + ' {r}, {m}', XMM, XMM, '', forms='rr')
NUMBERED = {'X_GRP1_I8': (dict(G1_ADD='add', G1_OR='or', G1_AND='and', G1_SUB='sub', G1_XOR='xor', G1_CMP='cmp'), R64, 1), 'X_GRP1_I32': (dict(G1_ADD='add', G1_OR='or', G1_AND='and', G1_SUB='sub', G1_XOR='xor', G1_CMP='cmp'), R64, 4),
            'X_SHIFT_CL': (dict(G2_SHL='shl', G2_SHR='shr', G2_SAR='sar'), R64, 'cl'),
            'X_GRP3': (dict(G3_NOT='not', G3_NEG='neg', G3_IMUL='imul', G3_IDIV='idiv'), R64, 0), 'X_MOV_I32': ({'0': 'mov'}, R64, 4), 'X_CALL_RM': ({'2': 'call'}, R64, 0), 'X_PSHIFT_I': ({'2': 'psrlq', '6': 'psllq'}, XMM, 'u')}
cases = []  # (line for the driver, the text it should mean)
DISP = [0, 1, -1, 8, 127, -128, 128, -129, 4096, -4096, 2**31 - 1, -2**31]
IMM = {1: [0, 1, -1, 127, -128], 4: [128, -129, 65536, 2**31 - 1, -2**31], 'u': [1, 31, 32, 63]}  # u: of the shifts of xmm
def mem(size, base, disp, index=None, scale=0): return f'{size} [{R64[base]}{f" + {1 << scale}*{R64[index]}" if index is not None else ""} {"-" if disp < 0 else "+"} {abs(disp)}]'.strip()
def add(form, o, reg, a=0, x=0, s=0, d=0, i=0, il=0, text=''): cases.append((f'{form} {o} {reg} {a} {x} {s} {d} {i} {il}', text))
def table(o, text, regs, others, size, imm, forms):
    ims = [(0, 0)] if imm == 0 else [(v, 1 if imm == 'u' else imm) for v in IMM[imm]]
    if text.startswith('cmpsd'): ims = [(0, 1), (4, 1)]
    n = 0
    for r in range(16) if isinstance(regs, list) else [regs]:
        name = regs[r] if isinstance(regs, list) else ''
        for m in range(16):
            i, il = ims[n % len(ims)]; n += 1
            if 'rr' in forms: add('rr', o, r, m, i=i, il=il, text=text.format(r=name, m=others[m] if others else '', i=i))
            if 'rm' in forms:
                for d in DISP if r in (0, 5, 12) or not isinstance(regs, list) else [DISP[(r + m) % len(DISP)]]: add('rm', o, r, m, d=d, i=i, il=il, text=text.format(r=name, m=mem(size, m, d), i=i))
            if 'rx' in forms:
                for x in range(16):
                    if x != 4 and (r in (0, 13) or x == (r + m) % 16): s, d = (r + m + x) % 4, DISP[(m + x) % len(DISP)]; add('rx', o, r, m, x, s, d, i, il, text.format(r=name, m=mem(size, m, d, x, s), i=i))
        if 'rip' in forms: add('rip', o, r, text=text.format(r=name, m=size + ' [rip + 0]', i=0))
for name, (text, r, m, size, imm, forms) in NAMES.items(): table(CONST[name], text, r, m, size, imm, forms)
for cc, t in CC.items():
    table(CONST['X_CMOV'] + CONST[cc], 'cmov' + t + ' {r}, {m}', R64, R64, 'qword ptr', 0, ['rr', 'rm'])
    table(CONST['X_SETCC'] + CONST[cc], 'set' + t + ' {m}', 0, R8, 'byte ptr', 0, ['rr'])
for name, (exts, regs, imm) in NUMBERED.items():
    for e, t in exts.items():
        forms = ['rr'] + (['rm'] if name in ('X_GRP1_I8', 'X_GRP1_I32', 'X_MOV_I32', 'X_GRP3') else [])
        text = t + ' {m}' + (', cl' if imm == 'cl' else ', {i}' if imm else '')
        if name == 'X_MOV_I32':  # through a register it is written only for negative numbers
            text = 'movabs {m}, {i}'; forms = ['rm']
            table(CONST[name], 'mov {m}, {i}', 0, regs, 'qword ptr', 4, ['rm']); continue
        for i in (IMM[imm] if imm not in (0, 'cl') else [0]):
            for m in range(16):
                il = 0 if imm in (0, 'cl') else 1 if imm == 'u' else imm
                add('rr', CONST[name], CONST.get(e) if e in CONST else int(e), m, i=i, il=il, text=text.format(m=regs[m], i=i))
        if 'rm' in forms: table(CONST[name], text, CONST[e], regs, 'qword ptr', imm, ['rm'])
for r in range(16):
    for v in [0, 1, 127, 255, 2**31 - 1, 2**31, 2**32 - 1, 2**32, 2**62, 2**63 - 1, -1, -128, -2**31, -2**31 - 1, -2**63, 0x3ff0000000000000]:
        cases.append((f'imm {v} {r} 0 0 0 0 0 0', f'xor {R32[r]}, {R32[r]}' if v == 0 else f'mov {R32[r]}, {v}' if 0 < v < 2**32 else f'mov {R64[r]}, {v}' if -2**31 <= v < 0 else f'movabs {R64[r]}, {v}'))
    for e, t in ((4, 'shl'), (5, 'shr'), (7, 'sar')):
        for n in (1, 2, 31, 32, 63): cases.append((f'shift {n} {e} {r} 0 0 0 0 0', f'{t} {R64[r]}, {n}' if n > 1 else f'{t} {R64[r]}'))
    cases.append((f'push 0 {r} 0 0 0 0 0 0', 'push ' + R64[r])); cases.append((f'pop 0 {r} 0 0 0 0 0 0', 'pop ' + R64[r]))
DRIVER = '''
fn main() {
    for line in read_lines() {
        let f = line.split(" ")
        let n = [int(x) for x in f[1:]]
        let b: [int] = []
        if f[0] == "rr" {
            x86_rr(b, n[0], n[1], n[2])
        } elif f[0] == "rm" {
            x86_rm(b, n[0], n[1], n[2], n[5])
        } elif f[0] == "rx" {
            x86_rx(b, n[0], n[1], n[2], n[3], n[4], n[5])
        } elif f[0] == "rip" {
            x86_rip(b, n[0], n[1])
        } elif f[0] == "imm" {
            x86_mov_imm(b, n[1], n[0])
        } elif f[0] == "shift" {
            x86_shift(b, n[1], n[2], n[0])
        } elif f[0] == "push" {
            x86_push(b, n[1])
        } else {
            x86_pop(b, n[1])
        }
        if n[7] > 0 { x86_disp(b, n[6], n[7]) }
        print(" ".join([str(x) for x in b]))
    }
}
'''
def tool(args, text):
    p = subprocess.run([llvm + '/llvm-mc', '--triple=x86_64', *args], input=text, capture_output=True, text=True)
    if p.returncode or 'warning' in p.stderr or 'error' in p.stderr: print(p.stderr[:2000]); sys.exit('llvm-mc refuses it')
    return p.stdout
def lines(s): return [re.sub(r'\s+', ' ', re.sub(r'\s#.*', '', l)).strip() for l in s.split('\n') if l.strip() and not l.strip().startswith('.')]
open(work + '/encoder.zepto', 'w').write(src + DRIVER)
subprocess.run([zc, 'build', work + '/encoder.zepto', '-o', work + '/encoder'], cwd=root, check=True)
ours = subprocess.run([work + '/encoder'], input='\n'.join(c[0] for c in cases) + '\n', capture_output=True, text=True, check=True).stdout.split('\n')[:-1]
assert len(ours) == len(cases)
hexed = lambda rows: '\n'.join(' '.join('0x%02x' % int(b) for b in r.split()) for r in rows)
asm = tool(['--assemble', '--show-encoding', '--x86-asm-syntax=intel', '--output-asm-variant=1'], '\n'.join(c[1] for c in cases) + '\n')
theirs = [' '.join(str(int(b, 16)) if b.startswith('0x') else '0' for b in m.split(',')) for m in re.findall(r'encoding: \[([^\]]*)\]', asm)]
assert len(theirs) == len(cases), (len(theirs), len(cases))
a = lines(tool(['--disassemble', '--output-asm-variant=1'], hexed(ours))); b = lines(tool(['--disassemble', '--output-asm-variant=1'], hexed(theirs)))
assert len(a) == len(b) == len(cases), (len(a), len(b), len(cases))
bad = [(c, x, y, o) for c, x, y, o in zip(cases, a, b, ours) if x != y]
longer = sum(len(o.split()) > len(t.split()) for o, t in zip(ours, theirs))
print(f'{len(cases)} instructions: {len(bad)} differ; {longer} longer than those of LLVM')
for c, x, y, o in bad[:20]: print('  ', c[0], '|', c[1], '| ours:', x, '| LLVM:', y, '| bytes', o)
for c, o, t in [(c, o, t) for c, o, t in zip(cases, ours, theirs) if len(o.split()) > len(t.split())][:5]: print('   longer:', c[1], '|', o, '|', t)

def shape(text):  # the mnemonic and the kinds of its operands
    m, _, rest = text.partition(' ')
    kinds = []
    for o in rest.split(', ') if rest else []:
        o = re.sub(r'\s*[#<].*', '', o).strip()
        if '[' in o: kinds.append('mem ' + ('rip' if 'rip' in o else 'index' if '*' in o or re.search(r'\+ r', o) else 'base'))
        elif o in R64: kinds.append('r64')
        elif o in R32: kinds.append('r32')
        elif o in R8: kinds.append('cl' if o == 'cl' and m[:2] in ('sh', 'sa', 'ro') else 'r8')
        elif o in XMM: kinds.append('xmm')
        else: kinds.append('imm')
    return m + ' ' + ', '.join(kinds)
known = {shape(x) for x in a} | {'ret ', 'leave ', 'cqo ', 'ud2 ', 'int3 ', 'call imm', 'jmp imm'} | {'j' + t + ' imm' for t in list(CC.values()) + ['no']}
import struct
total = {}
for p in sys.argv[3:]:  # ELF programs of the own generator: the segment of the entry point is its code
    d = open(p, 'rb').read(); entry, at = struct.unpack_from('<QQ', d, 24)
    for k in range(struct.unpack_from('<H', d, 56)[0]):
        kind, _, off, va, _, size = struct.unpack_from('<IIQQQQ', d, at + 56 * k)
        if kind == 1 and va <= entry < va + size: code = d[off:off + size]
    out = lines(tool(['--disassemble', '--output-asm-variant=1'], ' '.join('0x%02x' % x for x in code)))  # stops at bytes that are no instruction
    for t in out: total.setdefault(shape(t), [0, t])[0] += 1
if sys.argv[3:]:
    new = {k: v[1] for k, v in total.items() if k not in known}
    print(f'{len(sys.argv) - 3} programs, {sum(v[0] for v in total.values())} instructions of {len(total)} forms; forms not covered above: {len(new)}', list(new.items())[:12])
    bad += list(new)
print('ENCODE OK' if not bad else 'ENCODE FAILED'); sys.exit(bool(bad))
