#!/usr/bin/env python3
"""Writes compiler/native/tests/encode.zepto: unit tests of the instruction encoder (compiler/native/encode.zepto).

Every form of every ARM64 instruction that compiler/native/arm64.zepto writes is assembled by the GNU assembler,
and the test asserts that the Zepto function gives the same word. Run in the dev container:
    python3 compiler/native/tests/encode_cases.py
"""
import os
import subprocess
import sys
import tempfile

# (test name, [(assembly, Zepto expression)]). Branches are relative to "." (the instruction itself).
CASES = [
    ("movn", [("movn x3, #0x1234", "x_movn(3, 0x1234)"), ("movn x17, #0xffff", "x_movn(17, 0xffff)"), ("movn x0, #0", "x_movn(0, 0)")]),
    ("movz", [("movz x5, #0xbeef", "x_movz(5, 0, 0xbeef)"), ("movz x9, #1, lsl #16", "x_movz(9, 1, 1)"),
              ("movz x8, #0xffff, lsl #32", "x_movz(8, 2, 0xffff)"), ("movz x17, #0, lsl #48", "x_movz(17, 3, 0)")]),
    ("movk", [("movk x9, #0x1, lsl #48", "x_movk(9, 3, 1)"), ("movk x1, #0xabcd", "x_movk(1, 0, 0xabcd)"),
              ("movk x28, #0x8000, lsl #16", "x_movk(28, 1, 0x8000)"), ("movk x8, #7, lsl #32", "x_movk(8, 2, 7)")]),
    ("mov register", [("mov x1, x20", "x_mov(1, 20)"), ("mov x0, x7", "x_mov(0, 7)"), ("orr x28, xzr, x0", "x_mov(28, 0)")]),
    ("fmov register", [("fmov d1, d30", "x_fmov(1, 30)"), ("fmov d15, d0", "x_fmov(15, 0)")]),
    ("add immediate", [("add x1, x2, #4095", "x_imm12(ADD_I, 1, 2, 4095, false)"), ("add sp, sp, #16", "x_imm12(ADD_I, 31, 31, 16, false)"),
                       ("add x9, sp, #0x123, lsl #12", "x_imm12(ADD_I, 9, 31, 0x123, true)"), ("mov x29, sp", "x_imm12(ADD_I, 29, 31, 0, false)"),
                       ("add x1, sp, #8", "x_imm12(ADD_I, 1, 31, 8, false)"), ("mov x3, sp", "x_imm12(ADD_I, 3, 31, 0, false)")]),
    ("sub immediate", [("sub x3, x4, #1", "x_imm12(SUB_I, 3, 4, 1, false)"), ("sub sp, sp, #80", "x_imm12(SUB_I, 31, 31, 80, false)"),
                       ("sub sp, sp, #0xfff, lsl #12", "x_imm12(SUB_I, 31, 31, 0xfff, true)")]),
    ("adds and subs immediate", [("adds x8, x16, #5", "x_imm12(ADDS_I, 8, 16, 5, false)"), ("subs x8, x16, #4095", "x_imm12(SUBS_I, 8, 16, 4095, false)")]),
    ("ldr and str with an offset", [("ldr x0, [sp]", "x_mem(LDR_X, 0, 31, 0)"), ("ldr x0, [sp, #8]", "x_mem(LDR_X, 0, 31, 1)"),
                                    ("str x19, [sp, #32760]", "x_mem(STR_X, 19, 31, 4095)"), ("str xzr, [sp, #48]", "x_mem(STR_X, 31, 31, 6)"),
                                    ("ldr x16, [x16]", "x_mem(LDR_X, 16, 16, 0)"), ("str x9, [sp, #48]", "x_mem(STR_X, 9, 31, 6)")]),
    ("ldr and str of a float with an offset", [("ldr d8, [x29, #16]", "x_mem(LDR_D, 8, 29, 2)"), ("str d29, [sp]", "x_mem(STR_D, 29, 31, 0)"),
                                               ("str d15, [x9, #32760]", "x_mem(STR_D, 15, 9, 4095)")]),
    ("ldrb and strb with an offset", [("ldrb w8, [x16, #4095]", "x_mem(LDR_B, 8, 16, 4095)"), ("strb w8, [x16, #7]", "x_mem(STR_B, 8, 16, 7)")]),
    ("ldr and str with an index", [("ldr x8, [x16, x17, lsl #3]", "x_memr(LDR_XR, 8, 16, 17, true)"), ("str x8, [x16, x17, lsl #3]", "x_memr(STR_XR, 8, 16, 17, true)"),
                                   ("ldr d29, [x16, x17, lsl #3]", "x_memr(LDR_DR, 29, 16, 17, true)"), ("str d29, [x2, x3, lsl #3]", "x_memr(STR_DR, 29, 2, 3, true)"),
                                   ("ldrb w8, [x16, x17]", "x_memr(LDR_BR, 8, 16, 17, false)"), ("strb w5, [x6, x7]", "x_memr(STR_BR, 5, 6, 7, false)")]),
    ("add shifted register", [("add x2, x1, x2, lsl #3", "x_add_lsl3(2, 1, 2)")]),
    ("three registers", [("add x8, x16, x17", "x_rrr(ADD_R, 8, 16, 17)"), ("sub x8, x16, x17", "x_rrr(SUB_R, 8, 16, 17)"),
                         ("and x1, x2, x3", "x_rrr(AND_R, 1, 2, 3)"), ("orr x1, x2, x3", "x_rrr(ORR_R, 1, 2, 3)"),
                         ("eor x28, x27, x26", "x_rrr(EOR_R, 28, 27, 26)"), ("adds x8, x16, x17", "x_rrr(ADDS_R, 8, 16, 17)"),
                         ("subs x8, x16, x17", "x_rrr(SUBS_R, 8, 16, 17)"), ("mul x8, x16, x17", "x_rrr(MUL_R, 8, 16, 17)"),
                         ("smulh x9, x16, x17", "x_rrr(SMULH_R, 9, 16, 17)"), ("sdiv x8, x16, x17", "x_rrr(SDIV_R, 8, 16, 17)"),
                         ("lsl x8, x16, x17", "x_rrr(LSL_R, 8, 16, 17)"), ("lsr x8, x16, x17", "x_rrr(LSR_R, 8, 16, 17)"),
                         ("asr x8, x16, x17", "x_rrr(ASR_R, 8, 16, 17)")]),
    ("float arithmetic", [("fadd d31, d29, d30", "x_rrr(FADD, 31, 29, 30)"), ("fsub d31, d29, d30", "x_rrr(FSUB, 31, 29, 30)"),
                          ("fmul d0, d1, d2", "x_rrr(FMUL, 0, 1, 2)"), ("fdiv d8, d9, d10", "x_rrr(FDIV, 8, 9, 10)"),
                          ("fmin d31, d29, d30", "x_rrr(FMIN, 31, 29, 30)"), ("fmax d31, d29, d30", "x_rrr(FMAX, 31, 29, 30)")]),
    ("float of one operand", [("fneg d31, d29", "x_rr(FNEG, 31, 29)"), ("fabs d1, d2", "x_rr(FABS, 1, 2)"), ("fsqrt d16, d17", "x_rr(FSQRT, 16, 17)"),
                              ("frintm d31, d29", "x_rr(FRINTM, 31, 29)"), ("frintp d31, d29", "x_rr(FRINTP, 31, 29)")]),
    ("conversions", [("scvtf d31, x16", "x_rr(SCVTF, 31, 16)"), ("fcvtzs x8, d29", "x_rr(FCVTZS, 8, 29)"), ("fmov x8, d29", "x_rr(FMOV_XD, 8, 29)"),
                     ("fmov d29, x8", "x_rr(FMOV_DX, 29, 8)"), ("fmov d3, xzr", "x_rr(FMOV_DX, 3, 31)")]),
    ("fused multiply-add", [("fmadd d31, d29, d30, d28", "x_rrrr(FMADD, 31, 29, 30, 28)"), ("fmsub d31, d29, d30, d28", "x_rrrr(FMSUB, 31, 29, 30, 28)"),
                            ("fnmsub d1, d2, d3, d4", "x_rrrr(FNMSUB, 1, 2, 3, 4)"), ("fnmadd d1, d2, d3, d4", "x_rrrr(FNMADD, 1, 2, 3, 4)")]),
    ("compare", [("cmp x1, x2", "x_cmp(1, 2)"), ("cmp x16, x9", "x_cmp(16, 9)"), ("cmp x16, #4095", "x_cmp_imm(16, 4095)"),
                 ("cmp x3, #0", "x_cmp_imm(3, 0)"), ("cmn x16, #1", "x_cmn_imm(16, 1)"), ("cmn x16, #4095", "x_cmn_imm(16, 4095)"),
                 ("fcmp d29, d30", "x_fcmp(29, 30)"), ("cmp sp, x16", "CMP_SP_X16"), ("cmp x9, x8, asr #63", "CMP_X9_ASR63 | (8 << 16)")]),
    ("csel", [("csel x8, x16, x17, lt", "x_csel(8, 16, 17, 11)"), ("csel x1, x2, x3, gt", "x_csel(1, 2, 3, 12)")]),
    ("cset", [("cset x8, eq", "x_cset(8, 0)"), ("cset x8, ne", "x_cset(8, 1)"), ("cset x8, lt", "x_cset(8, 11)"), ("cset x8, le", "x_cset(8, 13)"),
              ("cset x8, gt", "x_cset(8, 12)"), ("cset x8, ge", "x_cset(8, 10)"), ("cset x8, lo", "x_cset(8, 3)"), ("cset x8, hs", "x_cset(8, 2)"),
              ("cset x3, mi", "x_cset(3, 4)"), ("cset x3, ls", "x_cset(3, 9)")]),
    ("neg, negs, mvn", [("neg x8, x16", "x_neg(8, 16)"), ("negs x8, x16", "x_negs(8, 16)"), ("mvn x8, x16", "x_mvn(8, 16)")]),
    ("shift by a constant", [("lsl x8, x16, #3", "x_lsl_imm(8, 16, 3)"), ("lsl x8, x16, #63", "x_lsl_imm(8, 16, 63)"), ("lsl x8, x16, #1", "x_lsl_imm(8, 16, 1)"),
                             ("ubfm x8, x16, #0, #63", "x_lsl_imm(8, 16, 0)"), ("lsr x8, x16, #5", "x_lsr_imm(8, 16, 5)"), ("lsr x1, x2, #63", "x_lsr_imm(1, 2, 63)"),
                             ("asr x8, x16, #63", "x_asr_imm(8, 16, 63)"), ("asr x8, x16, #0", "x_asr_imm(8, 16, 0)")]),
    ("calls and returns", [("blr x16", "x_blr(16)"), ("blr x3", "x_blr(3)"), ("ret", "RET"), ("brk #1", "BRK_1"),
                           ("stp x29, x30, [sp, #-16]!", "STP_FP_LR"), ("ldp x29, x30, [sp], #16", "LDP_FP_LR"),
                           ("stp x29, x30, [sp, #-504]!", "x_pair(STP_PRE, 29, 30, SP, -63)"), ("ldp x29, x30, [sp], #504", "x_pair(LDP_POST, 29, 30, SP, 63)"),
                           ("stp x20, x19, [sp, #16]", "x_pair(STP_X, 20, 19, SP, 2)"), ("ldp x20, x19, [sp, #504]", "x_pair(LDP_X, 20, 19, SP, 63)"),
                           ("stp d9, d8, [sp, #32]", "x_pair(STP_D, 9, 8, SP, 4)"), ("ldp d9, d8, [sp]", "x_pair(LDP_D, 9, 8, SP, 0)"),
                           ("bl .", "BL"), ("bl . + 16", "x_bl(4)"), ("bl . - 0x8000000", "x_bl(-0x2000000)")]),
    ("adrp", [("adrp x16, .", "x_adrp(16)"), ("adrp x9, .", "x_adrp(9)")]),
    ("branches", [("b .", "B"), ("b . + 12", "x_b(3)"), ("b . - 8", "x_b(-2)"), ("b . + 0x7fffffc", "x_b(0x1ffffff)"),
                  ("b.eq . + 8", "x_bcond(0, 2)"), ("b.lt . - 4", "x_bcond(11, -1)"), ("b.vs .", "x_bcond(6, 0)"), ("b.ne . + 0xffffc", "x_bcond(1, 0x3ffff)"),
                  ("b.hs . - 0x100000", "x_bcond(2, -0x40000)"), ("b.lo .", "x_bcond(3, 0)"), ("b.mi . + 4", "x_bcond(4, 1)"), ("b.ls . + 4", "x_bcond(9, 1)"),
                  ("b.le . + 4", "x_bcond(13, 1)"), ("b.gt . + 4", "x_bcond(12, 1)"), ("b.ge . + 4", "x_bcond(10, 1)"),
                  ("cbz x3, . + 8", "x_cbz(3, 2)"), ("cbnz x16, . - 4", "x_cbnz(16, -1)"), ("cbz x7, .", "CBZ | 7"), ("cbnz x7, .", "CBNZ | 7")]),
]


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    lines = [a for _, cs in CASES for a, z in cs if z is not None]
    with tempfile.TemporaryDirectory() as tmp:
        src, obj = os.path.join(tmp, "a.s"), os.path.join(tmp, "a.o")
        with open(src, "w") as f:
            f.write("\n".join(lines) + "\n")
        subprocess.run(["as", "-o", obj, src], check=True)
        dump = subprocess.run(["objdump", "-d", obj], check=True, capture_output=True, text=True).stdout
    words = []
    for line in dump.splitlines():
        parts = line.split("\t")
        if len(parts) >= 3 and parts[0].strip().endswith(":"):
            words.append(int(parts[1].strip(), 16))
    if len(words) != len(lines):
        sys.exit(f"assembled {len(words)} words for {len(lines)} lines")
    out = ["# Generated by compiler/native/tests/encode_cases.py from the GNU assembler: do not edit.",
           "# Every form of every ARM64 instruction that the code generator writes, against the assembler's word.", ""]
    k = 0
    for name, cs in CASES:
        out.append(f'test "encode {name}" {{')
        for a, z in cs:
            if z is None:
                continue
            out.append(f'    assert {z} == 0x{words[k]:08x}, "{a}"')
            k += 1
        out.append("}")
        out.append("")
    with open(os.path.join(here, "encode.zepto"), "w") as f:
        f.write("\n".join(out))
    print(f"{len(lines)} instructions in {len(CASES)} tests")


main()
