"""Select a narrow class of bounded Win64 jump tables from PE bytes alone."""

import re
from struct import unpack

import capstone as cs
from capstone.x86 import X86_OP_IMM, X86_OP_MEM, X86_OP_REG, X86_REG_RIP

from frame_arguments import enclosing


def register(ins, op):
    if op.type == X86_OP_REG and op.size in (4, 8):
        return enclosing(ins.reg_name(op.reg))
    return None


def destinations(pe, start, end, window, starts):
    # Require the whole check, table load and jump to be adjacent, with
    # only register copies and one RIP-relative base calculation in between.
    if len(window) < 6:
        return
    load, add, jump = window[-3:]
    if (load.mnemonic != "movsxd" or add.mnemonic != "add" or
            jump.mnemonic not in ("jmp", "notrack jmp")):
        return
    reg = register(jump, jump.operands[0])
    dst, src = load.operands
    if (reg is None or src.type != X86_OP_MEM or src.size != 4 or src.mem.scale != 4 or
            load.addr_size != 8 or src.mem.segment or dst.size != 8 or register(load, dst) != reg):
        return
    base = load.reg_name(src.mem.base)
    idx = load.reg_name(src.mem.index)
    if not idx or not base or base in (reg, idx):
        return
    a, b = add.operands
    if a.size != 8 or register(add, a) != reg or register(add, b) != base:
        return
    origin = None
    for k in range(len(window) - 4, 0, -1):
        ins = window[k]
        if ins.mnemonic in ("ja", "jae"):
            cmp = window[k - 1]
            if cmp.mnemonic != "cmp" or origin is None:
                return
            left, right = cmp.operands
            if (register(cmp, left) != idx or right.type != X86_OP_IMM or
                    ins.operands[0].type != X86_OP_IMM or ins.address < ins.operands[0].imm <= jump.address):
                return
            count = right.imm + int(ins.mnemonic == "ja")
            if not 3 <= count <= 1024:
                return
            addr = origin + src.mem.disp
            section = pe.get_section_by_rva(addr)
            if not section or section.Characteristics & 0x80000000:
                return
            raw = pe.get_data(addr, count * 4)
            if len(raw) != count * 4:
                return
            targets = [origin + offset for offset in unpack(f"<{count}i", raw)]
            if len(set(targets)) >= 2 and all(start <= t < end and t in starts for t in targets):
                return targets
            return
        if ins.mnemonic == "lea":
            left, right = ins.operands
            if (origin is not None or left.size != 8 or register(ins, left) != base or
                    idx == base or right.type != X86_OP_MEM or right.mem.base != X86_REG_RIP or
                    right.mem.index or right.mem.segment):
                return
            origin = ins.address + ins.size + right.mem.disp
        elif ins.mnemonic == "mov":
            left, right = ins.operands
            if register(ins, left) != idx or not register(ins, right):
                return
            idx = register(ins, right)
        else:
            return


def tables(pe, ranges):
    quick = cs.Cs(cs.CS_ARCH_X86, cs.CS_MODE_64)
    detailed = cs.Cs(cs.CS_ARCH_X86, cs.CS_MODE_64)
    detailed.detail = True
    found = {}
    for start, end in sorted(ranges.items()):
        if not 16 <= end - start <= (1 << 20):
            continue
        buf = pe.get_data(start, end - start)
        if not re.search(rb"[\x48-\x4f][\x01\x03][\xc0-\xff]\x3e?[\x40-\x4f]?\xff[\xe0-\xe7]", buf):
            continue
        listing = list(quick.disasm_lite(buf, start))
        starts = {row[0] for row in listing}
        for i, (pc, size, op, arg) in enumerate(listing):
            if i < 5 or op not in ("jmp", "notrack jmp") or not arg.startswith("r"):
                continue
            first = listing[max(0, i - 8)][0]
            window = list(detailed.disasm(buf[first - start:pc + size - start], first))
            if not window or window[-1].address != pc:
                continue
            rows = destinations(pe, start, end, window, starts)
            if rows:
                found[pc] = rows
    return found
