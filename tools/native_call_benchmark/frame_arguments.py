"""Screen Win64 stack addresses in call text, independently check their physical setters."""

from bisect import bisect_left, bisect_right
import re

import capstone as cs
from capstone.x86 import X86_INS_LEA, X86_INS_MOV, X86_OP_IMM, X86_OP_MEM, X86_OP_REG, X86_REG_RSP

from score import C_COMMENTS, REGISTER_SLOT, arguments, expression_args


GPR = ("rcx", "rdx", "r8", "r9")
FULL = r"r(?:[abcd]x|[sb]p|[sd]i|[89]|1[0-5])"
REGISTER = re.compile(rf"{FULL}|arg[1-9]\d*")
LOCAL = re.compile(r"rsp\+(0x[\da-fA-F]+|\d+)")


def snapshots(line):
    """Read physical writes only from a single call's lists, ignoring previews."""
    def clean(m):
        note = m[0]
        return "[" + note[2:-2].strip() + "]" if re.fullmatch(r"/\*\s*in\s+[^*/]+\*/", note) else " "

    text = C_COMMENTS.sub(clean, line)
    calls = list(re.finditer(r"\bcall(?=\s|\()", text))
    if len(calls) != 1:
        return []
    text = text[calls[0].end():].lstrip()
    parts = []
    if text.startswith("("):
        parsed = expression_args(text, 0)
        if not parsed:
            return []
        items, end = parsed
        parts.extend(items[1:])
        text = text[end:]
    # A nested memory expression is not a separate assignment list.
    for m in re.finditer(r"\[(?:[^\[\]]|\[[^\[\]]*\])*\]", text):
        content = m[0][1:-1].strip()
        if content.startswith("prior "):
            content = re.sub(r"@\+0x[0-9a-fA-F]+(?=,|$)", "", content[6:])
        items = arguments("f(" + content.removeprefix("in ") + ")")
        if items:
            parts.extend(items)
    return parts


def frame_slots(hits, assignments):
    """Select only displayed register copies or addresses, without expected slots."""
    if len(hits) != 1:
        return {}
    expression = hits[0][1]
    args = expression[1][:4] if expression else assignments
    slots, seen, ambiguous = {}, set(), set()
    for index, item in enumerate(args):
        value = C_COMMENTS.sub(" ", item).strip()
        parts = [x.strip() for x in value.split("=")]
        if not expression:
            index = REGISTER_SLOT.get(parts[0])
            if index is None or parts[0] != GPR[index]:
                continue
        if index in seen:
            ambiguous.add(index)
        seen.add(index)
        if not all(REGISTER.fullmatch(part) for part in parts[:-1]):
            continue
        if len(parts) > 1 and parts[0] in REGISTER_SLOT and parts[0] != GPR[index]:
            continue
        local = LOCAL.fullmatch(parts[-1])
        if local:
            slots[index] = int(local[1], 0)
        elif REGISTER.fullmatch(parts[-1]):
            slots[index] = None
    return {i: value for i, value in slots.items() if i not in ambiguous}


def enclosing(name):
    if re.fullmatch(FULL, name):
        return name
    if re.fullmatch(r"(?:e?[abcd]x|[abcd][lh])", name):
        return "r" + name.removeprefix("e")[0] + "x"
    if re.fullmatch(r"(?:e?[sb]p|e?[sd]i|[sb]pl|[sd]il)", name):
        return "r" + name.removeprefix("e").removesuffix("l")
    if re.fullmatch(r"r(?:[89]|1[0-5])[dwb]", name):
        return name[:-1]
    return None


def frame_setters(instructions, labels):
    """Trace physical RCX..R9 back through full MOVs to one LEA at unchanged RSP."""
    live = dict(enumerate(GPR))
    found = {}
    for ins in reversed(instructions):
        if any(ins.group(g) for g in (cs.CS_GRP_JUMP, cs.CS_GRP_CALL, cs.CS_GRP_BRANCH_RELATIVE,
                                      cs.CS_GRP_RET, cs.CS_GRP_INT, cs.CS_GRP_IRET)):
            break
        written = {enclosing(ins.reg_name(reg)) for reg in ins.regs_access()[1]}
        if "rsp" in written:
            break
        for slot, register in list(live.items()):
            if register not in written:
                continue
            del live[slot]
            if len(ins.operands) != 2:
                continue
            dst, src = ins.operands
            if dst.type != X86_OP_REG or dst.size != 8 or ins.reg_name(dst.reg) != register:
                continue
            if ins.id == X86_INS_LEA and src.type == X86_OP_MEM and ins.addr_size == 8:
                if src.mem.base == X86_REG_RSP and not src.mem.index and src.mem.disp >= 32:
                    found[slot] = (src.mem.disp, ins.address)
            elif ins.id == X86_INS_MOV and src.type == X86_OP_REG and src.size == 8:
                live[slot] = ins.reg_name(src.reg)
        if ins.address in labels or not live:
            break
    return found


def literal_setters(instructions, labels):
    """Find the last physical write per register, including implicit clobbers."""
    live = set(GPR)
    found = {}
    for ins in reversed(instructions):
        if any(ins.group(g) for g in (cs.CS_GRP_JUMP, cs.CS_GRP_CALL, cs.CS_GRP_BRANCH_RELATIVE,
                                      cs.CS_GRP_RET, cs.CS_GRP_INT, cs.CS_GRP_IRET)):
            break
        written = {enclosing(ins.reg_name(reg)) for reg in ins.regs_access()[1]}
        if len(ins.operands) == 2:
            dst, src = ins.operands
            if dst.type == X86_OP_REG and dst.size in (4, 8):
                reg = enclosing(ins.reg_name(dst.reg))
                if reg in live and reg in written:
                    if ins.mnemonic in ("mov", "movabs") and src.type == X86_OP_IMM:
                        found[GPR.index(reg)] = src.imm & ((1 << (dst.size * 8)) - 1)
                    elif ins.mnemonic in ("sub", "xor") and src.type == X86_OP_REG and src.reg == dst.reg:
                        found[GPR.index(reg)] = 0
        live.difference_update(written)
        if ins.address in labels or not live:
            break
    return found


class FrameEvidence:
    """A bounded reference from Capstone and PE unwind ranges, independent of DFA's listing."""

    def __init__(self, anchors):
        self.anchors = anchors
        self.linear = cs.Cs(cs.CS_ARCH_X86, cs.CS_MODE_64)
        self.cache = {}
        self.entries = None

    def literal_at(self, pc, index):
        if self.entries is None:
            self.entries = sorted(self.anchors.ranges)
        i = bisect_right(self.entries, pc) - 1
        if i < 0:
            return None
        return self.for_call(self.entries[i], pc, literal_setters).get(index)

    def for_call(self, entry, pc, setters=frame_setters):
        end = self.anchors.ranges.get(entry)
        if not end or not entry < pc < end or end - entry > 1 << 20:
            return {}
        if entry not in self.cache:
            if len(self.cache) >= 64:
                self.cache.clear()
            instructions, labels = [], set()
            code = self.anchors.pe.get_data(entry, end - entry)
            for ip, size, opcode, target in self.linear.disasm_lite(code, entry):
                instructions.append(ip)
                if opcode.startswith(("j", "loop")) and re.fullmatch("0x[0-9a-f]+", target):
                    labels.add(int(target, 16))
            self.cache[entry] = instructions, labels
        ips, labels = self.cache[entry]
        i = bisect_left(ips, pc)
        if i >= len(ips) or ips[i] != pc or pc in labels:
            return {}
        start = ips[max(0, i - 16)]
        code = self.anchors.pe.get_data(start, pc - start)
        window = list(self.anchors.disassembler.disasm(code, start))
        if not window or window[-1].address + window[-1].size != pc:
            return {}
        return setters(window, labels)


def score_frame(evidence, shown, sources):
    """Credit a follow-up only when it includes the actual LEA for that location."""
    result = {}
    for slot, (offset, address) in evidence.items():
        if shown.get(slot) is not None:
            result[slot] = "direct" if shown[slot] == offset else "wrong"
        elif any(line["rva"] == address and line["text"].startswith("lea ") for line in sources.get(slot, ())):
            result[slot] = "via_origin"
        else:
            result[slot] = "unresolved"
    for slot, value in shown.items():
        if value is not None and slot not in evidence:
            result[slot] = "no_reference"
    return result
