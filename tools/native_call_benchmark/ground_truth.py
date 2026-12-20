"""Pair stripped Win64 PE call instructions with matching GCC DWARF 5 records."""

import argparse
from bisect import bisect_right
from collections import Counter, defaultdict
from hashlib import sha256
import json
from pathlib import Path
import re
from struct import unpack

from elftools.dwarf.descriptions import describe_form_class
from elftools.dwarf.dwarf_expr import DWARFExprParser
from elftools.elf.elffile import ELFFile
import pefile


INTEGER_REGISTERS = (2, 1, 8, 9)
FLOAT_REGISTERS = (17, 18, 19, 20)
QUALIFIERS = {
    "DW_TAG_const_type", "DW_TAG_restrict_type", "DW_TAG_typedef",
    "DW_TAG_volatile_type", "DW_TAG_atomic_type",
}
POINTERS = {"DW_TAG_pointer_type", "DW_TAG_reference_type", "DW_TAG_rvalue_reference_type"}


def attr(die, name, default=None):
    value = die.attributes.get(f"DW_AT_{name}")
    return default if value is None else value.value


def canonical(die):
    seen = set()
    while die.offset not in seen:
        seen.add(die.offset)
        for name in ("DW_AT_specification", "DW_AT_abstract_origin"):
            if name in die.attributes:
                die = die.get_DIE_from_attribute(name)
                break
        else:
            return die
    raise ValueError(f"Cyclic DWARF references at 0x{die.offset:x}")


def type_of(die):
    seen = set()
    while die.offset not in seen:
        seen.add(die.offset)
        if "DW_AT_type" not in die.attributes:
            return ("void", 0)
        die = canonical(die.get_DIE_from_attribute("DW_AT_type"))
        size = attr(die, "byte_size")
        if die.tag in POINTERS:
            return ("integer", 8 if size is None else size)
        if die.tag == "DW_TAG_enumeration_type":
            return ("integer", size)
        if die.tag == "DW_TAG_base_type":
            encoding = attr(die, "encoding")
            if encoding in (2, 5, 6, 7, 8):
                return ("integer", size)
            if encoding == 4:
                return ("float", size)
        if die.tag not in QUALIFIERS:
            return ("other", size)
    raise ValueError(f"Cyclic type at 0x{die.offset:x}")


def signature(die):
    decl = canonical(die)
    linkage = attr(decl, "linkage_name", attr(decl, "name", b""))
    ret = type_of(decl)
    params = []
    variadic = False
    other_hidden = False
    this = (decl.get_DIE_from_attribute("DW_AT_object_pointer").offset
            if "DW_AT_object_pointer" in decl.attributes else None)
    for child in decl.iter_children():
        if child.tag == "DW_TAG_unspecified_parameters":
            variadic = True
        elif child.tag == "DW_TAG_formal_parameter":
            other_hidden |= bool(attr(child, "artificial")) and child.offset != this
            params.append(type_of(child))
    return dict(
        offset=decl.offset, linkage=linkage.decode(errors="replace"), result=ret,
        params=params, variadic=variadic, other_hidden=other_hidden,
    )


def address_range(die, base):
    low = attr(die, "low_pc")
    high = die.attributes.get("DW_AT_high_pc")
    if low is None or high is None:
        return None
    end = high.value if describe_form_class(high.form) == "address" else low + high.value
    return (low - base, end - base)


def call_target(pe, call):
    code = pe.get_data(call, 5)
    if len(code) == 5 and code[0] == 0xe8:
        return call + 5 + unpack("<i", code[1:])[0]
    return None


def expression(parser, raw):
    try:
        return parser.parse_expr(raw)
    except (KeyError, ValueError, IndexError):
        return []


def direct_value(ops):
    if len(ops) != 1:
        return {}
    op = ops[0]
    literal = re.fullmatch(r"DW_OP_lit(\d+)", op.op_name)
    reg = re.fullmatch(r"DW_OP_breg(\d+)", op.op_name)
    if literal:
        return {"constant": int(literal[1])}
    if re.fullmatch(r"DW_OP_const(?:[1248][su]|[su])", op.op_name):
        return {"constant": op.args[0]}
    if op.op_name == "DW_OP_addr":
        return {"address": op.args[0]}
    if reg and op.args == [0]:
        return {"register": int(reg[1])}
    # Preserve exact object bytes for signed zero and narrow floats.
    # The prototype and its physical location are checked separately.
    if op.op_name == "DW_OP_const_type" and len(op.args) == 2 and len(op.args[1]) in (1, 2, 4, 8):
        return {"typed_bytes": bytes(op.args[1]).hex()}
    return {}


def operand_evidence(die, parser):
    registers, stack = {}, {}
    unsupported, repeated = [], set()
    for child in die.iter_children():
        if child.tag != "DW_TAG_call_site_parameter":
            continue
        location = attr(child, "location", [])
        # The DW_OP_reg0–DW_OP_reg31 encodings occupy opcodes 0x50–0x6f.
        register = location[0] - 0x50 if len(location) == 1 and 0x50 <= location[0] <= 0x6f else None
        if register is None or register in registers:
            # Preserve the original register-only consistency checks.
            unsupported.append(list(location))
            if register is not None:
                continue
            ops = expression(parser, location)
            if len(ops) != 1 or ops[0].op_name != "DW_OP_breg7":
                continue
            offset = ops[0].args[0]
            if offset < 32 or offset % 8:
                continue
            if offset in stack:
                repeated.add(offset)
            stack[offset] = direct_value(expression(parser, attr(child, "call_value", [])))
        else:
            registers[register] = direct_value(expression(parser, attr(child, "call_value", [])))
    for offset in repeated:
        del stack[offset]
    return registers, unsupported, stack


def stack_types(target, parser, stack):
    """Match a concrete callee's fixed CFA slots to caller RSP locations."""
    if not stack or attr(target, "frame_base") != [0x9c]:  # DW_OP_call_frame_cfa
        return {}
    seen, result = set(), {}
    for child in target.iter_children():
        if child.tag != "DW_TAG_formal_parameter":
            continue
        location = attr(child, "location")
        if not isinstance(location, (list, bytes, bytearray)):
            continue  # A location list needs a PC range, not a guessed entry.
        ops = expression(parser, location)
        if len(ops) != 1 or ops[0].op_name != "DW_OP_fbreg":
            continue
        offset = ops[0].args[0]
        if offset not in stack:
            continue
        if offset in seen:
            result.pop(offset, None)
            continue
        seen.add(offset)
        kind, width = type_of(canonical(child))
        if (kind == "integer" and width in (1, 2, 4, 8)) or (kind == "float" and width in (4, 8)):
            result[offset] = kind, width
    return result


def stratum(sig):
    params = sig["params"]
    ret, size = sig["result"]
    if sig["variadic"]:
        return "variadic"
    if sig["other_hidden"] or ret not in ("integer", "float", "void"):
        return "possible_hidden"
    if ret == "float" and size not in (4, 8):
        return "other_types"
    if any(kind not in ("integer", "float") or size not in (1, 2, 4, 8)
           for kind, size in params):
        return "other_types"
    if not params:
        return "zero"
    if len(params) > 4:
        return "stack"
    if ret == "float" or any(kind == "float" for kind, _ in params):
        return "float"
    return "integer"


def verify_text(pe, elf):
    text = next(s for s in pe.sections if s.Name.rstrip(b"\0") == b".text")
    base = pe.OPTIONAL_HEADER.ImageBase
    debug_text = elf.get_section_by_name(".text")
    code = text.get_data()[:text.Misc_VirtualSize]
    if (debug_text is None or debug_text["sh_addr"] != base + text.VirtualAddress
            or code != debug_text.data()):
        raise ValueError("Stripped and DWARF carrier .text sections differ")
    # GNU objcopy can retain a COFF string table for long section names with
    # NumberOfSymbols zero. Resolve those names before checking for debug sections.
    string_table = pe.FILE_HEADER.PointerToSymbolTable + 18 * pe.FILE_HEADER.NumberOfSymbols
    section_names = set()
    for section in pe.sections:
        name = section.Name.rstrip(b"\0")
        if name.startswith(b"/") and name[1:].isdigit():
            offset = string_table + int(name[1:])
            name = pe.__data__[offset:].split(b"\0", 1)[0]
        section_names.add(name)
    if pe.FILE_HEADER.NumberOfSymbols or any(s.startswith(b".debug") for s in section_names):
        raise ValueError("Benchmark requires a stripped analysis input")
    return sha256(code).hexdigest()


def construct(binary, debug):
    pe = pefile.PE(str(binary), fast_load=True)
    if pe.FILE_HEADER.Machine != 0x8664:
        raise ValueError("Benchmark expects x64 PE")
    pe.parse_data_directories([0, 3])
    ranges = {item.struct.BeginAddress: item.struct.EndAddress
              for item in getattr(pe, "DIRECTORY_ENTRY_EXCEPTION", [])}
    exports = {item.address for item in getattr(
        getattr(pe, "DIRECTORY_ENTRY_EXPORT", None), "symbols", []) if not item.forwarder}
    order = sorted(ranges)
    known = set(order) | exports
    funcs = defaultdict(list)
    sites = {}
    ambiguous = set()
    counts = Counter()
    base = pe.OPTIONAL_HEADER.ImageBase
    with debug.open("rb") as handle:
        elf = ELFFile(handle)
        text_hash = verify_text(pe, elf)
        dwarf = elf.get_dwarf_info()
        for cu in dwarf.iter_CUs():
            for die in cu.iter_DIEs():
                if die.tag != "DW_TAG_subprogram":
                    continue
                span = address_range(die, base)
                if span and span[0] in known and span[0] < span[1]:
                    funcs[span[0]].append([span[1], signature(die)])

        for cu in dwarf.iter_CUs():
            parser = DWARFExprParser(cu.structs)
            for die in cu.iter_DIEs():
                if die.tag != "DW_TAG_call_site":
                    continue
                counts["dwarf_call_sites"] += 1
                if attr(die, "call_tail_call"):
                    counts["tail"] += 1
                    continue
                end = attr(die, "call_return_pc", 0) - base
                ip = end - 5
                target = call_target(pe, ip) if ip >= 0 else None
                if target is None:
                    counts["not_e8"] += 1
                    continue
                if target not in funcs or "DW_AT_call_origin" not in die.attributes:
                    counts["unknown_target_signature"] += 1
                    continue
                concrete = die.get_DIE_from_attribute("DW_AT_call_origin")
                sig = signature(concrete)
                own = {k: v for k, v in sig.items() if k != "offset"}
                if not any(sig["offset"] == candidate["offset"] or (sig["linkage"]
                           and {k: v for k, v in candidate.items() if k != "offset"} == own)
                           for _, candidate in funcs[target]):
                    counts["origin_mismatch"] += 1
                    continue
                index = bisect_right(order, ip) - 1
                caller = order[index] if index >= 0 else -1
                if (caller not in funcs or end > ranges[caller]
                        or not any(end <= stop for stop, _ in funcs[caller])):
                    counts["unverified_caller"] += 1
                    continue
                registers, unsupported, stack = operand_evidence(die, parser)
                group = stratum(sig)
                expected = [(INTEGER_REGISTERS if k == "integer" else FLOAT_REGISTERS)[i]
                            for i, (k, _) in enumerate(sig["params"][:4])]
                coherent = not unsupported and set(registers) <= set(expected)
                strict = coherent and set(registers) == set(expected)
                row = dict(caller=caller, target=target, stratum=group, **own,
                           registers=registers, other_locations=unsupported, stack_at_rsp=stack,
                           stack_types=stack_types(concrete, parser, stack),
                           expected_registers=expected, consistent_registers=coherent,
                           strict_registers=strict)
                if ip in sites and row != sites[ip]:
                    ambiguous.add(ip)
                else:
                    sites[ip] = row
    for ip in ambiguous:
        del sites[ip]
    counts["conflicting_dwarf"] = len(ambiguous)
    strata = Counter(row["stratum"] for row in sites.values())
    return dict(text_sha256=text_hash, binary_sha256=sha256(binary.read_bytes()).hexdigest(),
                debug_sha256=sha256(debug.read_bytes()).hexdigest(), gates=counts,
                entries=sorted(known), strata=strata, sites=sites)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("binary", type=Path)
    cli.add_argument("debug", type=Path, help="objcopy -O elf64-x86-64 output of the original PE")
    cli.add_argument("out", type=Path)
    args = cli.parse_args()
    data = construct(args.binary, args.debug)
    args.out.mkdir(parents=True, exist_ok=True)
    label = args.binary.stem
    (args.out / f"{label}.truth.json").write_text(json.dumps(data), encoding="utf-8")
    # All candidates come from public PE metadata. The reference tools do not
    # see which functions or call sites have usable DWARF evidence.
    entries = data["entries"]
    (args.out / f"{label}.entries").write_text(json.dumps(entries), encoding="utf-8")
    print(label, data["strata"], data["gates"], flush=True)


if __name__ == "__main__":
    main()
