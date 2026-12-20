"""Win64 scalar operand decoding shared by value and lookup measurements."""

import math
import re
from struct import pack

from frame_arguments import snapshots
from score import display_integer


def slot_type(site, index):
    # An optimized private clone can omit a formal. An exact CFA slot
    # in the concrete target takes precedence over the source ordinal.
    return site.get("stack_types", {}).get(str(8 * index), site["params"][index])


def audit_operands(rows, site):
    """Audit explicit Win64 operands separately from target and arity.

    A narrow load can be the only part used by the callee. Source type
    differences are review candidates, never score adjustments.
    """
    for i in range(len(site["params"])):
        kind, size = slot_type(site, i)
        issues = set()
        visible = False
        for _, args, _ in rows:
            if i >= len(args):
                continue
            value = args[i].strip()
            if i < 4:
                reg = re.fullmatch(r"xmm(\d+)\.f(32|64)(?:=.*)?", value)
                literal = re.fullmatch(r"f(32|64)\([^()]+\)", value)
                if not (reg or literal):
                    continue
                visible = True
                if reg and int(reg[1]) != i:
                    issues.add("xmm_position")
                if kind != "float":
                    issues.add("xmm_type")
                elif size and int(reg[2] if reg else literal[1]) != size * 8:
                    issues.add("xmm_precision")
            else:
                scalar = re.fullmatch(r"f(32|64)\([^()]+\)", value)
                if scalar:
                    visible = True
                    if kind != "float":
                        issues.add("stack_type")
                    elif size and int(scalar[1]) != size * 8:
                        issues.add("stack_precision")
                    continue
                loc = re.fullmatch(r"mem(8|16|32|64)\[rsp\+(\d+)\](?:=.*)?", value)
                literal = re.fullmatch(r"u(8|16|32|64)\([^()]+\)", value)
                if not (loc or literal):
                    continue
                visible = True
                if loc and int(loc[2]) != i * 8:
                    issues.add("stack_position")
                if size and int((loc or literal)[1]) < size * 8:
                    issues.add("stack_narrow")
        if visible:
            yield i, sorted(issues)


def extra_values(site):
    """Return exact bits for a recorded register or outgoing RSP slot."""
    if site["stratum"] not in ("stack", "float"):
        return {}
    result = {}
    for i in range(len(site["params"])):
        kind, width = slot_type(site, i)
        if i < 4:
            if kind != "float" or [0x50 + 17 + i] in site.get("other_locations", ()):
                continue
            evidence = site["registers"].get(str(17 + i), {})
        else:
            evidence = site.get("stack_at_rsp", {}).get(str(8 * i), {})
        if kind == "integer" and "constant" in evidence:
            result[i] = evidence["constant"] % (1 << (8 * width))
        elif "typed_bytes" in evidence:
            raw = bytes.fromhex(evidence["typed_bytes"])
            if len(raw) == width:
                result[i] = int.from_bytes(raw, "little")
    return result


FLOAT = r"[+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?"
STACK_WRITE = re.compile(r"mem(8|16|32|64)\[rsp\+(\d+)\]=(.*)")
VECTOR_WRITE = re.compile(r"xmm([0-3])(?:\.f(32|64))?=(.*)")


def float_bits(text, bits):
    if not re.fullmatch(FLOAT, text):
        return None
    try:
        number = float(text)
        if math.isfinite(number):
            return int.from_bytes(pack("<f" if bits == 32 else "<d", number), "little")
    except (ValueError, OverflowError):
        return None


def explicit_bits(text):
    """Do not choose a literal's width or interpretation to match the answer."""
    if match := re.fullmatch(r"f(32|64)\((.*)\)", text):
        width = int(match[1])
        number = float_bits(match[2], width)
        if number is not None:
            return width, number
    if match := re.fullmatch(r"[iu](8|16|32|64)\((.*)\)", text):
        width = int(match[1])
        number = display_integer(match[2])
        if number is not None:
            return width, number % (1 << width)


def visible_operands(expression, line):
    """Read one call row without access to reference types or constants."""
    chunks = enumerate(expression[1]) if expression else ((None, text) for text in snapshots(line))
    result = {}
    for index, text in chunks:
        text = text.strip()
        source = "expression"
        if match := STACK_WRITE.fullmatch(text):
            source = "physical"
            offset = int(match[2])
            if offset < 32 or offset % 8 or index not in (None, offset // 8):
                continue
            index = offset // 8
            bits = explicit_bits(f"u{match[1]}({match[3]})")
        elif match := VECTOR_WRITE.fullmatch(text):
            source = "physical"
            if index not in (None, int(match[1])):
                continue
            index = int(match[1])
            bits = explicit_bits(f"f{match[2]}({match[3]})") if match[2] else (
                (128, 0) if match[3] == "0" else None)
        elif index is not None:
            bits = explicit_bits(text)
        else:
            continue
        result[index] = (source, *bits) if bits and index not in result else None
    return {i: val for i, val in result.items() if val}


def stack_origin(reply, operand, width):
    lines = reply.get("lines", [])
    if len(lines) != 1 or reply.get("limited"):
        return None, False
    scope = reply.get("scope", "")
    expected = operand + "; known predecessor path"
    if scope != expected and not scope.startswith(expected + "; "):
        return None, False
    if match := re.fullmatch(r"(u(?:8|16|32|64)\([^)]+\))(?: ; from \+0x[0-9a-f]+)?", lines[0]["text"]):
        value = explicit_bits(match[1])
        if value and value[0] == width:
            return value[1], scope == expected
    return None, False
