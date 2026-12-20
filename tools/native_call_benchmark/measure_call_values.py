"""Ask about compiler-known Win64 operands with one row, then only missing origins."""

from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
import json
import math
from pathlib import Path
import re
from struct import pack

from export_dfa_calls import CallAnchors, body
from ground_truth import call_target
from measure_call_lookup import SLOTS, matches, origin_literal, session, strict
from score import (C_COMMENTS, REGISTER_SLOT, WRITTEN_SLOT, arguments, call_status,
                   display_integer, expression_args)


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


def values(answer, pc, site, names):
    """Decode without consulting expected constants. Ambiguity requires a follow-up."""
    target = site["target"]
    hits = matches(answer, target, names)
    lines = body(answer)
    if len(hits) != 1 or len(lines) != 1:
        return {}
    expression = hits[0][1]
    if expression:
        state, _ = call_status(("ok", {}, {pc: [expression]}, {}, {}), pc, site, "dfa")
        if state != "correct":
            return {}
        by_slot = dict(enumerate(expression[1]))
    else:
        by_slot = {}
        for item in snapshots(lines[0]):
            match = WRITTEN_SLOT.match(item)
            index = REGISTER_SLOT.get(match["reg"]) if match else None
            if index is not None:
                by_slot[index] = None if index in by_slot else item
    results = {}
    for i, (kind, width) in enumerate(site["params"][:4]):
        if kind != "integer" or not by_slot.get(i):
            continue
        n = display_integer(by_slot[i], 8 * width)
        if n is not None:
            results[i] = ("expression" if expression else "physical", n)
    return results


def slot_type(site, index):
    # An optimized private clone can omit a formal. An exact CFA slot
    # in the concrete target takes precedence over the source ordinal.
    return site.get("stack_types", {}).get(str(8 * index), site["params"][index])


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


def extra_direct(answer, pc, site, names):
    hits = matches(answer, site["target"], names)
    lines = body(answer)
    if len(hits) != 1 or len(lines) != 1:
        return {}
    expression = hits[0][1]
    chunks = []
    if expression:
        state, _ = call_status(("ok", {}, {pc: [expression]}, {}, {}), pc, site, "dfa")
        if state != "correct":
            return {}
        chunks = list(enumerate(expression[1]))
    else:
        chunks = [(None, text) for text in snapshots(lines[0])]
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


def vector_origin(reply, reg, width):
    lines = reply.get("lines", [])
    scope = reply.get("scope", "")
    if reply.get("limited") or len(lines) != 1 or scope != f"{reg}; known predecessor path":
        return None
    # The source instruction either zeroes the lane or reads the scalar
    # from an image address. A composite expression needs more evidence.
    text = lines[0]["text"]
    match = re.fullmatch(rf".+ ; (?:{re.escape(reg)}|image\+0x[0-9a-f]+) = ({FLOAT})", text)
    if match:
        return float_bits(match[1], width)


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


def measure_extra(request, row, answer, site, names, todo, follow_stack=False):
    direct = extra_direct(answer, row["pc"], site, names)
    row["kinds"] = []
    for i, expected in todo.items():
        kind, size = slot_type(site, i)
        if (kind, size) != tuple(site["params"][i]):
            row.setdefault("concrete_slots", []).append(i + 1)
        row["kinds"].append("xmm" if i < 4 else "stack_" + kind)
        width = size * 8
        if i in direct:
            source, bits, got = direct[i]
            if bits < width:
                status = "narrow"
            elif bits > width and source == "expression":
                status = "wide"
            else:
                status = "correct" if got % (1 << width) == expected else "wrong"
        elif i < 4:
            source = "origin"
            reg = f"xmm{i}.f{width}"
            reply = request(row, f"origin rva:{row['pc']:x},{reg}")
            got = vector_origin(reply, reg, width)
            status = "unresolved" if got is None else "correct" if got == expected else "wrong"
        elif follow_stack:
            source = "stack_origin"
            operand = f"mem{width}[rsp+{8*i}]"
            reply = request(row, f"origin rva:{row['pc']:x},{operand}")
            got, definite = stack_origin(reply, operand, width)
            if got is None:
                status = "unresolved"
            elif got != expected:
                status = "wrong"
            else:
                status = "correct" if definite else "path"
        else:
            source, status = "stack", "unresolved"
        row["slots"].append([i + 1, source, status])


def target_scores(rows):
    """Each target in each binary contributes equal weight within its class."""
    groups = {}
    for row in rows:
        key = row["file"], row["target"]
        for group, (_, source, status) in zip(row["kinds"], row["slots"]):
            scores = groups.setdefault(group, {}).setdefault(key, Counter())
            scores["n"] += 1
            scores[status] += 1
            scores["direct"] += status == "correct" and source in ("expression", "physical")
    return {group: dict(targets=len(counts),
                        direct=sum(c["direct"] / c["n"] for c in counts.values()) / len(counts),
                        correct=sum(c["correct"] / c["n"] for c in counts.values()) / len(counts),
                        counts=sum((c for c in counts.values()), Counter()))
            for group, counts in groups.items()}


def measure(executable, binary, truth, encoder, extra=False, follow_stack=False):
    data = json.loads(truth.read_bytes())
    if sha256(binary.read_bytes()).hexdigest() != data["binary_sha256"]:
        raise ValueError(f"Wrong binary for {truth}")
    if extra and any("stack_at_rsp" not in site or "stack_types" not in site for site in data["sites"].values()):
        raise ValueError(f"Regenerate {truth} with stack locations before using --extra")
    anchors = CallAnchors(binary, unique_names=True)
    results = []
    with session(executable, binary, encoder) as request:
        for key, site in sorted(data["sites"].items(), key=lambda pair: int(pair[0])):
            if not extra and not strict(site):
                continue
            todo = extra_values(site) if extra else {i: site["registers"][str(reg)]["constant"]
                    for i, reg in enumerate(site["expected_registers"])
                    if "constant" in site["registers"][str(reg)]}
            if not todo:
                continue
            pc = int(key)
            if call_target(anchors.pe, pc) != site["target"]:
                raise ValueError(f"Wrong call target for {binary} at {pc:x}")
            row = dict(file=binary.name, pc=pc, target=site["target"], tokens=[], ns=[], errors=[], slots=[])
            answer = request(row, f"explain call:rva:{pc:x} 1")
            if extra:
                measure_extra(request, row, answer, site, anchors.export_names, todo, follow_stack)
                results.append(row)
                continue
            direct = values(answer, pc, site, anchors.export_names)
            for i, expected in todo.items():
                if i in direct:
                    source, got = direct[i]
                    width = 8 * site["params"][i][1]
                    status = "wrong" if (got - expected) % (1 << width) else "correct"
                else:
                    source = "origin"
                    reply = request(row, f"origin rva:{pc:x},{SLOTS[i][0]}")
                    status = origin_literal(site, i + 1, reply.get("lines", []), reply.get("scope"),
                                            reply.get("limited"))
                row["slots"].append([i + 1, source, status])
            results.append(row)
    return results


def summary(rows):
    timings = sorted(sum(r["ns"]) for r in rows)
    tokens = sorted(sum(r["tokens"]) for r in rows)
    rank = (len(rows) * 95 + 99) // 100 - 1
    counts = Counter(f"{source}_{status}" for r in rows for _, source, status in r["slots"])
    return dict(calls=len(rows), requests=sum(len(r["ns"]) for r in rows),
                errors=sum(len(r["errors"]) for r in rows), values=counts,
                tokens=sum(tokens), p95_tokens=tokens[rank] if rows else None,
                total_ms=sum(timings)/1e6, p95_ms=timings[rank]/1e6 if rows else None)


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("executable", type=Path)
    cli.add_argument("--pair", nargs=2, action="append", type=Path, required=True, metavar=("DLL", "TRUTH"))
    cli.add_argument("--extra", action="store_true",
                     help="Measure recorded Win64 XMM and stack constants from extended truth files")
    cli.add_argument("--follow-stack", action="store_true",
                     help="With --extra, ask about missing values using physical stack operands")
    cli.add_argument("--out", type=Path, help="Write per-call metrics as JSONL")
    args = cli.parse_args()
    if args.follow_stack and not args.extra:
        cli.error("--follow-stack requires --extra")
    import tiktoken
    encoder = tiktoken.get_encoding("o200k_base")
    rows = []
    for binary, truth in args.pair:
        rows.extend(measure(args.executable.resolve(), binary, truth, encoder, args.extra, args.follow_stack))
    if not rows:
        raise ValueError("No compiler-known Win64 values for the selected group")
    if args.out:
        with args.out.open("w", encoding="utf-8") as out:
            for row in rows:
                print(json.dumps(row), file=out)
    report = summary(rows)
    if args.extra:
        report["groups"] = target_scores(rows)
    print(json.dumps(report))


if __name__ == "__main__":
    main()
