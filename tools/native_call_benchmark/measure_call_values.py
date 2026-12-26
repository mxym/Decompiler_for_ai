"""Ask about compiler-known Win64 operands with one row, then only missing origins."""

from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re

from export_dfa_calls import CallAnchors, body
from ground_truth import INTEGER_REGISTERS, call_target
from measure_call_lookup import SLOTS, matches, origin_literal, session, strict
from frame_arguments import enclosing, snapshots
from operand_values import FLOAT, extra_values, float_bits, slot_type, stack_origin, visible_operands
from score import REGISTER_SLOT, WRITTEN_SLOT, call_status, display_integer


def physical_inputs(line):
    by_slot = {}
    for item in snapshots(line):
        match = WRITTEN_SLOT.match(item)
        index = REGISTER_SLOT.get(match["reg"]) if match else None
        if index is not None:
            by_slot[index] = None if index in by_slot else item
    return by_slot


# DWARF register numbers on x86-64, independent of the Win64 argument order.
GPRS = ("rax", "rdx", "rcx", "rbx", "rsi", "rdi", "rbp", "rsp") + tuple(f"r{i}" for i in range(8, 16))


def source_references(site, kind):
    if site["stratum"] not in ("integer", "stack", "float"):
        return {}
    positions = {}
    for i, (group, size) in enumerate(site["params"][:4]):
        if group != "integer":
            continue
        reg = INTEGER_REGISTERS[i]
        value = site["registers"].get(str(reg), {}).get(kind)
        if kind == "address" and value is not None and size == 8:
            positions[i] = value
        elif kind == "register" and value in range(len(GPRS)) and value != reg:
            positions[i] = GPRS[value]
    return positions


def measure_sources(request, row, answer, names, kind, expected, image_base):
    """Measure first-row evidence and charge one real origin query per missing location."""
    hits = matches(answer, row["target"], names)
    lines = body(answer)
    fields = {}
    if len(hits) == 1 and len(lines) == 1:
        form = hits[0][1]
        fields = dict(enumerate(form[1][:4])) if form else physical_inputs(lines[0])
    for i, reference in expected.items():
        reg = SLOTS[i][0]
        value = fields.get(i) or ""
        if kind == "register":
            missing = not value or enclosing(value) == reg
            rhs = value.rsplit("=", 1)[-1]
            got = enclosing(rhs[4:-1] if rhs.startswith("u32(") and rhs.endswith(")") else rhs)
        else:
            addr = re.fullmatch(rf"(?:{reg}=)?image\+0x([0-9a-fA-F]+)", value)
            missing = not addr
            got = image_base + int(addr[1], 16) if addr else None
        if missing:
            request(row, f"origin rva:{row['pc']:x},{reg}")
            row["slots"].append([i + 1, "origin", "requested"])
        else:
            # Another register can hold the same value. Report syntactic
            # agreement separately from semantic correctness.
            status = "match" if got == reference else "expression" if got is None else "different"
            row["slots"].append([i + 1, "direct", status])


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
        by_slot = physical_inputs(lines[0])
    results = {}
    for i, (kind, width) in enumerate(site["params"][:4]):
        if kind != "integer" or not by_slot.get(i):
            continue
        n = display_integer(by_slot[i], 8 * width)
        if n is not None:
            results[i] = ("expression" if expression else "physical", n)
    return results


def extra_direct(answer, pc, site, names):
    hits = matches(answer, site["target"], names)
    lines = body(answer)
    if len(hits) != 1 or len(lines) != 1:
        return {}
    expression = hits[0][1]
    if expression:
        state, _ = call_status(("ok", {}, {pc: [expression]}, {}, {}), pc, site, "dfa")
        if state != "correct":
            return {}
    return visible_operands(expression, lines[0])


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


def measure(executable, binary, truth, encoder, extra=False, follow_stack=False, source_kind=None):
    data = json.loads(truth.read_bytes())
    if sha256(binary.read_bytes()).hexdigest() != data["binary_sha256"]:
        raise ValueError(f"Wrong binary for {truth}")
    if extra and any("stack_at_rsp" not in site or "stack_types" not in site for site in data["sites"].values()):
        raise ValueError(f"Regenerate {truth} with stack locations before using --extra")
    anchors = CallAnchors(binary, unique_names=True)
    results = []
    with session(executable, binary, encoder) as request:
        for key, site in sorted(data["sites"].items(), key=lambda pair: int(pair[0])):
            if source_kind:
                todo = source_references(site, source_kind)
            elif extra:
                todo = extra_values(site)
            elif strict(site):
                todo = {i: site["registers"][str(reg)]["constant"]
                        for i, reg in enumerate(site["expected_registers"])
                        if "constant" in site["registers"][str(reg)]}
            else:
                continue
            if not todo:
                continue
            pc = int(key)
            if call_target(anchors.pe, pc) != site["target"]:
                raise ValueError(f"Wrong call target for {binary} at {pc:x}")
            row = dict(file=binary.name, pc=pc, target=site["target"], tokens=[], ns=[], errors=[], slots=[])
            answer = request(row, f"explain call:rva:{pc:x} 1")
            if source_kind:
                measure_sources(request, row, answer, anchors.export_names, source_kind, todo,
                                anchors.pe.OPTIONAL_HEADER.ImageBase)
                results.append(row)
                continue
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
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument("--extra", action="store_true",
                      help="Measure recorded Win64 XMM and stack constants from extended truth files")
    mode.add_argument("--source", choices=("register", "address"),
                      help="Measure first-row sources and the actual cost of asking for missing origins")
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
        rows.extend(measure(args.executable.resolve(), binary, truth, encoder, args.extra, args.follow_stack,
                            args.source))
    if not rows:
        raise ValueError("No compiler-known Win64 values for the selected group")
    if args.out:
        with args.out.open("w", encoding="utf-8") as out:
            for row in rows:
                print(json.dumps(row), file=out)
    report = summary(rows)
    if args.source:
        report["source"] = args.source
        report["first_tokens"] = sum(row["tokens"][0] for row in rows)
    if args.extra:
        report["groups"] = target_scores(rows)
    print(json.dumps(report))


if __name__ == "__main__":
    main()
