"""Measure discovery, call text, register origin and physical CALL from a target RVA."""

from argparse import ArgumentParser
from collections import Counter
from contextlib import contextmanager
from functools import partial
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
from time import perf_counter_ns

from export_dfa_calls import CallAnchors, body, named_export_forms
from frame_arguments import FrameEvidence, enclosing, frame_slots, score_frame, snapshots
from ground_truth import call_target
from operand_values import extra_values, slot_type, stack_origin, visible_operands
from score import REGISTER_SLOT, WRITTEN_SLOT, arguments, call_status, constant_results, display_integer, visible_forms


SLOTS = (("rcx", "ecx"), ("rdx", "edx"), ("r8", "r8d"), ("r9", "r9d"))


def register_reference(site, slot):
    if slot > len(site["expected_registers"]) or slot > len(site["params"]):
        return None
    reg = site["expected_registers"][slot - 1]
    expected = site["registers"].get(str(reg), {}).get("constant")
    kind, width = site["params"][slot - 1]
    if kind != "integer" or expected is None or width not in (1, 2, 4, 8):
        return None
    return expected, width


def origin_literal(site, slot, sources, scope, truncated):
    """Compare only an unambiguous direct write to the requested register."""
    reference = register_reference(site, slot)
    if reference is None:
        return None
    expected, width = reference
    if truncated or len(sources) != 1 or scope != "known predecessor path":
        return "unresolved"
    line = sources[0]["text"].strip()
    dst, low = SLOTS[slot - 1]
    mov = re.fullmatch(rf"(?:mov|movabs) ({dst}|{low}), (0x[0-9A-Fa-f]+|-?[0-9]+)", line)
    if mov:
        value = int(mov[2], 16 if mov[2].startswith("0x") else 10)
        if mov[1] == low:
            value &= 0xffffffff
    elif re.fullmatch(rf"(?:xor|sub) ({dst}|{low}), \1", line):
        value = 0
    else:
        return "unresolved"
    return "correct" if (value - expected) % (1 << (8 * width)) == 0 else "wrong"


def strict(site):
    return bool(site and site["stratum"] == "integer" and site["strict_registers"])


def in_group(site, group):
    return strict(site) if group == "strict" else bool(site and site["stratum"] == group)


def matches(answer, target, names):
    """A repeated target on a page cannot be attributed by text alone."""
    hits = []
    for line in body(answer):
        raw, complete = visible_forms(line)
        if not raw and not complete:
            raw, complete = named_export_forms(line, names)
        hits.extend((kind, None) for dest, kind in raw if dest == target)
        for dest, _, call in complete:
            if dest == target:
                args = arguments(call)
                hits.append(("expression", (dest, args, call)) if args is not None else ("unparsed", None))
    return hits


@contextmanager
def session(executable, binary, encoder):
    with subprocess.Popen([executable, binary, "--session", "--json=v1", "--gpu=off"],
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
        scope = None

        def request(row, command):
            nonlocal scope
            packet = (command + "\n").encode()
            start = perf_counter_ns()
            proc.stdin.write(packet)
            proc.stdin.flush()
            reply = proc.stdout.readline()
            row["ns"].append(perf_counter_ns() - start)
            if not reply:
                raise RuntimeError(f"Session ended on {binary} during {command}")
            row["tokens"].append(sum(len(encoder.encode_ordinary(s.decode())) for s in (packet, reply)))
            answer = json.loads(reply)
            if "error" in answer:
                row["errors"].append([command, answer["error"]])
            if answer.get("scope_ref") == "prev":
                if scope is None:
                    raise ValueError("Missing previous scope")
                answer["scope"] = scope
            if "scope" in answer:
                scope = answer["scope"]
            return answer

        yield request
        proc.stdin.close()
        if proc.wait(timeout=60):
            raise RuntimeError(f"Session failed on {binary}")


def read_operand(ask, row, pc, operand):
    source = ask(f"origin rva:{pc:x},{operand}")
    scope = source.get("scope")
    lines = list(source.get("lines", []))
    while source.get("limited") and len(row["ns"]) < 258:
        source = ask("next")
        lines.extend(source.get("lines", []))
    row["source_rows"] = row.get("source_rows", 0) + len(lines)
    row["truncated"] = row.get("truncated", False) or bool(source.get("limited"))
    return scope, lines


def read_origin(ask, row, pc, slot):
    return read_operand(ask, row, pc, SLOTS[slot][0])


def register_literal(answer, target, names, index):
    """Decide whether to follow up using only the selected row and the requested position."""
    lines = body(answer)
    hits = matches(answer, target, names)
    if len(lines) != 1 or len(hits) != 1:
        return None
    kind, expression = hits[0]
    if expression:
        args = expression[1]
        if index >= len(args) or any((m := WRITTEN_SLOT.match(arg)) and
                                     REGISTER_SLOT.get(m["reg"]) != i for i, arg in enumerate(args)):
            return None
        source, item = "expression", args[index]
    elif kind in ("snapshot", "physical_evidence"):
        # A second write to any alias (including CH/DH) makes the
        # isolated literal insufficient to characterize the final value.
        candidates = [x for x in snapshots(lines[0]) if (m := re.match(r"(\w+)\b", x))
                      and enclosing(m[1]) == SLOTS[index][0]]
        if len(candidates) != 1 or not WRITTEN_SLOT.match(candidates[0]):
            return None
        source, item = "physical", candidates[0]
    else:
        return None
    # The reference width is withheld until scoring. A dword write
    # establishes the high half too. A byte or word write does not.
    value = display_integer(item, 64)
    # An unqualified negative literal can represent either a signed
    # argument or a value written through the 32-bit register alias.
    # Only an explicit full or dword destination fixes the high half.
    return (source, value) if value is not None and 0 <= value < (1 << 64) else None


def register_score(site, slot, direct):
    reference = register_reference(site, slot)
    if reference is None:
        return "no_reference"
    expected, width = reference
    return "wrong" if (direct[1] - expected) % (1 << (8 * width)) else "correct"


def stack_query(ask, row, answer, names, width, follow_store=False):
    """Only the requested position, width and public response may guide the follow-up."""
    i = row["slot"] - 1
    row["bits"] = width
    hits = matches(answer, row["target"], names)
    lines = body(answer)
    if len(hits) == len(lines) == 1:
        shown = visible_operands(hits[0][1], lines[0]).get(i)
        if shown:
            source, bits, value = shown
            if bits == width or (bits > width and source == "physical"):
                return source, value % (1 << width), True
    operand = f"mem{width}[rsp+{8*i}]"
    scope, lines = read_operand(ask, row, row["pc"], operand)
    reply = dict(scope=scope or "", lines=lines, limited=row["truncated"])
    if follow_store and not row["truncated"] and len(lines) == 1 and "earlier source unresolved" in (scope or ""):
        store = re.fullmatch(r"mov \[rsp(?:\+0x[0-9a-fA-F]+)?\], (\w+)", lines[0]["text"])
        if store and enclosing(store[1]) and "rva" in lines[0]:
            # Count the additional dialogue. The original store remains
            # the sole evidence used for the stack constant score.
            row["follow_store"] = store[1]
            read_operand(ask, row, lines[0]["rva"], store[1])
    return "origin", *stack_origin(reply, operand, width)


def score_stack(row, site, result):
    i = row["slot"] - 1
    row["has_slot"] = i < len(site["params"]) and slot_type(site, i)[1] * 8 == row["bits"]
    if not row["has_slot"]:
        return
    source, value, definite = result
    expected = extra_values(site).get(i)
    row["stack_source"] = source
    if expected is None:
        status = "no_reference"
    elif value is None or (source == "expression" and row["status"] != "correct"):
        status = "unresolved"
    elif value != expected:
        status = "wrong"
    else:
        status = "correct" if definite else "path"
    row["stack_value"] = status


def frame_queries(ask, row, pc, text, names):
    hits = matches(text, row["target"], names)
    lines = body(text)
    shown = frame_slots(hits, snapshots(lines[0])) if len(lines) == 1 else {}
    sources = {i: read_origin(ask, row, pc, i)[1] for i, value in shown.items() if value is None}
    row["frame_slots"] = shown
    return shown, sources


def measure(executable, binary, truth, encoder, route, rank=1, slot=1, group="strict", bits=None,
            follow_store=False, caller=False):
    data = json.loads(truth.read_bytes())
    if route == "value" and (group != "strict" or not 1 <= slot <= len(SLOTS) or bits is not None):
        raise ValueError("Register values require --group strict and --slot 1 to 4 without --bits")
    stacked = route != "frame" and slot > len(SLOTS)
    if stacked and (group != "stack" or bits not in (8, 16, 32, 64)):
        raise ValueError("Stack positions require --group stack and an explicit --bits width")
    if stacked and any("stack_at_rsp" not in s or "stack_types" not in s for s in data["sites"].values()):
        raise ValueError(f"Regenerate {truth} with stack locations")
    if sha256(binary.read_bytes()).hexdigest() != data["binary_sha256"]:
        raise ValueError(f"Wrong binary for {truth}")
    anchors = CallAnchors(binary, unique_names=True)
    frames = FrameEvidence(anchors) if route == "frame" else None
    writes = FrameEvidence(anchors) if route == "value" else None
    sites = data["sites"]
    # No caller or instruction address goes into discovery or selection.
    targets = sorted({s["target"] for s in sites.values() if in_group(s, group)})
    results = []
    with session(executable, binary, encoder) as request:
        for target in targets:
            row = dict(file=binary.name, target=target, rank=rank, slot=None if frames else slot, tokens=[], ns=[], errors=[],
                       status="no_xref")
            results.append(row)

            ask = partial(request, row)
            if caller:
                suffix = f",{rank}" if rank != 1 else ""
                text = ask(f"explain caller:rva:{target:x}{suffix} 1")
                row["coverage"] = text.get("coverage")
                ins = text.get("call", {})
                if "rva" not in ins:
                    if rank > 1:
                        row["status"] = "no_such_rank"
                    continue
                pc = row["pc"] = ins["rva"]
            else:
                refs = ask(f"xref call:rva:{target:x} {rank}")
                row["coverage"] = refs.get("coverage")
                if not refs.get("lines"):
                    continue
                if len(refs["lines"]) < rank:
                    row["status"] = "no_such_rank"
                    continue
                pc = row["pc"] = refs["lines"][rank - 1]["rva"]
                text = ask(f"explain @{rank}" if route == "page" else f"explain call:@{rank} 1")
            if frames:
                shown, trails = frame_queries(ask, row, pc, text, anchors.export_names)
            elif stacked:
                stack = stack_query(ask, row, text, anchors.export_names, bits, follow_store)
            else:
                direct = register_literal(text, target, anchors.export_names, slot - 1) if route == "value" else None
                if direct is None:
                    scope, sources = read_origin(ask, row, pc, slot - 1)
                if route == "value":
                    row["register_source"] = direct[0] if direct else "origin"
            if not caller:
                assembly = ask(f"asm rva:{pc:x} 1")
                ins = next(iter(assembly.get("lines", [])), {})

            # Use compiler site information only after all queries have completed.
            if (call_target(anchors.pe, pc) != target or ins.get("rva") != pc
                    or not re.match(r"call\s", ins.get("text", ""))):
                row["status"] = "unverified_call"
                continue
            row["verified"] = True
            if writes and direct is not None:
                literal = writes.literal_at(pc, slot - 1)
                row["register_write"] = ("unresolved" if literal is None else
                                         "correct" if literal == direct[1] else "wrong")
            site = sites.get(str(pc))
            row["strict"] = strict(site) and site["target"] == target
            row["in_group"] = in_group(site, group) and site["target"] == target
            hits = matches(text, target, anchors.export_names)
            row["status"] = "ambiguous" if hits else "unmatched"
            if len(hits) == 1:
                row["status"] = hits[0][0]
            if row["in_group"]:
                visible = [hits[0][1]] if len(hits) == 1 and hits[0][1] is not None else []
                if visible:
                    record = ("ok", {}, {pc: visible}, {}, {})
                    row["status"], _ = call_status(record, pc, site, "dfa")
                row["constants"] = list(constant_results(visible, site))
                if frames:
                    reference = frames.for_call(site["caller"], pc)
                    row["frames"] = score_frame(reference, shown, trails)
                    continue
                if stacked:
                    score_stack(row, site, stack)
                    continue
                row["has_slot"] = (slot <= len(site["expected_registers"]) and slot <= len(site["params"])
                                   and site["params"][slot - 1][0] == "integer")
                if row["has_slot"]:
                    if direct is None:
                        row["origin_literal"] = origin_literal(site, slot, sources, scope, row["truncated"])
                    if route == "value":
                        row["register_value"] = (register_score(site, slot, direct) if direct else
                                                 row["origin_literal"] or "no_reference")
    return results


def summary(rows):
    rank = (len(rows) * 95 + 99) // 100 - 1
    times = sorted(sum(r["ns"]) for r in rows)
    tokens = sorted(sum(r["tokens"]) for r in rows)
    return dict(tasks=len(rows), requests=sum(len(r["ns"]) for r in rows),
                verified=sum(bool(r.get("verified")) for r in rows),
                source_nonempty=sum(bool(r.get("source_rows")) for r in rows),
                origin_constants=Counter(r["origin_literal"] for r in rows if r.get("origin_literal")),
                truncated=sum(bool(r.get("truncated")) for r in rows),
                errors=sum(len(r["errors"]) for r in rows), status=Counter(r["status"] for r in rows),
                constants=Counter(s for r in rows for _, s in r.get("constants", [])),
                tokens=sum(tokens), p95_tokens=tokens[rank] if rows else None,
                total_ms=sum(times)/1e6, p95_ms=times[rank]/1e6 if rows else None)


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("executable", type=Path)
    cli.add_argument("--route", choices=("page", "row", "frame", "value"), default="row")
    cli.add_argument("--group", choices=("strict", "stack"), default="strict")
    cli.add_argument("--rank", type=int, default=1, help="One-based index in the xref reply")
    cli.add_argument("--caller", action="store_true", help="Select a direct caller with its instruction and body in one request")
    cli.add_argument("--slot", type=int, choices=range(1, 13), default=1, help="Win64 argument position")
    cli.add_argument("--bits", type=int, choices=(8, 16, 32, 64), help="Physical width for positions 5 to 12")
    cli.add_argument("--follow-store", action="store_true",
                     help="Count an extra register origin for an unresolved single stack MOV")
    cli.add_argument("--pair", nargs=2, action="append", type=Path, required=True, metavar=("DLL", "TRUTH"))
    cli.add_argument("--out", type=Path, help="Write per-target metrics as JSONL")
    args = cli.parse_args()
    if args.rank < 1:
        cli.error("--rank must be positive")
    if args.caller and args.route == "page":
        cli.error("--caller uses a selected row or frame")
    if args.route == "value" and (args.group != "strict" or args.slot > 4 or args.bits):
        cli.error("Register values require --group strict and --slot 1 to 4 without --bits")
    if args.slot > 4 and args.route != "frame":
        if args.group != "stack" or not args.bits:
            cli.error("Positions 5 to 12 require --group stack and --bits")
    elif args.bits:
        cli.error("--bits applies only to stack positions on the row and page routes")
    if args.follow_store and not args.bits:
        cli.error("--follow-store requires a stack position and --bits")
    import tiktoken
    encoder = tiktoken.get_encoding("o200k_base")
    rows = []
    for binary, truth in args.pair:
        rows.extend(measure(args.executable.resolve(), binary, truth, encoder, args.route, args.rank, args.slot,
                            args.group, args.bits, args.follow_store, args.caller))
    if not rows:
        raise ValueError(f"No targets in group {args.group}")
    if args.out:
        with args.out.open("w", encoding="utf-8") as out:
            for row in rows:
                print(json.dumps(row), file=out)
    result = dict(route=args.route, rank=args.rank, slot=None if args.route == "frame" else args.slot, all=summary(rows))
    if args.caller:
        result["caller"] = True
    result[args.group] = summary([r for r in rows if r.get("in_group")])
    if args.route == "frame":
        result["frames"] = Counter(v for r in rows for v in r.get("frames", {}).values())
    else:
        result[args.group + "_slot"] = summary([r for r in rows if r.get("has_slot")])
        if args.route == "value":
            result["register_writes"] = Counter(r["register_write"] for r in rows if "register_write" in r)
            result["register_values"] = Counter(r["register_source"] + "_" + r["register_value"]
                                                for r in rows if "register_value" in r)
        if args.bits:
            result["bits"] = args.bits
            if args.follow_store:
                result["store_followups"] = sum("follow_store" in r for r in rows)
            result["stack_values"] = Counter(r["stack_source"] + "_" + r["stack_value"]
                                             for r in rows if "stack_value" in r)
    print(json.dumps(result))


if __name__ == "__main__":
    main()
