"""Ask about compiler-known Win64 operands with one row, then only missing origins."""

from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re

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


def measure(executable, binary, truth, encoder):
    data = json.loads(truth.read_bytes())
    if sha256(binary.read_bytes()).hexdigest() != data["binary_sha256"]:
        raise ValueError(f"Wrong binary for {truth}")
    anchors = CallAnchors(binary, unique_names=True)
    results = []
    with session(executable, binary, encoder) as request:
        for key, site in sorted(data["sites"].items(), key=lambda pair: int(pair[0])):
            if not strict(site):
                continue
            todo = {i: site["registers"][str(reg)]["constant"]
                    for i, reg in enumerate(site["expected_registers"])
                    if "constant" in site["registers"][str(reg)]}
            if not todo:
                continue
            pc = int(key)
            if call_target(anchors.pe, pc) != site["target"]:
                raise ValueError(f"Wrong call target for {binary} at {pc:x}")
            row = dict(file=binary.name, pc=pc, target=site["target"], tokens=[], ns=[], errors=[], slots=[])
            answer = request(row, f"explain call:rva:{pc:x} 1")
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
    cli.add_argument("--out", type=Path, help="Write per-call metrics as JSONL")
    args = cli.parse_args()
    import tiktoken
    encoder = tiktoken.get_encoding("o200k_base")
    rows = []
    for binary, truth in args.pair:
        rows.extend(measure(args.executable.resolve(), binary, truth, encoder))
    if not rows:
        raise ValueError("No strict Win64 calls with compiler-known integer values")
    if args.out:
        with args.out.open("w", encoding="utf-8") as out:
            for row in rows:
                print(json.dumps(row), file=out)
    print(json.dumps(summary(rows)))


if __name__ == "__main__":
    main()
