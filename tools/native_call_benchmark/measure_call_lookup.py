"""Measure discovery, call text, RCX origin and physical CALL from a target RVA."""

from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
from time import perf_counter_ns

import tiktoken
from export_dfa_calls import CallAnchors, body, named_export_forms
from ground_truth import call_target
from score import arguments, call_status, constant_results, visible_forms


def strict(site):
    return bool(site and site["stratum"] == "integer" and site["strict_registers"])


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


def measure(executable, binary, truth, encoder, route):
    data = json.loads(truth.read_bytes())
    if sha256(binary.read_bytes()).hexdigest() != data["binary_sha256"]:
        raise ValueError(f"Wrong binary for {truth}")
    anchors = CallAnchors(binary, unique_names=True)
    sites = data["sites"]
    # No caller or instruction address goes into discovery or selection.
    targets = sorted({s["target"] for s in sites.values() if strict(s)})
    results = []
    with subprocess.Popen([executable, binary, "--session-compact", "--gpu=off"],
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
        for target in targets:
            row = dict(file=binary.name, target=target, tokens=[], ns=[], errors=[], status="no_xref")
            results.append(row)

            def ask(command):
                request = (command + "\n").encode()
                start = perf_counter_ns()
                proc.stdin.write(request)
                proc.stdin.flush()
                reply = proc.stdout.readline()
                row["ns"].append(perf_counter_ns() - start)
                row["tokens"].append(sum(len(encoder.encode_ordinary(s.decode())) for s in (request, reply)))
                answer = json.loads(reply)
                if "error" in answer:
                    row["errors"].append([command, answer["error"]])
                return answer

            refs = ask(f"xref call:rva:{target:x} 1")
            if not refs.get("lines"):
                continue
            pc = row["pc"] = refs["lines"][0]["rva"]
            text = ask("explain call:@1 1" if route == "row" else "explain @1")
            source = ask(f"origin rva:{pc:x},rcx")
            sources = list(source.get("lines", []))
            while source.get("limited") and len(row["ns"]) < 258:
                source = ask("next")
                sources.extend(source.get("lines", []))
            row["source_rows"] = len(sources)
            row["truncated"] = bool(source.get("limited"))
            assembly = ask(f"asm rva:{pc:x} 1")

            # Use compiler site information only after all queries have completed.
            ins = next(iter(assembly.get("lines", [])), {})
            if (call_target(anchors.pe, pc) != target or ins.get("rva") != pc
                    or not re.match(r"call\s", ins.get("text", ""))):
                row["status"] = "unverified_call"
                continue
            row["verified"] = True
            site = sites.get(str(pc))
            row["strict"] = strict(site) and site["target"] == target
            hits = matches(text, target, anchors.export_names)
            row["status"] = "ambiguous" if hits else "unmatched"
            if len(hits) == 1:
                row["status"] = hits[0][0]
            if row["strict"]:
                visible = [hits[0][1]] if len(hits) == 1 and hits[0][1] is not None else []
                if visible:
                    record = ("ok", {}, {pc: visible}, {}, {})
                    row["status"], _ = call_status(record, pc, site, "dfa")
                row["constants"] = list(constant_results(visible, site))
        proc.stdin.close()
        if proc.wait(timeout=60):
            raise RuntimeError(f"Session failed on {binary}")
    return results


def summary(rows):
    rank = (len(rows) * 95 + 99) // 100 - 1
    times = sorted(sum(r["ns"]) for r in rows)
    tokens = sorted(sum(r["tokens"]) for r in rows)
    return dict(tasks=len(rows), requests=sum(len(r["ns"]) for r in rows),
                verified=sum(bool(r.get("verified")) for r in rows),
                source_nonempty=sum(bool(r.get("source_rows")) for r in rows),
                truncated=sum(bool(r.get("truncated")) for r in rows),
                errors=sum(len(r["errors"]) for r in rows), status=Counter(r["status"] for r in rows),
                constants=Counter(s for r in rows for _, s in r.get("constants", [])),
                tokens=sum(tokens), p95_tokens=tokens[rank] if rows else None,
                total_ms=sum(times)/1e6, p95_ms=times[rank]/1e6 if rows else None)


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("executable", type=Path)
    cli.add_argument("--route", choices=("page", "row"), default="row")
    cli.add_argument("--pair", nargs=2, action="append", type=Path, required=True, metavar=("DLL", "TRUTH"))
    cli.add_argument("--out", type=Path, help="Write per-target metrics as JSONL")
    args = cli.parse_args()
    encoder = tiktoken.get_encoding("o200k_base")
    rows = []
    for binary, truth in args.pair:
        rows.extend(measure(args.executable.resolve(), binary, truth, encoder, args.route))
    if not rows:
        raise ValueError("No strict integer targets")
    if args.out:
        with args.out.open("w", encoding="utf-8") as out:
            for row in rows:
                print(json.dumps(row), file=out)
    print(json.dumps(dict(route=args.route, all=summary(rows), strict=summary([r for r in rows if r.get("strict")]))))


if __name__ == "__main__":
    main()
