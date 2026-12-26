"""Compare equal physical-operand and guard queries with and without caller:."""
from argparse import ArgumentParser
from hashlib import sha256
import json
from pathlib import Path

from export_dfa_calls import CallAnchors
from ground_truth import call_target
from measure_call_lookup import session, strict


def cases(sites):
    # No call PCs, stored values or reachability hints are handed to DFA.
    targets = set()
    for site in sites.values():
        dest = site["target"]
        if strict(site):
            targets.add((dest, 1, "rdx"))
            targets.add((dest, 2, "r8"))
            targets.add((dest, 1, "guards"))
        if site["stratum"] == "stack":
            for width in (32, 64):
                targets.add((dest, 1, f"mem{width}[rsp+32]"))
        if site["stratum"] == "float":
            for i, (kind, size) in enumerate(site["params"][:4]):
                if kind == "float" and size in (4, 8):
                    targets.add((dest, 1, f"xmm{i}.f{8 * size}"))
    return sorted(targets)


def query(ask, target, rank, op, combined):
    row = dict(ns=[], tokens=[], errors=[])
    mode, suffix = ("guards", "") if op == "guards" else ("origin", "," + op)
    address = f"rva:{target:x}"
    if combined:
        ordinal = f",{rank}" if rank != 1 else ""
        result = ask(row, f"{mode} caller:{address}{ordinal}{suffix}")
        source = result.get("call")
        coverage = result.get("coverage")
    else:
        page = "" if rank == 1 else f" {rank - 1}"
        refs = ask(row, f"xref call:{address} 1{page}")
        source = next(iter(refs.get("lines", [])), None)
        coverage = refs.get("coverage")
        result = ask(row, f"{mode} @1{suffix}") if source else {}
    if row["errors"]:
        raise ValueError(row["errors"])
    if not source:
        if combined and (result.get("lines") or result.get("limited")):
            raise ValueError(result)
        return row, (None, coverage, [], "")
    if not source["text"].startswith("call"):
        raise ValueError(source)
    lines = list(result["lines"])
    scope = result.get("scope", "")
    while result["limited"]:
        result = ask(row, "next")
        if row["errors"] or len(row["ns"]) > 512:
            raise ValueError(row)
        lines.extend(result["lines"])
    return row, (source["rva"], coverage, lines, scope)


def compare(exe, binary, truth, encoder, first=False):
    data = json.loads(truth.read_bytes())
    if sha256(binary.read_bytes()).hexdigest() != data["binary_sha256"]:
        raise ValueError(f"Wrong binary for {truth}")
    jobs = cases(data["sites"])
    if not jobs:
        return
    anchors = CallAnchors(binary, unique_names=True)
    results = {}
    for combined in (first, not first):
        with session(exe, binary, encoder) as ask:
            results[combined] = [query(ask, *job, combined) for job in jobs]
    for job, (old, expected), (new, got) in zip(jobs, results[False], results[True], strict=True):
        target, rank, op = job
        if got != expected:
            raise ValueError((binary.name, job, expected, got))
        pc, coverage, lines, _ = got
        if pc is not None and call_target(anchors.pe, pc) != target:
            raise ValueError((binary.name, job, pc))
        yield dict(file=binary.name, target=target, rank=rank, op=op, pc=pc,
                   coverage=coverage, lines=len(lines), separate=old, combined=new)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("executable", type=Path)
    cli.add_argument("binary", type=Path)
    cli.add_argument("truth", type=Path)
    cli.add_argument("--combined-first", action="store_true")
    args = cli.parse_args()
    import tiktoken
    for row in compare(args.executable, args.binary, args.truth,
                       tiktoken.get_encoding("o200k_base"), args.combined_first):
        print(json.dumps(row, separators=(",", ":")))
