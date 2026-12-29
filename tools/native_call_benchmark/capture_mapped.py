"""Repeat the source-mapped call benchmark with frozen entries and compiler truth.

Use a fresh output directory. The truth corpus is a required input, never inferred
from candidate responses. compare_mapped.py compares the per-site records.
"""
import argparse
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
import json
import os
from pathlib import Path

import pefile

from export_dfa_calls import CallAnchors, get_function
from export_dfa_modules import BenchSession
from operand_values import audit_operands, extra_values, slot_type, visible_operands
from run_modules import digest, load, save
from score import call_status, constant_results, index_record


def evaluate(record, sites, stats, issues, counts):
    caller, *body = record
    index = index_record(body, "dfa")
    for pc, site in sites:
        kind = site["stratum"]
        if kind == "integer" and site.get("strict_registers"):
            kind = "strict"
        status, args = call_status(index, pc, site, "dfa")
        literals = list(constant_results(args, site)) if kind == "strict" else None
        if kind in ("stack", "float") and status == "correct":
            for i, problems in audit_operands(args, site):
                counts["seen"] += 1
                if problems:
                    issues.append([pc, i, problems])
            if len(args) == 1:
                operands = visible_operands((None, args[0][1]), "")
                for i, value in extra_values(site).items():
                    bits = 8 * slot_type(site, i)[1]
                    if i not in operands or operands[i][1] < bits:
                        continue
                    if operands[i][2] % (1 << bits) == value:
                        counts["extra_literals"] += 1
                    else:
                        issues.append([pc, i, ["wrong_known"]])
        stats.append([pc, caller, site["target"], kind, status, len(site["params"]), literals])


def capture(args, sample):
    name = sample["name"]
    binary = args.source / (name + ".dll")
    truth_path = args.truth / (name + ".truth.json")
    truth = load(truth_path)
    if sample["sha256"] != digest(binary) or truth["binary_sha256"] != sample["sha256"]:
        raise ValueError(f"Changed input for {name}")
    entries_path = args.entries / "cap/dfa" / name / (name + ".entries")
    entries = load(entries_path)
    if not entries or len(entries) != len(set(entries)):
        raise ValueError(f"Empty or duplicate entries for {name}")
    with pefile.PE(str(binary), fast_load=True) as pe:
        code = {ip for ip in entries if (s := pe.get_section_by_rva(ip)) and s.Characteristics & 0x20000000}
    by_caller = defaultdict(list)
    for pc, site in truth["sites"].items():
        by_caller[site["caller"]].append((int(pc), site))

    directory = args.out / "cap/dfa" / name
    directory.mkdir(parents=True)
    os.environ["DFA_CACHE"] = str(directory / "cache")
    stats, issues, audit = [], [], Counter()
    counts = Counter(code=len(code), entries=len(entries))
    diag = Counter()
    assembly, errors = [], []
    with (directory / (name + ".err")).open("wb") as err, (directory / (name + ".dfa.jsonl")).open(
            "w", encoding="utf-8") as output:
        session = BenchSession(args.exe, binary, err, compact=True, source_map=True)
        try:
            anchors = CallAnchors(binary, unique_names=True)
            for entry in entries:
                session.ns, session.first_scope, session.ready_ms = 0, "", None
                record = get_function(session, anchors, entry, diag)
                print(json.dumps(record, ensure_ascii=False, separators=(",", ":")), file=output)
                if entry in code:
                    if record[1] != "ok" or not record[3].strip():
                        errors.append([entry, record[1]])
                    elif session.first_scope.startswith("assembly"):
                        assembly.append(entry)
                        counts["assembly_only"] += 1
                        counts["nontrivial"] += len(record[3].splitlines()) >= 3
                if entry in by_caller:
                    evaluate(record, by_caller.pop(entry), stats, issues, audit)
        finally:
            session.close()
    if by_caller or len(stats) != len(truth["sites"]):
        raise ValueError(f"Changed population for {name}")
    counts.update(sites=len(stats), issues=len(issues), errors=len(errors))
    save(directory / (name + ".entries"), entries)
    save(directory / (name + ".dfa.metrics.json"), dict(assembly_only=assembly, errors=errors))
    save(args.out / "more/capture" / (name + ".stats.json"), [stats, issues, audit])
    return dict(name=name, counts=counts, diagnostics=diag, truth=digest(truth_path),
                entries=digest(entries_path), binary=sample["sha256"])


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    for option in ("source", "truth", "entries", "exe", "out"):
        cli.add_argument("--" + option, type=Path, required=True)
    cli.add_argument("--jobs", type=int, default=4)
    args = cli.parse_args()
    samples = load(args.source / "manifest.json")
    if not samples or len({s["name"] for s in samples}) != len(samples):
        cli.error("expected a non-empty manifest with unique sample names")
    (args.out / "more/capture").mkdir(parents=True)
    launcher = digest(args.exe)
    counts = Counter()
    results = []
    with ProcessPoolExecutor(max_workers=args.jobs) as workers:
        tasks = [workers.submit(capture, args, s) for s in samples]
        for task in tasks:
            info = task.result()
            counts.update(info["counts"])
            results.append(info)
    if launcher != digest(args.exe):
        raise ValueError("Executable changed during capture")
    save(args.out / "mapped.json", dict(sha256=launcher, samples=results, counts=counts))
    print(len(samples), "images", counts)
    if counts["errors"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
