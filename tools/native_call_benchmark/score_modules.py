"""Score complete, hash-matched three-tool exports. Never rank tools by output size alone."""

from argparse import ArgumentParser
from collections import Counter, defaultdict
import csv
import math
from pathlib import Path
import re
from statistics import mean, median

import capstone as cs
import tiktoken

from ground_truth import call_target
from operand_values import audit_operands
from run_modules import digest, load, pe_layout, save, section
from score import call_status, constant_results, get_records, index_record
from switch_reference import tables


TOOLS = ("dfa", "ida", "ghidra")
RATES = ("body", "instruction_size", "jcc", "switch", "switch_edges", "calls", "xref",
         "search", "literal_hits",
         "strict", "strict_with_values", "constant", "stack", "float", "zero", "target")
COSTS = ("first_ms", "body_ms_p50", "body_ms_p95", "common_body_tokens",
         "verified_body_tokens", "verified_call_tokens")


def check(value, message):
    if not value:
        raise ValueError(message)


def stats(samples):
    times = sorted(samples)
    if not times:
        return None, None
    return median(times), times[math.ceil(len(times) * .95) - 1]


def positions(raw, value):
    cursor = 0
    while (pos := raw.find(value, cursor)) >= 0:
        yield pos
        cursor = pos + 1


def search_reference(data, words):
    return [{(kind, pos) for kind, encoding in enumerate(("ascii", "utf-16le"))
             for pos in positions(data, word.encode(encoding))} for word in words]


def code_reference(pe, ranges, probes):
    """Stay inside each PE runtime range, following direct edges and fall-through only."""
    decoder = cs.Cs(cs.CS_ARCH_X86, cs.CS_MODE_64)
    sizes, branches = {}, set()
    samples = set(probes)
    for start, end in sorted(ranges.items()):
        if end <= start or end - start > (1 << 20):
            continue
        buf = pe.get_data(start, end - start)
        pending, visited = [start], set()
        while pending:
            origin = pending.pop()
            if origin in visited or not start <= origin < end:
                continue
            for pc, size, opcode, operand in decoder.disasm_lite(buf[origin - start:], origin):
                if pc in visited:
                    break
                visited.add(pc)
                if pc in samples:
                    sizes[pc] = size
                op = opcode.split()[-1]
                if op.startswith(("j", "loop")):
                    if re.fullmatch(r"0x[0-9a-f]+", operand):
                        dest = int(operand, 16)
                        if start <= dest < end:
                            pending.append(dest)
                            if op != "jmp":
                                branches.add((start, pc, dest))
                    if op == "jmp":
                        break
                if op.startswith(("ret", "iret")) or op in ("int3", "ud2", "hlt", "ljmp"):
                    break
    return sizes, branches


def read_tool(root, sample, tool, entries):
    name = sample["name"]
    directory = root / tool / name
    done = load(directory / "done.json")
    check(done["tool"] == tool and done["sample"] == sample, f"Wrong run for {name}/{tool}")
    for suffix in (".entries", ".probes.json", f".{tool}.jsonl", f".{tool}.metrics.json"):
        file = name + suffix
        check(done["artifacts"].get(file) == digest(directory / file), f"Stale output {file}")
    check(load(directory / (name + ".entries")) == entries, f"Changed entry list: {name}")
    records = get_records(directory / f"{name}.{tool}.jsonl")
    check(list(records) == entries, f"Entry coverage differs: {name}/{tool}")
    return (records, load(directory / f"{name}.{tool}.metrics.json"), done,
            load(directory / (name + ".probes.json")))


def rate(result, key, correct, total):
    result[key] = [correct, total]


def score_image(directory, root, sample, encoder, detail=None, dfa_root=None):
    name = sample["name"]
    binary = directory / (name + ".dll")
    truth_path = directory / (name + ".truth.json")
    truth = load(truth_path)
    check(digest(binary) == sample["sha256"] == truth["binary_sha256"] and
          digest(truth_path) == sample["truth_sha256"], f"Input fingerprint mismatch: {name}")
    pe, ranges, entries = pe_layout(binary)
    check(entries == truth["entries"], f"PE entries differ: {name}")
    code = {addr for addr in entries if (block := pe.get_section_by_rva(addr))
            and block.Characteristics & 0x20000000}
    sites = {int(ip): row for ip, row in truth["sites"].items()}
    calls = {(r["caller"], ip, r["target"]) for ip, r in sites.items()}
    check(all(caller in code and dest in code and call_target(pe, ip) == dest
              for caller, ip, dest in calls), f"Invalid compiler call or entry: {name}")
    refs = {(pc, dest) for _, pc, dest in calls}
    sources = {t: read_tool(dfa_root if t == "dfa" and dfa_root else root, sample, t, entries)
               for t in TOOLS}
    plan = sources["dfa"][-1]
    check(all(v[-1] == plan for v in sources.values()), f"Probe mismatch: {name}")
    rva, _, size = section(pe)
    check((plan["rva"], plan["size"]) == (rva, size), "Wrong .rdata range")
    searches = search_reference(pe.get_data(rva, size), plan["words"])
    sizes, jcc = code_reference(pe, ranges, plan["asm"])
    dispatch = tables(pe, ranges)
    result = dict(name=name, family=sample["family"], bytes=binary.stat().st_size, entries=len(entries),
                  code_entries=len(code), sites=len(sites), probes=len(plan["asm"]), tools={})
    covered, good, expressions = {}, {}, {}
    ticks = {}
    for tool, (records, metrics, done, _) in sources.items():
        scores = result["tools"][tool] = dict(version=done["version"], first_ms=done["first_ms"],
                                               first_entry=done["first_entry"],
                                               launcher_sha256=done["launcher_sha256"])
        covered[tool] = {e for e in code if records[e][0] == "ok" and records[e][2].strip()}
        rate(scores, "body", len(covered[tool]), len(code))
        scores["assembly_only"] = len(set(metrics.get("assembly_only", [])) & code)
        ticks[tool] = {e: n for e, n in metrics["read_ns"] if e in covered[tool]}
        measured_sizes = dict(metrics["asm"])
        rate(scores, "instruction_size", sum(measured_sizes.get(k) == v for k, v in sizes.items()), len(sizes))
        scores["different_size"] = sum(k in measured_sizes and measured_sizes[k] != v for k, v in sizes.items())
        for kind, key, expected in (("calls", "calls", calls), ("xref", "xref", refs), ("jumps", "jcc", jcc)):
            found = set(map(tuple, metrics[kind]))
            rate(scores, key, len(found & expected), len(expected))
            if kind != "jumps":
                # DWARF can omit real calls. Verify extra edges against the
                # physical bytes rather than labelling them false positives.
                scores[key + "_invalid"] = sum(call_target(pe, edge[-2]) != edge[-1] for edge in found)
                scores[key + "_outside"] = len(found - expected)
            if detail is not None:
                for edge in sorted(expected - found):
                    detail.append([name, tool, key, "missing", *edge])
        switches = defaultdict(set)
        if tool == "dfa":
            check(set(map(int, metrics["switches"])) == dispatch.keys(), f"Incomplete switches: {name}")
            for site, (scope, dests) in metrics["switches"].items():
                switches[int(site)].update(dests)
            scores["exact_slot_order"] = sum(dispatch[int(k)] == v
                                             for k, (_, v) in metrics["switches"].items())
            scores["definite_slot_order"] = sum(dispatch[int(k)] == v and (scope or "").startswith("switch;")
                                                for k, (scope, v) in metrics["switches"].items())
        else:
            for _, pc, target in metrics["jumps"]:
                if pc in dispatch:
                    switches[pc].add(target)
        rate(scores, "switch", sum(set(ts) == switches[k] for k, ts in dispatch.items()), len(dispatch))
        rate(scores, "switch_edges", sum(len(set(ts) & switches[k]) for k, ts in dispatch.items()),
             sum(len(set(ts)) for ts in dispatch.values()))
        scores["extra_switch_edges"] = sum(len(switches[k] - set(ts)) for k, ts in dispatch.items())
        if detail is not None:
            for pc, ts in dispatch.items():
                for dest in sorted(set(ts) ^ switches[pc]):
                    detail.append([name, tool, "switch", "extra" if dest in switches[pc] else "missing", pc, dest])
        observed = [set() for _ in searches]
        for i, kind, position in metrics["search"]:
            check(0 <= i < len(searches), "Unknown search query")
            observed[i].add((kind, position))
        rate(scores, "search", sum(x == y for x, y in zip(searches, observed)), len(searches))
        rate(scores, "literal_hits", sum(len(x & y) for x, y in zip(searches, observed)), sum(map(len, searches)))
        scores["extra_hits"] = sum(len(y - x) for x, y in zip(searches, observed))
        counts = defaultdict(Counter)
        statuses, values, operand_checks = Counter(), Counter(), Counter()
        by_target = defaultdict(list)
        indexed = {entry: index_record(records[entry], tool) for entry in {r["caller"] for r in sites.values()}}
        good[tool], expressions[tool] = set(), {}
        for pc, row in sites.items():
            group, entry = row["stratum"], row["caller"]
            complete = False
            status, visible = call_status(indexed[entry], pc, row, tool)
            located = status in ("correct", "under_arity", "over_arity", "wrong_slot_order",
                                 "visible_uncertain_abi", "visible_source_count",
                                 "visible_differs_from_source_count", "physical_evidence",
                                 "snapshot", "raw_transfer")
            counts["target"][located] += 1
            if tool == "dfa" and group in ("stack", "float") and status == "correct":
                for i, issues in audit_operands(visible, row):
                    operand_checks["checked"] += 1
                    operand_checks.update(issues)
                    if issues and detail is not None:
                        detail.append([name, tool, "operand", f"arg{i+1} " + " ".join(issues),
                                       entry, pc, row["target"]])
            if group == "integer" and row["strict_registers"]:
                group = "strict"
                statuses[status] += 1
                known = list(constant_results(visible, row))
                values.update(v for _, v in known)
                complete = status == "correct" and all(v == "correct" for _, v in known)
                by_target[row["target"]].append(status == "correct")
                counts["strict_with_values"][complete] += 1
                if complete:
                    good[tool].add(pc)
                    expressions[tool][pc] = visible[0][2]
            counts[group][status == "correct"] += 1
            if detail is not None and (group == "strict" and not complete or
                                       group in ("stack", "float", "zero") and status != "correct"):
                problem = status
                if group == "strict" and status == "correct":
                    problem = " ".join(f"arg{i+1}_{v}" for i, v in known if v != "correct")
                detail.append([name, tool, group, problem, entry, pc, row["target"]])
        for group in ("strict", "strict_with_values", "target", "stack", "float", "zero"):
            rate(scores, group, counts[group][True], counts[group].total())
        rate(scores, "constant", values["correct"], values.total())
        scores["constant_errors"] = values["wrong"] + values["wrong_slot"] + values["conflicting_display"]
        scores["strict_status"] = dict(statuses)
        if tool == "dfa":
            scores["operand_checks"] = dict(operand_checks)
        scores["strict_target_mean"] = mean(map(mean, by_target.values())) if by_target else None
        scores["strict_zero_targets"] = sum(not any(values) for values in by_target.values())
        scores["strict_targets"] = len(by_target)

    common = set.intersection(*covered.values())
    common_calls = set.intersection(*good.values())
    strict_by_entry = defaultdict(set)
    for pc, row in sites.items():
        if row["stratum"] == "integer" and row["strict_registers"]:
            strict_by_entry[row["caller"]].add(pc)
    verified = {e for e, pcs in strict_by_entry.items() if e in common and pcs <= common_calls}
    timed = common.intersection(*ticks.values()) - {s[2]["first_entry"] for s in sources.values()}
    result.update(common_bodies=len(common), verified_bodies=len(verified), verified_calls=len(common_calls),
                  timed=len(timed))
    for t in TOOLS:
        scores = result["tools"][t]
        rows = sources[t][0]
        durations = [ticks[t][e] / 1e6 for e in timed]
        scores["body_ms_p50"], scores["body_ms_p95"] = stats(durations)
        scores["longest_body_ms"] = max(durations, default=None)
        scores["over_1s"] = sum(ms >= 1000 for ms in durations)
        scores["common_body_tokens"] = scores["verified_body_tokens"] = 0
        for entry in common:
            tokens = len(encoder.encode_ordinary(rows[entry][2].replace("\r\n", "\n")))
            scores["common_body_tokens"] += tokens
            if entry in verified:
                scores["verified_body_tokens"] += tokens
        scores["verified_call_tokens"] = sum(len(encoder.encode_ordinary(expressions[t][pc]))
                                              for pc in common_calls)
    result["strict_shared"] = {"+".join(ts): len(set.intersection(*(good[t] for t in ts)))
                               for ts in (("ida", "ghidra"), ("dfa", "ida"), ("dfa", "ghidra"))}
    return result


def rate_summary(rows, metric, tool):
    groups = defaultdict(list)
    hits = count = 0
    for row in rows:
        num, den = row["tools"][tool][metric]
        if den:
            groups[row["family"]].append(num / den)
        hits += num
        count += den
    return {"matched": hits, "count": count,
            "macro": mean(map(mean, groups.values())) if groups else None, "projects": len(groups)}


def aggregate(rows):
    totals = {name: sum(row[name] for row in rows)
              for name in ("entries", "code_entries", "sites", "common_bodies", "verified_bodies",
                           "verified_calls", "timed")}
    totals.update(files=len(rows), projects=len({row["family"] for row in rows}))
    summary = {"totals": totals, "tools": {}}
    for tool in TOOLS:
        scores = [row["tools"][tool] for row in rows]
        versions = {s["version"] for s in scores}
        check(len(versions) == 1, f"Mixed tool versions: {versions}")
        data = {k: rate_summary(rows, k, tool) for k in RATES}
        data["version"] = versions.pop()
        hashes = {s["launcher_sha256"] for s in scores}
        check(len(hashes) == 1, f"Mixed builds for {tool}")
        data["launcher_sha256"] = hashes.pop()
        for key in COSTS:
            values = [s[key] for s in scores if s[key] is not None]
            data[key] = sum(values) if key.endswith("_tokens") else median(values) if values else None
        data["first_ms_p95"] = stats([s["first_ms"] for s in scores if s["first_ms"] is not None])[1]
        data["longest_body_ms"] = max((s["longest_body_ms"] for s in scores
                                       if s["longest_body_ms"] is not None), default=None)
        for key in ("over_1s", "constant_errors", "calls_invalid", "xref_invalid", "different_size", "extra_hits",
                    "assembly_only", "extra_switch_edges", "strict_zero_targets", "strict_targets"):
            data[key] = sum(s[key] for s in scores)
        if tool == "dfa":
            data["operand_checks"] = dict(sum((Counter(s.get("operand_checks", {})) for s in scores), Counter()))
            for key in ("exact_slot_order", "definite_slot_order"):
                data[key] = sum(s[key] for s in scores)
        data["strict_status"] = dict(sum((Counter(s["strict_status"]) for s in scores), Counter()))
        data["strict_target_mean"] = (sum((s["strict_target_mean"] or 0) * s["strict_targets"]
                                          for s in scores) / data["strict_targets"]
                                      if data["strict_targets"] else None)
        summary["tools"][tool] = data
    return summary


def export_csv(path, reports):
    with path.open("w", encoding="utf-8", newline="") as stream:
        writer = csv.writer(stream)
        writer.writerow(["sample", "family", "tool", "code_entries", "common_bodies", "verified_bodies",
                         "verified_calls", "timed", *(k + s for k in RATES for s in ("_ok", "_total")),
                         "constant_errors", "different_size", "extra_hits", "calls_invalid", "xref_invalid",
                         "strict_zero_targets", "strict_targets", *COSTS])
        for r in reports:
            for t in TOOLS:
                s = r["tools"][t]
                writer.writerow([r["name"], r["family"], t, r["code_entries"], r["common_bodies"],
                                 r["verified_bodies"], r["verified_calls"], r["timed"],
                                 *(n for k in RATES for n in s[k]), s["constant_errors"], s["different_size"],
                                 s["extra_hits"], s["calls_invalid"], s["xref_invalid"],
                                 s["strict_zero_targets"], s["strict_targets"], *(s[k] for k in COSTS)])


def targeted_jump(reply, pc, target):
    """A decoded conditional instruction at the requested address, with its own target."""
    if reply.get("error"):
        return False
    for row in reply.get("lines", ()):
        if row.get("rva") != pc:
            continue
        match = re.match(r"(?:j(?!mp)\w+|loop\w*)\s+\+0x([\da-fA-F]+)\b", row["text"])
        if match and int(match[1], 16) == target:
            return True
    return False


def inspect_gaps(directory, executable, details, encoder):
    """Follow up by PC only after scoring. Never give list credit for a second query."""
    from export_dfa_calls import CallAnchors, body
    from measure_call_lookup import matches, session

    todo = defaultdict(lambda: defaultdict(set))
    for row in details:
        name, tool, metric, status = row[:4]
        if tool == "dfa" and metric in ("calls", "xref", "jcc") and status == "missing":
            todo[name][tuple(row[-2:])].add(metric)
    stats = Counter()
    files = {}
    for name, sites in sorted(todo.items()):
        binary = directory / (name + ".dll")
        anchors = CallAnchors(binary, unique_names=True)
        counts = Counter()
        with session(executable, binary, encoder) as ask:
            for (pc, target), metrics in sorted(sites.items()):
                packet = dict(ns=[], tokens=[], errors=[])
                if "jcc" in metrics:
                    # A branch-only view can decode a raw instruction in
                    # a gap. Demand an actual row in the selected graph.
                    reply = ask(packet, f"function-asm rva:{pc:x} 4096")
                    counts["jcc"] += 1
                    counts["jcc_resolved"] += int(targeted_jump(reply, pc, target))
                    if len(metrics) == 1:
                        continue
                reply = ask(packet, f"explain call:rva:{pc:x} 1")
                resolved = len(matches(reply, target, anchors.export_names)) == 1
                eh = any("EH " in line for line in body(reply))
                for metric in sorted(metrics - {"jcc"}):
                    counts[metric] += 1
                    counts[metric + "_resolved"] += int(resolved)
                    counts[metric + "_eh"] += int(resolved and eh)
        stats.update(counts)
        files[name] = counts
    return dict(all=stats, files=files)


def run(manifest, root, output, only=None, dfa_root=None, followup=None):
    samples = load(manifest)
    names = {row["name"] for row in samples}
    check(samples and len(names) == len(samples) and all(re.fullmatch(r"[\w.-]+", s)
          and s not in (".", "..") for s in names), "Duplicate or invalid sample")
    check(not set(only or []) - names, "Unknown sample")
    requested = [row for row in samples if not only or row["name"] in only]
    missing = [s["name"] + "/" + t for s in requested for t in TOOLS
               if not ((dfa_root if t == "dfa" and dfa_root else root) / t / s["name"] / "done.json").is_file()]
    check(not missing, f"Missing {len(missing)} captures: {missing[:8]}")
    encoder = tiktoken.get_encoding("o200k_base")
    output.mkdir(parents=True, exist_ok=True)
    reports = []
    details = []
    for sample in requested:
        reports.append(score_image(manifest.parent, root, sample, encoder, details, dfa_root))
        print(sample["name"], {t: reports[-1]["tools"][t]["strict"] for t in TOOLS}, flush=True)
    report = aggregate(reports)
    report.update(manifest_sha256=digest(manifest), only=only, per_image=reports)
    if followup:
        followup = followup.resolve(strict=True)
        check(report["tools"]["dfa"]["launcher_sha256"] == digest(followup), "Different DFA for gap check")
        report["followup"] = inspect_gaps(manifest.parent, followup, details, encoder)
    export_csv(output / "per_image.csv", reports)
    save(output / "summary.json", report)
    # Never publish proprietary names or decompiler output in the summary.
    with (output / "differences.csv").open("w", encoding="utf-8", newline="") as file:
        writer = csv.writer(file)
        writer.writerow(["sample", "tool", "test", "status", "caller", "instruction", "target"])
        for row in details:
            if len(row) == 6:
                row.insert(4, "")
            writer.writerow(row)
    print(report["totals"])
    return report


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("manifest", type=Path)
    parser.add_argument("captures", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--only", nargs="+", help="Explicitly request a subset by file stem")
    parser.add_argument("--dfa-captures", type=Path, help="Use another DFA capture against the same two references")
    parser.add_argument("--check-gaps", type=Path, metavar="DFA", help="Recheck missing list entries by known PC")
    args = parser.parse_args()
    run(args.manifest, args.captures, args.output, args.only, args.dfa_captures, args.check_gaps)


if __name__ == "__main__":
    main()
