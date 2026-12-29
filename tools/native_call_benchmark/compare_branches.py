"""Compare all Jcc sites enumerated from a frozen function listing. No target code is executed."""
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import argparse
import json
import check_orders_all as s


def sites(args, name, collector=None):
    dst = args.manifest / (name + '.json')
    source = s.sha((args.source / (name + '.dll')).read_bytes())
    entry_sha = s.sha((args.entries / 'cap/dfa' / name / (name + '.entries')).read_bytes())
    key = (args.sha, source, entry_sha)
    if collector:
        key += (collector.key,)
    if dst.is_file():
        record = s.load(dst)
        if tuple(record.get("key", ())) != key:
            raise ValueError("Reference build, image or entry list changed")
        return record
    cmds, (a, b, c) = s.subjects(args, name)
    addresses = set()
    stats = Counter()
    args.exe = args.reference
    stats["entry"] = c
    pages = [(int(x.split()[1], 16), 0) for x in cmds[a+b:]]
    failed = []
    while pages:
        commands = [f'function-asm 0x{ip:x} 4096 {skip}' for ip, skip in pages]
        extra = []
        for i, *_, raw in s.query(args, name, commands, range(len(pages)), "asm"):
            entry, skip = pages[i]
            row = json.loads(raw)
            stats["pages"] += 1
            if row.get("error"):
                failed.append((entry, skip, row["error"]))
                stats["entry_errors"] += 1
            for line in row.get("lines", []):
                if collector:
                    collector.visit(entry, line)
                    continue
                op = line["text"].split(" ", 1)[0]
                if op.startswith("j") and op not in ("jmp", "jrcxz", "jecxz", "jcxz"):
                    addresses.add((entry, line["rva"]))
            if row.get("limited"):
                nxt = row.get("next_skip", 0)
                if nxt <= skip:
                    raise ValueError((name, "no forward progress", entry, skip))
                extra.append((entry, nxt))
        pages = extra
    if collector:
        addresses.update(collector.candidates())
    record = dict(key=key, stats=stats, failed=failed, sites=sorted(addresses))
    dst.write_bytes(s.dump(record))
    return record


def analyze(row):
    op = (row.get("lines") or [{}])[0].get("text", "")
    writers = {r["rva"] for r in row.get("lines", [])[1:]}
    direction = 1 if "always taken" in op else -1 if "never taken" in op else 0
    return writers, direction


def check(args, name):
    manifest = sites(args, name)
    stats = Counter(manifest["stats"])
    cmds = [f"branch 0x{ip:x} 128 0 0x{entry:x}" for entry, ip in manifest["sites"]]
    stats["queries"] = len(cmds)
    answers = []
    for role in ("before", "after"):
        args.exe = getattr(args, role)
        answers.append([])
        for *_, raw in s.query(args, name, cmds, range(len(cmds)), role):
            row = json.loads(raw)
            answers[-1].append(row)
            writers, direction = analyze(row)
            scope = row.get("scope", "")
            facts = dict(error=bool(row.get("error")), budget="budget" in scope,
                         unresolved="unresolved" in scope, proof=bool(direction),
                         writer=bool(writers), writers=len(writers), bytes=len(raw),
                         limit=bool(row.get("limited")))
            stats.update({role + "_" + k: int(v) for k, v in facts.items()})
    with (args.out / (name + ".jsonl")).open("wb") as stream:
        for cmd, a, b in zip(cmds, *answers, strict=True):
            if a == b:
                continue
            old, u = analyze(a)
            new, v = analyze(b)
            diff = dict(missing=old-new, added=new-old, lost=u and not v, gain=v and not u,
                        flipped=u*v < 0, new_error=b.get("error") and not a.get("error"))
            delta = {k for k, value in diff.items() if value}
            for old_row in a.get("lines", [])[1:]:
                if not any(x["rva"] == old_row["rva"] and old_row["text"] in x["text"]
                           for x in b.get("lines", [])[1:]):
                    delta.add("lost_evidence")
            stats.update(delta)
            stats["changes"] += 1
            stream.write(s.dump(dict(cmd=cmd, before=a, after=b, changes=sorted(delta))) + b"\n")
    return name, stats


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for key in ("entries", "source", "mapped", "before", "after", "out", "manifest", "reference"):
        p.add_argument("--" + key, required=True, type=Path)
    p.add_argument("--jobs", default=4, type=int)
    p.add_argument("--lock", action="store_true")
    args = p.parse_args()
    args.sha = s.sha(args.reference.read_bytes())
    args.manifest.mkdir(parents=True, exist_ok=True)
    args.out.mkdir(parents=True, exist_ok=True)
    names = [x["name"] for x in s.load(args.source / "manifest.json")]
    with ProcessPoolExecutor(args.jobs) as workers:
        reports = dict(workers.map(check, [args]*len(names), names))
    totals = sum(reports.values(), Counter())
    print(len(reports), totals)
    summary = dict(reports=reports, totals=totals, reference=args.sha,
                   before=s.sha(args.before.read_bytes()), after=s.sha(args.after.read_bytes()))
    (args.out / "results.json").write_bytes(s.dump(summary))
    if len(reports) != len(names) or not totals["queries"] or totals["flipped"] or totals["new_error"] or (
            args.lock and (totals["missing"] or totals["lost"] or totals["lost_evidence"]
                           or totals["entry_errors"])):
        raise SystemExit("Review the changed branch evidence in the per-image JSONL files")
