"""Pair origin queries over every mapped call, retaining all changed answers.

The entry count measures visibility, not agreement with ground truth. The
optional lock detects missing old evidence text, including changes worth
manual review. A longer answer is not automatically a better one.
"""
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import argparse
import json
import re
import check_orders_all as suite


def measure(row):
    text = row.get("scope", "")
    lines = row.get("lines", [])
    evidence = "\n".join(line["text"] for line in lines)
    return dict(answer=int(bool(lines)), limit=int(row.get("limited", False)),
                error=int(bool(row.get("error"))), rows=len(evidence.splitlines()),
                entry=int(bool(re.search(r"\bentry \w+ \(", evidence))),
                unresolved=int("unresolved" in text), budget=int("budget" in text),
                stores=int("stack store:" in evidence or "stack from" in evidence),
                bytes=len(suite.dump(row)))


def compare(config, name):
    cmds, counts = suite.subjects(config, name)
    commands = cmds[counts[0]:sum(counts[:2])]
    stats = Counter()
    answers = []
    for version in ("before", "after"):
        config.exe = getattr(config, version)
        result = []
        for record in suite.query(config, name, commands, range(len(commands)), version):
            row = json.loads(record[-1])
            facts = measure(row)
            stats.update({version + "_" + k: v for k, v in facts.items()})
            result.append((row, facts))
        answers.append(result)
    with (config.out / (name + ".jsonl")).open("wb") as f:
        for cmd, (a, left), (b, right) in zip(commands, *answers, strict=True):
            stats["sites"] += 1
            if a == b:
                continue
            keys = []
            stats["changed"] += 1
            for key in left:
                if key in ("rows", "bytes") or left[key] == right[key]:
                    continue
                keys.append(key + ("+" if left[key] < right[key] else "-"))
            stats.update(keys)
            old = [x for r in a.get("lines", []) for x in r["text"].splitlines()]
            new = [x for r in b.get("lines", []) for x in r["text"].splitlines()]
            missing = [x for x in old if x and not any(x in y for y in new)]
            stats["lost_text"] += int(bool(missing))
            f.write(suite.dump(dict(cmd=cmd, changes=keys, missing=missing, before=a, after=b)) + b"\n")
    return name, stats


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("source", "mapped", "entries", "out", "before", "after"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--lock", action="store_true")
    args = parser.parse_args()
    args.out.mkdir(exist_ok=True, parents=True)
    names = [x["name"] for x in suite.load(args.source / "manifest.json")]
    with ProcessPoolExecutor(args.jobs) as pool:
        reports = dict(pool.map(compare, [args] * len(names), names))
    totals = sum(reports.values(), Counter())
    if len(reports) != len(names) or not totals["sites"]:
        raise ValueError("Missing or duplicate input")
    print(len(reports), totals)
    summary = dict(totals=totals, reports=reports, before=suite.sha(args.before.read_bytes()),
                   after=suite.sha(args.after.read_bytes()))
    (args.out / "results.json").write_bytes(suite.dump(summary))
    if args.lock and any(totals[k] for k in ("error+", "entry-", "answer-", "lost_text")):
        raise SystemExit("Review old evidence losses in per-image JSONL")


if __name__ == "__main__":
    main()
