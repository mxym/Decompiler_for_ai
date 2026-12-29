"""Compare two mapped-edges *.stats.json sets. Reject missing or changed populations.

Usage: python compare_mapped.py <baseline> <candidate> --out delta.json
Pass --lock to reject any loss, even when another site improves the same metric.
"""
import argparse
import json
from collections import Counter
from pathlib import Path

# Same membership as the 'target' test in score_modules.score_image.
LOCATED = frozenset(("correct", "under_arity", "over_arity", "wrong_slot_order",
                     "visible_uncertain_abi", "visible_source_count", "visible_differs_from_source_count",
                     "physical_evidence", "snapshot", "raw_transfer"))


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def indexed(path):
    stats, issues, detail = json.loads(path.read_bytes())
    metrics = {}
    for site, caller, target, kind, status, arity, literals in stats:
        def add(metric, ok, desc, arg=-1):
            key = (site, caller, target, kind, arity, metric, arg)
            require(key not in metrics, (path, 'duplicate', key))
            metrics[key] = (ok, desc)
        add("target", status in LOCATED, status)
        if kind in ("strict", "stack", "float", "zero", "integer"):
            add(kind, status == "correct", status)
        if kind == "strict":
            for arg, state in literals:
                add("constant", state == "correct", state, arg)
            complete = status == "correct" and all(state == "correct" for _, state in literals)
            add("strict_with_values", complete, status if status != "correct" or complete else "missing_value")
    return metrics, {(pc, i, issue) for pc, i, labels in issues for issue in labels}, detail


def compare(base, candidate):
    roots = [dir_ / 'more' / 'capture' for dir_ in (base, candidate)]
    left, right = [{f.name for f in path.glob('*.stats.json')} for path in roots]
    require(left and left == right, ('different sample set', sorted(left ^ right)))
    # Historical captures predate the per-input digest manifest. Never silently
    # mix populations if both runs can identify inputs byte for byte.
    identities = []
    for root in (base, candidate):
        if (root / "mapped.json").is_file():
            source = json.loads((root / "mapped.json").read_bytes())["samples"]
            inputs = {s["name"] + ".stats.json": (s["binary"], s["truth"], s["entries"]) for s in source}
            require(len(inputs) == len(source) and inputs.keys() == left, root)
            identities.append(inputs)
    require(len(identities) < 2 or identities[0] == identities[1], "benchmark inputs changed")
    totals, before, after, gains, lost = (Counter() for _ in range(5))
    regressions, added, removed = [], [], []
    diagnostics = [Counter(), Counter()]
    for file in sorted(left):
        name = file.removesuffix(".stats.json")
        (a, aw, ad), (b, bw, bd) = (indexed(path / file) for path in roots)
        require(a and a.keys() == b.keys(), (file, "changed population", sorted(a.keys() ^ b.keys())[:5]))
        diagnostics[0].update(ad)
        diagnostics[1].update(bd)
        for items, output in ((bw - aw, added), (aw - bw, removed)):
            output.extend([[name, hex(ip), arg, issue] for ip, arg, issue in sorted(items)])
        for key in sorted(a):
            pc, caller, target, kind, arity, metric, arg = key
            old, new = a[key], b[key]
            totals[metric] += 1
            before[metric] += int(old[0])
            after[metric] += int(new[0])
            gains[metric] += int(not old[0] and new[0])
            if old[0] and not new[0]:
                lost[metric] += 1
                regressions.append(dict(sample=name, site=hex(pc), caller=hex(caller), target=hex(target),
                                        kind=kind, arity=arity, metric=metric, argument=arg,
                                        before=old[1], after=new[1]))
    counts = {m: dict(total=totals[m], before=before[m], after=after[m],
                      gained=gains[m], lost=lost[m]) for m in sorted(totals)}
    return dict(images=len(left), metrics=counts, regressions=regressions,
                new_operand_issues=added, resolved_operand_issues=removed, audit_totals=diagnostics)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('baseline', type=Path)
    p.add_argument('candidate', type=Path)
    p.add_argument('--out', required=True, type=Path)
    p.add_argument('--lock', action='store_true')
    opt = p.parse_args()
    report = compare(opt.baseline, opt.candidate)
    opt.out.write_text(json.dumps(report, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')
    print(report['images'], 'images')
    for name, metric in report['metrics'].items():
        print(name, metric)
    print('new operand issues', len(report['new_operand_issues']))
    if opt.lock and (report['regressions'] or report['new_operand_issues']):
        raise SystemExit(1)


if __name__ == '__main__':
    main()
