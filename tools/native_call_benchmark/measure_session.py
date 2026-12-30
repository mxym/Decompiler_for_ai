"""Measure first-page DFA latency and wire tokens on a fixed Win64 workload."""

from argparse import ArgumentParser
from collections import defaultdict
from pathlib import Path
from statistics import median
import time

import tiktoken

from measure_call_lookup import session, strict
from run_modules import digest, load, pe_layout, save, section, spread, words_for
from score_modules import stats
from switch_reference import tables


def tasks(binary, sites):
    pe, ranges, _ = pe_layout(binary)
    start, _, size = section(pe)
    entries = spread(sorted({r["caller"] for r in sites.values()}), 64)
    targets = spread(sorted({r["target"] for r in sites.values()}), 64)
    pcs = spread(sorted(int(pc) for pc, r in sites.items() if strict(r)), 64)
    for label, prefix in (("explain", "explain "), ("asm", "asm "), ("asm func", "asm func:"),
                          ("fields", "fields "), ("calls direct", "calls direct:")):
        yield label, [f"{prefix}rva:{e:x}" for e in entries]
    yield "xref call", [f"xref call:rva:{e:x}" for e in targets]
    yield "explain call", [f"explain call:rva:{e:x} 1" for e in pcs]
    yield "origin", [f"origin rva:{pc:x},rcx" for pc in pcs]
    yield "search", [f"search region=.rdata {word}" for word in words_for(pe.get_data(start, size))]
    yield "switch", [f"explain rva:{pc:x}[*]" for pc in sorted(tables(pe, ranges))]


def measure(executable, binary, commands, encoder):
    started = time.perf_counter_ns()
    with session(executable, binary, encoder) as ask:
        for i, command in enumerate(commands):
            packet = dict(ns=[], tokens=[], errors=[])
            if not i:
                setup = time.perf_counter_ns() - started
            answer = ask(packet, command)
            ns, = packet["ns"]
            tokens, = packet["tokens"]
            yield dict(first=i == 0, ms=(ns + (setup if i == 0 else 0)) / 1e6, tokens=tokens,
                       limited=bool(answer.get("limited")), error=bool(packet["errors"]),
                       empty=not (answer.get("hits") or answer.get("lines") or packet["errors"]))


def summary(rows):
    first = [r["ms"] for r in rows if r["first"]]
    median_ms, p95_ms = stats(r["ms"] for r in rows if not r["first"])
    tokens, p95_tokens = stats(r["tokens"] for r in rows)
    return dict(queries=len(rows), images=len(first), first_ms=median(first), median_ms=median_ms,
                p95_ms=p95_ms, median_tokens=tokens, p95_tokens=p95_tokens,
                wire_tokens=sum(r["tokens"] for r in rows),
                **{k: sum(r[k] for r in rows) for k in ("empty", "error", "limited")})


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("dfa", type=Path)
    cli.add_argument("manifest", type=Path)
    cli.add_argument("output", type=Path)
    args = cli.parse_args()
    encoder = tiktoken.get_encoding("o200k_base")
    directory = args.manifest.parent
    executable = args.dfa.resolve(strict=True)
    combined = defaultdict(list)
    images = {}
    for sample in load(args.manifest):
        name = sample["name"]
        dll = directory / (name + ".dll")
        truth = directory / (name + ".truth.json")
        data = load(truth)
        if (digest(dll) != sample["sha256"] or data["binary_sha256"] != sample["sha256"]
                or digest(truth) != sample["truth_sha256"] or name in images):
            raise ValueError(f"Invalid or duplicate sample {name}")
        images[name] = {}
        for label, commands in tasks(dll, data["sites"]):
            if commands:
                rows = list(measure(executable, dll, commands, encoder))
                images[name][label] = summary(rows)
                combined[label].extend(rows)
    totals = {key: summary(rows) for key, rows in combined.items()}
    save(args.output, dict(launcher_sha256=digest(executable), manifest_sha256=digest(args.manifest),
                           totals=totals, per_image=images))
    for key, record in totals.items():
        print(key, record)


if __name__ == "__main__":
    main()
