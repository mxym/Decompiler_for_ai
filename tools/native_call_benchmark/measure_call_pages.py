"""Count command and JSON tokens to reach an independently identified direct call."""

import argparse
from collections import Counter, defaultdict
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
from time import perf_counter_ns

import tiktoken


def measure(executable, binary, truth, encoder):
    data = json.loads(truth.read_bytes())
    if sha256(binary.read_bytes()).hexdigest() != data["binary_sha256"]:
        raise ValueError(f"Wrong binary for {truth}")
    by_entry = defaultdict(list)
    for site, item in data["sites"].items():
        if item["stratum"] == "integer" and item["strict_registers"]:
            by_entry[item["caller"]].append((int(site), item["target"]))

    prior_scope = None

    def ask(command):
        nonlocal prior_scope
        request = command + "\n"
        start = perf_counter_ns()
        proc.stdin.write(request.encode())
        proc.stdin.flush()
        response = proc.stdout.readline()
        latency = perf_counter_ns() - start
        answer = json.loads(response)
        if "error" in answer:
            raise ValueError((binary, command, answer["error"]))
        if answer.pop("scope_ref", None) == "prev":
            if prior_scope is None:
                raise ValueError((binary, command, "missing previous scope"))
            answer["scope"] = prior_scope
        prior_scope = answer.get("scope")
        tokens = len(encoder.encode_ordinary(request)) + len(encoder.encode_ordinary(response.decode()))
        return answer, tokens, latency

    def seek(command, match):
        tokens = latency = 0
        for page in range(1, 257):
            answer, cost, duration = ask(command if page == 1 else "next")
            tokens += cost
            latency += duration
            if any(match.search(row["text"]) for row in answer["lines"]):
                return answer, page, tokens, latency
            if not answer["limited"]:
                break
        raise ValueError((binary, command, match.pattern, "missing call or page budget exhausted"))

    results = []
    with subprocess.Popen([executable, binary, "--session-compact", "--gpu=off"],
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
        for entry, sites in sorted(by_entry.items()):
            command = f"calls direct:rva:{entry:x} 4096"
            listing = ask(command)[0]
            if listing["limited"]:
                raise ValueError(f"Truncated call list at {entry:x}")
            # Select by the DWARF physical PC and target. A repeated target
            # would make an independent text-only comparison ambiguous.
            occurrences = Counter(row["text"] for row in listing["lines"])
            positions = {(row["rva"], row["text"]): n for n, row in enumerate(listing["lines"], 1)}
            for pc, target in sorted(sites):
                label = f"+0x{target:x}"
                if occurrences[label] != 1 or (pc, label) not in positions:
                    continue
                # A data address or a tail JMP may mention this RVA first.
                match = re.compile(rf"(?:\bcall[ (]\+0x|\bsub_|/\* \+0x){target:x}(?![0-9a-fA-F])")
                _, cost, duration = ask(command)
                answer, pages, tokens, latency = seek(f"explain @{positions[pc, label]}", match)
                following = ask("next")[0] if answer["limited"] else None
                # Control queries are never charged to the task. Compare
                # the actual text, coordinates, continuation and scope.
                ask(command)
                # An explicit site starts at the function's first page
                # and keeps the same site-specific exception scope.
                expected = seek(f"explain rva:{pc:x}", match)[0]
                after = ask("next")[0] if expected["limited"] else None
                if (answer, following) != (expected, after):
                    raise ValueError((binary, hex(pc), "page differs from sequential read"))
                results.append((pages, tokens + cost, latency + duration))
        proc.stdin.close()
        if proc.wait(timeout=60):
            raise RuntimeError(f"Session failed on {binary}")
    return results


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("executable", type=Path)
    cli.add_argument("--pair", nargs=2, action="append", type=Path, required=True, metavar=("DLL", "TRUTH"))
    args = cli.parse_args()
    encoder = tiktoken.get_encoding("o200k_base")
    rows = []
    for binary, truth in args.pair:
        rows.extend(measure(args.executable.resolve(), binary, truth, encoder))
    if not rows:
        raise ValueError("No uniquely identifiable direct call")
    pages, tokens, ns = zip(*rows)
    p95 = (len(rows)*95+99)//100-1
    print(json.dumps(dict(tasks=len(rows), one_page=pages.count(1), body_pages=sum(pages),
                          tokens=sum(tokens), p95_tokens=sorted(tokens)[p95],
                          total_ms=sum(ns)/1e6, p95_ms=sorted(ns)[p95]/1e6)))


if __name__ == "__main__":
    main()
