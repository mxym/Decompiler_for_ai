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
from export_dfa_calls import CallAnchors, body, named_export_forms


def measure(executable, binary, truth, encoder, route="list"):
    data = json.loads(truth.read_bytes())
    if sha256(binary.read_bytes()).hexdigest() != data["binary_sha256"]:
        raise ValueError(f"Wrong binary for {truth}")
    by_entry = defaultdict(list)
    for site, item in data["sites"].items():
        if item["stratum"] == "integer" and item["strict_registers"]:
            by_entry[item["caller"]].append((int(site), item["target"]))

    prior_scope = {}

    def ask(proc, command):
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
            if prior_scope.get(proc) is None:
                raise ValueError((binary, command, "missing previous scope"))
            answer["scope"] = prior_scope[proc]
        prior_scope[proc] = answer.get("scope")
        tokens = 0
        if proc is measured:
            tokens = len(encoder.encode_ordinary(request)) + len(encoder.encode_ordinary(response.decode()))
        return answer, tokens, latency

    names = CallAnchors(binary, unique_names=True).export_names

    def seek(proc, command, match, target):
        tokens = latency = 0
        for page in range(1, 257):
            answer, cost, duration = ask(proc, command if page == 1 else "next")
            tokens += cost
            latency += duration
            if any(match.search(line) or any(r[0] == target for group in named_export_forms(line, names)
                                             for r in group) for line in body(answer)):
                return answer, page, tokens, latency
            if not answer["limited"]:
                break
        raise ValueError((binary, command, match.pattern, "missing call or page budget exhausted"))

    def start():
        return subprocess.Popen([executable, binary, "--session", "--json=v1", "--gpu=off"],
                                stdin=subprocess.PIPE, stdout=subprocess.PIPE)

    # Discovery and the sequential oracle must not populate the measured
    # session's history, scope, decoded listing or planned body.
    results = []
    with start() as control, start() as measured:
        for entry, sites in sorted(by_entry.items()):
            command = f"calls direct:rva:{entry:x} 4096"
            listing = ask(control, command)[0]
            if listing["limited"]:
                raise ValueError(f"Truncated call list at {entry:x}")
            # Select by the DWARF physical PC and target. A repeated target
            # would make an independent text-only comparison ambiguous.
            occurrences = Counter(row["text"] for row in listing["lines"])
            positions = {(row["rva"], row["text"]) for row in listing["lines"]}
            for pc, target in sorted(sites):
                label = f"+0x{target:x}"
                if occurrences[label] != 1 or (pc, label) not in positions:
                    continue
                # A data address or a tail JMP may mention this RVA first.
                match = re.compile(rf"(?:\bcall[ (]\+0x|\bsub_|/\* \+0x){target:x}(?![0-9a-fA-F])")
                cost = duration = requests = 0
                at = f"explain rva:{pc:x}"
                query = at if route == "read" else f"explain call:rva:{pc:x}"
                if route in ("list", "paged-list"):
                    listing_query = command if route == "list" else f"calls direct:rva:{entry:x}"
                    while True:
                        chunk, n, dt = ask(measured, listing_query)
                        cost += n
                        duration += dt
                        requests += 1
                        index = next((i for i, r in enumerate(chunk["lines"], 1)
                                      if (r["rva"], r["text"]) == (pc, label)), None)
                        if index is not None:
                            query = f"explain @{index}"
                            break
                        if not chunk["limited"] or requests >= 4096:
                            raise ValueError((binary, hex(pc), "site not in measured listing"))
                        listing_query = "next"
                answer, pages, tokens, latency = seek(measured, query, match, target)
                following = ask(measured, "next")[0] if answer["limited"] else None
                expected = seek(control, at, match, target)[0]
                after = ask(control, "next")[0] if expected["limited"] else None
                if (answer, following) != (expected, after):
                    raise ValueError((binary, hex(pc), "page differs from sequential read"))
                results.append((pages, tokens + cost, latency + duration, pages + requests))
        for proc in (measured, control):
            proc.stdin.close()
            if proc.wait(timeout=60):
                raise RuntimeError(f"Session failed on {binary}")
    return results


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("executable", type=Path)
    cli.add_argument("--route", choices=("list", "paged-list", "address", "read"), default="list")
    cli.add_argument("--pair", nargs=2, action="append", type=Path, required=True, metavar=("DLL", "TRUTH"))
    args = cli.parse_args()
    encoder = tiktoken.get_encoding("o200k_base")
    rows = []
    for binary, truth in args.pair:
        rows.extend(measure(args.executable.resolve(), binary, truth, encoder, args.route))
    if not rows:
        raise ValueError("No uniquely identifiable direct call")
    pages, tokens, ns, requests = zip(*rows)
    p95 = (len(rows)*95+99)//100-1
    print(json.dumps(dict(route=args.route, tasks=len(rows), requests=sum(requests),
                          one_page=pages.count(1), body_pages=sum(pages),
                          tokens=sum(tokens), p95_tokens=sorted(tokens)[p95],
                          total_ms=sum(ns)/1e6, p95_ms=sorted(ns)[p95]/1e6)))


if __name__ == "__main__":
    main()
