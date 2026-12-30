"""Measure native function views and the JSON an AI receives with o200k_base.

Only this benchmark imports tiktoken. The product and the static query tests
run offline without it. Sampling includes large functions and partial views.
"""
import argparse
from contextlib import contextmanager
from functools import partial
import json
import math
import mmap
from pathlib import Path
import random
import re
from statistics import median
import struct
import subprocess
from time import perf_counter


# A textual visibility metric. It says nothing about branch correctness.
_FLOW = re.compile(
    r"\b(?:if|while|loop|for|switch|goto|call|tail|j(?:mp|n?[abgl]e?|n?[ceopsz]|p[eo]|[er]?cxz))(?=[ (])")


def first_flow(answer):
    return any(_FLOW.search(line["text"]) for line in answer["lines"])


def functions(path, per_range):
    with path.open("rb") as f, mmap.mmap(f.fileno(), 0, access=mmap.ACCESS_READ) as data:
        pe, = struct.unpack_from("<I", data, 60)
        machine, sections = struct.unpack_from("<HH", data, pe+4)
        optional_bytes, = struct.unpack_from("<H", data, pe+20)
        if data[pe:pe+4] != b"PE\0\0" or machine != 0x8664:
            raise ValueError("expected x86-64 PE")
        directory, size = struct.unpack_from("<II", data, pe+24+136)
        for i in range(sections):
            row = pe+24+optional_bytes+i*40
            rva, raw, offset = struct.unpack_from("<III", data, row+12)
            if rva <= directory < rva+raw:
                start = offset+directory-rva
                size = min(size, raw-(directory-rva), len(data)-start)
                break
        else:
            raise ValueError("no file-backed exception table")
        buckets = [set() for _ in range(5)]
        for pos in range(start, start+size-11, 12):
            a, b = struct.unpack_from("<II", data, pos)
            size_bytes = b - a
            if size_bytes >= 8:
                group = sum(size_bytes > bound for bound in (64, 256, 1024, 16383))
                buckets[group].add(a)
    rand = random.Random(159)
    return [a for bucket in buckets for a in rand.sample(sorted(bucket), min(len(bucket), per_range))]


def page(exe, path, ip, mode, limit=None, skip=0):
    args = {"function-asm": [f"--asm=func:0x{ip:x}"],
            "decompile": [f"--explain=0x{ip:x}", "--detail=full"]}
    cmd = [exe, path, *args.get(mode, [f"--{mode}=0x{ip:x}"]), "--json=v1"]
    if limit is not None:
        cmd.extend([f"--native-limit={limit}", f"--native-skip={skip}"])
    raw = subprocess.run(cmd, capture_output=True, check=True).stdout.decode("utf8").rstrip("\r\n")
    return raw, json.loads(raw)


@contextmanager
def reader(exe, path, session):
    if not session:
        yield partial(page, exe, path)
        return
    with subprocess.Popen([exe, path, session, "--json=v1"], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
        scope = None

        def read(ip, mode, limit=None, skip=0, *, suffix=""):
            nonlocal scope
            prefix = {"function-asm": "asm func:", "decompile": "explain detail=full "}.get(mode, mode + " ")
            command = f"{prefix}rva:{ip:x}{suffix}"
            if limit is not None:
                command += f" {limit} {skip}"
            proc.stdin.write((command + "\n").encode("ascii"))
            proc.stdin.flush()
            raw = proc.stdout.readline().decode("utf8").rstrip("\r\n")
            if not raw:
                raise RuntimeError(f"session ended while reading {command}")
            answer = json.loads(raw)
            if "error" in answer:
                raise RuntimeError(f"{command} failed: {answer['error']}")
            if answer.get("scope_ref") == "prev" and scope is not None:
                answer["scope"] = scope
            scope = answer.get("scope")
            return raw, answer

        try:
            yield read
        finally:
            proc.stdin.close()
        if proc.wait(timeout=30):
            raise RuntimeError("query session failed")


def view(read, ip, mode, encoding):
    start = perf_counter()
    skip = 0
    text, replies = [], []
    while True:
        raw, result = read(ip, mode, 4096, skip)
        if mode == "explain":
            replies.append(raw)
        text.extend(f"+0x{r['rva']:x}  {r['text']}" for r in result["lines"])
        if not result["limited"]:
            break
        if result["next_skip"] <= skip:
            raise RuntimeError(f"non-advancing page for {mode} at {ip:x}")
        skip = result["next_skip"]
    elapsed = (perf_counter() - start) * 1000
    tokens = sum(len(encoding.encode_ordinary(reply)) for reply in replies)
    return "\n".join([*text, result["scope"]])+"\n", result["scope"], elapsed, tokens


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("executable", type=Path)
    parser.add_argument("input", type=Path)
    parser.add_argument("--per-range", type=int, default=24)
    parser.add_argument("--session", nargs="?", choices=("compact", "full"), const="compact",
                        help="measure explain and follow-up calls together, optionally with full rows")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if args.per_range < 1:
        parser.error("--per-range must be positive")
    import tiktoken
    encoding = tiktoken.get_encoding("o200k_base")
    rows = []
    modes = ["function-asm", "decompile", "explain"]
    addresses = functions(args.input, args.per_range)
    if args.session:
        random.Random(7107).shuffle(addresses)
    flag = "--session=full" if args.session == "full" else "--session" if args.session else None
    with reader(args.executable.resolve(), args.input.resolve(), flag) as read:
        for ip in addresses:
            row = {"rva": ip}
            if args.session:
                # Query this address before any full view can prime a cache.
                # Count the original JSON, including compact scope references.
                start = perf_counter()
                first, answer = read(ip, "explain")
                middle = perf_counter()
                calls, _ = read(ip, "calls")
                end = perf_counter()
                row.update(explain_ms=(middle-start)*1000, calls_ms=(end-middle)*1000,
                           pair_ms=(end-start)*1000, first_limited=answer["limited"],
                           calls_tokens=len(encoding.encode_ordinary(calls)))
            for mode in modes:
                text, scope, elapsed, explored = view(read, ip, mode, encoding)
                row[mode] = len(encoding.encode_ordinary(text))
                if mode == "explain":
                    if not args.session:
                        first, answer = read(ip, mode)
                    row["first_page_flow"] = first_flow(answer)
                    row["first_page_tokens"] = len(encoding.encode_ordinary(first))
                    row["explored_tokens"] = explored
                    row["representation"] = scope.split(";")[0]
                    row["partial"] = "partial:" in scope
                    row["latency_ms"] = round(elapsed, 3)
            rows.append(row)
    if not rows:
        raise ValueError("no eligible functions")
    complete = [row for row in rows if not row["partial"]]
    total = {m:sum(row[m] for row in complete) for m in modes}
    summary = dict(input=args.input.name, tokenizer=encoding.name, functions=len(rows), complete=len(complete),
                   first_page_tokens=sum(r["first_page_tokens"] for r in rows),
                   first_page_flow=sum(r["first_page_flow"] for r in rows),
                   explored_tokens=sum(r["explored_tokens"] for r in rows),
                   tokens=total, reduction_pct=round(100*(1-total["explain"]/total["function-asm"]),2) if complete else None,
                   selected_assembly=sum(r["representation"]=="assembly" for r in complete),
                   longer_than_assembly=sum(r["explain"]>r["function-asm"] for r in complete))
    if args.session:
        summary.update(session=args.session, first_limited=sum(r["first_limited"] for r in rows),
                       calls_tokens=sum(r["calls_tokens"] for r in rows))
        for key in ("explain_ms", "calls_ms", "pair_ms"):
            values = sorted(row[key] for row in rows)
            summary[key] = dict(total=round(sum(values), 3), median=round(median(values), 3),
                                p95=round(values[math.ceil(len(values)*.95)-1], 3),
                                p99=round(values[math.ceil(len(values)*.99)-1], 3))
    else:
        summary["median_cli_ms"] = round(median(r["latency_ms"] for r in rows), 2)
    print(json.dumps(summary))
    if args.output:
        args.output.write_text(json.dumps(dict(summary=summary,functions=rows),indent=2)+"\n", encoding="utf-8")


if __name__ == "__main__":
    main()
