"""Compare complete, user-visible native function views with the o200k_base tokenizer.

Only this benchmark imports tiktoken. The product and the static query tests
run offline without it. Sampling draws equally from three .pdata size ranges.
"""
import argparse
import json
import mmap
from pathlib import Path
import random
from statistics import median
import struct
import subprocess
from time import perf_counter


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
        buckets = [set(), set(), set()]
        for pos in range(start, start+size-11, 12):
            a, b = struct.unpack_from("<II", data, pos)
            if 8 <= b-a <= 1024:
                buckets[0 if b-a <= 64 else 1 if b-a <= 256 else 2].add(a)
    rand = random.Random(159)
    return [a for bucket in buckets for a in rand.sample(sorted(bucket), min(len(bucket), per_range))]


def view(exe, path, ip, mode):
    start = perf_counter()
    skip = 0
    text = []
    while True:
        cmd = [exe, path, f"--{mode}={ip:x}", "--native-limit=4096", f"--native-skip={skip}", "--json"]
        result = json.loads(subprocess.run(cmd, capture_output=True, check=True).stdout)
        text.extend(f"+0x{r['rva']:x}  {r['text']}" for r in result["lines"])
        if not result["limited"]:
            break
        skip = result["next_skip"]
    return "\n".join([*text, result["scope"]])+"\n", result["scope"], (perf_counter()-start)*1000


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("executable", type=Path)
    parser.add_argument("input", type=Path)
    parser.add_argument("--per-range", type=int, default=24)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if args.per_range < 1:
        parser.error("--per-range must be positive")
    import tiktoken
    encoding = tiktoken.get_encoding("o200k_base")
    rows = []
    modes = ["function-asm", "decompile", "explain"]
    for ip in functions(args.input, args.per_range):
        row = {"rva": ip}
        for mode in modes:
            text, scope, elapsed = view(args.executable.resolve(), args.input.resolve(), ip, mode)
            row[mode] = len(encoding.encode_ordinary(text))
            if mode == "explain":
                row["representation"] = scope.split(";")[0]
                row["partial"] = "partial:" in scope
                row["latency_ms"] = round(elapsed, 2)
        rows.append(row)
    if not rows:
        raise ValueError("no eligible functions")
    complete = [row for row in rows if not row["partial"]]
    if not complete:
        raise ValueError("no complete function views")
    total = {m:sum(row[m] for row in complete) for m in modes}
    summary = dict(input=args.input.name, tokenizer=encoding.name, functions=len(rows), complete=len(complete),
                   tokens=total, reduction_pct=round(100*(1-total["explain"]/total["function-asm"]),2),
                   selected_assembly=sum(r["representation"]=="assembly" for r in complete),
                   longer_than_assembly=sum(r["explain"]>r["function-asm"] for r in complete),
                   median_cli_ms=round(median(r["latency_ms"] for r in rows),2))
    print(json.dumps(summary))
    if args.output:
        args.output.write_text(json.dumps(dict(summary=summary,functions=rows),indent=2)+"\n", encoding="utf-8")


if __name__ == "__main__":
    main()
