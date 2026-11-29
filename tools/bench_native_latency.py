"""Measure fresh-process CLI startup and per-address latency during a verified full-file scan.

The scan corpus must end in the supplied UTF-8 needle, with no earlier match.
Each measurement checks its result. Percentiles include the complete client
round trip. The persistent process startup is reported separately.
"""
import argparse
import json
import math
import mmap
from pathlib import Path
import random
from statistics import median
import struct
import subprocess
import time


def starts(path, count):
    with path.open("rb") as f, mmap.mmap(f.fileno(), 0, access=mmap.ACCESS_READ) as data:
        (pe,) = struct.unpack_from("<I", data, 60)
        opt = pe + 24
        sh = opt + struct.unpack_from("<H", data, pe + 20)[0]
        directory, size = struct.unpack_from("<II", data, opt + 136)
        for i in range(struct.unpack_from("<H", data, pe + 6)[0]):
            rva, raw_size, raw = struct.unpack_from("<III", data, sh + 40 * i + 12)
            if rva <= directory < rva + raw_size:
                base = raw + directory - rva
                size = min(size, raw_size - (directory - rva), len(data) - base)
                break
        else:
            raise ValueError("no file-backed .pdata table")
        rows = (struct.unpack_from("<II", data, base + i * 12) for i in range(size // 12))
        return random.Random(3239).sample(sorted({a for a, b in rows if 32 <= b - a <= 160}), count)


def stats(samples):
    ordered = sorted(samples)
    return {
        "n": len(samples),
        "median_ms": round(median(samples), 3),
        "p95_ms": round(ordered[math.ceil(0.95 * len(ordered)) - 1], 3),
    }


def profile(exe, target, addresses, stream, scanner=None):
    timings = {"version": [], "asm_cli": []}
    cmd = [exe, target, "--native-limit=4", "--json"]
    session = None
    try:
        if stream:
            t = time.perf_counter_ns()
            session = subprocess.Popen([*cmd, "--asm=-"], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
            session.stdin.write(b"entry\n")
            session.stdin.flush()
            assert json.loads(session.stdout.readline())["lines"]
            first = (time.perf_counter_ns() - t) / 1e6
            timings["asm_pipe"] = []
        for i, ip in enumerate(addresses):
            addr = hex(ip)
            expected = {}
            # Rotate order to spread scheduler and filesystem noise among modes.
            modes = list(timings)
            rotation = i % len(modes)
            for mode in modes[rotation:] + modes[:rotation]:
                t = time.perf_counter_ns()
                if mode == "asm_pipe":
                    session.stdin.write(addr.encode("ascii") + b"\n")
                    session.stdin.flush()
                    out = session.stdout.readline()
                else:
                    args = [exe, "--version"] if mode == "version" else [*cmd, "--asm=" + addr]
                    out = subprocess.run(args, check=True, capture_output=True).stdout
                elapsed = (time.perf_counter_ns() - t) / 1e6
                if mode == "version":
                    assert out.startswith(b"dfa ")
                else:
                    result = json.loads(out)
                    assert result["lines"][0]["rva"] == ip
                    expected[mode] = result
                timings[mode].append(elapsed)
            if stream:
                assert expected["asm_cli"] == expected["asm_pipe"]
            if scanner and scanner.poll() is not None:
                raise RuntimeError("scan completed during measurements; use a larger input or fewer queries")
        result = {k: stats(v) for k, v in timings.items()}
        if stream:
            result["first_response_ms"] = round(first, 3)
        return result
    finally:
        if session:
            session.stdin.close()
            session.stdout.close()
            if session.wait(timeout=10):
                raise RuntimeError("query session failed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("exe", type=Path)
    parser.add_argument("pe", type=Path)
    parser.add_argument("--scan-file", type=Path, required=True)
    parser.add_argument("--tail-needle", required=True)
    parser.add_argument("--queries", type=int, default=96)
    parser.add_argument("--rounds", type=int, default=3)
    parser.add_argument("--no-stream", action="store_true")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if min(args.queries, args.rounds) < 1:
        parser.error("positive query count and rounds required")
    addresses = starts(args.pe, args.queries)
    exe, target = args.exe.resolve(), args.pe.resolve()
    results = []
    for _ in range(args.rounds):
        idle = profile(exe, target, addresses, not args.no_stream)
        start = time.perf_counter()
        with subprocess.Popen(
            [exe, args.scan_file, "--json", "--search=" + args.tail_needle],
            stdout=subprocess.PIPE, stderr=subprocess.PIPE,
        ) as scan:
            try:
                time.sleep(0.25)
                busy = profile(exe, target, addresses, not args.no_stream, scan)
                stdout, stderr = scan.communicate(timeout=180)
            finally:
                if scan.poll() is None:
                    scan.kill()
                    scan.wait()
            elapsed = time.perf_counter() - start
            assert scan.returncode == 0, stderr
            assert json.loads(stdout)["offset"] == args.scan_file.stat().st_size - len(args.tail_needle.encode())
        row = {"idle": idle, "during_scan": busy, "scan_seconds": round(elapsed, 3)}
        print(json.dumps(row), flush=True)
        results.append(row)
    if args.output:
        args.output.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
