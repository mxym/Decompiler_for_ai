"""Measure address latency during a full-file scan or a same-session xref build.

The scan corpus must end in the supplied UTF-8 needle, with no earlier match.
Each measurement checks its result. Percentiles include the complete client
round trip. The persistent process startup is reported separately.
"""
import argparse
import json
import math
import mmap
import os
from pathlib import Path
import random
from statistics import median
import struct
import subprocess
import tempfile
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


def foreground(exe, target, addresses, cold_ms=None):
    """Run a fixed set of explain requests, then verify the cold index against a new process."""
    with tempfile.TemporaryDirectory() as cache:
        env = dict(os.environ, DFA_CACHE=cache)
        cmd = [exe, target, "--session", "--json=v1", "--gpu=off"]
        with subprocess.Popen(cmd, env=env, stdin=subprocess.PIPE, stdout=subprocess.PIPE) as child:
            def ask(command):
                start = time.perf_counter_ns()
                child.stdin.write((command + "\n").encode("ascii"))
                child.stdin.flush()
                raw = child.stdout.readline()
                elapsed = (time.perf_counter_ns() - start) / 1e6
                answer = json.loads(raw)
                if "error" in answer:
                    raise RuntimeError((command, answer))
                return answer, elapsed

            try:
                ask("bytes entry 1")  # isolate session startup from both measurements
                request = "xref entry 1"
                busy = cold_ms is not None
                if busy and ask(request + " &")[0] != {"pending": "xref"}:
                    raise RuntimeError("background query was not accepted")
                rows, timings = [], []
                # A burst directly after the acknowledgement can finish
                # before the indirect transfer workers even start. Spread
                # requests over the measured build, outside the RTT timer.
                start = time.perf_counter()
                for i, ip in enumerate(addresses):
                    if busy:
                        due = start + 0.85 * cold_ms / 1000 * i / len(addresses)
                        remaining = due - time.perf_counter()
                        if remaining > 0:
                            time.sleep(remaining)
                    page, elapsed = ask(f"explain rva:{ip:x} 4")
                    if not page.get("lines"):
                        raise RuntimeError((hex(ip), page))
                    rows.append(page)
                    timings.append(elapsed)
                duration = (time.perf_counter() - start) * 1000
                if busy and any(Path(cache).rglob("*.qix")):
                    raise RuntimeError("index published during sampling, reduce --queries or use a larger PE")
                refs, latency = ask("wait" if busy else request)
            finally:
                child.stdin.close()
            if child.wait(timeout=60):
                raise RuntimeError("query session failed")
        index, = Path(cache).rglob("*.qix")
        stamp = index.stat().st_mtime_ns
        fresh = subprocess.check_output(cmd, input=(request + "\n").encode("ascii"), env=env, timeout=60)
        if json.loads(fresh) != refs or index.stat().st_mtime_ns != stamp:
            raise RuntimeError("disk reuse changed the xref answer or rebuilt the index")
        return dict(stats(timings), span_ms=round(duration, 3)), latency, (rows, refs)


def xref_latency(exe, target, addresses, rounds):
    results = []
    for _ in range(rounds):
        idle, cold, expected = foreground(exe, target, addresses)
        busy, wait, answers = foreground(exe, target, addresses, cold)
        if answers != expected:
            raise RuntimeError("background xref changed the foreground or reference results")
        row = dict(idle=idle, during_xref=busy, cold_xref_ms=round(cold, 3), remaining_wait_ms=round(wait, 3))
        results.append(row)
        print(json.dumps(row), flush=True)
    return results


def profile(exe, target, addresses, stream, scanner=None):
    timings = {"version": [], "asm_cli": []}
    cmd = [exe, target, "--native-limit=4", "--json=v1"]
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
    load = parser.add_mutually_exclusive_group(required=True)
    load.add_argument("--scan-file", type=Path)
    load.add_argument("--background-xref", action="store_true", help="measure explain during same-session indexing")
    parser.add_argument("--tail-needle")
    parser.add_argument("--queries", type=int, default=96)
    parser.add_argument("--rounds", type=int, default=3)
    parser.add_argument("--no-stream", action="store_true")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if min(args.queries, args.rounds) < 1:
        parser.error("positive query count and rounds required")
    if args.scan_file and not args.tail_needle:
        parser.error("--scan-file requires --tail-needle")
    if args.background_xref and (args.tail_needle or args.no_stream):
        parser.error("--tail-needle and --no-stream are for --scan-file")
    addresses = starts(args.pe, args.queries)
    exe, target = args.exe.resolve(), args.pe.resolve()
    if args.background_xref:
        results = xref_latency(exe, target, addresses, args.rounds)
    else:
        results = scan_latency(exe, target, addresses, args)
    if args.output:
        args.output.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")


def scan_latency(exe, target, addresses, args):
    results = []
    for _ in range(args.rounds):
        idle = profile(exe, target, addresses, not args.no_stream)
        start = time.perf_counter()
        with subprocess.Popen(
            [exe, args.scan_file, "--json=v1", "--search=" + args.tail_needle],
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
    return results


if __name__ == "__main__":
    main()
