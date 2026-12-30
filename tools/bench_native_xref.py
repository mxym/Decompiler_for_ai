"""Measure PE64 xref construction and reuse in isolated caches on real inputs.

Install psutil to include process working-set measurements. Cold means an empty
analysis cache. The operating system manages the filesystem cache throughout.
"""
import argparse
import hashlib
import json
import mmap
import os
from pathlib import Path
from statistics import median
import struct
import subprocess
import tempfile
from time import perf_counter, sleep

try:
    import psutil
except ImportError:
    psutil = None


def executable_bytes(path):
    with path.open("rb") as src, mmap.mmap(src.fileno(), 0, access=mmap.ACCESS_READ) as data:
        pe, = struct.unpack_from("<I", data, 60)
        machine, count = struct.unpack_from("<HH", data, pe + 4)
        opt_size, = struct.unpack_from("<H", data, pe + 20)
        if data[pe:pe + 4] != b"PE\0\0" or machine != 0x8664:
            raise ValueError(f"{path} is not an x86-64 PE")
        image_size, = struct.unpack_from("<I", data, pe + 24 + 56)
        sections = pe + 24 + opt_size
        total = 0
        for i in range(count):
            row = sections + 40 * i
            virtual, rva, raw, offset = struct.unpack_from("<IIII", data, row + 8)
            flags, = struct.unpack_from("<I", data, row + 36)
            if flags & 0x20000000:
                total += max(0, min(virtual or raw, raw, len(data) - offset, image_size - rva))
        return total


def query(program, path, env, measure_memory):
    cmd = [program, path, "--xref=entry", "--native-limit=1", "--json=v1"]
    start = perf_counter()
    peak = 0
    with subprocess.Popen(cmd, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE) as child:
        if measure_memory and psutil:
            process = psutil.Process(child.pid)
            while child.poll() is None:
                try:
                    mem = process.memory_info()
                    peak = max(peak, getattr(mem, "peak_wset", mem.rss))
                except psutil.NoSuchProcess:
                    break
                sleep(0.005)
        stdout, stderr = child.communicate()
        if child.returncode:
            raise RuntimeError(stderr.decode(errors="replace"))
    return json.loads(stdout), (perf_counter() - start) * 1000, peak or None


def benchmark(program, path, rounds, baseline=None):
    programs = {"candidate": program}
    if baseline:
        programs = {"baseline": baseline, **programs}
    data = {label: {"build": [], "reuse": [], "peaks": []} for label in programs}
    expected = digest = None
    for turn in range(rounds):
        order = list(programs)
        if turn % 2:
            order.reverse()
        for label in order:
            with tempfile.TemporaryDirectory() as folder:
                env = dict(os.environ, DFA_CACHE=folder)
                answer, elapsed, peak = query(programs[label], path, env, True)
                timings = data[label]
                timings["build"].append(elapsed)
                if peak is not None:
                    timings["peaks"].append(peak)
                files = list(Path(folder).rglob("*.qix"))
                if len(files) != 1:
                    raise RuntimeError(f"expected a reusable xref index, found {len(files)}")
                index = files[0]
                size = index.stat().st_size
                mtime = index.stat().st_mtime_ns
                if baseline:
                    with index.open("rb") as stream:
                        sha = hashlib.sha256()
                        for chunk in iter(lambda: stream.read(1 << 20), b""):
                            sha.update(chunk)
                    if digest is not None and digest != sha.hexdigest():
                        raise RuntimeError(f"different full index for {path} ({label})")
                    digest = sha.hexdigest()
                if expected is not None and answer != expected:
                    raise RuntimeError(f"different query answer for {path} ({label})")
                expected = answer
                for _ in range(3):
                    again, elapsed, _ = query(programs[label], path, env, False)
                    if again != answer or index.stat().st_mtime_ns != mtime:
                        raise RuntimeError("query rebuilt the index or returned different rows")
                    timings["reuse"].append(elapsed)
    result = dict(sample=path.name, executable_bytes=executable_bytes(path), rounds=rounds,
                  index_bytes=size, scope=expected["scope"])
    for label, timings in data.items():
        summary = dict(build_ms=round(median(timings["build"]), 2),
                       reuse_ms=round(median(timings["reuse"]), 2),
                       peak_working_set_bytes=max(timings["peaks"], default=None))
        if baseline:
            result[label] = dict(**summary, build_samples_ms=[round(t, 2) for t in timings["build"]])
        else:
            result.update(summary)
    if baseline:
        result["index_sha256"] = digest
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("program", type=Path)
    parser.add_argument("inputs", nargs="+", type=Path)
    parser.add_argument("--rounds", type=int, default=3)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--baseline", type=Path, help="alternate with this CLI and verify complete index equality")
    args = parser.parse_args()
    if args.rounds < 1:
        parser.error("--rounds must be positive")
    results = []
    for path in args.inputs:
        result = benchmark(args.program.resolve(), path.resolve(), args.rounds,
                           args.baseline.resolve() if args.baseline else None)
        results.append(result)
        print(json.dumps(result), flush=True)
    if args.output:
        args.output.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
