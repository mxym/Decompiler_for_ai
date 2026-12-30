"""Measure the first page for each distinct literal in one compact DFA session.

An optional UTF-8 file supplies one literal per line. An optional baseline
checks the offset, encoding and ordering of each page. An indexed query may
already know that the remaining suffix is empty, so limited may differ.
"""
import argparse
from hashlib import sha256
import json
from math import ceil
from pathlib import Path
from statistics import median
import subprocess
from time import perf_counter_ns

DEFAULT_WORDS = (
    "invalid configuration", "File not found", "error", "OpenCL", "sqlite3_open",
    "connection timeout", "dfa_nonexistent_marker_736251", "configuration", "GET", "Unable to open file",
    "Unsupported file format", "failed to initialize", "Graphics Device", "no such file or directory",
    "Cannot open input file", "connect timeout", "version mismatch", "Invalid parameter",
    "Unexpected end of file", "not enough memory", "EnableLogging", "--disable-extensions",
    "Resource directory", "Unrecognized command", "archive member", "Windows version", "LLVM version",
    "ReadFile", "DebugInfo", "Processing file", "GetCurrentDirectoryW", "Actual size", "environment variable",
    "Include path", "unable to find", "internal compiler error", "boundary conditions", "unsupported option",
    "Maximum size", "Syntax error", "Build configuration", "failed to load",
    "toast", "valid", "empty", "Event", "Async", "cargo", "stack", "ctype",
    "Proxy", "Local", "Range", "EXTRA", "Unmap", "Win32", "int64", "Blobs",
)


def measure(executable, target, words, gpu, region=""):
    results, durations = [], []
    command = f"search region={region} " if region else "search "
    with subprocess.Popen([executable.resolve(), target, "--session", "--json=v1", f"--gpu={gpu}"],
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
        try:
            for word in words:
                request = (command + word + "\n").encode()
                start = perf_counter_ns()
                proc.stdin.write(request)
                proc.stdin.flush()
                line = proc.stdout.readline()
                durations.append((perf_counter_ns()-start)/1e6)
                reply = json.loads(line)
                if "hits" not in reply:
                    raise RuntimeError(reply)
                results.append(reply["hits"])
        finally:
            proc.stdin.close()
        if proc.wait(timeout=30):
            raise RuntimeError("DFA session failed")
    ordered = sorted(durations)
    print(json.dumps({
        "exe": executable.name, "gpu": gpu, "file_bytes": target.stat().st_size, "region": region,
        "queries": len(words), "hits": sum(map(len,results)),
        "first_ms": round(durations[0],3), "total_ms": round(sum(durations),3),
        "median_ms": round(median(ordered),3), "p95_ms": round(ordered[ceil(len(ordered)*.95)-1],3),
        "pages_sha256": sha256(json.dumps(results,sort_keys=True).encode()).hexdigest(),
    }), flush=True)
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("executable",type=Path)
    parser.add_argument("input",type=Path)
    parser.add_argument("--baseline",type=Path)
    parser.add_argument("--gpu",choices=["off","auto","on"],default="auto")
    parser.add_argument("--words",type=Path)
    parser.add_argument("--region",default="",help="section name or hexadecimal START..END file range")
    args=parser.parse_args()
    words=args.words.read_text(encoding="utf-8-sig").splitlines() if args.words else DEFAULT_WORDS
    if not words or not all(words) or len(set(words))!=len(words):
        parser.error("expected distinct nonempty search literals")
    before=measure(args.baseline,args.input,words,args.gpu,args.region) if args.baseline else None
    after=measure(args.executable,args.input,words,args.gpu,args.region)
    if before is not None and before!=after:
        i=next(i for i,pair in enumerate(zip(before,after)) if pair[0]!=pair[1])
        raise RuntimeError(f"query {i+1} ({words[i]!r}) differs: {before[i]!r} vs {after[i]!r}")


if __name__=="__main__":
    main()
