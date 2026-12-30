"""Measure a known Win64 function with and without trailing unmapped bytes."""

from argparse import ArgumentParser
from hashlib import sha256
import json
from pathlib import Path
from shutil import copyfile
from statistics import median
import subprocess
import time

from run_modules import digest, load, pe_layout, save
from run_reference import check_records, run_ghidra, run_ida


def reopen(tool, executable, binary, previous, out):
    scripts = Path(__file__).resolve().parent
    if tool == "ida":
        cmd = [executable, "-A", f"-L{out / 'ida.log'}",
               f'-S"{scripts / "export_ida_calls.py"}" "{out}" ms modules',
               previous / (binary.stem + ".i64")]
    else:
        cmd = [executable, previous / "ghidra", "calls", "-process", binary.name,
               "-readOnly", "-noanalysis", "-scriptPath", scripts, "-postScript",
               "ExportGhidraCalls.java", out, "modules"]
    with (out / "reopen.log").open("wb") as log:
        subprocess.run(cmd, stdout=log, stderr=subprocess.STDOUT, check=True)
    check_records(out, binary.stem, tool)


def run_local(executable, binary, entries, out):
    # Open by address directly. Avoid loading the test image in the scorer.
    elapsed, texts = [], []
    with subprocess.Popen([executable, binary, "--session", "--json=v1", "--gpu=off"],
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
        for entry in entries:
            began = time.perf_counter_ns()
            proc.stdin.write(f"explain rva:{entry:x} 4096\n".encode())
            proc.stdin.flush()
            page = json.loads(proc.stdout.readline())
            elapsed.append(time.perf_counter_ns() - began)
            if len(elapsed) == 1:
                first = time.time_ns() // 1_000_000
            if page.get("limited") or page.get("error") or not page.get("lines"):
                raise ValueError(f"Incomplete body: {binary}, {entry:x}")
            texts.append("\n".join(row["text"] for row in page["lines"]))
        proc.stdin.close()
        if proc.wait(timeout=30):
            raise RuntimeError("DFA session failed")
    return first, elapsed, texts


def collect(tool, exe, binary, entry, count, out, previous):
    out.mkdir(parents=True)
    entries = [entry] * count
    save(out / (binary.stem + ".entries"), entries)
    save(out / (binary.stem + ".probes.json"), dict(asm=[], rva=0, size=0, words=[]))
    start = time.time_ns() // 1_000_000
    if tool == "dfa":
        first, elapsed, bodies = run_local(exe, binary, entries, out)
    else:
        if previous is None:
            (run_ida if tool == "ida" else run_ghidra)(exe, out, [binary], modules=True)
        else:
            reopen(tool, exe, binary, previous, out)
        m = load(out / f"{binary.stem}.{tool}.metrics.json")
        first, elapsed = m["first_ms"], [ns for _, ns in m["read_ns"]]
        with (out / f"{binary.stem}.{tool}.jsonl").open(encoding="utf8") as f:
            bodies = [row[3] for row in map(json.loads, f) if row[1] == "ok"]
    if len(elapsed) != count or len(bodies) != count or not all(bodies):
        raise ValueError("Selected function was not returned every time")
    return dict(first_ms=first - start, repeat_us=median(elapsed[1:]) / 1000,
                unique=len(set(bodies)), body_sha256=sha256(bodies[0].encode()).hexdigest())


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("image", type=Path)
    cli.add_argument("entry", type=lambda value: int(value, 16))
    cli.add_argument("out", type=Path)
    for t in ("dfa", "ida", "ghidra"):
        cli.add_argument("--" + t, type=Path, required=True)
    cli.add_argument("--extra-mib", nargs="+", type=int, default=[0, 512])
    cli.add_argument("--repeat", type=int, default=16)
    args = cli.parse_args()
    image = args.image.resolve(strict=True)
    if args.entry not in pe_layout(image)[2] or args.repeat < 1 or min(args.extra_mib) < 0:
        cli.error("Expected an exported or unwind entry, a positive repeat count and nonnegative sizes")
    results = dict(sha256=digest(image), entry=args.entry, repeat=args.repeat, measurements=[])
    for mib in args.extra_mib:
        directory = args.out.resolve() / str(mib)
        directory.mkdir(parents=True)
        binary = directory / image.name
        copyfile(image, binary)
        with binary.open("ab") as stream:
            zeros = bytes(1 << 20)
            for _ in range(mib):
                stream.write(zeros)
        for tool in ("dfa", "ida", "ghidra"):
            previous = None
            for phase in ("new", "reopen"):
                out = directory / tool / phase
                metrics = collect(tool, getattr(args, tool).resolve(strict=True), binary, args.entry,
                                  args.repeat + 1, out, previous)
                previous = out
                results["measurements"].append(dict(tool=tool, extra_mib=mib, phase=phase, **metrics))
                save(args.out / "results.json", results)
                print(mib, tool, phase, metrics["first_ms"], metrics["repeat_us"], metrics["unique"], flush=True)


if __name__ == "__main__":
    main()
