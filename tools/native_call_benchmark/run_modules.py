"""Collect one fresh Win64 benchmark per image. Inputs are data, never executed."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import sys
import time
import traceback

import capstone as cs
import pefile

from ground_truth import call_target
from run_reference import run_ghidra, run_ida


def load(path):
    return json.loads(path.read_bytes())


def save(path, value):
    tmp = path.with_suffix(path.suffix + ".tmp")
    tmp.write_text(json.dumps(value, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    tmp.replace(path)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def spread(values, count):
    """Pick fixed ranks across a population, independent of any tool's answers."""
    if len(values) <= count:
        return list(values)
    return [values[i * (len(values) - 1) // (count - 1)] for i in range(count)]


def pe_layout(path):
    pe = pefile.PE(str(path), fast_load=True)
    pe.parse_data_directories([0, 3])
    if pe.FILE_HEADER.Machine != 0x8664:
        raise ValueError(f"Expected a Win64 image: {path}")
    ranges = {e.struct.BeginAddress: e.struct.EndAddress
              for e in getattr(pe, "DIRECTORY_ENTRY_EXCEPTION", [])}
    exports = {e.address for e in getattr(getattr(pe, "DIRECTORY_ENTRY_EXPORT", None), "symbols", [])
               if not e.forwarder}
    return pe, ranges, sorted(set(ranges) | exports)


def section(pe):
    rdata = next(s for s in pe.sections if s.Name.rstrip(b"\0") == b".rdata")
    return rdata.VirtualAddress, rdata.PointerToRawData, min(rdata.SizeOfRawData, rdata.Misc_VirtualSize)


def words_for(data):
    narrow = re.findall(rb"[a-zA-Z][a-zA-Z0-9_]{6,}", data)
    wide = re.findall(rb"(?:[a-zA-Z0-9_]\x00){7,}", data)
    words = set(spread(sorted({v[:14].decode("ascii") for v in narrow}), 16))
    words.update(spread(sorted({v[:28].decode("utf-16le") for v in wide}), 8))
    for missing in ("Qz9NeverPresent4", "N0MatchP8X"):
        if missing.encode() not in data and missing.encode("utf-16le") not in data:
            words.add(missing)
    return sorted(words)


def plan(binary, truth, out):
    image_hash = digest(binary)
    pe, ranges, entries = pe_layout(binary)
    if truth["binary_sha256"] != image_hash or entries != truth["entries"] or not entries:
        raise ValueError(f"Image, compiler record or entry list mismatch: {binary}")
    ids = set(entries)
    if any(call_target(pe, int(pc)) != site["target"] or site["caller"] not in ids
           for pc, site in truth["sites"].items()):
        raise ValueError(f"Unverified call in {binary}")
    rva, _, size = section(pe)
    words = words_for(pe.get_data(rva, size))
    # Consult neither DWARF nor the three tools for instruction probes.
    decoder = cs.Cs(cs.CS_ARCH_X86, cs.CS_MODE_64)
    offsets = set(entries)
    for start, end in sorted(ranges.items()):
        if 0 < end - start <= (1 << 20):
            offsets.update(pc for pc, _, _, _ in decoder.disasm_lite(pe.get_data(start, end - start), start))
    probes = dict(asm=spread(sorted(offsets), 512), rva=rva, size=size, words=words)
    save(out / (binary.stem + ".entries"), entries)
    save(out / (binary.stem + ".probes.json"), probes)
    return entries


def collect(tool, executable, directory, sample, output):
    name = sample["name"]
    binary = directory / (name + ".dll")
    reference = directory / (name + ".truth.json")
    if sample["sha256"] != digest(binary) or sample["truth_sha256"] != digest(reference):
        raise ValueError(f"Changed input: {name}")
    out = output / tool / name
    done = out / "done.json"
    if done.exists():
        prior = load(done)
        if prior["sample"] != sample or prior["tool"] != tool or prior["launcher_sha256"] != digest(executable):
            raise ValueError(f"Incompatible previous result: {out}")
        for file, checksum in prior["artifacts"].items():
            if digest(out / file) != checksum:
                raise ValueError(f"Stale output: {file}")
        return
    if out.exists():
        raise FileExistsError(f"Partial run at {out}. Keep it for inspection and retry in a fresh directory.")
    out.mkdir(parents=True, exist_ok=False)
    entries = plan(binary, load(reference), out)
    info = dict(tool=tool, sample=sample, launcher_sha256=digest(executable))
    if tool == "dfa":
        from export_dfa_modules import run_dfa
        run = run_dfa
    else:
        run = run_ida if tool == "ida" else run_ghidra
    start = time.time_ns() // 1_000_000
    begin = time.perf_counter_ns()
    run(executable, out, [binary], modules=True)
    info["wall_ms"] = (time.perf_counter_ns() - begin) / 1e6
    if tool == "ghidra":
        log = (out / "ghidra.stdout.log").read_text(encoding="utf-8", errors="replace")
        if "REPORT: Analysis succeeded for file:" not in log or re.search(
                r"analysis timed out|analysis timeout exceeded", log, re.I):
            raise RuntimeError(f"Check Ghidra analysis status for {name}")
    paths = [name + suffix for suffix in (".entries", ".probes.json", f".{tool}.jsonl",
                                         f".{tool}.metrics.json")]
    metrics = load(out / paths[-1])
    reads = metrics["read_ns"]
    info["first_entry"] = reads[0][0] if reads else None
    info["first_ms"] = metrics["first_ms"] - start if reads else None
    info["version"] = metrics["version"]
    info["artifacts"] = {file: digest(out / file) for file in paths}
    save(done, info)
    print(tool, name, len(reads), "/", len(entries), info["first_ms"], "ms to first body", flush=True)


def prepare(directory, family_map=None):
    files = sorted(directory.glob("*.dll"))
    names = {f.stem for f in files}
    if not files or any(not re.fullmatch(r"[\w.-]+", n) or n in (".", "..") for n in names):
        raise ValueError("Supply DLLs with distinct, simple file names")
    families = load(family_map) if family_map else {}
    if set(families) - names or any(not isinstance(v, str) or not v for v in families.values()):
        raise ValueError("Invalid family map")
    samples = []
    for binary in files:
        reference = directory / (binary.stem + ".truth.json")
        fingerprint = digest(binary)
        if load(reference)["binary_sha256"] != fingerprint:
            raise ValueError(f"Wrong compiler record for {binary.name}")
        samples.append(dict(name=binary.stem, family=families.get(binary.stem, binary.stem),
                            sha256=fingerprint, truth_sha256=digest(reference)))
    manifest = directory / "manifest.json"
    if manifest.exists():
        raise FileExistsError(manifest)
    save(manifest, samples)
    print(len(samples), "images in", len({row["family"] for row in samples}), "projects")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    if sys.argv[1:2] == ["prepare"]:
        cli.add_argument("prepare")
        cli.add_argument("directory", type=Path)
        cli.add_argument("--families", type=Path, help="Optional JSON map from DLL stems to project names")
        args = cli.parse_args()
        prepare(args.directory, args.families)
        return
    cli.add_argument("tool", choices=("ghidra", "ida", "dfa"))
    cli.add_argument("executable", type=Path)
    cli.add_argument("manifest", type=Path)
    cli.add_argument("output", type=Path)
    cli.add_argument("--only", nargs="+", help="Run a subset by file stem")
    args = cli.parse_args()
    manifest = args.manifest.resolve(strict=True)
    exe = args.executable.resolve(strict=True)
    samples = load(manifest)
    names = {s["name"] for s in samples}
    if not samples or len(names) != len(samples) or any(not re.fullmatch(r"[\w.-]+", n)
            or n in (".", "..") for n in names) or set(args.only or []) - names:
        cli.error("Invalid, duplicate or unknown sample name")
    failed = []
    for sample in samples:
        if args.only and sample["name"] not in args.only:
            continue
        try:
            collect(args.tool, exe, manifest.parent, sample, args.output.resolve())
        except Exception:
            traceback.print_exc()
            failed.append(sample["name"])
    if failed:
        raise SystemExit("Failed samples: " + ", ".join(failed))


if __name__ == "__main__":
    main()
