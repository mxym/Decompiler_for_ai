"""Count directly visible Win64 field offsets in generated, separately linked C fixtures."""

from argparse import ArgumentParser
from collections import Counter, defaultdict
import json
from pathlib import Path
import re
import subprocess
import sys

import pefile

from run_modules import digest, save
from score import get_records, without_comments

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from bench_native_win_fields import FIXED, cases


# Only direct positions, including one explicit conditional argument copy.
# The expected fixture facts are withheld from both parsers.
ARG = r"\b(?:a|param_)([1-4])\b"
NUMBER = r"(0x[\da-fA-F]+|\d+)\b"
CAST = re.compile(r"\*\s*\(\s*([\w ]+?)\s*\*\s*\)\s*\(\s*" + ARG + r"\s*\+\s*" + NUMBER + r"\s*\)")
INDEX = re.compile(ARG + r"\s*\[\s*" + NUMBER + r"\s*\]")


def width(kind):
    kind = re.sub(r"\b(const|volatile|signed|unsigned)\s+", "", kind.strip())
    if kind in ("__int64", "longlong", "ulonglong", "_QWORD", "undefined8", "long long"):
        return 64
    if kind in ("__int32", "int", "uint", "long", "_DWORD", "undefined4"):
        return 32
    if kind in ("char", "_BYTE", "byte"):
        return 8
    return None


def c_fields(text):
    text = without_comments(text)
    for i, name in enumerate(("RCX", "RDX", "R8", "R9"), 1):
        text = re.sub(rf"\bin_{name}\b", f"param_{i}", text)
    signature, _, code = text.partition("{")
    pointers = {int(n): width(k) for k, n in re.findall(r"([\w ]+?)\s*\*\s*" + ARG, signature)}
    result = set()

    def record(match, n, offset, bits):
        if not bits:
            return
        after = code[match.end():].lstrip()
        update = re.match(r"(?:\+\+|--|[-+^&|*/]=)", after) or code[:match.start()].rstrip().endswith(("++", "--"))
        write = re.match(r"=(?!=)", after)
        roots = {n}
        # A merged pointer can retain two explicit input alternatives.
        # Stop at any additional assignment or intervening statement.
        prefix = code[:match.start()]
        target = rf"\b(?:a|param_){n}\b\s*=(?!=)"
        if re.search(target, prefix):
            alias = re.search(r"\bif\s*\([^;{}]+\)\s*\{?\s*" + target + r"\s*" + ARG +
                              r"\s*;\s*\}?\s*(?:return\s+)?$", prefix)
            if not alias or len(re.findall(target, prefix)) != 1:
                return
            roots.add(int(alias[1]))
        for slot in roots:
            if update or write:
                result.add((slot, offset, bits, "write"))
            if not write:
                result.add((slot, offset, bits, "read"))

    for match in CAST.finditer(code):
        kind, n, offset = match.groups()
        step = pointers.get(int(n), 8)
        if step:
            record(match, int(n), int(offset, 0) * step // 8, width(kind))
    for match in INDEX.finditer(code):
        n, index = match.groups()
        bits = pointers.get(int(n))
        if bits:
            record(match, int(n), int(index, 0) * bits // 8, bits)
    return result


def dfa_fields(reply):
    if reply.get("limited") or reply.get("error"):
        raise ValueError("Incomplete field answer")
    result = set()
    for line in reply["lines"]:
        text = line["text"]
        if "(if saved args intact)" in text or "(first pass)" in text:
            continue
        sources = [text]
        selected = re.fullmatch(r"\([^?]+ \? (arg[1-4]\+0x[\da-f]+) : (arg[1-4]\+0x[\da-f]+)\) (.+)", text)
        if selected:
            sources = [selected[k] + " " + selected[3] for k in (1, 2)]
        for source in sources:
            m = FIXED.match(source)
            if m:
                slot, offset, access, bits = m.groups()
                result.update((int(slot), int(offset, 16), int(bits), part) for part in access.split("/"))
    return result


def fixtures(binary):
    pe = pefile.PE(str(binary), fast_load=True)
    pe.parse_data_directories([0])
    addresses = {symbol.name.decode(): symbol.address for symbol in pe.DIRECTORY_ENTRY_EXPORT.symbols
                 if symbol.name and not symbol.forwarder}
    return {addresses[name]: (name, want) for name, _, want in cases()}


def measure(exe, binary, work):
    expected = fixtures(binary)
    entries = sorted(expected)
    commands = "".join(f"fields rva:{ip:x} 4096\n" for ip in entries)
    replies = subprocess.check_output([exe, binary, "--session-compact", "--gpu=off"],
                                      input=commands.encode(), timeout=120).splitlines()
    direct = {entry: dfa_fields(json.loads(row)) for entry, row in zip(entries, replies, strict=True)}
    source = {}
    for tool in ("ida", "ghidra"):
        records = get_records(work / f"{binary.stem}.{tool}.jsonl")
        if list(records) != entries:
            raise ValueError(f"Wrong entries for {tool} {binary}")
        source[tool] = {entry: c_fields(data[2]) if data[0] == "ok" else set() for entry, data in records.items()}

    result = {}
    for tool, values in dict(dfa=direct, **source).items():
        report = defaultdict(Counter)
        for entry, found in values.items():
            name, want = expected[entry]
            for group in ("all", name.split("_")[0]):
                report[group].update(functions=1, expected=len(want), visible=len(found & want),
                                     other=len(found - want), exact=int(found == want))
        result[tool] = report
    return result


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("action", choices=("prepare", "score"))
    cli.add_argument("directory", type=Path)
    cli.add_argument("images", nargs="+", type=Path)
    cli.add_argument("--dfa", type=Path)
    args = cli.parse_args()
    if args.action == "score" and not args.dfa:
        cli.error("Supply --dfa when scoring")
    args.directory.mkdir(parents=True, exist_ok=True)
    results = {}
    for binary in args.images:
        checksum = args.directory / (binary.stem + ".sha256")
        if args.action == "prepare":
            save(args.directory / (binary.stem + ".entries"), sorted(fixtures(binary)))
            checksum.write_text(digest(binary), encoding="ascii")
        else:
            if checksum.read_text(encoding="ascii") != digest(binary):
                raise ValueError(f"Changed fixture: {binary}")
            results[binary.stem] = measure(args.dfa.resolve(), binary, args.directory)
            print(binary.stem, {k: v["all"] for k, v in results[binary.stem].items()})
    if results:
        save(args.directory / "fields.json", results)


if __name__ == "__main__":
    main()
