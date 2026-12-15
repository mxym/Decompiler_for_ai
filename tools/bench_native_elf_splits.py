"""Cross-check split ELF listings using GNU readelf and Python Capstone.

The sample is biased towards absolute, read-only pointer switches. Check
reachability using direct branches and the raw slots at each reported
table, not whether every input value can occur. No target ELF is executed.
"""
import argparse
from bisect import bisect_right
from collections import Counter
from contextlib import nullcontext
import json
from pathlib import Path
import re
import shutil
import struct

from capstone import Cs, CS_ARCH_X86, CS_MODE_64
from bench_native_context import reader
from bench_native_elf_exits import frame_image, view


class Image:
    def __init__(self, data, base, loads, frames):
        self.data = data
        self.base = base
        self.loads = [(lo-base, hi-base, raw, flags) for lo, hi, raw, flags in loads
                      if raw+hi-lo <= len(data)]
        self.frames = {}
        for lo, hi in sorted(frames):
            if base <= lo < hi:
                self.frames[lo-base] = hi-base
        self.starts = sorted(self.frames)

    def owner(self, ip):
        i = bisect_right(self.starts, ip)-1
        if i >= 0 and ip < self.frames[self.starts[i]]:
            return self.starts[i]

    def offset(self, ip, size, code):
        hits = [raw+ip-lo for lo, hi, raw, flags in self.loads
                if lo <= ip and ip+size <= hi and (flags & 1 if code else flags == 4)]
        if len(hits) == 1:
            return hits[0]

    def sample(self):
        candidates = set()
        pattern = re.compile(rb'\xff\x24[\xc5\xcd\xd5\xdd\xe5\xed\xf5\xfd]')
        for lo, hi, raw, flags in self.loads:
            if not flags & 1:
                continue
            for match in pattern.finditer(self.data, raw, raw+hi-lo):
                ip = lo+match.start()-raw
                start = self.owner(ip)
                if start is None or ip+7 > min(hi, self.frames[start]):
                    continue
                va, = struct.unpack_from("<i", self.data, match.end())
                pos = self.offset(va-self.base, 16, False)
                if pos is not None and any(start <= t-self.base < self.frames[start]
                                           for t in struct.unpack_from("<QQ", self.data, pos)):
                    candidates.add(start)
        return sorted(candidates)


def walk(image, decoder, read, entry, rows, remote):
    decoded = {}
    for start in {entry, *(image.owner(ip) for ip in remote)}:
        if start is None:
            raise ValueError("address outside any recorded FDE")
        size = image.frames[start]-start
        pos = image.offset(start, size, True)
        if pos is None or size > 192*1024:
            raise ValueError(f"cannot verify frame {start:x}, size {size}")
        for ip, length, mnemonic, args in decoder.disasm_lite(image.data[pos:pos+size], start):
            decoded[ip] = length, mnemonic.split()[-1], args
    stats = Counter()
    visited = set()
    queue = [entry]
    while queue:
        ip = queue.pop()
        if ip in visited or ip not in decoded:
            continue
        visited.add(ip)
        length, op, args = decoded[ip]
        if op.startswith(("j", "loop")):
            if args.startswith("0x"):
                queue.append(int(args, 16))
            elif op == "jmp" and (match := re.search(r"\*8 \+ (0x[0-9a-f]+)\]$", args)):
                if " -> " not in rows.get(ip, ""):
                    stats["unmapped"] += 1
                    continue
                slots, _ = view(read, ip, "explain", suffix="[*]")
                table = int(match[1], 16)-image.base
                offset = image.offset(table, 8*len(slots), False)
                if not slots or offset is None:
                    raise ValueError(f"missing or unreadable table at +0x{ip:x}")
                for i, (target, _) in enumerate(slots):
                    va, = struct.unpack_from("<Q", image.data, offset+8*i)
                    if va-image.base != target:
                        raise ValueError(f"wrong destination at +0x{ip:x}[{i}]")
                    queue.append(va-image.base)
                stats["tables"] += 1
                stats["slots"] += len(slots)
                if ip in remote:
                    stats["remote_tables"] += 1
                    stats["remote_slots"] += len(slots)
            else:
                stats["other_indirect"] += 1
            if op == "jmp":
                continue
        if op.startswith("ret") or op in ("ud0", "ud1", "ud2", "hlt", "int3"):
            continue
        if op == "call":
            stats["remote_calls"] += ip in remote
            if " ; noreturn" in rows.get(ip, ""):
                continue
        queue.append(ip+length)
    stats["unexplained"] += len(rows.keys()-visited)
    stats["not_listed"] += len(visited-rows.keys())
    return stats, visited


def measure(args, path):
    counts = Counter()
    decoder = Cs(CS_ARCH_X86, CS_MODE_64)
    prior = reader(args.before, path, "--session") if args.before else nullcontext()
    with frame_image(path, args.readelf) as frame, reader(args.dfa, path, "--session") as read, prior as old:
        image = Image(*frame)
        for entry in image.sample():
            lines, scope = view(read, entry, "function-asm")
            rows = dict(lines)
            remote = {ip for ip in rows if not entry <= ip < image.frames[entry]}
            stats = Counter(functions=1, instructions=len(rows), duplicates=len(lines)-len(rows),
                            partial=int("partial:" in scope), remote=len(remote), split=int(bool(remote)))
            if old:
                previous, _ = view(old, entry, "function-asm")
                previous = dict(previous)
                stats["gained"] = len(rows.keys()-previous.keys())
                stats["lost"] = len(previous.keys()-rows.keys())
            if remote:
                try:
                    checked, seen = walk(image, decoder, read, entry, rows, remote)
                    stats.update(checked)
                    if checked["unexplained"] or checked["not_listed"]:
                        for label, diff in (("unexplained", rows.keys()-seen), ("not_listed", seen-rows.keys())):
                            if diff:
                                print(path.name, hex(entry), label, [hex(ip) for ip in sorted(diff)[:8]])
                except (RuntimeError, ValueError) as exc:
                    print(path.name, hex(entry), str(exc))
                    stats["errors"] += 1
            if args.details and (remote or stats["lost"]):
                print(json.dumps(dict(file=path.name, entry=hex(entry), **stats)))
            counts.update(stats)
    print(json.dumps(dict(file=path.name, **counts)), flush=True)
    return any(counts[k] for k in ("unexplained", "not_listed", "duplicates", "errors"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("dfa", type=Path)
    parser.add_argument("elf", type=Path, nargs="+")
    parser.add_argument("--before", type=Path, help="also compare address coverage to a previous dfa")
    parser.add_argument("--readelf", default="readelf")
    parser.add_argument("--details", action="store_true", help="include per-function JSON")
    args = parser.parse_args()
    args.readelf = shutil.which(args.readelf)
    if not args.readelf:
        parser.error("GNU readelf is required")
    args.readelf = Path(args.readelf).resolve()
    args.dfa = args.dfa.resolve()
    if args.before:
        args.before = args.before.resolve()
    failed = False
    for path in args.elf:
        failed |= measure(args, path.resolve())
    return int(failed)


if __name__ == "__main__":
    raise SystemExit(main())
