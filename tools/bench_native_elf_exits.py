"""Compare two dfa builds at x86-64 ELF local calls ending an unwind range.

GNU readelf supplies frame boundaries independently. Neither the input ELF
nor any of its code is run. Counts describe this selection, not all calls.
"""
import argparse
from collections import Counter
from contextlib import contextmanager
import json
import mmap
from pathlib import Path
import re
import shutil
import struct
import subprocess

from bench_native_context import reader


@contextmanager
def frame_image(path, readelf):
    # Use virtual addresses until the last step. LOAD offsets need not
    # equal either the VA or its distance from the lowest segment.
    with path.open("rb") as stream, mmap.mmap(stream.fileno(), 0, access=mmap.ACCESS_READ) as data:
        if data[:6] != b"\x7fELF\x02\x01" or data[18:20] != b"\x3e\x00":
            raise ValueError(f"{path} is not a little-endian x86-64 ELF")
        ph, = struct.unpack_from("<Q", data, 32)
        stride, count = struct.unpack_from("<HH", data, 54)
        if stride != 56 or ph+count*stride > len(data):
            raise ValueError(f"unsupported program header table in {path}")
        loads = []
        for i in range(count):
            kind, flags, offset, va, _, size, capacity = struct.unpack_from("<II5Q", data, ph+i*stride)
            if kind == 1 and capacity:
                loads.append((va, va+size, offset, flags))
        if not loads:
            raise ValueError(f"no loadable segments in {path}")
        base = min(start for start, *_ in loads)
        frames = set()
        pattern = re.compile(rb"\bFDE\b.*\bpc=([0-9a-fA-F]+)\.\.([0-9a-fA-F]+)")
        # Some Windows binutils builds cannot parse non-ASCII parent paths.
        # Resolve the tool before changing the subprocess working directory.
        cmd = [readelf, "-W", "--debug-dump=frames", "--debug-dump=no-follow-links", "./"+path.name]
        with subprocess.Popen(cmd, cwd=path.parent, stdout=subprocess.PIPE) as proc:
            for line in proc.stdout:
                if b" FDE " in line and (m := pattern.search(line)):
                    frames.add((int(m[1], 16), int(m[2], 16)))
            if proc.wait():
                raise RuntimeError(f"readelf failed for {path}")
        yield data, base, loads, frames


def candidates(path, readelf):
    with frame_image(path, readelf) as (data, base, loads, frames):
        code = [(lo, hi, raw) for lo, hi, raw, flags in loads if flags & 1 and raw+hi-lo <= len(data)]
        entries = {lo for lo, _ in frames}
        for start, end in sorted(frames):
            if end-start < 5:
                continue
            positions = [raw+end-5-lo for lo, hi, raw in code if lo <= start and end <= hi]
            if len(positions) != 1 or data[positions[0]] != 0xe8:
                continue
            rel, = struct.unpack_from("<i", data, positions[0]+1)
            if end+rel in entries:
                yield start-base, end-5-base, end+rel-base


def view(read, ip, mode, *, suffix=""):
    skip, lines = 0, []
    while True:
        _, page = read(ip, mode, 4096, skip, suffix=suffix)
        lines.extend((line["rva"], line["text"]) for line in page["lines"])
        if not page.get("limited"):
            return lines, page.get("scope", "")
        if page["next_skip"] <= skip:
            raise RuntimeError(f"non-advancing {mode} page at {ip:x}")
        skip = page["next_skip"]


def fields(lines):
    keys = set()
    for _, text in lines:
        m = re.match(r"(.+?) (read/write|write|read)(\d+)\b", text)
        if m:
            keys.update((m[1], direction, m[3]) for direction in m[2].split("/"))
    return keys


def compare(before, after, path, readelf):
    stats = Counter()
    targets = set()
    with reader(before, path, "--session=full") as old, reader(after, path, "--session=full") as new:
        for ip, site, callee in candidates(path, readelf):
            (a, x), (b, y) = (view(q, ip, "function-asm") for q in (old, new))
            # A suffix in the middle of an instruction is not a CALL.
            def terminal(rows):
                return next((t for r, t in rows if r == site and t.startswith("call ")), "")

            t, u = terminal(a), terminal(b)
            added = "noreturn" in u and "noreturn" not in t
            if added:
                targets.add(callee)
            stats.update(candidates=1, decoded_calls=bool(t), new_terminal=added,
                         lost_terminal="noreturn" in t and "noreturn" not in u,
                         fall_before="extent ends at fall-through" in x,
                         fall_after="extent ends at fall-through" in y, instructions=len(a),
                         changed_assembly=[(r, s.removesuffix(" ; noreturn")) for r, s in a] !=
                                          [(r, s.removesuffix(" ; noreturn")) for r, s in b])
            calls, calls_after = (view(q, ip, "calls")[0] for q in (old, new))
            lost = len(calls) != len(calls_after) or any(
                r != s or (t != u and not u.startswith(t+" ; ")) for (r, t), (s, u) in zip(calls, calls_after))
            old_keys, new_keys = (fields(view(q, ip, "fields")[0]) for q in (old, new))
            stats.update(changed_call_sites=lost, lost_fields=len(old_keys-new_keys), added_fields=len(new_keys-old_keys))
    stats["new_targets"] = len(targets)
    return stats


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before", type=Path)
    parser.add_argument("after", type=Path)
    parser.add_argument("files", type=Path, nargs="+")
    parser.add_argument("--readelf", default="readelf")
    args = parser.parse_args()
    tool = shutil.which(args.readelf)
    if not tool:
        parser.error(f"GNU readelf not found: {args.readelf}")
    tool = Path(tool).resolve()
    total = Counter()
    for path in args.files:
        stats = compare(args.before.resolve(), args.after.resolve(), path.resolve(), tool)
        print(json.dumps({"file": path.name, **stats}), flush=True)
        total.update(stats)
    print(json.dumps({"total": dict(total)}))


if __name__ == "__main__":
    main()
