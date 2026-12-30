"""Opt-in PE64 xref tests crossing 1 GiB of code. The inputs are never run."""
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

from test_native_query import image
from test_search_ranges import sparse


def header(rva, size, entry):
    data = image()[:512]
    struct.pack_into("<H", data, 0x86, 1)
    struct.pack_into("<I", data, 0x98 + 16, entry)
    struct.pack_into("<I", data, 0x98 + 56, (rva + size + 8191) & ~4095)
    struct.pack_into("<III", data, 0x98 + 240 + 8, size, rva, (size + 511) & ~511)
    return data


def linear(path):
    # The final group starts beyond the previous instruction-start bitmap limit.
    rva = 0x1000
    body = (bytes.fromhex("48 b8") + bytes(8)) * 15 + bytes.fromhex("4c 8d 15 00 05 00 00")
    count = (1 << 30) // len(body) + 1
    size = count * len(body) + 1
    chunk = body * 8192
    with path.open("wb") as out:
        out.write(header(rva, size, rva))
        for _ in range(count // 8192):
            out.write(chunk)
        out.write(body * (count % 8192) + b"\xc3" + bytes((-size) % 512))
    return [(rva + (i + 1) * len(body) + 0x500, rva + i * len(body) + 150, "address")
            for i in (0, count // 2, count - 1)], count * 16 + 1, count


def fragmented(path, pages=17408, padding=0):
    # Each page has a different instruction-start pattern. Go forwards, then
    # backwards through different instructions on all the same pages.
    base = 0x10000
    size = pages * 65536
    def addr(i):
        return base + i * 65536 + 32 + (i * 37 % 60001)

    target = base + 16
    with path.open("wb") as out:
        sparse(out)
        out.write(header(base, size, addr(0)))
        out.truncate(512 + size)
        for i in range(pages):
            ip = addr(i)
            jump = ip + padding
            forward = addr(i + 1) if i + 1 < pages else jump + 8
            body = b"\x90" * padding + b"\xe9" + struct.pack("<i", forward - jump - 5) + bytes(3)
            body += (b"\xe9" + struct.pack("<i", addr(i - 1) + padding + 8 - (jump + 13)) if i else
                     bytes.fromhex("48 8d 05") + struct.pack("<i", target - (jump + 15)) + b"\xc3")
            out.seek(512 + ip - base)
            out.write(body)
    return [(addr(pages - 1), addr(pages - 2) + padding, "jump"),
            (addr(0) + padding + 8, addr(1) + padding + 8, "jump"),
            (target, addr(0) + padding + 8, "address")], (2 + padding) * pages + 1, 2 * pages


def spill(path):
    return fragmented(path, padding=256)


def check(exe, sample, make, cache):
    queries, instructions, edges = make(sample)
    env = dict(os.environ, DFA_CACHE=str(cache))
    commands = "".join(f"{t:x}\n" for t, _, _ in queries).encode()
    if make == spill and os.name == "nt":
        # Loss of temporary storage must not publish an incomplete reusable index.
        missing = str(sample.parent / "absent-temp-dir")
        failed = subprocess.check_output([exe, sample, "--json=v1", "--xref=-"], input=commands.splitlines()[0] + b"\n",
                                         env=dict(env, TMP=missing, TEMP=missing), timeout=180)
        row = json.loads(failed)
        assert row["coverage"] == "partial" and "temporary bitmap I/O failed" in row["scope"], row
        assert not list(cache.rglob("*.qix"))
    def rows():
        result = subprocess.check_output([exe, sample, "--json=v1", "--xref=-"], env=env, input=commands, timeout=180)
        return [json.loads(line) for line in result.splitlines()]
    first = rows()
    assert len(first) == len(queries)
    for (_, source, kind), row in zip(queries, first):
        assert row["lines"] == [{"rva": source, "text": kind}], row
        assert f"{instructions} instructions; {edges} refs;" in row["scope"] and "limit on" not in row["scope"], row
        assert not row["limited"]
    idx, = cache.rglob("*.qix")
    stamp = idx.stat().st_mtime_ns
    assert rows() == first and idx.stat().st_mtime_ns == stamp
    print(f"PASS {sample.name}: {instructions} instructions, {edges} refs, {idx.stat().st_size} index bytes", flush=True)


def indirect_after_spill(exe, root):
    base, n = 0x1000, 1 << 20
    join = base + 15 + 2*n + 7
    first, second = join + 3, join + 4
    size = second - base + 1
    sample = root / "indirect-spill.exe"
    body = bytes.fromhex("48 8d 05") + struct.pack("<i", first - (base+7))
    body += bytes.fromhex("85 c9 0f 84") + struct.pack("<i", join - (base+15))
    body += b"\x75\x00"*n + bytes.fromhex("48 8d 05") + struct.pack("<i", second - join)
    sample.write_bytes(header(base,size,base) + body + bytes.fromhex("ff d0 c3 c3 c3") + bytes((-size)%512))
    cache = root / "indirect-cache"
    def rows(**extra):
        proc = subprocess.check_output([exe, sample, "--json=v1", "--xref=-"], input=f"{first:x}\n{second:x}\n".encode(),
                                       env=dict(os.environ, DFA_CACHE=str(cache), **extra), timeout=90)
        return [json.loads(row) for row in proc.splitlines()]
    if os.name == "nt":
        missing = str(root / "absent-predecessor-dir")
        partial = rows(TMP=missing,TEMP=missing)
        for row, ip in zip(partial,(base,join-7)):
            assert {"rva":ip,"text":"address"} in row["lines"] and "predecessor I/O failed" in row["scope"], row
        assert not list(cache.rglob("*.qix"))
    actual = rows()
    for row, ip in zip(actual,(base,join-7)):
        assert row["lines"] == [{"rva":ip,"text":"address"},{"rva":join,"text":"indirect-call"}], row
    assert actual == rows() and list(cache.rglob("*.qix"))
    print("PASS spilled predecessors, known edges and cache recovery", flush=True)


if __name__ == "__main__":
    binary = Path(sys.argv[1]).resolve()
    with tempfile.TemporaryDirectory() as folder:
        root = Path(folder)
        for make in (linear, fragmented, spill):
            check(binary, root / (make.__name__ + ".exe"), make, root / (make.__name__ + "-cache"))
        indirect_after_spill(binary,root)
