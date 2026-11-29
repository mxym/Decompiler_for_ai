"""Opt-in PE64 xref stress gates for count limits, interleaved runs and disk admission."""
import json
import os
from pathlib import Path
import random
import struct
import subprocess
import sys
import tempfile

from test_native_query import image
from test_native_xref_large_code import header
from test_search_ranges import sparse
from test_native_xref_oversize import scattered_ordinal, write_fixture, write_scattered


def session(exe, sample, cache, commands, **env):
    rows = subprocess.check_output([exe, sample, "--session"], input="".join(c + "\n" for c in commands).encode(),
                                   env=dict(os.environ, DFA_CACHE=str(cache), **env), timeout=180)
    return [json.loads(line) for line in rows.splitlines()]


def counts(row, instructions, refs):
    assert f"{instructions} instructions; {refs} refs;" in row["scope"] and "limit on" not in row["scope"], row


def beyond_edges(exe, root):
    sample = root / "edges.exe"
    n = (32 << 20) + 257
    write_fixture(sample, n)
    queries = [0, (4 << 20) - 1, 4 << 20, n - 1]
    sources = [0x1000 + i * 7 for i in queries]
    commands = [f"xref {s + 0x60000000:x} 1" for s in sources]
    cache = root / "edges-cache"
    fresh = session(exe, sample, cache, commands)
    for row, source in zip(fresh, sources, strict=True):
        assert row["lines"] == [{"rva": source, "text": "address"}] and not row["limited"], row
        counts(row, n + 1, n)
    idx, = cache.rglob("*.qix")
    size = idx.stat().st_size
    assert size < 4 << 20
    stamp = idx.stat().st_mtime_ns
    assert session(exe, sample, cache, commands) == fresh and idx.stat().st_mtime_ns == stamp
    # Broken run boundaries must trigger a new build even when the header is intact.
    with idx.open("r+b") as stream:
        assert stream.read(8) == b"ARXSET01"
        stream.seek(64)
        stream.write(bytes.fromhex("ffffffff"))
    assert session(exe, sample, cache, commands) == fresh and idx.stat().st_size == size
    print(f"PASS {n} distinct refs, {size} index bytes", flush=True)


def beyond_instructions(exe, root):
    sample = root / "instructions.exe"
    n = (256 << 20) + 31
    base = 0x1000
    size = n + 8
    with sample.open("wb") as out:
        out.write(header(base, size, base))
        slab = b"\x90" * (1 << 20)
        for _ in range(n // len(slab)):
            out.write(slab)
        out.write(slab[:n % len(slab)] + bytes.fromhex("48 8d 05 40 00 00 00 c3") + bytes((-size) % 512))
    source = base + n
    row, = session(exe, sample, root / "instruction-cache", [f"xref {source + 7 + 0x40:x} 1"])
    counts(row, n + 2, 1)
    assert row["lines"] == [{"rva": source, "text": "address"}] and not row["limited"], row
    print(f"PASS {n + 2} instruction starts", flush=True)


def popular(exe, root, order=(0, 4, 1, 5, 2, 6, 3, 7)):
    # Traverse address bands in an order that interleaves their source ranges.
    # All LEAs/MOVs reference one target. Each band boundary has an unrelated jump.
    sample = root / "popular.exe"
    per_bank = 1 << 20
    n = len(order) * per_bank
    base, target = 0x1000, 0x800
    stride = per_bank * 7 + 5
    size = len(order) * stride
    with sample.open("wb") as out:
        out.write(header(base, size, base))
        for b in range(len(order)):
            ip = base + b * stride
            code = bytearray((bytes.fromhex("48 8d 05 00 00 00 00 48 8b 05 00 00 00 00")) * (per_bank // 2))
            for off in range(0, len(code), 7):
                struct.pack_into("<i", code, off + 3, target - ip - off - 7)
            out.write(code)
            next_bank = order.index(b) + 1
            if next_bank < len(order):
                out.write(b"\xe9" + struct.pack("<i", (order[next_bank] - b - 1) * stride))
            else:
                out.write(b"\xc3" + bytes(4))
        out.write(bytes((-size) % 512))
    skips = [0, 254, 256, 4095, 4096, per_bank - 1, per_bank + 21, 4 * per_bank - 5, n - 3, n - 1, n, 0xffffffff]
    skips += [bank * per_bank + offset for bank in range(1, len(order)) for offset in (-2, 0, 2)]
    skips += random.Random(21).sample(range(n), 64)
    commands = [f"xref {target:x} 6 {skip}" for skip in skips]
    cache = root / "popular-cache"
    first = session(exe, sample, cache, commands)
    for row, skip in zip(first, skips, strict=True):
        wanted = [{"rva": base + (i // per_bank) * stride + (i % per_bank) * 7,
                   "text": "memory" if i % 2 else "address"} for i in range(skip, min(skip + 6, n))]
        counts(row, n + len(order), n + len(order) - 1)
        assert row["lines"] == wanted and row["limited"] == (skip + 6 < n), (skip, row, wanted)
    assert session(exe, sample, cache, commands) == first
    print(f"PASS interleaved deep pagination through {n} references to one target", flush=True)


def interleaved_data(exe, root):
    sample = root / "nearby-data.exe"
    n = 2_300_000
    write_fixture(sample, n, irregular=True, odd_offset=127)
    indices = [0, 1, 2, 253, 254, 255, 256, 257, 32765, 32766, n - 2, n - 1]
    cache = root / "nearby-cache"
    commands = [f"xref {0x60001000 + 7 * i + 127 * (i % 2):x} 1" for i in indices]
    rows = session(exe, sample, cache, commands)
    for i, row in zip(indices, rows, strict=True):
        assert row["lines"] == [{"rva": 0x1000 + i * 7, "text": "address"}] and not row["limited"], row
    idx, = cache.rglob("*.qix")
    assert idx.stat().st_size < n * 1.7
    assert session(exe, sample, cache, commands) == rows
    print(f"PASS nearby data with reordered sources, {idx.stat().st_size} bytes", flush=True)


def above_disk_quota(exe, root):
    sample = root / "scattered.exe"
    n = 46_000_000
    write_scattered(sample, n)
    indices = [n - 1, 1, n // 2, n - 1]
    commands = [f"xref {0x60001000 + 7 * scattered_ordinal(i):x} 1" for i in indices]
    cache = root / "quota-cache"
    if os.name == "nt":
        missing = str(root / "missing-temp")
        failed, = session(exe, sample, cache, commands[:1], TMP=missing, TEMP=missing)
        assert "temporary reference I/O failed" in failed["scope"] and not list(cache.rglob("*.qix")), failed
    rows = session(exe, sample, cache, commands)
    for i, row in zip(indices, rows, strict=True):
        counts(row, n + 1, n)
        assert row["lines"] == [{"rva": 0x1000 + i * 7, "text": "address"}] and not row["limited"], row
    assert not list(cache.rglob("*.qix"))
    print(f"PASS {n} scattered refs in one session above the persistence quota", flush=True)


def metadata_tables(exe, root):
    n = 4 << 20
    base, target, preferred = 0x1000, 0x800, 0x140000000
    text = bytearray(b"\xc3" * n) + bytearray(512)
    roots = [base + n + i * 16 for i in range(4)]
    for addr in roots:
        off = addr - base
        text[off:off + 8] = bytes.fromhex("48 8d 05") + struct.pack("<i", target - addr - 7) + b"\xc3"
    rva = (base + len(text) + 4095) & ~4095
    pdata = 512
    exports = pdata + 12 * (n + 1)
    guard = exports + 4 * (n + 1)
    callbacks = (guard + 4 * (n + 1) + 7) & ~7
    data = bytearray(callbacks + 8 * (65536 + 2))
    data[384] = 1  # version 1 unwind record for a leaf
    for i in range(n + 1):
        addr = base + i if i < n else roots[0]
        struct.pack_into("<III", data, pdata + i * 12, addr, addr + (1 if i < n else 8), rva + 384)
        struct.pack_into("<I", data, exports + i * 4, base + i if i < n else roots[1])
        struct.pack_into("<I", data, guard + i * 4, base + i if i < n else roots[2])
    struct.pack_into("<I", data, 20, n + 1)
    struct.pack_into("<I", data, 28, rva + exports)
    cfg, tls = 64, 224
    struct.pack_into("<I", data, cfg, 148)
    struct.pack_into("<QQI", data, cfg + 128, preferred + rva + guard, n + 1, 0x400)
    struct.pack_into("<Q", data, tls + 24, preferred + rva + callbacks)
    data[callbacks:callbacks + 65536 * 8] = struct.pack("<Q", preferred + base) * 65536
    struct.pack_into("<Q", data, callbacks + 65536 * 8, preferred + roots[3])
    head = image()[:512]
    opt = 0x98
    struct.pack_into("<I", head, opt + 56, (rva + len(data) + 4095) & ~4095)
    for index, offset, size in ((0, 0, 40), (3, pdata, 12 * (n + 1)), (9, tls, 40), (10, cfg, 148)):
        struct.pack_into("<II", head, opt + 112 + index * 8, rva + offset, size)
    struct.pack_into("<IIII", head, opt + 240 + 8, len(text), base, len(text), 512)
    struct.pack_into("<IIII", head, opt + 280 + 8, len(data), rva, (len(data) + 511) & ~511, 512 + len(text))
    sample = root / "metadata.exe"
    with sample.open("wb") as out:
        out.write(head)
        out.write(text)
        out.write(data)
        out.write(bytes((-len(data)) % 512))
    row, = session(exe, sample, root / "metadata-cache", [f"xref {target:x} 8"])
    counts(row, n + 8, 4)
    assert row["lines"] == [{"rva": addr, "text": "address"} for addr in roots], row
    for item in (f".pdata rows {n+1}/{n+1}", f"exports={n+1}", f"CFG targets={n+1}", "TLS callbacks=65537"):
        assert item in row["scope"], row
    print("PASS final .pdata, export, CFG and TLS roots in large file-backed tables", flush=True)


def register_retries(exe, root):
    n = 1100
    base = 0x10000
    first = base + 64
    last = first + (n - 1) * 65536
    target = base + 192
    directory = base + 256
    size = n * 65536
    head = header(base, size, first)
    struct.pack_into("<II", head, 0x98 + 112 + 3 * 8, directory, 12)
    sample = root / "register-joins.exe"
    with sample.open("wb") as out:
        sparse(out)
        out.write(head)
        out.truncate(512 + size)
        for i in range(n):
            pc = first + i * 65536
            out.seek(512 + pc - base)
            out.write(bytes.fromhex("ff d0") + (b"\xe9" + struct.pack("<i", 65536 - 7) if i + 1 < n else b"\xc3"))
        out.seek(512 + last - 7 - base)
        out.write(bytes.fromhex("48 8d 05") + struct.pack("<i", target - last))
        out.seek(512 + target - base)
        out.write(b"\xc3")
        out.seek(512 + directory - base)
        out.write(struct.pack("<III", last - 7, last + 3, 0))
    row, = session(exe, sample, root / "register-cache", [f"xref {target:x} 4"])
    assert row["lines"] == [{"rva": last - 7, "text": "address"}, {"rva": last, "text": "indirect-call"}], row
    assert f"unresolved calls={n-1}" in row["scope"], row
    print(f"PASS predecessor recovery across {n} code pages", flush=True)


def write_callers(path, n, destinations):
    base, end = 0x1000, 0x1000 + 5 * n
    size = n * 5 + destinations + 1
    with path.open("wb") as out:
        out.write(header(base, size, base))
        for start in range(0, n, 65536):
            length = min(65536, n - start)
            block = bytearray(bytes.fromhex("e8 00 00 00 00") * length)
            for j in range(length):
                i = start + j
                dest = end + i % destinations
                struct.pack_into("<i", block, j * 5 + 1, dest - (base + 5 * i + 5))
            out.write(block)
        out.write(b"\xc3" * (destinations + 1) + bytes((-size) % 512))
    return end


def repeated_calls(exe, root):
    n, destinations = 1_000_000, 127
    sample = root / "many-calls.exe"
    end = write_callers(sample, n, destinations)
    indices = [n - 42, n - 1, 0]
    commands = [f"xref {end + i % destinations:x} 1 {i // destinations}" for i in indices]
    rows = session(exe, sample, root / "calls-cache", commands)
    for i, row in zip(indices, rows, strict=True):
        assert row["lines"] == [{"rva": 0x1000 + i * 5, "text": "call"}] and row["limited"] == (i + destinations < n), row
        counts(row, n + destinations, n)
    print(f"PASS {n} calls to {destinations} repeated destinations", flush=True)


if __name__ == "__main__":
    binary = Path(sys.argv[1]).resolve()
    with tempfile.TemporaryDirectory() as folder:
        directory = Path(folder)
        for case in (beyond_edges, beyond_instructions, popular, interleaved_data, above_disk_quota, metadata_tables, register_retries, repeated_calls):
            case(binary, directory)
        popular(binary, directory, (0, 6, 1, 7, 2, 8, 3, 9, 4, 10, 5, 11))
