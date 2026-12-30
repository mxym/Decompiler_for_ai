"""Opt-in PE64 xref stress gates for count limits, interleaved runs and disk admission."""
import hashlib
import json
import os
from pathlib import Path
import random
import re
import struct
import subprocess
import sys
import tempfile
from time import perf_counter

from test_native_query import image
from test_native_xref_large_code import header
from test_search_ranges import sparse
from test_native_xref_oversize import scattered_ordinal, write_fixture, write_scattered


def xref_page(raw):
    page = json.loads(raw)
    for line in page["lines"]:
        assert line.pop("at") == hex(line["rva"])
    return page


def session(exe, sample, cache, commands, **env):
    rows = subprocess.check_output([exe, sample, "--json=v1", "--session=full"], input="".join(c + "\n" for c in commands).encode(),
                                   env=dict(os.environ, DFA_CACHE=str(cache), **env), timeout=180)
    return [xref_page(line) for line in rows.splitlines()]


def disk_file_count(exe, root):
    cache = root / "count-cache"
    folder = cache / "dfa-xrefs-v1"
    folder.mkdir(parents=True)
    for i in range(4095):
        (folder / f"{i:064x}.qix").touch()
    oldest = folder / ("0" * 64 + ".qix")
    os.utime(oldest, (1_000_000_000, 1_000_000_000))
    # The fast size/count scan may conservatively include this name. The
    # exact eviction scan must leave it out of both usage and deletion.
    foreign = folder / ("g" * 64 + ".qix")
    foreign.write_bytes(b"user file")
    for name in ("first", "second"):
        sample = root / (name + "-count.exe")
        sample.write_bytes(image())
        row, = session(exe, sample, cache, ["xref 1020 1"])
        assert row["lines"] == [{"rva": 0x1000, "text": "call"}]
        assert len(list(folder.glob("*.qix"))) == 4097 and foreign.read_bytes() == b"user file"
        assert oldest.exists() == (name == "first")
    print("PASS exact cache file-count limit and unrelated filenames", flush=True)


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
    if len(order) == 8:
        # The targeted fallback spans two full runs plus unrelated branches.
        # Read a bitmap-only catalog and then reopen its persisted result.
        index, = cache.rglob("*.qix")
        with index.open("rb") as stream:
            legacy = bytearray(stream.read(64))
        assert legacy[:8] == b"ARXSET01"
        legacy[:8] = b"DFAXDIR1"
        struct.pack_into("<I", legacy, 32, 0)
        legacy.extend(bytes(8192))
        legacy[64] = 1
        for bank in order[1:]:
            region = (base + bank * stride) >> 16
            legacy[64 + region // 8] |= 1 << (region % 8)
        legacy.extend(hashlib.sha256(legacy).hexdigest().encode())
        index.write_bytes(legacy)
        assert session(exe, sample, cache, commands) == first
        assert session(exe, sample, cache, commands) == first and index.read_bytes() == legacy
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
    n = 160_000_000
    write_scattered(sample, n, mixed_widths=True, banks=4)
    def address(i):
        return 0x60001000 + 7 * scattered_ordinal(i, 4)
    def source(i):
        return 0x1000 + 7 * i + (i % 64 == 63)
    hot = address(3)
    copies = [(4 << 20) + 8, (8 << 20) + 8]
    with sample.open("r+b") as stream:
        for i in copies:
            stream.seek(512 + i * 7 + 3)
            stream.write(struct.pack("<i", hot - (0x1000 + 7 * i + 7)))
    indices = [n - 1, 1, n // 2, n - 1]
    commands = [f"xref {address(i):x} 1" for i in indices]
    cache = root / "quota-cache"
    if os.name == "nt":
        missing = str(root / "missing-temp")
        failed, = session(exe, sample, cache, commands[:1], TMP=missing, TEMP=missing)
        assert "temporary reference I/O failed" in failed["scope"] and not list(cache.rglob("*.qix")), failed
        kept = int(re.search(r"(\d+) refs;", failed["scope"]).group(1))
        assert 0 < kept < n and kept % (4 << 20) == 0
        counts(failed, kept + kept // 64 + 1, kept)
        last_kept, first_lost = session(exe, sample, cache, [f"xref {address(kept-1):x} 1",
                                        f"xref {address(kept):x} 1"], TMP=missing, TEMP=missing)
        assert last_kept["lines"] == [{"rva": source(kept-1), "text": "address"}] and not first_lost["lines"]
        assert last_kept["scope"] == first_lost["scope"] == failed["scope"] and not list(cache.rglob("*.qix"))
    rows = session(exe, sample, cache, commands + [f"xref {hot:x} 3"])
    assert rows.pop()["lines"] == [{"rva": source(i), "text": "address"} for i in [3, *copies]]
    for i, row in zip(indices, rows, strict=True):
        counts(row, n + n // 64 + 1, n)
        assert row["lines"] == [{"rva": source(i), "text": "address"}] and not row["limited"], row
    files = list(cache.rglob("*.qix"))
    directory, = [p for p in files if p.read_bytes()[:8] == b"DFAXDIR2"]
    assert directory.stat().st_size <= 16 << 20
    assert sum(p.stat().st_size for p in files if p != directory) < 1 << 20
    target_region = address(1) >> 16
    nearby = next(i for i in range(4, 1 << 20) if address(i) >> 16 == target_region)
    stamp = {p: p.stat().st_mtime_ns for p in files}
    no_scratch = dict(TMP=str(root / "missing-temp"), TEMP=str(root / "missing-temp")) if os.name == "nt" else {}
    if no_scratch:
        # A validated directory still covers all regions when an optional
        # shared source index cannot spill. Check beyond the old full rebuild.
        replay_cache = root / "replay-without-temp"
        copied = replay_cache / directory.relative_to(cache)
        copied.parent.mkdir(parents=True)
        copied.write_bytes(directory.read_bytes())
        probes = [(137291 + i * 30787619) % n for i in range(1536)]
        answers = session(exe, sample, replay_cache, [f"xref {address(i):x} 1" for i in probes], **no_scratch)
        for i, answer in zip(probes, answers, strict=True):
            assert answer["scope"] == rows[0]["scope"] and not answer["limited"]
            assert answer["lines"] == [{"rva": source(i), "text": "address"}]
    same, hole, empty, page = session(exe, sample, cache, [f"xref {address(nearby):x} 1",
        f"xref {address(nearby) + 1:x} 1", "xref 4000 1", f"xref {hot:x} 1 1"], **no_scratch)
    assert same["lines"] == [{"rva": source(nearby), "text": "address"}]
    assert not hole["lines"] and not empty["lines"]
    assert page["lines"] == [{"rva": source(copies[0]), "text": "address"}] and page["limited"]
    assert all(row["scope"] == rows[0]["scope"] for row in (same, hole, empty, page))
    assert stamp == {p: p.stat().st_mtime_ns for p in cache.rglob("*.qix")}
    # A fresh process can recover an untouched occupied region without a full
    # index or scratch. Include an unaligned six-byte instruction and a hole.
    fresh = (27 << 20) + 63
    original = directory.read_bytes()
    recovered, gap = session(exe, sample, cache, [f"xref {address(fresh):x} 1", f"xref {address(fresh)+1:x} 1"], **no_scratch)
    assert recovered["lines"] == [{"rva": source(fresh), "text": "address"}] and not gap["lines"]
    assert recovered["scope"] == gap["scope"] == same["scope"] and directory.read_bytes() == original
    # Rebuild a region whose three references to one address came from
    # different runs. Pagination must see the combined source order.
    hot_region = hot >> 16
    hot_file, = [p for p in files if p != directory and struct.unpack_from("<I", p.read_bytes(), 64)[0] == hot_region]
    hot_file.unlink()
    assert session(exe, sample, cache, [f"xref {hot:x} 1 1"], **no_scratch) == [page]
    assert hot_file.exists()
    # Even with an intact outer checksum, a bad regional proof cannot
    # authorize recovered postings. The reachable-code walk is authoritative.
    other = (52 << 20) + 41
    bad = bytearray(original)
    plans, = struct.unpack_from("<I", bad, 32)
    pos = next(8256 + 84 * j for j in range(plans)
               if struct.unpack_from("<I", bad, 8256 + 84 * j)[0] == address(other) >> 16)
    bad[pos + 20] ^= 1
    bad[-64:] = hashlib.sha256(bad[:-64]).hexdigest().encode()
    directory.write_bytes(bad)
    fallback, = session(exe, sample, cache, [f"xref {address(other):x} 1"], **no_scratch)
    assert fallback["lines"] == [{"rva": source(other), "text": "address"}] and fallback["scope"] == same["scope"]
    # Existing bitmap-only directories support both absence and a fresh
    # occupied region without rewriting the global directory.
    legacy = bytearray(original[:8256])
    legacy[:8] = b"DFAXDIR1"
    struct.pack_into("<I", legacy, 32, 0)
    legacy.extend(hashlib.sha256(legacy).hexdigest().encode())
    directory.write_bytes(legacy)
    legacy_i = (75 << 20) + 63
    empty_legacy, hit_legacy = session(exe, sample, cache, ["xref 4000 1", f"xref {address(legacy_i):x} 1"], **no_scratch)
    assert empty_legacy == empty and hit_legacy["scope"] == same["scope"] and directory.read_bytes() == legacy
    assert hit_legacy["lines"] == [{"rva": source(legacy_i), "text": "address"}]
    directory.write_bytes(original)
    # Verify a cached absence cannot hide references after a directory bit
    # is damaged. A corrupted region must likewise be rebuilt on a new process.
    saved_ids = {address(j) >> 16 for j in [*indices, 3]}
    uncached = next(i for i in range(4, 1 << 20) if address(i) >> 16 not in saved_ids)
    bad = bytearray(directory.read_bytes())
    missing_id = address(uncached) >> 16
    bad[64 + missing_id // 8] &= ~(1 << (missing_id % 8))
    directory.write_bytes(bad)
    restored, = session(exe, sample, cache, [f"xref {address(uncached):x} 1"])
    assert restored["lines"] == [{"rva": source(uncached), "text": "address"}]
    region, = [p for p in files if p != directory and struct.unpack_from("<I", p.read_bytes(), 64)[0] == target_region]
    data = bytearray(region.read_bytes())
    data[-65] ^= 1
    region.write_bytes(data)
    restored, = session(exe, sample, cache, [f"xref {address(nearby):x} 1"])
    assert restored == same and region.read_bytes() != data
    # A busy publisher can release its lock while this session still holds
    # the full index. The next request can then save its directory and region.
    busy_cache = root / "busy-cache"
    root_lock = busy_cache / "dfa-xrefs-v1"
    root_lock.mkdir(parents=True)
    lock = (root_lock / "writer.lock").open("w+b")
    if os.name == "nt":
        import msvcrt
        msvcrt.locking(lock.fileno(), msvcrt.LK_NBLCK, 1)
    else:
        import fcntl
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
    with subprocess.Popen([exe, sample, "--json=v1", "--session=full"], env=dict(os.environ, DFA_CACHE=str(busy_cache)),
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
        query = f"xref {address(nearby):x} 1\n".encode()
        for attempt in range(2):
            proc.stdin.write(query)
            proc.stdin.flush()
            assert xref_page(proc.stdout.readline()) == same
            if attempt == 0:
                assert not list(busy_cache.rglob("*.qix"))
                lock.close()
        published = list(busy_cache.rglob("*.qix"))
        assert len(published) == 2
        active_dir, = [p for p in published if p.read_bytes()[:8] == b"DFAXDIR2"]
        os.utime(active_dir, (1_000_000_000, 1_000_000_000))
        filler = active_dir.with_name("e" * 64 + ".qix")
        with filler.open("wb") as stream:
            stream.truncate((256 << 20) - sum(p.stat().st_size for p in published))
        proc.stdin.write(f"xref {address(uncached):x} 1\n".encode())
        proc.stdin.flush()
        assert xref_page(proc.stdout.readline())["lines"] == [{"rva": source(uncached), "text": "address"}]
        # The full in-memory index can publish a burst while answers stream.
        # A normal EOF must drain all requested regions, including duplicates.
        requested = [(j * 180001) % n for j in range(1, 131)]
        requested += [requested[17], requested[-5], nearby]
        proc.stdin.write("".join(f"xref {address(i):x} 1\n" for i in requested).encode())
        proc.stdin.close()
        for i in requested:
            reply = xref_page(proc.stdout.readline())
            assert reply["scope"] == same["scope"] and reply["lines"] == [{"rva": source(i), "text": "address"}]
        assert proc.wait(timeout=30) == 0
    stored = set()
    for path in busy_cache.rglob("*.qix"):
        with path.open("rb") as stream:
            head = stream.read(68)
        if head[:8] == b"DFAXREG1":
            stored.add(struct.unpack_from("<I", head, 64)[0])
    assert {address(i) >> 16 for i in requested} <= stored
    assert active_dir.exists() and sum(p.stat().st_size for p in busy_cache.rglob("*.qix")) <= 256 << 20
    # Exercise eviction under the file-count ceiling for a full burst from a
    # reopened session. Include the time needed to publish the last result.
    disk = active_dir.parent
    for i in range(4096 - len(list(disk.glob("*.qix")))):
        path = disk / f"{i:064x}.qix"
        path.touch(exist_ok=False)
        os.utime(path, (900_000_000 + i, 900_000_000 + i))
    batch = [(110110 + 180001 * j) % n for j in range(1, 2049)]
    started = perf_counter()
    replies = session(exe, sample, busy_cache, [f"xref {address(i):x} 1" for i in batch])
    elapsed = perf_counter() - started
    for i, reply in zip(batch, replies, strict=True):
        assert reply["scope"] == same["scope"] and not reply["limited"]
        assert reply["lines"] == [{"rva": source(i), "text": "address"}]
    files = list(disk.glob("*.qix"))
    assert len(files) == 4096 and active_dir.exists() and sum(p.stat().st_size for p in files) <= 256 << 20
    print(f"PASS 2048 distributed queries with a full cache in {elapsed:.3f} seconds", flush=True)
    # A resident full index can answer faster than a filesystem can publish.
    # Request more distinct regions than can survive, then reopen the last ones.
    burst_cache = root / "burst-cache"
    regions = {}
    for j in range(n):
        i = (137291 + j * 30787619) % n
        if i not in copies and i != 3:
            regions.setdefault(address(i) >> 16, i)
        if len(regions) == 8192:
            break
    assert len(regions) == 8192
    burst = list(regions.values())
    tail = burst[-32:]
    commands = [f"xref {address(i):x} 1" for i in burst + tail]
    replies = session(exe, sample, burst_cache, commands)
    for i, reply in zip(burst + tail, replies, strict=True):
        assert reply["lines"] == [{"rva": source(i), "text": "address"}] and not reply["limited"]
        assert reply["scope"] == same["scope"]
    folder = burst_cache / active_dir.parent.name
    cached = list(folder.glob("*.qix"))
    assert (folder / active_dir.name).is_file() and len(cached) == 4096
    assert sum(path.stat().st_size for path in cached) <= 256 << 20
    stamps = {}
    for i in tail:
        key = f"{active_dir.stem}:xref-region-v1:{address(i) >> 16}".encode()
        path = folder / (hashlib.sha256(key).hexdigest() + ".qix")
        stamps[path] = path.stat().st_mtime_ns
    assert session(exe, sample, burst_cache, commands[-len(tail):], **no_scratch) == replies[-len(tail):]
    assert all(path.stat().st_mtime_ns == stamp for path, stamp in stamps.items())
    print("PASS 8192 distinct regions, bounded publication and reusable recent answers", flush=True)
    print(f"PASS {n} refs above quota, persisted regional and empty queries across processes", flush=True)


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
    # The final call also admits its original unknown value at a second entry.
    assert f"unresolved calls={n}" in row["scope"], row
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
        for case in (beyond_edges, beyond_instructions, popular, interleaved_data, above_disk_quota, metadata_tables, register_retries, repeated_calls, disk_file_count):
            case(binary, directory)
        popular(binary, directory, (0, 6, 1, 7, 2, 8, 3, 9, 4, 10, 5, 11))
