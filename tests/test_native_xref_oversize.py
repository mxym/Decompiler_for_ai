"""Exercise cross-process xref reuse with large, scattered reference sets.

This opt-in stress test writes a 641 MiB PE and never executes its contents.
Run with the release CLI path. Timings include the stdin/stdout round trip.
"""
import argparse
import json
import os
from pathlib import Path
import statistics
import struct
import subprocess
import tempfile
from time import perf_counter

from test_native_query import image


def write_fixture(path, count, irregular=False, *, odd_offset=1):
    # LEA RAX, [RIP + disp32] with distinct distant targets.
    op = bytes.fromhex("48 8d 05") + struct.pack("<i", 0x5ffffff9)
    # A small offset keeps sources in order. An offset over several instructions
    # interleaves two source streams when the index sorts by target.
    odd = bytes.fromhex("48 8d 05") + struct.pack("<i", 0x5ffffff9 + odd_offset) if irregular else op
    block = (op + odd) * 32768
    write_blocks(path, count, block)


def write_blocks(path, count, block):
    section = 0x98 + 240
    rva = 0x1000
    size = count * 7 + 1
    header = image()[:0x200]
    struct.pack_into("<H", header, 0x86, 1)
    bank = 1 << 20
    # The last partial bank can reference targets anywhere in that bank.
    last_bank_end = 0x60001000 + 7 * ((count + bank - 1) // bank * bank)
    struct.pack_into("<I", header, 0x98 + 56, max(0x78000000, (last_bank_end + 4095) & ~4095))
    struct.pack_into("<III", header, section + 8, size, rva, (size + 511) & ~511)
    entries = len(block) // 7
    with path.open("wb") as out:
        out.write(header)
        for _ in range(count // entries):
            out.write(block)
        out.write(memoryview(block)[:(count % entries) * 7])
        out.write(b"\xc3")
        out.write(bytes((-size) % 512))


def scattered_ordinal(i, banks=1):
    # Each odd multiplication and xor-shift is invertible within this bank.
    mask = (1 << 20) - 1
    phase = (i >> 20) % banks
    low = (i & mask) ^ ((phase * 0x67d8b) & mask)
    low = ((low ^ (low >> 10)) * 0x6c8e9cf5) & mask
    low = ((low ^ (low >> 9)) * 0x5bd1e995) & mask
    return (i & ~mask) | (low ^ (low >> 10))


def write_scattered(path, count, *, mixed_widths=False, banks=1):
    block = bytearray(bytes.fromhex("48 8d 05 00 00 00 00") * ((1 << 20) * banks))
    for i in range((1 << 20) * banks):
        displacement = 0x5ffffff9 + (scattered_ordinal(i, banks) - i) * 7
        struct.pack_into("<i", block, i * 7 + 3, displacement)
    if mixed_widths:
        # NOP + six-byte LEA EAX has the same end and displacement field as
        # the seven-byte LEA RAX. Its source is one byte further into the slot.
        block[63 * 7::64 * 7] = b"\x90" * (len(block) // (64 * 7))
    write_blocks(path, count, block)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--mixed-widths", action="store_true", help="vary instruction alignment within each source bank")
    parser.add_argument("--vary-banks", action="store_true", help="give each bank in a full index run a distinct permutation")
    args = parser.parse_args()
    count = 96_000_000
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        sample = root / "oversize.exe"
        banks = 4 if args.vary_banks else 1
        write_scattered(sample, count, mixed_widths=args.mixed_widths, banks=banks)
        cache = root / "cache"
        with subprocess.Popen(
            [args.binary.resolve(), sample, "--xref=-", "--native-limit=1"],
            env=dict(os.environ, DFA_CACHE=str(cache)),
            stdin=subprocess.PIPE, stdout=subprocess.PIPE,
        ) as proc:
            elapsed = []
            try:
                for ordinal in (0, 1, 63, count // 2, count - 1, 0):
                    source = 0x1000 + ordinal * 7 + (args.mixed_widths and ordinal % 64 == 63)
                    start = perf_counter()
                    proc.stdin.write(f"{0x60001000 + 7 * scattered_ordinal(ordinal, banks):#x}\n".encode("ascii"))
                    proc.stdin.flush()
                    row = json.loads(proc.stdout.readline())
                    elapsed.append((perf_counter() - start) * 1000)
                    assert row["schema_version"] == "2.0" and row["next"] is None, row
                    assert row["lines"] == [{"at": hex(source), "text": "address"}], row
                    assert f"{count} refs;" in row["scope"] and not row["limited"], row
                proc.stdin.close()
                assert proc.wait(timeout=30) == 0
            finally:
                if proc.poll() is None:
                    proc.kill()
            index, = cache.rglob("*.qix")
            assert index.stat().st_size <= (256 << 20)
            with index.open("rb") as stream:
                assert stream.read(8) == b"ARXSET01"
            stamp = index.stat().st_mtime_ns
            # A different process can query a previously unseen region even
            # when temporary reference storage is unavailable.
            ordinal = count * 3 // 4 + 63
            target = 0x60001000 + 7 * scattered_ordinal(ordinal, banks)
            env = dict(os.environ, DFA_CACHE=str(cache))
            if os.name == "nt":
                env.update(TMP=str(root / "missing-temp"), TEMP=str(root / "missing-temp"))
            again = subprocess.run([args.binary.resolve(), sample, f"--xref={target:#x}", "--native-limit=1", "--json"],
                                   env=env, capture_output=True, check=True)
            result = json.loads(again.stdout)
            source = 0x1000 + 7 * ordinal + (args.mixed_widths and ordinal % 64 == 63)
            assert result["schema_version"] == "2.0" and result["next"] is None, result
            assert result["lines"] == [{"at": hex(source), "text": "address"}] and result["scope"] == row["scope"]
            assert index.stat().st_mtime_ns == stamp
        print(json.dumps({"references": count, "first_ms": round(elapsed[0], 3),
                          "reuse_median_ms": round(statistics.median(elapsed[1:]), 3),
                          "disk_index_bytes": index.stat().st_size}))


if __name__ == "__main__":
    main()
