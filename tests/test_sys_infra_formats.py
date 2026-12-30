"""Mixed memory streams, fragment unions and independent RSDS identities."""
import json
import os
from pathlib import Path
import random
from struct import pack, pack_into, unpack_from
import subprocess
import sys
import tempfile

from test_native_query import image
from test_runtime_image import BASE, dump, fixture


def mixed(full, fragments, reverse=False):
    """A selected 0x3000-byte module, with both memory lists in one dump."""
    data = bytearray(0x100)
    pack_into("<4sIII", data, 0, b"MDMP", 0xa793, 3, 32)
    pack_into("<III", data, 32, 4, 112, 0x50)
    pack_into("<IQI", data, 0x50, 1, BASE, 0x3000)
    pack_into("<I", data, 0x54 + 20, 0xc0)
    name = "example.dll".encode("utf-16le")
    pack_into("<I", data, 0xc0, len(name))
    data[0xc4:0xc4 + len(name)] = name
    for kind, spans in [(5, fragments), (9, full)]:
        size = (16 if kind == 9 else 4) + len(spans) * 16
        pack_into("<III", data, 44 if (kind == 9) == reverse else 56, kind, size, len(data))
        offset = len(data) + size
        data += pack("<QQ", len(spans), offset) if kind == 9 else pack("<I", len(spans))
        for rva, raw in spans:
            data += pack("<QQ", BASE + rva, len(raw)) if kind == 9 else pack("<QII", BASE + rva, len(raw), offset)
            offset += len(raw)
        data += b"".join(raw for _, raw in spans)
    return data


def snapshot(path):
    data = path.read_bytes()
    kind, directory_size, table = unpack_from("<III", data, 44)
    count, file = unpack_from("<QQ", data, table)
    assert kind == 9 and directory_size == 16 * (count + 1)
    values = {}
    last = BASE
    for i in range(count):
        address, size = unpack_from("<QQ", data, table + 16 + 16 * i)
        assert last <= address < BASE + 0x3000 and size > 0
        last = address + size
        assert last <= BASE + 0x3000
        values.update(enumerate(data[file:file + size], address - BASE))
        file += size
    assert file == len(data)
    return values


def debug_image(paths, padding=0):
    pe = image()
    count = len(paths) + padding
    length = 28 * count
    records = bytearray(length)
    for i, path in enumerate(paths, padding):
        record = b"RSDS" + bytes([i % 255 + 1]) * 16 + pack("<I", i + 1) + path + b"\0"
        offset = len(records)
        pack_into("<7I", records, 28 * i, 0, 0, 0, 2, len(record), 0x2000 + offset, 0x400 + offset)
        records += record
    records += b"\0C:\\src\\one.cpp\0C:\\src\\two.cpp\0"
    pack_into("<II", pe, 0x98 + 112 + 6 * 8, 0x2000, length)
    pack_into("<I", pe, 0x98 + 56, 0x2000 + ((len(records) + 4095) & -4096))
    pack_into("<III", pe, 0x98 + 240 + 40 + 8, len(records), 0x2000, len(records))
    pe[0x400:] = records
    return pe


def check(exe, root):
    source = root / "input.bin"
    env = dict(os.environ, DFA_CACHE=str(root / "cache"))

    def run(*args, code=0, commands=None):
        result = subprocess.run([exe, source, "--gpu=off", *args], capture_output=True, timeout=30, env=env,
                                input=("\n".join(commands) + "\n").encode() if commands else None)
        assert result.returncode == code, (args, result.returncode, result.stdout[:500], result.stderr[:500])
        return result

    def query(*args):
        return json.loads(run(*args, "--json=v1").stdout)

    for reverse in (False, True):
        # A single Memory64 byte cannot mask any earlier captured bytes.
        data = mixed([(0x1000, b"\xcc")], [(0, b"ItemName" + bytes(4088))], reverse)
        source.write_bytes(data)
        assert query("--header")["captured_bytes"] == 4097
        hit = query("--search=ItemName")
        assert hit["offset"] == data.index(b"ItemName") and hit["rva"] == 0
        limited = run("--search=ItemName", "--json=v2")
        assert json.loads(limited.stdout)["coverage"] == {"status": "partial", "unresolved": ["incomplete image"]}
        assert json.loads(limited.stderr) == {"schema_version": "2.0", "warning": "partial_search",
                                             "reason": "incomplete image"}
        assert query("--bytes=1000")["bytes"] == "cc"

        # Both memory lists can cross one PE header or one instruction.
        # Duplicated bytes count once, with deterministic physical offsets.
        disk = image()
        memory = bytearray(0x3000)
        memory[:0x200] = disk[:0x200]
        memory[0x1000:0x1100] = disk[0x200:0x300]
        memory[0x2000:0x2100] = disk[0x400:0x500]
        marks = [(0x2010, "ByteOrder".encode("utf-16be"), "utf16be"),
                 (0x2040, "ПРИВЕТ".encode("utf-16le"), "utf16le"),
                 (0x2070, "ÜBER".encode(), "utf8")]
        parts = [(0x1002, 0x1004), (20, 47), (0x2000, 0x2002)]
        for at, raw, _ in marks:
            memory[at - 1:at + len(raw) + 1] = b"." + raw + b"."
            parts.append((at + 1, at + len(raw) - 2))
        chunks = [(i, memory[i:j]) for i, j in reversed(parts)]
        data = mixed(chunks, [(0, memory), (0x20000, b"OtherModule")], reverse)
        source.write_bytes(data)
        header = query("--header")
        assert header["machine"] == "x64" and header["captured_bytes"] == len(memory)
        assert "call" in query("--asm=entry", "--native-limit=1")["lines"][0]["text"]
        assert query("--search=hello")["offset"] == len(data) - sum(len(raw) for _, raw in chunks) + sum(
            len(raw) for addr, raw in chunks if addr > 0x2000)
        assert not run("--search=OtherModule", "--json=v1", code=1).stdout
        terms = ("byteorder", "привет", "über")
        commands = ["search region=.rdata " + term for term in terms]
        replies = list(map(json.loads, run("--session=full", "--json=v1", "--search-ignore-case",
                                           commands=commands).stdout.splitlines()))
        assert len(replies) == len(terms)
        for term, reply, (rva, _, encoding) in zip(terms, replies, marks):
            row = query("--search=" + term, "--search-ignore-case", "--region=.rdata")
            assert (row["rva"], row["encoding"]) == (rva, encoding), row
            assert [(r["offset"], r["encoding"]) for r in reply["hits"]] == [(row["offset"], encoding)], reply

        details = run("--session=full", "--json=v2", "--search-ignore-case", commands=commands)
        for term, reply in zip(terms, map(json.loads, details.stdout.splitlines())):
            row = json.loads(run("--search=" + term, "--search-ignore-case", "--region=.rdata",
                                 "--json=v2").stdout)["hits"][0]
            assert reply["hits"][0]["context"] == row["context"] and term.casefold() in row["context"].casefold()

    # Displayed context is confined to the selected captured run. Heap
    # strings in the preceding record and a following DLL are not leaked.
    for large in (False, True):
        source.write_bytes(fixture(large))
        direct = json.loads(run("--search=invoice", "--json=v2").stdout)
        stream = json.loads(run("--session=full", "--json=v2", commands=["search invoice"]).stdout)
        assert [h["context"] for h in direct["hits"]] == [h["context"] for h in stream["hits"]]
        assert stream["hits"][1]["context"] == "invoice note"

    # A fragmented section begins with a split BOM. Markers occur at
    # chunk boundaries in the serial and parallel portions of the scan.
    size = 7 << 20
    header = image()[:0x200]
    pack_into("<I", header, 0x98 + 56, 0x2000 + size)
    pack_into("<I", header, 0x98 + 240 + 40 + 8, size)
    payload = bytearray(b"\0a" * (size // 2))
    payload[:2] = b"\xfe\xff"
    positions = [(1 << 18) - 2, (1 << 20) + 2, (5 << 20) - 2]
    for at in positions:
        payload[at:at + 8] = "ÜBER".encode("utf-16-be")
    cut = positions[-1] + 3
    data = dump([(BASE, "wide.exe")], [(BASE, header), (BASE + 0x2000 + cut, payload[cut:]),
                                      (BASE + 0x2000 + 1, payload[1:cut]), (BASE + 0x2000, payload[:1])])
    pack_into("<I", data, 32 + 24 + 4 + 8, 0x2000 + size)
    source.write_bytes(data)
    rows = json.loads(run("--json=v2", "--search=über", "--search-ignore-case", "--region=.rdata").stdout)
    assert [(h["encoding"], int(h["rva"], 16) - 0x2000) for h in rows["hits"]] == [
        ("utf16be", at) for at in positions]
    sequence = ["search region=.rdata über"] + ["next"] * 4
    details = run("--session=full", "--json=v2", "--search-ignore-case", "--native-limit=1", commands=sequence)
    hits = [h for r in map(json.loads, details.stdout.splitlines()) for h in r["hits"]]
    assert hits == [{k: row[k] for k in hits[0]} for row in rows["hits"]]
    raw = "ÜBER".encode("utf-16be").hex(" ")
    assert query("--bytes=" + hits[-1]["at"], "--native-limit=8")["bytes"] == raw
    data = run("--session=full", "--json=v2", "--search-ignore-case", "--native-limit=1",
               commands=sequence + ["bytes @hit:3 8"])
    assert json.loads(data.stdout.splitlines()[-1])["bytes"] == raw

    # Compare random interval unions with a byte-wise oracle after saving.
    # This includes nested, disjoint, adjacent and clipped module ranges.
    rng = random.Random(72301)
    payload = bytes(rng.randrange(256) for _ in range(256))
    for trial in range(16):
        expected = {}
        origin = (-15, 0x1800, 0x3000 - 150)[trial % 3]

        def fragments():
            cuts = sorted(rng.sample(range(len(payload)), 32))
            spans = []
            for begin, end in zip(cuts[::2], cuts[1::2]):
                raw = payload[begin:end]
                at = origin + begin
                spans.append((at, raw))
                expected.update((i, c) for i, c in enumerate(raw, at) if 0 <= i < 0x3000)
            rng.shuffle(spans)
            return spans

        source.write_bytes(mixed(fragments(), fragments(), trial % 2 != 0))
        path = root / f"round-{trial}.dmp"
        run("--dump-image=" + str(path))
        assert snapshot(path) == expected, trial

    # Distinct bytes at the same VA cannot form one coherent image.
    source.write_bytes(mixed([(12, b"new")], [(10, b"--old")]))
    err = run("--header", "--json=v1", code=3)
    assert not err.stdout and "conflicting" in json.loads(err.stderr)["error"]["message"]
    assert query("--header=modules")["modules"] == 1
    source.write_bytes(mixed([(0, b"valid")], [(9, b"broken")])[:-1])
    err = run("--header", "--json=v1", code=3)
    assert not err.stdout and "truncated" in json.loads(err.stderr)["error"]["message"]

    # Distinct RSDS records, identical path text, an unrelated path list,
    # and the largest previously accepted directory plus one more record.
    first, second = "C:\\build\\First.pdb", "D:\\产物\\Second.pdb"
    paths = [first.encode(), second.encode(), first.encode()]
    for padding in (0, 1025):
        pe = debug_image(paths, padding)
        source.write_bytes(pe)
        header = query("--header")
        assert "pdb_path" not in header and header["pdb_paths"] == [first, second]
        assert header["pdb_multiple"] and "pdb_incomplete" not in header
        line = run("--header").stdout.decode()
        assert line.count(first) == 1 and line.count(second) == 1 and line.index(first) < line.index(second)
        one = query("--header=paths", "--native-limit=1")
        assert one["pdb_paths"] == [first, second] and one["next_skip"] == 1
        two = query("--header=paths", "--native-limit=1", "--native-skip=1")
        assert [p["path"] for p in one["paths"] + two["paths"]] == ["C:\\src\\one.cpp", "C:\\src\\two.cpp"]
        assert "next_skip" not in two

    pe = debug_image(paths[:2])
    for offset, value in [(0x400 + 24, 0x481), (0x400 + 20, 0xffffffe0), (0x400 + 56 + 20, 0)]:
        broken = bytearray(pe)
        pack_into("<I", broken, offset, value)
        source.write_bytes(broken)
        header = json.loads(run("--header", "--json=v2").stdout)
        assert header["pdb_path"] == second and header["pdb_incomplete"]
        assert header["coverage"]["status"] == "partial"
        assert "incomplete PDB records" in header["coverage"]["unresolved"]
    source.write_bytes(debug_image([first.encode(), first.encode()]))
    duplicate = query("--header")
    assert duplicate["pdb_path"] == first and duplicate["pdb_multiple"]
    source.write_bytes(debug_image([b"bad\npath.pdb", b"\xffbad.pdb", first.encode()]))
    clean = query("--header")
    assert clean["pdb_path"] == first and clean["pdb_incomplete"]


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        check(Path(sys.argv[1]).resolve(), Path(directory))
    print("PASS mixed minidump streams, snapshot union, and independent RSDS records")
