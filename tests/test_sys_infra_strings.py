"""Static PE / ELF string tables, conditional loads, conflicts and paging."""
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

from test_native_query import image


def pe_fixture():
    raw = image()
    raw.extend(bytes(0x200))
    struct.pack_into("<H", raw, 0x86, 3)
    struct.pack_into("<I", raw, 0x98 + 56, 0x4000)
    struct.pack_into("<8sIIII12xI", raw, 0x98 + 240 + 80, b".data", 0x200, 0x3000,
                     0x200, 0x600, 0xC0000040)
    raw[0x410:0x416] = b"world\0"
    base = 0x140000000
    struct.pack_into("<QQ", raw, 0x440, base + 0x2000, base + 0x2010)
    struct.pack_into("<QQ", raw, 0x600, base + 0x2000, base + 0x2010)
    struct.pack_into("<II", raw, 0x460, 0x2000, 0x2010)
    struct.pack_into("<I", raw, 0x480, 0x2010)  # unrelated, no read
    struct.pack_into("<II", raw, 0x98 + 112 + 5 * 8, 0x20C0, 24)
    struct.pack_into("<IIHH", raw, 0x4C0, 0x2000, 12, 0xA040, 0xA048)
    struct.pack_into("<IIHH", raw, 0x4CC, 0x3000, 12, 0xA000, 0xA008)
    code = bytearray()
    for slot, load in [(0x2040, "48 8b 04 c8"), (0x3000, "48 8b 04 c8"), (0x2060, "48 63 04 88")]:
        code += bytes.fromhex("48 8d 05") + struct.pack("<i", slot - (0x1007 + len(code)))
        code += bytes.fromhex(load)
    code.append(0xC3)
    raw[0x200:0x200 + len(code)] = code
    return raw


def elf_fixture(dynamic=False, protected=False, conflicts=False):
    base = 0 if dynamic else 0x400000
    raw = bytearray(0x4000)
    raw[:7] = b"\x7fELF\x02\x01\x01"
    segments = [(1, 4, 0, 0x1000), (1, 5, 0x1000, 0x200), (1, 4, 0x2000, 0x200)]
    slot = 0x3000 if dynamic else 0x2100
    if dynamic:
        segments.extend([(1, 6, 0x3000, 0x1000), (2, 6, 0x3080, 64)])
        if protected:
            segments.append((0x6474E552, 4, 0x3000, 0x1000))
        # The file image points nowhere. Only the RELA addends link to the
        # two strings. A conflicting loader write disqualifies the slot.
        writes = [(slot, 8, 0x2020), (slot + 8, 8, 0x2040)]
        if conflicts:
            writes.append((slot + 12, 1, 0))
        for n, record in enumerate(writes):
            struct.pack_into("<QQQ", raw, 0x2180 + 24 * n, *record)
        struct.pack_into("<8Q", raw, 0x3080, 7, 0x2180, 8, 24 * len(writes), 9, 24, 0, 0)
    else:
        struct.pack_into("<QQ", raw, slot, base + 0x2020, base + 0x2040)
    struct.pack_into("<HHIQQQIHHHHHH", raw, 16, 3 if dynamic else 2, 62, 1,
                     base + 0x1000, 64, 0, 0, 64, 56, len(segments), 64, 0, 0)
    for n, (tag, flags, off, size) in enumerate(segments):
        struct.pack_into("<IIQQQQQQ", raw, 64 + 56 * n, tag, flags, off, base + off,
                         base + off, size, size, 0x1000 if tag == 1 else 8)
    raw[0x2020:0x2026] = b"first\0"
    raw[0x2040:0x2047] = b"second\0"
    code = bytes.fromhex("48 8d 05") + struct.pack("<i", slot - 0x1007) + bytes.fromhex("48 8b 04 f8 c3")
    raw[0x1000:0x1000 + len(code)] = code
    return raw


def check(exe, root):
    path = root / "string-tables.bin"
    env = dict(os.environ, DFA_CACHE=str(root / "cache"))

    def session(raw, *commands):
        path.write_bytes(raw)
        result = subprocess.run([exe, path, "--session-compact", "--json-v2", "--gpu=off"],
                                input=("\n".join(commands) + "\n").encode(), capture_output=True,
                                check=True, timeout=30, env=env)
        pages = [json.loads(line) for line in result.stdout.splitlines()]
        assert len(pages) == len(commands) and all("error" not in p for p in pages), pages
        return pages

    def sites(page):
        return [int(item["at"], 16) for item in page["lines"]]

    data = pe_fixture()
    whole, *pages = session(data, "xref str:0x411 20", "xref str:0x411 1", *(["next"] * 5))
    assert sites(whole) == [0x2048, 0x1007, 0x2064, 0x101D, 0x3008, 0x1012], whole
    assert "RVA32 candidate" in whole["lines"][2]["text"]
    assert "initial writable DIR64" in whole["lines"][4]["text"]
    assert all("if index=1" in item["text"] for item in whole["lines"][1::2])
    assert [item for page in pages for item in page["lines"]] == whole["lines"]
    assert [page["limited"] for page in pages] == [True] * 5 + [False]
    offsets = [5, 1, 6, 3, 0, 8, 4, 2]
    pages = session(data, *(f"xref str:0x411 2 {skip}" for skip in offsets))
    for skip, page in zip(offsets, pages):
        assert page["lines"] == whole["lines"][skip:skip + 2], (skip, page)
    found, refs, follow = session(data, "search orld", "xref @hit:1", "asm @ref:6 1")
    assert found["hits"] and refs["lines"] == whole["lines"] and sites(follow) == [0x1012]

    # Neither a missing relocation nor a write alias proves a loaded pointer.
    for where, value in [(0x4D6, 0), (0x4D4, 0xA007), (0x4D4, 0xA008)]:
        bad = bytearray(data)
        struct.pack_into("<H", bad, where, value)
        page, = session(bad, "xref str:0x410")
        assert 0x3008 not in sites(page), page
    iat = bytearray(data)
    struct.pack_into("<II", iat, 0x98 + 112 + 12 * 8, 0x3008, 8)
    page, = session(iat, "xref str:0x410")
    assert 0x3008 not in sites(page), page

    # Only an actual dword read supports an RVA32 candidate. A store, load
    # of the wrong width, relocation overlap or stray raw dword is insufficient.
    for ins in ("48 89 04 88", "48 8b 04 88", "90 90 90 90", "64 8b 04 88"):
        bad = bytearray(data)
        bad[0x21D:0x221] = bytes.fromhex(ins)
        page, = session(bad, "xref str:0x410")
        assert 0x2064 not in sites(page) and 0x2080 not in sites(page), page
    overlap = bytearray(data)
    struct.pack_into("<H", overlap, 0x4C8, 0xA063)
    page, = session(overlap, "xref str:0x410")
    assert 0x2064 not in sites(page), page

    direct = bytearray(data)
    direct[0x200:0x207] = bytes.fromhex("8b 05") + struct.pack("<i", 0x2064 - 0x1006) + b"\xc3"
    page, = session(direct, "xref str:0x410")
    assert sites(page) == [0x2048, 0x2064, 0x1000, 0x3008], page
    assert "index" not in page["lines"][2]["text"]

    for dynamic, protected, evidence in [(False, False, "ELF read-only absolute"),
                                         (True, False, "initial writable RELATIVE"),
                                         (True, True, "protected RELATIVE")]:
        fixture = elf_fixture(dynamic, protected)
        first, second = session(fixture, "xref str:0x2042 1", "next")
        assert sites(first) == [0x3008 if dynamic else 0x2108] and evidence in first["lines"][0]["text"], first
        assert sites(second) == [0x1007] and "if index=1" in second["lines"][0]["text"], second

    page, = session(elf_fixture(True, True, True), "xref str:0x2042")
    assert not page["lines"], page
    raw = elf_fixture(True)
    raw[0x3080:0x30C0] = bytes(64)
    struct.pack_into("<QQ", raw, 0x3000, 0x2020, 0x2040)
    page, = session(raw, "xref str:0x2042")
    assert not page["lines"], page


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        check(Path(sys.argv[1]).resolve(), Path(folder))
