"""Offline regressions for E0 formats, address selection and cache integrity."""
import json
import os
from pathlib import Path
import shutil
from struct import pack, pack_into, unpack_from
import subprocess
import sys
import tempfile
import zlib

from test_native_elf import image as elf_image
from test_native_pdb import image as pdb_image, pdb
from test_native_query import image as pe_image


PE_OPT = 0x98
PE_BASE = 0x140000000


def check_cache(root, query):
    sample = root / "cache-sample.exe"
    sample.write_bytes(pe_image())
    baseline = query(sample, "--xref=0x1020")
    index, = (root / "cache").rglob("*.qix")
    clean = index.read_bytes()
    assert clean.startswith(b"ARXREF08") and clean[-16:-8] == b"DFAXCRC1", clean[:16]
    assert unpack_from("<II", clean, len(clean) - 8) == (len(clean) - 16, zlib.crc32(clean[:-16]))
    stamp = index.stat().st_mtime_ns
    assert query(sample, "--xref=0x1020") == baseline and index.stat().st_mtime_ns == stamp
    for offset in (0, 27, len(clean) // 2, len(clean) - 1):
        corrupted = bytearray(clean)
        corrupted[offset] ^= 1
        index.write_bytes(corrupted)
        assert query(sample, "--xref=0x1020") == baseline and index.read_bytes() == clean
    for corrupted in (clean[:-16], clean[:len(clean)//2], clean + b"\0"):
        index.write_bytes(corrupted)
        assert query(sample, "--xref=0x1020") == baseline and index.read_bytes() == clean


def pe_lifecycle(bad=False):
    data = pe_image()
    data[0x200:0x200] = bytes(0x200)
    pack_into("<H", data, 0x86, 6)
    pack_into("<II", data, PE_OPT+56, 0x7000, 0x400)
    pack_into("<II", data, PE_OPT+112+9*8, 0x2010, 40)
    pack_into("<Q", data, 0x628, PE_BASE+0x2050)
    pack_into("<QQQ", data, 0x650, PE_BASE+0x1020, PE_BASE+(0x2000 if bad else 0x1040), 0)
    for i, raw in enumerate((0x400, 0x600)):
        pack_into("<I", data, PE_OPT+240+40*i+20, raw)
    for i, group in enumerate(("XI", "XC", "XP", "XT")):
        raw = len(data)
        rva = 0x3000+0x1000*i
        section = PE_OPT+240+40*(2+i)
        name = b".CRT$XYA" if bad and group=="XT" else (".CRT$"+group+"M").encode()
        data[section:section+8] = name
        pack_into("<IIII", data, section+8, 8, rva, 0x200, raw)
        pack_into("<I", data, section+36, 0x40000040)
        data += pack("<Q", PE_BASE+0x1060+16*i).ljust(0x200, b"\0")
        data[0x460+16*i:0x464+16*i] = b"\x31\xc0\xc3\x90"
    return data


def elf_lifecycle(bad=False):
    base = 0x400000
    data = elf_image(base)
    data += bytes(0x400)
    pack_into("<H", data, 56, 5)
    pack_into("<IIQQQQQQ", data, 64+3*56, 1, 6, 0x900, base+0x3000, base+0x3000, 0x400, 0x400, 0x100)
    tags = [(12, base+0x1000), (13, base+0x1030), (32, base+0x3100), (33, 7 if bad else 8),
            (25, base+0x3108), (27, 8), (26, base+0x3110), (28, 8),
            (7, base+0x3140), (8, 24), (9, 24), (0, 0)]
    pack_into("<IIQQQQQQ", data, 64+4*56, 2, 6, 0x900, base+0x3000, base+0x3000,
              16*len(tags), 16*len(tags), 8)
    for i, (kind, value) in enumerate(tags):
        pack_into("<QQ", data, 0x900+i*16, kind, value)
    pack_into("<QQQ", data, 0xa00, base+0x1020, base+0x1030, base+0x1040)
    pack_into("<QQQ", data, 0xa40, base+0x3180, 37, base+(0x2000 if bad else 0x1040))
    data[0x400+3*24+4] = 0x1a  # defined STT_GNU_IFUNC
    return data


def check_lifecycle(root, query):
    cases = [(pe_lifecycle, ("pe.tls_callback", "pe.crt_xi", "pe.crt_xc", "pe.crt_xp", "pe.crt_xt"),
              ("pe.crt_xt",)),
             (elf_lifecycle, ("elf.ifunc", "elf.irelative", "elf.preinit_array", "elf.init",
                              "elf.init_array", "elf.fini", "elf.fini_array"), ("elf.preinit_array", "elf.irelative"))]
    for fixture, expected, missing in cases:
        sample = root / (fixture.__name__+".bin")
        sample.write_bytes(fixture())
        for option in ("--header", "--functions", "--symbols", "--explain=entry"):
            report = query(sample, option)
            output = json.dumps(report)
            assert all(source in output for source in expected), (option, report)
        sample.write_bytes(fixture(bad=True))
        header = query(sample, "--header")
        sources = {row["kind"] for row in header["lifecycle_roots"]}
        assert sources == set(expected)-set(missing), header
        assert any("lifecycle" in gap for gap in header["coverage"]["unresolved"]), header


def check_exports(root, query):
    sample = root / "duplicate-exports.dll"
    data = pe_image()
    pack_into("<II", data, PE_OPT+112, 0x2010, 0x70)
    pack_into("<IIIIII", data, 0x420, 1, 2, 2, 0x2038, 0x2040, 0x2048)
    pack_into("<IIIIHH", data, 0x438, 0x1020, 0x1020, 0x2050, 0x2054, 0, 1)
    data[0x450:0x458] = b"DUP\0DUP\0"
    sample.write_bytes(data)
    for selector in ("export:DUP", "sym:DUP"):
        answer = query(sample, "--explain="+selector)
        assert answer["lines"][0]["at"] == "0x1020", answer
    pack_into("<I", data, 0x43c, 0x1040)
    sample.write_bytes(data)
    assert "ambiguous" in str(query(sample, "--explain=export:DUP", error=True))
    pack_into("<II", data, 0x438, 0x2060, 0x2060)
    data[0x460:0x46b] = b"test.alpha\0"
    sample.write_bytes(data)
    error = str(query(sample, "--explain=export:DUP", error=True))
    assert "forward" in error and "test.alpha" in error, error


def check_elf_coordinates(root, query):
    sample = root / "low-base.elf"
    data = elf_image(0x1000)
    pack_into("<Q", data, 24, 0x1000)
    pack_into("<Q", data, 40, 0)
    pack_into("<HHHH", data, 56, 2, 0, 0, 0)
    for i, (flags, file_at, va, size) in enumerate(((5, 0x200, 0x1000, 0x80), (4, 0x300, 0x2000, 0x40))):
        pack_into("<IIQQQQQQ", data, 64+56*i, 1, flags, file_at, va, va, size, size, 0x100)
    sample.write_bytes(data)
    answer = query(sample, "--bytes=0x1000", "--native-limit=4")
    assert answer["at"] == "0x1000" and answer["bytes"] == "55 53 44 00", answer
    assert query(sample, "--bytes=rva:0x1000", "--native-limit=4")["bytes"] == answer["bytes"]
    assert query(sample, "--bytes=va:0x2000", "--native-limit=4")["bytes"] == answer["bytes"]
    assert query(sample, "--bytes=va:0x1000", "--native-limit=4")["at"] == "0x0"
    query(sample, "--bytes=0x2000", error=True)


def check_wide(root, query):
    sample = root / "wide.bin"
    le, be = "HelloWide", "BeOnlyWide"
    data = b"pad!" + bytes(4)
    le_at = len(data)
    data += le.encode("utf-16-le") + bytes(4)
    be_at = len(data)
    data += be.encode("utf-16-be") + bytes(4) + b"tail!"
    sample.write_bytes(data)
    for word, at, encoding, alias in ((le, le_at, "utf16le", "utf16be"), (be, be_at, "utf16be", "utf16le")):
        for mode, expected in (("auto", [(at, encoding)]), (encoding, [(at, encoding)]), (alias, [])):
            options = ["--search-encoding="+mode]
            standalone = query(sample, "--search="+word, *options, search=True)
            session = query(sample, "--session=full", *options, text="search "+word+"\n")
            for out in (standalone, session):
                actual = [(int(hit["offset"], 0) if isinstance(hit["offset"], str) else hit["offset"],
                           hit["encoding"]) for hit in out["hits"]]
                assert actual == expected, (word, mode, out)
    sample.write_bytes(b"\0A\0B\0")
    for encoding, at in (("utf16le", 1), ("utf16be", 0)):
        hits = query(sample, "--search=AB", "--search-encoding="+encoding, search=True)["hits"]
        assert len(hits) == 1 and int(hits[0]["offset"], 16) == at, hits


def check_pdb_and_paths(root, query):
    sample = root / "books.dll"
    local = sample.with_suffix(".pdb")
    sample.write_bytes(pdb_image("books.pdb"))
    assert query(sample, "--header")["pdb_status"] == "missing"
    local.write_bytes(pdb(age=999))
    assert query(sample, "--header")["pdb_status"] == "missing"
    local.write_bytes(b"short PDB")
    assert query(sample, "--header")["pdb_status"] == "incomplete"
    local.write_bytes(pdb())
    assert query(sample, "--header")["pdb_status"] == "loaded"
    if os.name != "nt":
        return
    branch = root / "wide-path"
    path = branch / ("first-"+"a"*120) / ("second-"+"b"*120) / "long-sample.exe"
    assert len(str(path)) > 260
    extended = Path("\\\\?\\"+str(path))
    extended.parent.mkdir(parents=True)
    try:
        extended.write_bytes(pe_image())
        assert query(path, "--header")["format"] == "PE"
        assert query(path, "--asm=entry", "--native-limit=1")["lines"]
        assert query(path, "--search=hello", search=True)["hits"]
    finally:
        shutil.rmtree(Path("\\\\?\\"+str(branch)))


def check(exe, root):
    env = dict(os.environ, DFA_CACHE=str(root / "cache"))

    def query(path, *options, error=False, search=False, text=None):
        args = [exe, path, "--gpu=off", "--json=v2", *options]
        process = subprocess.run(args, input=text, encoding="utf-8", capture_output=True, env=env, timeout=45)
        assert process.returncode in ((3,) if error else (0, 1) if search else (0,)), (args, process.stdout, process.stderr)
        return json.loads(process.stdout or process.stderr)

    check_cache(root, query)
    check_lifecycle(root, query)
    check_exports(root, query)
    check_elf_coordinates(root, query)
    check_wide(root, query)
    check_pdb_and_paths(root, query)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        check(Path(sys.argv[1]).resolve(), Path(directory))
    print("[PASS] E0 format and cache trust")
