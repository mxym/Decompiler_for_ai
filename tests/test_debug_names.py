"""Debug names must not become declarations or instruction boundaries."""
import json
from pathlib import Path
from struct import pack
import subprocess
import sys
import tempfile

from test_native_pdb import image, pdb, publics, record
from test_sys_core_debug import packed_dwarf
from test_native_debug import with_elf


def check(exe, root):
    path = root / "sample.exe"
    sym = root / "table.pdb"

    def query(*args):
        return json.loads(subprocess.check_output([exe, path, "--json", *args], timeout=10))

    def matches(name):
        return query("--list=symbols:" + name)["lines"]

    path.write_bytes(image(sym))
    assert not matches("subtotal")
    sym.write_bytes(pdb(guid=bytes(16)))
    assert not matches("subtotal")
    sym.write_bytes(pdb())
    assert matches("subtotal")[0]["at"] == "0x1000"
    assert query("--list=functions:subtotal")["lines"][0]["at"] == "0x1000"
    assert "subtotal" in query("--list=summary:0x1000")["lines"][0]["text"]
    assert query("--explain=sym:subtotal")["lines"] == query("--explain=0x1000")["lines"]
    # An exact data public and an interior/out-of-section name.
    pub, symbols = publics(b"alias")
    symbols += record(0x110d, pack("<IIH", 0x74, 0x40, 2) + b"prices\0")
    symbols += record(0x110d, pack("<IIH", 0x74, 0x8000000, 2) + b"badindex\0")
    sym.write_bytes(pdb(public=(pub, symbols)))
    assert matches("prices") and not matches("badindex")
    assert "prices" in query("--xref=sym:prices")["scope"]
    assert not query("--list=functions:prices")["lines"]
    path.write_bytes(packed_dwarf())
    assert matches("channel")[0]["at"] == "0x1020"
    assert "channel" in query("--explain=sym:channel")["scope"]
    # Only a single DW_OP_addr denotes a static object. Adding a dereference
    # changes the location, even though the first nine bytes match.
    for suffix in (b"", b"\x06"):
        abbrev = bytes.fromhex("01 11 01 11 01 12 06 00 00 02 34 00 03 08 02 18 00 00 00")
        info = pack("<HBBIBQI", 5, 1, 8, 0, 1, 0x401020, 9)
        info += b"\x02exchange\0" + bytes([9 + len(suffix), 3]) + pack("<Q", 0x402000) + suffix + b"\0"
        path.write_bytes(with_elf({".debug_info": pack("<I", len(info)) + info, ".debug_abbrev": abbrev}))
        assert bool(matches("exchange")) == (not suffix)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(sys.argv[1], Path(tmp))
