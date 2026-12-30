"""x64 PE function names retained by ordinary COFF links, without PDBs."""
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

from test_native_query import image


def fixture(records, export=None):
    data = image()
    data[0x220:0x224] = bytes.fromhex("8b 41 04 c3")
    struct.pack_into("<II", data, 0x98+136, 0x2000, 24)
    struct.pack_into("<6I", data, 0x400, 0x1000, 0x100d, 0, 0x1020, 0x1024, 0)
    if export:
        name, target = export
        struct.pack_into("<II", data, 0x98+112, 0x2040, 0xc0)
        struct.pack_into("<5I", data, 0x440+20, 1, 1, 0x2070, 0x2074, 0x2078)
        struct.pack_into("<IIH", data, 0x470, target, 0x2080, 0)
        data[0x480:0x480+len(name)] = name.encode()
    strings = bytearray(4)
    start = len(data)

    def add(name, value, section=1, kind=0x20, storage=2, aux=0):
        raw = name.encode()
        if len(raw)>8:
            name_offset = len(strings)
            strings.extend(raw+b"\0")
            raw = struct.pack("<II", 0, name_offset)
        data.extend(struct.pack("<8sIhHBB", raw, value, section, kind, storage, aux))

    for record in records:
        add(*record)
    struct.pack_into("<II", data, 0x8c, start, (len(data)-start)//18)
    struct.pack_into("<I", strings, 0, len(strings))
    return data+strings


def check(exe, root):
    path = root/"bill.dll"

    def run(data, *commands, note=""):
        path.write_bytes(data)
        cli = [exe, path, "--json=v1", "--session=full"]
        if note:
            project = root/"bill.dfa"
            project.write_text(note, encoding="utf8")
            cli.append("--project="+str(project))
        out = subprocess.check_output(cli, input=("\n".join(commands)+"\n").encode(), timeout=20)
        rows = list(map(json.loads, out.splitlines()))
        assert len(rows) == len(commands), rows
        return rows

    def text(row):
        return "\n".join(line["text"] for line in row["lines"])

    data = fixture([("invoice_total", 0), ("taxValue", 32, 1, 0x20, 3, 1), ("aux", 64)])
    first, anchor = run(data, "explain invoice_total 1", "asm @1 1")
    assert first["lines"] == [{"rva": 0x1000, "text": "taxValue(rcx)"}], first
    assert anchor["lines"] == [{"rva": 0x1000, "text": "call 0x0000000140001020 ; taxValue"}], anchor
    assert anchor["next_rva"] == 0x1005 and data[0x200:0x205] == bytes.fromhex("e8 1b000000"), anchor
    one, two, asm, calls, body, leaf, aux = run(data, "asm sym:taxValue 1", "asm taxValue 1",
        "asm invoice_total 1", "calls entry", "explain invoice_total", "explain taxValue", "asm sym:aux")
    assert one == two and one["lines"][0]["rva"] == 0x1020 and "error" in aux
    assert text(one) == "mov eax, [rcx+0x04]", one
    assert "; taxValue" in text(asm) and text(calls) == "taxValue"
    assert text(body).splitlines()[0] == "taxValue(rcx)", body
    assert "arg1" in text(leaf) and "Win64" in leaf["scope"]
    override, = run(data, "explain entry", note="1020 local_tax\n")
    assert "call local_tax" in text(override)

    data = fixture([("_ZN4Sale3taxEi", 32)])
    short, raw = run(data, "explain entry", "calls entry")
    assert "+0x1020 -> Sale::tax" in text(short) and text(raw) == "_ZN4Sale3taxEi"
    data = fixture([("inside", 32)], ("outside", 0x1020))
    calls, sym = run(data, "calls entry", "asm sym:inside 1")
    assert text(calls) == "outside" and sym["lines"][0]["rva"] == 0x1020
    data = fixture([("taxRate", 32)], ("taxRate", 0x1040))
    ordinary, qualified, calls = run(data, "asm taxRate 1", "asm sym:taxRate 1", "calls entry")
    assert ordinary["lines"][0]["rva"] == 0x1040 and qualified["lines"][0]["rva"] == 0x1020
    assert text(calls) == "sym:taxRate"

    data = fixture([("tax", 32), ("other", 32)])
    alias, calls = run(data, "asm sym:tax 1", "calls entry")
    assert alias["lines"][0]["rva"] == 0x1020 and text(calls) == "+0x1020"
    for records in ([("tax", 32), ("tax", 64)], [("tax", 32), ("last", 64, 1, 0x20, 2, 1)],
                    [("tax", 33)], [("tax", 32, 2)], [("tax", 32, 1, 0)], [("tax", 0x100)]):
        error, calls = run(fixture(records), "asm sym:tax 1", "calls entry")
        assert "error" in error and text(calls) == "+0x1020", records

    for pos, value in ((0x8c, 0x200), (0x90, 1 << 24), (0x604, 3), (0x612, 0xffffffff)):
        data = fixture([("item_total", 32)])
        struct.pack_into("<I", data, pos, value)
        error, one = run(data, "asm sym:item_total 1", "asm 1020 1")
        assert "error" in error and one["lines"][0]["rva"] == 0x1020, pos


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(sys.argv[1]).resolve(), Path(tmp))
    print("[PASS] COFF function lookup, labels and conflicts")
