"""Bounded, address-verified DWARF and PDB queries against generated metadata."""

from pathlib import Path
from struct import pack, pack_into
import sys
import tempfile

from test_native_callsite import run, text
from test_native_debug import with_elf
from test_native_pdb import image, pdb, publics, record


def packed_dwarf(*, legacy=False, noise=0, padding=0, issue="", high=False, store=None):
    # An inlined subrecord with three packed integers and an exact high
    # halfword. DWARF 4 measures bit_offset from the high end, DWARF 5
    # measures data_bit_offset from the origin of the enclosing record.
    abbrev = bytearray()

    def code(n, tag, children, *attrs):
        abbrev.extend((n, tag, children, *attrs, 0, 0))

    code(1, 0x11, 1, 0x11, 1, 0x12, 6)
    code(2, 0x24, 0, 0x0b, 11, 0x3e, 11)
    code(3, 0x13, 1, 3, 8, 0x0b, 11)
    code(4, 0x0d, 0, 3, 8, 0x49, 19, 0x38, 11)
    code(5, 0x0f, 0, 0x49, 19)
    code(6, 0x2e, 1, 3, 8, 0x49, 19, 0x11, 1, 0x12, 6)
    code(7, 5, 0, 3, 8, 0x49, 19)
    location = [0x0c, 11, 0x38, 11, 0x0b, 11] if legacy else [0x6b, 11]
    code(8, 0x0d, 0, 3, 8, 0x49, 19, 0x0d, 11, *location)
    code(9, 0x34, 0)
    code(10, 0x34, 0, 0x1c, 4)
    abbrev.append(0)
    info = bytearray(4)
    info += pack("<HIB", 4, 0, 8) if legacy else pack("<HBBI", 5, 1, 8, 0)
    body = bytes.fromhex(store or ("0fb74702 90909090 c3" if high else "8b07 c1e805 83e03f c3"))
    assert len(body) <= 16
    info += pack("<BQI", 1, 0x401020, len(body))
    scalar = len(info)
    info += bytes([2, 4, 7])
    subrecord = len(info)
    info += b"\x03Channels\0\x04"
    for name, pos, width in ((b"red", 0, 5), (b"green", 5, 6), (b"blue", 11, 5), (b"alpha", 16, 16)):
        if issue == "overlap" and name == b"green":
            pos -= 1
        if issue == "past" and name == b"alpha":
            pos += 1
        info += b"\x08" + name + b"\0" + pack("<IB", scalar, width)
        info += bytes([32-pos-width, 0, 4]) if legacy else bytes([pos])
    info += b"\0" + b"\x09"*noise
    info += b"\x0a" + pack("<I", padding) + bytes(padding)
    owner = len(info)
    info += b"\x03Pixel\0\x04\x04color\0" + pack("<I", subrecord) + b"\0\0"
    pointer = len(info)
    info += b"\x05" + pack("<I", owner + (issue == "interior"))
    fn = b"\x06channel\0" + pack("<IQI", scalar, 0x401020, len(body))
    fn += b"\x07pixel\0" + pack("<I", pointer)
    if store:
        for name in (b"first", b"second"):
            fn += b"\x07" + name + b"\0" + pack("<I", scalar)
    fn += b"\0"
    info += fn
    if issue == "duplicate":
        info += b"\x09"*noise + fn
    if issue != "incomplete":
        info += b"\0"
    pack_into("<I", info, 0, len(info)-4)
    data = with_elf({".debug_info": info, ".debug_abbrev": abbrev})
    data[0x220:0x220+len(body)] = body
    for size in (0x440, 0x540):
        pack_into("<Q", data, size, len(body))
    return data


def check_dwarf(exe, path):
    samples = ({}, {"legacy": True}, {"noise": 210_000}, {"noise": 150_000, "padding": 4 << 20})
    for options in samples:
        path.write_bytes(packed_dwarf(**options))
        view, fields, again = run(exe, path, ["explain 1020", "fields 1020", "explain 1020"])
        assert view == again and "DWARF u32 channel(Pixel* pixel)" in view["scope"], (options, view)
        assert "color.green[5..10]" in view["scope"] and "color.green[5..10]" in text(fields), fields
        assert "color.blue[11..15]" in text(fields) and "pixel->color.red" not in text(view), (fields, view)
        assert "return pixel->color.green" in text(view) and "extract pixel->color.green" in text(fields), view
    for operands in ("c1e805 83e03e", "c1e806 83e03f", "c1e805 83e01f", "c1e805 80e03f"):
        code = packed_dwarf()
        code[0x222:0x228] = bytes.fromhex(operands)
        path.write_bytes(code)
        view, fields = run(exe, path, ["explain 1020", "fields 1020"])
        assert "pixel->color.green" not in text(view) and " extract " not in text(fields), (operands, view, fields)
    path.write_bytes(packed_dwarf(high=True))
    fields, = run(exe, path, ["fields 1020"])
    assert "pixel->color.alpha +0x2 read16" in text(fields) and "color.red" not in text(fields), fields
    for issue in ("overlap", "past", "interior", "duplicate", "incomplete"):
        path.write_bytes(packed_dwarf(noise=150_000, issue=issue))
        fields, = run(exe, path, ["fields 1020"])
        assert "color.green" not in str(fields), (issue, fields)

    # Distinct reads of one word may produce different values. Only
    # two uses of the very same register cancel in the XOR update.
    cases = (
        ("8937 c3", "color.green=first[5..10]", "second["),
        ("89f0 c1e005 8907 c3", "color.red=0, color.green=first[0..5]", "color.red=first"),
        ("8b07 31f0 83e01f 3307 8907 c3",
         "color.red=first[0..4]^load32@+1020[0..4]^load32@+1027[0..4]", "color.green="),
        ("8b07 31c6 83e61f 31c6 8937 c3", "values@+1029 {color.red=first[0..4]}", "^load"),
        ("83e61f c1e205 09d6 8937 c3", "color.green=second[0..5]", "color.green=first"),
        ("83e63f c1e205 09d6 8937 c3", "color.red=first[0..4]", "color.green="),
        ("89f0 88d4 8907 c3", "color.blue=second[3..7]", "color.green="),
        ("85d2 7402 31f6 8937 c3", "color.blue[11..15]", "values@"),
        ("800f1f c3", "color.red=31", "color.green="),
    )
    for body, want, reject in cases:
        path.write_bytes(packed_dwarf(store=body))
        fields, view, plain, again = run(exe, path, ["fields 1020", "explain 1020", "explain detail=full 1020", "fields 1020"])
        assert fields == again and "write" in text(fields), (body, fields, again)
        for observed in (text(fields), view["scope"], plain["scope"]):
            assert want in observed and reject not in observed, (body, observed)


def check_pdb(exe, path):
    local = path.with_suffix(".pdb")
    path.write_bytes(image(local))
    data = pdb()
    needle = record(0x1205, pack("<IBB", 0x75, 1, 1))
    assert data.count(needle) == 1
    for width, pos in ((1, 1), (1, 0), (2, 31), (0, 3)):
        local.write_bytes(data.replace(needle, record(0x1205, pack("<IBB", 0x75, width, pos))))
        fields, view = run(exe, path, ["fields 10b0", "explain 10b0"])
        assert ("verified[0], active[1]" in text(fields)) == (width == pos == 1), (width, pos, fields)
        assert "bill->verified" not in text(view) and "bill->active" not in text(view), view
    local.write_bytes(data)
    for body, valid in (("d0611c c3", True), ("88511c c3", False)):
        code = image(local)
        code[0x2b0:0x2b4] = bytes.fromhex(body)
        path.write_bytes(code)
        fields, view = run(exe, path, ["fields 10b0", "explain 10b0"])
        for observed in (text(fields), view["scope"]):
            assert ("verified=0" in observed) == valid and "active=" not in observed, (body, observed)
    # A pointer selected by CMOV remains conditional even with an
    # independently verified name for the incoming object.
    code = image(local)
    code[0x2a0:0x2a9] = bytes.fromhex("480f44c1 488b4010 c3")
    path.write_bytes(code)
    fields, view = run(exe, path, ["fields 10a0", "explain 10a0"])
    assert "bill+0x10" in text(fields) and "unknown" in text(fields), fields
    assert "bill->" not in text(view), view


def check_public(exe, path):
    local = path.with_suffix(".pdb")
    name = b"sample_export"
    path.write_bytes(image(local, name))
    for issue in (None, "flags", "duplicate", "index", "address", "size", "mismatch", "age", "invalid"):
        symbol = b"wrong_name" if issue == "mismatch" else name
        data = bytearray(pdb(public=publics(symbol, error=issue), age=5 if issue == "age" else 3))
        at = data.index(b"ld\0\0" + bytes(34) + b"\x05\0") + 38
        pack_into("<HI", data, at, 0xffff, 4 if issue == "invalid" else 0)
        local.write_bytes(data)
        view, = run(exe, path, ["explain 1140"])
        assert ("PDB public sample_export (no signature)" in view["scope"]) == (issue is None), (issue, view)


if __name__ == "__main__":
    exe = Path(sys.argv[1]).resolve()
    with tempfile.TemporaryDirectory() as folder:
        root = Path(folder)
        check_dwarf(exe, root/"large.so")
        check_pdb(exe, root/"sample.dll")
        check_public(exe, root/"sample.dll")
    print("[PASS] indexed DWARF, bit ranges, conditional field access and public-only CodeView")
