"""Exported Win64 leaf dispatches with and without a physical table."""
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

from test_native_query import image


def exported(code, other=None, writable=False):
    data = image()
    data[0x200:0x300] = b"\xcc"*256
    data[0x200:0x200+len(code)] = code
    struct.pack_into("<I", data, 0x98+16, 0)
    if writable:
        struct.pack_into("<I", data, 0x98+240+36, 0xe0000020)
    struct.pack_into("<II", data, 0x98+112, 0x2000, 0x80)
    data[0x400:0x480] = bytes(128)
    struct.pack_into("<IIIIII", data, 0x410, 1, 1+int(bool(other)), 1, 0x2040, 0x2048, 0x2050)
    struct.pack_into("<III", data, 0x440, 0x1000, other or 0, 0x2058)
    data[0x458:0x45d] = b"walk\0"
    return data


def leaf():
    # The base is set before a jump to the test. Both cases are
    # physically before the indexed load and advance to another object.
    code = bytearray.fromhex(
        "31 c0 48 85 c9 74 2d 4c 8d 05 32 00 00 00 eb 13 "
        "03 41 04 eb 05 33 41 08 eb 00 48 8b 49 18 48 85 c9 74 11 "
        "8b 11 48 83 fa 01 77 ef 49 63 14 90 4c 01 c2 ff e2 c3")
    return code.ljust(64, b"\xcc") + struct.pack("<ii", -48, -43)


def session(exe, path, *queries):
    raw = subprocess.check_output([exe, path, "--session", "--gpu=off"],
                                  input=("\n".join(queries)+"\n").encode(), timeout=30)
    return list(map(json.loads, raw.splitlines()))


def body(row):
    return "\n".join(r["text"] for r in row["lines"])


def comparisons(keys=(5, 4, 3, 2, 1, 0), width=32, memory=False, alternate=False, reassign=False):
    # Order the arms differently from the comparisons. A guard with
    # the same default may precede, follow or separate equality tests.
    code = bytearray.fromhex("31 c0")
    fix = []
    def edge(op, target):
        code.extend((op, 0))
        fix.append((len(code), target))
    if alternate:
        code.extend(b"\x85\xd2")
        edge(0x74, "inside")
    labels = {}
    for i, key in enumerate(keys):
        if i == 2:
            labels["inside"] = len(code)
            if reassign:
                code.extend(bytes.fromhex("89 d1"))
        def compare():
            if memory:
                code.extend((0x83, 0x39, key))
            elif width == 8:
                code.extend((0x80, 0xf9, key))
            else:
                code.extend((0x83, 0xf9, key))
        compare()
        edge(0x74, key)
        if i == 0:
            compare()
            edge(0x77, "default")
    edge(0xeb, "default")
    for key in sorted(keys):
        labels[key] = len(code)
        code.extend((0x83, 0xc0, 10+key))
        edge(0xeb, "default")
    labels["default"] = len(code)
    code.append(0xc3)
    for pos, label in fix:
        struct.pack_into("b", code, pos-1, labels[label]-pos)
    return code


def verify_leaf(exe, path):
    path.write_bytes(exported(leaf()))
    brief, table, fields, xref, full, again = session(
        exe, path, "explain walk 80", "explain 1032[*]", "fields walk", "xref 1010",
        "function-asm walk 80", "explain walk 80")
    assert brief == again and "partial:" not in brief["scope"], brief
    assert "0:+0x1010, 1:+0x1015, default:+0x101a" in body(brief), brief
    assert table["scope"] == "switch; 2 slots", table
    assert [(r["text"], r["rva"]) for r in table["lines"]] == [("[0]", 0x1010), ("[1]", 0x1015)]
    assert body(fields).splitlines() == [
        "arg1+0x4 read32 (first pass)", "arg1+0x8 read32 (first pass)",
        "arg1+0x18 read64 (first pass)", "arg1+0x0 read32 (first pass)"]
    assert [(r["rva"], r["text"]) for r in xref["lines"]] == [(0x1032, "indirect-jump")]
    assert all(r["rva"] <= 0x1034 for r in full["lines"])
    assert full["scope"] == "assembly" and brief["scope"].startswith("pseudo-C")

    def plain(*args):
        return subprocess.check_output([exe, path, *args], timeout=30, text=True)

    for mode in ("--explain=walk", "--decompile=walk", "--function-asm=walk,walk"):
        text = plain(mode, "--native-limit=80")
        assert "pseudo-C" not in text and "assembly" not in text and "inferred extent" not in text, text
        assert "continue --native-skip=2" in plain(mode, "--native-limit=2")
    text = plain("--fields=walk")
    assert text.count("first pass") == 1 and text.count("arg1+") == 4 and "Win64 inputs" not in text
    assert "no calls" in plain("--calls=walk")

    # A provisional table cannot justify an object path through a case
    # that invalidates its base, calls an unknown helper or moves RSP.
    for op in ("41 89 d0", "ff d0 90", "50 59 90"):
        changed = leaf()
        changed[0x15:0x18] = bytes.fromhex(op)
        path.write_bytes(exported(changed))
        table, fields = session(exe, path, "explain 1032[*]", "fields walk")
        assert "possible" in table["scope"] and "first pass" not in body(fields), (table, fields)
        assert "partial:" in plain("--function-asm=walk", "--native-limit=80")
    for data in (exported(leaf(), other=0x1023), exported(leaf(), writable=True)):
        path.write_bytes(data)
        brief, table = session(exe, path, "explain walk 80", "explain 1032[*]")
        assert "switch (" not in body(brief) and "error" in table, (brief, table)


def verify_comparisons(exe, path):
    for width, reg in ((8, "cl"), (32, "ecx")):
        path.write_bytes(exported(comparisons(width=width)))
        brief, original, raw, again, *pages = session(
            exe, path, "explain walk 80", "decompile walk 80", "function-asm walk 80",
            "explain walk 80", *("explain walk 5 "+str(n) for n in range(0, 20, 5)))
        assert brief == again
        lines = body(brief).splitlines()
        assert "switch ("+reg+") {" in lines and "goto " not in body(brief), brief
        assert lines == [line for page in pages for line in body(page).splitlines()]
        arms = [line.strip() for line in lines[2:-2]]
        assert arms == [part for i in range(6) for part in (f"{i} =>", f"eax+={10+i}")], arms
        assert "switch (" not in body(original) and "if (" in body(original)
        assert body(raw).count("cmp ") == 7
        # The first conditional is a real code edge. A presentation
        # change must not add indirect edges or switch slots to the index.
        target = next(row["rva"] for row in raw["lines"] if row["text"].startswith("add eax,"))
        refs, table = session(exe, path, f"xref {target:x}", "explain 1002[*]")
        assert refs["lines"] and "indirect-jump" not in body(refs) and "error" in table

    keys = (23, 15, 8, 7, 5, 3)
    path.write_bytes(exported(comparisons(keys=keys)))
    rows = body(session(exe, path, "explain walk 80")[0]).splitlines()
    assert [s.strip() for s in rows[2:-2]] == [
        part for k in sorted(keys) for part in (f"{k} =>", f"eax+={10+k}")], rows

    for opt, marker in ((dict(memory=True), "mem32[rcx]"), (dict(alternate=True), "edx"),
                        (dict(reassign=True), "ecx=edx")):
        path.write_bytes(exported(comparisons(**opt)))
        out = body(session(exe, path, "explain walk 80")[0])
        assert marker in out and "5 =>" not in out, out
        if opt.get("memory"):
            assert out.count(marker) == 7 and "switch (" not in out, out


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as temp:
        os.environ["DFA_CACHE"] = temp
        target = Path(temp)/"walk.dll"
        binary = Path(sys.argv[1]).resolve()
        verify_leaf(binary, target)
        verify_comparisons(binary, target)
