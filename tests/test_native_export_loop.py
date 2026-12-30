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
    raw = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"],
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


def translated(change="", width=32, store=True):
    # There are two independent offsets at the split. The final compare
    # tests one instead of zero. Neither tail has a private copy per arm.
    code = bytearray.fromhex("31 c0")
    fix = []
    labels = {}

    def edge(op, target):
        code.extend((op, 0))
        fix.append((len(code), target))
    if change == "extra":
        code.extend(bytes.fromhex("85 d2"))
        edge(0x74, "use")
    prefix = b"\x48" if width == 64 else b""
    cmp_op = 0x80 if width == 8 else 0x83

    def compare(n):
        code.extend(prefix + bytes((cmp_op, 0xf9, n)))

    def subtract(n, dest):
        if change == "narrow" and n == 4:
            code.extend((0x80, 0xe9, n))
        else:
            code.extend(prefix + bytes((cmp_op, 0xe9, n)))
        edge(0x74, dest)

    compare(3)
    edge(0x77, "high")
    edge(0x74, 3)
    compare(0)
    edge(0x74, 0)
    subtract(1, 1)
    subtract(1, 2)
    edge(0xeb, "end")
    labels["high"] = len(code)
    if change == "carry":
        code.extend(bytes.fromhex("11 d0"))
    subtract(4, 4)
    subtract(2, 6)
    compare(1)
    edge(0x75, "end")
    for k in (7, 6, 0, 3, 4, 1, 2):
        labels[k] = len(code)
        # An address can consume the old selector even if the result
        # register is dead. Keep an actual partial write observable too.
        if change == "address" and k == 4:
            code.extend(bytes.fromhex("44 8b 51 14"))
        else:
            code.extend((0x45, 0x8b, 0x50, 4*(k+1)))
        edge(0xeb, "use" if k%2 == 0 else "other")
    labels["use"] = len(code)
    code.extend(bytes.fromhex("44 01 d0"))
    edge(0xeb, "end")
    labels["other"] = len(code)
    code.extend(bytes.fromhex("44 31 d0"))
    labels["end"] = len(code)
    if change == "result":
        code.extend(bytes.fromhex("01 c8"))
    elif change == "upper":
        code.extend(bytes.fromhex("b1 11 48 01 c8"))
    elif change == "temp":
        code.extend(bytes.fromhex("44 29 d0"))
    if store:
        code.extend(bytes.fromhex("41 89 40 28"))
    code.append(0xc3)
    for pos, label in fix:
        struct.pack_into("b", code, pos-1, labels[label]-pos)
    return code


def wrapped_chain(guard=0x77):
    # CL is reduced modulo 256. The bound compares the displaced
    # selector. In input order the accepted interval spans 250..255,0..2.
    code = bytearray.fromhex("31 c0")
    edges = []

    def jump(op, target):
        code.extend((op, 0))
        edges.append((len(code), target))

    code.extend(bytes.fromhex("80 e9 fa"))
    jump(0x74, 250)
    code.extend(bytes.fromhex("80 f9 08"))
    jump(guard, "end")
    for delta, target in (("80 e9 02", 252), ("80 e9 03", 255),
                          ("fe c9", 0), ("80 c1 fe", 2)):
        code.extend(bytes.fromhex(delta))
        jump(0x74, target)
    jump(0xeb, "end")
    labels = {}
    for key in (252, 0, 250, 2, 255):
        labels[key] = len(code)
        code.extend((0x83, 0xc0, 1 + (key % 16)))
        jump(0xeb, "end")
    labels["end"] = len(code)
    code.extend(bytes.fromhex("41 89 00 c3"))
    for pos, label in edges:
        struct.pack_into("b", code, pos-1, labels[label]-pos)
    return code


def verify_translated(exe, path):
    for guard in (0x77, 0x7f):
        path.write_bytes(exported(wrapped_chain(guard)))
        out = body(session(exe, path, "explain walk 128")[0])
        assert "switch (cl)" in out, out
        assert [s.strip() for s in out.splitlines() if "=>" in s] == [
            f"{k} =>" for k in (0, 2, 250, 252, 255)], out

    keys = (0, 1, 2, 3, 4, 6, 7)
    for width, reg in ((8, "cl"), (32, "ecx"), (64, "rcx")):
        expected = [f"{k} => eax{'+^'[k % 2]}=[r8+{4*(k+1)}]" for k in keys]
        for store in (True, False):
            path.write_bytes(exported(translated(width=width, store=store)))
            full, raw, original, again, *pages = session(
                exe, path, "explain walk 128", "asm func:walk 128", "explain detail=full walk 128",
                "explain walk 128", *("explain walk 4 "+str(n) for n in range(0, 16, 4)))
            text = body(full)
            assert "switch ("+reg+") {" in text and "goto " not in text, full
            assert [s.strip() for s in text.splitlines() if "=>" in s] == expected, text
            assert full == again and body(raw).count("sub ") == 4, raw
            assert "switch (" not in body(original)
            assert text.splitlines() == [line for page in pages for line in body(page).splitlines()]

    for change in ("extra", "result", "upper", "carry", "address", "narrow"):
        path.write_bytes(exported(translated(change)))
        out = body(session(exe, path, "explain walk 128")[0])
        assert "switch (" not in out, (change, out)
    path.write_bytes(exported(translated("temp")))
    out = body(session(exe, path, "explain walk 128")[0])
    assert "switch (ecx)" in out and out.count("r10d=[") == len(keys) and "eax-=r10d" in out, out


def verify_leaf(exe, path):
    path.write_bytes(exported(leaf()))
    brief, table, fields, xref, full, again = session(
        exe, path, "explain walk 80", "explain 1032[*]", "fields walk", "xref 1010",
        "asm func:walk 80", "explain walk 80")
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

    for mode in (("--explain=walk",), ("--explain=walk", "--detail=full"), ("--asm=func:walk,walk",)):
        text = plain(*mode, "--native-limit=80")
        assert "pseudo-C" not in text and "assembly" not in text and "inferred extent" not in text, text
        assert "continue --native-skip=2" in plain(*mode, "--native-limit=2")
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
        assert "partial:" in plain("--asm=func:walk", "--native-limit=80")
    for data in (exported(leaf(), other=0x1023), exported(leaf(), writable=True)):
        path.write_bytes(data)
        brief, table = session(exe, path, "explain walk 80", "explain 1032[*]")
        assert "switch (" not in body(brief) and "error" in table, (brief, table)


def verify_comparisons(exe, path):
    for width, reg in ((8, "cl"), (32, "ecx")):
        path.write_bytes(exported(comparisons(width=width)))
        brief, original, raw, again, *pages = session(
            exe, path, "explain walk 80", "explain detail=full walk 80", "asm func:walk 80",
            "explain walk 80", *("explain walk 5 "+str(n) for n in range(0, 20, 5)))
        assert brief == again
        lines = body(brief).splitlines()
        assert "switch ("+reg+") {" in lines and "goto " not in body(brief), brief
        assert lines == [line for page in pages for line in body(page).splitlines()]
        arms = [line.strip() for line in lines[2:-2]]
        assert arms == [part for i in range(6) for part in (f"{i} =>", f"eax+={10+i}")], arms
        assert "switch (" not in body(original) and "if (" in body(original)
        assert body(raw).count("cmp ") == 7
        # Starting with the detailed or compact view must select the same
        # tree and preserve every alternative on a cache hit.
        prior, view, repeat = session(exe, path, "explain detail=full walk 80", "explain walk 80", "explain detail=full walk 80")
        assert prior == repeat == original and view == brief, (prior, original, view)
        assert all(f"eax += {value};" in body(prior) for value in range(10, 16)), prior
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
        verify_translated(binary, target)
