"""Bounded library previews, exact aliases and PDB display-only names."""
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

from test_native_query import program
from test_native_pdb import image, pdb, publics


def sample(names):
    # The same operation is instantiated for two element types. Group
    # repeated sites but keep each target address, including a GCC clone.
    code = bytearray.fromhex("48 83 ec 28")
    for i in range(21):
        code += bytes.fromhex("03 41") + bytes([i*4]) + bytes.fromhex("c1 c8 03")
    sites = []
    for target in (0x1010, 0x1020, 0x1010):
        site = len(code) + 0x1030
        code += b"\xe8" + struct.pack("<i", target-site-5)
        sites.append(site)
    code += bytes.fromhex("48 83 c4 28 c3")
    data, starts = program([b"\xc3", b"\x8b\x01\xc3", b"\x8b\x02\xc3", code])
    assert starts[-1] == 0x1030
    struct.pack_into("<II", data, 0x8c, len(data), 2)
    offset = 4
    for name, target in zip(names, starts[1:3], strict=True):
        data += struct.pack("<IIIhHBB", 0, offset, target-0x1000, 1, 0x20, 2, 0)
        offset += len(name) + 1
    data += struct.pack("<I", offset) + b"".join(name + b"\0" for name in names)
    return data, sites


def query(exe, path, *commands, compact=True, project=None):
    mode = "--session" if compact else "--session=full"
    args = [exe, path, "--json=v1", mode, "--gpu=off", "--source-map"]
    if project is not None:
        args.append("--project=" + str(project))
    data = subprocess.check_output(args, input=("\n".join(commands)+"\n").encode(), timeout=20)
    answers = list(map(json.loads, data.splitlines()))
    assert len(answers) == len(commands) and all("error" not in z for z in answers), answers
    return answers


def body(answer):
    return "\n".join(row["text"] for row in answer.get("lines", []))


def names():
    return [b"_ZNSt8_Rb_treeI" + kind + b"St4pairIKiiESt10_Select1stIS2_ESt4lessIiESaIS2_EE8_M_eraseEPSt13_Rb_tree_nodeIS2_E.isra.3"
            for kind in (b"i", b"j")]


def published(path, name, error=None):
    data = image(path.with_suffix(".pdb"))
    data[0x200:0x206] = bytes.fromhex("e8 3b010000 c3")
    path.write_bytes(data)
    path.with_suffix(".pdb").write_bytes(pdb(public=publics(name, error)))

def exported_thunk(issue=None):
    stubs = bytearray()
    targets = (0x1020, 0x1011 if issue == "interior" else 0x1010, 0x1030)
    for k, target in enumerate(targets):
        stubs += b"\xe9"+struct.pack("<i", target-0x1005-k*5)
    if issue == "isolated":
        stubs[:5] = b"\xcc"*5
    thunk_body = bytes.fromhex("48 83 ec 28 e8 07000000 48 83 c4 28 c3")
    data, _ = program([stubs, thunk_body, b"\xc3", b"\xc3"])
    sh = 0x98 + 240 + 40
    length, rva, _, raw = struct.unpack_from("<IIII", data, sh + 8)
    if issue != "framed":
        struct.pack_into("<II", data, 0x98+136, rva+12, length-12)
    if issue == "writable":
        struct.pack_into("<I", data, sh-4, 0xe0000020)
    addr = rva + length
    directory = bytes(16) + struct.pack("<IIIIII", 1, 1, 1, addr+40, addr+44, addr+48)
    directory += struct.pack("<IIH", 0x1005, addr+50, 0) + b"process_item\0"
    data.extend(directory)
    struct.pack_into("<II", data, 0x98+112, addr, len(directory))
    struct.pack_into("<III", data, sh+8, len(data)-raw, rva, len(data)-raw)
    return data


def run(exe, root):
    path = root / "library.exe"
    data, sites = sample(names())
    path.write_bytes(data)
    ask = "explain 0x1030"
    page, following, ten, other, again, raw = query(
        exe, path, ask, "next", ask+" 10", ask+" 12 10", ask, "asm @1 1")
    assert page["outline_rows"] == 2 and page["next_skip"] == 10, page
    assert raw["lines"][0]["rva"] == sites[0], raw
    heads = page["lines"][:2]
    assert all("std::_Rb_tree<...>::_M_erase.isra.3" in row["text"] for row in heads), heads
    assert heads[0]["src"] == [sites[::2]] and heads[1]["src"] == [[sites[1]]], heads
    assert "+0x1010 x2" in heads[0]["text"] and "+0x1020" in heads[1]["text"], heads
    assert page["lines"][2:] == ten["lines"] and following["lines"] == other["lines"], page
    assert page["lines"] == again["lines"]
    brief, full = query(exe, path, "calls 0x1030", "explain detail=full 0x1030 4096")
    literal, = query(exe, path, "calls 0x1030", compact=False)
    for key in names():
        assert key.decode() in body(literal) and key.decode() in body(full), (literal, full)
        assert key.decode() not in body(brief), brief
    assert len(body(brief)) < len(body(literal)), brief

    # Project text and unrecognised clone suffixes are never evidence.
    incompatible = [s+b".other" for s in names()]
    path.write_bytes(sample(incompatible)[0])
    page, calls = query(exe, path, ask, "calls 0x1030")
    assert "outline_rows" not in page and incompatible[0].decode() in body(calls), (page, calls)
    project = root / "example.dfa"
    custom = "_ZNSt6vectorIiSaIiEE9push_backERKi"
    project.write_text("1010 "+custom+"\n", encoding="ascii")
    page, calls = query(exe, path, ask, "calls 0x1030", project=project)
    assert "outline_rows" not in page and custom in body(calls), (page, calls)

    # The import's exact dynamic symbol can exceed both normal display
    # cutoffs. Elision happens only after parsing the entire function.
    from test_native_query import image as pe_image
    for broken in (False, True):
        data = pe_image()
        data[0x200:0x206] = bytes.fromhex("e8 3b000000 c3")
        data[0x240:0x246] = b"\xff\x25"+struct.pack("<i", 0x2080-0x1046)
        struct.pack_into("<I", data, 0x98+240+40+8, 0x200)
        struct.pack_into("<II", data, 0x98+120, 0x2020, 40)
        struct.pack_into("<IIIII", data, 0x420, 0x2070, 0, 0, 0x2050, 0x2080)
        data[0x450:0x45a] = b"rates.dll\0"
        for pos in (0x470, 0x480):
            struct.pack_into("<Q", data, pos, 0x2090)
        name = b"_ZNSt6vectorIiSaIiEE9push_backE"+b"i"*262+(b"!" if broken else b"")+b"\0"
        data[0x492:0x492+len(name)] = name
        path.write_bytes(data)
        calls, explain = query(exe, path, "calls entry", "explain entry")
        for info in (calls, explain):
            assert ("rates.dll!std::vector<...>::push_back" in body(info)) != broken, info

    path = root / "symbols.exe"
    symbol = b"?walk@?$_Tree_val@U?$_Tree_simple_types@U?$pair@$$CBHH@std@@@std@@@std@@QEAAXXZ"
    expected = "std::_Tree_val<...>::walk"
    for error in (None, "flags", "index", "address", "duplicate", "size"):
        published(path, symbol, error)
        calls, explain, calls2 = query(exe, path, "calls 0x1000", "explain 0x1000", "calls 0x1000")
        explain2, = query(exe, path, "explain 0x1000")
        assert calls["lines"] == calls2["lines"] and explain["lines"] == explain2["lines"]
        assert (expected in body(calls)) == (error is None), (error, calls)
        assert "+0x1140" in body(calls), calls
    for bad in (symbol[:-1], symbol.replace(b"$pair", b"$bad!"), b"?x@?$_Tree@1@@QEAAXXZ"):
        published(path, bad)
        assert body(query(exe, path, "calls 0x1000")[0]) == "+0x1140"

    path = root / "linked.exe"
    path.write_bytes(exported_thunk())
    a, b, direct, physical, detail, impl = query(
        exe, path, "calls process_item", "calls 0x1010", "calls direct:process_item",
        "explain 0x1005", "explain detail=full process_item", "explain detail=full 0x1010")
    assert a["lines"] == b["lines"] and a["lines"][0]["rva"] == 0x1014, a
    assert "function +0x1010" in a["scope"] and "function +0x1010" in detail["scope"], (a, detail)
    assert detail["lines"] == impl["lines"], (detail, impl)
    assert not direct["lines"] and "jmp" in body(physical), (direct, physical)
    for issue in ("interior", "isolated", "framed", "writable"):
        path.write_bytes(exported_thunk(issue))
        calls, = query(exe, path, "calls 0x1005")
        assert "function +0x1010" not in calls.get("scope", ""), (issue, calls)
        # Reject substituting the thunk body. The physical jump itself
        # is a tail only when its destination is an independent entry.
        expected = [] if issue == "interior" else (
            [{"rva": 0x1000, "text": "tail +0x1020"}] if issue == "framed" else
            [{"rva": 0x1005, "text": "tail +0x1010"}])
        assert calls["lines"] == expected, (issue, calls)
        if issue == "interior":
            assert "unresolved external jump" in calls["scope"], calls
        assert not query(exe, path, "calls direct:0x1005")[0]["lines"]


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        run(sys.argv[1], Path(tmp))
