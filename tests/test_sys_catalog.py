"""Addressable, paginated discovery without preexisting analysis state."""
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

from test_native_elf import image as elf
from test_native_export_loop import exported, leaf
from test_native_switch_closure import fixture
from test_sys_switch import buckets, paired_extensions, twin


def run(exe, path, data, *queries):
    path.write_bytes(data)
    raw = subprocess.check_output([exe, path, "--session=full", "--gpu=off", "--json=v2"],
                                  input=("\n".join(queries)+"\n").encode(), timeout=20,
                                  env=dict(os.environ, DFA_CACHE=str(path.parent / "cache")))
    answers = list(map(json.loads, raw.splitlines()))
    assert len(answers) == len(queries) and not any("error" in a for a in answers), answers
    return answers


def sites(answer):
    return [line["at"] for line in answer["lines"]]


def check(exe, root):
    path = root / "catalog.bin"
    image = exported(leaf(), 0x1070)
    image[0x270] = 0xc3
    functions, other, exports, focus, body, switches, via = run(
        exe, path, image, "functions * 1", "next", "exports", "symbols WalK", "asm @sym:5 1",
        "switches", "switches walk")
    assert sites(functions) == ["0x1000"] and functions["limited"], functions
    assert sites(other) == ["0x1070"] and not other["limited"], other
    assert sites(exports) == ["0x1000", "0x1070"] and exports["lines"][1]["text"] == "#2", exports
    assert sites(focus) == sites(body) == ["0x1000"], (focus, body)
    assert len(sites(switches)) == 1 and sites(switches) == sites(via), (switches, via)
    assert "switch" in via["lines"][0]["text"], via

    # A switch can be followed by an independent table of tail calls.
    # Slot order, aliases and sparse masks survive deduplication of edges.
    for head, indices in (("83 f9 02 77 1b 89 c8", [0, 1, 2]),
                          ("89 c8 83 e0 05 90 90", [0, 1, 4, 5])):
        data = fixture()
        code = bytes.fromhex(head + " 48 8d 15 f2 0f 00 00 ff 24 c2")
        data[0x200:0x200+len(code)] = code
        data[0x220] = 0xc3
        base = struct.unpack_from("<Q", data, 0x98+24)[0]
        targets = [0x1080, 0x10a0, 0x1080, 0x1090, 0x1090, 0x1080]
        for dest in targets:
            data[dest-0xe00] = 0xc3
        struct.pack_into("<6Q", data, 0x400, *(base+t for t in targets))
        listing, page, again = run(exe, path, data, "switches 0x1000",
                                   "explain 0x100e[*] 12", "switches 0x1000")
        assert sites(listing) == ["0x100e"] and "known indices" in str(listing), listing
        assert [x["text"] for x in page["lines"]] == [f"[{i}]" for i in indices], page
        assert sites(page) == [hex(targets[i]) for i in indices], page
        assert sites(again) == sites(listing), again
        slots, picked, numeric, raw = run(exe, path, data, "explain 0x1000[*] 2 1",
                                           "explain @2 2", f"explain 0x100e[{indices[2]}] 2",
                                           "asm @sym:2 1")
        assert slots["first_handle"] == "@sym:1" and sites(slots) == sites(page)[1:3], slots
        assert picked["lines"] == numeric["lines"] and sites(raw) == sites(slots)[1:], picked
        struct.pack_into("<Q", data, 0x408, 0)
        missing, = run(exe, path, data, "switches 0x1000")
        assert not sites(missing), missing

    # A single dispatch is selected with its physical slot index. The
    # named row keeps its index after visiting a different result.
    slots, more, chosen, explicit, other = run(
        exe, path, buckets(29), "explain 0x1000[*] 2", "next", "explain @1 3",
        "explain 0x101b[2] 3", "explain detail=full @sym:1 3")
    assert sites(slots) == ["0x1028", "0x1030"] and sites(more)[0] == "0x1038", more
    assert chosen["lines"] == explicit["lines"] and sites(chosen) == ["0x1038"], chosen
    assert sites(other) == ["0x1028"], other

    # Address setup for one of two dispatches can start at the entry
    # itself. A page of sites must still make both dispatches available.
    for data, first, second in (twin(32, ""), twin(64, ""), paired_extensions("")[:3]):
        head, rest, case, arm, plain, old, check_first = run(
            exe, path, data, "explain 0x1000[*] 1", "next", "explain @1 3",
            "explain @sym:5 1", f"explain {second:#x}[2] 1", "explain @sym:1 3",
            f"explain {first:#x}[*] 3")
        assert sites(head) == [hex(first)] and sites(rest) == [hex(second)], (head, rest)
        assert head["limited"] and not rest["limited"], (head, rest)
        assert case["first_handle"] == "@sym:3", case
        assert arm["lines"] == plain["lines"], (arm, plain)
        assert old["lines"] == check_first["lines"], (old, check_first)

    # The same name may be present in both symbol tables. A static
    # definition is not exported just because the name is in .symtab.
    data = elf()
    # Put the dynamic definitions in a mapped section.
    struct.pack_into("<H", data, 56, 4)
    struct.pack_into("<IIQQQQQQ", data, 64+3*56, 1, 4, 0x500, 0x403000, 0x403000, 0x100, 0x100, 0x100)
    struct.pack_into("<QQ", data, 0x800+8, 2, 0x403000)
    names, exported_names, funcs, alias = run(exe, path, data, "symbols", "exports", "functions", "symbols ReFuNd")
    assert sites(exported_names) == ["0x1000", "0x1020"], exported_names
    assert sites(names) == ["0x1000", "0x1020", "0x1030", "0x1040", "0x2000"], names
    assert sites(funcs) == sites(names)[:4] and sites(alias) == ["0x1030"], (funcs, alias)
    for at, value in ((0x51c, 2), (0x51d, 2)):  # local binding, hidden visibility
        damaged = data.copy()
        damaged[at] = value
        public, private = run(exe, path, damaged, "exports", "functions invoice")
        assert sites(public) == ["0x1020"] and sites(private) == ["0x1000"], (public, private)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(sys.argv[1], Path(tmp))
