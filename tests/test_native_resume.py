"""Independent dispatchers, returning state writes, and false witnesses."""
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

from test_native_switch_closure import emit, fixture


def inspect(exe, root, data, *queries, compact=False):
    path = root / "dispatch.exe"
    path.write_bytes(data)
    raw = subprocess.check_output(
        [exe, path, "--session-compact" if compact else "--session", "--gpu=off"],
        input=("\n".join(queries) + "\n").encode(),
        env=dict(os.environ, DFA_CACHE=str(root / "cache")), timeout=15)
    answers = list(map(json.loads, raw.splitlines()))
    assert len(answers) == len(queries), (queries, answers)
    return answers


def neighbor(guard=False, adjacent=True):
    data = fixture()
    struct.pack_into("<II", data, 0x98 + 136, 0x20e0, 24)
    struct.pack_into("<III", data, 0x4ec, 0x1080, 0x10c0, 0)

    def header(at, table, rows, compare="", branch="ff e0"):
        prefix = bytes.fromhex("0f b6 41 04 " + compare + " 48 8d 15")
        delta = table - (0x1000 + at + len(prefix) + 4)
        emit(data, at, prefix.hex() + struct.pack("<i", delta).hex() + " 48 63 04 82 48 01 d0 " + branch)
        for i, target in enumerate(rows):
            struct.pack_into("<i", data, table - 0x1c00 + 4*i, target - table)
            emit(data, target - 0x1000, "c3")

    header(0, 0x2000, ((0x1019 if guard else 0x1014), 0x1020, 0x1028, 0x1030,
                       0x1038, 0x1040, 0x1048, 0x1050), "83 f8 08 77 76" if guard else "")
    header(0x80, 0x2020, (0x1094, 0x10a8, 0x10b0), branch="ff e0" if adjacent else "c3 90")
    # The same physical word at 0x2020 decodes into the wrong function
    # from the first base, and can even coincide with a real instruction.
    emit(data, 0x74, "c3")
    emit(data, 0xd0, "48 83 ec 28 e8 27 ff ff ff 48 83 c4 28 c3")
    return data


def resume(write="c6 46 04 03", scheduled="", prefix="56 48 83 ec 20 48 89 ce", source="0f b6 41 04"):
    data = fixture()
    head = bytes.fromhex(prefix + " " + source + " 48 8d 0d")
    code = head + struct.pack("<i", 0x1000 - len(head) - 4)
    code += bytes.fromhex("48 63 04 81 48 01 c8 " + scheduled + " ff e0")
    emit(data, 0, code.hex())
    init = len(code)
    # Only the initialization before arm 3 distinguishes the two entries.
    emit(data, init, "8b 06 89 46 08 8b 4e 08")
    call = init + 8
    emit(data, call, "e8" + struct.pack("<i", 0xd0 - call - 5).hex() + " " + write + " 48 83 c4 20 5e c3")
    emit(data, 0x58, "0f 0b")
    emit(data, 0x60, "0f 0b")
    emit(data, 0xd0, "8d 41 07 c3")
    for i, offset in enumerate((init, 0x58, 0x60, init + 5)):
        struct.pack_into("<i", data, 0x400 + 4*i, offset - 0x1000)
    return data, 0x1000 + init - 2, 0x1000 + call


def check_tables(exe, root):
    for guard, adjacent, size in ((False, True, 8), (False, False, 9), (True, True, 9)):
        site = 0x1017 if guard else 0x1012
        main, caller, other, raw = inspect(exe, root, neighbor(guard, adjacent),
            f"explain {site:x}[*] 16", "explain 10d4[*] 16", "explain 1092[*] 16",
            f"explain {site:x}[8] 1")
        assert len(main["lines"]) == size, main
        assert bool(raw.get("lines")) == (size == 9), raw
        if not guard:
            assert [l["rva"] for l in main["lines"]] == [l["rva"] for l in caller["lines"]], caller
        if adjacent:
            assert [l["rva"] for l in other["lines"]] == [0x1094, 0x10a8, 0x10b0], other
        if size == 9:
            assert main["lines"][-1]["rva"] == 0x1074, main


def check_roots(exe, root):
    def check(accept, write="c6 46 04 03", *, scheduled="", source="0f b6 41 04", change=None):
        data, jump, call = resume(write, scheduled, source=source)
        if change:
            change(data, jump, call)
        xref, calls, edge = inspect(exe, root, data,
            "xref call:10d0 32", "calls entry 32", f"xref {jump+7:x} 8")
        for result in (xref, calls):
            assert [l["rva"] for l in result.get("lines", [])] == ([call] if accept else []), (
                write, scheduled, source, result)
        # Evidence for decoding a block is not proof of an edge.
        assert not edge["lines"], edge

    for code in ("c6 46 04 03", "c7 46 03 00 03 00 00",  # exact and containing stores
                 "48 8d 56 01 c6 42 03 03",  # rebased object alias
                 "31 c9 85 c9 75 04 c6 46 04 03",  # always falls through
                 "0f 98 c1 00 c9 fe c1 88 4e 04",  # SETS, double, increment
                 "c1 e8 1f 00 c0 fe c0 88 46 04"):  # sign extraction, 1 or 3
        check(True, code)
    check(True, "c7 46 04 03 00 00 00", source="8b 41 04")
    for code in ("c6 46 05 03", "c6 46 04 02",            # different field or index
                 "c6 46 04 03 c6 46 04 01",             # overwritten before return
                 "c6 46 04 03 e8 9e 00 00 00",          # call may clobber
                 "c6 46 04 03 89 56 03",                # overlapping unknown write
                 "c6 46 04 03 89 57 03",                # unknown alias
                 "c6 41 04 03", "48 89 d6 c6 46 04 03", # volatile/clobbered object
                 "8d 56 01 c6 42 03 03",                # 32-bit LEA loses pointer
                 "31 c9 85 c9 74 04 c6 46 04 03",       # unreachable
                 "c6 46 04 03 0f 0b"):                  # no normal return
        check(False, code)
    check(False, source="8b 41 04")  # byte write does not establish a dword
    for pair in ("6a 01 5f", "68 01 00 00 00 41 58"):
        check(True, scheduled=pair)
    for pair in ("6a 01 58", "6a 01 5e", "6a 01 5c", "50 5f", "58", "66 6a 01 5f"):
        check(False, scheduled=pair)

    # An instruction-interior address is not made valid by an index write.
    def interior(data, jump, call):
        struct.pack_into("<i", data, 0x40c, jump + 8 - 0x2000)
    check(False, change=interior)

    # A comparison with the entry value still holds after a disjoint
    # object write. The call in state 1 is not part of the proof path.
    for condition in ("74", "75"):
        data, jump, call = resume("80 7e 04 00 " + condition + " 04 c6 46 04 03")
        emit(data, call - 0x1000, "90 " * 5)
        emit(data, 0x58, "e8 73 00 00 00 c3")
        refs, = inspect(exe, root, data, "xref call:10d0")
        assert [l["rva"] for l in refs["lines"]] == ([0x1058] if condition == "75" else []), refs


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exe = Path(sys.argv[1]).resolve()
        root = Path(directory)
        check_tables(exe, root)
        check_roots(exe, root)
