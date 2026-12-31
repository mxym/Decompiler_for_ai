"""Revisit all physical tables only after the global graph has settled."""
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

from test_native_switch_closure import emit, fixture


ARMS = (0x1040, 0x1048, 0x1050, 0x1058)


def sibling_pair(first="89 c8 83 e0 03", second="89 f8 83 e0 03", targets=ARMS,
                 *, unwind=1, span=128, unknown=False):
    data = fixture()
    table = 0x2000
    raw = 0x400
    if span > 512:
        # Enlarge the code section and move the two tables and unwind data.
        table, raw = 0x6000, 0x4400
        data[0x400:0x400] = bytes(0x4000)
        struct.pack_into("<I", data, 0x98+56, 0x7000)
        sh = 0x98+240
        struct.pack_into("<III", data, sh+8, 0x4200, 0x1000, 0x4200)
        struct.pack_into("<III", data, sh+40+12, table, 0x200, raw)
    struct.pack_into("<II", data, 0x98+136, table+0xe0, 12)
    struct.pack_into("<III", data, raw+0xe0, 0x1000, 0x1000+span, table+0xd0)
    struct.pack_into("<I", data, raw+0xd0, unwind)
    for n, dest in enumerate(ARMS):
        emit(data, dest-0x1000, f"b8 {n:02x} 00 00 00 c3")

    def jump(offset, delta, arms):
        relative = table + delta - (0x1000 + offset + 7)
        emit(data, offset, "48 8d 15 " + struct.pack("<i", relative).hex() +
             " 48 63 04 82 48 01 d0 ff e0")
        struct.pack_into("<iiii", data, raw+delta, *(t - table - delta for t in arms))

    emit(data, 0, "85 d2 74 5c " + first)
    after = 4 + len(bytes.fromhex(first))
    emit(data, after, f"eb {0x18-2-after:02x}")
    jump(0x18, 0, ARMS)
    emit(data, 0x60, second)
    if not unknown:
        jump(0x60+len(bytes.fromhex(second)), 0x20, targets)
    return data


def run(exe, root):
    def check(data, unresolved, sites=(0x1026, 0x1073), calls=0):
        path = root / "pair.exe"
        path.write_bytes(data)
        env = dict(os.environ, DFA_CACHE=str(root / "cache"))
        queries = ["xref 0x1040 64", "xref 0x1040 1", "xref 0x1040 1 1", "xref 0x1040 64"]
        raw = subprocess.check_output([exe, path, "--session", "--json"],
                                      input=("\n".join(queries)+"\n").encode(), env=env, timeout=30)
        full, a, b, again = map(json.loads, raw.splitlines())
        expected = ([f"unresolved calls={calls}"] if calls else []) + (
                    [f"unresolved jumps={unresolved}"] if unresolved else [])
        for row in (full, a, b, again):
            assert row["coverage"]["unresolved"] == expected, (expected, row)
        assert a["lines"] + b["lines"] == full["lines"] == again["lines"], raw
        assert [(int(row["at"], 16), row["text"]) for row in full["lines"]] == [
            (ip, "indirect-jump") for ip in sites], full

    # Reordering, unrelated writes and multiple physical cases with a
    # common destination must preserve the set of published jump sites.
    check(sibling_pair(), 0)
    check(sibling_pair(first="89 c8 8d 7e 08 83 e0 03"), 0)
    check(sibling_pair(first="89 c8 c1 e8 03 83 e0 03"), 0)
    check(sibling_pair(second="89 f8 83 e0 03 90 90"), 0, (0x1026, 0x1075))
    check(sibling_pair(targets=(0x1040, 0x1048, 0x1040, 0x1058)), 0)
    check(sibling_pair(span=16384), 0)
    check(sibling_pair(span=16385), 1)
    check(sibling_pair(unwind=9), 1)  # EH entry
    check(sibling_pair(unwind=0), 1)  # unreadable unwind record

    # An unknown sibling can bypass the proof, even if the backward
    # register walk recovers exactly the expected four destination RVAs.
    check(sibling_pair(second="41 ff e2", unknown=True), 2, (0x1026,))
    check(sibling_pair(second="89 f8 83 e0 07"), 2, (0x1026,))
    check(sibling_pair(second="89 f8 83 e0 03 ff d6"), 2, (0x1026,), 1)
    for changed in ("89 c8 83 e0 03 b4 01", "89 c8 83 e0 03 83 c0 01"):
        check(sibling_pair(first=changed), 1, (0x1073,))
    for bypass in (0x101f, 0x1023, 0x1026):
        check(sibling_pair(targets=(0x1040, 0x1048, bypass, 0x1058)), 1)

    # Restart after the trap is safe only if the index is re-established.
    for opcode in ("cc", "0f 0b"):
        for after, pending in ((0x18, 1), (0x60, 0)):
            data = sibling_pair()
            at = after - len(bytes.fromhex(opcode))
            emit(data, at, opcode)
            emit(data, 0x40, f"eb {(at-0x42) & 255:02x}")
            check(data, pending)

    # A stack-written RET is a possible third dispatch. An arbitrary
    # return adjustment or an unbalanced RSP also defeats the proof.
    for code in (
        "50 c3", "48 89 04 24 c3", "48 83 ec 08 c3", "48 83 c4 08 c3", "c2 08 00",
        "48 89 e1 48 89 11 c3",      # address copied from RSP
        "48 8d 0c 24 40 88 31 c3",   # byte clobber through an alias
        "48 89 e5 48 89 55 00 c3",   # known frame alias
        "48 89 e7 48 ab c3",         # implicit STOS destination
        "48 89 e7 a4 c3",            # implicit MOVS destination
        "67 48 89 04 24 c3",         # ESP and an unknown upper half
        "48 89 44 24 f9 c3",         # touches the first byte
        "48 89 44 24 07 c3",         # touches the last byte
        "48 89 04 cc c3",            # unknown index
        "48 89 11 c3",               # unknown external alias
        "48 0f ab 44 24 08 c3",      # signed bit index can reach the return address
        "48 0f b3 4c 24 08 c3",      # the same issue for BTR
        "48 0f bb 44 24 f8 c3",      # positive index from below the return address
        "0f ae 64 24 80 c3",         # XSAVE has a variable-sized footprint
        "66 0f 38 f8 41 08 c3",      # MOVDIR64B destination is a register operand
        "50 8f 04 24 c3",            # POP memory computes the address after incrementing RSP
    ):
        data = sibling_pair()
        emit(data, 0x48, code)
        check(data, 1)
    # The other side of each byte boundary and a balanced stack pair.
    for code in ("48 89 44 24 f8 c3", "48 89 44 24 08 c3", "50 59 c3",
                 "48 0f ba 6c 24 08 3f c3"):  # immediate bit index stays within the word
        data = sibling_pair()
        emit(data, 0x48, code)
        check(data, 0)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        run(Path(sys.argv[1]).resolve(), Path(directory))
