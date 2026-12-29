"""Physical register projections used by branch and field queries."""
import sys
import tempfile
from pathlib import Path

from test_d_flow_ssa import fixture
from test_sys_core_dataflow import session, text, write_fixture


def check(exe, path):
    load = "8b448108" if path.suffix == ".dll" else "8b448708"
    choose = "31c0 ba05000000 4585c0 0f45c2 "
    cases = (
        (choose, (0, 5)),
        (choose + "6bc005", (0, 25)),
        (choose + "6bc005 83e01f", (0, 25)),
        ("31c0 b0ff 0401", (0,)),               # AL wraps independently
        ("b801120000 86e0", (0x112,)),         # AL and AH exchange
        ("b8ff000000 6698", (65535,)),         # CBW
        ("b807000000 ba09000000 87d0", (9,)),  # EAX, EDX exchange
        ("b8ffffffff 4899 4889d0", (0,)),      # EAX cleared bit 63 before CQO
        (choose + "410f45c0", None),           # unbounded other arm
        ("b807000000 8702", None),             # memory exchange
    )
    for source, values in cases:
        prefix = bytes.fromhex(source)
        write_fixture(path, prefix + bytes.fromhex(load + " c3"))
        commands = ("fields 1000", "explain 1000", "function-asm 1000")
        fields, _, raw = session(exe, path, *commands)
        assert "rax*4" in str(raw), raw
        again = session(exe, path, *reversed(commands))[-1]
        assert fields == again
        row = text(fields)[-1]
        dynamic = "arg1[rax*4]+0x8 read32"
        if values is None:
            assert row == dynamic, (source, fields)
        else:
            offsets = [f"+0x{8 + 4*n:x}" for n in values]
            expected = ("arg1" + offsets[0] + " read32" if len(values) == 1 else
                        dynamic + " (offset in {" + ", ".join(offsets) + "})")
            assert row == expected, (source, fields, expected)
        # Compare against a hole and against a member. A sparse set
        # permits an impossibility proof but must not choose a CMOV arm.
        for n in (1, 0):
            compare = bytes((0x83, 0xf8, n))
            write_fixture(path, prefix + compare + bytes.fromhex("7401 c3 c3"))
            ip = 0x1000 + len(prefix) + len(compare)
            query = f"branch {ip:x}"
            branch, _, branch_again = session(exe, path, query, f"guards {ip+2:x}", query)
            assert branch == branch_again
            assert ("never taken" in str(branch)) == (values is not None and n not in values), (source, n, branch)
            assert ("always taken" in str(branch)) == (values == (n,)), (source, n, branch)


def dataflow(exe, path):
    load = "8b449108" if path.suffix == ".dll" else "8b449708"
    initial = "ba03000000 "
    dynamic = "arg1[rdx*4]+0x8 read32"
    for prefix, suffix, offset in (
        (initial + "90 " * 2048, "", 20),
        (initial + "ffc2 " * 500, "", 2020),
        (initial + "85c0 7401 90 " * 1024, "", 20),
        (initial + "85c07404 85c97404 85f675f8", "", 20),  # two loop entries
        (initial + "83e203 85c0 75f9", "", 20),  # invariant across loop
        (initial + "83c201 85c0 75f9", "", None),  # changing counter
        (initial + "85c0 7406 e801000000 c3 85c9740190", "", None),  # CALL entry
        ("4883faff 7c0b 4883faff 7f05", "c3 31c0", 4),  # signed -1
        ("83fa05 720c 83fa05 7707 89d2", "c3 31c0", 28),  # explicitly zero extended
        ("83fa05 720a 83fa05 7705", "c3 31c0", None),  # high dword unknown
    ):
        fixture(path, prefix + " " + load + " " + suffix)
        commands = ("fields 1000", "explain 1000 3")
        fields, brief, again = session(exe, path, *commands, commands[0])
        reverse = session(exe, path, *reversed(commands))
        expected = dynamic if offset is None else f"arg1+0x{offset:x} read32"
        assert text(fields) == [expected], (prefix[:48], fields)
        assert fields == again == reverse[1] and brief == reverse[0]
        assert "partial" not in fields["scope"], fields


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        for suffix in (".dll", ".so"):
            path = Path(directory) / ("facts" + suffix)
            exe = Path(sys.argv[1]).resolve()
            check(exe, path)
            dataflow(exe, path)
    print("[PASS] sparse CMOV sets, implicit extension and simultaneous register exchanges")
