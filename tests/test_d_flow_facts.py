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
        (choose + "8d440001", (1, 11)),         # LEA EAX,[RAX+RAX+1]
        (choose + "488d440001", (1, 11)),
        ("8d440901 83e001", (1,)),              # correlated RCX terms
        ("488d440901 83e001", (1,)),
        ("8d440a01 83e001", (0, 1)),           # independent RCX and RDX
        ("67488d440901 83e001", (0, 1)),       # no 64-bit address proof
        ("b800000080 8d440001 48c1e820", (0,)),
        ("b800000080 488d440001 48c1e820", (1,)),
        ("48b8ffffffffffffffff 488d440003", (1,)),  # full-width wrap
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
    # For OR==0 both captured conditions are false. For AND!=0 both
    # are true. Exercise either branch orientation, AH/AL separation,
    # a changed flag before SETcc and a clobber after the byte capture.
    compare = "89d2 83fa03 "
    for prefix, offset in (
        (compare + "0f95c0 08d8 7504", 20),
        (compare + "0f95c0 08d8 7401 c3", 20),
        (compare + "0f94c0 20d8 7404", 20),
        (compare + "0f94c0 20d8 7501 c3", 20),
        (compare + "0f95c4 08e3 7504", 20),       # SETNE AH, OR BL, AH
        (compare + "0f95c0 b400 08d8 7504", 20),
        (compare + "0f95c0 31db 08d8 7504", 20),
        (compare + "ffc3 0f92c0 83fa04 0f93c3 08d8 7504", 20),  # INC preserves CF
        (compare + "0f93c0 83fa04 0f92c3 20d8 7404", 20),
        (compare + "0f95c0 b000 08d8 7504", None),
        (compare + "31db 0f95c0 08d8 7504", None),
        (compare + "0f95c0 b209 08d8 7504", None),
        (compare + "0f95c2 08da 7504", None),
        (compare + "0f95c0 08d8 85db 7504", None),
        (compare + "0f95c0 08d8 7404", None),
        (compare + "0f94c0 20d8 7504", None),
        ("83fa03 0f95c0 08d8 7504", None),  # RDX high half unknown
        ("83fa20 7c0f 83fa3f 7f0a 81e2e0ffff7f", 136),  # [32,63] rounded down by 32
        ("83fa20 7c0f 83fa3f 7f0a 81e2dfffff7f", None),  # non-monotone mask
    ):
        fixture(path, prefix + " " + load + " c3")
        first, _, again = session(exe, path, "fields 1000", "explain 1000", "fields 1000")
        assert first == again
        expected = dynamic if offset is None else f"arg1+0x{offset:x} read32"
        assert text(first) == [expected], (prefix, first)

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
