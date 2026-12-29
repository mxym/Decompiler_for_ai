"""Physical ABI proofs on generated PE64 and ELF64 code. No fixture is executed."""
from pathlib import Path
import struct
import sys
import tempfile

from test_native_call_inputs import append_unwind, direct
from test_native_callsite import run, text
from test_native_query import program
from test_native_stack_calls import B
from test_sys_sysv_paths import probe


def shared_calls(exe, path, depth, last, *, back_edge=False):
    # Two functions per level. The final uses are reached along 2**depth
    # routes. Reusing a checked suffix is safe only for the same bank.
    pro, end = B("4883ec28"), B("4883c428 c3")
    frame, leaf = "01040100 04420000", "01000000"

    def call(base, body, target):
        return body + direct(0xe8, base + len(body), target)

    def block(i):
        return 0x1020 + 32*i

    root = call(0x1000, pro+B("31c9 31d2"), block(0)) + B("b807000000") + end
    parts = [root]
    for i in range(2*depth - 1):
        level = (i+1)//2
        dest = block(2*level + 1)
        left = pro + B("f7c3") + struct.pack("<I", 1 << level) + B("7407")
        body = call(block(i), left, dest) + B("eb05")
        right = dest + (16 if level == depth-1 else 32)
        parts.append(call(block(i), body, right) + end)
    terminal = block(2*depth - 1)
    entry = terminal + 32
    pc = entry + len(pro) + 2
    right = call(terminal + 16, pro, block(0)) + end if back_edge else B(last)
    parts += [B("0f57c0 31c0 c3"), right, call(entry, pro+B("ff13"), 0x1000) + end]
    data, entries = program(parts)
    assert entries[-3:] == [terminal, terminal + 16, entry]
    struct.pack_into("<I", data, 0x98+16, entry)
    append_unwind(data, [frame]*(len(parts)-3) + [leaf, frame if right.startswith(pro) else leaf, frame])
    path.write_bytes(data)
    exact = f"explain call:rva:{pc:x} 1"
    whole = "explain entry 64"
    for ordered in ([exact, whole], [whole, exact]):
        first, second, _, repeat = map(text, run(
            exe, path, [*ordered, "explain 1020 64", ordered[0]], mode="--session-compact"))
        assert first == repeat, (first, repeat)
        expected = last == "0f57c0 31c0 c3" and not back_edge
        for row in (first, second):
            assert ("sub_1000()" in row) == expected, (depth, last, back_edge, row)
            if not expected:
                assert "sub_1000(" not in row, row


def win64(exe, path):
    for depth in (3, 11):
        shared_calls(exe, path, depth, "0f57c0 31c0 c3")
        for body in ("31c0 c3",                 # XMM0 pass-through
                     "0f57c0 4489c0 c3",        # R8D consumed
                     "0f57c0 660f7ed8 c3",      # XMM3 consumed
                     "4883ec28 ff13 4883c428 c3"):
            shared_calls(exe, path, depth, body)
        shared_calls(exe, path, depth, "", back_edge=True)


def sysv(exe, path):
    # A tail cycle inside an ordinary call. Only one member has a
    # returning arm and only that arm reads the last register.
    for order in ((0x10c0, 0x1100, 0x1140), (0x1140, 0x10c0, 0x1100)):
        a, b, c = order
        prefix = B("4883ec08")
        wrap = prefix + direct(0xe8, 0x1080+len(prefix), a) + B("4883c408 c3")
        helpers = {a: direct(0xe9, a, b), b: direct(0xe9, b, c)}
        gate = B("4885ff 7408 48ffcf")
        branch = gate + direct(0xe9, c + len(gate), a)
        for result, expected in (("4889f0 c3", "sub_1080(rdi,rsi)"),
                                 ("4889f0 4801d0 c3", "sub_1080(rdi,rsi,rdx)")):
            row = probe(exe, path, prefix.hex(), wrap.hex(), helpers | {c: branch + B(result)})
            assert expected in row, row
        for terminal in (direct(0xe9, c, a), branch + B("ffe0"), branch + B("488b442408 c3")):
            row = probe(exe, path, prefix.hex(), wrap.hex(), helpers | {c: terminal})
            assert "sub_1080(" not in row, row


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        win64(sys.argv[1], Path(tmp) / "banks.dll")
        sysv(sys.argv[1], Path(tmp) / "banks.so")
