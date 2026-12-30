"""Exercise x64 switch bounds at joins in one static PE session."""
from itertools import product
import json
import os
from pathlib import Path
import random
import struct
import subprocess
import sys
import tempfile

from test_native_query import program


def make_switch(register, first, second, count, rng):
    """Both predecessors write the index. Only the low dword is compared."""
    high, reg = divmod(register, 8)
    rex = bytes([0x48 + 4*high])
    dst = 8*reg
    left = (
        rex + bytes([0x63, 0xc0 + dst]),       # movsxd reg, eax
        rex + bytes([0x63, 0x02 + dst]),       # movsxd reg, [rdx]
        rex + bytes([0x0f, 0xbe, 0x02 + dst]), # movsx reg, byte [rdx]
        rex + bytes([0x0f, 0xbf, 0x02 + dst]), # movsx reg, word [rdx]
    )[first]
    right = (
        rex + bytes([0x63, 0xc2 + dst]),       # movsxd reg, edx
        bytes([0x40 + 4*high, 0x8b, 0xc6 + dst]),  # mov reg32, esi
        rex + bytes([0x8b, 0xc2 + dst]),       # mov reg, rdx (unknown high bits)
        bytes([0x48 + high, 0xb8 + reg]) + struct.pack("<Q", 2**32 + 1),
    )[second]
    code = bytearray.fromhex("84 c9 74")
    code += bytes([len(left) + 2]) + left + bytes([0xeb, len(right)]) + right
    code += bytes.fromhex("eb 02 cc cc")
    if high:
        code.append(0x41)
    code += bytes([0x83, 0xf8 + reg, count-1])  # cmp reg32, count-1
    code += bytes([0x77, 64 - len(code) - 2])   # ja default
    code += bytes.fromhex("4c 8d 05") + struct.pack("<i", 128 - len(code) - 7)
    code += bytes([0x49 + 2*high, 0x63, 0x04, 0x80 + 8*reg])  # movsxd rax, [r8+reg*4]
    code += bytes.fromhex("4c 01 c0 ff e0")
    jump = len(code) - 2
    code.extend(b"\xcc" * (128 - len(code)))
    for i in range(5):
        struct.pack_into("<BIB", code, 64 + i*8, 0xb8, i, 0xc3)
    offsets = [72 + 8*rng.randrange(4) for _ in range(count)]
    offsets[0], offsets[-1] = 72, 96
    code += b"".join(struct.pack("<i", offset - 128) for offset in offsets)
    return code, jump, offsets


def run(exe, directory):
    # RSP is not an index. R8 holds the table base.
    regs = [r for r in range(16) if r not in (4, 8)]
    variants = list(product(regs, range(4), range(4), (2, 5, 9, 19, 33, 73)))
    rng = random.Random(675445)
    cases = [make_switch(*variant, rng) for variant in variants]
    data, starts = program([item[0] for item in cases])
    path = directory / "switch-joins.exe"
    path.write_bytes(data)
    commands = []
    for entry, (_, jump, _), (_, _, second, _) in zip(starts, cases, variants, strict=True):
        commands.append(f"explain {entry:x} 128")
        if second < 2:
            commands.append(f"explain {entry+jump:x}[*] 128")
    response = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"],
        input=("\n".join(commands) + "\n").encode(), timeout=60,
        env=dict(os.environ, DFA_CACHE=str(directory / "cache")))
    answers = iter(map(json.loads, response.splitlines()))
    for entry, (_, _, offsets), variant in zip(starts, cases, variants, strict=True):
        view = next(answers)
        assert "error" not in view and not view["limited"], (variant, view)
        body = "\n".join(row["text"] for row in view["lines"])
        if variant[2] >= 2:
            assert "unresolved indirect jump" in view["scope"], (variant, view)
            assert "switch (" not in body and "possible targets (" not in body, (variant, view)
            continue
        assert body.count("switch (") == 1 and "partial" not in view["scope"], (variant, view)
        assert f"default:+0x{entry+64:x}" in body, (variant, view)
        table = next(answers)
        assert not table["limited"] and "possible" not in table["scope"], (variant, table)
        assert [row["rva"] - entry for row in table["lines"]] == offsets, (variant, table)
    assert next(answers, None) is None


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        run(Path(sys.argv[1]).resolve(), Path(directory))
