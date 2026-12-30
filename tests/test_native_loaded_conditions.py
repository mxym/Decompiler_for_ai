"""Exact-width conditions and direct callee reads in static x86-64 listings."""

import sys
import tempfile
from pathlib import Path

from test_native_callsite import run, text
from test_native_query import program


def check_conditions(exe, path):
    # A separate observable write prevents the leaf result expression from
    # absorbing the entire function. The output is a normal branch listing.
    cases = [
        ("0f b6 01 84 c0", "74", "if (mem8[rcx])"),
        ("0f be 01 3c ff", "74", "if (mem8[rcx] != u8(-1))"),
        ("0f b7 01 66 83 f8 ff", "74", "if (mem16[rcx] != u16(-1))"),
        ("8a 01 84 c0", "74", "if (mem8[rcx])"),
        ("48 8b 01 48 83 78 08 00", "74", "if (mem64[[rcx]+8])"),
        ("48 8b 01 48 39 10", "74", "if ([[rcx]] != rdx)"),
        ("48 8b 01 0f b6 40 04 84 c0", "74", "if (mem8[[rcx]+4])"),
        ("48 8b 01 8b 40 04 85 c0", "74", "if (mem32[[rcx]+4])"),
        ("0f b6 01 0f ba e0 07", "73", "if (u8([rcx]) & 128)"),
        ("8b 01 0f a3 d0", "73", "if ((u32(mem32[rcx]) >> (edx & 31)) & 1)"),
        # AH is not the low byte. A second use, another width, or a memory
        # comparison using the same value twice needs the original load.
        ("0f b6 01 80 fc ff", "74", "eax=u8([rcx])"),
        ("0f b6 01 38 c4", "74", "eax=u8([rcx])"),
        ("0f b6 01 66 85 c0", "74", "eax=u8([rcx])"),
        ("0f b6 01 0f a3 c0", "73", "eax=u8([rcx])"),
        ("48 8b 01 38 00", "74", "rax=[rcx]"),
        ("48 8b 01 48 39 00", "74", "rax=[rcx]"),
        ("48 8b 01 48 83 3c 00 00", "74", "rax=[rcx]"),
    ]
    data, entries = program([
        bytes.fromhex(f"{op} {j} 07 41 c7 00 33 22 11 00 31 c0 c3")
        for op, j, _ in cases
    ])
    path.write_bytes(data)
    replies = run(exe, path, [f"explain {ip:x} 20" for ip in entries])
    for ip, result, (_, _, expected) in zip(entries, replies, cases, strict=True):
        body = text(result)
        assert body.startswith(expected) and body.count("[rcx]") == 1, (hex(ip), body)
        assert "mem32[r8]=0x112233" in body, body

    ip = entries[6]
    full, first, asm, again = run(exe, path, [
        f"explain detail=full {ip:x}", f"explain {ip:x} 1", "asm @1 4", f"explain {ip:x} 20",
    ])
    assert "mem8[mem64[rcx]+4]" in text(full), full
    assert first["lines"][0]["rva"] == asm["lines"][0]["rva"] == ip
    assert [line["text"].split()[0] for line in asm["lines"]] == ["mov", "movzx", "test", "jz"]
    assert again == replies[6], (again, replies[6])


def check_shared_return(exe, path):
    # Two reads form one predicate. Each edge to the common return must
    # still count, and the write in between can affect either next read.
    block = bytes.fromhex("48 8b 41 08 0f b6 40 04 84 c0 74")
    update = bytes.fromhex("41 83 00 01")
    tail = bytes.fromhex("31 c0 c3")
    body = tail + bytes.fromhex("b8 ff ff ff ff c3")
    for _ in range(2):
        distance = len(body) - 6 + len(update)
        body = block + bytes([distance]) + update + body
    data, (ip,) = program([body])
    path.write_bytes(data)
    brief, raw = run(exe, path, [f"explain {ip:x} 40", f"asm func:{ip:x} 40"])
    view = text(brief)
    assert "goto " not in view and "return -1" in view and "return 0" in view, view
    assert view.count("mem8[[rcx+8]+4]") == view.count("mem32[r8]+=1") == 2, view
    assert text(raw).count("movzx") == text(raw).count("jz ") == 2, raw


def check_callees(exe, path):
    # First read, first overwrite, and no overwrite are distinct cases.
    cases = [
        ("rax", "31 c0 c3", True),
        ("rax", "f3 0f 1e fa 48 8b 01 c3", True),
        ("rax", "b0 03 8b 01 c3", True),
        ("rax", "89 41 08 31 c0 c3", False),  # store uses old EAX
        ("rax", "8b 00 c3", False),  # load through old RAX
        ("rax", "b0 03 c3", False),
        ("rax", "66 8b c1 c3", False),
        ("rax", "0f 45 c1 c3", False),  # conditional write
        ("rax", "74 02 31 c0 c3", False),
        ("rax", "9e 31 c0 c3", False),  # SAHF reads AH
        ("rax", "f7 e1 31 c0 c3", False),  # implicit multiplicand
        ("rax", "c3", False),
        ("rcx", "89 c1 c3", True),
        ("rcx", "d3 e0 31 c9 c3", False),  # count in CL
        ("rcx", "8b 09 c3", False),
        ("rcx", "ff d0 31 c9 c3", False),
    ]
    bodies = []
    for reg, callee, _ in cases:
        load = "48 8b 02 48 85 c0" if reg == "rax" else "48 8b 0a 48 85 c9"
        bodies.extend((bytes.fromhex(load + " 74 06 e8 13 00 00 00 c3 31 c0 c3"), bytes.fromhex(callee)))
    data, entries = program(bodies)
    path.write_bytes(data)
    pairs = list(zip(entries[::2], entries[1::2], strict=True))
    replies = run(exe, path, [f"explain {ip:x} 24" for ip, _ in pairs])
    for (ip, target), reply, (reg, _, folded) in zip(pairs, replies, cases, strict=True):
        body = text(reply)
        first = "if (mem64[rdx])" if folded else f"{reg}=[rdx]"
        assert body.startswith(first) and body.count("[rdx]") == 1, (hex(ip), body)
        assert target == ip + 32 and (f"call +0x{target:x}" in body or f"sub_{target:x}(" in body), body

    ip, target = pairs[1]
    body = text(replies[1])
    invocation = f"sub_{target:x}(rcx)"
    offset = next(i for i, line in enumerate(body.splitlines()) if invocation in line)
    page, raw, again = run(exe, path, [f"explain {ip:x} 1 {offset}", "asm @1 1", f"explain {ip:x} 24"])
    assert invocation in text(page) and page["lines"][0]["rva"] == raw["lines"][0]["rva"] == ip+8
    mnemonic, operand = text(raw).split()
    assert mnemonic == "call" and int(operand, 16) == 0x140000000 + target and text(again) == body, (raw, again)
    private_ip, private_target = pairs[4]  # The callee consumes old RAX as its only pointer.
    assert f"call +0x{private_target:x}" in text(replies[4]), (private_ip, replies[4])


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        exe = Path(sys.argv[1]).resolve()
        check_conditions(exe, Path(folder) / "conditions.dll")
        check_shared_return(exe, Path(folder) / "shared.dll")
        check_callees(exe, Path(folder) / "direct.dll")
    print("[PASS] exact-width predicates and static callee overwrites")
