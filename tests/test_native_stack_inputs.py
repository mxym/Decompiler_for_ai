"""Use declared integer/pointer arguments at verified x64 stack offsets."""
from pathlib import Path
import struct
import sys
import tempfile

from test_native_callsite import run, text
from native_leaf_slots import check as check_leaf_slots
from native_leaf_swaps import check as check_leaf_swaps
from test_native_elf import image as elf_image
from test_native_query import program


def check(exe, root):
    path = root/"invoice.dll"
    decl = "1000 u32 settle(u32 id, u32 qty, u32 fee, u32 tax, u32 amount, Order* item)\n"

    def pe(code, signature=decl):
        path.write_bytes(program([bytes.fromhex(code)])[0])
        return tuple(map(text, run(exe, path, ["explain 1000 50", "decompile 1000 50",
                                               "function-asm 1000 50"], signature)))

    def framed(body):
        return "48 83 ec 28 " + body + " 48 83 c4 28 c3"

    read = framed("8b 44 24 50")
    small, full, raw = pe(read)
    assert "eax=amount" in small and "eax = amount;" in full and "rsp" in raw, (small, full, raw)
    assert "[rsp+80]" in pe(read, "")[0]
    assert "[rsp+80]" in pe(read, decl.replace("u32 amount", "u64 amount"))[0]
    assert "[rsp+80]" in pe(framed("0f b6 44 24 50"))[0]
    narrow = pe(framed("0f be 44 24 50"), decl.replace("u32 amount", "i8 amount"))[0]
    assert "i8(amount)" in narrow, narrow
    # The sixth argument is still a pointer-width address. C++ references
    # name the referenced object, so loading their slot takes its address.
    addr = decl.replace("u32 settle", "Order* settle")
    assert "rax=item" in pe(framed("48 8b 44 24 58"), addr)[0]
    assert "(&item)" in pe(framed("48 8b 44 24 58"), addr.replace("Order* item", "Order& item"))[0]

    # Count pushed registers, the Win64 home area, and signed ADD -128.
    code = "53 48 83 ec 20 8b 44 24 50 48 8b 54 24 58 48 83 c4 20 5b c3"
    small, full, raw = pe(code)
    assert "eax=amount" in small and "rdx=item" in small and "eax = amount;" in full
    assert "amount" not in raw and "item" not in raw
    row, asm = run(exe, path, ["explain 1000 1 2", "asm @1 1"], decl)
    assert text(row) == "eax=amount" and row["lines"][0]["rva"] == asm["lines"][0]["rva"] == 0x1005
    assert "amount" in pe("48 83 c4 80 8b 84 24 a8 00 00 00 48 81 c4 80 00 00 00 c3")[0]
    # A store to the outgoing area is below the first input and must
    # remain in the body. The input name survives any grouping of MOVs.
    out = pe("48 83 ec 28 48 8b 44 24 58 48 89 44 24 20 31 c0 48 83 c4 28 c3")[0]
    assert "item" in out and "[rsp+32]" in out, out
    branch = pe(framed("83 7c 24 50 00 74 02 8b c1"))[0]
    assert "amount" in branch, branch
    read = "8b 44 24 28 89 42 08 c3"
    for bad in ("89 4c 24 28 " + read,     # overwrite
                "66 89 4c 24 27 " + read,  # partial overlap
                "48 8d 54 24 28 " + read,  # address escapes
                "48 89 e2 " + read,        # alias of RSP
                "85 c9 74 01 90 " + read,  # alternate predecessor
                "ff d2 " + read,           # unknown call
                "48 83 e4 f0 " + read,     # stack realignment
                "67 " + read,              # 32-bit address
                "8b 44 24 20 c3",          # fourth home slot
                "8b 44 24 29 c3",          # wrong byte position
                "8b 44 14 28 c3"):         # indexed address
        result = pe(bad)[0]
        assert "amount" not in result, (bad, result)

    # SysV uses six integer registers, without a four-slot home area.
    target = root/"invoice.so"
    unix = "add_tax u32 settle(u32 a, u32 b, u32 c, u32 d, u32 e, u32 f, u32 amount, u32 qty)\n"
    for code in ("53 8b 44 24 10 5b c3", "53 8b 44 24 18 5b c3"):
        data = elf_image()
        body = bytes.fromhex(code)
        data[0x220:0x220+len(body)] = body
        for offset in (0x440, 0x540):
            struct.pack_into("<Q", data, offset, len(body))
        target.write_bytes(data)
        result = text(run(exe, target, ["explain add_tax 30"], unix)[0])
        expected = "qty" if "24 18" in code else "amount"
        assert expected in result and "[rsp" not in result, result


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(sys.argv[1]).resolve(), Path(tmp))
        check_leaf_slots(Path(sys.argv[1]).resolve(), Path(tmp))
        check_leaf_swaps(Path(sys.argv[1]).resolve(), Path(tmp))
    print("[PASS] Win64 and SysV typed stack inputs")
