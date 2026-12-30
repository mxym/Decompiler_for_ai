"""Shared x86-64 return paths in the compact view."""
from pathlib import Path
import sys
import tempfile

from test_native_callsite import run, text
from test_native_frame import bill
from test_native_query import program


def check(exe, root):
    path = root/"invoice.dll"
    declaration = "1000 u32 price(Invoice* bill)\nInvoice+4 u32 mode\nInvoice+8 u32 due\n"
    head = "f3 0f 1e fa 53 48 83 ec 20 "
    end = " 48 83 c4 20 5b c3"
    shared = "b8 ff ff ff ff 48 85 c9 74 10 8b 51 04 83 fa 01 74 05 83 fa 02 75 03 8b 41 08"

    def pe(code, note=declaration):
        path.write_bytes(program([bytes.fromhex(code)])[0])
        return text(run(exe, path, ["explain 1000 60"], note)[0])

    # Both branches lead to ADD RSP, POP RBX, RET. The third targets
    # a real load, so its label must remain visible.
    code = head+shared+end
    compact = pe(code)
    assert "if (!bill) return eax" in compact and "if (edx != 2) return eax" in compact, compact
    assert "goto L1020" in compact and "L1020:\nreturn bill->due" in compact, compact
    assert "L1023" not in compact and "rsp" not in compact and compact.count("bill->due") == 1
    pos = compact.splitlines().index("return bill->due")
    first, rest, row, raw, full, same = run(exe, path, ["explain 1000 4", "next",
        f"explain 1000 1 {pos}", "asm @1 4", "explain detail=full 1000 60", "explain 1000 60"], declaration)
    assert text(first)+"\n"+text(rest) == compact == text(same)
    assert row["lines"][0]["rva"] == 0x1020 and text(row) == "return bill->due"
    assert [x["rva"] for x in raw["lines"]] == [0x1020, 0x1023, 0x1027, 0x1028]
    assert [x["text"].split()[0] for x in raw["lines"]] == ["mov", "add", "pop", "ret"]
    assert text(full).count("goto L1023") == 2 and "pop(rbx)" in text(full) and "return eax;" in text(full)
    # A jump to the middle or end skips some of the required restores.
    for delta in ("14", "15"):
        result = pe(code.replace("74 10", "74 "+delta))
        assert "rsp" in result and "if (!bill) return eax" not in result, result
    for where in ("100e", "1023", "1027", "1028"):
        result = pe(code, declaration+where+" ; invoice step\n")
        assert "invoice step" in result and "goto L1023" in result, (where, result)
    result = pe(code, declaration+"1020 ; invoice load\n")
    assert "invoice load" in result and "eax=bill->due" in result, result

    # A returned value is evaluated before popping registers. The chosen
    # width must retain the actual read size and EAX zero extension.
    for width, move, value in (("u32", "8b 41 08", "bill->due"),
                               ("u8", "8b 41 08", "u8(bill->due)"),
                               ("u64", "8b 41 08", "u32(bill->due)"),
                               ("u64", "0f be 41 08", "u32(i8(mem8[rcx+8]))"),
                               ("u32", "31 c0", "0")):
        result = pe(head+move+end, declaration.replace("u32 price", width+" price"))
        assert result.endswith("return "+value), result
    assert "return " not in pe(head+"8a 41 08"+end)
    assert "return " not in pe(head+"8b 41 08"+end, declaration.replace("u32 price", "void price"))

    # A bare leaf can jump to the final RET. The loop and its back edges
    # still need their own labels.
    scan = "48 89 c8 48 85 c9 75 06 eb 10 48 83 e8 01 80 78 ff 00 75 f6 80 78 fe 00 75 f0 c3"
    result = pe(scan, "1000 u64 line_start(u8* cursor)\n")
    assert result.count("return rax") == 2 and "L101a" not in result
    assert result.count("goto L100a") == 2 and "L100a:" in result, result

    # DWARF on SysV specifies AX, although the final move reads four bytes.
    path = root/"invoice.so"
    path.write_bytes(bill(bytes.fromhex("48 83 ec 08 31 c0 48 85 ff 74 0f 8b 57 04 83 fa 01 74 04 "
                                       "85 f6 75 03 8b 47 08 48 83 c4 08 c3")))
    result = text(run(exe, path, ["explain 1000 60"])[0])
    assert result.count("return ax") == 2 and "return u16(mem32[order+8])" in result, result


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(sys.argv[1]).resolve(), Path(tmp))
    print("[PASS] compact return values and shared epilogues")
