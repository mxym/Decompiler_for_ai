"""Project comments must follow their real instructions through grouping."""
from pathlib import Path
import re
import sys
import tempfile

from test_native_callsite import run, text
from test_native_query import program
from cli_views import session_row


def check(exe, root):
    path = root/"books.dll"
    bill = "1000 u32 total(Order* sale)\nOrder+4 u32 count\nOrder+8 u32 price\n"
    post = bill.replace("u32 total(Order* sale)", "void post(Order* sale, u32 amount)")
    head, tail = "53 48 83 ec 20 ", " 48 83 c4 20 5b c3"

    def exercise(code, source="", extra=""):
        path.write_bytes(program([bytes.fromhex(code), bytes.fromhex("8d 04 11 c3")])[0])
        raw = run(exe, path, ["asm func:1000 80"])[0]
        ips = [row["rva"] for row in raw["lines"]]
        notes = [f"ticket_{ip:x}" for ip in ips]
        project = source + "".join(f"{ip:x} ; {note}\n" for ip, note in zip(ips, notes)) + extra
        modes = ("explain", "explain detail=full", "asm func:")
        replies = run(exe, path, [session_row(m, "1000 80") for m in modes], project)
        for mode, reply in zip(modes, replies):
            body = text(reply)
            assert re.findall(r"ticket_[0-9a-f]+", body) == notes, (mode, body, notes)
            assert "unrelated" not in body, body
            # Start a fresh lookup on every line, including a page split
            # between a label and a statement with the same address.
            pages = run(exe, path, [session_row(mode, f"1000 1 {i}") for i in range(len(body.splitlines()))], project)
            assert "\n".join(map(text, pages)) == body, (mode, body, pages)
        return text(replies[0]), project

    # One expression covers three field accesses and RET. Notes on an
    # instruction interior or the next function do not belong here.
    leaf, _ = exercise("8b 41 08 0f af 41 04 2b 41 10 c3", bill,
                       "1001 ; unrelated byte\n1010 ; unrelated function\n")
    assert leaf.startswith("return ") and "+0x1003 ticket_1003" in leaf
    assert "+0x100a ticket_100a" in leaf and "\n" not in leaf
    fields, _ = exercise("01 51 08 c7 41 04 03 00 00 00 c3", post)
    assert "sale->count = 3 // ticket_1003" in fields and "ret // ticket_100a" in fields
    exercise("8b 01 01 c0 c3", bill)  # repeated read rendered via a local
    # A delayed load jumps back to an earlier return. Sorting *output*
    # by address would put the use before its definition.
    path.write_bytes(program([bytes.fromhex("eb 03 01 c0 c3 8b 01 eb f9")])[0])
    note = bill+"1004 ; finish\n1005 ; load\n1007 ; back\n"
    full, first, second = run(exe, path, ["explain 1000", "explain 1000 1", "next"], note)
    assert text(first).startswith("v1 = ") and "// load // +0x1007 back" in text(first), first
    assert text(second).startswith("return ") and text(second).endswith("// finish"), second
    assert text(full) == text(first)+"\n"+text(second), full
    exercise("89 c8 c3")  # compact assembly
    folded, _ = exercise(head+"8b c1 03 c2 8b f0 83 c6 01 89 f0"+tail)
    assert "+0x1007 ticket_1007" in folded
    compare, _ = exercise(head+"31 c0 85 c9 0f 95 c0"+tail, "1000 u32 active(u32 count)\n")
    assert "+0x1009 ticket_1009" in compare
    stack, _ = exercise("53 56 57 48 83 ec 20 8b 41 08 48 83 c4 20 5f 5e 5b c3", bill)
    assert "push rbx,rsi,rdi" in stack and "+0x1002 ticket_1002" in stack
    exercise("48 83 ec 28 ba 07 00 00 00 b9 09 00 00 00 e8 0d 00 00 00 48 83 c4 28 c3")

    code = "f3 0f 1e fa "+head+"b8 ff ff ff ff 48 85 c9 74 10 8b 51 04 83 fa 01 74 05 83 fa 02 75 03 8b 41 08"+tail
    _, _ = exercise(code, bill)
    single = bill+"1011 ; 核对订单\n"
    result = text(run(exe, path, ["explain 1000 60"], single)[0])
    index = next(i for i, line in enumerate(result.splitlines()) if "核对订单" in line)
    first, second, asm = run(exe, path, [f"explain 1000 1 {index-1}", "next", "asm @1 2"], single)
    assert "核对订单" not in text(first)
    assert "if (!sale)" in text(second) and "// +0x1011 核对订单" in text(second)
    assert [x["rva"] for x in asm["lines"]] == [0x100e, 0x1011]
    assert "核对订单" in text(asm)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(sys.argv[1]).resolve(), Path(tmp))
    print("[PASS] project comments on folded and paginated instructions")
