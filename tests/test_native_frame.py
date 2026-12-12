"""Balanced x86-64 frames and saved copies in the compact view."""
from pathlib import Path
import struct
import sys
import tempfile

from test_native_callsite import run, text
from test_native_debug import metadata, with_elf
from test_native_query import program


def bill(code, issue=None):
    # Two separate units describe invoice and add_tax. Extend the second
    # declaration with six more pointer arguments for the stack-slot case.
    sections = metadata(0x401020, issue=issue)
    info = sections[".debug_info"]
    if issue == "seven":
        pointer = info[-6:-2]
        info[-2:-2] = b"".join(b"\x07item%d\0" % i + pointer for i in range(6))
        struct.pack_into("<I", info, 0, len(info)-4)
    caller = metadata(0x401000)[".debug_info"].replace(b"add_tax\0", b"invoice\0")
    caller = caller.replace(struct.pack("<QI", 0x401000, 9), struct.pack("<QI", 0x401000, len(code)))
    info += caller
    data = with_elf(sections)
    assert len(code) <= 32
    data[0x200:0x200+len(code)] = code
    for size in (0x428, 0x528):
        struct.pack_into("<Q", data, size, len(code))
    return data


def check(exe, root):
    path = root/"billing.dll"

    def pe(code, note=""):
        path.write_bytes(program([bytes.fromhex(code)])[0])
        compact, full, raw = run(exe, path, ["explain 1000 40", "decompile 1000 40", "function-asm 1000 40"], note)
        return text(compact), text(full), text(raw)

    begin = "53 48 83 ec 20 "
    end = "48 83 c4 20 5b "
    # Both exits perform useful calculations *after* the last pop.
    two = begin+"85 d2 74 0c 8b 41 08 "+end+"83 c0 01 c3 8b 41 10 "+end+"83 c0 02 c3"
    compact, full, raw = pe(two)
    assert "rsp" not in compact and "push" not in compact and "pop" not in compact, compact
    assert compact.count("ret") == 2 and "eax+=1" in compact and "eax+=2" in compact, compact
    for body in (full, raw):
        assert "rsp" in body and "push" in body and body.count("pop") == 2, body
    prefix, nxt, page, asm = run(exe, path, ["explain 1000 2", "next", "explain 1000 1", "asm @1 2"])
    assert (text(prefix)+"\n"+text(nxt)).splitlines() == compact.splitlines()[:4]
    assert page["lines"][0]["rva"] == 0x1005 and asm["lines"][0]["rva"] == 0x1005, (page, asm)
    for note in ("1000 ; invoice entry\n", "100c ; invoice recovery\n", "1010 ; invoice pop\n"):
        result = pe(two, note)[0]
        assert "invoice" in result and "rsp" in result, result

    # An early exit bypasses the whole frame. The result on this path
    # must stay independent of all saves on the longer path.
    delayed = "85 d2 74 11 "+begin+"8b 41 08 "+end+"83 c0 01 c3 31 c0 c3"
    result = pe(delayed)[0]
    assert "rsp" not in result and result.count("ret") == 2, result
    for bad in (two.replace("74 0c", "74 08"),  # edge skips restore
                two.replace("83 c0 01", "0f b6 c3"),  # reads BL after restoring RBX
                two.replace("83 c0 01", "83 c3 01"),  # writes the restored RBX
                two.replace("83 c0 01", "83 d0 01"),  # ADC consumes deallocation flags
                two.replace("8b 41 08", "8b 04 24"),  # explicit stack read
                "89 cb "+two,                         # clobber before saving
                begin+"8b 41 08 "+end+"eb fe"):       # no ordinary return
        result = pe(bad)[0]
        assert "rsp" in result, (bad, result)

    path = root/"billing.so"

    def elf(setup="53 55 50 48 89 fb", after="48 8b 4b 08", issue=None, note="", indirect=False, code=""):
        first = bytes.fromhex(setup)
        call = bytes.fromhex("ff d0") if indirect else b"\xe8"+struct.pack("<i", 0x20-len(first)-5)
        tail = bytes.fromhex(after+" 48 83 c4 08 5d 5b c3")
        data = bill(first+call+tail, issue)
        if code:
            assert len(bytes.fromhex(code)) == 9
            data[0x220:0x229] = bytes.fromhex(code)
        path.write_bytes(data)
        return tuple(map(text, run(exe, path, ["explain 1000 40", "decompile 1000 40", "function-asm 1000 40"], note)))

    compact, full, raw = elf()
    assert "rbx" not in compact and "rsp" not in compact and "order->line" in compact, compact
    assert "rbx = order" in full and "mov rbx, rdi" in raw, (full, raw)
    for args in (dict(issue="seven"), dict(issue="variadic"), dict(indirect=True),
                 dict(code="48 8b 43 08 66 03 07 90 c3"),  # unexpected RBX input
                 dict(code="48 8b 44 24 08 66 03 07 c3")):  # stack argument contradicts type
        result = elf(**args)[0]
        assert "rbx=order" in result and "rsp" in result, result
    for args in (dict(setup="53 55 89 f0 50 48 89 fb"),  # initialized RAX may pass a value
                 dict(after="48 8b 0c 24")):           # actual alignment-slot read
        result = elf(**args)[0]
        assert "rsp" in result, result
    for after in ("0f b6 cb", "48 8d 4b 08", "48 8b 4b 10", "48 89 d9 8a d7", "48 0f 44 cb"):
        result = elf(after=after)[0]
        assert "rbx=order" in result, (after, result)
    result = elf(note="1003 ; original invoice copy\n")[0]
    assert "original invoice copy" in result and "rbx=order" in result, result


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(sys.argv[1]).resolve(), Path(tmp))
    print("[PASS] balanced branch frames and saved parameters")
