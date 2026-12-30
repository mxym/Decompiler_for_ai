"""Compact explanations for Win64 saves backed by PE unwind records."""
import struct
import sys
import tempfile
from pathlib import Path

from test_native_callsite import run, text
from test_native_query import program


def check(exe, root):
    path = root/"totals.dll"

    def view(code, unwind, project=""):
        image, _ = program([bytes.fromhex(code)])
        if unwind:
            # The exception directory still covers one 12-byte runtime
            # function. Its UNWIND_INFO follows it in the same section.
            info = bytes.fromhex(unwind)
            pdata = struct.unpack_from("<I", image, 0x98+136)[0]
            struct.pack_into("<I", image, len(image)-4, pdata+12)
            for off in (48, 56):
                struct.pack_into("<I", image, 0x98+240+off, 12+len(info))
            image += info
        path.write_bytes(image)
        return tuple(map(text, run(exe, path, ["explain 1000 60", "explain detail=full 1000 60", "asm func:1000 60"], project)))

    # MSVC commonly locates both SAVE_NONVOL records at the end of
    # SUB RSP even though the two stores precede PUSH RDI.
    home = "48 89 5c 24 08 48 89 74 24 10 57 48 83 ec 20 "
    restore = " 48 8b 74 24 38 48 8b 5c 24 30 48 83 c4 20 5f c3"
    records = "01 0f 06 00 0f 64 07 00 0f 34 06 00 0f 32 0b 70"
    calc = "89 cb 89 d6 8d 04 33"
    code = home + calc + restore
    small, full, raw = view(code, records)
    assert "rsp" not in small and "push" not in small and "pop" not in small, small
    assert "rbx" in small and "rsi" in small, small
    for body in (raw, full):
        assert "rsp" in body and "push" in body and "pop" in body, body
    first, nxt, anchor = run(exe, path, ["explain 1000 1", "next", "asm @1 2"])
    assert "\n".join(map(text, [first, nxt])).splitlines() == small.splitlines()[:2]
    assert first["lines"][0]["rva"] == 0x100f and anchor["lines"][0]["rva"] == 0x1011
    for note in ("1005 ; saved RSI\n", "1016 ; original RSI\n", "101b ; original RBX\n"):
        result = view(code, records, note)[0]
        assert "rsp" in result and note.split("; ")[1].strip() in result, result

    # Three independent copies share the first row and preserve each
    # operand's exact width. The simple pair above keeps both anchors.
    copies = "48 89 cb 48 89 d6 44 89 c7 "
    lines = "rbx=rcx,rsi=rdx,edi=r8d"
    result, detail, asm = view(copies+"44 89 c8 c3", "")
    assert result == lines+"\nreturn r9d", result
    assert "rsi = rdx;\nedi = r8d;" in detail and "mov edi, r8d" in asm
    a, b, c, d = run(exe, path, ["explain 1000 1", "next", "explain 1000 1", "asm @1 3"])
    assert text(a) == lines and text(c) == lines and a["next_skip"] == 1
    assert b["lines"][0]["rva"] == 0x1009 and text(b) == "return r9d"
    assert [item["rva"] for item in d["lines"]] == [0x1000, 0x1003, 0x1006]
    # Keep prior constant substitution across a group and preserve notes.
    small = view("31 c0 "+copies+"66 89 03 89 d8 c3", "")[0]
    assert small.startswith(lines+"\nmem16[rbx]=0\n"), small
    annotated = view(copies+"44 89 c8 c3", "", "1003 ; second input\n")[0]
    assert "second input" in annotated and lines not in annotated, annotated
    # A read or write of the earlier destination, an SP copy, a partial
    # write and a control-flow join each break the sequence.
    for third in ("41 89 db", "44 89 c3", "48 89 e7", "66 44 89 c7"):
        small = view("48 89 cb 48 89 d6 "+third+" 44 89 c8 c3", "")[0]
        assert small.startswith("rbx=rcx\nrsi=rdx\n"), small
    joined = view("85 c9 74 03 "+copies+"44 89 c8 c3", "")[0]
    assert lines not in joined and "\nrsi=rdx\nedi=r8d" in joined, joined
    # Count the old entry rows against the default preview budget. The
    # next page continues immediately after the last displayed row.
    small = view(copies+"ff c1 ff c2 ff c3 ff c7 ff c6 "*3+"89 d8 c3", "")[0]
    a, b = run(exe, path, ["explain entry", "next"])
    assert a["next_skip"] == 10 and text(a)+"\n"+text(b) == small

    # Keep all adjustments when their carry is consumed.
    result = view(home + "89 cb 11 d3 89 d8" + restore, records)[0]
    assert "adc" in result and "rsp" in result and "push" in result and "pop" in result, result
    assert "[rsp" not in result, result
    # Two real returns, each with its own matching restores.
    two = home + "85 c9 74 15 b8 01 00 00 00" + restore + " 89 d0" + restore
    info = records.replace("0f", "13").replace("0b", "0f")
    result = view("f3 0f 1e fa " + two, info, "1000 u32 settled(u32 units, u32 price)\n")[0]
    assert "rsp" not in result and "return 1" in result and "return price" in result, result

    for bad in ("", records.replace("0f 64", "0f 74"), records.replace("0f 34", "0f 64"),
                records.replace("07 00", "08 00"), records.replace("0f 32", "0e 32"),
                records.replace("06 00 0f", "05 00 0f"), records.replace("0b 70", "0b 60")):
        result = view(code, bad)[0]
        assert "[rsp" in result, (bad, result)
    for bad in (code.replace("74 24 38", "74 24 30"), code.replace("48 8b 74", "40 8b 74"),
                code.replace("89 cb", "48 8d 44 24 30 89 cb"),  # slot address escapes
                code.replace("89 cb", "88 4c 24 31 89 cb"),     # partial overwrite
                code.replace("89 cb", "8b 44 24 30 89 cb"),     # extra read
                code.replace("48 83 c4", "89 d8 48 83 c4"),     # read after restore
                two.replace("74 15", "74 0a")):                 # bypass RSI load
        result = view(bad, records)[0]
        assert "[rsp" in result, (bad, result)

    # Even matching unwind data cannot turn a fifth parameter or
    # overlapping home slots into distinct private storage.
    fifth = code.replace("5c 24 08", "5c 24 28").replace("5c 24 30", "5c 24 50")
    overlap = code.replace("74 24 10", "74 24 08").replace("74 24 38", "74 24 30")
    for bad, info in ((fifth, records.replace("34 06", "34 0a")),
                      (overlap, records.replace("64 07", "64 06")),
                      ("89 cb " + code, records.replace("0f", "11").replace("0b", "0d"))):
        result = view(bad, info)[0]
        assert "[rsp" in result, (bad, result)

    # A fifth input and a scalar outgoing argument keep their original
    # addresses and stack adjustments while disjoint saves disappear.
    incoming = view(home + "8b 44 24 50 03 c1" + restore, records)[0]
    assert "[rsp+80]" in incoming and "push" in incoming and "pop" in incoming, incoming
    assert "[rsp+48]" not in incoming and "[rsp+56]" not in incoming, incoming
    wider = home.replace("ec 20", "ec 30") + "48 89 44 24 20 ff d1" + restore.replace(
        "24 38", "24 48").replace("24 30", "24 40").replace("c4 20", "c4 30")
    more = records.replace("64 07", "64 09").replace("34 06", "34 08").replace("0f 32", "0f 52")
    outgoing = view(wider, more)[0]
    assert "[rsp+32]=rax" in outgoing and "[rsp+64]" not in outgoing and "push" in outgoing, outgoing
    for bad in ("48 89 24 24", "48 89 44 24 1f", "8b 44 24 40"):
        result = view(home + bad + restore, records)[0]
        assert "[rsp+48]" in result, result

    # Full aligned low 128-bit saves at both limits of the nonvolatile set.
    prologue = "48 83 ec 28 0f 29 34 24 44 0f 29 7c 24 10 "
    math = "0f 28 f1 44 0f 28 fa f3 41 0f 58 f7 0f 28 c6 "
    epilogue = "0f 28 34 24 44 0f 28 7c 24 10 48 83 c4 28 c3"
    pair = prologue + math + epilogue
    xmm = "01 0e 05 00 0e f8 01 00 08 68 00 00 04 42 00 00"
    small, full, raw = view(pair, xmm)
    assert "rsp" not in small and "xmm6" in small and "xmm15" in small, small
    assert "[rsp" in full and "[rsp" in raw, (full, raw)
    noted = view(pair, xmm, "1008 ; saved XMM15\n")[0]
    assert "[rsp" in noted and "saved XMM15" in noted, noted
    for bad in (pair.replace("0f 28 34", "c5 f8 28 34"),  # VMOVAPS clears upper lanes
                pair.replace("0f 28 34", "f3 0f 10 34"),  # partial read
                pair.replace("0f 28 34", "0f 28 3c"),     # mismatched destination
                pair.replace("48 83 c4", "c5 fc 28 c6 48 83 c4"),  # read YMM6
                pair.replace("0f 28 f1", "c5 fc 77 0f 28 f1"),    # VZEROALL
                pair.replace("0f 28 f1", "ff d0 0f 28 f1")):      # shadow space
        result = view(bad, xmm)[0]
        assert "[rsp" in result, (bad, result)

    # +32 is beyond the shadow space but can overlap an additional
    # stack argument to an unknown target.
    wide = "48 83 ec 38 0f 29 74 24 20 0f 28 f1 ff d0 0f 28 c6 0f 28 74 24 20 48 83 c4 38 c3"
    wide_info = "01 09 03 00 09 68 02 00 04 62 00 00"
    assert "[rsp" in view(wide, wide_info)[0]
    assert "[rsp" not in view(wide.replace("ff d0", ""), wide_info)[0]

    # PUSH RBX and SUB RSP,48 give every stack access the same base
    # 56 bytes below entry. A local copy of RBX is data, not a second save.
    fixed = "53 48 83 ec 30 "
    finish = " 48 83 c4 30 5b c3"
    frame = "01 05 02 00 05 52 01 30"
    fields = "48 89 cb 48 89 5c 24 20 8b 44 24 60 89 44 24 28 03 44 24 28"
    small, full, raw = view(fixed+fields+finish, frame)
    assert "push" not in small and "pop" not in small and "rsp-=" not in small, small
    assert "[rsp+32]=rbx" in small and "[rsp+96]" in small and small.count("[rsp+40]")==2, small
    for body in (full, raw):
        assert "push" in body and "pop" in body, body
    first, page, anchor, complete = run(exe, path, ["explain 1000 1", "next", "asm @1 1", "explain detail=full 1000"])
    assert "rsp=entry.rsp-56" in first["scope"] and "rsp=entry.rsp-56" in page["scope"]
    assert text(first) == "[rsp+32]=rbx=rcx" and first["lines"][0]["rva"] == 0x1005, first
    assert "entry.rsp" not in complete["scope"] and anchor["lines"][0]["rva"] == 0x100d, anchor
    for bad in ("48 89 5c 24 30",  # overwrites the real save
                "48 8b 44 24 2c",  # crosses the save boundary
                "8b 44 24 38",     # return address
                "48 8d 44 24 20",  # address escapes
                "48 89 64 24 20",  # observes the actual RSP
                "8b 44 8c 20"):    # variable index
        result = view(fixed+bad+" 89 d0"+finish, frame)[0]
        assert "push" in result and "pop" in result, (bad, result)
    for issue in ("", "01 05 02 00 05 42 01 30", "01 05 02 00 05 52 01 70"):
        assert "push" in view(fixed+fields+finish, issue)[0]
    # Check the entire vector, not just the first eight bytes. A one-byte
    # write exactly at the end of the allocation also has a fixed address.
    for transfer in ("0f 11 44 24 20 0f 10 4c 24 20", "85 d2 0f 95 44 24 2f"):
        short, full, _ = view(fixed+transfer+" 89 01"+finish, frame)
        assert "[rsp+" in short and "push" not in short and "pop" not in short, short
        assert "push" in full and "pop" in full, full
    for transfer in ("0f 11 44 24 28", "0f 10 44 24 2c", "85 d2 0f 95 44 24 30",
                     "0f a3 54 24 20", "0f 11 44 8c 20"):
        short, _, _ = view(fixed+transfer+" 89 01"+finish, frame)
        assert "push" in short and "pop" in short, short
    assert "push" in view(fixed+fields+finish, frame, "1008 ; local copy\n")[0]
    # Both exits have the same frame, including the conditional load.
    guarded = fixed+"89 11 31 c0 85 d2 74 04 8b 44 24 20"+finish
    small = view(guarded, frame)[0]
    assert "[rsp+32]" in small and "return " in small and "pop" not in small, small

    # A separate runtime function that overwrites incoming status flags
    # can follow a balanced epilogue. Keep the actual jump in the text.
    def tail(callee, restore="48 83 c4 20 5b", offset=0):
        body = bytes.fromhex("53 48 83 ec 20 89 cb 85 db 74 0a "+restore)
        dest = (len(body)+5+6+15)//16*16 + offset
        jump = b"\xe9" + struct.pack("<i",dest-len(body)-5)
        data, _ = program([body+jump+bytes.fromhex("48 83 c4 20 5b c3"),bytes.fromhex(callee)])
        path.write_bytes(data)
        return tuple(map(text,run(exe,path,["explain entry", "explain detail=full entry","asm func:entry"])))
    small,full,raw = tail("83 c1 01 89 c8 c3")
    assert "push" not in small and "rsp" not in small and "jmp +0x1020" in small, small
    assert all("push" in s and "rsp" in s and "pop" in s for s in (full,raw)), (full,raw)
    for negative in (tail("11 d0 c3"), tail("c3"), tail("90 83 c1 01 c3",offset=1),
                     tail("83 c1 01 c3","48 83 c4 18 5b"), tail("83 c1 01 c3","48 83 c4 20 5e")):
        assert "push" in negative[0] and "rsp" in negative[0], negative


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(sys.argv[1]).resolve(), Path(tmp))
    print("[PASS] verified Win64 home and XMM saves")
