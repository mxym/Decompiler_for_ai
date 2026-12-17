"""A single SysV function in two non-contiguous, independently indexed FDEs."""
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

from test_native_elf import image


def framed(rows, writable=False, frame_address=0x2000):
    data = image(0)
    struct.pack_into("<QQQ", data, 24, 0, 64, 0)
    struct.pack_into("<HHHH", data, 56, 4, 0, 0, 0)
    if writable:
        struct.pack_into("<I", data, 64+56+4, 7)
    frame = 12+8*len(rows)
    struct.pack_into("<IIQQQQQQ", data, 64+2*56, 1, 4, 0x300, frame_address, 0, 0x200, 0x200, 4)
    struct.pack_into("<IIQQQQQQ", data, 64+3*56, 0x6474e550, 4, 0x300, frame_address, 0, frame, frame, 4)
    struct.pack_into("<IiI", data, 0x300, 0x3b031b01, frame-4, len(rows))
    cie = bytes.fromhex("01 7a5200 01 78 10 01 1b 0c0708 9001 0000")
    struct.pack_into("<II", data, 0x300+frame, len(cie)+4, 0)
    data[0x308+frame:0x308+frame+len(cie)] = cie
    cursor = frame+8+len(cie)
    for i, (ip, code, cfi) in enumerate(sorted(rows)):
        offset = 0x200+ip-0x1000
        data[offset:offset+len(code)] = code
        program = b"\0"+bytes.fromhex(cfi)
        program += bytes(-len(program) % 4)
        struct.pack_into("<ii", data, 0x30c+i*8, ip-frame_address, cursor)
        struct.pack_into("<IIii", data, 0x300+cursor, 12+len(program), cursor+4-frame,
                         ip-(frame_address+cursor+8), len(code))
        data[0x310+cursor:0x310+cursor+len(program)] = program
        cursor += 16+len(program)
    return data


def pair(reverse=False, change=""):
    hot, cold = (0x1040, 0x1000) if reverse else (0x1000, 0x1040)
    # Save the invoice in RBX. Only a rare arm reads its status and calls
    # the helper. Both paths rejoin at the amount load in the primary FDE.
    head = bytearray.fromhex("53 48 89 fb 85 f6")
    tail = bytearray.fromhex("8b 43 18 85 c0 74 05 e8")
    tail += struct.pack("<i", 0x1070-(cold+12))
    prologue = "41 0e10 8302"
    inherited = "0e10 8302"
    if change == "rbp":
        head[0] = 0x55
        head[1:4] = bytes.fromhex("48 89 e5")
        prologue = "41 0e10 8602 43 0d06"
        inherited = "0c0610 8602"
    if change == "call":
        head += b"\x90\xe8"
    else:
        head += b"\x0f\x84"
    head += struct.pack("<i", cold+(change == "middle")-hot-12)
    if change == "calls":
        head += jump(b"\xe8", hot+12, 0x1020)
        head += jump(b"\xe8", hot+17, 0x1070)
    head += bytes.fromhex("8b 47 14 5d c3" if change == "rbp" else "8b 43 14 5b c3")
    tail += b"\xe9"+struct.pack("<i", hot+12+(change == "bad-join")-cold-17)
    if change == "unreachable":
        tail[:2] = b"\x0f\x0b"
    if change == "opaque":
        tail[7:12] = bytes.fromhex("ff e2 90 90 90")
    if change == "clobber":
        tail[:3] = bytes.fromhex("48 89 f3")
    if change == "stack":
        inherited = "0e18 8302"
    if change == "saved":
        inherited = "0e10 8602"
    if change == "join-cfa":
        inherited += " 4c 0e18"
    if change == "restore":
        tail[3:5] = b"\x50\x58"
        inherited += " 0a 44 0e18 41 0b"
    if change == "malformed":
        inherited = "0e 80808080"
    if change == "restore-underflow":
        inherited += " 0b"
    if change == "ordinary":
        inherited = ""
    if change == "cfi-middle":
        prologue = "42 0e10 8302"
    return hot, cold, framed([(hot, head, prologue), (cold, tail, inherited),
                              (0x1020, b"\xc3", ""), (0x1070, b"\xc3", "")], change == "writable")


def jump(op, at, target):
    return op+struct.pack("<i", target-at-len(op)-4)


def switched(reverse):
    hot, cold = (0x1040, 0x1000) if reverse else (0x1000, 0x1040)
    # The FDE's first arm terminates before the indexed jump and is
    # unreachable from the main routine. A standalone lookup must find
    # the actual owning function without using an earlier session query.
    head = bytes.fromhex("53 48 89 fb 85 f6")+jump(b"\x0f\x84", hot+6, cold+4)
    head += bytes.fromhex("8b 43 14 5b c3")
    tail = bytes.fromhex("0f 0b 90 90 8b 43 18 83 f8 03")+jump(b"\x0f\x87", cold+10, hot+12)
    tail += bytes.fromhex("ff 24 c5 00 21 00 00 90")
    for disp in (0x1c, 0x20, 0x24):
        tail += bytes([0x8b, 0x43, disp])
        tail += jump(b"\xe9", cold+len(tail), hot+15)
    data = framed([(hot, head, "41 0e10 8302"), (cold, tail, "0e10 8302")])
    cases = [cold+24, cold+32, cold+24, cold+40]
    struct.pack_into("<4Q", data, 0x400, *cases)
    return hot, cold, data, cases


def guarded(reverse, change):
    # Check in the main function, materialize the selector in a different
    # register in the cold part. A second arm proves the shared continuation
    # without assuming that any of the table's entries are valid.
    hot, cold = (0x1040, 0x1000) if reverse else (0x1000, 0x1040)
    head = bytes.fromhex("53 48 89 fb 85 d2")+jump(b"\x0f\x84", hot+6, cold+48)
    helper = []
    if change == "bypass":
        head += jump(b"\x0f\x88", hot+len(head), cold+4)
    if change in ("closed", "returns", "closed-copy", "returns-copy"):
        # Only the separately checked branch can reach this dispatch when
        # the other predecessor ends in a closed callee. Keep the listing
        # of the call and both incoming branches in either case.
        head += jump(b"\x0f\x88", hot+len(head), cold+4)
        copy = jump(b"\xe8", cold+4, 0x1078)
        if change.endswith("-copy"):
            head += bytes.fromhex("66 83 fe 03 77 05")
            head += jump(b"\xe9", hot+len(head), cold+9)
            copy += bytes.fromhex("0f b7 c6")
        else:
            head += bytes.fromhex("89 f0 83 f8 03")
            head += jump(b"\x0f\x86", hot+len(head), cold+9)
        helper = [(0x1078, b"\xeb\xfe" if change.startswith("closed") else b"\xc3", "")]
    elif change == "relay":
        head += bytes.fromhex("83 fe 03 77 05")
        head += jump(b"\xe9", hot+len(head), cold+4)
        copy = bytes.fromhex("89 f0")
    else:
        head += bytes.fromhex("66 83 fe 03")
        head += jump(b"\x0f\x86", hot+len(head), cold+4)
        copy = bytes.fromhex("0f b7 c7" if change == "wrong" else "0f b7 c6")
    join = hot+len(head)
    head += bytes.fromhex("8b 43 14 5b c3")
    tail = bytes.fromhex("0f 0b 90 90")+copy
    site = cold+len(tail)
    tail += bytes.fromhex("ff 24 c5 00 21 00 00")
    tail = tail.ljust(24, b"\x90")
    for disp in (0x1c, 0x20, 0x24):
        tail += bytes([0x8b, 0x43, disp])
        tail += jump(b"\xe9", cold+len(tail), join+3)
    tail += jump(b"\xe9", cold+len(tail), join)
    data = framed([(hot, head, "41 0e10 8302"), (cold, tail, "0e10 8302"), *helper])
    cases = [cold+24, cold+32, cold+24, cold+40]
    if change == "main":
        cases = [join, join+3, join, join+3]
    struct.pack_into("<4Q", data, 0x400, *cases)
    return hot, site, data, cases


def tail_switch(change):
    # The selected case passes two stack arguments. Its tail jump must
    # discard them and the local slot, then restore both saved registers.
    # A recursive call starts a separate invocation at the main prologue.
    hot, cold = 0x1040, 0x1000
    head = bytes.fromhex("53 31 c0 55 48 89 fd 48 83 ec 08 85 d2")
    head += jump(b"\x0f\x84", hot+len(head), cold+56)
    head += bytes.fromhex("83 fe 03")
    head += jump(b"\x0f\x86", hot+len(head), cold+4)
    join = hot+len(head)
    head += bytes.fromhex("31 c0 48 83 c4 08 5d 5b c3")
    prologue = "41 0e10 8302 43 0e18 8603 47 0e20 57 0e18 41 0e10 c6 41 0e08 c3"
    tail = bytes.fromhex("0f 0b 90 90 89 f0 ff 24 c5 00 21 00 00 90 90 90")
    events = []
    def emit(code, cfi=""):
        nonlocal tail
        tail += bytes.fromhex(code)
        if cfi:
            events.append((len(tail), cfi))
    emit("6a 00", "0e28")
    emit("56", "0e30")
    tail += jump(b"\xe8", cold+len(tail), hot if change == "recursive" else 0x1070)
    if change == "skip":
        emit("74 01")
    if change == "add":
        emit("48 83 c4 10", "0e20")
    else:
        emit("5a", "0e28")
        if change != "short":
            emit("59", "0e20")
    emit("41 5a" if change == "discard" else "48 83 c4 08", "0e18")
    emit("ba 01 00 00 00")
    emit("5b" if change == "swapped" else "5d", "0e10 c6")
    if change == "args":
        emit("0f b6 f2 83 e6 07 8d 74 36 10 83 c7 11")
    else:
        emit("31 ed" if change == "overwrite" else "31 c0")
    emit("5d" if change == "swapped" else "5b", "0e08 c3")
    tail += jump(b"\xe9", cold+len(tail), 0x1078)
    tail = tail.ljust(56, b"\x90")+jump(b"\xe9", cold+56, join)
    inherited = "0e20 8302 8603 0a"
    prev = 0
    for off, rule in events+[(56, "0b")]:
        inherited += f" {0x40+off-prev:02x} {rule}"
        prev = off
    data = framed([(hot, head, prologue), (cold, tail, inherited),
                   (0x1070, b"\xc3", ""), (0x1078, b"\xc3", "")])
    cases = [cold+16, join, cold+16, join]
    struct.pack_into("<4Q", data, 0x400, *cases)
    return hot, cold+6, data, cases


def loop(change, helper=None, reverse=True):
    # The back edge can retain RBX, copy it through RCX, or switch to
    # another object. Reading it before the first update does not prove
    # its provenance on subsequent iterations.
    hot, cold = (0x1040, 0x1000) if reverse else (0x1000, 0x1040)
    head = bytes.fromhex("53 48 89 fb 8b 43 14 85 c0")+jump(b"\x0f\x84", hot+9, cold)+b"\x5b\xc3"
    tail = bytes.fromhex("8b 43 18 "+change)
    rows = []
    if helper:
        tail += jump(b"\xe8", cold+len(tail), 0x1070)
        rows.append((0x1070, bytes.fromhex(helper), ""))
    tail += jump(b"\xe9", cold+len(tail), hot+4)
    return hot, framed([(hot, head, "41 0e10 8302"), (cold, tail, "0e10 8302"), *rows])


def first_visit(prefix="48 89 fb", test="8b 43 14 85 c0", step="48 8b 5b 18", after="5b c3"):
    # Save RBX, enter the loop, and follow the next pointer until a match.
    start = b"\x53"+bytes.fromhex(prefix)
    body, update = bytes.fromhex(test), bytes.fromhex(step)
    skip = bytes([0x74, len(update)+2])
    again = bytes([0xeb, 256-len(body)-len(update)-4])
    code = start+body+skip+update+again+bytes.fromhex(after)
    return framed([(0x1000, code, "41 0e10 8302")])


def delegated(version):
    # The direct helper dereferences RDI and also reads its second input.
    # Only the first is explicitly set up for this call.
    hot = bytes.fromhex("50 85 d2 74 05 8b 47 0c 59 c3")
    copy = bytes.fromhex({
        "copy": "48 89 f7", "partial": "89 f7", "clobber": "48 89 f7 40 b7 00",
        "none": "90", "biased": "48 89 f7 48 83 c7 08", "nested": "48 8b 7e 08",
        "second-test": "48 89 f7 85 d2 75 05", "rejoin": "48 89 f7", "fallthrough": "48 89 f7",
        "shared": "48 89 f7", "restore": "4c 89 c7", "replaced": "48 89 f7 48 8d 3a"
    }[version])
    if version == "shared":
        hot = bytes.fromhex("50 85 d2 74 03 8b 47 0c")
    if version == "restore":
        hot = bytes.fromhex("50 49 89 f8 85 d2 74 05 8b 47 0c 59 c3")
    if version == "rejoin":
        hot = bytes.fromhex("50 85 d2 74 05 8b 47 0c eb 03")
    if version == "fallthrough":
        hot = bytes.fromhex("50 85 d2 74 0a")
    data = hot+copy+b"\xe8"+struct.pack("<i", 0x20-len(hot)-len(copy)-5)+b"\x59\xc3"
    if version == "fallthrough":
        data += bytes.fromhex("8b 47 0c 59 c3")
    return framed([(0x1000, data, "41 0e10"),
                   (0x1020, bytes.fromhex("8b 47 14 03 46 18 c3"), "")], frame_address=0x4000)


def through_helper(version):
    # The caller passes an interior address from its second argument.
    # The helper's RDI and all of its displacements must be remapped.
    root = bytes.fromhex("48 89 f7 48 83 c7 10")
    caller = root+jump(b"\xe9", 0x1000+len(root), 0x1020)
    if version == "loop":
        child = bytes.fromhex("8b 47 14 85 c0 74 06 48 8b 7f 18 eb f3 c3")
    elif version == "open":
        child = bytes.fromhex("ff e1")
    elif version == "empty":
        child = b"\xc3"
    else:
        child = bytes.fromhex("8b 47 14 83 f8 02 77 13 ff 24 c5 00 21 00 00")
        child += bytes.fromhex("8b 47 18 c3 8b 47 1c c3 8b 47 20 c3 31 c0 c3")
    data = framed([(0x1000, caller, ""), (0x1020, child, "")])
    struct.pack_into("<3Q", data, 0x400, 0x102f, 0x1033, 0x1037)
    return data


def check_delegated(query):
    for name, expected in [
        ("loop", [(0x1020, "arg2+0x24 read32 (first pass)"),
                  (0x1027, "arg2+0x28 read64 (first pass)")]),
        ("switch", [(0x1020, "arg2+0x24 read32"), (0x102f, "arg2+0x28 read32"),
                    (0x1033, "arg2+0x2c read32"), (0x1037, "arg2+0x30 read32")]),
        ("open", []), ("empty", []),
    ]:
        data = through_helper(name)
        result, local, again = query(data, "fields 1000", "fields 1020", "fields 1000")
        assert [(r["rva"], r["text"]) for r in result["lines"]] == expected, result
        assert ("partial: callee unresolved indirect jump" in result["scope"]) == (name == "open"), result
        assert result == again and [v["rva"] for v in local["lines"]] == [k for k, _ in expected]
        if expected:
            assert "via +0x1020 at +0x1007" in result["scope"]
            assert all(v["text"].startswith("arg1+") for v in local["lines"])

    # A helper with first-visit evidence must not push the ordinary
    # accesses in a later helper off the first page.
    caller = bytes.fromhex("85 d2 74 05")+jump(b"\xe9", 0x1004, 0x1020)+jump(b"\xe9", 0x1009, 0x1040)
    data = framed([(0x1000, caller, ""),
                   (0x1020, bytes.fromhex("8b 47 14 85 c0 74 06 48 8b 7f 18 eb f3 c3"), ""),
                   (0x1040, bytes.fromhex("8b 47 28 c3"), "")])
    *pages, full = query(data, "fields 1000 1", "next", "next", "fields 1000 32")
    assert [(r["rva"], r["text"]) for r in full["lines"]] == [
        (0x1040, "arg1+0x28 read32 via +0x1009"),
        (0x1020, "arg1+0x14 read32 (first pass) via +0x1004"),
        (0x1027, "arg1+0x18 read64 (first pass) via +0x1004")], full
    assert [r for page in pages for r in page["lines"]] == full["lines"], pages

    for version, site in (("copy", 0x100d), ("fallthrough", 0x1008)):
        data = delegated(version)
        result, raw, again = query(data, "fields 1000", "asm @2 1", "fields 1000")
        assert [v["text"] for v in result["lines"]] == [
            "arg1+0xc read32", f"arg2+0x14 read32 via +0x{site:x}"], result
        assert "possible callee accesses" in result["scope"] and result == again
        assert result["lines"][1]["rva"] == raw["lines"][0]["rva"] == 0x1020, raw

    result, = query(delegated("restore"), "fields 1000")
    assert [v["text"] for v in result["lines"]] == [
        "arg1+0xc read32", "arg1+0x14 read32 via +0x1010"], result

    for change in ("none", "partial", "biased", "nested", "clobber", "second-test", "rejoin",
                   "shared", "replaced"):
        result, = query(delegated(change), "fields 1000")
        assert "arg1+0xc read32" in str(result) and "via" not in str(result), (change, result)

    # A single bounded helper can spend the whole current budget. Once
    # the total is exhausted, keep the local access and qualify coverage.
    for count, fits in ((400, True), (1023, True), (4094, True), (4095, False)):
        data = delegated("copy")
        helper = b"\x90"*count+bytes.fromhex("8b 47 14 c3")
        text = data[0x200:0x220]+helper
        struct.pack_into("<Q", data, 64+56+8, len(data))
        struct.pack_into("<QQ", data, 64+56+32, len(text), len(text))
        second, = struct.unpack_from("<i", data, 0x318)
        struct.pack_into("<I", data, 0x300+second+12, len(helper))
        data.extend(text)
        result, = query(data, "fields 1000")
        assert result["lines"][0]["text"] == "arg1+0xc read32", result
        assert ("callee budget" in result["scope"]) != fits, result
        assert (len(result["lines"]) == 2) == fits, result
        if fits:
            assert result["lines"][1]["rva"] == 0x1020+count, result


def check_first_visit(query):
    commands = [f"{name} rva:1000 64" for name in ("explain", "decompile", "calls", "function-asm")]
    fields = "fields rva:1000 64"
    data = first_visit()
    page, *after = query(data, fields, *commands)
    *before, last = query(data, *commands, fields)
    assert before == after and page == last, (page, last)
    assert [(v["rva"], v["text"]) for v in page["lines"]] == [
        (0x1004, "arg1+0x14 read32 (first pass)"), (0x100b, "arg1+0x18 read64 (first pass)")], page
    small, more, raw = query(data, "fields rva:1000 1", "next", "asm @1 1")
    assert small["lines"]+more["lines"] == page["lines"] and raw["lines"][0]["rva"] == 0x100b, raw

    def rows(data):
        result, = query(data, fields)
        return [v["text"] for v in result["lines"]]

    # The same read is already unconditional on the loop-carried pointer.
    assert rows(first_visit(step="90")) == ["arg1+0x14 read32"]
    assert rows(first_visit(test="f6 43 0c 80", step="48 89 f3")) == [
        "arg1+0xc read8 test mask 0x80 (first pass)"]
    assert rows(first_visit(prefix="0f b6 47 14 48 89 fb", test="80 43 14 01")) == [
        "arg1+0x14 read8 zero-extended to 32", "arg1+0x14 write8 (first pass)",
        "arg1+0x18 read64 (first pass)"]
    # The function entry itself can be a natural loop header.
    data = bytes.fromhex("4c 8b 4f 10 41 8b 41 04 85 c0 74 06 48 8b 7f 08 eb ee c3")
    assert rows(framed([(0x1000, data, "")])) == [
        "arg1+0x10 read64 ptr (first pass)", "*(arg1+0x10)+0x4 read32 (first pass)",
        "arg1+0x8 read64 (first pass)"]

    for data in [
        first_visit(prefix="48 89 fb 85 d2 74 03 48 89 f3"),  # conflicting inputs before the loop
        first_visit(prefix="48 89 fb 85 d2 74 07"),  # second entry into the loop
        first_visit(test="ff d0 8b 43 14 85 c0"),  # unknown callee in the loop
        first_visit(after="5b ff e1"),  # open transfer
    ]:
        assert not any("first pass" in s for s in rows(data)), rows(data)

    # A second entry into a separate cycle must keep both incoming states
    # there, without losing a provable first visit in the earlier loop.
    data = first_visit(after="48 89 f3 85 d2 74 07 8b 43 34 85 c0 74 06 48 8b 5b 38 eb f3 5b c3")
    assert rows(data) == [v["text"] for v in page["lines"]], rows(data)


def run(exe, directory):
    path = directory/"invoice"
    os.environ["DFA_CACHE"] = str(directory/"cache")

    def query(data, *commands):
        path.write_bytes(data)
        result = subprocess.check_output([exe, path, "--session", "--gpu=off"],
            input=("\n".join(commands)+"\n").encode(), timeout=20)
        answers = list(map(json.loads, result.splitlines()))
        assert len(answers) == len(commands)
        return answers

    check_first_visit(query)
    check_delegated(query)
    for reverse in (False, True):
        for change in ("", "rbp", "restore", "clobber", "opaque", "call", "unreachable", "middle",
                       "bad-join", "stack", "saved", "join-cfa", "ordinary", "malformed",
                       "restore-underflow", "cfi-middle", "writable"):
            hot, cold, data = pair(reverse, change)
            body, asm, calls, fields = query(data, *(f"{cmd} rva:{hot:x} 64"
                for cmd in ("explain", "function-asm", "calls", "fields")))
            accepted = change in ("", "rbp", "restore", "clobber", "opaque")
            addresses = {row["rva"] for row in asm["lines"]}
            assert (cold in addresses) == accepted, (change, asm)
            assert hot in addresses and 0x1020 not in addresses and 0x1070 not in addresses, asm
            assert (cold+7 in [r["rva"] for r in calls["lines"]]) == (accepted and change != "opaque"), calls
            assert ("unresolved indirect jump" in asm["scope"]) == (change == "opaque"), asm
            if accepted:
                assert hot <= body["lines"][0]["rva"] < hot+17, body
            if change in ("", "restore"):
                assert {r["text"] for r in fields["lines"]} == {"arg1+0x14 read32", "arg1+0x18 read32"}, fields
            elif change == "clobber":
                assert "arg1+0x14" not in str(fields), fields

        hot, cold, data = pair(reverse, "calls")
        first, second, raw, both = query(data, f"calls rva:{hot:x} 1", "next",
            f"function-asm rva:{hot:x} 64", f"calls rva:{hot:x} 64")
        assert first["lines"]+second["lines"] == both["lines"], (first, second, both)
        assert [v["rva"] for v in both["lines"]] == [hot+12, hot+17], both
        assert "x2" in both["lines"][1]["text"], both
        assert {v["rva"] for v in raw["lines"] if v["text"].startswith("call ")} == {hot+12, hot+17, cold+7}
        _, after = query(data, f"explain rva:{hot:x}", f"calls rva:{hot:x} 64")
        assert after == both, (after, both)

        hot, cold, data, cases = switched(reverse)
        site = cold+16
        cmd = f"explain rva:{site:x}"
        page, arm, asm, refs, fields, again = query(data, cmd+"[*] 8", cmd+"[3] 8",
            f"function-asm rva:{hot:x} 64", f"xref {cases[0]:x}", f"fields rva:{hot:x} 32", cmd+"[*] 8")
        assert [r["rva"] for r in page["lines"]] == cases and again == page, (page, again)
        assert arm["lines"][0]["rva"] == cases[3], arm
        addresses = [r["rva"] for r in asm["lines"]]
        assert set(cases) <= set(addresses) and cold not in addresses and len(addresses) == len(set(addresses)), asm
        assert [r["rva"] for r in refs["lines"]] == [site], refs
        assert "arg1+0x24 read32" in str(fields), fields
        single, = query(data, cmd+"[1] 8")
        assert single["lines"][0]["rva"] == cases[1], single
        for at, valid in ((cold+4, True), (cases[1], True), (cold, False), (cold+5, False)):
            fragment = subprocess.run([exe, path, f"--explain={hot:x}", f"--from={at:x}",
                "--native-limit=4", "--gpu=off"], capture_output=True, timeout=20)
            if valid:
                assert fragment.returncode == 0 and f"+0x{at:x}".encode() in fragment.stdout, fragment
            else:
                assert fragment.returncode == 3 and b"--from" in fragment.stderr, fragment

        for change in ("", "relay", "main", "wrong", "bypass", "closed", "returns", "closed-copy", "returns-copy"):
            hot, site, data, cases = guarded(reverse, change)
            cmd = f"explain rva:{site:x}[*] 8"
            page, asm, again, xref = query(data, cmd, f"function-asm rva:{hot:x} 64", cmd, f"xref {cases[0]:x}")
            assert page == again, (change, page, again)
            assert site in [r["rva"] for r in asm["lines"]], (change, asm)
            confirmed = change not in ("wrong", "bypass", "returns", "returns-copy")
            assert (site in [v["rva"] for v in xref["lines"]]) == confirmed, xref
            if change in ("closed", "returns", "closed-copy", "returns-copy"):
                expected = site-(8 if change.endswith("-copy") else 5)
                assert any(r["rva"] == expected and r["text"].startswith("call ") for r in asm["lines"]), asm
            if not confirmed:
                assert not page.get("lines"), (change, page)
            else:
                assert [r["rva"] for r in page.get("lines", [])] == cases, (change, page, asm)

        for change, helper, stable in [
            ("", "", True), ("48 89 d9 48 89 cb", "", True), ("", "90 c3", True),
            ("48 89 f3", "", False), ("b3 00", "", False), ("48 8b 5b 08", "", False),
            ("48 0f 44 de", "", False), ("ff d0", "", False), ("", "48 89 f3 c3", False),
        ]:
            hot, data = loop(change, helper, reverse)
            fields, = query(data, f"fields rva:{hot:x} 64")
            for offset in (0x14, 0x18):
                assert any(r["text"] == f"arg1+0x{offset:x} read32"
                           for r in fields["lines"]) == stable, (change, helper, fields)
            if change == "48 89 f3" and not helper:
                assert [(r["rva"], r["text"]) for r in fields["lines"]] == [
                    (hot+4, "arg1+0x14 read32 (first pass)"),
                    (0x1000 if reverse else 0x1040, "arg1+0x18 read32 (first pass)")], fields

    for change in ("", "add", "discard", "recursive", "args", "skip", "short", "swapped", "overwrite"):
        hot, site, data, cases = tail_switch(change)
        body, calls, asm, fields, slots = query(data, *(f"{cmd} rva:{hot:x} 64"
            for cmd in ("explain", "calls", "function-asm", "fields")), f"explain rva:{site:x}[*] 8")
        confident = change in ("", "add", "discard", "recursive", "args")
        assert [x["rva"] for x in slots["lines"]] == cases, (change, slots)
        assert slots["scope"].startswith("switch;") == confident, (change, slots)
        for page in (body, calls, asm, fields):
            assert ("partial:" not in page["scope"]) == confident, (change, page)
        raw, first, again = query(data, f"calls rva:{hot:x} 64", f"fields rva:{hot:x} 64",
                                  f"explain rva:{hot:x} 64")
        assert (raw, first, again) == (calls, fields, body), change


def literal_out_fixture(case):
    q = bytes.fromhex("48 83 ec 18")
    ptr = bytes.fromhex("48 8d 7c 24 04" if case != "unknown_base" else "0f 1f 44 00 00")
    leaf_at = 0x1070 if case == "saturated" else 0x1040
    def call(target):
        return b"\xe8"+struct.pack("<i",target-(0x1000+len(q)+5))
    for _ in range(9 if case == "saturated" else 1):
        q += ptr
        q += call(leaf_at)
    if case == "unknown_second": q += call(0x1060)
    if case == "partial_post": q += bytes.fromhex("c6 44 24 05 7e")
    if case == "warm_classification": q += bytes.fromhex("66 0f 6e 44 24 04")
    wide = case == "imm32_sign_to_m64"
    reload = 0x1000+len(q)
    q += bytes.fromhex("48 8b 44 24 04" if wide else "8b 44 24 04")
    use = 0x1000+len(q)
    q += bytes.fromhex("48 83 c4 18 c3")
    write = bytes.fromhex("c7 07 28 4f 00 00")
    if case == "partial": write=bytes.fromhex("66 c7 07 28 4f")
    if case == "conditional": write=bytes.fromhex("85 f6 74 06")+write
    if case == "another_alias":write += bytes.fromhex("c7 06 4d 00 00 00")
    if case == "different_slots":write += bytes.fromhex("c7 47 08 4d 00 00 00")
    if wide: write=bytes.fromhex("48 c7 07 ff ff ff ff")
    leaf = bytes.fromhex("f3 0f 1e fa")+write+bytes.fromhex("31 c0 c3")
    bodies = [(0x1000,q,""),(leaf_at,leaf,"")]
    if case == "unknown_second":
        bodies.append((0x1060,bytes.fromhex("c7 06 4d 00 00 00 31 c0 c3"),""))
    return framed(bodies),use,reload,"rax" if wide else "eax"
OUT_UNRESOLVED = "known predecessor path; assumes SysV call frame; stack value unresolved"
OUT_FRAME = "known predecessor path; assumes SysV call frame"
def literal_out_answer(read,reg,producer=None,value="4f28"):
    text = f"mov {reg}, [rsp+0x04]"
    if producer is not None: text += f" ; loaded value=0x{value} from callee store +0x{producer:x}"
    return {"lines":[{"rva":read,"text":text}],"limited":False,"scope":OUT_UNRESOLVED if producer is None else OUT_FRAME}

def check_literal_out_store(exe, tmp):
    cases = ("exact", "partial", "conditional", "another_alias", "unknown_base", "unknown_second",
             "imm32_sign_to_m64", "partial_post", "different_slots", "warm_classification", "saturated")
    for case in cases:
        data, use, reload, reg = literal_out_fixture(case)
        path = tmp / "literal-out-store.elf"
        path.write_bytes(data)
        positive = case in ("exact", "imm32_sign_to_m64", "warm_classification")
        want = literal_out_answer(reload, reg, 0x1044 if positive else None,
                                  "ffffffffffffffff" if reg == "rax" else "4f28")

        def query(*args, commands=None):
            result = subprocess.run([exe, path, *args, "--gpu=off"], check=True,
                                    input=commands, capture_output=True, timeout=20)
            assert not result.stderr, (case, args, result.stderr)
            return [json.loads(line) for line in result.stdout.splitlines()]

        cold, = query(f"--origin={use:x},{reg}", "--json")
        assert cold == want, (case, cold, want)
        if case not in ("exact", "warm_classification"):
            continue
        # Check both normal Explain warming and the older stack classifier:
        # a first XMM stack Origin bypasses the new GPR producer receipt.
        warm = "explain 1000" if case == "exact" else f"origin {reload:x},xmm0"
        commands = f"{warm}\norigin {use:x},{reg}\norigin {use:x},{reg}\n".encode()
        for mode in ("--session", "--session-compact"):
            initial, first, again = query(mode, commands=commands)
            if case == "warm_classification":
                assert "stack value unresolved" in initial.get("scope", ""), initial
            previous = initial
            for observed in (first, again):
                if observed.get("scope_ref") == "prev":
                    assert observed.pop("scope_ref") == "prev" and "scope" not in observed, observed
                    observed["scope"] = previous["scope"]
                previous = observed
                assert observed == cold, (case, mode, observed, cold)


def check_inline_operand_reads(exe, tmp):
    # Both callers use one exact, unnamed SysV helper while their pointer
    # sources differ. The helper has three distinct signed byte reads.
    positive = bytes.fromhex("0f be 07 0f be 57 01 c1 e2 08 09 d0 "
                             "0f be 57 02 c1 e2 10 09 d0 c3")
    # The first two reads build only bits 32-63. The final OR writes EAX
    # and kills those bits even though the earlier OR physically read RAX.
    discarded = bytes.fromhex("48 0f be 07 48 c1 e0 20 48 0f be 57 01 48 c1 e2 20 "
                              "48 09 d0 0f be 57 02 09 d0 c3")
    starts = (0x1000, 0x1018, 0x1030)
    targets = (0x1048, 0x1048, 0x1060)
    rows = [(0x1048, positive, ""), (0x1060, discarded, "")]
    for i, (start,target) in enumerate(zip(starts,targets)):
        pre = bytes.fromhex("48 83 ec 08") + bytes.fromhex("48 89 d7" if i == 1 else "48 89 f7")
        code = pre + jump(b"\xe8", start+len(pre), target) + bytes.fromhex("85 c0 48 83 c4 08 c3")
        rows.append((start,code,""))
    path = tmp / "inline-operand-reads.elf"
    path.write_bytes(framed(rows))

    commands = [f"origin {start+12:x},eax" for start in starts]
    def query(order, mode):
        r = subprocess.run([exe,path,mode,"--json","--gpu=off"], check=True,
                           input=("\n".join(commands[i] for i in order)+"\n").encode(),
                           capture_output=True, timeout=20)
        assert not r.stderr, r.stderr
        return [json.loads(x) for x in r.stdout.splitlines()]

    normal = query((0,1,2), "--session")
    for i, result in enumerate(normal):
        assert result["lines"][0]["rva"]==starts[i]+7 and not result["limited"], result
        assert f"entry {('rdx' if i==1 else 'rsi')}" in str(result), result
        extra = [row for row in result["lines"] if row["text"].startswith("callee operand: ")]
        if i==2:
            assert not extra and "partial callee inputs" in result["scope"], result
            assert not ({0x1060,0x1068} & {row["rva"] for row in result["lines"]}), result
        else:
            assert [row["rva"] for row in extra]==[0x1048,0x104b], result
            assert [row["text"] for row in extra]==[
                "callee operand: movsx eax, mem8[rdi]",
                "callee operand: movsx edx, mem8[rdi+0x1]",
            ], result
            assert 0x1054 in {row["rva"] for row in result["lines"]}, result
    assert query((2,1,0), "--session")[::-1] == normal
    assert [r["lines"] for r in query((1,0,2), "--session-compact")] == [normal[i]["lines"] for i in (1,0,2)]


def check_paid_rhs_base(exe, tmp):
    # Same short unnamed getter, different actual RHS base definitions.
    # Neither the base source load nor its memory can be replayed at CALL.
    target = 0x1068
    rows = [(target, bytes.fromhex("f3 0f 1e fa 48 8b 47 60 c3"), "")]
    cases = []
    for i, start in enumerate((0x1000, 0x1018, 0x1030, 0x1048)):
        disp = 0x20+i*8
        pre = bytes.fromhex(f"53 48 8b 5f {disp:02x} 48 89 f7")
        if i==2:  # Partial alias write invalidates the older full RBX writer.
            pre += bytes.fromhex("b3 38")
        if i==3:  # The original lhs has to cross a second call.
            pre += jump(b"\xe8", start+len(pre), target)+bytes.fromhex("48 89 c7")
        call = start+len(pre)
        code = pre+jump(b"\xe8", call, target)+bytes.fromhex("48 2b 03 5b c3")
        rows.append((start, code, "41 0e10 8302"))
        cases.append((start, call, disp))
    path = tmp / "paid-rhs-origin.elf"
    path.write_bytes(framed(rows))
    commands = [f"origin {call+8:x},rax" for _,call,_ in cases]

    def batch(order, mode):
        p = subprocess.run([exe,path,mode,"--json","--gpu=off"], check=True,
                           input=("\n".join(commands[i] for i in order)+"\n").encode(),
                           capture_output=True, timeout=20)
        assert not p.stderr,p.stderr
        return [json.loads(x) for x in p.stdout.splitlines()]

    normal = batch(range(4), "--session")
    assert len(normal)==4
    for i,(result,(start,call,disp)) in enumerate(zip(normal,cases)):
        assert not result["limited"]
        assert result["lines"][0]["rva"]==call+5 and result["lines"][1]["rva"]==call, result
        extras = [r for r in result["lines"] if r["text"].startswith("rhs base: ")]
        if i>=2:
            assert not extras,result
        else:
            assert len(extras)==1 and extras[0]["rva"]==start+1, result
            assert extras[0]["text"]==f"rhs base: mov rbx, [rdi+0x{disp:x}]", result
    assert batch(reversed(range(4)), "--session")[::-1]==normal
    assert [r["lines"] for r in batch((1,0,2,3), "--session-compact")] == [normal[i]["lines"] for i in (1,0,2,3)]


def check_one_paid_return_arm(exe, tmp):
    caller, helper, child = 0x1000, 0x1040, 0x1060
    front = bytes.fromhex("48 83 ec 08") + jump(b"\xe8", caller+4, helper)
    # A branch can enter at the query without executing the adjacent CALL.
    bypass = bytes.fromhex("48 83 ec 08 85 ff 74 05") + jump(b"\xe8", caller+8, helper)
    probe = bytes.fromhex("85 c0 48 83 c4 08 c3")
    guard = bytes.fromhex("85 ff 74 06")
    first = bytes.fromhex("b8 01 00 00 00 c3")
    second = bytes.fromhex("b8 03 00 00 00 c3")
    tail = jump(b"\xe9", helper+10, child)
    # Six bytes, like the accepted first arm.
    first_reject = jump(b"\xe8", helper+4, child) + b"\xc3"
    cases = [
        (front, guard+first+tail, "partial"),
        (front, guard+first_reject+second, "reject"),
        (front, guard+first+second, "complete"),
        (bypass, guard+first+tail, "alternate entry"),
    ]
    for prefix, callee, case in cases:
        path = tmp / ("return-arm-"+case.replace(" ", "-")+".elf")
        path.write_bytes(framed([(caller,prefix+probe,""),(helper,callee,""),(child,first,"")]))
        command=f"origin {caller+len(prefix):x},eax\n"
        for mode in ("--session", "--session-compact"):
            result = subprocess.run([exe,path,mode,"--json","--gpu=off"], input=command.encode(),
                                    capture_output=True, check=True, timeout=20)
            assert not result.stderr, result.stderr
            reply=json.loads(result.stdout)
            rows=reply["lines"]
            assert not reply["limited"], reply
            partial="other paths not proved to return"
            if case=="partial":
                assert partial in reply["scope"] and "callee result unresolved" in reply["scope"], reply
                assert [row["rva"] for row in rows]==[caller+4,helper+2,helper+4], reply
                assert "SysV return register" in rows[0]["text"], reply
                assert "return if +0x1042 fall-through:" in rows[2]["text"], reply
            else:
                assert partial not in reply["scope"], reply
                if case=="complete":
                    assert "conditional return candidates" in reply["scope"], reply
                    assert {helper+4,helper+10}<={row["rva"] for row in rows}, reply
                elif case=="reject":
                    assert [row["rva"] for row in rows]==[caller+4], reply
                    assert "callee result unresolved" in reply["scope"], reply
                else:
                    assert all(row["rva"] not in (helper+2,helper+4) for row in rows), reply


def check_joined_call_operand(exe, tmp):
    # The common predecessor itself merges. The old whole-path replay is
    # unavailable, but both reaching m32 writes to EDI are independent.
    caller, helper = 0x1000, 0x1040
    def load(ip):
        return b"\x8b\x3d" + struct.pack("<i", 0x1080-(ip+6))
    def image_for(kind):
        prejoin = b"\x90"*8 if kind == "complete" else bytes.fromhex("85 f6 74 04 90 eb 01 90")
        first = bytes.fromhex("40 b7 07 90 90 90") if kind == "partial" else load(0x1010)
        code = (bytes.fromhex("48 83 ec 08") + prejoin + bytes.fromhex("85 d2 74 0c") + first +
                bytes.fromhex("eb 0a 90 90 90 90") + load(0x101c) +
                bytes.fromhex("b8 07 00 00 00 29 c7") + jump(b"\xe8", 0x1029, helper) +
                bytes.fromhex("48 83 c4 08 c3"))
        return framed([(caller, code, ""), (helper, bytes.fromhex("89 f8 c3"), "")])

    for kind in ("both", "partial", "complete"):
        path = tmp / ("joined-call-operand-"+kind+".elf")
        path.write_bytes(image_for(kind))
        for mode in ("--session", "--session-compact"):
            proc = subprocess.run([exe,path,mode,"--json","--gpu=off"], input=b"origin 1029,edi\n",
                                  check=True,capture_output=True,timeout=20)
            assert not proc.stderr, proc.stderr
            result = json.loads(proc.stdout)
            rows = result["lines"]
            assert not result["limited"] and rows[0]["rva"] == 0x1027, result
            if kind == "both":
                assert "reaching writes for lhs" in result["scope"], result
                assert [row["rva"] for row in rows] == [0x1027,0x1022,0x1010,0x101c], result
                assert rows[-2]["text"] == rows[-1]["text"], result
                assert "rhs: mov eax, 0x07" in rows[1]["text"], result
            else:
                assert "reaching writes for lhs" not in result["scope"], result
                if kind == "partial":
                    assert "lhs: edi (source unresolved)" in rows[0]["text"], result
                    assert [row["rva"] for row in rows] == [0x1027,0x1022], result
                else:
                    assert {0x1010,0x101c} <= {row["rva"] for row in rows}, result


def check_readonly_scalar_spill(exe, tmp):
    caller, pure, unknown = 0x1000, 0x1040, 0x1060
    # Both direct paths return, but the legacy straight-line footprint
    # stops at the first branch, independently of the actual EDI value.
    branch = bytes.fromhex("85 ff 74 06 b8 01 00 00 00 c3 31 c0 c3")
    write = bytes.fromhex("c7 07 01 00 00 00 c3")
    for kind in ("proved", "partial", "second_call", "push_slot"):
        slot = 0xfc if kind == "push_slot" else 8
        pre = bytes.fromhex("48 83 ec 18") + bytes.fromhex(f"f2 0f 11 44 24 {slot:02x}")
        if kind == "partial":
            pre += bytes.fromhex("c7 44 24 08 11 22 33 44")
        if kind == "second_call":
            pre += jump(b"\xe8", caller+len(pre),unknown)
        pre += jump(b"\xe8", caller+len(pre),pure)
        reload = caller+len(pre)
        code = pre + bytes.fromhex(f"f2 0f 10 4c 24 {slot:02x} f2 0f 58 c9 48 83 c4 18 c3")
        path = tmp / ("readonly-scalar-"+kind+".elf")
        path.write_bytes(framed([(caller,code,""),(pure,branch,""),(unknown,write,"")]))
        command=f"origin {reload+6:x},xmm1.f64"
        for mode in ("--session","--session-compact"):
            result=subprocess.run([exe,path,mode,"--json","--gpu=off"], input=(command+"\n").encode(),
                                  check=True,capture_output=True,timeout=20)
            assert not result.stderr, result.stderr
            reply=json.loads(result.stdout)
            assert reply["lines"][0]["rva"]==reload and not reply["limited"],reply
            stores=[row for row in reply["lines"] if row["text"].startswith("stack store: ")]
            if kind=="proved":
                assert [row["rva"] for row in stores]==[caller+4], reply
                assert any("entry xmm0" in row["text"] for row in reply["lines"]),reply
                assert "stack value unresolved" not in reply["scope"],reply
            else:
                assert not stores and "stack value unresolved" in reply["scope"],reply


def check_scalar_spill_reentry(exe, tmp):
    caller, leaf = 0x1000, 0x1070
    # A reachable call after the first observation can re-enter at the
    # spill with XMM0 supplied by the old XMM2. Unlike a branch edge, that
    # machine CALL creates an additional stack and register context.
    prefix = bytes.fromhex("83 e7 01 48 83 ec 18 f2 0f 11 44 24 08")
    first = prefix + jump(b"\xe8", caller+len(prefix), leaf)
    first += bytes.fromhex("f2 0f 10 4c 24 08 f2 0f 58 c9 83 ff 01 74 0a "
                           "83 ff 02 74 04 48 83 c4 18 c3")
    second = bytes.fromhex("66 0f 28 c2 bf 02 00 00 00 48 83 ec 08")
    leaf_code = bytes.fromhex("85 ff 74 06 b8 01 00 00 00 c3 31 c0 c3")
    for internal, target in ((True, caller+7), (False, leaf)):
        body = first+second+jump(b"\xe8", caller+len(first)+len(second), target)
        body += bytes.fromhex("48 83 c4 20 c3")
        path = tmp / ("scalar-spill-reentry.elf" if internal else "scalar-spill-external.elf")
        path.write_bytes(framed([(caller,body,""), (leaf,leaf_code,"")]))
        outputs = []
        for mode in ("--session", "--session-compact"):
            for prior in ("", "explain 1000\n"):
                proc = subprocess.run([exe,path,mode,"--json","--gpu=off"],
                                      input=(prior+"origin 1018,xmm1.f64\n").encode(),
                                      capture_output=True,check=True,timeout=20)
                assert not proc.stderr, proc.stderr
                outputs.append(proc.stdout.splitlines()[-1])
        assert all(raw==outputs[0] for raw in outputs), outputs
        reply = json.loads(outputs[0])
        assert not reply["limited"] and reply["lines"][0]["rva"]==0x1012, reply
        if internal:
            assert len(reply["lines"])==1 and "stack value unresolved" in reply["scope"], reply
        else:
            assert [row["rva"] for row in reply["lines"]]==[0x1012,0x1007,0x1000], reply
            assert reply["lines"][1]["text"].startswith("stack store: "), reply
            assert "entry xmm0" in reply["lines"][2]["text"], reply


def check_frame_word_origin(exe, tmp):
    def fixture(case):
        entry,leaf,consume=0x1000,0x1040,0x1070
        # Three caller-owned stack slots. A later physical call receives two
        # reloads in opposite register families. The third write is unused.
        body=bytes.fromhex("4883ec28 488d7c2404")
        body+=bytes((0x48,0x8d,0x74,0x24,6 if case=="alias" else 8))
        body+=bytes.fromhex("488d54240c") if case!="unknown" else bytes.fromhex("4c89ca")
        pre=entry+len(body)
        body+=jump(b"\xe8",pre,leaf)
        if case=="overwrite":
            body+=bytes.fromhex("66c74424044200 66c74424084300")
        reload=entry+len(body)
        body+=bytes.fromhex("448b442408 8b4c2404")
        use=entry+len(body)
        body+=jump(b"\xe8",use,consume)+bytes.fromhex("4883c428c3")
        # Three stores, with internal m32 reload before the third store.
        fn=bytes.fromhex("f30f1efa")
        if case=="conditional":
            fn+=bytes.fromhex("85c97407")
        fn+=bytes.fromhex("83c107 4183c007 c1f903 41c1f803")
        if case=="nop":
            fn+=b"\x90"
        first=leaf+len(fn)
        fn+=bytes.fromhex("890e")
        second=leaf+len(fn)
        fn+=bytes.fromhex("448907 8b06 83c008 8902 c3")
        return framed([(entry,body,""),(leaf,fn,""),(consume,bytes.fromhex("4489c001c8c3"),"")]),pre,reload,use,(first,second)

    def ask(exe,elf,mode,queries):
        proc=subprocess.run([exe,elf,mode,"--json","--gpu=off"],check=True,timeout=15,
                        env=dict(os.environ,DFA_CACHE=str(elf.parent/"cache")),
                        capture_output=True,input=("\n".join(queries)+"\n").encode())
        assert not proc.stderr,proc.stderr
        rows=[json.loads(line) for line in proc.stdout.splitlines()]
        assert len(rows)==len(queries),rows
        prev=None
        for row in rows:
            if row.pop("scope_ref",None)=="prev":
                row["scope"]=prev
            prev=row.get("scope")
        return rows

    base="known predecessor path; assumes SysV call frame"
    for case in ("exact","nop","alias","unknown","overwrite","conditional"):
        blob,pre,reload,use,stores=fixture(case)
        elf=Path(tmp)/f"frame-word-{case}.elf"
        elf.write_bytes(blob)
        for mode in ("--session","--session-compact"):
            qs=[f"origin {use:x},r8d",f"origin {use:x},ecx","explain 1000",f"origin {use:x},r8d"]
            replies=ask(exe,elf,mode,qs)
            assert replies[0]==replies[3],(case,mode,replies)
            assert all("loaded value=" not in x["text"] for x in replies[2]["lines"]),replies
            for i,reg,slot,source in ((0,"r8d","08","ecx"),(1,"ecx","04","r8d")):
                text=f"mov {reg}, [rsp+0x{slot}]"
                resolved=case in ("exact","nop")
                if resolved:
                    text+=f" ; loaded value=sar32(add32({source}@before+0x{pre:x},7),3) from callee store +0x{stores[i]:x}"
                assert replies[i]=={"lines":[{"rva":reload+(5 if i else 0),"text":text}],
                                    "limited":False,
                                    "scope":base+("" if resolved else "; stack value unresolved")},(case,mode,replies[i])



def check_dual_frame_source(exe, tmp):
    leaf = 0x1060
    # Two bounded physical writes through distinct caller-frame bases.
    body = bytes.fromhex("f30f1efa")
    body += jump(bytes.fromhex("8b05"), leaf+len(body), 0x2180)
    body += bytes.fromhex("8907")
    body += jump(bytes.fromhex("488b05"), leaf+len(body), 0x2188)
    body += bytes.fromhex("488906c3")

    def wrapper(ip, off, case):
        code = bytes.fromhex("4883ec28") + bytes((0x48,0x8d,0x7c,0x24,off))
        code += (bytes.fromhex("4889d6") if case=="unknown" else
                 bytes((0x48,0x8d,0x74,0x24,off+(2 if case=="alias" else 4))))
        code += b"\x90"
        code += jump(b"\xe8", ip+len(code), leaf)
        if case=="partial":
            code += bytes((0x66,0xc7,0x44,0x24,off,0x42,0))
        reload=ip+len(code)
        code += bytes((0x8b,0x44,0x24,off,0x48,0x83,0xc4,0x28,0xc3))
        return code,reload

    memo="known predecessor path; assumes SysV call frame"
    suffix=" ; loaded value=u32(load@+0x1064[image+0x2180]) from callee store +0x106a"
    for case in ("exact","alias","unknown","partial"):
        a,u=wrapper(0x1000,4,case)
        b,v=wrapper(0x1028,12,case)
        path=Path(tmp)/f"dual-source-{case}.elf"
        path.write_bytes(framed([(0x1000,a,""),(0x1028,b,""),(leaf,body,"")]))
        for mode in ("--session","--session-compact"):
            for ordered in ((u,v),(v,u)) if case=="exact" else ((u,v),):
                requests=[f"origin {p+4:x},eax" for p in ordered]
                requests+=["explain 1000",requests[0]]
                p=subprocess.run([exe,path,mode,"--json","--gpu=off"],check=True,timeout=20,
                    input=("\n".join(requests)+"\n").encode(),capture_output=True,
                    env=dict(os.environ,DFA_CACHE=str(Path(tmp)/"dual-source-cache")))
                assert not p.stderr,p.stderr
                rows=[json.loads(line) for line in p.stdout.splitlines()]
                assert len(rows)==len(requests),rows
                prev=None
                for row in rows:
                    if row.pop("scope_ref",None)=="prev":
                        row["scope"]=prev
                    prev=row.get("scope")
                assert rows[0]==rows[3],(case,mode,rows)
                assert all("loaded value=" not in x["text"] for x in rows[2]["lines"]),rows
                for row,addr in zip(rows,ordered):
                    off=4 if addr==u else 12
                    text=f"mov eax, [rsp+0x{off:02X}]"
                    assert row=={"lines":[{"rva":addr,
                                          "text":text+(suffix if case=="exact" else "")}],
                                 "limited":False,
                                 "scope":memo+("" if case=="exact" else "; stack value unresolved")},(case,mode,row)

def check_closed_stack_values(exe, tmp):
    # The shared ELF fixture maps exactly 0x1000..0x1080 as code.
    caller, leaf, younger = 0x1000, 0x1040, 0x1060
    simple_leaf = bytes.fromhex("f3 0f 1e fa "
                                "0f b7 47 06 66 c1 c0 08 66 89 46 06 "
                                "0f b7 47 08 66 c1 c0 08 66 89 46 08 c3")
    for case in ("mov", "lea_nop_disjoint", "other_slot", "overlap", "younger_call",
                 "frame_reused", "unowned_target", "callee_overlap", "callee_other_base", "bypass"):
        assignment = "48 89 e6" if case in ("mov", "other_slot") else "48 8d 74 24 04"
        slot = 8 if case == "other_slot" else 6 if case == "mov" else 10
        code = bytes.fromhex("48 83 ec 28 "+assignment)
        if case == "bypass":
            code += bytes.fromhex("66 c7 44 24 0a 78 56 85 d2 74 05")
        code += jump(b"\xe8",caller+len(code),leaf)
        if case == "lea_nop_disjoint":
            code += bytes.fromhex("90 66 c7 04 24 11 11")
        if case == "overlap":
            code += bytes.fromhex("c6 44 24 0b 11")
        if case == "frame_reused":
            code += bytes.fromhex("48 83 c4 28 48 83 ec 28")
        if case == "younger_call":
            code += bytes.fromhex("48 8d 7c 24 0a")
            code += jump(b"\xe8",caller+len(code),younger)
        reload = caller+len(code)
        code += bytes.fromhex(f"0f b7 44 24 {slot:02x}")
        use = caller+len(code)
        code += bytes.fromhex("66 c1 e8 0c 48 83 c4 28 c3")
        body = simple_leaf
        if case == "callee_overlap":
            body = body[:-1]+bytes.fromhex("66 89 46 07 c3")
        if case == "callee_other_base":
            body = body[:-1]+bytes.fromhex("66 89 47 08 c3")
        rows = [(caller,code,"")]
        if case != "unowned_target":
            rows.append((leaf,body,""))
        if case == "younger_call":
            rows.append((younger,bytes.fromhex("85 d2 74 05 66 c7 07 2a 00 c3"),""))
        data = framed(rows)
        if case == "unowned_target":
            data[0x200+leaf-caller:0x200+leaf-caller+len(body)] = body
        image_path = tmp / "closed-stack.elf"
        image_path.write_bytes(data)
        command = f"origin {use:x},ax"
        answers = []
        for mode, pref in (("--session",""),("--session-compact","explain 1000\n")):
            out = subprocess.run([exe,image_path,mode,"--gpu=off"],input=(pref+command+"\n").encode(),
                                 capture_output=True,check=True,timeout=20)
            assert not out.stderr, (case,out.stderr)
            answer = json.loads(out.stdout.splitlines()[-1])
            assert not answer["limited"] and answer["lines"][0]["rva"]==reload, (case,answer)
            answers.append(answer["lines"])
        assert answers[0]==answers[1], (case,answers)
        rendered=answers[0][0]["text"]
        if case in ("mov","lea_nop_disjoint","other_slot"):
            offset,read,write = (8,leaf+16,leaf+24) if case=="other_slot" else (6,leaf+4,leaf+12)
            assert rendered.endswith(
                f" ; loaded value=bswap16(u16(load@+0x{read:x}[rdi+{offset}])) from callee store +0x{write:x}"
            ), (case,rendered)
        else:
            assert "from callee store" not in rendered, (case,rendered)


def check_conditional_scalar_return_sources(exe, tmp):
    first, second, child = 0x1000, 0x1020, 0x1040
    start0 = bytes.fromhex("48 8d 7f 04") + jump(b"\xe8", first+4, child)
    start1 = bytes.fromhex("48 8d 7f 08") + jump(b"\xe8", second+4, child)
    end = bytes.fromhex("f3 0f 11 06 c3")
    caller0, caller1 = start0+bytes.fromhex("49 89 f8")+end, start1+end
    guards = bytes.fromhex("85 d2 74 09 85 c9 75 05")
    load = bytes.fromhex("f3 0f 10 07 c3")
    clear = bytes.fromhex("66 0f ef c0 c3")
    for case in ("complete", "missing", "store", "wide"):
        writer = {"complete":clear, "missing":b"\xc3",
                  "store":bytes.fromhex("c7 02 07 00 00 00")+clear, "wide":clear}[case]
        result = guards+(bytes.fromhex("f2 0f 10 07 c3") if case=="wide" else load)+writer
        path=tmp/("conditional-scalar-return-"+case+".elf")
        path.write_bytes(framed([(first,caller0,""),(second,caller1,""),(child,result,"")]))
        questions=[
            f"origin {first+12:x},xmm0.f32", f"origin {second+9:x},xmm0.f32",
            f"origin {second+9:x},xmm0.f64"]
        scalar=[]
        for mode, prefix in (("--session",[]),("--session-compact",["explain 1000","explain 1020"])):
            req="\n".join(prefix+questions)+"\n"
            p=subprocess.run([exe,path,mode,"--gpu=off"],input=req.encode(),
                             capture_output=True,check=True,timeout=20)
            assert not p.stderr,p.stderr
            a,b,wide=[json.loads(row) for row in p.stdout.splitlines()[-3:]]
            assert [row["rva"] for row in wide["lines"]]==[second+4],wide
            assert "conditional f32 return sources" not in wide.get("scope",""),wide
            for reply,call in ((a,first+4),(b,second+4)):
                rows=reply["lines"]
                assert rows[0]["rva"]==call and not reply["limited"],(case,reply)
                if case=="complete":
                    assert [row["rva"] for row in rows]==[call,child+2,child+6,child+8,child+13,child+13],reply
                    assert "memory value unresolved" in rows[3]["text"],reply
                    assert all("xmm0.f32 bits = 0" in row["text"] for row in rows[4:]),reply
                else:
                    assert len(rows)==1,(case,reply)
            scalar.append([a["lines"],b["lines"]])
        assert scalar[0]==scalar[1],(case,scalar)


def check_projected_contextual_result(exe, tmp):
    # GCC-independent ELF fixtures. The unrelated LEA between the seed
    # and CALL leaves the physical E8 in the existing ForwardCall -> Text
    # rewrite. Without the origin receipt this becomes "sub_1040(12)"
    # followed by a register copy with unknown numerical value.
    first = bytes.fromhex("5389d3bf0c0000008d5a05e83000000089da89c131cb89dfe8430000005bc3")
    second = bytes.fromhex("5389d3bf170000008d5a05e8b0ffffff89da89c131cb89dfe8c3ffffff5bc3")
    leaf = bytes.fromhex("85ff74048d4703c3b880ffffffc3")  # test edi; je; return edi+3 or -128
    consume = bytes.fromhex("85c9740501f989c8c331c0c3")
    heads = {
        "plain": first,
        "unknown": bytes.fromhex("5389d389f78d5a05e83300000089da89c131cb89dfe8460000005bc3"),
        "incoming": bytes.fromhex("5389d385d27408bf0c0000008d5a05e82c00000089da89c131cb89dfe83f0000005bc3"),
        "low-overwrite": bytes.fromhex("5389d3bf0c0000008d5a05e830000000b07f89c131cb89dfe8430000005bc3"),
        "writable": first,
        "textrel": first,
    }
    for kind, head in heads.items():
        data = framed([(0x1000, head, ""), (0x1040, leaf, ""), (0x1060, consume, ""), (0x1080, second, "")])
        size = 0x80 + len(second)
        struct.pack_into("<QQ", data, 64+56+32, size, size)
        if kind == "writable":
            struct.pack_into("<I", data, 64+56+4, 7)  # PF_R | PF_W | PF_X
        if kind == "textrel":
            struct.pack_into("<H", data, 56, 5)
            struct.pack_into("<IIQQQQQQ", data, 64+4*56, 2, 4, 0x450, 0x2150, 0x2150, 32, 32, 8)
            struct.pack_into("<QQQQ", data, 0x450, 22, 0, 0, 0)  # DT_TEXTREL, DT_NULL
        path = tmp / ("projected-context-" + kind + ".elf")
        path.write_bytes(data)
        for mode in ("--session", "--session-compact"):
            cmd = ["explain 1000"]
            if kind == "plain":
                cmd += ["explain 1080", "explain 1000 3", "next", "function-asm 1000", "decompile 1000", "explain 1000"]
            p = subprocess.run([str(exe), str(path), mode, "--gpu=off"],
                               input="\n".join(cmd)+"\n", text=True, capture_output=True, check=True)
            assert not p.stderr, p.stderr
            replies = list(map(json.loads, p.stdout.splitlines()))
            assert len(replies) == len(cmd), p.stdout
            def text(reply):
                return "\n".join(row["text"] for row in reply["lines"])
            main = text(replies[0])
            if kind != "plain":
                assert "ecx=0xf" not in main and ("ecx=eax" in main or "ecx = eax" in main), (kind, mode, p.stdout)
                continue
            assert "sub_1040(12)" in main and "ecx=0xf" in main, p.stdout
            assert "sub_1040(23)" in text(replies[1]) and "ecx=0x1a" in text(replies[1]), p.stdout
            assert replies[2]["next_skip"] == 3 and "sub_1040(12)" in text(replies[2]), p.stdout
            assert "ecx=eax" in text(replies[3]) and "ecx=0xf" not in text(replies[3]), p.stdout
            assert "mov ecx, eax" in text(replies[4]).lower(), p.stdout
            assert "0xf;" not in text(replies[5]) and "ecx" in text(replies[5]), p.stdout
            assert main == text(replies[6]) and replies[0]["limited"] == replies[6]["limited"], p.stdout


def check_paid_entry_copies(exe, tmp):
    # A normal SysV first E8 reads full slots. Its register copies reach
    # the entry in exactly 16 old literal steps or fail at 17. Neither
    # proof changes any physical instruction or the type of a slot.
    from test_native_query import program
    start, helper, other = 0x1000, 0x1040, 0x1060
    target = bytes.fromhex("4889f8 4801f0 4801d0 4801c8 c3")  # rdi+rsi+rdx+rcx
    for kind in ("r8", "r9", "partial", "dword", "bypass", "call", "exact", "exhausted", "literal"):
        prefix = bytes.fromhex("53")+b"\x90"*{"exact":10,"exhausted":11}.get(kind,0)
        prefix += bytes.fromhex("4889f2 be10000000")  # RDX = entry RSI; ESI = 16
        if kind == "bypass":
            prefix += bytes.fromhex("85ff 7403")
        prefix += bytes.fromhex({"r9":"4c89c9","dword":"4489c1"}.get(kind,"4c89c1"))
        if kind == "partial":
            prefix += bytes.fromhex("b501")  # CH changed; full RCX no longer matches entry R8
        if kind == "call":
            prefix += jump(b"\xe8",start+len(prefix),other)
        if kind == "literal":
            prefix += bytes.fromhex("b923000000")  # stronger literal RCX evidence
        prefix += bytes.fromhex("4889fb 4883ec10")
        site = start+len(prefix)
        body = prefix+jump(b"\xe8",site,helper)+bytes.fromhex("4883c410 5b c3")
        path = tmp / ("entry-copy-"+kind+".elf")
        path.write_bytes(framed([(start,body,""),(helper,target,""),(other,bytes.fromhex("4889f9 c3"),"")]))
        for mode in ("--session","--session-compact"):
            commands = f"explain 1000\nexplain 1000 1\nnext\nasm {site:x} 1\ndecompile 1000\nexplain 1000\n"
            p = subprocess.run([str(exe),str(path),mode,"--gpu=off"],input=commands,text=True,
                               capture_output=True,check=True)
            assert not p.stderr,p.stderr
            full,first,next_,raw,decompiled,again = map(json.loads,p.stdout.splitlines())
            def show(reply):
                return "\n".join(row["text"] for row in reply["lines"])
            main = show(full)
            line = next(line for line in main.splitlines() if "sub_1040(" in line)
            assert main == show(again) and full["limited"] == again["limited"],p.stdout
            assert first["next_skip"] == 1 and next_["next_skip"] == 2,p.stdout
            assert (show(first)+"\n"+show(next_)).splitlines() == main.splitlines()[:2],p.stdout
            assert raw["lines"][0]["rva"] == site and "1040" in show(raw),p.stdout
            assert "entry.r8" not in show(decompiled) and "entry.r9" not in show(decompiled),p.stdout
            if kind in ("r8","r9","exact"):
                want = "r9" if kind == "r9" else "r8"
                assert line == f"sub_1040(rdi,16,rdx=entry.rsi,rcx=entry.{want})",(kind,mode,p.stdout)
            elif kind in ("partial","dword"):
                assert line == "sub_1040(rdi,16,rdx=entry.rsi,rcx)",(kind,mode,p.stdout)
            elif kind in ("bypass","exhausted"):
                assert line == "sub_1040(rdi,16,rdx,rcx)",(kind,mode,p.stdout)
            elif kind == "call":
                assert line == "sub_1040(rdi,rsi,rdx,rcx)",(kind,mode,p.stdout)
            else:
                assert "35" in line and "rcx=entry." not in line,(kind,mode,p.stdout)

    # Win64 already has its own exact input rules; don't apply the SysV
    # source selector or change its direct 64-bit register copies.
    entry=0x1010
    part=bytes.fromhex("4883ec28 4c89c9 ba10000000")
    point=entry+len(part)
    win,entries=program([bytes.fromhex("4889c8 4801d0 c3"),
                         part+jump(b"\xe8",point,0x1000)+bytes.fromhex("4883c428 c3")])
    assert entries == [0x1000,entry]
    path=tmp/"entry-copy-win64.dll"
    path.write_bytes(win)
    for mode in ("--session","--session-compact"):
        p=subprocess.run([str(exe),str(path),mode,"--gpu=off"],input=f"explain {entry:x}\nasm {point:x} 1\n",
                         text=True,capture_output=True,check=True)
        assert not p.stderr,p.stderr
        brief,raw=map(json.loads,p.stdout.splitlines())
        assert raw["lines"][0]["rva"]==point and "1000" in raw["lines"][0]["text"],p.stdout
        assert "16" in brief["lines"][0]["text"] and "rcx=entry.r9" not in brief["lines"][0]["text"],p.stdout


def check_physical_rdx_source(exe, tmp):
    first, second, leaf = 0x1000, 0x1020, 0x1040
    def caller(base, n, bypass=False):
        prefix=bytes.fromhex("be")+struct.pack("<I",n)
        if bypass:
            prefix+=bytes.fromhex("85 c9 74 05")
        call=base+len(prefix)
        code=prefix+jump(b"\xe8",call,leaf)+bytes.fromhex("48 89 17 c3")
        return code,call
    shapes={
        "copy":bytes.fromhex("48 89 f8 48 89 f2 c3"),
        "load":bytes.fromhex("48 8b 47 08 48 8b 17 c3"),
        "partial":bytes.fromhex("48 89 f8 48 89 f2 b2 09 c3"),
        "source-changed":bytes.fromhex("48 89 f8 be 11 00 00 00 48 89 f2 c3"),
        "bypass":bytes.fromhex("48 89 f8 48 89 f2 c3"),
    }
    for case, body in shapes.items():
        code0,pc0=caller(first,11,case=="bypass")
        code1,pc1=caller(second,41,case=="bypass")
        path=tmp/("physical-rdx-"+case+".elf")
        path.write_bytes(framed([(first,code0,""),(second,code1,""),(leaf,body,"")]))
        ask=[f"origin {pc0+5:x},rdx",f"origin {pc1+5:x},rdx",f"origin {pc1+5:x},edx"]
        got=[]
        for mode, prep in (("--session",[]),("--session-compact",["explain 1000","explain 1020"])):
            p=subprocess.run([exe,path,mode,"--gpu=off"],
                input=("\n".join(prep+ask)+"\n").encode(),capture_output=True,check=True,timeout=20)
            assert not p.stderr,(case,p.stderr)
            current_scope=None
            answers=[]
            for row in map(json.loads,p.stdout.splitlines()):
                if row.get("scope_ref")=="prev":
                    assert current_scope is not None,row
                    row["scope"]=current_scope
                elif "scope" in row:
                    current_scope=row["scope"]
                answers.append(row)
            a,b,low=answers[-3:]
            for answer,pc,entry in ((a,pc0,first),(b,pc1,second)):
                rows=answer["lines"]
                if case=="copy":
                    assert [r["rva"] for r in rows[:3]]==[pc,leaf+3,entry],(case,answer)
                    assert rows[1]["text"]=="callee: mov rdx, rsi",(case,answer)
                elif case=="load":
                    assert [r["rva"] for r in rows[:2]]==[pc,leaf+4],(case,answer)
                    assert len(rows)==2 and "callee defines rdx" in rows[0]["text"],(case,answer)
                    assert rows[1]["text"]=="callee: mov rdx, [rdi] ; base: entry rdi (SysV integer arg1)",(case,answer)
                    assert "callee memory value unresolved" in answer["scope"],(case,answer)
                else:
                    assert all("callee defines rdx" not in r["text"] for r in rows),(case,answer)
            assert all("callee defines rdx" not in r["text"] for r in low["lines"]),low
            got.append([a["lines"],b["lines"],low["lines"]])
        assert got[0]==got[1],(case,got)


def check_entry_copies_before_late_loop(exe, tmp):
    # Two independently owned callers transfer distinct entry values to the
    # exact same numeric leaf. In the second caller only, make a route back
    # to the copy/actual E8: that must not borrow the first site's proof.
    roots = (0x1000, 0x1080)
    leaf = 0x1040
    target = bytes.fromhex("4889f8 4801f0 4801d0 4801c8 c3")

    def caller(i, variant):
        root = roots[i]
        body = bytes.fromhex("53 4889f2 be10000000")
        writer = root + len(body)
        body += bytes.fromhex("4c89c1" if i == 0 else "4c89c9")
        body += bytes.fromhex("4889fb 4883ec10")
        site = root + len(body)
        body += jump(b"\xe8", site, leaf)
        if variant == "local-call":
            body += jump(b"\xe8", root + len(body), writer)
        body += bytes.fromhex("b902000000")
        latch = root + len(body)
        landing = {"writer": writer, "site": site}.get(variant, latch)
        body += bytes.fromhex("ffc9") + jump(bytes.fromhex("0f85"), latch + 2, landing)
        body += bytes.fromhex("4883c410 5b c3")
        return body, site

    def show(answer):
        return "\n".join(row["text"] for row in answer["lines"])

    for variant in ("late", "local-call", "writer", "site"):
        first, ip0 = caller(0, "late")
        second, ip1 = caller(1, variant)
        data = framed([(roots[0], first, ""), (leaf, target, ""), (roots[1], second, "")])
        # framed() starts with one short executable LOAD. Include both
        # independent FDEs' complete backed code in that same segment.
        struct.pack_into("<QQ", data, 64 + 56 + 32, 0x80 + len(second), 0x80 + len(second))
        path = tmp / ("entry-copy-late-loop-" + variant + ".elf")
        path.write_bytes(data)
        for mode, order in (("--session", (0, 1, 0)), ("--session-compact", (1, 0, 1))):
            sites = (ip0, ip1)
            commands = []
            for i in order:
                commands.extend((f"explain {roots[i]:x}", f"asm {sites[i]:x} 1"))
            p = subprocess.run([exe, path, mode, "--gpu=off"],
                               input="\n".join(commands) + "\n", text=True,
                               capture_output=True, check=True, timeout=20)
            assert not p.stderr, (variant, mode, p.stderr)
            pages = list(map(json.loads, p.stdout.splitlines()))
            assert len(pages) == 6, p.stdout
            assert pages[0]["lines"] == pages[4]["lines"], p.stdout
            assert pages[0]["limited"] == pages[4]["limited"], p.stdout
            for j, i in enumerate(order):
                page, raw = pages[2*j:2*j+2]
                ins = raw["lines"][0]
                assert ins["rva"] == sites[i] and ins["text"].startswith("call ") and "1040" in ins["text"],p.stdout
                picks = [line.strip() for line in show(page).splitlines() if "sub_1040(" in line]
                assert len(picks) == 1, (variant, mode, p.stdout)
                if not i or variant == "late":
                    assert picks[0] == f"sub_1040(rdi,16,rdx=entry.rsi,rcx=entry.r{8+i})",p.stdout
                else:
                    assert picks[0] == "sub_1040(rdi,rsi,rdx,rcx)",p.stdout


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(sys.argv[1]).resolve()
        run(exe, Path(tmp))
        check_literal_out_store(exe, Path(tmp))
        check_closed_stack_values(exe, Path(tmp))
        check_dual_frame_source(exe, Path(tmp))
        check_frame_word_origin(exe, Path(tmp))
        check_inline_operand_reads(exe, Path(tmp))
        check_paid_rhs_base(exe, Path(tmp))
        check_one_paid_return_arm(exe, Path(tmp))
        check_readonly_scalar_spill(exe, Path(tmp))
        check_scalar_spill_reentry(exe, Path(tmp))
        check_joined_call_operand(exe, Path(tmp))
        check_conditional_scalar_return_sources(exe, Path(tmp))
        check_projected_contextual_result(exe, Path(tmp))
        check_paid_entry_copies(exe, Path(tmp))
        check_entry_copies_before_late_loop(exe, Path(tmp))
        check_physical_rdx_source(exe, Path(tmp))
