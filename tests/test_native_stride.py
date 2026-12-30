"""Array evidence in x86-64 field queries. The fixtures are never executed."""
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

from test_native_elf import image as elf, linked
from test_native_macho import image as macho
from test_native_query import program


def loop(prefix="", body="83 79 18 03", step="48 83 c1 20", test="ff ca", tail="c3"):
    """Append one backwards JNZ to a pointer step and a bound check."""
    block = bytes.fromhex(body + " " + step + " " + test)
    return bytes.fromhex(prefix) + block + b"\x75" + struct.pack("b", -len(block)-2) + bytes.fromhex(tail)


def check(exe, root):
    path = root / "invoices.dll"
    env = dict(os.environ, DFA_CACHE=str(root / "cache"))

    def session(commands, *args):
        out = subprocess.check_output([exe, path, "--json=v1", "--session", *args], env=env, timeout=30,
                                      input=("\n".join(commands) + "\n").encode())
        replies = list(map(json.loads, out.splitlines()))
        assert len(replies) == len(commands), replies
        return [[(r["rva"], r["text"]) for r in answer["lines"]] for answer in replies]

    # A fused short-circuit predicate has two physical edges to the same
    # join. Rendering it must not change the loop's invariant pointer.
    joined = loop(body="45 85 c0 74 07 45 85 c9 74 02", step="ff c0", tail="8b 41 18 c3")
    path.write_bytes(program([joined])[0])
    first, = session(["fields entry"])
    assert first == [(0x1010, "arg1+0x18 read32")], first
    for mode in ("explain", "explain detail=full"):
        body, after, raw, again = session([mode+" entry", "fields entry", "asm @1 1", "fields entry"])
        assert " && " in body[0][1] and first == after == again, (body, after)
        assert raw[0][0] == 0x1010 and "mov eax" in raw[0][1], raw

    # A running total calls pending(), which in turn calls subtotal(). The
    # loop's volatile R8 and R9 remain live only if both callees preserve them.
    ledger = bytes.fromhex(
        "48 83 ec 28 85 d2 74 40 89 d2 49 89 c8 45 31 d2 48 c1 e2 05 4c 8d 0c 11 "
        "0f 1f 84 00 00 00 00 00 41 83 78 18 03 74 0b 4c 89 c1 e8 00000000 "
        "41 01 c2 49 83 c0 20 4d 39 c8 75 e5 44 89 d0 48 83 c4 28 c3 0f 1f 44 00 00 "
        "45 31 d2 44 89 d0 48 83 c4 28 c3")
    pending = bytes.fromhex("48 83 ec 28 e8 00000000 8b 49 14 89 c2 29 c8 39 d1 "
                            "ba 00000000 0f 43 c2 48 83 c4 28 c3")
    for child, expected in (
        ("8b 41 08 0f af 41 0c 2b 41 10 c3", [(0x1020, "arg1[i*32]+0x18 read32")]),
        ("41 b0 01 c3", []),  # R8B
        ("41 b1 01 c3", []),  # R9B
    ):
        data, (start, helper, leaf) = program([ledger, pending, bytes.fromhex(child)])
        for ip, target in ((start + ledger.index(0xe8), helper), (helper + pending.index(0xe8), leaf)):
            struct.pack_into("<i", data, 0x201 + ip - start, target - ip - 5)
        path.write_bytes(data)
        assert session(["fields entry"]) == [expected], child

    # A pointer member, a read/modify/write and a store all refer to the same
    # iteration. The nested read belongs to the customer.
    data, _ = program([loop(body="48 8b 01 44 0f b7 40 04 44 01 41 14 c7 41 18 03000000")])
    path.write_bytes(data)
    first, second, whole = session(["fields entry 2", "next", "fields entry 20"])
    assert first + second == whole == [
        (0x1000, "arg1[i*32]+0x0 read64 ptr"),
        (0x1003, "*(arg1[i*32]+0x0)+0x4 read16 zero-extended to 32"),
        (0x1008, "arg1[i*32]+0x14 read/write32"), (0x100c, "arg1[i*32]+0x18 write32")], whole

    # A list header can make the raw displacement larger than one stride.
    # Keep the displacement even if the list itself came through a pointer.
    prefix = "8b 11 48 c1 e2 03 48 8d 14 52 31 c0"
    field = "f6 44 01 19 20"
    step = "48 83 c0 18"
    test = "48 39 c2"
    # Matching records return immediately. A conditional edge continues
    # through the update block, which the first iteration skips.
    search = "48 39 d1 72 0b eb 10 48 83 c1 20 48 39 d1 73 07 83 79 18 03"
    nested = ("8b 51 24 48 8b 49 68 48 c1 e2 04 31 c0 eb 09 48 83 c0 10 "
              "48 39 c2 74 08 44 39 44 01 08 7e f0 c3 31 c0 c3")
    # Load count and items from the same account. The final addition is
    # independent of the pointer update and the end check.
    account = "8b 51 04 48 8b 49 08 48 c1 e2 05 48 01 ca"
    advance = "48 83 c1 20 41 01 c0"
    positives = [
        (loop(account, "8b 41 14", advance, "48 39 d1"), "*(arg1+0x8)[i*32]+0x14 read32"),
        (bytes.fromhex(search+" 74 f1 c3 31 c0 c3"), "arg1[i*32]+0x18 read32"),
        (bytes.fromhex(nested), "*(arg1+0x68)[i*16]+0x8 read32"),
        (loop("48 8b 49 08 48 8b 49 08", "8b 41 14"), "*(*(arg1+0x8)+0x8)[i*32]+0x14 read32"),
        (loop("4c 89 c1", "03 41 08", "48 8d 49 0c", "48 39 ca"), "arg3[i*12]+0x8 read32"),
        (loop(prefix, field+" 75 0a", step, test, "c3 c3"), "arg1[i*24]+0x19 read8"),
        (loop("4c 8b 41 28 41 8b 10 48 6b d2 48 31 c0", "49 39 4c 00 18", "48 83 c0 48", test),
         "*(arg1+0x28)[i*72]+0x18 read64"),
        (loop("31 c0", "44 0f b7 44 81 04", "48 ff c0", test), "arg1[i*4]+0x4 read16"),
    ]
    negatives = [
        loop(account.replace("51 04", "51 0c"), "8b 41 14", advance, "48 39 d1"),  # overlapping inputs
        loop(account, "8b 41 14 74 04", advance, "48 39 d1"),  # enters after the pointer update
        loop(account, "8b 41 14", "48 83 c1 20 b1 00", "48 39 d1"),  # partial write before compare
        bytes.fromhex(search+" 74 f5 c3 31 c0 c3"),       # returns to compare, skips the step
        bytes.fromhex("8b 41 08 48 83 c1 20 03 41 08 c3"),  # no loop
        loop("ba 06000000"),                              # fixed member count
        loop("48 8b 11"),                                 # length from same record
        loop("48 8d 49 10"),                              # biased base
        loop(body="8b 01", step="48 83 c1 04"),            # ordinary scalar scan
        loop(body="8b 41 1e"),                             # crosses a stride boundary
        loop(body="83 79 18 03 74 04"),                    # bypasses pointer increment
        loop(body="83 79 18 03 e2 00"),                    # LOOP implicitly changes RCX
        loop(body="83 79 18 03 ff d0"),                    # unknown call
        loop(prefix, field+" b1 00", step, test),          # partial base overwrite
        loop(prefix, field+" b4 01", step, test),          # partial index overwrite
        loop(prefix, field+" b6 00", step, test),          # partial limit overwrite
        loop(prefix, field, "48 83 c0 10", test),          # end scale disagrees with step
        loop(prefix+" b0 01", field, step, test),          # nonzero starting index
        loop(prefix, field+" 75 0a", step, test, "c3 eb f4"),  # re-entry at the increment
    ]
    data, addresses = program([body for body, _ in positives] + negatives)
    path.write_bytes(data)
    rows = session([f"fields {ip:x}" for ip in addresses])
    actual = [[text for _, text in result if "[i*" in text] for result in rows]
    assert actual == [[text] for _, text in positives] + [[] for _ in negatives], actual

    # A back edge can leave some inputs intact. A field read through a
    # stable pointer is still useful without any element-size evidence.
    stable = [
        loop(body="8b 41 18 85 c0 74 f9", step=""),        # two edges to the same head
        loop("48 8b 49 08", "8b 41 18", ""),             # stable nested pointer
        loop(body="0f 10 41 10", step=""),               # MOVUPS reads 128 bits
        loop(body="8b 41 18", step="99", test="41 ff c8"),  # CDQ leaves RCX alone
        loop(body="8b 41 18", step="66 0f 7e c1"),       # MOVD into ECX
        loop(body="8b 42 18", step="f7 f1", test="41 ff c8"),  # DIV changes RDX
        loop(body="8b 41 18", step="b1 00"),             # CL changes on each iteration
        loop(body="8b 42 18", step="99", test="ff c9"),  # CDQ implicitly changes RDX
        loop(body="8b 41 18", step="ff d0"),             # unknown call
        loop("85 c0 74 06 4c 89 c9", "8b 41 18", "31 c0"),  # middle entry has a different base
    ]
    data, starts = program(stable)
    path.write_bytes(data)
    rows = session([f"fields {ip:x}" for ip in starts])
    assert rows[0] == [(starts[0], "arg1+0x18 read32")], rows
    assert rows[1] == [(starts[1], "arg1+0x8 read64 ptr"),
                       (starts[1]+4, "*(arg1+0x8)+0x18 read32")], rows
    assert rows[2] == [(starts[2], "arg1+0x10 read128")], rows
    assert rows[3] == [(starts[3], "arg1+0x18 read32")], rows
    assert not any(rows[4:]), rows

    # Two helpers receive the same Win64 input via RSI on every iteration.
    prefix, tail = "56 48 83 ec 20 48 89 ce", "48 83 c4 20 5e c3"
    forward = loop(prefix, "48 89 f1 e8 20000000 48 89 f1", "e8 28000000", "85 c0", tail)
    data, (entry, first, second) = program([forward, bytes.fromhex("8b 41 10 c3"), bytes.fromhex("8b 41 20 c3")])
    path.write_bytes(data)
    assert session(["fields entry"]) == [[(first, f"arg1+0x10 read32 via +0x{entry+11:x}"),
                                          (second, f"arg1+0x20 read32 via +0x{entry+19:x}")]]

    # A branch in the helper must not hide an unprotected write. Check
    # the direction and width of a save, and hidden writes from MOVSB.
    caller = loop(prefix, "8b 46 18", "e8 10000000", "85 c0", tail)
    helpers = [
        "56 be 04000000 85 c0 75 02 31 c0 5e c3",            # push/pop RSI
        "48 89 74 24 08 31 f6 85 c0 75 02 31 c0 48 8b 74 24 08 c3",
        "be 04000000 31 c0 c3",                               # ESI
        "40 b6 04 85 c0 75 02 31 c0 c3",                     # SIL
        "48 8b 74 24 08 85 c0 75 02 31 c0 c3",               # load, not a save
        "89 74 24 08 31 f6 85 c0 75 02 31 c0 c3",            # only a 32-bit save
        "f3 a4 31 c0 c3",
    ]
    bodies = [fn for helper in helpers for fn in (caller, bytes.fromhex(helper))]
    for transfer in ("ff d0", "e8 11000000", "e8 10000000 40 b6 01"):
        # Indirect call, direct call to an interior instruction, local SIL update.
        bodies.extend((loop(prefix, "8b 46 18", transfer, "85 c0", tail), bytes.fromhex("90 31 c0 c3")))
    data, starts = program(bodies)
    path.write_bytes(data)
    rows = session([f"fields {ip:x}" for ip in starts[::2]])
    assert rows[:2] == [[(ip+8, "arg1+0x18 read32")] for ip in starts[:4:2]] and not any(rows[2:]), rows

    # SysV preserves RBX. RSI is only known before the first call.
    for start, read, finish, expected in (("53 48 89 fb", "8b 43 18", "5b c3", [(0x1004, "arg1+0x18 read32")]),
                                          ("56 48 89 fe", "8b 46 18", "5e c3",
                                           [(0x1004, "arg1+0x18 read32 (first pass)")])):
        data = elf(0)
        struct.pack_into("<Q", data, 24, 0)
        caller = loop(start, read, "e8 14000000", "85 c0", finish)
        data[0x200:0x200+len(caller)] = caller
        for table in (0x400, 0x500):
            struct.pack_into("<Q", data, table+24+16, len(caller))
        path.write_bytes(data)
        assert session(["fields 1000"]) == [expected]

    # The first iteration jumps straight to the loop test. A fall-through
    # or second entry must carry exactly the same pointer and load origin.
    def joined(prefix="48 89 ce", alternate=None, step=""):
        block=bytes.fromhex("8b 46 18 " + step + " 41 ff c8")
        if alternate is None:
            gate=bytes((0xeb,len(block)))
        else:
            other=bytes.fromhex(alternate)
            gate=bytes.fromhex("45 85 c9 74")+bytes((len(block)+len(other),))+other
        return bytes.fromhex(prefix)+gate+block+bytes.fromhex("45 85 c0 75")+struct.pack("b",-len(block)-5)+b"\xc3"

    valid=[
        joined(), joined(alternate="48 89 ce"), joined(step="45 85 c9 74 f8"),  # two back edges
        joined(step="45 85 c9 74 04 48 89 d6 c3"),  # write only on an early-return path
        joined("48 89 4c 24 08 48 8b 74 24 08"),   # unchanged spill
    ]
    invalid=[
        joined(alternate="48 89 d6"), joined(alternate="48 8d 71 08"),  # other argument or bias
        joined(step="40 b6 01"), joined(step="48 0f 45 f2"),  # SIL, conditional write
        joined(step="f3 a4"), joined(step="ff d0"),           # implicit overwrite, unknown call
        joined(step="45 85 c9 74 03 48 89 d6"),               # clobber on just one returning path
        joined("48 89 4c 24 08 89 54 24 0c 48 8b 74 24 08"),   # overlapping spill
    ]
    root_load="48 8b 71 08"
    nested=[joined(root_load),joined(root_load,root_load)]
    data,starts=program(valid+invalid+nested)
    path.write_bytes(data)
    rows=session([f"fields {ip:x}" for ip in starts])
    for ip,row,fn in zip(starts,rows,valid):
        assert row==[(ip+fn.index(b"\x8b\x46\x18"),"arg1+0x18 read32")],row
    assert not any(rows[len(valid):-2]),rows
    assert rows[-2]==[(starts[-2],"arg1+0x8 read64 ptr"),(starts[-2]+6,"*(arg1+0x8)+0x18 read32")]
    assert rows[-1]==[(starts[-1],"arg1+0x8 read64")]

    # A real PLT relocation identifies the call. An unrecognized jump
    # stub at the same address cannot establish the ABI on its own.
    for known in (True,False):
        data=linked()
        struct.pack_into("<Q",data,24,0)
        caller=bytes.fromhex("53 48 89 fb 89 f0 eb 08 8b 7b 18 e8 40000000 85 c0 75 f4 5b c3")
        data[0x200:0x200+len(caller)]=caller
        for table in (0x400,0x500):
            struct.pack_into("<Q",data,table+24+16,len(caller))
        if not known:
            struct.pack_into("<Q",data,0x4a0,0x30e8)
        path.write_bytes(data)
        rows=session(["fields 1000"])
        # The load precedes the call. An uncertain stub only invalidates
        # the pointer on the way back to that load.
        suffix = "" if known else " (first pass)"
        assert rows == [[(0x1008, "arg1+0x18 read32"+suffix)]], rows

    # The same instruction visits quantity on one iteration and state on
    # the next. A byte step alone cannot justify naming every read quantity.
    project = root / "partial.dfa"
    project.write_text("1000 u32 visit(Invoice* bill, u32 n)\nInvoice+8 u32 quantity\nInvoice+24 u32 state\n")
    path.write_bytes(program([loop(body="8b 41 08", step="48 83 c1 10")])[0])
    fields, body = session(["fields entry", "explain entry"], "--project="+str(project))
    assert fields == [(0x1000, "bill[i*16]+0x8 read32")], fields
    assert not any("->quantity" in text for _, text in body), body

    # The preheader is reached through a diamond. Its loop predecessor
    # supplies the next element, never the initial array. The cursor and
    # limit must agree even if unrelated registers differ between arms.
    for sysv, move, other, body, step, test in (
            (False, "4c89c1", "4c89c9", "8b4118", "4883c120", "ffca"),
            (True, "4889d7", "4889cf", "8b4718", "4883c720", "ffce")):
        for alt, same in ((move, True), (other, False),
                          ("6689d7" if sysv else "6689d1", False),
                          ("31f690" if sysv else "31d290", False)):
            blob = loop("45 85 c0 74 05 " + move + " eb 03 " + alt + " 90", body, step, test)
            if sysv:
                data = elf(0)
                struct.pack_into("<Q", data, 24, 0)
                for symbol in (0x400, 0x500):
                    struct.pack_into("<Q", data, symbol + 40, len(blob))
                data[0x200:0x200+len(blob)] = blob
            else:
                data = program([blob])[0]
            path.write_bytes(data)
            reads, interleaved, again = session(["fields 1000", "explain 1000", "fields 1000"])
            assert reads == again, (sysv, alt, reads, again)
            elements = [row for row in reads if "[i*" in row[1]]
            assert elements == ([(0x100e, "arg3[i*32]+0x18 read32")] if same else []), (
                sysv, alt, reads, interleaved)

    # An outer list / record walk changes the object holding both the
    # data pointer and its length. Only the first outer iteration has
    # a known root. Deriving an inner stride cannot hide this evidence.
    for sysv, loads, advance in ((False, "488b5108 8b4110", "488b4900"),
                                 (True, "488b5708 8b4710", "4883c728")):
        for amount in (16, 8):
            rows = loop(loads+" 4989c2 49c1e204 4531c9", "428b440a04",
                        f"4983c1{amount:02x}", "4d39d1", advance+" 41ffc8")
            blob = b"\x90"+rows+b"\x75"+struct.pack("b", -len(rows)-2)+b"\xc3"
            if sysv:
                data = elf(0)
                struct.pack_into("<Q", data, 24, 0)
                for symbol in (0x400, 0x500):
                    struct.pack_into("<Q", data, symbol+40, len(blob))
                    data[symbol+48:symbol+72] = bytes(24)  # one containing function
                data[0x200:0x200+len(blob)] = blob
            else:
                data = program([blob])[0]
            path.write_bytes(data)
            accesses, = session(["fields 1000"])
            index = "i*16" if amount == 16 else "r9"
            assert (0x1001, "arg1+0x8 read64 ptr (first pass)") in accesses, accesses
            assert [text for ip, text in accesses if ip == 0x1012] == [
                f"*(arg1+0x8)[{index}]+0x4 read32 (first pass)"], accesses

    # The initial jump skips the increment. The test falls through to a
    # higher-address loop head. SysV passes the pointer in RDI.
    rotated = bytes.fromhex("31 c0 eb 08 48 83 c7 20 ff ce 74 05 8b 47 18 eb f3 c3")
    data = elf(0)
    struct.pack_into("<Q", data, 24, 0)  # a library, no process entry
    for symbol in (0x400, 0x500):
        struct.pack_into("<Q", data, symbol + 24 + 16, len(rotated))
    for data, offset, entry in ((data, 0x200, 0x1000), (macho(entry=False), 0x300, 0x300)):
        data[offset:offset+len(rotated)] = rotated
        path.write_bytes(data)
        assert session([f"fields {entry:x}"]) == [[(entry+12, "arg1[i*32]+0x18 read32")]]


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        check(Path(sys.argv[1]).resolve(), Path(folder))
    print("[PASS] pointer and indexed record walks, nested accesses and counterexamples")
