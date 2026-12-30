"""Instruction-level regressions for x64 switches. The PE and ELF fixtures are data only."""
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

from test_native_query import image
from test_native_elf import image as elf_image


def fixture(code):
    data = image()
    data[0x200:0x300] = b"\xcc" * 256
    data[0x200:0x200 + len(code)] = code
    for offset in (0x40, 0x48, 0x50, 0x58, 0x60):
        data[0x200 + offset:0x206 + offset] = b"\xb8" + struct.pack("<I", offset) + b"\xc3"
    struct.pack_into("<II", data, 0x98 + 136, 0x20e0, 12)
    struct.pack_into("<III", data, 0x4e0, 0x1000, 0x1080, 0)
    return data


def run(exe, root):
    os.environ['DFA_CACHE'] = str(root / 'cache')
    path = root / "price.exe"

    def check(data, jump, valid=True, cases=(), partial=False):
        path.write_bytes(data)
        commands = ["explain entry 128", "explain detail=full entry 128", "asm func:entry 128",
                    "xref 1050", "xref 1058"]
        if cases:
            commands.append(f"explain {jump:x}[*] 128")
            commands += ["next" for i in range(128, len(cases), 128)]
        commands += [f"explain {jump:x}[{i}] 3" for i in range(len(cases))]
        result = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"],
                                         input=("\n".join(commands) + "\n").encode(), timeout=20)
        text, body, listing, refs, unused, *arms = map(json.loads, result.splitlines())
        for view in (text, body):
            assert ("switch (" in str(view["lines"])) == (valid and not partial), view
            assert ("unresolved indirect jump" in view["scope"]) == (not valid or partial), view
            assert ("alternate entry" in view["scope"]) == partial, view
            if partial:
                assert f"jump +0x{jump:x}," in view["scope"] and "known targets" in view["scope"], view
        addresses = {line["rva"] for line in listing["lines"]}
        assert (0x1050 in addresses) == valid and 0x1058 not in addresses, listing
        edges = [(line["rva"], line["text"]) for line in refs["lines"]]
        assert edges == ([(jump, "indirect-jump")] if valid else []), refs
        assert not unused["lines"], unused
        for start in range(0, len(cases), 128):
            page = arms.pop(0)
            assert [r["rva"] for r in page["lines"]] == list(cases[start:start+128]), page
            assert page["limited"] == (start+128 < len(cases)), page
        assert [arm["lines"][0]["rva"] for arm in arms] == list(cases), arms
        return str(text["lines"])

    def incomplete(data):
        # Individual targets can still be proven on the first visit.
        # An open back edge must prevent publication of a complete table.
        path.write_bytes(data)
        page = json.loads(subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"],
                                                  input=b"explain entry 128\n", timeout=20))
        assert "unresolved indirect jump" in page["scope"] and "switch (" not in str(page["lines"]), page

    # The guard and the table load need not read the same register.
    # Compare the actual low bits of both computations, including the
    # definitions reaching each input. Use a different register for
    # the image base, as well as an overlapping load destination.
    repeated = (0x1048, 0x1050, 0x1060)

    def recomputed(guard, index, valid=True):
        code = bytearray.fromhex(guard)
        code += bytes([0x77, 0x40 - len(code) - 2])
        code += bytes.fromhex(index + " 48 8d 15")
        code += struct.pack("<i", -(0x1000 + len(code) + 4))
        code += bytes.fromhex("8b 84 82 00 20 00 00 48 03 c2 ff e0")
        data = fixture(code)
        struct.pack_into("<3I", data, 0x400, *repeated)
        check(data, 0x1000 + len(code) - 2, valid=valid, cases=repeated if valid else ())

    word = "0f b7 c1 66 29 d0 66 83 f8 02"
    recomputed(word, "66 29 d1 0f b7 c1")
    recomputed("0f b6 c1 28 d0 3c 02", "28 d1 0f b6 c1")
    recomputed("8b c1 2b c2 83 f8 02", "29 d1 8b c1")
    recomputed("8b c1 2b c2 83 f8 02", "66 29 d1 0f b7 c1")
    recomputed("8d 41 d7 66 83 f8 02", "66 83 e9 29 0f b7 c1")
    recomputed("8d 04 11 83 f8 02", "01 ca 8b c2")
    for index in ("66 29 d1 8b c1",               # live high bits
                  "66 01 d1 0f b7 c1",            # plus instead of minus
                  "66 29 d9 0f b7 c1",            # another subtrahend
                  "b6 00 66 29 d1 0f b7 c1",      # overwrite DH
                  "b1 00 66 29 d1 0f b7 c1"):     # overwrite CL
        recomputed(word, index, False)
    recomputed("8d 41 d7 66 83 f8 02", "66 83 e9 28 0f b7 c1", False)
    recomputed("8b 01 2b c2 83 f8 02", "8b 01 2b c2", False)

    # A loop induction compare replaces flags but keeps nonvolatile
    # subregisters intact. One clobbering path reopens the dispatch.
    def narrow_loop(compare, extend, back, partial=False):
        code = bytearray.fromhex(compare)
        code += bytes([0x77, 0x40 - len(code) - 2])
        code += bytes.fromhex("4c 8d 3d")
        code += struct.pack("<i", -(0x1000 + len(code) + 4))
        header = len(code)
        code += bytes.fromhex(extend + " 41 8b 84 87 00 20 00 00 49 03 c7 ff e0")
        data = fixture(code)
        struct.pack_into("<3I", data, 0x400, *repeated)
        tail = bytes.fromhex(back)
        tail += bytes([0x72, (header - 0x48 - len(tail) - 2) & 255, 0xc3])
        assert len(tail) <= 8
        data[0x248:0x248+len(tail)] = tail
        if partial:
            incomplete(data)
        else:
            check(data, 0x1000 + len(code) - 2, cases=repeated)

    narrow_loop("66 83 fd 02", "0f b7 c5", "83 f9 04")
    narrow_loop("80 fb 02", "0f b6 c3", "83 f9 04")
    narrow_loop("66 83 fb 02", "0f b7 c3", "b7 01 83 f9 04", True)
    narrow_loop("80 fb 02", "0f b6 c3", "b3 05 83 f9 04", True)

    narrow_loop("66 83 fd 02", "0f b7 c5", "ff d6 83 f9 04")
    narrow_loop("66 83 fa 02", "0f b7 c2", "ff d6 83 f9 04", True)
    narrow_loop("66 83 fb 02", "0f b7 c3", "31 db 83 f9 04")

    # MSVC /O2 lowers a sparse classification to two tables rooted at
    # __ImageBase. Slot 2 is a plausible code address but has no selector.
    targets = (0x1048, 0x1050, 0x1058, 0x1060)
    mapping = (1, 3, 0, 0, 1, 3)
    cases = tuple(targets[i] for i in mapping)

    def compressed(lookup="41 0f b6 84 00", width=1, base=0x2040, copy="8b c1", extra="",
                   guard="83 f9 05 77 3b", slots=mapping):
        code = bytearray.fromhex(guard + " " + copy + " 4c 8d 05")
        code += struct.pack("<i", -(0x1000 + len(code) + 4))
        code += bytes.fromhex(lookup) + struct.pack("<I", base) + bytes.fromhex(extra)
        code += bytes.fromhex("41 8b 8c 80 00 20 00 00 49 03 c8 ff e1")
        data = fixture(code)
        struct.pack_into("<4I", data, 0x400, *targets)
        if base == 0x2040:
            struct.pack_into(f"<{len(slots)}" + ("B" if width == 1 else "H"), data, 0x440, *slots)
        return data, 0x1000 + len(code) - 2

    for lookup, width in (("41 0f b6 84 00", 1), ("42 0f b6 84 00", 1), ("41 0f b7 84 40", 2)):
        data, jump = compressed(lookup, width)
        view = check(data, jump, cases=cases)
        assert "ecx at +0x1000" in view and "default:+0x1040" in view, view
    # A predecessor cleared the high bits. A local LEA supplies the
    # same origin for the remap, RVA table and final addition.
    prior = "89 c8 eb 02 cc cc 83 f8 05 77 35"
    for lookup, width in (("41 0f b6 84 00", 1), ("42 0f b6 84 00", 1), ("41 0f b7 84 40", 2)):
        check(*compressed(lookup, width, guard=prior, copy=""), cases=cases)
    data, jump = compressed(guard=prior, copy="")
    data[0x260:0x264] = bytes.fromhex("89 d0 eb a2")
    check(data, jump, cases=cases)
    data[0x260:0x265] = bytes.fromhex("48 89 d0 eb a1")
    check(data, jump, valid=False)
    check(*compressed(guard="85 d2 74 02 89 c8 83 f8 05 77 35", copy=""), cases=cases, partial=True)
    check(*compressed(guard=prior.replace("f8", "fa"), copy=""), valid=False)
    check(*compressed(guard=prior, copy="48 89 d0"), valid=False)
    check(*compressed(guard=prior, copy="", extra="45 31 c0"), valid=False)
    # Scheduled byte and word clears are still writes to the enclosing
    # register. They cannot supply the missing high half of an index.
    for clear in ("40 30 ff", "45 30 ed", "66 31 db", "30 ff 40 30 f6"):
        check(*compressed(copy=clear + " 48 63 c1"), cases=cases)
    for clear in ("30 c0", "30 e4", "66 31 c0", "45 30 c0"):
        check(*compressed(extra=clear), valid=False)
    check(*compressed(copy="30 c9 48 63 c1"), valid=False)
    # Two predecessors meet at CMP after the image-base LEA. The
    # second can retain or rebuild R8, but must still run the guard.
    for branch, partial in (("eb d9", False), ("4c 8d 05 c9 ef ff ff eb d2", False),
                            ("4c 8d 05 ca ef ff ff eb d2", True), ("45 30 c0 eb d6", True),
                            ("eb de", True)):
        code = bytes.fromhex("4c 8d 05 f9 ef ff ff 85 d2 74 25 83 f9 05 77 30 89 c8 40 30 ff "
                             "41 0f b6 84 00 40 20 00 00 41 8b 8c 80 00 20 00 00 49 03 c8 ff e1")
        data = fixture(code)
        alt = bytes.fromhex(branch)
        data[0x230:0x230+len(alt)] = alt
        struct.pack_into("<4I", data, 0x400, *targets)
        struct.pack_into("<6B", data, 0x440, *mapping)
        check(data, 0x1029, cases=cases, partial=partial)
    # A returning interrupt could overwrite the upper half and retry.
    # Only the Windows user-mode fast-fail path ends unconditionally.
    for subsystem, stop, valid in ((2, "cd 29", True), (3, "cd 29", True),
                                    (1, "cd 29", False), (10, "cd 29", False), (3, "cd 2d", False)):
        data, jump = compressed(guard=prior, copy="")
        struct.pack_into("<H", data, 0x98+68, subsystem)
        data[0x240:0x247] = bytes.fromhex(stop+" 48 89 d0 eb bf")
        check(data, jump, valid=valid, cases=cases if valid else ())
    # A conditional dword definition clears the upper half whether or
    # not the move fires. A word and a qword do not establish that bound.
    for select, valid in (("0f 42 c1", True), ("0f 45 c2", True), ("0f 4c 02", True),
                          ("66 0f 42 c1", False), ("48 0f 42 c1", False)):
        displacement = 0x40 - len(bytes.fromhex(select)) - 5
        guard = select + f" 83 f8 05 77 {displacement:02x}"
        check(*compressed(guard=guard, copy=""), valid=valid, cases=cases if valid else ())
    # A check of ECX cannot bound a later choice of EAX.
    check(*compressed(guard="89 c8 83 f9 05 77 39", copy="0f 42 c2"), valid=False)
    # The sign extension is implicit in CBW/CWDE/CDQE. Only the
    # checked nonnegative interval may use the low source bits as
    # the complete index. CBW alone leaves the upper 48 bits of RAX.
    for compare, copy in (("83 f8 05", "48 98"), ("66 83 f8 05", "98"),
                          ("3c 05", "66 98 0f b7 c0"), ("83 f8 05", "48 63 c0")):
        limit = 0x40 - len(bytes.fromhex(compare)) - 2
        guard = compare + f" 77 {limit:02x}"
        check(*compressed(guard=guard, copy=copy), cases=cases)
    for guard, copy in (("3c 05 77 3c", "66 98"), ("3c 05 77 3c", "66 0f be c0"),
                        ("66 83 f8 05 77 3a", "48 98"), ("83 f8 05 77 3b", "ff c0 48 98")):
        check(*compressed(guard=guard, copy=copy), valid=False)

    # Signed arithmetic for another result may run alongside the two
    # lookups. CDQ writes EDX implicitly, including when EDX is the row.
    for sign in ("66 99", "99", "48 99"):
        check(*compressed(extra=sign+" 83 e2 0f c1 fa 04"), cases=cases)
        data, jump = compressed(lookup="41 0f b6 94 00", extra=sign)
        data[0x200+jump-0x1000-8] = 0x90  # MOV ECX,[R8+RDX*4+0x2000]
        check(data, jump, valid=False)
    check(*compressed(extra="41 c1 fb 04"), cases=cases)
    check(*compressed(extra="c1 f8 04"), valid=False)
    check(*compressed(extra="49 c1 f8 04"), valid=False)

    # A compact switch keeps the dispatch address. The original selector,
    # table operations and instructions remain in the other two views.
    for guard, copy, mnemonic in (("83 f8 05 77 3b", "48 98", "cdqe"),
                                   ("66 83 f8 05 77 3a", "98", "cwde")):
        data, jump = compressed(guard=guard, copy=copy)
        path.write_bytes(data)
        result = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"],
            input=(b"explain entry 1 4\nasm @1 1\nexplain detail=full entry 128\nasm func:entry 128\n"
                   b"explain entry 128\n"), timeout=20)
        page, raw, detail, listing, brief = map(json.loads, result.splitlines())
        row = page["lines"][0]
        assert row["rva"] == jump and row["text"].startswith("switch ("), page
        assert raw["lines"] == [{"rva": jump, "text": "jmp rcx"}], raw
        assert mnemonic in [line["text"] for line in listing["lines"]]
        assert "add rcx, r8" in str(detail) and "0x2040" in str(detail)
        assert "0x2040" not in str(brief) and "image+" not in str(brief)
        assert "inline assembly" not in brief["scope"] and row["text"] in str(brief)

    # Only accept a separate trap if it ends the record or can resume
    # at an existing instruction. An unvisited gap, and a trap inside
    # the case before the first overwrite, must both block the fold.
    for offset in (0x47, 0x7f):
        data, jump = compressed(guard=f"83 f8 05 77 {offset-5:02x}", copy="48 98")
        view = check(data, jump, cases=cases)
        assert "int3" in view and "add rcx, r8" not in view and "0x2000" not in view, view
    for offset, op in ((0x240, "cc"), (0x248, "cc"), (0x248, "48 89 01 31 c0 c3"), (0x248, "0f 92 c0 c3")):
        data, jump = compressed(guard="83 f8 05 77 3b", copy="48 98")
        raw = bytes.fromhex(op)
        data[offset:offset+len(raw)] = raw
        view = check(data, jump, cases=cases)
        assert "add rcx, r8" in view and "0x2000" in view, view

    # A sign-extending load followed by a comparison with its own low
    # dword can prove the index. A second load is an independent read.
    load_guard = "48 63 01 83 f8 05 77 38"
    check(*compressed(guard=load_guard, copy=""), cases=cases)
    check(*compressed(guard=load_guard, copy="48 63 01"), valid=False)
    check(*compressed(guard="48 63 01 83 fa 05 77 38", copy=""), valid=False)

    # A masked input whose sign bit is clear also needs no default.
    # The entire domain must be present, including the last two slots.
    all_slots = mapping + (0, 1)
    masked, jump = compressed(guard="83 e0 07", copy="48 98", slots=all_slots)
    check(masked, jump, cases=tuple(targets[i] for i in all_slots))
    masked[0x446:0x448] = b"\x66\x90"
    check(masked, jump, valid=False)
    # An unrelated counter update must neither cut the proof short
    # nor disappear from the listing. Writes to the index do matter.
    data, jump = compressed(guard="83 f8 05 77 3b", copy="48 98 ff c2")
    view = check(data, jump, cases=cases)
    assert "edx" in view, view
    check(*compressed(guard="83 f8 05 77 3b", copy="48 98 ff c8"), valid=False)
    check(*compressed(guard="83 f8 05 77 3b", copy="48 98", extra="45 31 c0"), valid=False)

    # Put __ImageBase in R8 before an unconditional edge. Both the
    # remapping load and the final RVA lookup must still see this R8.
    def shared_base(prefix="90 90", update="", after=""):
        code = bytearray.fromhex(prefix+" 4c 8d 05 f7 ef ff ff eb 05 cc cc cc cc cc "
                                 "83 f8 05 77 2b 48 98 "+update+" 41 0f b6 84 00 40 20 00 00 "
                                 "41 8b 8c 80 00 20 00 00 49 03 c8 "+after+" ff e1")
        data = fixture(code)
        struct.pack_into("<4I", data, 0x400, *targets)
        data[0x440:0x446] = bytes(mapping)
        return data, 0x1000 + len(code)-2

    check(*shared_base(), cases=cases)
    check(*shared_base(after="31 d2"), cases=cases)
    check(*shared_base(prefix="75 0e"), valid=False)
    check(*shared_base(update="45 31 c0"), valid=False)
    check(*shared_base(after="ff c1"), valid=False)
    data, jump = shared_base()
    # A back edge that destroys the origin forbids an exhaustive switch.
    data[0x260:0x265] = bytes.fromhex("45 31 c0 eb ab")
    path.write_bytes(data)
    out = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"],
                                  input=b"explain entry 128\nxref 1058\n", timeout=20)
    body, hole = map(json.loads, out.splitlines())
    assert "switch (" not in str(body["lines"]) and "partial" in body["scope"], body
    assert not hole["lines"], hole

    # A signed lookup should bind to its original storage operation,
    # independently of how the register extension is spelled.
    code = "83 f8 01 77 3b 48 98 4c 8d 05 f2 0f 00 00 49 63 04 80 49 03 c0 ff e0"
    data = fixture(bytes.fromhex(code))
    struct.pack_into("<ii", data, 0x400, 0x1048-0x2000, 0x1050-0x2000)
    check(data, 0x1015, cases=targets[:2])

    # RAX indexes two direct RVA slots, RCX holds the image base and
    # then the offset. The final addition must use an equivalent LEA.
    def split_base(adjust=0, advance="ff c2"):
        code = bytearray.fromhex("83 f8 01 77 3b 48 98 48 8d 0d f2 ef ff ff "+advance+
                                 " 8b 8c 81 00 20 00 00 48 8d 05")
        code += struct.pack("<i", adjust-(0x1000+len(code)+4))
        code += bytes.fromhex("48 03 c8 ff e1")
        data = fixture(code)
        struct.pack_into("<II", data, 0x400, *targets[:2])
        return data, 0x1000+len(code)-2

    check(*split_base(), cases=targets[:2])
    check(*split_base(adjust=8), valid=False)
    check(*split_base(advance="ff c0"), valid=False)
    # Case 1 retries after the initial MOVZX. Check all high bits at
    # the first lookup. A preloaded image base may need restoring too.
    for remap in (False, True):
        if remap:
            base_data, jump = compressed(guard="0f b7 c1 83 f8 05 77 38", copy="")
            head, restore, low, slots = 0x1003, "", "89 d0", cases
        else:
            code = bytes.fromhex("48 8d 0d f9 ef ff ff 0f b6 da 83 fb 01 77 31 "
                                 "8b 8c 99 00 20 00 00 48 8d 05 e3 ef ff ff 48 03 c8 ff e1")
            base_data, jump = fixture(code), 0x1020
            struct.pack_into("<3I", base_data, 0x400, *targets[:3])
            head, restore, low, slots = 0x100a, "48 8d 0d a9 ef ff ff ", "89 d3", targets[:2]
        for setup, advance, partial in ((restore, 0, False), (restore + low, 0, False),
                                        (restore + "48 " + low, 0, True), (restore + low, 5, True),
                                        (low, 0, not remap)):
            data = base_data.copy()
            retry = bytes.fromhex(setup)
            retry += bytes([0xeb, (head + advance - 0x1052 - len(retry)) & 255])
            data[0x250:0x250 + len(retry)] = retry
            check(data, jump, cases=slots, partial=partial)

    # Nine inline dwords followed by padding cannot cover sixteen slots.
    code = bytes.fromhex("83 e0 0f 48 98 4c 8d 05 f4 ef ff ff 41 8b 8c 80 00 20 00 00 49 03 c8 ff e1")
    jump = 0x1000 + len(code)-2
    data = fixture(code)
    struct.pack_into("<9I", data, 0x400, *(targets[:2]*5)[:9])
    data[0x424:0x440] = b"\xcc"*28
    check(data, jump, valid=False)

    # A masked selector also occurs without a default check. Repeated
    # targets cross the case pagination and alias-grouping thresholds.
    slots = (mapping * 6)[:32]
    data, jump = compressed("41 0f b6 84 08", guard="83 e1 1f", copy="", slots=slots)
    view = check(data, jump, cases=tuple(targets[i] for i in slots))
    assert "rcx at +0x100a" in view and "default:" not in view, view
    check(*compressed("41 0f b6 84 08", guard="80 e1 1f", copy="", slots=slots), valid=False)
    for mutation in (dict(copy="8b c2"), dict(copy="48 8b c1"), dict(extra="89 d0"),
                     dict(lookup="41 0f b6 84 40"), dict(lookup="41 0f be 84 00"),
                     dict(base=0x20fe), dict(base=0x2000)):
        check(*compressed(**mutation), valid=False)
    data, jump = compressed()
    data[0x441] = 6
    struct.pack_into("<I", data, 0x418, 0x1048)
    check(data, jump, valid=False)
    data, jump = compressed(base=0x1070)
    data[0x270:0x276] = bytes(mapping)
    check(data, jump, cases=cases)
    # Independently reject writable selector and destination tables.
    for section in (0, 1):
        damaged = data.copy()
        struct.pack_into("<I", damaged, 0x98 + 240 + 40 * section + 36,
                         0xe0000020 if not section else 0xc0000040)
        check(damaged, jump, valid=False)
    struct.pack_into("<I", data, 0x404, 0x1070)
    check(data, jump, valid=False)

    # GCC-style signed offsets. The copy and LEA may be scheduled before
    # the conditional branch. An arithmetic operation would replace flags.
    def relative(before="", after="89 c9", combine="4c 01 c0 ff e0", limit=1, prefix="", bias=0,
                 compare="83 f9", load="49 63 04 88"):
        code = bytearray.fromhex(prefix + " " + compare) + bytes([limit]) + bytes.fromhex(before)
        code += bytes([0x77, 0x40 - len(code) - 2]) + bytes.fromhex(after + " 4c 8d 05")
        code += struct.pack("<i", 0x1000 - len(code) - 4)
        code += bytes.fromhex(load + " " + combine)
        data = fixture(code)
        struct.pack_into("<ii", data, 0x400, 0x1048 - 0x2000 - bias, 0x1050 - 0x2000 - bias)
        return data, 0x1000 + len(code) - (3 if combine.endswith("41 ff e0") else 2)

    # The comparison checks ESI while an earlier block proves that
    # RSI has no high bits. Independent updates can straddle the load.
    def scheduled(prefix="41 0f b6 f6 ff ce eb 01 cc", before="", after="45 31 ed"):
        code = bytearray.fromhex(prefix + " 83 fe 01")
        code += bytes([0x77, 0x40 - len(code) - 2]) + bytes.fromhex("48 8d 3d")
        code += struct.pack("<i", 0x1000 - len(code) - 4)
        code += bytes.fromhex(before + " 4c 63 14 b7 49 01 fa " + after + " 41 ff e2")
        data = fixture(code)
        struct.pack_into("<3i", data, 0x400, *(ip - 0x2000 for ip in targets[:3]))
        return data, 0x1000 + len(code) - 3

    for before, after in (("", "45 31 ed"), ("45 31 ed", ""), ("", "41 ff c5"), ("", "41 ff cd")):
        check(*scheduled(before=before, after=after), cases=targets[:2])
    for prefix in ("85 d2 74 05 89 ce eb 01 cc", "48 89 ce eb 01 cc"):
        check(*scheduled(prefix), valid=False)
    for before, after in (("31 ff", ""), ("40 30 f6", ""), ("44 89 c6", "45 31 ed"), ("", "45 31 d2")):
        check(*scheduled(before=before, after=after), valid=False)

    # A bit scan of a nonzero mask picks one of four groups. The fifth
    # offset would be plausible if a zero mask could enter TZCNT.
    groups = (0x1048, 0x1050, 0x1060, 0x1050)

    def scanned(prefix, scan="f3 48 0f bc c1", shift=4):
        code = bytearray.fromhex(prefix + " " + scan + " 89 c1 c1 e9") + bytes([shift])
        code += bytes.fromhex("48 8d 15") + struct.pack("<i", 0x1000 - len(code) - 7)
        code += bytes.fromhex("48 63 04 8a 48 01 d0 ff e0")
        data = fixture(code)
        struct.pack_into("<5i", data, 0x400, *(ip - 0x2000 for ip in groups + (0x1058,)))
        return data, 0x1000 + len(code) - 2

    for guard in ("48 85 c9 74 3b", "85 c9 74 3c", "48 83 f9 00 74 3a",
                  "48 09 d1 74 3b c4 e2 e8 f3 c9 75 34"):
        check(*scanned(guard), cases=groups)
    check(*scanned("48 85 c9 74 3b", "48 0f bc c1"), cases=groups)
    check(*scanned("85 c9 74 3c", "f3 0f bc c1", 3), cases=groups)
    check(*scanned("", "48 0f bc c1"), valid=False)
    check(*scanned("48 85 c9 74 3b", "f3 0f bc c1", 3), valid=False)
    for guard in ("", "48 85 c9 75 3b", "48 85 d2 74 3b", "85 d2 74 05 48 85 c9 74 37",
                  "48 85 c9 74 3b b1 00", "48 85 c9 74 3b 89 c9",
                  "48 09 d1 74 3b c4 e2 f0 f3 c9 75 34"):
        check(*scanned(guard), valid=False)

    # Unsigned conditional copies first cap x at 9, then select x if
    # x < 6 or x-4 otherwise. The subtraction may wrap on the copy path.
    folded_cases = (0x1048, 0x1050, 0x1060, 0x1048, 0x1060, 0x1050)
    cap = "31 c0 83 fe 0a 0f 42 c6"
    fold = "83 f8 06 40 0f 93 c5 0f 42 d0"

    def folded(first=cap, offset="8d 50 fc", second=fold, sibling=None):
        def lookup(ip, setup):
            code = bytearray.fromhex(setup + " be 01 00 00 00 48 8d 05")
            code += struct.pack("<i", 0x2000 - ip - len(code) - 4)
            return code + bytes.fromhex("48 63 0c 90 48 01 c1 ff e1")

        code = bytearray.fromhex(" ".join((first, offset, second, "40 08 cd")))
        if sibling is not None:
            code += bytes([0x75, 0x68 - len(code) - 2])
        code += lookup(0x1000 + len(code), "")
        data = fixture(code)
        struct.pack_into("<7i", data, 0x400, *(ip - 0x2000 for ip in folded_cases + (0x1058,)))
        if sibling is None:
            return data, 0x1000 + len(code) - 2
        other = lookup(0x1068, sibling)
        data[0x268:0x268 + len(other)] = other
        return data, 0x1000 + len(code) - 2, 0x1068 + len(other) - 2

    check(*folded(), cases=folded_cases)
    check(*folded("31 c0 83 fe 09 0f 46 c6", second="83 f8 05 0f 46 d0"), cases=folded_cases)
    check(*folded("89 f0 83 e0 07", "8d 50 fc 41 83 c7 01"), cases=folded_cases)
    for first in ("31 c0 83 fe 0b 0f 42 c6", "31 c0 83 ff 0a 0f 42 c6",
                  "85 c9 74 0b " + cap):
        check(*folded(first), valid=False)
    for offset in ("8d 50 fd", "8d 50 f9", "8d 57 fc", "8d 50 fc b0 00", "8d 50 fc b2 24"):
        check(*folded(offset=offset), valid=False)
    check(*folded(second="83 f8 06 09 c9 0f 42 d0"), valid=False)
    # Keep both candidate tables private until every sibling closes.
    for sibling, valid in (("", True), ("31 ff", True), ("44 89 ca", False), ("b2 08", False)):
        data, left, right = folded(sibling=sibling)
        path.write_bytes(data)
        commands = f"explain entry 64\nexplain {left:x}[*] 8\nexplain {right:x}[*] 8\nxref 1050\nxref 1058\n"
        result = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"], input=commands.encode(), timeout=20)
        body, a, b, refs, unused = map(json.loads, result.splitlines())
        assert ("unresolved indirect jump" in body["scope"]) != valid, body
        for table in (a, b):
            assert table.get("scope", "").startswith("switch;") == valid, table
            if valid:
                assert [r["rva"] for r in table["lines"]] == list(folded_cases), table
        assert [r["rva"] for r in refs["lines"]] == ([left, right] if valid else []), refs
        assert not unused["lines"], unused

    # Check a dword argument through one register and reload it through
    # another. Equality depends on the entry-relative slot, not the
    # spelling of the displacement or the order of independent stores.
    def reread(between="", after="8b 44 24 28", first="44 8b 4c 24 28", guard="49 83 f9 01"):
        code = bytearray.fromhex(" ".join((first, between, guard)))
        code += bytes([0x77, 0x40 - len(code) - 2]) + bytes.fromhex(after + " 48 8d 0d")
        code += struct.pack("<i", 0x1000 - len(code) - 4)
        code += bytes.fromhex("48 63 04 81 48 01 c8 ff e0")
        data = fixture(code)
        struct.pack_into("<3i", data, 0x400, *(ip - 0x2000 for ip in targets[:3]))
        return data, 0x1000 + len(code) - 2

    check(*reread(guard="41 83 f9 01"), cases=targets[:2])
    for store in ("", "89 44 24 24", "89 44 24 2c", "85 d2 74 04 89 44 24 24"):
        check(*reread(store), cases=targets[:2])
    for adjust, load in (("48 83 ec 20", "8b 44 24 48"), ("48 8d 6c 24 10", "8b 45 18"), ("53", "8b 44 24 30")):
        check(*reread(adjust, load), cases=targets[:2])
    for store in ("41 b1 00", "89 44 24 25", "88 44 24 2b", "89 01", "48 83 ec 20",
                  "0f ab 54 24 08", "85 d2 74 02 89 01"):
        check(*reread(store), valid=False)
    for load in ("8b 44 24 2c", "48 8b 44 24 28", "41 b1 00 8b 44 24 28", "65 8b 44 24 28"):
        check(*reread(after=load), valid=False)
    check(*reread(first="85 d2 74 05 44 8b 4c 24 28"), valid=False)
    check(*reread(guard="49 83 f8 01"), valid=False)
    check(*reread("ff d3", first="44 8b 64 24 28", guard="49 83 fc 01"), valid=False)

    # Clang -O0 saves the selector before SUB destroys it. The checked
    # register need not be the register reloaded on the in-range edge.
    save, restore = "48 89 4c 24 08", "48 8b 4c 24 08"

    def spilled(prefix=save, compare="48 83 e9", after=restore, **kwargs):
        return relative(prefix=prefix, compare=compare, after=after, **kwargs)

    view = check(*spilled(), cases=targets[:2])
    assert "rcx at +0x1005" in view and "default:+0x1040" in view, view
    view = check(*spilled("48 89 45 e0", "48 83 e8", "48 8b 4d e0"), cases=targets[:2])
    assert "rax at +0x1004" in view, view
    data, jump = spilled(limit=2)
    data[0x209] = 0x73  # JAE instead of JA
    check(data, jump, cases=targets[:2])
    data[0x209] = 0x72  # JB takes the in-range edge.
    check(data, jump, valid=False)
    for read in ("8b 4c 24 08", "48 63 4c 24 08"):
        check(*spilled("89 4c 24 08", "83 e9", read), cases=targets[:2])
    check(*spilled(compare="48 83 f9"), cases=targets[:2])  # CMP also preserves the saved copy.
    # Disjoint writes are harmless. The guard no longer needs RCX after
    # SUB, and a write to the saved bytes after the reload is too late.
    check(*spilled(prefix=save+" 48 89 54 24 00", before="48 89 d1 48 89 54 24 10",
                   after=restore+" 89 54 24 08"), cases=targets[:2])
    for args in (
            dict(prefix=""), dict(prefix=restore), dict(prefix="48 89 54 24 08"), dict(prefix=save+" b5 00"),
            dict(prefix="48 89 44 24 08 48 98", compare="48 83 e8"),  # CDQE changes RAX.
            dict(prefix="48 89 64 24 08", compare="48 83 ec"),      # SUB changes the frame base.
            dict(prefix="48 89 4a 08", after="48 8b 4a 08"),
            dict(prefix=save+" eb 02 cc cc"), dict(prefix="67 "+save),
            dict(prefix="89 4c 24 08"), dict(compare="83 e9"), dict(after="8b 4c 24 08"),
            dict(before=save), dict(before="85 d2"), dict(before="66 89 54 24 07"),
            dict(after="88 54 24 0f "+restore), dict(after="89 12 "+restore),
            dict(after="48 89 d4 "+restore), dict(after="52 "+restore),
            dict(after="48 8b 4d 08"), dict(after="48 8b 4c 24 10"), dict(after="65 "+restore),
            dict(after=""), dict(after=restore+" 48 89 d1")):
        check(*spilled(**args), valid=False)
    # A path entering at the save repeats the entire proof. Entering at
    # SUB or at the reload skips a dependency, including on a case back edge.
    check(*spilled(prefix="85 d2 75 01 90 "+save), cases=targets[:2])
    for skip in ("05", "0b"):
        check(*spilled(prefix="85 d2 75 "+skip+" "+save), partial=True, cases=targets[:2])
    for dest in (0x1000, 0x1005):
        data, jump = spilled()
        data[0x248:0x24a] = bytes([0xeb, (dest-0x104a) & 255])
        check(data, jump, partial=dest != 0x1000, cases=targets[:2])

    # A producer in an earlier block is not part of the straight-line
    # table pattern. On the unsigned in-range edge the checked low dword
    # determines the entire index, if every predecessor extended it.
    for producer in ("48 63 ca", "48 63 0a", "48 0f be 0a", "48 0f bf 0a",
                     "48 63 02 48 89 c1", "48 98 48 89 c1", "48 63 c9 0f 94 c1",
                     "48 63 c9 80 e1 07", "48 63 c9 88 d5", "48 63 ca 66 8b 0a"):
        check(*relative(prefix=producer+" eb 02 cc cc", after=""), cases=targets[:2])
    for producer in ("48 89 d1", "48 63 ca 48 89 d1", "48 63 ca 48 c1 e1 20",
                     "48 89 d1 80 e1 07", "48 89 d1 88 d5", "48 8b 0a 66 8b 0a",
                     "48 63 ca 48 b9 01 00 00 00 01 00 00 00", "48 63 ca e8 64 00 00 00"):
        check(*relative(prefix=producer+" eb 02 cc cc", after=""), valid=False)
    for other, valid in (("48 63 ca", True), ("89 d1 90", True), ("48 89 d1", False)):
        prefix = "45 85 c0 75 05 48 63 0a eb 03 "+other+" eb 02 cc cc"
        check(*relative(prefix=prefix, after=""), valid=valid, cases=targets[:2] if valid else ())
    # A sub-dword test still admits a negative sign-extended input.
    check(*relative(prefix="48 63 ca eb 02 cc cc", compare="66 83 f9", after=""), valid=False)
    data, jump = relative(prefix="48 63 ca eb 02 cc cc", after="")
    data[0x248:0x24d] = bytes.fromhex("48 89 d1 eb ba")  # back to CMP with arbitrary high bits
    incomplete(data)

    # Here R8 and the full selector are both established outside the
    # block. Check the subscript of the first read, before MOVZX replaces
    # it with the physical row index for the second table.
    for producer, valid in (("48 63 c1", True), ("48 89 c8", False)):
        data, jump = shared_base()
        data[0x209:0x210] = bytes.fromhex(producer+" eb 02 cc cc")
        data[0x215:0x217] = bytes.fromhex("90 90")
        check(data, jump, valid=valid, cases=cases if valid else ())

    # Repeating a biased index after the guard is exact only with the
    # same register definitions. Neither a second read nor RIP qualifies.
    for left, right, valid in (
            ("8d 41 ec", "8d 41 ec", True), ("8d 41 ec", "8d 51 ec", True),
            ("8d 44 51 ec", "8d 44 51 ec", True),
            ("8d 41 ec", "8d 41 ed", False), ("8d 41 ec", "8d 42 ec", False),
            ("8d 41 ec", "8b ca 8d 41 ec", False), ("8d 41 ec", "8d 40 ec", False),
            ("8d 44 51 ec", "8d 44 91 ec", False), ("8d 44 51 ec", "8b d1 8d 44 51 ec", False),
            ("8d 05 10 00 00 00", "8d 05 10 00 00 00", False)):
        guard = left+f" 83 f8 05 77 {0x40-len(bytes.fromhex(left))-5:02x}"
        copy = right+(" 48 63 c2" if right.startswith("8d 51") else " 48 98")
        check(*compressed(guard=guard, copy=copy), valid=valid, cases=cases if valid else ())

    for args in (dict(before="4c 8d 52 08 89 c9 90", after=""), dict(after="0f b6 c9"),
                 dict(before="0f b7 c9", after=""), dict(combine="49 01 c0 41 ff e0"),
                 dict(combine="49 8d 54 00 04 ff e2", bias=4),
                 dict(combine="48 89 c2 49 8d 04 10 48 89 c1 ff e1")):
        check(*relative(**args), cases=targets[:2])
    for args in (dict(before="83 c2 01"), dict(before="89 d1"), dict(after="0f b6 ca"),
                 dict(after=""), dict(combine="49 8d 14 40 ff e2"),
                 dict(combine="49 8d 14 00 89 d2 ff e2"), dict(combine="49 89 c0 49 01 c0 41 ff e0")):
        check(*relative(**args), valid=False)

    # An unrelated decrement does not remove the range default, even
    # if the suffix alone can be bounded through a predecessor query.
    for counter in ("48 ff ca", "ff ca"):
        view = check(*relative(prefix="83 e1 03", after=counter+" 89 c9"), cases=targets[:2])
        assert "ecx at +0x1003" in view and "default:+0x1040" in view, view

    # A register can be cleared after its final use in the dispatch,
    # even between the offset load and the ADD or after copying the sum.
    view = check(*relative(compare="80 f9", after="31 d2 0f b6 c9",
                           combine="4c 01 c0 45 31 c0 ff e0"), cases=targets[:2])
    assert "cl at +0x1000" in view and "default:+0x1040" in view, view
    assert "edx=0" in view and "xor r8d, r8d" in view, view
    for combine in ("31 d2 4c 01 c0 ff e0", "4c 01 c0 48 31 c9 ff e0",
                    "4c 01 c0 48 89 c2 31 c0 ff e2", "49 01 c0 31 c0 41 ff e0"):
        check(*relative(combine=combine), cases=targets[:2])
    # An independent two-register XOR can straddle the final ADD.
    # Its actual destination still invalidates any value needed later.
    for combine in ("31 f2 4c 01 c0 ff e0", "4c 01 c0 48 31 f2 ff e0"):
        view = check(*relative(combine=combine), cases=targets[:2])
        assert "^=" in view or "xor " in view, view
    check(*relative(before="31 f2"), valid=False)
    check(*relative(after="89 c9 31 f1"), valid=False)
    for combine in ("41 31 d0 4c 01 c0 ff e0", "31 f0 4c 01 c0 ff e0", "4c 01 c0 31 f0 ff e0"):
        check(*relative(combine=combine), valid=False)
    for spill in ("0f 11 44 24 08", "0f 29 45 e0", "f3 0f 7f 44 24 10", "66 0f 7f 45 e0"):
        check(*relative(combine=spill+" 4c 01 c0 ff e0"), cases=targets[:2])
    check(*spilled(after="0f 11 44 24 08 " + restore), valid=False)
    # These writes replace the compare flags, base, offset or destination.
    check(*relative(before="31 d2"), valid=False)
    for combine in ("45 31 c0 4c 01 c0 ff e0", "31 c0 4c 01 c0 ff e0",
                    "4c 01 c0 31 c0 ff e0", "4c 01 c0 31 d2 31 c0 ff e0",
                    "45 30 c0 4c 01 c0 ff e0", "30 e4 4c 01 c0 ff e0", "4c 01 c0 30 c0 ff e0"):
        check(*relative(combine=combine), valid=False)
    # Comparing ECX leaves the high half of RCX unknown. A bypass of
    # the compare can only justify a partial switch at this entry.
    tail = "4c 01 c0 31 d2 ff e0"
    check(*relative(after="", combine=tail), valid=False)
    check(*relative(prefix="85 d2 75 05", combine=tail), cases=targets[:2], partial=True)

    # Preserve an existing suffix proof. A clear of the index means slot
    # zero alone. An independently masked table must keep all four slots.
    data, jump = relative(after="89 c9 31 c9")
    path.write_bytes(data)
    commands = f"explain {jump:x}[*] 8\nexplain {jump:x}[1] 1\nxref 1050\n"
    out = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"], input=commands.encode(), timeout=20)
    first, miss, refs = map(json.loads, out.splitlines())
    assert [line["rva"] for line in first["lines"]] == [0x1048], first
    assert "error" in miss and not refs["lines"], (miss, refs)
    data, jump = relative(after="31 d2 83 e1 03")
    struct.pack_into("<ii", data, 0x408, 0x1060-0x2000, 0x1048-0x2000)
    view = check(data, jump, cases=(0x1048, 0x1050, 0x1060, 0x1048))
    assert "default:" not in view, view

    # Slot zero leads to a second table stored immediately after the first.
    # Using the first base for both would invent a valid target at 0x1058.
    data, jump = relative(combine="4c 01 c0 31 c9 ff e0")
    nested = bytes.fromhex("83 fa 01 77 1b 89 d2 4c 8d 05 da 0f 00 00 49 63 04 90 4c 01 c0 ff e0")
    data[0x220:0x220+len(nested)] = nested
    struct.pack_into("<i", data, 0x400, 0x1020 - 0x2000)
    struct.pack_into("<ii", data, 0x408, 0x1060 - 0x2008, 0x1040 - 0x2008)
    view = check(data, jump, cases=(0x1020, 0x1050))
    assert view.count("switch (") == 2 and "+0x1060" in view, view

    # A signed upper check and a distinct unsigned switch guard can
    # share CMP flags. Both outgoing edges remain in the parent body.
    data, jump = relative(before="7f 5b")
    view = check(data, jump, cases=targets[:2])
    assert "default:+0x1040" in view and "i32(ecx) > 1" in view and "eax=96" in view, view
    check(*relative(before="7f 5b", after="89 d1"), valid=False)
    check(*relative(before="7f 5b 85 c0"), valid=False)

    # Loop setup after a separate entry block. A retry targets the
    # block with the reload, never the interior of the reload or the table.
    for branch, delta, valid in (("eb 02", 0xf5, True), ("75 09", 0xf5, False),
                                 ("eb 02", 0xf6, False)):
        code = bytes.fromhex(branch+" cc cc 488d35 f50f0000 4889cb 0fb60a 83f901 77")
        code += bytes([delta])+bytes.fromhex("4863048e 4801f0 ffe0")
        data = fixture(code)
        struct.pack_into("<ii", data, 0x400, 0x1048-0x2000, 0x1050-0x2000)
        if delta == 0xf6:
            path.write_bytes(data)
            output = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"],
                                             input=b"explain entry 64\nxref 1050\n", timeout=20)
            body, edges = map(json.loads, output.splitlines())
            assert "switch (" not in str(body["lines"]) and not edges["lines"], (body, edges)
        else:
            check(data, 0x101d, valid=valid, cases=targets[:2] if valid else ())

    # Clang can check the loop input and switch with consecutive JA
    # instructions. Only the first JA supplies the default, even when
    # the second targets a different continuation.
    view = check(*relative(after="77 59 89 c9"), cases=targets[:2])
    assert "default:+0x1040" in view and "default:+0x1060" not in view, view
    check(*relative(after="77 59 89 d1"), valid=False)
    data, jump = relative(after="73 59 89 c9", limit=2)
    data[0x203] = 0x73
    assert "default:+0x1040" in check(data, jump, cases=targets[:2])
    # JA then JAE are different. The second still excludes equality.
    data, jump = relative(after="73 59 89 c9")
    path.write_bytes(data)
    result = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"],
                                     input=b"asm func:entry 128\nxref 1050\n", timeout=20)
    listing, refs = map(json.loads, result.splitlines())
    assert 0x1050 not in {line["rva"] for line in listing["lines"]} and not refs["lines"], (listing, refs)

    # GCC labels-as-values use a code label as the origin, independent
    # of the read-only table. GCC folds a 64-bit load into ADD.
    def label_offsets(load, fmt, origin=0x1060, table=0x2000):
        add = "48 01 d0" if load else "49 03 14 c8"
        combine = "48 8d 15 00 00 00 00 " + add + (" ff e0" if load else " ff e2")
        data, jump = relative(load=load, combine=combine)
        after_lea = jump - len(bytes.fromhex(add))
        struct.pack_into("<i", data, after_lea - 0x1000 + 0x200 - 4, origin - after_lea)
        struct.pack_into("<i", data, 0x20a, table - 0x100e)
        struct.pack_into("<3" + fmt, data, 0x400 + table - 0x2000, *(ip - origin for ip in targets[:3]))
        return data, jump

    for load, fmt in (("49 0f be 04 08", "b"), ("4a 0f be 04 01", "b"),
                      ("49 0f bf 04 48", "h"), ("49 8b 04 c8", "q"), ("", "q")):
        check(*label_offsets(load, fmt), cases=targets[:2])
    for load, fmt in (("41 0f b6 04 08", "B"), ("49 0f b7 04 48", "H")):
        check(*label_offsets(load, fmt, 0x1048), cases=targets[:2])
    # Mismatched scale, zeroed upper bits, and unsigned interpretation
    # of negative offsets must never produce the signed destinations.
    for load, fmt in (("49 0f bf 04 08", "h"), ("41 0f be 04 08", "b"),
                      ("41 0f b6 04 08", "b"), ("41 0f b7 04 48", "h")):
        check(*label_offsets(load, fmt), valid=False)
    for invalid in (2**63 - 1, -(2**63), 0x1000 - 0x1060, 0x2000 - 0x1060):
        data, jump = label_offsets("", "q")
        struct.pack_into("<q", data, 0x400, invalid)
        check(data, jump, valid=False)
    # Both slots must fit inside the mapped section, even when the raw
    # file has alignment padding that contains another plausible offset.
    for load, fmt in (("49 0f be 04 08", "b"), ("49 0f bf 04 48", "h"), ("", "q")):
        size = struct.calcsize("<" + fmt)
        check(*label_offsets(load, fmt, table=0x2100 - 2 * size), cases=targets[:2])
        check(*label_offsets(load, fmt, table=0x2100 - size), valid=False)
    data, jump = label_offsets("49 0f be 04 08", "b")
    data[0x200:0x205] = bytes.fromhex("0f b6 c9 90 90")
    check(data, jump, valid=False)

    # Scheduling across JA may update independent integer or XMM values.
    # A write to the selector invalidates its proof. The implicit string
    # MOVSD cannot be treated as the scalar move with an XMM destination.
    for op in ("49 ff cf", "48 c1 e5 04", "f2 4c 0f 2c e8", "f3 0f 10 02 f2 0f 10 0a"):
        check(*relative(after="89 c9 " + op), cases=targets[:2])
    for op in ("48 ff c9", "48 c1 e1 04", "f2 48 0f 2c c8"):
        check(*relative(after="89 c9 " + op), valid=False)
    check(*relative(after="89 ce a5", load="49 63 04 b0"), valid=False)
    check(*relative(after="89 c9 f3 a5"), valid=False)
    # The high bit in a byte guard is part of the unsigned upper limit.
    # The same imm8 encoding sign-extends for a 32-bit operand.
    data = fixture(bytes.fromhex("80 f9 cf 77 3b 0f b6 c9 4c 8d 05 f1 11 00 00 "
                                 "49 63 04 88 4c 01 c0 ff e0"))
    data.extend(bytes(0x400))
    struct.pack_into("<III", data, 0x98 + 240 + 40 + 8, 0x600, 0x2000, 0x600)
    arms = (0x1048,) * 207 + (0x1050,)
    struct.pack_into("<209i", data, 0x600, *(ip - 0x2200 for ip in (*arms, 0x1058)))
    check(data, 0x1016, cases=arms)
    data[0x200] = 0x83
    check(data, 0x1016, valid=False)

    # Two range checks separated by an early zero exit share the same
    # 32-bit producer. A partial-width mask cannot prove the address.
    for mask, valid in (("83 e1 03", True), ("80 e1 03", False)):
        check(*relative(prefix=mask+" 83 f9 01 77 38 85 c9 74 34", after=""), valid=valid)

    # The guard's default goes to a cold fragment in a distinct unwind
    # range. Only the direct edge or its exact runtime entry qualifies.
    data, jump = relative()
    data[0x240:0x245] = bytes.fromhex("e9 53 00 00 00")
    data[0x290:0x299] = bytes.fromhex("90 90 90 90 90 90 90 90 c3")
    struct.pack_into("<II", data, 0x98 + 136, 0x20e0, 24)
    struct.pack_into("<III", data, 0x4ec, 0x1090, 0x10a0, 0)
    for dest in (0x1098, 0x1090, 0x1091, 0x108f):
        struct.pack_into("<i", data, 0x400, dest - 0x2000)
        valid = dest in (0x1098, 0x1090)
        check(data, jump, valid=valid, cases=(dest, 0x1050) if valid else ())
    # The same default may end in UD2 without a separate unwind record.
    struct.pack_into("<II", data, 0x98 + 136, 0x20e0, 12)
    struct.pack_into("<i", data, 0x400, 0x1098 - 0x2000)
    data[0x298:0x29a] = bytes.fromhex("0f 0b")
    check(data, jump, cases=(0x1098, 0x1050))

    # GCC uses JBE to jump over the default epilogue. The detached block
    # can contain just LEA, MOVSXD, ADD and JMP. No bytes in the gap are
    # part of the bound. Also cover the byte guard with a post-branch MOVZX.
    def detached(prefix, extend=""):
        code = bytearray.fromhex(prefix)
        code += bytes([0x76, 0x10 - len(code) - 2, 0xc3])
        code += b"\xcc" * (0x10 - len(code))
        code += bytes.fromhex("4c 8d 05 e9 0f 00 00 " + extend + " 49 63 04 88 4c 01 c0 ff e0")
        data = fixture(code)
        struct.pack_into("<ii", data, 0x400, 0x1048 - 0x2000, 0x1050 - 0x2000)
        return data, 0x1000 + len(code) - 2

    for prefix, extend in (("89 c9 83 f9 01", ""), ("80 f9 01", "0f b6 c9")):
        check(*detached(prefix, extend), cases=targets[:2])
    for prefix, extend in (("83 f9 01", ""), ("75 0e 89 c9 83 f9 01", ""),
                           ("80 f9 01", "0f b6 ca"), ("89 c9 83 f9 01 85 d2", "")):
        check(*detached(prefix, extend), valid=False)

    # Clang -Os may split JBE and JA over a loop continuation. No local
    # CMP is available at the second branch. Check every predecessor,
    # including an unguarded bypass and a back edge that changes R8.
    def split_guard(prefix="80 f9 01", extend="0f b6 c9"):
        code = bytearray.fromhex("4c 8d 05 f9 0f 00 00 " + prefix)
        code += bytes([0x76, 0x10 - len(code) - 2, 0xc3])
        code += b"\xcc" * (0x10 - len(code))
        code += bytes.fromhex("77 2e " + extend + " 49 63 04 88 4c 01 c0 ff e0")
        data = fixture(code)
        struct.pack_into("<3i", data, 0x400, *(ip - 0x2000 for ip in targets[:3]))
        return data, 0x1000 + len(code) - 2

    assert "default:" not in check(*split_guard(), cases=targets[:2])
    check(*split_guard("83 f9 01", "89 c9"), cases=targets[:2])
    data, jump = split_guard("80 f9 02")
    data[0x20a], data[0x210] = 0x72, 0x73  # JB followed by a detached JAE
    check(data, jump, cases=targets[:2])
    for args in (dict(prefix="80 fa 01"), dict(prefix="74 07 80 f9 01"), dict(extend="89 c9")):
        check(*split_guard(**args), valid=False)
    data, jump = split_guard()
    data[0x248:0x24d] = bytes.fromhex("45 31 c0 eb c3")
    incomplete(data)

    # GCC -O2 may place both lookups beyond a default RET. The first
    # MOVZX overwrites ECX and the second LEA reuses RDX. Preserve the
    # original selector and do not enumerate the unused offset at slot 2.
    def zones(lookup="0f b6 0c 0a", width=1, extend="89 c9", prefix="90 90", compare="83 f9"):
        def address(op, target):
            code.extend(bytes.fromhex(op))
            code.extend(struct.pack("<i", target - 0x1000 - len(code) - 4))

        limit = len(mapping) - 1 if lookup else 1
        code = bytearray.fromhex(prefix + " " + compare) + bytes([limit, 0x76, 9, 0xc3]) + b"\xcc" * 8
        if lookup:
            address("48 8d 15", 0x2040)
            code += bytes.fromhex(extend + " " + lookup)
        address("48 8d 15", 0x2000)
        if not lookup:
            code += bytes.fromhex(extend)
        code += bytes.fromhex("48 63 14 8a")
        address("48 8d 0d", 0x1060)
        code += bytes.fromhex("48 01 ca ff e2")
        data = fixture(code)
        struct.pack_into("<4i", data, 0x400, *(ip - 0x1060 for ip in targets))
        struct.pack_into("<6" + ("B" if width == 1 else "H"), data, 0x440, *mapping)
        return data, 0x1000 + len(code) - 2

    check(*zones(""), cases=targets[:2])
    check(*zones(compare="80 f9", extend="0f b6 c9"), cases=cases)
    check(*zones(compare="80 f9"), valid=False)
    for lookup, width in (("0f b6 0c 0a", 1), ("0f b6 0c 11", 1), ("0f b7 0c 4a", 2)):
        view = check(*zones(lookup, width), cases=cases)
        assert "rcx at +0x1019" in view and "default:" not in view, view
    for args in (dict(prefix="75 0e"), dict(extend="89 d1"), dict(extend="48 89 c9"),
                 dict(lookup="0f b6 0c 4a"), dict(lookup="0f b6 0c 02")):
        check(*zones(**args), valid=False)
    # A case back edge must establish the original index on every visit.
    for update, valid in (("31 c9", True), ("89 d1", False)):
        data, jump = zones()
        data[0x260:0x264] = bytes.fromhex(update + " eb ac")
        check(data, jump, valid=valid)

    # A hoisted LEA lies outside the straight-line instruction window.
    # A second entry bypassing it must not inherit the table address.
    for branch, valid in (("90 90", True), ("75 0e", False)):
        data = fixture(bytes.fromhex(branch + " 4c 8d 05 f7 0f 00 00 eb 05 cc cc cc cc cc "
                                     "83 3a 01 77 2b 8b 0a 49 63 04 88 4c 01 c0 ff e0"))
        struct.pack_into("<ii", data, 0x400, 0x1048 - 0x2000, 0x1050 - 0x2000)
        check(data, 0x101e, valid=valid)

    # The only path to the second guard passes through the first switch.
    # Its table base comes from a predecessor, beyond a direct JMP. Both
    # function discovery and whole-image xrefs need the earlier case edge.
    data = fixture(bytes.fromhex("83 f9 01 77 3b 89 c9 4c 8d 05 32 10 00 00 49 63 04 88 4c 01 c0 ff e0"))
    data[0x220:0x229] = bytes.fromhex("4c 8d 0d d9 0f 00 00 eb 07")
    data[0x230:0x240] = bytes.fromhex("83 3a 01 77 0b 8b 0a 49 63 04 89 4c 01 c8 ff e0")
    struct.pack_into("<ii", data, 0x440, 0x1020 - 0x2040, 0x1060 - 0x2040)
    struct.pack_into("<ii", data, 0x400, 0x1048 - 0x2000, 0x1050 - 0x2000)
    check(data, 0x103e, cases=targets[:2])

    # Scanning the high case first follows an unrelated callee with
    # its own switch. Its entry 0x1090 collided with 0x1000 in the old
    # direct-mapped table cache. The low case still needs the first
    # dispatch to establish R9 at the second lookup.
    interleaved = data.copy()
    interleaved[0x260:0x266] = bytes.fromhex("e8 2b000000 c3")
    extra = bytes.fromhex("83 f8 01 77 1b 89 c0 4c 8d 05 c2 0f 00 00 49 63 04 80 4c 01 c0 ff e0")
    interleaved[0x290:0x290+len(extra)] = extra
    interleaved[0x2b0] = interleaved[0x2b8] = 0xc3
    struct.pack_into("<ii", interleaved, 0x460, 0x10b0-0x2060, 0x10b8-0x2060)
    struct.pack_into("<II", interleaved, 0x98+136, 0x20e0, 24)
    struct.pack_into("<III", interleaved, 0x4ec, 0x1090, 0x10c0, 0)
    check(interleaved, 0x103e, cases=targets[:2])
    other = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"],
                                    input=b"xref 10b8\n", timeout=20)
    assert [(r["rva"], r["text"]) for r in json.loads(other)["lines"]] == [(0x10a5, "indirect-jump")]

    # Two dispatch blocks use the same masked field. A different field
    # chooses the block, so its JZ is not the switch default. Slot 4 of
    # either table would be a plausible target but is outside the mask.
    def split_mask(mask):
        code = bytearray.fromhex("89 d1 c1 e9 16 " + mask +
                                 " 41 83 f9 01 74 1a 45 85 c9 75 2d")
        jumps = []
        for table in (0x2020, 0x2000):
            code += bytes.fromhex("89 c9 4c 8d 05")
            code += struct.pack("<i", table - (0x1000 + len(code) + 4))
            code += bytes.fromhex("49 63 04 88 4c 01 c0 ff e0")
            jumps.append(0x1000 + len(code) - 2)
            if len(jumps) == 1:
                code += b"\xcc" * (0x28 - len(code))
        data = fixture(code)
        for offset, arm in ((0x400, 0x1050), (0x420, 0x1060)):
            table = 0x2000 + offset - 0x400
            struct.pack_into("<5i", data, offset,
                             *(ip - table for ip in (0x1048, arm, 0x1048, 0x1060, 0x1058)))
        return data, jumps

    data, (near, far) = split_mask("83 e1 03")
    view = check(data, far, cases=(0x1048, 0x1050, 0x1048, 0x1060))
    assert view.count("switch (") == 2 and "default:" not in view, view
    # The same mask on CL preserves bits 8 and 9 after the shift.
    data, (_, far) = split_mask("80 e1 03")
    check(data, far, valid=False)

    # A state machine starts at slot 0. Only after following 0 -> 1 is
    # the transition from 1 to 2 visible. Slot 3 must stay unreferenced.
    data = fixture(bytes.fromhex("4c 8d 05 f9 0f 00 00 31 c9 eb 05 cc cc cc cc cc "
                                 "89 c8 49 63 04 80 4c 01 c0 ff e0"))
    data[0x248:0x24f] = bytes.fromhex("b9 01 00 00 00 eb c1")
    data[0x260:0x267] = bytes.fromhex("b9 02 00 00 00 eb a9")
    states = (0x1048, 0x1060, 0x1050)
    struct.pack_into("<4i", data, 0x400, *(ip - 0x2000 for ip in (*states, 0x1058)))
    check(data, 0x1019, cases=states)
    for update in ("89 d1 90 90 90", "49 89 d0 90 90", "b9 00 01 00 00"):
        damaged = data.copy()
        damaged[0x260:0x265] = bytes.fromhex(update)
        check(damaged, 0x1019, valid=False)

    # A long chain of constant transitions can require one visit per
    # state in the fast, deduplicated walk. Reordering the arms in the
    # binary must not change the bound or expose the unused last slot.
    chain = list(range(0x1020, 0x10f0, 16))
    chain.remove(0x1050)
    for order in (chain, chain[::-1], chain[::2] + chain[1::2]):
        slots = order + [0x1050]
        machine = data.copy()
        struct.pack_into("<I", machine, 0x4e4, 0x10f0)
        struct.pack_into(f"<{len(slots)+1}i", machine, 0x400,
                         *(ip - 0x2000 for ip in (*slots, 0x1058)))
        for value, ip in enumerate(order, 1):
            struct.pack_into("<BIBi", machine, ip - 0x1000 + 0x200, 0xb9, value, 0xe9, 0x1010-ip-10)
        check(machine, 0x1019, cases=slots)
        struct.pack_into("<I", machine, order[-1] - 0x1000 + 0x201, 0x10000)
        incomplete(machine)

    # Clang turns a Boolean state transition into ADD, scaled LEA,
    # ADC or OR. Each new arm reveals only the following state. The
    # eighth state must close before a complete switch can be published.
    data = fixture(bytes.fromhex("4c 8d 05 f9 0f 00 00 31 c9 eb 05 cc cc cc cc cc "
                                 "89 c8 49 63 04 80 4c 01 c0 ff e0"))
    struct.pack_into("<I", data, 0x4e4, 0x10a0)
    states = (0x1020, 0x1030, 0x1040, 0x1060, 0x1070, 0x1080, 0x1090, 0x1050)
    struct.pack_into("<9i", data, 0x400, *(ip - 0x2000 for ip in (*states, 0x1058)))
    flag = "31 c9 85 d2 0f 95 c1"
    transitions = (flag, flag + " 01 c9", flag + " 8d 0c 49",
                   "b9 03 00 00 00 83 fa 07 83 d1 00", flag + " 83 c9 04",
                   "b9 06 00 00 00", "b9 07 00 00 00")
    for ip, transition in zip(states, transitions):
        raw = bytes.fromhex(transition) + b"\xe9"
        raw += struct.pack("<i", 0x1010 - ip - len(raw) - 4)
        pos = ip - 0x1000 + 0x200
        data[pos:pos + len(raw)] = raw
    check(data, 0x1019, cases=states)
    subtract = data.copy()
    subtract[0x278] = 0xf1  # XOR ecx,4 after SETNE
    subtract[0x280:0x290] = bytes.fromhex("83 e2 01 b9 06 00 00 00 29 d1 90 e9 80 ff ff ff")
    subtract[0x290:0x2a0] = bytes.fromhex("b9 07 00 00 00 83 fb 07 83 d9 00 e9 70 ff ff ff")
    check(subtract, 0x1019, cases=states)
    # A late transition can expose two new states in a single visit.
    # Reaching the seventh case does not impose a bound of seven.
    extra = subtract.copy()
    extra[0x299] = 0xd1  # ADC ecx,0 yields 7 or 8
    struct.pack_into("<2i", extra, 0x420, 0x1060 - 0x2000, 0x1058 - 0x2000)
    check(extra, 0x1019, cases=states + (0x1060,))
    struct.pack_into("<i", extra, 0x420, 0x1015 - 0x2000)
    incomplete(extra)

    # OR after a two-bit field yields 4..7. A non-mask upper bound
    # cannot be used this way, since x <= 4 still permits x | 4 == 7.
    flags = data.copy()
    flags[0x290:0x29d] = bytes.fromhex("89 d1 83 e1 03 83 c9 04 e9 73 ff ff ff")
    check(flags, 0x1019, cases=states)
    unsafe = fixture(bytes.fromhex("4c 8d 05 f9 0f 00 00 83 f9 04 77 34 83 c9 04 90 "
                                   "89 c8 49 63 04 80 4c 01 c0 ff e0"))
    struct.pack_into("<5i", unsafe, 0x400, *(0x1050 - 0x2000 for _ in range(5)))
    incomplete(unsafe)

    subtract[0x282] = 7  # 6 - 7 can wrap
    incomplete(subtract)
    for at, replacement in ((0x237, "01 d1"), (0x247, "8d 0c 51"), (0x277, "09 d1 90"),
                            (0x290, "89 d1 90 90 90"), (0x290, "45 31 c0 90 90")):
        damaged = data.copy()
        raw = bytes.fromhex(replacement)
        damaged[at:at + len(raw)] = raw
        check(damaged, 0x1019, valid=False)

    # Clang hoists the base over an unconditional jump. The mask alone
    # does not establish the base on a case back edge that clobbers R8.
    for selector in ("83 e1 01", "c1 e9 07 83 f1 01"):
        code = bytearray.fromhex("4c 8d 05 f9 0f 00 00 eb 07") + b"\xcc" * 7
        code += bytes.fromhex("0f b6 0a " + selector + " 49 63 04 88 4c 01 c0 ff e0")
        data = fixture(code)
        data[0x248:0x24d] = bytes.fromhex("48 ff c2 eb c3")
        struct.pack_into("<3i", data, 0x400, *(ip - 0x2000 for ip in targets[:3]))
        check(data, 0x1000 + len(code) - 2, cases=targets[:2])
        data[0x248:0x24b] = bytes.fromhex("45 31 c0")
        incomplete(data)

    # GCC -O2 for 'if (category > 15) return ...; switch (category >> 3)'.
    # A 32-bit check constrains the low half only. Replacing SHR ecx by
    # SHR rcx or bypassing the check invalidates the table bound.
    for shift in ("c1 e9 03", "89 c9 c1 e9 03", "48 89 ca 89 d1 c1 e9 03"):
        check(*relative(after=shift, limit=15), cases=targets[:2])
    for args in (dict(after="48 c1 e9 03"), dict(after="89 d1 c1 e9 03"),
                 dict(after="c1 e9 03", prefix="75 05"), dict(after="c1 e9 03", before="83 c2 01")):
        check(*relative(limit=15, **args), valid=False)

    # Non-PIE absolute pointers. Slot 2 aliases slot 0 and the pointer just
    # past the bound looks like a real case in the same function.
    absolute_cases = (0x1048, 0x1050, 0x1048, 0x1060)

    def absolute(prefix="0f b6 47 04 3c 03", after="", form="mem", branch=0x77,
                 base=0x400000, cases=absolute_cases, writable=False):
        code = bytearray.fromhex(prefix)
        if branch:
            code += bytes([branch, 0x40-len(code)-2])
        code += bytes.fromhex(after)
        address = struct.pack("<I", base+0x2000)
        if form == "load":
            code += bytes.fromhex("48 8b 14 c5") + address
            tail = bytes.fromhex("ff e2")
        elif form in ("rip", "imm"):
            if form == "rip":
                code += bytes.fromhex("48 8d 15")
                code += struct.pack("<i", 0x1000-len(code)-4)
            else:
                code += b"\xba"+address
            tail = bytes.fromhex("ff 24 c2")
        else:
            tail = bytes.fromhex("ff 24 c5") + address
        jump = 0x1000+len(code)
        data = elf_image(base)
        data[0x200:0x280] = fixture(code+tail)[0x200:0x280]
        for offset in (0x400, 0x500):
            struct.pack_into("<Q", data, offset+24+16, 0x80)
        for section, size in enumerate((0x80, 0x40, 48, 48), 1):
            struct.pack_into("<Q", data, 0x700+section*64+32, size)
        if writable:
            struct.pack_into("<I", data, 64+2*56+4, 6)
        struct.pack_into("<5Q", data, 0x300, *(base+ip for ip in (*cases, 0x1058)))
        return data, jump

    for form in ("mem", "load", "rip", "imm"):
        check(*absolute(form=form), cases=absolute_cases)
    check(*absolute(prefix="85 f6 74 08 0f b6 47 04 3c 03"), cases=absolute_cases, partial=True)
    # An earlier basic block either copied the selector to the checked
    # register or took the edge directly to the indexed jump.
    check(*absolute(prefix="0f b7 47 04 89 c3 eb 02 cc cc 66 83 fb 03"), cases=absolute_cases)
    check(*absolute(prefix="48 83 f8 03 76 02 c3 cc", branch=None), cases=absolute_cases)
    for prefix in ("0f b7 47 04 89 cb eb 02 cc cc 66 83 fb 03", "48 89 f8 89 c3 eb 02 cc cc 66 83 fb 03"):
        check(*absolute(prefix=prefix), valid=False)
    check(*absolute(prefix="83 f8 03 76 02 c3 cc", branch=None), valid=False)
    # A taken edge can narrow the source of a zero extension or a
    # dword copy, even when the checked register is not the index.
    for test, move in (("66 83 fa 03", "0f b7 c2"), ("80 fa 03", "0f b6 c2"), ("83 fa 03", "89 d0")):
        check(*absolute(prefix=test+" 76 02 c3 cc "+move, branch=None), cases=absolute_cases)
    for test, move in (("66 83 fa 03", "0f b7 c1"), ("80 fa 03", "0f b7 c2"),
                       ("80 fe 03", "0f b6 c2"), ("83 fa 03", "48 89 d0")):
        check(*absolute(prefix=test+" 76 02 c3 cc "+move, branch=None), valid=False)
    # A top-of-domain interval becomes [0,3] only when the addition
    # wraps at exactly the width of the comparison.
    for prefix, suffix, bits in (("8d 47 04 40 80 ff fc", "0f b6 c0", 8),
                                 ("8d 47 04 66 83 ff fc", "0f b7 c0", 16),
                                 ("8d 47 04 83 ff fc", "", 32),
                                 ("83 ff fc 8d 47 04", "", 32),
                                 ("48 83 ff fc", "48 8d 47 04", 64)):
        text = check(*absolute(prefix=prefix, branch=0x72, after=suffix), cases=absolute_cases)
        assert f"u{bits}(" in text and "+4)" in text, text
    for prefix, suffix in (("8d 47 03 83 ff fc", ""), ("48 8d 47 04 83 ff fc", ""),
                           ("8d 47 04 40 80 ff fc", "0f b7 c0"), ("8d 47 04 89 f7 83 ff fc", ""),
                           ("8d 50 04 80 fc fc", "0f b6 c2")):
        check(*absolute(prefix=prefix, branch=0x72, after=suffix), valid=False)
    for options in (dict(prefix="48 83 f8 03"), dict(prefix="83 fe 03", after="89 f0"),
                    dict(prefix="8d 47 f8 83 f8 04", branch=0x73),
                    dict(prefix="89 ca c0 ea 02 80 f9 0f", after="0f b6 c2"),
                    dict(prefix="83 e0 03 53 48 83 ec 08", branch=None),
                    dict(prefix="83 e0 03", branch=None),
                    dict(prefix="80 7f 04 03", after="0f b6 47 04"),
                    dict(prefix="66 83 7f 04 03 89 d6", after="0f b7 47 04"),
                    dict(prefix="83 7f 04 03 89 d6", after="48 8d 12 8b 47 04"),
                    dict(prefix="0f b7 47 04 66 83 f8 03", base=0x120000)):
        check(*absolute(**options), cases=absolute_cases)
    for options in (dict(prefix="3c 03"), dict(prefix="83 f8 03"),
                    dict(prefix="89 ca c0 ea 02 80 f9 0f", after="89 d0"),
                    dict(prefix="89 ca c0 ee 02 80 f9 0f", after="0f b6 c2"),
                    dict(prefix="80 e0 03", branch=None),
                    dict(prefix="66 83 7f 04 03 89 d7", after="0f b7 47 04"),
                    dict(prefix="83 7f 04 03 89 0e", after="8b 47 04"),
                    dict(prefix="83 7f 04 03", after="40 b7 06 8b 47 04"),
                    dict(after="ff c0"), dict(after="89 d8"), dict(writable=True),
                    dict(cases=(0x1048, 0x2000, 0x1048, 0x1060))):
        check(*absolute(**options), valid=False)

    # A memory guard followed by a byte reload must take precedence over
    # the generic 256-byte interpreter, even if every adjacent word is code.
    data, jump = absolute(prefix="80 7f 04 03", after="0f b6 47 04")
    data.extend(bytes(0x1800-len(data)))
    struct.pack_into("<Q", data, 64+2*56+8, 0x1000)
    struct.pack_into("<QQ", data, 64+2*56+32, 0x800, 0x800)
    struct.pack_into("<QQ", data, 0x700+2*64+24, 0x1000, 0x800)
    struct.pack_into("<256Q", data, 0x1000, *(0x400000+ip for ip in (*absolute_cases, *([0x1058]*252))))
    check(data, jump, cases=absolute_cases)

    # A global array can use a SIB with just an index, or an absolute
    # address. The load may overwrite the index after reading the slot.
    for sib, terms in (("8d", "rcx*4+6144"), ("85", "rax*4+6144"), ("25", "6144")):
        address = f"{sib} 00 18 00 00"
        data, jump = absolute(prefix=f"83 3c {address} 03", after=f"8b 04 {address}")
        assert f"mem32[{terms}]" in check(data, jump, cases=absolute_cases)
    for change, valid in (("89 14 8d fc 17 00 00", True), ("48 89 14 8d fc 17 00 00", False),
                          ("89 14 4d fc 17 00 00", False), ("89 d1", False), ("b5 01", False)):
        check(*absolute(prefix=f"83 3c 8d 00 18 00 00 03 {change}",
                        after="8b 04 8d 00 18 00 00"), valid=valid)
    # A RIP-relative reload needs a different displacement. Using the
    # same displacement twice actually reads a different location.
    for displacement in ("19 10", "21 10", "18 10"):
        check(*absolute(prefix="83 3d 21 10 00 00 03", after=f"8b 05 {displacement} 00 00"),
              valid=displacement == "19 10")
    for load, valid in (("8a 47 04 0f b6 c0", True), ("8a 67 04 0f b6 c0", False),
                        ("0f be 47 04", True), ("66 0f be 47 04", False), ("64 0f b6 47 04", False)):
        check(*absolute(prefix="80 7f 04 03", after=load), valid=valid)
    for change, valid in (("", True), ("89 57 08", True), ("89 57 05", False), ("89 d7", False)):
        check(*absolute(prefix=f"8b 47 04 {change} 83 7f 04 03"), valid=valid)
    check(*absolute(prefix="8b 40 04 83 78 04 03"), valid=False)
    check(*absolute(prefix="83 7f 04 03", after="48 63 47 04"), cases=absolute_cases)
    # A flag writer is harmless only after the conditional branch. A
    # write to the actual subscript still invalidates the register proof.
    for operation in ("0f ba e0 0b", "0f a3 c8"):
        check(*absolute(after=operation), cases=absolute_cases)
        check(*absolute(prefix=f"0f b6 47 04 3c 03 {operation}"), valid=False)
    check(*absolute(after="31 c8"), valid=False)

    # A byte selector with no explicit check may index the slots between
    # two guarded tables. Keep the verified mappings available without
    # borrowing the next table's entries or claiming a proven upper bound.
    for adjacent, intact in ((True, True), (False, True), (True, False)):
        data, _ = absolute(prefix="0f b6 47 04 3c 01")
        data[0x210:0x21b] = bytes.fromhex("0f b6 57 05 ff 24 d5 10 20 40 00")
        data[0x220:0x22f] = bytes.fromhex("0f b6 47 06 3c 01 77 18 ff 24 c5 20 20 40 00")
        if not adjacent:
            data[0x220] = 0xc3
        slots = (0x1010, 0x1020, 0x1048 if intact else 0x2000, 0x1050, 0x1058, 0x1060)
        struct.pack_into("<6Q", data, 0x300, *(0x400000+ip for ip in slots))
        path.write_bytes(data)
        replies = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"],
            input=b"asm func:entry 128\nexplain 1014[*] 1\nnext\nexplain 1014[2] 3\nxref 1050\nxref 1058\n",
            timeout=20)
        listing, first, second, beyond, refs, next_table = map(json.loads, replies.splitlines())
        found = adjacent and intact
        assert ("selector range unproven" in listing["scope"]) == found, listing
        assert (0x1050 in {r["rva"] for r in listing["lines"]}) == found, listing
        assert [r["rva"] for r in refs["lines"]] == ([0x1014] if found else []), refs
        assert [r["rva"] for r in next_table["lines"]] == ([0x1028] if adjacent else []), next_table
        if found:
            assert "selector range unproven" in first["scope"] and first["limited"], first
            assert [r["rva"] for r in first["lines"]+second["lines"]] == list(slots[2:4]), second
        assert "error" in beyond, beyond

    # Adjacent tables can be full of valid *code* pointers. The second
    # dispatch belongs to a separate function with its own exact extent.
    # All indices in the first table can even have the same destination.
    def neighbors(prefix="0f b6 47 04", full=False, shared=False, change=""):
        data, jump = absolute(prefix=prefix, branch=None)
        struct.pack_into("<Q", data, 24, 0)  # plain SysV function, not the process entry
        for offset in (0x400, 0x500):
            struct.pack_into("<Q", data, offset+24+16, 0x50)
            struct.pack_into("<QQ", data, offset+48+8, 0x401050, 0x30)
        for section in (3, 4):
            struct.pack_into("<Q", data, 0x700+section*64+32, 72)
        data[0x218:0x21c] = bytes.fromhex("8b 47 10 c3")
        data[0x230:0x234] = bytes.fromhex("8b 47 14 c3")
        data[0x250:0x25f] = bytes.fromhex("0f b6 47 08 3c 01 77 14 ff 24 c5 20 20 40 00")
        data[0x268] = data[0x26c] = 0xc3
        first = (0x1018,)*4 if shared else (0x1018, 0x1030, 0x1018, 0x1048)
        slots = list(first)+(126 if full else 1)*[0x1060, 0x1068]
        if change == "unreachable":
            data[0x250:0x254] = bytes.fromhex("c3 90 90 90")
        elif change == "call-target":
            # A CALL into the candidate is not a control-flow predecessor.
            data[0x250:0x258] = bytes.fromhex("e8 03000000 c3 90 90")
        elif change == "trap":
            data[0x250:0x258] = bytes.fromhex("cc 90 90 90 90 90 90 90")
        elif change == "cycle":
            data[0x250:0x258] = bytes.fromhex("eb 02 90 90 eb fa 90 90")
        elif change == "loop-exit":
            data[0x250:0x258] = bytes.fromhex("85 ff 74 04 eb fa 90 90")
        elif change == "middle":
            slots[1] += 1
        elif change == "foreign-middle":
            slots[4] += 1
        elif change == "different-base":
            data[0x25b] += 8
        elif change == "misaligned":
            data[0x25b] -= 1
        elif change == "hole":
            slots[2] = 0x2000
        elif change == "extra-local":
            slots[180] = 0x1040
        elif change == "bypass":
            # A branch from the function entry skips the only MOVZX.
            data[0x200:0x204] = bytes.fromhex("85 f6 74 04")
            data[0x204:0x208] = bytes.fromhex("0f b6 47 04")
            data[0x208:0x20f] = bytes.fromhex("ff 24 c5 00 20 40 00")
            jump = 0x1008
        if full:
            data.extend(bytes(0x1800-len(data)))
            struct.pack_into("<Q", data, 64+2*56+8, 0x1000)
            struct.pack_into("<QQ", data, 64+2*56+32, 0x800, 0x800)
            struct.pack_into("<QQ", data, 0x700+2*64+24, 0x1000, 0x800)
        struct.pack_into(f"<{len(slots)}Q", data, 0x1000 if full else 0x300,
                         *(0x400000+ip for ip in slots))
        path.write_bytes(data)
        commands = (f"asm func:rva:1000 128\nexplain {jump:x}[*] 2\nnext\nexplain {jump:x}[4] 3\n"
                    f"fields rva:1000 128\nxref 1018\nxref 1068\n")
        output = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"],
                                         input=commands.encode(), timeout=20)
        return jump, first, list(map(json.loads, output.splitlines()))

    for prefix, full, shared in (
            ("0f b6 47 04", False, False), ("0f b6 47 04", True, False), ("0f b6 47 04", True, True),
            ("0f b7 47 04", False, False), ("8b 47 04", False, False), ("89 f0", False, False)):
        jump, slots, (asm, one, two, beyond, fields, local, remote) = neighbors(prefix, full, shared)
        assert "selector range unproven" in asm["scope"] and "256" not in str(asm["lines"]), asm
        assert one["limited"] and not two["limited"] and "error" in beyond, (one, two, beyond)
        assert [r["rva"] for r in one["lines"]+two["lines"]] == list(slots)
        assert [r["rva"] for r in local["lines"]] == [jump], local
        assert [r["rva"] for r in remote["lines"]] == [0x1058], remote
        accesses = [r["text"] for r in fields["lines"] if r["rva"] >= 0x1018]
        assert accesses == (["arg1+0x10 read32", "arg1+0x14 read32"][:1 if shared else 2] if full else [])
    _, slots, (_, page, rest, _, _, _, _) = neighbors(change="loop-exit")
    assert [r["rva"] for r in page["lines"] + rest["lines"]] == list(slots)
    for change in ("unreachable", "call-target", "trap", "cycle", "middle", "foreign-middle",
                   "different-base", "misaligned", "hole"):
        _, _, (asm, one, _, _, _, local, _) = neighbors(change=change)
        assert "error" in one and "unresolved indirect jump" in asm["scope"] and not local["lines"], change
    for change in ("extra-local", "bypass"):
        _, _, (_, one, _, _, fields, _, _) = neighbors(full=True, change=change)
        assert "selector range unproven" in one["scope"], one
        assert not any(r["rva"] >= 0x1018 for r in fields["lines"]), fields
    # Stronger evidence still owns the transfer.
    _, _, (_, one, _, _, _, _, _) = neighbors(prefix="83 e0 01")
    assert [r["rva"] for r in one["lines"]] == [0x1018, 0x1030] and not one["limited"], one
    for literal in ("31 c0", "31 c0 0f b6 c0", "31 d2 0f b6 c2", "31 c9 88 c8 0f b6 c0",
                    "29 c0 0f b6 c0", "31 c0 0f b7 c0", "b8 01 00 01 00 0f b7 c0", "b8 01 00 00 00"):
        jump, _, (asm, one, _, _, _, local, _) = neighbors(prefix=literal)
        target = 0x1030 if literal.startswith("b8") else 0x1018
        # Even a single known subscript can be selected, without
        # inferring a general table from neighboring pointer data.
        assert [(v["rva"], v["text"]) for v in one["lines"]] == [
            (target, "[1]" if target == 0x1030 else "[0]")], one
        assert not one["limited"] and "known indices" in one["scope"], one
        transfer = next(row for row in asm["lines"] if row["rva"] == jump)
        assert transfer["text"].endswith(f" -> +0x{target:x}"), transfer
        assert [r["rva"] for r in local["lines"]] == ([jump] if target == 0x1018 else []), local

    # A direct branch connects cold labels in a second unwind/symbol
    # range. Do not pull that whole range into the caller. A CALL alone
    # does not establish that connection.
    for branch in (True, False):
        data, jump = absolute()
        for offset in (0x400, 0x500):
            struct.pack_into("<Q", data, offset+24+16, 0x50)
            struct.pack_into("<QQ", data, offset+48+8, 0x401050, 0x30)
        for section in (3, 4):
            struct.pack_into("<Q", data, 0x700+section*64+32, 72)
        data[0x240:0x246] = bytes([0xe9 if branch else 0xe8])+struct.pack("<i", 0x23)+b"\xc3"
        data[0x268] = 0xc3
        path.write_bytes(data)
        result = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"],
            input=f"asm func:entry 128\nexplain {jump:x}[*] 128\nxref 1050\n".encode(), timeout=20)
        listing, table, refs = map(json.loads, result.splitlines())
        assert all(r["rva"] < 0x1050 for r in listing["lines"]), listing
        if branch:
            assert [r["rva"] for r in table.get("lines", [])] == list(absolute_cases), table
        else:
            assert "no conditional mappings" in table.get("error", ""), table
        assert [r["rva"] for r in refs["lines"]] == ([jump] if branch else []), refs

    # One path restores the whole frame and jumps to another function.
    # A different restoration order, an extra stack write or a branch
    # into the prologue cannot close a provisional selector proof.
    for setup, restore, exact in (
        ("53 55 48 83 ec 08", "48 83 c4 08 5d 5b", True),
        ("53 55 48 83 ec 08", "48 83 c4 08 5b 5d", False),
        ("53 55 48 83 ec 08 50", "48 83 c4 08 5d 5b", False),
        ("53 55 48 83 ec 08", "48 83 c4 18 5d 5b", False),
        ("53 55 48 83 ec 08 75 f9", "48 83 c4 08 5d 5b", False),
        ("53", "90 90 90 90 90 5b", True),
        ("85 f6 74 24 53", "90 90 90 90 90 5b", True),
        ("85 f6 74 01 53", "90 90 90 90 90 5b", False),
        ("48 83 ec 18", "48 83 c4 18 90 90", True),
        ("", "90 90 90 90 90 90", True),
        ("", "90 90 90 90 90 5b", False),
    ):
        data, jump = absolute(prefix=setup+" 0f b7 47 04 eb 02 cc cc 66 83 f8 03")
        data[0x228] = 0xc3
        for offset in (0x400, 0x500):
            struct.pack_into("<Q", data, offset+24+16, 0x70)
            struct.pack_into("<QQ", data, offset+48+8, 0x401070, 0x10)
        for section in (3, 4):
            struct.pack_into("<Q", data, 0x700+section*64+32, 72)
        data[0x230:0x238] = bytes.fromhex(restore+" eb 38")
        for offset in (0x40, 0x48, 0x50, 0x60):
            data[0x200+offset:0x202+offset] = bytes([0xeb, (0x30-offset-2)&255])
        data[0x270] = 0xc3
        path.write_bytes(data)
        listing, table = map(json.loads, subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"],
            input=f"asm func:entry 128\nexplain {jump:x}[*] 8\n".encode(), timeout=20).splitlines())
        assert ("partial" not in listing["scope"]) == exact, listing
        assert [r["rva"] for r in table.get("lines", [])] == list(absolute_cases), table
        assert ("possible" not in table["scope"]) == exact, table

    # Preserve pointers through all arms and loops. A write on just one
    # arm must invalidate the merged input, including on the next iteration.
    for loop in (False, True):
        for clobber in (False, True):
            data, jump = absolute(prefix="49 89 f8 41 0f b6 40 04 3c 03")
            struct.pack_into("<Q", data, 24, 0)
            for case in (0x48, 0x50, 0x60):
                code = bytes.fromhex("41 8b 40 18")
                if clobber and case == 0x50:
                    code += bytes.fromhex("49 89 f0")
                code += bytes([0xeb, ((3 if loop else 0x70)-case-len(code)-2) & 255])
                data[0x200+case:0x200+case+len(code)] = code
            data[0x270:0x275] = bytes.fromhex("41 8b 40 28 c3")
            path.write_bytes(data)
            fields = json.loads(subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"],
                                input=b"fields 1000 128\n", timeout=20))
            suffix = " (first pass)" if loop and clobber else ""
            # CMP AL,3 consumes the byte loaded by MOVZX. A first-pass
            # observation alone does not label a recurring comparison.
            expected = [(0x1003, "arg1+0x4 read8 zero-extended to 32"+(suffix or "; cmp 0x3@+1008")),
                        (0x1048, "arg1+0x18 read32"+suffix)]
            if not loop and not clobber:
                expected.append((0x1070, "arg1+0x28 read32"))
            assert [(v["rva"], v["text"]) for v in fields["lines"]] == expected, fields

    # A recursive arm that returns directly cannot change the inputs at a
    # loop header. Routing its return back to the header kills volatile R8.
    for back in (False, True):
        data, jump = absolute(prefix="49 89 f8 41 0f b6 40 04 3c 03")
        struct.pack_into("<Q", data, 24, 0)
        data[0x248:0x24e] = bytes.fromhex("41 8b 40 18 eb b5")
        data[0x250:0x257] = bytes.fromhex("e8 ab ff ff ff " + ("eb ac" if back else "c3 cc"))
        path.write_bytes(data)
        fields = json.loads(subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"],
                            input=b"fields 1000 128\n", timeout=20))
        suffix = " (first pass)" if back else ""
        assert [(v["rva"], v["text"]) for v in fields["lines"]] == [
            (0x1003, "arg1+0x4 read8 zero-extended to 32"+(suffix or "; cmp 0x3@+1008")),
            (0x1048, "arg1+0x18 read32"+suffix)], fields

    # GCC and Clang x86-64 PIE, with one symbol covering all case labels.
    # Keep the eighth entry live and place another valid label just past it.
    def elf_switch(prefix, branch=0x77, sib=0x82):
        code = bytearray.fromhex("f3 0f 1e fa " + prefix)
        if branch:
            code += bytes([branch, 0x40 - len(code) - 2])
        code += bytes.fromhex("48 8d 15")
        code += struct.pack("<i", 0x1000 - len(code) - 4)
        code += bytes([0x48, 0x63, 0x04, sib]) + bytes.fromhex("48 01 d0 3e ff e0")
        data = elf_image(0)
        data[0x200:0x280] = fixture(code)[0x200:0x280]
        for offset in (0x400, 0x500):
            struct.pack_into("<Q", data, offset + 24 + 16, 0x80)
        for section, size in enumerate((0x80, 0x40, 48, 48), 1):
            struct.pack_into("<Q", data, 0x700 + section * 64 + 32, size)
        struct.pack_into("<9i", data, 0x300, *(ip - 0x2000 for ip in (*buckets, 0x1058)))
        return data, 0x1000 + len(code) - 3

    # GCC compares the original input after shifting its copy. A large
    # source interval can still address just eight complete buckets.
    buckets = targets[:2] * 4
    view = check(*elf_switch("48 89 f8 48 d1 e8 48 83 ff 0f"), cases=buckets)
    assert "u64(rdi)>>1 at" in view, view
    for prefix, branch, shift in (("89 f8 d1 e8 83 ff 0f", 0x77, 1),
                                  ("0f b6 3e 89 f8 d1 e8 83 ff 0f", 0x77, 1),
                                  ("89 f8 d1 e8 83 ff 10", 0x73, 1),
                                  ("89 f8 c1 e8 0f 81 ff ff ff 03 00", 0x77, 15)):
        view = check(*elf_switch(prefix, branch), cases=buckets)
        assert f"u32(edi)>>{shift} at" in view and "default:+0x1040" in view, view
    for prefix in ("89 d0 d1 e8 83 ff 0f", "89 f8 d1 e8 89 d7 83 ff 0f", "48 89 f8 48 d1 e8 83 ff 0f",
                   "89 f8 d1 e8 40 80 ff 0f", "89 f8 d1 e8 83 ff 0e"):
        check(*elf_switch(prefix), valid=False)
    # Clang narrows a comparison when SHR has cleared all remaining
    # high bits. Shorter, arithmetic and count-masked shifts do not.
    for prefix in ("89 f8 c1 e8 10 66 83 f8 07", "89 f8 c1 e8 18 3c 07",
                   "48 89 f8 48 c1 e8 30 66 83 f8 07"):
        view = check(*elf_switch(prefix), cases=buckets)
        assert "default:+0x1040" in view and "possible targets" not in view, view
    for prefix in ("89 f8 c1 e8 0f 66 83 f8 07", "89 f8 c1 f8 10 66 83 f8 07",
                   "89 f8 c1 e8 20 66 83 f8 07", "48 89 f8 48 c1 e8 10 66 83 f8 07",
                   "89 f8 c1 e8 10 66 83 ff 07"):
        check(*elf_switch(prefix), valid=False)
    # Clang divides an unsigned byte by three via (x * 171) >> 9.
    # The same byte comparison is inadequate for a word input.
    for load, valid in (("0f b6 07", True), ("0f b7 07", False)):
        check(*elf_switch(load + " 69 c0 ab 00 00 00 c1 e8 09 3c 07"), valid=valid)
    # A low-bit XOR permutes a masked field. A bit outside the field
    # would index a different set of slots.
    check(*elf_switch("83 e7 07 83 f7 05", 0, 0xba), cases=buckets)
    check(*elf_switch("83 e7 07 83 f7 08", 0, 0xba), valid=False)
    check(*elf_switch("83 e7 07 31 f7", 0, 0xba), valid=False)

    # GCC extracts a narrow unsigned field before extending it. Both
    # compilers also flip selected bits after an unsigned high-bit shift.
    for prefix in ("40 c0 ef 05 40 0f b6 c7", "66 c1 ef 0d 0f b7 c7",
                   "c1 ef 1d 83 f7 05 89 f8", "48 c1 ef 3d 48 83 f7 05 48 89 f8"):
        check(*elf_switch(prefix, 0), cases=buckets)
    for prefix in ("40 c0 ef 05 89 f8", "66 c1 ef 0d 0f b7 c6", "c1 ef 1d 83 f7 08 89 f8"):
        check(*elf_switch(prefix, 0), valid=False)

    # Two-bit category plus a one-bit flag, combined by OR or scaled
    # LEA. The final two forms use separate fields of the same argument.
    for prefix in ("89 f0 83 e7 03 83 e0 01 8d 04 87",
                   "89 f0 c1 e8 1f 0f ac c7 1e 89 f8",
                   "89 f0 c1 ef 1e c1 e8 1f 8d 04 87",
                   "89 f0 c1 ef 1e c1 e8 1f c1 e0 02 09 f8",
                   "89 f8 83 e0 01 c1 ef 1e 8d 04 78",
                   "89 f8 83 e0 01 c1 ef 18 83 e7 06 09 f8"):
        check(*elf_switch(prefix, 0), cases=buckets)
    # Reusing one input bit twice, overlapping output positions or a
    # gap in the destination bits cannot prove eight independent slots.
    for prefix in ("89 f8 83 e0 01 83 e7 03 8d 04 78",
                   "89 f0 c1 e8 1e 0f ac c7 1e 89 f8",
                   "89 f0 c1 e8 1f 0f ad c7 89 f8",
                   "8b 06 8b 3e 83 e0 01 83 e7 03 8d 04 78",
                   "89 f0 83 e7 03 83 e0 03 8d 04 47",
                   "89 f0 83 e7 03 83 e0 01 8d 04 c7",
                   "89 f0 c1 ef 1e c1 e8 1f c1 e0 03 09 f8"):
        check(*elf_switch(prefix, 0), valid=False)

    # Independent unsigned guards constrain the original value to 8..9.
    # A dword copy can precede the guards, but a partial overwrite cannot
    # retain the equality. Keep an excluded endpoint across a later CMP.
    for bias in ("83 e9 08", "83 c1 f8", "8d 49 f8"):
        check(*relative(prefix="83 f9 08 72 3b", limit=9, after=bias), cases=targets[:2])
        check(*relative(limit=9, after=bias), valid=False)
    for copy, valid in (("89 d1", True), ("89 c1", False), ("89 d1 88 d9", False)):
        prefix = copy + (" 83 fa 08 72 37" if len(copy) > 5 else " 83 fa 08 72 39")
        check(*relative(prefix=prefix, limit=9, compare="83 fa", after="83 e9 08"), valid=valid)
    check(*relative(prefix="83 f9 08 72 3b 83 f9 0a 74 36", limit=10, after="83 e9 08"), cases=targets[:2])
    # Preserve the original CMP through a scheduled copy and a reuse of
    # EDX. The second comparison tests EAX, the surviving copy.
    for copy, valid in (("89 d0", True), ("89 c8", False)):
        check(*relative(prefix=f"83 fa 08 {copy} 89 da 72 37", compare="83 f8", limit=9,
                        after="8d 48 f8"), valid=valid)
    for prefix in ("ba 08 00 00 00 39 d1 72 37", "80 f9 08 72 3b 0f b6 c9"):
        check(*relative(prefix=prefix, limit=9, after="83 e9 08"), cases=targets[:2])
    # Signed bounds on either side of the interval. The upper test
    # alone admits negative values and cannot license the subtraction.
    signed, jump = relative(prefix="83 f9 08 7c 3b", limit=9, after="83 e9 08")
    signed[0x208] = 0x7f
    check(signed, jump, cases=targets[:2])
    signed[0x203:0x205] = b"\x90\x90"
    check(signed, jump, valid=False)

    # Neither 8 nor 10 can reach the unknown-index path at +0x1038.
    # Merely merging their endpoints would invent the intermediate 9.
    sparse = fixture(bytes.fromhex(
        "4c 8d 05 f9 0f 00 00 85 d2 74 07 b9 08 00 00 00 eb 05 b9 0a 00 00 00 "
        "83 f9 09 74 1c 83 e1 02 c1 e9 01 eb 04"))
    sparse[0x228:0x233] = bytes.fromhex("89 c8 49 63 04 80 4c 01 c0 ff e0")
    sparse[0x238:0x23c] = bytes.fromhex("89 d9 eb ec")
    struct.pack_into("<ii", sparse, 0x400, 0x1048 - 0x2000, 0x1050 - 0x2000)
    check(sparse, 0x1031, cases=targets[:2])
    parity = sparse.copy()
    parity[0x217:0x21b] = bytes.fromhex("f6 c1 01 75")
    check(parity, 0x1031, cases=targets[:2])
    parity[0x213] = 9
    check(parity, 0x1031, valid=False)
    sparse[0x213] = 9
    check(sparse, 0x1031, valid=False)

    # A second JE using the first JE's unchanged flags is unreachable.
    # A fresh TEST makes it possible again, even with the same register.
    repeated = sparse.copy()
    repeated[0x207:0x218] = bytes.fromhex("89 d9 83 e1 01 83 fa 09 74 06 89 da 74 23 eb 01 90")
    repeated[0x218:0x21a] = bytes.fromhex("eb 0e")
    check(repeated, 0x1031, cases=targets[:2])
    repeated[0x211:0x213] = bytes.fromhex("85 d2")
    check(repeated, 0x1031, valid=False)

    # The index copy in ECX survives MOVSXD. Each transition checks its
    # own state. Address order and case order deliberately disagree.
    guarded = fixture(bytes.fromhex("4c 8d 05 f9 0f 00 00 31 c9 eb 05 cc cc cc cc cc "
                                    "89 c8 49 63 04 80 4c 01 c0 ff e0"))
    guarded[0x238:0x23c] = bytes.fromhex("89 d9 eb d4")
    guarded[0x240:0x24c] = bytes.fromhex("83 f9 00 75 f3 b9 01 00 00 00 eb c4")
    guarded[0x260:0x26c] = bytes.fromhex("83 f9 01 75 d3 b9 02 00 00 00 eb a4")
    arms = (0x1040, 0x1060, 0x1050)
    struct.pack_into("<iii", guarded, 0x400, *(ip - 0x2000 for ip in arms))
    check(guarded, 0x1019, cases=arms)
    guarded[0x262] = 2
    incomplete(guarded)

    # A prior branch can enter at CMP without skipping any part of the
    # proof. Only cross that branch if the zero-extension is needed.
    check(*relative(prefix="89 d1 85 d2 74 01 90"), cases=targets[:2])
    check(*relative(prefix="74 02 89 d1"), cases=targets[:2])
    check(*relative(prefix="8b 0a 85 c9 74 3a", after=""), cases=targets[:2])
    check(*relative(prefix="48 8b 0a 85 c9 74 39", after=""), valid=False)
    for producer in ("ff c9", "ff c1", "31 d1", "c1 c1 1e"):
        check(*relative(prefix=producer, after=""), cases=targets[:2])
    for producer in ("66 ff c9", "66 c1 c1 0e", "ff c8"):
        check(*relative(prefix=producer, after=""), valid=False)

    # MOV eax,[rax+disp] reuses the old base only after the checked read.
    for reload, valid in (("8b 40 40", True), ("8b 40 44", False), ("89 48 40 8b 40 40", False)):
        check(*relative(compare="83 78 40", after=reload, load="49 63 04 80"), valid=valid)
    # Before the memory CMP, even the load itself can invalidate the address.
    check(*relative(prefix="8b 48 40", compare="83 78 40", after=""), cases=targets[:2])
    check(*relative(prefix="8b 40 40", compare="83 78 40", after="", load="49 63 04 80"), valid=False)
    # An implicit accumulator write also invalidates an address between reads.
    for extend in ("66 98", "98", "48 98"):
        check(*relative(compare="83 78 40", after=extend+" 8b 40 40", load="49 63 04 80"), valid=False)
    # The store can be scheduled on either side of JA. Keep the guard
    # only when every byte written is outside the four-byte selector.
    for store, valid in (("c7 40 30 00 00 00 00", True), ("48 89 48 38", True),
                         ("89 48 44", True), ("88 48 3f", True), ("88 48 43", False),
                         ("48 89 48 39", False), ("66 89 48 3f", False), ("89 4a 44", False),
                         ("67 89 48 44", False), ("65 89 48 44", False), ("89 c8", False)):
        for before, after in ((store, ""), ("", store)):
            check(*relative(compare="83 78 40", before=before, after=after+" 8b 40 40",
                            load="49 63 04 80"), valid=valid)
    for sib in ("8a", "4a", "82", "8b"):
        view = check(*relative(compare="83 7c 8a 08", after=f"8b 4c {sib} 08"), valid=sib == "8a")
        if sib == "8a":
            assert "mem32[rdx+rcx*4+8]" in view, view

    # Independent packed selectors may overlap. Compute every reachable
    # slot from the two input masks, including holes and unchanged high bits.
    packed = (0x1048, 0x1050, 0x1048, 0x1060) * 2
    for high in ("83 e1 04", "83 e1 08", "83 e1 05", "80 e1 04", "83 e1 06",
                 "83 e1 07", "83 e1 0c", "80 e1 05"):
        code = bytes.fromhex("83 e2 03 " + high + " 09 d1 4c 8d 05 f1 0f 00 00 49 63 04 88 4c 01 c0 ff e0")
        data = fixture(code)
        struct.pack_into("<8i", data, 0x400, *(ip - 0x2000 for ip in packed))
        op, _, mask = bytes.fromhex(high)
        mask |= 0xffffff00 if op == 0x80 else 0
        slots = {(x & mask) | (y & 3) for x in (*range(16), 256) for y in range(4)}
        valid = slots == set(range(len(packed)))
        check(data, 0x1016, valid=valid, cases=packed if valid else ())
        if valid:
            struct.pack_into("<i", data, 0x400 + (len(packed)-1)*4, 0x70000000)
            check(data, 0x1016, valid=False)

    # The ABI preserves RSI. For RAX a bare RET is a direct proof, but
    # any path writing the register must invalidate the incoming value.
    for copy, cmp, load, helper, valid in (
            ("41 8b f0", "83 fe", "49 63 04 b0", "c3", True),
            ("49 8b f0", "83 fe", "49 63 04 b0", "c3", False),
            ("41 8b c0", "83 f8", "49 63 04 80", "c3", True),
            ("49 8b c0", "83 f8", "49 63 04 80", "c3", False),
            ("41 8b c0", "83 f8", "49 63 04 80", "48 89 c8 c3", False),
            ("41 8b c0", "83 f8", "49 63 04 80", "85 c9 74 03 48 89 c8 c3", False)):
        data, jump = relative(prefix=copy + " e8 88 00 00 00", compare=cmp, after="", load=load)
        code = bytes.fromhex(helper)
        data[0x290:0x290+len(code)] = code
        check(data, jump, valid=valid)

    # A back edge skips the LEA, but reloads the selector and checks AL
    # before extending it. Require every exit to be independently verified.
    loop = fixture(bytes.fromhex(
        "53 48 83 ec 20 4c 8d 05 f4 0f 00 00 85 d2 74 56 0f b6 02 3c 01 77 29 "
        "0f b6 c0 49 63 04 80 4c 01 c0 ff e0"))
    loop[0x248:0x24d] = bytes.fromhex("48 ff c2 eb bf")
    loop[0x266:0x270] = bytes.fromhex("48 83 c4 20 5b e9 20 00 00 00")
    loop[0x290] = 0xc3
    struct.pack_into("<ii", loop, 0x400, 0x1048 - 0x2000, 0x1050 - 0x2000)
    loop[0x4c0:0x4c8] = bytes.fromhex("01 05 02 00 05 32 01 30")
    struct.pack_into("<II", loop, 0x98 + 136, 0x20e0, 24)
    struct.pack_into("<4I", loop, 0x4e8, 0x20c0, 0x1090, 0x10a0, 0)
    check(loop, 0x1021)
    # The selector uses the incoming RDX on the first iteration. When
    # the back edge changes RDX, never call it invariant. An unproved
    # switch can still show that load but cannot reach the case field.
    def check_loop_fields(data, expected, partial=False):
        path.write_bytes(data)
        commands = b"fields entry 128\nexplain entry 128\nfields entry 128\nfields entry 1\n"
        if len(expected) > 1:
            commands += b"next\n"
        out = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"], input=commands, timeout=20)
        first, view, again, *pages = map(json.loads, out.splitlines())
        assert first == again and ("partial:" in first["scope"]) == partial, first
        assert ("partial:" in view["scope"]) == partial and "first pass" not in str(view), view
        assert [row for page in pages for row in page["lines"]] == first["lines"], pages
        assert [(r["rva"], r["text"]) for r in first["lines"]] == expected, first

    selector = "arg2+0x0 read8 zero-extended to 32"
    initial = " (first pass)"
    for update in ("90 90 90", "48 ff c2", "48 89 ca"):
        data = loop.copy()
        data[0x248:0x24b] = bytes.fromhex(update)
        data[0x250:0x254] = bytes.fromhex("8b 42 10 c3")
        suffix = "" if update.startswith("90") else initial
        check_loop_fields(data, [(0x1010, selector + (suffix or "; cmp 0x1@+1013")),
                                 (0x1050, "arg2+0x10 read32" + suffix)])
        data[0x269] = 0x28  # restoration no longer matches the allocation
        check_loop_fields(data, [(0x1010, selector + initial)], partial=True)

    # Move the table LEA inside the loop and keep the pointer in RBX.
    # Only the exact import or its actual thunk supplies a convention.
    for call, imported in (("ff 15 02 10 00 00", True), ("e8 53 00 00 00", True),
                           ("ff 15 0a 10 00 00", False), ("ff d0", False)):
        data = loop.copy()
        data[0x205:0x210] = bytes.fromhex("48 89 d3 90 4c 8d 05 f0 0f 00 00")
        data[0x212] = 3  # movzx eax, byte [rbx]
        arm = bytes.fromhex(call + " 8b 43 0c 48 ff c3")
        arm += bytes([0xeb, (0x09 - 0x48 - len(arm) - 2) & 255])
        data[0x248:0x248+len(arm)] = arm
        struct.pack_into("<ii", data, 0x400, 0x1048 - 0x2000, 0x1060 - 0x2000)
        struct.pack_into("<II", data, 0x98 + 120, 0x2010, 60)
        struct.pack_into("<IIIII", data, 0x410, 0x2070, 0, 0, 0x2080, 0x2050)
        for offset in (0x450, 0x470):
            struct.pack_into("<Q", data, offset, 0x2090)
        data[0x480:0x488] = b"Demo.dll"
        data[0x492:0x499] = b"GetTime"
        data[0x2a0:0x2a6] = bytes.fromhex("ff 25 aa 0f 00 00")
        expected = [(0x1010, selector + initial)]
        if imported:
            expected.append((0x1048 + len(bytes.fromhex(call)), "arg2+0xc read32" + initial))
        check_loop_fields(data, expected)

    # Three wrappers share one callee. Their arguments are distinct,
    # including a zero input that must not inherit a cached access.
    wrapped = loop.copy()
    wrapped[0x250:0x254] = bytes.fromhex("8b 42 10 c3")
    wrapped[0x480:0x498] = wrapped[0x4e0:0x4f8]
    struct.pack_into("<II", wrapped, 0x98+136, 0x2080, 5*12)
    wrapped[0x4c8:0x4d0] = bytes.fromhex("01 04 01 00 04 42 00 00")
    for i, setup in enumerate(("48 8d 51 20", "48 89 d2 90", "31 d2 90 90")):
        offset = 0xb0 + 0x18*i
        caller = bytes.fromhex("48 83 ec 28 " + setup + " e8") + struct.pack("<i", -offset-13)
        caller += bytes.fromhex("48 83 c4 28 c3")
        wrapped[0x200+offset:0x200+offset+len(caller)] = caller
        struct.pack_into("<III", wrapped, 0x498+12*i, 0x1000+offset, 0x1000+offset+len(caller), 0x20c8)
    path.write_bytes(wrapped)
    commands = b"fields 10b0\nfields 10c8\nfields 10e0\nfields 10b0\nfields entry\n"
    out = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"], input=commands, timeout=20)
    one, two, zero, again, callee = map(json.loads, out.splitlines())
    assert one == again and not zero["lines"], (one, again, zero)
    for rows, arg, offset, call in ((one, 1, 32, 0x10b8), (two, 2, 0, 0x10d0)):
        assert f"possible callee accesses via +0x1000 at +0x{call:x}" in rows["scope"], rows
        assert [(r["rva"], r["text"]) for r in rows["lines"]] == [
            (0x1010, f"arg{arg}+0x{offset:x} read8" + initial),
            (0x1050, f"arg{arg}+0x{offset+16:x} read32" + initial)], rows
    assert callee["lines"][0]["text"] == selector + initial, callee

    # R8 is volatile. A direct leaf may preserve the hoisted table base,
    # while even a byte write to R8B must invalidate that proof.
    for leaf, partial in (("8d 41 0c c3", False), ("41 b0 01 c3", True)):
        called = loop.copy()
        called[0x248:0x24f] = bytes.fromhex("e8 43 00 00 00 eb c1")
        called[0x290:0x294] = bytes.fromhex(leaf)
        check(called, 0x1021, partial=partial)
    for offset, replacement in ((0x269, 0x28), (0x26a, 0x5e), (0x26c, 0x21), (0x24c, 0xca)):
        damaged = loop.copy()
        damaged[offset] = replacement
        check(damaged, 0x1021, partial=True)

    # GCC can load the frame size before saving RBX, then probe and
    # subtract RAX. The size must still agree with UWOP_ALLOC_LARGE.
    probe = loop.copy()
    probe[0x200:0x20e] = bytes.fromhex("b8 20 10 00 00 53 e8 b5 00 00 00 48 29 c4")
    probe[0x20e:0x22c] = loop[0x205:0x223]
    probe[0x211], probe[0x218], probe[0x21f], probe[0x24c] = 0xeb, 0x4d, 0x20, 0xc8
    probe[0x266:0x273] = bytes.fromhex("48 81 c4 20 10 00 00 5b e9 1d 00 00 00")
    probe[0x2c0] = 0xc3
    probe[0x4c0:0x4cc] = bytes.fromhex("01 0e 03 00 0e 01 04 02 06 30 00 00")
    check(probe, 0x102a)
    for offset, replacement in ((0x201, 0x28), (0x205, 0x50), (0x4c6, 0x06)):
        damaged = probe.copy()
        damaged[offset] = replacement
        check(damaged, 0x102a, partial=True)

    loop[0x266:0x26b] = bytes.fromhex("e9 25 00 00 00")
    loop[0x290:0x29c] = bytes.fromhex("48 8d 0d 69 0f 00 00 e8 14 00 00 00")
    loop[0x2b0:0x2b7] = bytes.fromhex("b9 05 00 00 00 cd 29")
    check(loop, 0x1021)
    loop[0x2b0] = 0xc3
    check(loop, 0x1021, partial=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        run(Path(sys.argv[1]).resolve(), Path(directory))
