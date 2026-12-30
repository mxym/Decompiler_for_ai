"""Check call input recovery from bounded x86-64 code and linkage names."""
import struct
import sys
import tempfile
from pathlib import Path

from test_native_callsite import run, text
from test_native_coff import fixture as coff
from test_native_elf import image as elf
from test_native_query import program
from test_native_seh import gnu_invoice


def direct(opcode, ip, target):
    return bytes([opcode]) + struct.pack("<i", target - ip - 5)


def pe_call(exe, path, bodies, setup="", names=(), slots=(0x1000, 0x1020),
            leaf_without_unwind=False, target_offset=0, alignment=b"", frame=0x28, after=""):
    dest, entry = slots
    allocate = bytes.fromhex("48 83 ec") + bytes([frame]) + bytes.fromhex(setup)
    caller = allocate + direct(0xe8, entry + len(allocate), dest + target_offset)
    caller += bytes.fromhex(after)
    caller += bytes.fromhex("48 83 c4") + bytes([frame, 0xc3])
    if names:
        assert len(bodies) == 1 and entry == 0x1000 and entry + len(caller) <= dest
        data = coff([(name, dest - entry) for name in names])
        at = 0x200 + dest - entry
        data[0x200:0x200 + len(caller)] = caller
        data[at:at + len(bodies[0])] = bodies[0]
        struct.pack_into("<I", data, 0x404, 0x1000 + len(caller))
        struct.pack_into("<II", data, 0x40c, dest, dest + len(bodies[0]))
        if leaf_without_unwind:
            struct.pack_into("<I", data, 0x98 + 140, 12)
    else:
        data, locations = program([*bodies, caller])
        assert locations[-1] == entry and dest in locations, locations
        struct.pack_into("<I", data, 0x98 + 16, entry)
        if leaf_without_unwind:
            table = struct.unpack_from("<I", data, 0x98 + 240 + 40 + 20)[0]
            at = table + 12 * locations.index(dest)
            table_end = table + 12 * len(locations)
            data[at:table_end - 12] = data[at + 12:table_end]
            struct.pack_into("<I", data, 0x98 + 140, 12 * (len(locations) - 1))
        if alignment:
            first = 0x200 + dest - 0x1000 - len(alignment)
            data[first:first + len(alignment)] = alignment
    path.write_bytes(data)
    commands = [f"explain {entry:x}", f"function-asm {entry:x} 48", f"explain {entry:x}"]
    first, asm, repeat = run(exe, path, commands)
    assert first == repeat
    assert any(line["rva"] == entry + len(allocate) for line in asm["lines"])
    return text(first)


def check_carried_temporary(exe, path):
    # The helper reads ECX only. A later read in the caller can explain a
    # second setter, but only when the actual body leaves that slot intact.
    def inspect(put="41 89 c1", after="44 29 c8", body="89 c8 c3", between=""):
        return pe_call(exe, path, [bytes.fromhex(body)], f"{put} {between} b9 07000000",
                       slots=(0x1000, 0x1010), after=after)

    for put, after, keep in (("41 89 c1", "44 29 c8", "r9d=eax"),
                             ("49 89 c0", "49 89 00", "r8=rax"),
                             ("89 c2", "01 d0", "edx=eax"),
                             ("66 0f ef c0", "0f 11 03", "xmm0=0"),
                             ("66 0f ef d2", "0f 11 13", "xmm2=0")):
        view = inspect(put, after, "85 c9 74 02 31 c0 89 c8 c3")
        assert keep in view and "sub_1000(7)" in view, view
        assert "sub_1000(" not in inspect(put, "")
    for body in ("85 c9 74 03 45 89 d1 89 c8 c3",  # one arm
                 "85 c9 45 0f 45 ca 89 c8 c3",     # conditional write
                 "41 b1 01 89 c8 c3",               # partial write
                 "45 85 c9 89 c8 c3"):              # actual input beyond a gap
        assert "sub_1000(" not in inspect(body=body)
    for after in ("45 31 c9 44 29 c8", "41 b9 09000000 44 29 c8", "ff d3 44 29 c8"):
        assert "sub_1000(" not in inspect(after=after)
    for body in ("66 0f ef d2 89 c8 c3", "c5 fc 77 89 c8 c3", "c5 f8 57 d2 89 c8 c3",
                 "0f ae 09 89 c8 c3", "48 0f ae 09 89 c8 c3"):
        assert "sub_1000(" not in inspect("66 0f ef d2", "0f 11 13", body)
    assert "sub_1000(" not in inspect("66 0f ef d2", "0f ae 09 0f 11 13")
    assert "sub_1000(" not in inspect("89 c2", "01 d0", "89 c8 99 c3")
    assert "sub_1000(" not in inspect("89 c2", "01 d0", between="f7 e1")
    assert "sub_1000(" not in inspect(between="41 b8 02000000")
    # Join or jump into a continuation that uses the preserved value.
    for after in ("85 c0 74 01 90 44 29 c8", "eb 01 90 44 29 c8"):
        assert "sub_1000(7)" in inspect(after=after)
    for after in ("eb 03 44 29 c8 90", "eb 01 90 41 b1 02 44 29 c8"):
        assert "sub_1000(" not in inspect(after=after)

    # A spare register may be consumed by the same instruction that
    # replaces it. A zero idiom or a partial write cannot prove a use.
    for after in ("41 01 c1", "41 29 c1", "41 21 c1", "45 8b 09", "4d 8d 49 08"):
        assert "sub_1000(7)" in inspect(after=after), after
    for after in ("45 29 c9", "45 19 c9", "41 83 e1 00", "41 00 c1", "45 0f 45 c8"):
        assert "sub_1000(" not in inspect(after=after), after
    # No need to repeat a literal outside the invocation unless some
    # other operation can observe the original register write.
    assert "ecx=7" not in inspect()
    for later in ("01 c8", "48 8b 01", "74 02 01 c8"):
        view = inspect(after="44 29 c8 " + later)
        assert "ecx=7" in view and "sub_1000(7)" in view, view

    # The first callee must preserve R9 on all paths. The next one has
    # to read it before a write in its actual entry block.
    def second(body, gap="89 c3 31 c9", helper="89 c8 c3"):
        address = 0x1031 + len(bytes.fromhex(gap))
        tail = gap + " " + direct(0xe8, address, 0x1010).hex()
        return pe_call(exe, path, [bytes.fromhex(helper), bytes.fromhex(body)],
                       "41 89 c1 b907000000", slots=(0x1000, 0x1020), after=tail)

    use = "44 89 c8 c3"
    assert "r9d=eax; ebx=sub_1000(7).eax" in second(use)
    assert "r9d=eax; rbx=sub_1000(7).rax" in second(use, "48 89 c3 31 c9")
    assert "ecx=7; ebx=sub_1000(7).eax" in second("41 8b 01 c3", "89 c3 89 cf")
    for body in ("c3", "45 31 c9 " + use, "41 b1 00 " + use, "41 89 c1 " + use,
                 "45 19 c9 c3", "45 0f 45 ca c3", "85 ff 74 03 " + use):
        assert "sub_1000(" not in second(body), body
    for gap in ("41 b1 00", "45 31 c9", "ff d3"):
        assert "sub_1000(" not in second(use, gap), gap
    assert "sub_1000(" not in second(use, helper="85 c9 74 03 45 89 d1 89 c8 c3")

    # A second leaf may intervene. A partial write on just one edge
    # prevents carrying the temporary across that helper.
    later = direct(0xe8, 0x1031, 0x1010).hex() + " 44 29 c8"
    for body, preserved in (("89 c8 c3", True), ("41 b1 01 89 c8 c3", False),
                            ("85 c9 74 03 45 89 d1 89 c8 c3", False)):
        view = pe_call(exe, path, [bytes.fromhex("89 c8 c3"), bytes.fromhex(body)],
                       "41 89 c1 b907000000", slots=(0x1000, 0x1020), after=later)
        assert ("sub_1000(7)" in view) == preserved, view
        assert "r9d=eax" in view, view


def check_vector_saves(exe, path):
    # ALLOC_SMALL and SAVE_XMM128. The store aliases the fifth slot.
    def inspect(record="09 68 0200", extra="", size=0x38, target="89 c8 c3"):
        mov = "0f 29 74 24 20"
        head = bytes.fromhex("4883ec") + bytes([size]) + bytes.fromhex(mov + " " + extra + " b907000000")
        caller = head + direct(0xe8, 0x1010 + len(head), 0x1000)
        caller += bytes.fromhex("0f28742420 4883c4") + bytes([size, 0xc3])
        data, (_, entry) = program([bytes.fromhex(target), caller])
        struct.pack_into("<I", data, 0x98 + 16, entry)
        if record:
            unwind = bytes.fromhex("01 09 03 00 " + record + " 04 62 0000")
            offset = 0x98 + 240 + 40
            vaddr, raw, base = struct.unpack_from("<III", data, offset + 12)
            struct.pack_into("<I", data, base + 20, vaddr + raw)
            struct.pack_into("<I", data, offset + 8, raw + len(unwind))
            struct.pack_into("<I", data, offset + 16, raw + len(unwind))
            data += unwind
        path.write_bytes(data)
        page, = run(exe, path, [f"explain {entry:x}"])
        return text(page)

    assert "sub_1000(7)" in inspect()
    for bad in (inspect(""), inspect("09 78 0200"), inspect("08 68 0200"), inspect("09 68 0300"),
                inspect(size=0x48), inspect(extra="c7442420 07000000"), inspect(target="8b442428 01c8 c3"),
                inspect(extra="0f28f1"), inspect(extra="4d89c2")):  # incoming XMM1 or R8 survives
        assert "sub_1000(" not in bad and "xmm6" in bad, bad


def check_private_spill(exe, path):
    def inspect(save="89 5424 20", reload="8b 5424 20", leaf="89 c8 c3", between=""):
        return pe_call(exe, path, [bytes.fromhex(leaf)], f"{save} {between} b9 07000000",
                       slots=(0x1000, 0x1010), after=reload, frame=0x38)

    for save, reload, store, load in (
        ("89 5424 20", "85 c0 8b 5424 20", "mem32[rsp+32]=edx", "edx=[rsp+32]"),
        ("48 89 4424 20", "8b 5424 28 4c 8b 5424 20", "mem64[rsp+32]=rax", "r10=[rsp+32]"),
    ):
        result = inspect(save, reload)
        assert all(piece in result for piece in (store, "sub_1000(7)", load)), result

    # The same caller pattern can also pass a real stack argument. An
    # indirect read, a change on one arm, or an address escape matters too.
    for leaf in ("8b442428 01c8 c3", "488d442428 8b00 01c8 c3",
                 "8bc1 85c9 7404 8b442428 c3", "488d542428 89c8 c3"):
        result = inspect(leaf=leaf)
        assert "sub_1000(7)" not in result, result
    for change in ("c6 4424 21 00", "48 8903"):
        for result in (inspect(between=change), inspect(reload=change + " 8b542420")):
            assert "sub_1000(7)" not in result, result
    for reload in ("", "488b542420", "8b542421", "84c0 7504 8b542420",
                   "ffd0 8b542420", "4883ec10 8b542420", "85c0 7501 90 8b542420"):
        result = inspect(reload=reload)
        assert "sub_1000(7)" not in result, result
    for save in ("c7 4424 20 09000000", "89 5c24 20"):
        result = inspect(save=save)
        assert "sub_1000(7)" not in result, result

    # Adjacent dwords can be restored in either order. A write to the
    # final byte or a bit string with a variable offset is a barrier.
    for other, valid in (("44 89 4424 24", True), ("44 89 4424 23", False),
                         ("0f ab 5424 28", False)):
        view = inspect(between=other, reload="44 8b 4424 24 8b 5424 20")
        assert ("sub_1000(7)" in view) == valid, (other, view)
    view = inspect(save="48 89 5424 20", between="44 89 4424 24", reload="48 8b 5424 20")
    assert "sub_1000(7)" not in view, view

    # The same normal continuation can be shared with other callers.
    # A direct jump still runs the reload. A branch may skip it.
    for edge, valid in (("eb 01 90", True), ("eb 02 31 c0", True), ("75 04", False),
                        ("eb fe", False), ("eb 01 90 89 0424", False)):
        view = inspect(reload=edge + " 8b 5424 20")
        assert ("sub_1000(7)" in view) == valid, (edge, view)

    # A packed save can overlap two outgoing slots. Check all of its
    # bytes, the move class and the volatile register bank.
    packed = "0f 29 5c24 20"
    load = "66 0f 28 5424 20"
    for save, restore, between, valid in (
        (packed, load, "", True),
        ("66 0f d6 0424", "f3 0f 7e 0424", "", True),  # home area
        ("66 0f d6 4424 20", "f3 0f 7e 5424 20", "", True),
        ("f3 0f 11 4424 20", "f3 0f 10 5424 20", "", True),
        (packed, load, "c6 4424 2f 00", False),
        (packed, load, "c6 4424 27 00", False),
        (packed, "f3 0f 7e 5424 20", "", False),
        (packed, "0f 58 5424 20", "", False),
        ("0f 29 7424 20", load, "", False),
        ("66 0f d6 4424 20", "48 8b 5424 20", "", False),
        (packed, "0f 10 5424 28", "", False),
    ):
        view = inspect(save, restore, between=between)
        assert ("sub_1000(7)" in view) == valid, (save, restore, between, view)
    assert "sub_1000(7)" not in inspect(packed, load, leaf="8b 4424 30 01c8 c3")


def check_frame_addresses(exe, path):
    # Address propagation is tied to the RSP at this physical call.
    # A copied address survives a later replacement of the original.
    for tail, valid in (("48 89 e9", True), ("48 89 eb 48 31 ed 48 89 d9", True),
                        ("48 89 e9 48 8d 6c24 30", True), ("89 e9", False),
                        ("40 b5 02 48 89 e9", False), ("48 83 ec 10 48 89 e9", False),
                        ("55 48 89 e9", False), ("ff d0 48 89 e9", False),
                        ("85 d2 74 02 31 ed 48 89 e9", False),
                        ("48 0f 45 eb 48 89 e9", False)):
        setup = "48 8d 6c24 20 " + tail
        pe_call(exe, path, [bytes.fromhex("48 8b 01 c3")], setup, slots=(0x1000, 0x1010), frame=0x58)
        pc = 0x1014 + len(bytes.fromhex(setup))
        for mode in ("--session", "--session-compact"):
            rows = run(exe, path, [f"explain call:rva:{pc:x} 1", "explain entry"] * 2, mode=mode)
            assert text(rows[0]) == text(rows[2]) and text(rows[1]) == text(rows[3]), rows
            assert ("sub_1000(rsp+32)" in text(rows[0])) == valid, (tail, rows)
            if tail == "48 89 e9":
                assert "sub_1000(rbp)" in text(rows[1]), rows

    # Two frame addresses around an outgoing store. A focused answer
    # may drop the pure LEAs only when the continuation cannot use the
    # registers. It must keep the store and preserve the ordinary page.
    setup = "4c 8d 44 24 20 48 8d 54 24 28 48 c7 44 24 20 00000000"
    leaf = bytes.fromhex("48 8b 01 48 03 02 49 03 00 c3")
    pc = 0x1014 + len(bytes.fromhex(setup))
    for tail, live in (("31 d2 45 31 c0", False), ("4c 89 c0", True)):
        pe_call(exe, path, [leaf], setup, slots=(0x1000, 0x1010), frame=0x48, after=tail)
        query = f"explain call:rva:{pc:x} 1"
        whole, focused, again = run(exe, path, ["explain entry", query, "explain entry"],
                                    mode="--session-compact")
        cold, = run(exe, path, [query], mode="--session-compact")
        scope = None
        for page in (whole, focused, again):
            if page.pop("scope_ref", None) == "prev":
                assert scope is not None
                page["scope"] = scope
            scope = page.get("scope")
        assert whole == again and focused == cold, (whole, focused, again, cold)
        assert text(focused).endswith("mem64[rsp+32]=0; sub_1000(entry.rcx,rsp+40,rsp+32)"), focused
        assert ("r8=rsp+32;" in text(focused)) == live, focused
        if not live:
            assert "rdx=rsp+40;" not in text(focused), focused


def check_pe(exe, path):
    # Several balanced tail transfers carry original arguments through different
    # registers. A temporary copy of ECX does not imply a third input.
    leaf = bytes.fromhex("0f b6 c1 6b c0 03 01 d0 c3")
    swap = bytes.fromhex("89 c8 89 d1 89 c2") + direct(0xe9, 0x1016, 0x1000)
    jump = direct(0xe9, 0x1020, 0x1010)
    last_jump = direct(0xe9, 0x1030, 0x1020)
    call = pe_call(exe, path, [leaf, swap, jump, last_jump], "b9 09000000 ba 07000000",
                   slots=(0x1030, 0x1040))
    assert "sub_1030(" in call and all(word in call for word in ("9", "7")), call

    setup = "b9 09000000 ba 07000000"
    named = bytes.fromhex("0f b6 c2 01 c8 c3")
    for linkage in ("?subtotal@@YAIIE@Z", "_Z8subtotaljh"):
        call = pe_call(exe, path, [named], setup, (linkage,), (0x1020, 0x1000))
        assert "subtotal(" in call and all(word in call for word in ("9", "7")), call
    leaf_call = pe_call(exe, path, [named], setup, ("?subtotal@@YAIIE@Z",),
                        (0x1020, 0x1000), leaf_without_unwind=True)
    assert "subtotal(" in leaf_call, leaf_call

    # The named and unnamed bodies have identical instructions and exits.
    # The unnamed leaf's RVA follows alignment padding and has no unwind row.
    no_pdata = pe_call(exe, path, [b"\xc3", named], setup, slots=(0x1010, 0x1020), leaf_without_unwind=True)
    assert "sub_1010(" in no_pdata and all(word in no_pdata for word in ("9", "7")), no_pdata
    middle = pe_call(exe, path, [b"\xc3", b"\x90" + named], setup,
                     slots=(0x1010, 0x1020), leaf_without_unwind=True, target_offset=1)
    assert "sub_1011(" not in middle, middle
    for leaf_code in (bytes.fromhex("8b 01 ff e2"), bytes.fromhex("8b 01 0f"),
                      bytes.fromhex("8b 01") + direct(0xe9, 0x1012, 0x1020)):
        call = pe_call(exe, path, [b"\xc3", leaf_code], setup, slots=(0x1010, 0x1020), leaf_without_unwind=True)
        assert "sub_1010(" not in call, (leaf_code, call)

    # A validated predecessor ends before compiler-style multi-byte padding.
    # An unnamed frame-less forwarder then carries its inputs to a known entry.
    forward = direct(0xe9, 0x1010, 0x1020)
    align = bytes.fromhex("66 0f 1f 84 00 00 00 00 00 66 0f 1f 44 00 00")
    forwarded = pe_call(exe, path, [b"\xc3", forward, named], setup,
                        slots=(0x1010, 0x1030), leaf_without_unwind=True, alignment=align)
    assert "sub_1010(" in forwarded and all(word in forwarded for word in ("9", "7")), forwarded
    adjacent = pe_call(exe, path, [b"\xc3", forward, named], setup,
                       slots=(0x1010, 0x1030), leaf_without_unwind=True, alignment=align[:9]+b"\xf4"+align[10:])
    assert "sub_1010(" not in adjacent, adjacent

    # A second anonymous leaf needs a closed instruction stream
    # before it. A return byte inside an immediate is insufficient,
    # as is a path entering this candidate or another instruction.
    for prefix, valid in (("89c8 c3", True), ("89c8", False), ("b8 000000c3", False),
                          ("750e 89c8 c3", False), ("7501 b8 01000000 c3", False)):
        gap = bytes.fromhex(prefix).ljust(16, b"\x90")
        row = pe_call(exe, path, [b"\xc3", gap + named], setup, slots=(0x1010, 0x1030),
                      leaf_without_unwind=True, target_offset=16)
        assert ("sub_1020(" in row) == valid, (prefix, row)
    long_leaf = b"\x90" * 100 + named
    row = pe_call(exe, path, [b"\xc3", long_leaf], setup, slots=(0x1010, 0x1080),
                  leaf_without_unwind=True)
    assert "sub_1010(" in row, row

    first = bytes.fromhex("85 c9 31 d2 45 31 c0 45 31 c9")
    first += direct(0xe9, 0x1000 + len(first), 0x1010)
    second = direct(0xe9, 0x1010, 0x1000)
    cycle = pe_call(exe, path, [first, second], "b9 09000000", slots=(0x1000, 0x1020))
    assert "sub_1000(" not in cycle, cycle

    # The conditional external target is an independent entry. Both its
    # inherited integer values and the local fall-through are checked.
    branch = bytes.fromhex("85 c9 75 0c 31 c0 c3")
    branch_leaf = bytes.fromhex("8d 04 11 c3")
    conditional = pe_call(exe, path, [branch, branch_leaf], setup, slots=(0x1000, 0x1020))
    assert "sub_1000(" in conditional and all(word in conditional for word in ("9", "7")), conditional

    high = bytes.fromhex("0f b6 c5 c3")
    for prepared, valid in (("b9 00070000", True), ("b5 07", False), ("b1 07", False)):
        selected = pe_call(exe, path, [high], prepared, ("?subtotal@@YAII@Z",), (0x1020, 0x1000))
        assert ("subtotal(" in selected) == valid, (prepared, selected)
    mixed_byte = bytes.fromhex("0f b6 c5 01 c8 c3")
    merged_bytes = pe_call(exe, path, [mixed_byte, b"\xc3"], "b9 00070000")
    assert "sub_1000(" in merged_bytes, merged_bytes

    # Narrow consumption does not shrink a validated source declaration.
    # A full dword write supplies -1. A word-only write leaves the upper
    # bytes unknown and cannot produce the same declared argument.
    narrow_body = bytes.fromhex("0f bf c1 c3")
    full = pe_call(exe, path, [narrow_body], "b9 ffffffff", ("?subtotal@@YAHH@Z",), (0x1020, 0x1000))
    assert "subtotal(-1)" in full and "u16(-1)" not in full, full
    low = pe_call(exe, path, [narrow_body], "66 b9 ffff", ("?subtotal@@YAHH@Z",), (0x1020, 0x1000))
    assert "subtotal(" not in low, low

    # Kc precedes PKc in the substitution dictionary. Only S0_ denotes
    # the preceding pointer in this unscoped name.
    pointer_inputs = bytes.fromhex("0f b6 01 0f b6 12 01 d0 c3")
    pointers = "48 c7 c1 09000000 48 c7 c2 07000000"
    for spelling, valid in (("_Z8subtotalPKcS0_", True), ("_Z8subtotalPKcS_", False),
                            ("_Z8subtotalPKcS2_", False)):
        call = pe_call(exe, path, [pointer_inputs], pointers, (spelling,), (0x1020, 0x1000))
        assert ("subtotal(" in call) == valid, (spelling, call)

    # The formal byte is consumed through its 32-bit parent. The caller
    # must provide a definition of all the bytes actually consumed.
    promoted_body = bytes.fromhex("8d 04 11 c3")
    for prepared, valid in ((setup, True), ("b9 09000000 b2 07", False)):
        call = pe_call(exe, path, [promoted_body], prepared, ("?subtotal@@YAIIE@Z",), (0x1020, 0x1000))
        assert ("subtotal(" in call) == valid, (prepared, call)

    # A nested name can describe a static function or an object method.
    # The callee's first pointer read matches either physical layout.
    # A prepared second pointer stops the one-slot display.
    object_body = bytes.fromhex("8b 01 c3")
    for prepared, valid in (("48 c7 c1 09000000", True), (pointers, False)):
        call = pe_call(exe, path, [object_body], prepared,
                       ("_ZN4Bill8subtotalEPi",), (0x1020, 0x1000))
        assert ("Bill::subtotal(" in call) == valid, (prepared, call)

    # RDX participates in computing RCX and remains set at the call.
    # Its original bytes are excluded only if every path kills them.
    derived_pointer = "48 8d 54 24 10 48 8d 4a 08"
    for prefix, closed in (("", False), ("31 d2", True), ("30 d2", False),
                           ("49 89 d2 31 d2", False), ("85 c9 75 02 31 d2", False)):
        call = pe_call(exe, path, [bytes.fromhex(prefix) + object_body], derived_pointer,
                       ("_ZN4Bill8subtotalEPi",), (0x1020, 0x1000))
        assert ("Bill::subtotal(" in call) == closed, (prefix, call)

    # Physical consumption in either branch is enough to identify a slot.
    # The width of the other branch's slot still comes from its own read.
    arms = bytes.fromhex("85 c9 74 06 0f b6 c2 c3 90 90 41 0f b6 c0 c3")
    call = pe_call(exe, path, [arms], setup + " 41 b8 03000000",
                   ("?filter@@YAIIEE@Z",), (0x1020, 0x1000))
    assert "filter(" in call and all(word in call for word in ("9", "7", "3")), call

    for names in (("?subtotal@@YAIIEI@Z",),   # Encoded but unused third input.
                  ("?subtotal@@YAIIEZZ",),    # Variadic.
                  ("?subtotal@@YAIIM@Z",),    # The encoded second slot is XMM1.
                  ("?subtotal@@YAPEAIIE@Z", "?other@@YAIIE@Z")):  # Aliased entry.
        call = pe_call(exe, path, [named], setup, names, (0x1020, 0x1000))
        assert "subtotal(" not in call and "sub_1020(" not in call, (names, call)

    # Untyped code must also fall back when the body contradicts the default
    # integer layout or reads outside its register arguments.
    for hex_code in (
        "48 89 c8 48 89 11 4c 89 41 08 c3",         # Hidden result storage.
        "48 8d 01 48 89 11 4c 89 41 08 c3",         # LEA copies the same destination.
        "f2 0f 2c c1 01 c8 c3",                     # XMM1 read before write.
        "8b 44 24 28 01 c8 c3",                     # Fifth input lives on stack.
        "8d 04 19 c3",                              # Unexpected live RBX.
        "0f b6 c5 c3",                              # High byte cannot imply a low-byte input.
    ):
        call = pe_call(exe, path, [bytes.fromhex(hex_code), b"\xc3"], setup)
        assert "sub_1000(" not in call, (hex_code, call)


def check_fresh_setup(exe, path):
    # Only ECX is consumed directly. Remaining positions reach an opaque
    # callback untouched. A second caller can still pass an extra input.
    leaf = bytes.fromhex("48 83 ec 28 85 c9 74 06 ff 15 20000000 48 83 c4 28 c3")
    front = bytes.fromhex("48 83 ec 28")
    end = bytes.fromhex("48 83 c4 28 c3")
    call = bytes.fromhex("ff 15 10000000")
    copy = bytes.fromhex("b9 07000000")
    variants = [call + copy, copy, call + copy + bytes.fromhex("ba 09000000"),
                call + copy + bytes.fromhex("89 44 24 20"), call + copy + bytes.fromhex("0f 57 c9"),
                bytes.fromhex("85 ff 74 06") + call + copy, call + bytes.fromhex("b1 07")]
    data, locations = program([leaf] + [front + v + bytes(5) + end for v in variants])
    struct.pack_into("<I", data, 0x98 + 16, locations[1])
    queries = []
    for ip, v in zip(locations[1:], variants):
        site = ip + len(front) + len(v)
        off = site - 0x1000 + 0x200
        data[off:off+5] = direct(0xe8, site, 0x1000)
        queries.append(f"explain {ip:x} 48")
    path.write_bytes(data)
    for mode in ("--session", "--session-compact"):
        answers = run(exe, path, queries+queries[::-1], mode=mode)
        for i, result in enumerate(answers[:len(queries)]):
            assert text(result) == text(answers[-1-i]), result
            assert ("sub_1000(" in text(result)) == (i == 0), (i, result)
        assert "7" in text(answers[0]), answers[0]

    # A later full replacement covers a temporary in the same slot.
    # An extra argument or a partial final definition is different.
    for setup, valid in (("b9 01000000 b9 02000000", True),
                         ("b9 01000000 ba 02000000 b9 03000000", False),
                         ("b9 01000000 b1 02", False)):
        view = pe_call(exe, path, [leaf], call.hex() + setup)
        assert ("sub_1000(" in view) == valid, (setup, view)
        if valid:
            assert "sub_1000(2)" in view, view

    # The callee has an opaque child and a private frame. Only accept
    # a matched spill above the first stack slot without another caller.
    save = "4c 89 5424 28"
    load = "4c 8b 5424 28"
    for before, after, valid in (
        (save, load, True), (save, "48 8b 5424 28", True),
        (save, "", False), (save, "4c 8b 5424 30", False),
        (save, "4c 89 5424 28 " + load, False),
        (save + " 48 89 03", load, False),
        (save + " c6 4424 2f 01", load, False),
        (save + " ba 04000000", load, False),
        ("4c 89 5424 20", "4c 8b 5424 20", False),
        ("48 89 5c24 28", load, False),
    ):
        view = pe_call(exe, path, [leaf], call.hex() + before + copy.hex(), after=after, frame=0x38)
        assert ("sub_1000(7)" in view) == valid, (before, after, view)
    frame_alias = bytes.fromhex("48 83 ec 28 85 c9 48 8d 0c 24 ff 15 20000000 48 83 c4 28 c3")
    hidden = bytes.fromhex("48 83 ec 28 85 c9 8b 44 24 58 ff 15 20000000 48 83 c4 28 c3")
    for callee in (frame_alias, hidden):
        view = pe_call(exe, path, [callee], call.hex() + save + copy.hex(), after=load, frame=0x38)
        assert "sub_1000(" not in view, view

    # The fifth slot additionally needs a matching fresh caller and
    # restoration to the original register. Neither alone is enough.
    for extra, restore, valid in (("", "4c 8b 5424 20", True), ("", "48 8b 5424 20", False),
                                  ("ba 09000000", "4c 8b 5424 20", False)):
        groups = [(call + copy + bytes.fromhex(extra), b""),
                  (call + bytes.fromhex("4c 89 5424 20") + copy, bytes.fromhex(restore))]
        data, entries = program([leaf] + [bytes.fromhex("48 83 ec 38") + setup + bytes(5) + after +
                                         bytes.fromhex("48 83 c4 38 c3") for setup, after in groups])
        struct.pack_into("<I", data, 0x98 + 16, entries[1])
        for ip, (setup, _) in zip(entries[1:], groups):
            pc = ip + 4 + len(setup)
            off = pc - 0x1000 + 0x200
            data[off:off + 5] = direct(0xe8, pc, 0x1000)
        path.write_bytes(data)
        view = text(run(exe, path, [f"explain {entries[-1]:x} 48"])[0])
        assert ("sub_1000(7)" in view) == valid, (extra, restore, view)
        assert "[rsp+32]" in view, view

    # Keep all saves visible. Every register needs a matching reload,
    # even when the scalar and vector loads run in a different order.
    save2 = "4c 89 5c24 30 "
    load2 = "4c 8b 5c24 30 "
    vector = "0f 11 5c24 40 "
    restore = "0f 10 6424 40 "
    for before, after, valid in (
        (save2 + save, load2 + load, True),
        (vector + save, load + restore, True),
        (vector + save2 + save, load2 + restore + load, True),
        ("66 0f d6 5c24 40", "f3 0f 7e 6424 40", True),
        (save2 + save, load, False),
        (save2 + save, load2 + "75 05 " + load, False),
        (save2 + save, load2 + "48 83 c4 08 " + load, False),
        (save2 + save, load2 + "48 89 03 " + load, False),
        (save2 + save, load2 + "44 8b 5424 28", False),
        (save2 + save, load2 + "f3 0f 7e 6424 28", False),
        (vector + "4c 89 5c24 48", restore + "4c 8b 5c24 48", False),
        ("0f 11 7424 40", restore, False),
        ("0f 11 5c24 20", "0f 10 5c24 20", False),
    ):
        view = pe_call(exe, path, [leaf], call.hex() + before + copy.hex(), after=after, frame=0x68)
        assert ("sub_1000(7)" in view) == valid, (before, after, view)
        if valid:
            assert "rsp+" in view and view.index("rsp+") < view.index("sub_1000("), view

    # Scratch work cannot write any part of an extra position, even as
    # the second destination or through the implicit RDX:RAX pair.
    for step, valid in (("48 98", True), ("0f 57 f6", True), ("83 43 08 01", True),
                        ("48 0f a3 e8", True), ("48 87 d8", True), ("48 87 da", False),
                        ("48 c1 e3 05", True), ("48 d3 eb", True), ("0f bd c3", True),
                        ("48 0f ad f3", True), ("f3 0f b8 c3", True), ("48 d3 ea", False),
                        ("49 0f ad f8", False), ("0f bd d3", False), ("41 c1 c0 03", False),
                        ("c1 64 24 20 01", False),
                        ("41 87 d8", False), ("66 0f ef db", False), ("48 f7 e7", False),
                        ("83 44 24 28 01", False), ("48 83 45 00 01", False)):
        view = pe_call(exe, path, [leaf], call.hex() + step + copy.hex())
        assert ("sub_1000(7)" in view) == valid, (step, view)

    # D3 and SHRD use CL. Neither a one-bit nor an immediate shift does.
    for shift, expected in (("d3 e0", "sub_1000(5)"), ("0f ad d0", "sub_1000(5,edx)"),
                            ("d1 e0", ""), ("0f ac d0 05", "")):
        body = bytes.fromhex("b8 01000000 " + shift + " c3")
        view = pe_call(exe, path, [body], "b9 05000000", slots=(0x1000, 0x1010))
        assert (expected in view if expected else "sub_1000(" not in view), (shift, view)

    # An unrelated indirect transfer leaves the caller open. Explicit
    # writes establish only the register at this call, never a literal
    # from another path. The declaration requires the full dword.
    for setup, valid in (("b9 08000000", True), ("b9 08000000 ba 05000000", False),
                         ("85 f6 74 05 b9 08000000", False), ("66 b9 0800", False)):
        view = pe_call(exe, path, [bytes.fromhex("0f bf c1 c3")], "85 ff 75 02 ff e0 " + setup,
                       ("?subtotal@@YAHH@Z",), (0x1040, 0x1000))
        assert ("subtotal(" in view) == valid and "subtotal(8)" not in view, (setup, view)


def append_unwind(data, descriptors):
    section = 0x98 + 240 + 40
    rva, size, raw = struct.unpack_from("<III", data, section + 12)
    for i, descriptor in enumerate(descriptors):
        struct.pack_into("<I", data, raw + 12*i + 8, rva + size)
        data += bytes.fromhex(descriptor)
        size = len(data) - raw
    struct.pack_into("<III", data, section + 8, size, rva, size)


def check_nested_inputs(exe, path):
    front = bytes.fromhex("48 83 ec 28")
    end = bytes.fromhex("48 83 c4 28 c3")
    # A direct tail jump can inherit the prefix of a returning child.
    # A read before a truncated instruction or unresolved jump cannot
    # prove that the child's full input prefix has been seen.
    leaf = front + bytes.fromhex("85 c9 74 06 ff 15 20000000") + end
    for child, valid in ((leaf, True), (bytes.fromhex("85 c9 0f"), False),
                         (bytes.fromhex("85 c9 ff e0"), False),
                         (bytes.fromhex("85 c9 74 03 89 c8 c3 ff e0"), False)):
        target = 0x1000 + (len(child) + 15) // 16 * 16
        jump = direct(0xe9, target, 0x1000)
        view = pe_call(exe, path, [child, jump], "ff 15 10000000 b9 07000000",
                       slots=(target, target+16))
        assert (f"sub_{target:x}(7)" in view) == valid, (child, view)

    kill = bytes.fromhex("31 d2 45 31 c0 45 31 c9")
    # The child leaves RCX open at the callback. RDX/R8/R9 cannot
    # reach it if all three have been replaced on every path.
    for prefix, valid in ((kill, True), (kill[:-3], False),
                          (bytes.fromhex("85 c9 74 08") + kill, False)):
        child = front + prefix + bytes.fromhex("ff 15 20000000") + end
        def parent(ip):
            return front + bytes.fromhex("85 c9") + direct(0xe8, ip + 6, 0x1000) + end
        def caller(ip, target):
            return front + bytes.fromhex("b9 07000000") + direct(0xe8, ip + 9, target) + end
        data, entries = program([child, parent(0x1020), parent(0x1030),
                                 caller(0x1040, 0x1020), caller(0x1060, 0x1030)])
        assert entries[1:] == [0x1020, 0x1030, 0x1040, 0x1060], entries
        struct.pack_into("<I", data, 0x98 + 16, entries[3])
        path.write_bytes(data)
        queries = ["explain 1040", "explain 1060"]
        for mode in ("--session", "--session-compact"):
            first = run(exe, path, queries, mode=mode)
            reverse = run(exe, path, queries[::-1], mode=mode)
            for dest, answer, other in zip(entries[1:3], first, reversed(reverse)):
                # Compact sessions share the preceding scope header.
                assert answer["lines"] == other["lines"], (answer, other)
                assert (f"sub_{dest:x}(7)" in text(answer)) == valid, (prefix, answer)

    def paired_callers(child, parent, unwind=(), extra="", second="ba04000000"):
        target = 0x1000 + (len(child) + 15) // 16 * 16
        args = front + bytes.fromhex("4889d9 " + second + " 41b803000000 " + extra)
        parts = [child, parent]
        sites = []
        for _ in range(2):
            site = 0x1000 + sum((len(b) + 15) // 16 * 16 for b in parts) + len(args)
            parts.append(args + direct(0xe8, site, target) + end)
            sites.append(site)
        data, entries = program(parts)
        struct.pack_into("<I", data, 0x98 + 16, entries[2])
        if unwind:
            append_unwind(data, unwind)
        path.write_bytes(data)
        queries = [f"explain call:rva:{site:x} 1" for site in sites]
        rows = run(exe, path, queries, mode="--session-compact")
        # The same setup at two addresses must have the same evidence.
        # Its MOVSS/MOVSD positions, when displayed, belong to each caller.
        expected = text(rows[0])
        if "rcx=rbx@" in expected:
            a, b = (f"rcx=rbx@+0x{entry + len(front):x}" for entry in entries[2:])
            assert a in expected and b not in expected, rows
            expected = expected.replace(a, b)
        if second in ("f30f100f", "f20f100f"):
            bits = 32 if second.startswith("f3") else 64
            start = len(front) + 3  # after MOV RCX,RBX
            prefix = f"xmm1.lo{bits}=[rdi]@+0x"
            a, b = (prefix + f"{entry + start:x}" for entry in entries[2:])
            if prefix in expected:
                assert a in expected and b not in expected, rows
                expected = expected.replace(a, b)
        assert text(rows[1]) == expected, rows
        return text(rows[0])

    # A helper gets the address of RCX's saved qword. Updating that
    # cell cannot replace the saved RDX or R8 used after the call.
    def by_address(helper, after="", read="8b01", unwind=True):
        child = bytes.fromhex(helper)
        target = 0x1000 + (len(child) + 15) // 16 * 16
        saved = bytes.fromhex("48894c2408 4889542410 4c89442418 " + read) + front
        saved += bytes.fromhex("488d4c2430")
        parent = saved + direct(0xe8, target + len(saved), 0x1000)
        parent += bytes.fromhex(after + "488b442438 4803442440") + end
        return paired_callers(child, parent, ("01000000",) if unwind else ())

    load = "488b01 488b10 "
    update = load + "488911 c3"
    # The selected row retains EDX (a possible second result at RET)
    # once, at its own argument position.
    assert by_address(update) == "sub_1010(rbx,edx=4,3)"
    assert by_address(load + "85d2 7403 488911 c3") == "sub_1010(rbx,edx=4,3)"
    for store in ("48895108", "8911", "48895104", "488911 48895008", "488d4908 488911",
                  "488911 85d2 7401 c3 cc", "488911 85d2 7404 48895108"):
        assert "sub_" not in by_address(load + store + " c3"), store
    for clobber in ("ff1500010000", "4889542438", "8900"):
        assert "sub_" not in by_address(update, clobber), clobber
    assert "sub_" not in by_address("31c0 488901 c3", read="")
    assert "sub_" not in by_address(update, unwind=False)

    # One arm returns a scalar before any input pointer escapes. A
    # different arm stores through RCX and jumps to a local helper.
    # Only a clean work cutoff after a proven RET leaves a trial.
    long_path = "90" * 2100 + "31c0 c3"
    returning = "8b01 39d0 7503 31c0 c3 "

    def bounded_jump(code=returning + long_path, value="31c0", dest=0x1000, extra=""):
        child = bytes.fromhex(code)
        target = 0x1000 + (len(child) + 15) // 16 * 16
        arm = bytes.fromhex(value + " c3")
        parent = bytes.fromhex("85d2 75") + bytes([len(arm)]) + arm + bytes.fromhex("8911 4401c2")
        parent += direct(0xe9, target + len(parent), dest)
        return paired_callers(child, parent, ("01000000", "01000000"), extra)

    assert "(rbx,edx=4,3)" in bounded_jump()
    for code in ("cc", "8b01 ff e0", returning + "0f", returning + "ff e0",
                 "8b442428 0301 03c2 c3", "8b01 39d0 " + long_path):
        assert "sub_" not in bounded_jump(code), code[:32]
    for value in ("4889c8", "31c0 480f44c1", "8911 31c0"):
        assert "sub_" not in bounded_jump(value=value), value
    assert "sub_" not in bounded_jump(dest=0x5000)
    assert "sub_" not in bounded_jump(extra="41b902000000")
    assert "sub_" not in bounded_jump(extra="c7442420 03000000")

    # The cutoff can also be in the caller itself. Check an integer
    # bank and a mixed bank with a fully read, caller-supplied fifth.
    def bounded_local(stack="", extra="", second="ba04000000", last=None):
        test = "0f2ec9" if stack else "85d2"
        write = "448901" if stack else "8911"
        early = bytes.fromhex("31c0") + end
        helper = bytes.fromhex(write + " ff1500010000") + end
        code = front + bytes.fromhex(stack + test + "75") + bytes([len(early)]) + early
        code += bytes.fromhex("4585c0 74") + bytes([len(helper)]) + helper
        code += bytes.fromhex(last) if last else b"\x90" * 2100 + bytes.fromhex("31c0") + end
        return paired_callers(b"\xc3", code, ("01000000", "01040100 04420000"), extra, second)

    assert "sub_1010(rbx,edx=4,3)" in bounded_local()
    assert "sub_" not in bounded_local(last="ff e0")
    assert "sub_" not in bounded_local(last="0f")
    read = "8b442450 4401c8 "
    setup = "41b902000000 c7442420 07000000"
    assert "xmm1.f32,3,2,mem32[rsp+32]=7)" in bounded_local(read, setup, "f30f100f")
    assert "sub_" not in bounded_local(read, setup, "f20f100f")
    assert "sub_" not in bounded_local(read, "41b902000000", "f30f100f")
    assert "sub_" not in bounded_local("8b442454 4401c8 ", setup.replace("c744", "48c744"), "f30f100f")


def check_scalar_trials(exe, path):
    regs = "4889d9 ba04000000 41b803000000 41b902000000"
    fifth = "c7442420 07000000 "
    sixth = "c7442428 09000000 "
    leaf = "8b442428 0301 03c2 4401c0 4401c8 "
    tail = "85d2 7406 ff2500010000 c3"

    # Each caller has its own PE range. A different encounter order
    # must not change a callee trial or the evidence for this site.
    def views(code, setups, focus=False, name=None, *, framed=False, after=""):
        parts = [bytes.fromhex(code)]
        sites = []
        for setup in setups:
            ip = 0x1000 + sum((len(b) + 15) // 16 * 16 for b in parts)
            caller = bytes.fromhex("4883ec48 " + setup)
            sites.append(ip + len(caller))
            caller += direct(0xe8, sites[-1], 0x1000)
            parts.append(caller + bytes.fromhex(after + " 4883c448 c3"))
        data, entries = program(parts)
        struct.pack_into("<I", data, 0x98 + 16, entries[1])
        if framed:
            append_unwind(data, ["01000000"] + ["01040100 04820000"] * len(setups))
        if name:
            append_unwind(data, ("01000000",))
            symbols = coff([(name, 0)])
            start, count = struct.unpack_from("<II", symbols, 0x8c)
            struct.pack_into("<II", data, 0x8c, len(data), count)
            data += symbols[start:]
        path.write_bytes(data)
        commands = [f"explain {entry:x} 128" for entry in entries[1:]]
        if focus:
            commands = [f"explain call:rva:{site:x} 1" for site in sites]
        results = [text(r) for r in run(exe, path, commands, mode="--session-compact")]
        if len(commands) > 1:
            cold = run(exe, path, commands[::-1], mode="--session-compact")
            assert results == [text(r) for r in reversed(cold)]
        return results

    # The last physical store can survive the elimination of a
    # callee load. Both the frame and two independent preparations
    # must agree. No group can turn a caller's own spill into an input.
    six = sixth + fifth + regs
    five = fifth + regs
    open_four = leaf.replace("8b442428", "31c0") + tail
    for focus in (False, True):
        rows = views(leaf + "c3", [six] * 2, focus=focus, framed=True)
        assert all("sub_1000(" in row for row in rows), rows
        if focus:
            assert all(row.count("mem32[rsp+40]=9") == 1 and
                       "mem32[rsp+32]=7,mem32[rsp+40]=9)" in row for row in rows), rows
        rows = views(open_four, [five] * 2, focus=focus, framed=True)
        assert all("sub_1000(" in row for row in rows), rows
    for setups, after in (
        ([six], ""),
        ([six, six, five], ""),
        ([six, "88442428 " + five], ""),
        (["488d442428 " + six] * 2, ""),
        ([six, six], "90" * 11 + " 837c242800"),
        ([six, six], "85c0 7405 03442428 90"),
        ([six, six], "488b442424"),
    ):
        rows = views(leaf + "c3", setups, focus=True, framed=True, after=after)
        # A shorter caller may independently supply the five reads.
        # It must never be used to certify the longer physical setup.
        assert "sub_1000(" not in rows[0], rows
        assert not any("sub_1000(" in row and "rsp+40" in row for row in rows), rows
    rows = views(leaf + "c3", [six] * 2, focus=True)
    assert not any("sub_1000(" in row for row in rows), rows

    # A partial path with a real return and independent callers. The
    # low double in XMM1 is consumed directly on the known path.
    callee = "f20f2cc1 0301 4401c0 85c0 7401 c3 cc"
    group = "4889d9 41b803000000 "
    double = group + "f20f100f "
    copy = group + "660f28ce "
    single = group + "f30f100f "
    for focus in (False, True):
        rows = views(callee, [double, copy, single], focus=focus)
        assert all("sub_1000(" in row for row in rows[:2]) and "sub_1000(" not in rows[2], rows
        for configs in ([double], [copy], [double, single], [double, copy, fifth + double],
                        [double, copy, double + " 41b904000000"],
                        [double, copy, double + " f30f101b"]):
            rows = views(callee, configs, focus=focus)
            assert not any("sub_1000(" in row for row in rows), rows
        for stop in ("cc", "ffe0"):
            rows = views(callee.replace("c3 cc", stop + " cc"), [double, copy], focus=focus)
            assert not any("sub_1000(" in row for row in rows), rows

    # The declaration agrees with the bounded prefix. It cannot
    # introduce a trailing position or choose a different precision.
    body = "f30f2cc1 85c9 7503 31c0 c3 "
    long_path = "90" * 2100 + "c3"
    setup = "b906000000 f30f100f"
    for name in ("_Z5blendif", "_ZN4Draw5blendEif"):
        rows = views(body + long_path, [setup] * 2, focus=True, name=name)
        assert all("blend(6,xmm1.f32)" in row for row in rows), rows
    for code, group, name in (
        (body + long_path, [setup], "_Z5blendif"),
        (body + long_path, [setup] * 2, "_Z5blendid"),
        (body + long_path, [setup] * 2, "_Z5blendiff"),
        (body + long_path, [setup.replace("f30f", "f20f")] * 2, "_Z5blendif"),
        (body + "0f", [setup] * 2, "_Z5blendif"),
        (body + "ffe0", [setup] * 2, "_Z5blendif"),
        (body.replace("7503 31c0", "7504 4889c8") + long_path, [setup] * 2, "_Z5blendif"),
    ):
        rows = views(code, group, focus=True, name=name)
        assert not any("blend(" in row for row in rows), rows

    # A fifth input fixes the first four physical positions even if
    # optimization removes an interior load. A wrapper can also pass
    # the entire bank on unchanged, with no register reads of its own.
    # The current call and another body must supply every gap.
    unread = "8b442428 0301 4401c0 4401c8 c3"
    wrapper = "4883ec38 8b442460 89442420 ff1500010000 4883c438 c3"
    two_gaps = "8b442428 0301 4401c8 c3"
    mixed = "8b442428 0301 4401c8 f30f2cca 01c8 c3"
    for body, setup in ((unread, regs), (wrapper, regs), (two_gaps, regs),
                        (mixed, regs.replace("41b803000000", "f30f1017"))):
        complete = fifth + setup
        for focus in (True, False):
            pair = views(body, [complete, complete], focus=focus)
            assert all("sub_1000(" in row for row in pair), pair
            if body == mixed:
                assert all("xmm2.f32" in row for row in pair), pair
        assert "sub_1000(" not in views(body, [complete])[0]
        for other in (setup, sixth + complete, complete.replace("ba04000000", ""),
                      complete.replace("ba04000000", "66ba0400"),
                      complete.replace("ba04000000", "f30f1007")):
            pair = views(body, [complete, other], focus=True)
            assert not any("sub_1000(" in row for row in pair), (body, other, pair)
        skipped = complete.replace("ba04000000", "85c97405 ba04000000")
        rows = views(body, [complete, complete, skipped], focus=True)
        assert "sub_1000(" in rows[0] and "sub_1000(" not in rows[-1], rows

    # Two independently prepared calls fix the missing ordinal.
    # The third caller can forward its entry register, but not a
    # partially overwritten value or a competing floating argument.
    complete = fifth + regs
    for replacement, ok in (("", True), ("66ba0400", False), ("f30f1007", False),
                            ("ff1500010000", False), ("85c97405 ba04000000", False)):
        third = complete.replace("ba04000000", replacement)
        rows = views(unread, [complete, complete, third], focus=True)
        assert ("sub_1000(rbx,entry.rdx,3,2," in rows[-1]) == ok, rows

    # A local spill beyond the first extra slot may separate the
    # four fresh register writes from the fifth argument. Never use
    # an incomplete bank or an adjacent local as corroboration.
    split = regs + " 4889442438 " + fifth
    pair = views(unread, [fifth + regs, split], focus=True)
    assert all("sub_1000(" in row for row in pair), pair
    for other in (split.replace("4889d9", ""), split.replace("4889442438", "488903"),
                  split.replace("4889442438", "4889442428"), split.replace(fifth, "6689442420"),
                  regs + sixth + "4889442438 " + fifth):
        pair = views(unread, [fifth + regs, other], focus=True)
        assert "sub_1000(" not in pair[0], (other, pair)
    for longer in (fifth + sixth, sixth + fifth):
        rows = views(unread, [fifth + regs, split, regs + "4889442438 " + longer], focus=True)
        assert all("sub_1000(" not in row for row in rows), rows
    spills = regs.replace("41b902000000", "") + "4889442438 " + sixth + fifth
    rows = views(unread, [fifth + regs, split, spills], focus=True)
    assert all("sub_1000(" in row for row in rows[:2]), rows

    # Two callers writing RSP+32 cannot manufacture a fifth input.
    # A home read, a sixth slot, a local spill or an address escape
    # supplies no independent read at that ordinal.
    for load in ("8b442420", "8b442430", "c744242807000000 8b442428", "488d442428 8b00"):
        rows = views(unread.replace("8b442428", load), [fifth + regs] * 2, focus=True)
        assert not any("sub_1000(" in row for row in rows), (load, rows)

    # A later input can also serve as scratch. Taking its address stops
    # the walk. The preceding scalar read, an independent narrow exit and
    # the full setup at both sites are independently necessary.
    def reused_slot(read="03442430 ", write="89442430 ", address=48, early="31c0 c3",
                    setup=fifth + sixth + regs, prefix=leaf, count=2):
        code = bytes.fromhex(prefix + read + "85c0")
        arm = bytes.fromhex(early)
        if arm:
            code += bytes((0x75, len(arm))) + arm
        code += bytes.fromhex(write + f"488d4c24{address:02x} c3")
        return views(code.hex(), [setup] * count, name="sample")[0]

    assert "sample(rcx=rbx,4,3,2,u32(7),u32(9))" in reused_slot()
    row = reused_slot(prefix="f30f2cc1 0301 4401c0 4401c8 03442428 ",
                      setup=fifth + sixth + regs.replace("ba04000000", "f30f100f"))
    assert "sample(rcx,xmm1.f32,3,2,u32(7),u32(9))" in row, row
    for changes in (dict(count=1), dict(early=""), dict(early="4889c8 c3"),
                    dict(read=""), dict(read="0fb6442431 "), dict(address=49), dict(address=56),
                    dict(write=""), dict(write="88442431 "), dict(write="48894c2430 "),
                    dict(write="89442428 "), dict(write="89442428 ", address=40),
                    dict(prefix=leaf.replace("4401c8", "")), dict(setup=fifth + regs),
                    dict(setup=fifth + sixth + "c7442430 05000000 " + regs)):
        assert "sample(" not in reused_slot(**changes), changes

    # RCX is saved in RBX and explicitly restored after its original
    # register was clobbered. The selected caller still needs a fresh
    # definition. Conditional copies and later writes do not qualify.
    restore = "53 4883ec20 4889cb "
    invoke = "ff1500010000 4883c420 5bc3"
    for reads, setup in (("8b442450 03c2 4401c0 4401c8 ", fifth + regs),
                         ("f30f2cc1 4401c0 4401c8 ", regs.replace("ba04000000", "f30f100f"))):
        for operations, valid in (("31c9 4889d9", True), ("31c9 89d9", True),
                                  ("ff1500020000 4889d9", True), ("4889d9", False),
                                  ("31c9 4889d9 b100", False), ("31c9 4889d9 480f44ca", False),
                                  ("31c9 480f44da 4889d9", False), ("31c9 4889d9 4889f1", False)):
            code = restore + reads + operations + invoke
            row, = views(code, [setup], focus=True)
            assert ("sub_1000(" in row) == valid, (operations, row)
        code = restore + reads + "31c9 4889d9 " + invoke
        row, = views(code, [setup.replace("4889d9", "")])
        assert "sub_1000(" not in row, row

    # The original home is now at RSP+48. The complete entry bytes
    # must survive until the reload and the home must remain private.
    home = "48894c2408 4883ec28 8b442450 03c2 4401c0 4401c8 "
    into_call = "ff1500010000 4883c428 c3"
    for operations, valid in (("31c9 488b4c2430", True), ("31c9 8b4c2430", True),
                              ("488b4c2430", False), ("31c9 668b4c2430", False),
                              ("31c9 884c2430 488b4c2430", False),
                              ("488d4c2430 ff1500020000 488b4c2430", False),
                              ("31c9 488b4c2430 b100", False)):
        code = home + operations + into_call
        row, = views(code, [fifth + regs], focus=True)
        assert ("sub_1000(" in row) == valid, (operations, row)
    code = home + "31c9 488b4c2430 " + into_call
    assert "sub_1000(" not in views(code, [fifth + regs.replace("4889d9", "")])[0]

    # R11 can hold the copy locally. A clobber of even one byte,
    # or an opaque call while it is live, invalidates the restore.
    scratch = "4883ec28 4989cb 8b442450 03c2 4401c0 4401c8 31c9 "
    for change in ("", "41b300", "ff1500020000"):
        row, = views(scratch + change + "4c89d9 " + into_call, [fifth + regs], focus=True)
        assert ("sub_1000(" in row) == (not change), (change, row)

    # A helper after a store through RCX could echo a hidden result
    # address. A separate return of a literal cannot do so. Keep the
    # proof local to that path, even through nonvolatile register copies.
    def literal_return(value, other="8901 ff1500010000", stack=True):
        arm = bytes.fromhex(other)
        value = bytes.fromhex(value)
        branch = bytes([0x74, len(arm) + 2]) + arm + bytes([0xeb, len(value)]) + value
        load = "8b442450 03c2" if stack else "89d0"
        code = f"53 4883ec20 {load} 4401c0 4401c8 85d2 " + branch.hex() + "4883c420 5bc3"
        return views(code, [fifth + regs if stack else regs], focus=True)[0]

    literal = "48c7c0fbffffff "
    assert "sub_1000(" in literal_return(literal)
    assert "sub_1000(rbx,edx=4,3,2)" in literal_return(literal, stack=False)
    saved = "48bb0000000000000300 "
    restore = "ff1500020000 4889d8"
    assert "sub_1000(" in literal_return(saved + "31c9 31d2 4531c0 4531c9 " + restore)
    assert "sub_1000(" not in literal_return(saved + restore)
    assert "sub_1000(" not in literal_return("8901 " + literal)
    for change in ("b001", "480f44c2", "4889c8", "ff1500020000"):
        assert "sub_1000(" not in literal_return(literal + change), change
    assert "sub_1000(" not in literal_return(literal, "8901 4889c8")
    assert "sub_1000(" not in literal_return(literal, "8901 89442450 4c8d442418 ff1500020000")

    # EDX is read directly. The full RDX value also moves to R9
    # before a helper gets a frame address. Its later 64-bit home
    # reload cannot prove either an extra input or a wider type.
    home_read = ("4889542410 8b01 03c2 4401c0 4883ec28 4989d1 "
                 "31d2 488d4c2420 ff1500010000 488b542438 4883c428 c3")
    three = "4889d9 4889f2 41b803000000 "
    rows = views(home_read, [three] * 2, focus=True)
    assert all("sub_1000(rbx,rdx=rsi,3)" in row for row in rows), rows
    for body in (home_read.replace("03c2", ""), home_read.replace("4989d1", "4189d1"),
                 home_read.replace("4989d1", "4989d1 41b101"),
                 home_read.replace("4989d1", "4989d1 4d0f44c8")):
        rows = views(body, [three] * 2, focus=True)
        assert not any("sub_1000(" in row for row in rows), (body, rows)
    for group in ([three], [three, three + "41b901000000"],
                  [three, three.replace("4889f2", "6689f2")],
                  [three, three.replace("4889f2", "f30f1007")], [three, three, fifth + three]):
        rows = views(home_read, group, focus=True)
        assert not any("sub_1000(" in row for row in rows), rows

    # An aligned scratch pointer can occupy the same offset as a
    # register home. The actual input is read independently by the
    # target. No read, a partial store or an overlapping address fails.
    local = "4883ec28 488d4c2448 ff1500010000 4883c428 c3"
    calc = "f30f2cc3 0301 03c2 4401c0 03442428 "
    setup = fifth + "4889d9 ba04000000 41b803000000 f30f101f "
    for init, valid in (("", True), ("c7442420 07000000 ", True),
                        ("48c7442420 07000000 ", True), ("c6442420 07 ", False)):
        for reads, args in ((leaf, fifth + regs), (calc, setup)):
            row, = views(init + reads + local, [args])
            assert ("sub_1000(" in row) == valid, (init, row)
    for body in (leaf.replace("4401c8", "") + local, leaf + local.replace("2448", "2449"),
                 leaf + local.replace("2448", "2450")):
        row, = views(body, [fifth + regs])
        assert "sub_1000(" not in row, (body, row)

    # RDX is consumed independently of its saved qword. Its home is
    # later reused for a dword result, leaving stale/exposed high bytes.
    bank = "4889d9 4889f2 f20f1017 41b902000000"

    def low_scratch(use="4885d2", write="89442438", load="8b442438", group=bank, count=2):
        body = "4889542410 " + use + " 8b01 f20f2cc2 4401c8 85c0 7503 31c0 c3 "
        body += "4883ec28 31c0 4c8d4c2438 " + write + " ff1500010000 " + load + " 4883c428 c3"
        return views(body, [group] * count, name="sample")[0]

    assert "sample(rcx,rdx,xmm2.f64,2)" in low_scratch()
    for write in ("88442438", "6689442438", "89442439", "89442438 88442439", "89442438 89442436"):
        assert "sample(" not in low_scratch(write=write), write
    for changes in (dict(use=""), dict(use="85d2"), dict(load="488b442438"), dict(count=1),
                    dict(group=bank.replace("f20f", "f30f"))):
        assert "sample(" not in low_scratch(**changes), changes

    # CMOV can select either scalar temporary. A load wider than either
    # initialisation, an alias or an escaping result must stay unresolved.
    def selected(first="89442430", other="89442440", load="f30f1000", post="31c0"):
        body = "4883ec28 f30f2cc1 0301 " + first + " " + other
        body += " 83f801 488d442430 488d4c2440 480f42c1 " + load + " " + post + " 4883c428 c3"
        return views(body, ["4889d9 f30f100f"])[0]

    assert "sub_1000(rcx,xmm1.f32)" in selected()
    assert "sub_1000(rcx,xmm1.f32)" in selected("4889442430", "4889442440", "f20f1000")
    for changes in (dict(first=""), dict(other=""), dict(other="88442440"), dict(other="89442441"),
                    dict(first="48894c2430"), dict(other="48894c2440"), dict(post=""),
                    dict(first="4889442430", load="f20f1000"), dict(other="4889442440", load="f20f1000")):
        assert "sub_1000(" not in selected(**changes), changes

    # An earlier dword output in RDX's home can be overwritten by the
    # saved XMM2 value. Neither that address nor the store proves RDX.
    for read, init, valid in (("85d2", "89442438", True), ("", "89442438", False),
                              ("85d2", "88442438", False), ("85d2", "", False)):
        body = "4883ec28 8b01 " + read + " 0f28f2 " + init + " 4c8d4c2438 ff1500010000 "
        body += "f30f11742438 89442440 83f801 488d442438 488d4c2440 480f42c1 f30f1000 31c0 4883c428 c3"
        row, = views(body, ["4889d9 ba04000000 f30f1017"])
        assert ("sub_1000(rcx,4,xmm2.f32)" in row) == valid, row

    # XMM1 is scratch for an XMM3 computation when EDX is independently
    # prepared and consumed at the same ordinal, even with a fifth slot.
    mixed = fifth + "f30f100b f30f101f f30f58d9 4889d9 ba04000000 41b803000000 "
    for focus in (False, True):
        row, = views(calc + local, [mixed], focus=focus)
        assert "sub_1000(" in row and "xmm3.f32" in row, row
        for bad in (mixed.replace("f30f58d9", ""), mixed.replace("ba04000000", ""),
                    mixed + "41b904000000", mixed + "01fa", mixed + "b215",
                    mixed.replace("f30f58d9", "f30f58d9 f30f100b")):
            row, = views(calc + local, [bad], focus=focus)
            assert "sub_1000(" not in row, row

    # A known stack position at a partially analysed target still needs
    # a reaching store on every path and evidence from independent bodies.
    assert "sub_1000(" not in views(leaf + tail, [fifth + regs])[0]
    a, b, skipped = views(leaf + tail, [fifth + regs] * 2 + ["85d2 7408 " + fifth + regs])
    assert "sub_1000(rbx,edx=4,3,2,mem32[rsp+32]=7)" in a and a == b, (a, b)
    assert "sub_1000(" not in skipped, skipped
    longer = views(leaf + tail, [fifth + regs] * 2 + [fifth + sixth + regs])
    assert all("sub_1000(" not in x for x in longer), longer

    # One path returns without calling. The only predecessor that
    # reaches the call contains the complete stack write. An entry
    # that skips that write or a stack change cannot corroborate it.
    plain = fifth + regs
    conditional = "85db 74" + f"{len(bytes.fromhex(regs)) + 5:02x} "
    for selected in (False, True):
        branch = fifth + conditional + regs
        both = views(leaf + tail, [plain, branch], focus=selected)
        assert all("sub_1000(" in row for row in both), both
        # A store before the branch can belong to the other arm.
        # Do not extend a complete fallthrough group past that branch.
        guard = "85db 74" + f"{len(bytes.fromhex(plain)) + 5:02x} "
        saved = "4889442428 " + guard + plain
        left, right = views(leaf + tail, [plain, saved], focus=selected)
        assert "sub_1000(" in left, (left, right)
        for other in ("85db 7408 " + branch, fifth + "4883ec10 4883c410 " + conditional + regs,
                      sixth + branch, "85db 740c " + branch):
            first, second = views(leaf + tail, [plain, other], focus=selected)
            assert "sub_1000(" not in first, (other, first, second)

    # Equivalent predecessor states in a row of diamonds must not
    # repeatedly spend the entire scan. Two arms that differ in a
    # competing stack store or a pending source are still distinct.
    diamond = "85db 7401 90 "
    # A conditional between a stack store and the four local register
    # definitions splits the group seen by a linear peer scan. Its two
    # predecessors may corroborate one separate closed caller.
    straight = fifth + regs
    split_site = fifth + diamond + regs
    for selected in (True, False):
        x, y = views(leaf + tail, [straight, split_site], focus=selected)
        assert "sub_1000(" in y, (x, y)
        for bad in (sixth + split_site, "85d2 7408 " + split_site,
                    fifth + diamond + "c6442420 01 " + regs,
                    fifth + diamond + regs[:7],
                    fifth + diamond + "f30f101b " + regs):
            negative = views(leaf + tail, [straight, bad], focus=selected)
            assert not any("sub_1000(" in row for row in negative), (bad, negative)
        start = 0x1000 + (len(bytes.fromhex(leaf + tail)) + 15) // 16 * 16
        first = direct(0xe8, start + 4 + len(bytes.fromhex(straight)), 0x1000)
        same = straight + first.hex() + split_site
        one = views(leaf + tail, [same], focus=selected)
        assert "sub_1000(" not in one[0], one

    # Two fresh assignments plus the verified stack group give the same
    # independent evidence when a branch separates the preparations.
    # Missing reads still need a full setter of their own at this site.
    pair = "4889d9 ba04000000 "
    for selected in (True, False):
        base = [fifth + regs, fifth + diamond + pair]
        x, y = views(leaf + tail, base, focus=selected)
        assert "sub_1000(" in y, (x, y)
        for overwrite in ("b201", "0f44d3", "66badc00", "88f2"):
            _, bad = views(leaf + tail, [base[0], base[1] + overwrite], focus=selected)
            assert "sub_1000(" not in bad, (overwrite, bad)
        hole = "8b442428 0301 03c2 4401c0 " + tail
        for last, valid in (("41b903000000", True), ("", False), ("41b103", False),
                            ("41b903000000 450f44c8", False)):
            _, row = views(hole, [base[0], base[1] + last], focus=selected)
            assert ("sub_1000(" in row) == valid, (last, row)

    joined = views(leaf + "c3", [diamond * 5 + fifth + regs])[0]
    assert "sub_1000(" in joined and "mem32[rsp+32]=7" in joined, joined
    extra = "85db 7408 " + sixth
    conflict = views(leaf + "c3", [extra + diamond * 2 + fifth + regs])[0]
    assert "sub_1000(" not in conflict, conflict
    split = "85db 7407 b807000000 eb05 b809000000 "
    row = views(leaf + "c3", [split + diamond + "89442420 " + regs])[0]
    assert "sub_1000(rbx,edx=4,3,2,mem32[rsp+32]=eax)" in row, row

    # A store hoisted past the usual lookback counts. An overlapping
    # replacement between the setter and call cancels the older value.
    hoisted = fifth + "90 " * 19
    whole, partial = views(leaf + "c3", [hoisted + regs, hoisted + "c6442420 01 " + regs])
    assert "sub_1000(rbx,edx=4,3,2,u32(7))" in whole, whole
    assert "sub_1000(" not in partial, partial

    # RSP and RBP can address different parts of the same allocation.
    # Do not confuse a private spill with the nearest write of slot 5.
    base = "488d6c2440 " + fifth
    ok, clash, changed = views(leaf + "c3", [base + m + regs for m in (
        "48895df8 ", "c645e101 ", "48895df8 4889dd ")])
    assert "sub_1000(" in ok and "sub_1000(" not in clash + changed, (ok, clash, changed)

    # Even after all required positions are accounted for, a sixth
    # argument in the same frame invalidates the five-slot layout.
    rbp = "488d6c2440 "
    for extra in ("c745e8 09000000 ", sixth):
        # The two paths appear identical at the branch except for
        # whether the backward check has crossed a definition of RBP.
        fork = "85db 7405 4889ed eb02 90 90 "
        rows = views(leaf + "c3", [rbp + extra + fifth + regs, rbp + fifth + extra + regs,
                                   rbp + extra + fork + fifth + regs])
        assert all("sub_1000(" not in row for row in rows), rows

    # RCX points at a local object immediately above the fifth slot.
    # Its address and its initialization can use different frame bases.
    for take in ("488d4de8 ", "488d4c2428 "):
        rows = views(leaf + "c3", [rbp + store + fifth + take + regs[7:]
                                   for store in ("c745e8 09000000 ", sixth)])
        assert all("sub_1000(" in row for row in rows), rows

    # Two adjacent slots are copied by one MOVUPS. A store extending
    # past the consumed positions, misalignment, a lane mask or a partial
    # overwrite cannot establish a complete group.
    packed = "0f11442420 "
    pair = "8b442428 03442430 0301 03c2 4401c0 4401c8 "
    for count, copy in ((2, packed), (2, "c5f811442420 "), (4, "c5fc11442420 ")):
        consumer = pair + ("03442438 03442440 " if count == 4 else "") + "c3"
        out = views(consumer, [copy + regs])[0]
        assert "sub_1000(" in out and all(f"mem32[rsp+{32+8*i}]" in out for i in range(count)), out
    for setup in ("0f11442424 ", "c5fc11442420 ", packed + "c644242903 ", "85c0 7405 " + packed,
                  "62f17c0911442420 "):
        bad = views(pair + "c3", [setup + regs])[0]
        assert "sub_1000(" not in bad, bad
    # Differing origins across paths keep the location and drop
    # the literal from the other path.
    alt = "85db 7407 " + packed + "eb10 " + fifth + sixth
    out = views(pair + "c3", [alt + regs])[0]
    assert "sub_1000(" in out and "mem32[rsp+32],mem32[rsp+40]" in out, out
    assert all("sub_1000(" in t for t in views(pair + tail, [packed + regs] * 2))

    # An independent mixed preparation can include scratch arithmetic
    # and a disjoint spill. Require all four setters across that work.
    mixed = "f30f2cc1 0301 4401c0 4401c8 03442428 85c0 7406 ff2500010000 c3"
    group = "4889d9 f30f100f 41b803000000 41b902000000 "
    for between, valid in (("c1e002 4898 4889442438 ", True), ("c5f877 ", True),
                           ("48898424a0000000 ", True), ("4889442428 ", False),
                           ("ff1500010000 ", False), ("48ffc1 ", False)):
        row = views(mixed, [group + fifth, group + between + fifth])[0]
        assert ("sub_1000(" in row) == valid, (between, row)
    for incomplete in (group.replace("41b902000000", ""), group.replace("f30f", "f20f")):
        row = views(mixed, [group + fifth, incomplete + "4898 " + fifth])[0]
        assert "sub_1000(" not in row, row

    # An unobserved first slot requires a full-width pointer setup at
    # the interrupted peer. The low dword may belong to an aggregate.
    split = "f20f2cc1 f30f2cc2 4401c8 03442428 85c0 7406 ff2500010000 c3"
    group = " f20f100f f30f1017 41b902000000 "
    for first in ("4889d9", "89d9", "b903000000"):
        row = views(split, ["4889d9" + group + fifth, first + group + "4898 " + fifth])[0]
        assert ("sub_1000(" in row) == (first == "4889d9"), (first, row)

    # The helper consumes only a byte. A focused query needs the entire
    # store even with no incoming-register or frame-address decoration.
    narrow = "0fb6442428 0301 03c2 4401c0 4401c8 " + tail
    literal = "c7442420 01010000 "
    setups = [literal + regs, literal + "90 " + regs, "b801010000 89442420 90 " + regs]
    full = views(narrow, setups)
    assert all("u8(1)" in x for x in full), full
    selected = views(narrow, setups, focus=True)
    assert all(x.count("mem32[rsp+32]=257") == 1 and "u8(1)" not in x for x in selected), selected

    # The same rule holds for fully analysed targets and later slots.
    # An agreement on the low byte cannot establish the high bytes.
    closed = "0fb6442430 03442428 0301 03c2 4401c0 4401c8 c3"
    wide = "c7442428 01010000 "
    both = "85d2 740a " + wide + "eb08 "
    configs = [fifth + setup + "90 " + regs for setup in
               (wide, both + wide, both + "c7442428 01020000 ", both + "c7442428 02010000 ")]
    before = views(closed, configs)
    selected = views(closed, configs, focus=True)
    assert all("u8(1)" in x for x in before[:3]), before
    assert all("mem32[rsp+40]=257" in x for x in selected[:2]), selected
    assert "u8(1)" in selected[2] and "257" not in selected[2] and "513" not in selected[2], selected
    # Both paths store 32 bits but disagree on the low byte. Keep the
    # read width in the body and the submitted width at the exact call.
    assert "mem8[rsp+40])" in before[3], before
    assert "mem32[rsp+40])" in selected[3] and "mem32[rsp+40]=" not in selected[3], selected

    # The fourth register reaches a transfer but has no local use.
    # Different register classes or short writes cannot fill the gap.
    gap = "8b442428 0301 03c2 4401c0 " + tail
    prefix = "4889d9 ba04000000 41b803000000 "
    # The R9 home is exposed to an opaque helper. Its contents after
    # the call cannot establish the input. A tentative fourth slot
    # still needs fresh local definitions, an independent caller, and
    # a real read of the fifth slot in the callee.
    def escaped_home(save="44894c2420", local="488d4c2448", load="8b442448", use="8b442428"):
        return save + " " + use + " 0301 03c2 4401c0 4883ec28 " + local + " ff1500010000 " + load + " 4883c428 c3"

    full = fifth + regs
    exposed = escaped_home(use="8b442428 4401c8")
    limited, = views(exposed, [fifth + " 90 "], focus=True)
    assert "call +0x1000 [in rcx,edx,r8d,r9d,mem32[rsp+32]=7]" in limited, limited
    for callee in (escaped_home(), escaped_home(local="488d4c2420")):
        pair = views(callee, [full, full])
        assert all("sub_1000(" in x for x in pair), pair
        for configs in ([full], [full, fifth + prefix], [full, fifth + prefix + "41b102"],
                        [full, fifth + prefix + "f30f101b"], [full, full, sixth + full]):
            bad = views(callee, configs)
            assert all("sub_1000(" not in x for x in bad), bad
    for bad in (escaped_home(save="4889542420"), escaped_home(save="44884c2420"),
                escaped_home(local="488d4c2449"), escaped_home(local="488d4c2450"),
                escaped_home(save="44894c2420 c644242101"),
                escaped_home(use="31c0")):
        rows = views(bad, [full, full])
        assert not any("sub_1000(" in r for r in rows), (bad, rows)

    # An earlier independent use survives a cutoff beyond the replay
    # window. The possibly overwritten home alone proves no fourth input.
    for use, expected in (("8b442428 4401c8", True), ("8b442428", False)):
        code = escaped_home(local="488d4c2420", use=use)[:-2] + "83c007 " * 1450 + "c3"
        rows = views(code, [full, full], focus=True)
        assert all(("sub_1000(" in row) == expected for row in rows), rows
        assert "sub_1000(" not in views(code, [full], focus=True)[0]

    # A local store moves 16 bytes closer to entry SP per iteration.
    # An open upper limit needs corroboration. A known crossing, even
    # with the very same instruction, must invalidate the position.
    start = leaf + "0f57c0 4883ec48 4c8d1424 "
    loop = "4983c210 410f1142f0 4939d2 75f2 "
    end = "4883c448 c3"
    for bound, expected in (("", True), ("488d542440", True), ("488d542450", False),
                            ("4983c240", False)):
        rows = views(start + bound + loop + end, [full, full], focus=True)
        assert all(("sub_1000(" in row) == expected for row in rows), (bound, rows)
    assert "sub_1000(" not in views(start + loop + end, [full], focus=True)[0]
    # The sixth parameter is first read on the third iteration.
    later = ("488d542440 4c8d5c2430 4983c210 410f1142f0 4d39da 7504 03442478 4939d2 75e9 ")
    rows = views(start + later + end, [six, six], focus=True)
    assert all("sub_1000(" in row and "mem32[rsp+40]=9" in row for row in rows), rows
    # Three ordinary paths can also arrive at a store 16 bytes apart.
    join = "4983c220 85d2 740b 4585c0 740a 4983c220 eb04 4983c210 410f1102 "
    rows = views(start + join + end, [full, full], focus=True)
    assert not any("sub_1000(" in row for row in rows), rows

    complete = views(gap, [fifth + regs] * 2)
    assert all("sub_1000(" in x for x in complete), complete
    # Disjoint writes do not disturb an independently established
    # setup. An adjacent extra slot still vetoes the shorter layout,
    # even when written before that spill.
    for local in ("8944243c ", "c644243201 ", "0f11442430 "):
        pair = views(gap, [fifth + regs, local + fifth + regs])
        assert "sub_1000(" in pair[0], (local, pair)
        longer = views(gap, [fifth + regs] * 2 + [sixth + local + fifth + regs])
        assert "sub_1000(" not in longer[0], (local, longer)

    # A local buffer passed via RCX cannot corroborate or veto a stack
    # group. A separate sixth scalar is a conflict. A whole block copy
    # beyond any consumed positions is not evidence of extra arguments.
    for store in ("c5f97e442428", "89442428", "0f11442428"):
        for offset, valid in ((40, True), (41, True), (56, store == "0f11442428")):
            local = fifth + store + f" 488d4c24{offset:02x} " + regs[7:]
            row = views(gap, [fifth + regs, fifth + regs, local])[0]
            assert ("sub_1000(" in row) == valid, (store, offset, row)
    for extra in ("89442430", "0f11442430"):
        front = fifth + sixth + extra + " 488d4c2430 " + regs[7:]
        row = views(gap, [fifth + regs, fifth + regs, front])[0]
        assert "sub_1000(" not in row, row
    for setup in (fifth + prefix, fifth + prefix + "41b103", fifth + prefix + "f30f101b",
                  "c6442420 01 " + regs):
        bad = views(gap, [fifth + regs, setup])
        assert all("sub_1000(" not in x for x in bad), bad

    # A CMOV can delimit a group without invalidating the registers
    # after it. It cannot fill a hole in the target's observed bank.
    conditional = "4c0f44c0 " + fifth + "4889d9 ba04000000 41b902000000"
    first, _ = views(gap, [fifth + regs, conditional])
    assert "sub_1000(" in first, first
    for operation in ("4c0f44c8 ", "4901c1 "):
        bad = views(gap, [fifth + regs, operation + fifth + prefix])
        assert all("sub_1000(" not in x for x in bad), bad

    # Conflicting peers cannot confirm a fully read register bank
    # either. A different scalar precision is also a conflict.
    vector = "8b442428 0301 03c2 4401c0 f30f2ccb 03c1 " + tail
    fp = fifth + prefix + "f30f101b"
    # Temporary registers used to supply a stack slot can share an
    # ordinal with a real argument in the opposite register bank.
    vector_store = "f30f101b f30f115c2420 " + regs
    register_store = "41b90b000000 44894c2420 " + prefix + "f30f101b"
    for consumer, good, other, extra in (
            (leaf + tail, fifth + regs, vector_store, " f30f101b"),
            (vector, fp, register_store, " 41b904000000")):
        valid = views(consumer, [good, other])
        assert all("sub_1000(" in x for x in valid), valid
        invalid = views(consumer, [good, other + extra])
        assert all("sub_1000(" not in x for x in invalid), invalid

    for consumer, good, other in (
            (leaf + tail, fifth + regs, fp),
            (leaf + tail, fifth + regs, fifth + prefix + "41b107"),
            (leaf + tail, fifth + regs, fifth + regs + " f30f101b"),
            (vector, fp, fifth + regs),
            (vector, fp, fifth + prefix + "f20f101b")):
        bad = views(consumer, [good, other])
        assert all("sub_1000(" not in x for x in bad), bad
        a, b, wrong = views(consumer, [good, good, other])
        assert "sub_1000(" in a and a == b and "sub_1000(" not in wrong, (a, b, wrong)

    mixed = "53 4883ec20 89cb f30f2cc1 85c0 7406 ff1500020000 01d8 4883c420 5b c3"
    bitcast = "660f7ec8 03c1 c3"
    for code in (mixed, bitcast):
        ok, wrong, duplicate = views(code, ["f30f100b b906000000", "f20f100b b906000000",
                                             "f30f100b ba03000000 b906000000"])
        assert "sub_1000(6,xmm1.f32)" in ok, ok
        assert "sub_1000(" not in wrong + duplicate, (wrong, duplicate)
    assert "sub_1000(" not in views(bitcast, ["0f28ce b906000000"])[0]
    for consumer, moves, scalar, bits in (
            (bitcast, ("660f6ec8", "660f6e0b", "c5f96ec8"), "f30f100b", 32),
            ("66480f7ec8 4803c1 c3", ("66480f6ec8", "f30f7e0b", "c4e1f96ec8"), "f20f100b", 64)):
        *raw, typed = views(consumer, [move + " b906000000" for move in (*moves, scalar)])
        assert all("sub_1000(" not in v for v in raw), raw
        assert f"xmm1.f{bits}" in typed and "sub_1000(" in typed, typed
        # Two distinct, full-width scalar setups independently establish
        # the class. A raw move must still define the right number of bits.
        setup = scalar + " b906000000"
        copy = moves[1] + " b906000000"
        other = ("f30f7e0b" if bits == 32 else "660f6e0b") + " b906000000"
        first, _, _, mismatch = views(consumer, [copy, setup, setup, other])
        assert f"xmm1.f{bits}" in first and "sub_1000(" in first, first
        assert "sub_1000(" not in mismatch, mismatch
        first, _, _ = views(consumer, [copy, setup, setup + " ba03000000"])
        assert "sub_1000(" not in first, first
    # A scratch source consumed by a scalar conversion does not
    # conflict with a separate integer at the same argument ordinal.
    via = "f20f1003 0f57c9 f20f5ac8 b906000000"
    raw = "660f6e0b b906000000"
    for op, valid in ((via, True), (via.replace("5ac8", "5aca"), False)):
        first, _, _ = views(bitcast, [raw, "f30f100b b906000000", op])
        assert ("sub_1000(6,xmm1.f32)" in first) == valid, first
    # A scalar use in the target still determines the precision.
    typed = views("f30f2cc1 03c1 c3", ["660f6ec8 b906000000"])[0]
    assert "sub_1000(6,xmm1.f32)" in typed, typed

    # The local low dword is a complete definition. A low word is not.
    pair = "8b01 03c2 " + tail
    two = "4889d9 ba04000000"
    # A SETcc followed by MOV EAX,EDI can leave the upper three bytes
    # of a saved register in the return value. Only an independent
    # narrow return and matching callers can support the input trial.
    def residual_exit(last="400f94c7 89f8", early="31c0", setup=two, reads="", count=2):
        branch = bytes.fromhex(early + " 5f c3") if early else b""
        code = bytes.fromhex("57 8b01 85d2 " + reads)
        if branch:
            code += bytes((0x75, len(branch))) + branch
        code += bytes.fromhex(last + " 5f c3")
        return views(code.hex(), [setup] * count, name="sample")[0]

    assert "sample(rbx,edx=4)" in residual_exit()
    assert "sample(rbx,edx=4)" in residual_exit("6689d7 89f8")
    for last in ("89f8", "400f94c7 4889f8", "400f94c7 8939 89f8", "410f94c0 4489c0"):
        assert "sample(" not in residual_exit(last), last
    for early in ("", "4889c8", "8911 4889c8"):
        assert "sample(" not in residual_exit(early=early), early
    assert "sample(" not in residual_exit(count=1)
    assert "sample(" not in residual_exit(setup=two + " 41b803000000")
    full = "4401c8 4401c0 03442430"
    assert "sample(rbx,edx=4,3,2,mem32[rsp+32]=7)" in residual_exit(setup=fifth + regs, reads=full)
    for read in ("4401c8 03442430", "4401c8 4401c0 0fb6442431"):
        assert "sample(" not in residual_exit(setup=fifth + regs, reads=read), read

    assert "sub_1000(" not in views(pair, [two])[0]
    a, b, zero, partial = views(pair, [two, two, "4889d9 31d2", "4889d9 66ba0500"])
    assert "sub_1000(rbx,edx=4)" in a and a == b and "sub_1000(rbx,edx=0)" in zero
    assert "sub_1000(" not in partial, partial
    for conflict in (fifth + two, two + " 41b803000000"):
        bad = views(pair, [two, two, conflict])
        assert all("sub_1000(" not in x for x in bad), bad
    # A retry that finds an extra input or invalid decode must discard
    # its earlier register-only trial even if two callers agree.
    for suffix in ("03442428 c3", "0f"):
        bad = views("8b01 03c2 " + "90 " * 790 + suffix, [two, two])
        assert all("sub_1000(" not in x for x in bad), bad


def check_stack_arguments(exe, path):
    prefix = "03 01 03 c2 44 01 c0 44 01 c8"
    fifth = "c7 44 24 20 07000000 "
    sixth = "c7 44 24 28 09000000 "
    setup = "48 89 d9 ba 04000000 41 b8 03000000 41 b9 02000000"

    def inspect(load="8b 44 24 28", stores=fifth, tail=prefix):
        leaf = bytes.fromhex(f"{load} {tail} c3")
        entry = 0x1000 + (len(leaf) + 15) // 16 * 16
        return pe_call(exe, path, [leaf], stores + setup, slots=(0x1000, entry), frame=0x48)

    # The fifth value can point to the next local instead of being
    # followed by a sixth argument. Check the reaching LEA with width,
    # address and intervening writes intact.
    address = "488d442428 "
    pointer = "4889442420 "
    wide = "488b442428"
    for group in (sixth + address + pointer, address + pointer + sixth,
                  sixth + address + pointer + "31c0 "):
        row = inspect(wide, group)
        assert "sub_1000(" in row, row
    for group in (address + "4889d8 " + pointer, "488d442429 " + pointer, address + "480f38f1442420 ",
                  address + "85db 7403 4889d8 " + pointer):
        row = inspect(wide, sixth + group)
        assert "sub_1000(" not in row, row
    assert "sub_1000(" not in inspect(stores=sixth + address + "89442420 ")

    def choices(n, conflict=False):
        # Each branch reaches the same complete local setup. A sixth
        # argument in a late predecessor must still veto that group.
        blocks = []
        for i in range(n):
            block = ("c744242809000000 " if conflict and i==n-2 else "") + "85c0 7400 "
            blocks.append(bytearray.fromhex(block))
        for i, block in enumerate(blocks):
            block[-1] = sum(len(rest) for rest in blocks[i+1:]) + 1
        return b"".join(blocks).hex() + " 90 89742420 "
    row = inspect(stores=choices(12))
    assert "sub_1000(" in row, row
    for stores in (choices(12, True), choices(12).replace("89742420", "85f6 7404 89742420")):
        row = inspect(stores=stores)
        assert "sub_1000(" not in row, row

    simple = inspect()
    assert "sub_1000(rbx,edx=4,3,2,mem32[rsp+32]=7)" in simple and simple.count("rsp+32")==1, simple
    # Exact scalar memory reads, including instructions with implicit
    # dividend registers. No variable-length bit string operation.
    for load in ("0fbd442428", "0fbc442428", "f30fb8442428", "8bc2 31d2 f7742428",
                 "8bc2 99 f77c2428", "660f6e442428 660f7ec0"):
        row = inspect(load)
        assert "sub_1000(" in row, (load, row)

    # An incoming vector is a pair of physical slots only if all
    # lanes survive to an entire copy and the caller sets both.
    block = "4883ec38 0f10442460 "
    dest = "0f11442420 4883c438 31c0 "
    both = "48895c2420 4889742428 "
    row = inspect(block + dest, both)
    assert "sub_1000(" in row, row
    for gap in ("0f57c0 ", "660fefc0 ", "85c9 7401 90 ", "f30f10c1 "):
        bad = inspect(block + gap + dest, both)
        assert "sub_1000(" not in bad, (gap, bad)
    for source, target, prep in (
            (block, dest, fifth + sixth),
            (block, dest, "48895c2420 "),
            (block, "f30f11442420 4883c438 31c0 ", both),
            ("4883ec38 0f10442464 ", dest, both),
            ("4883ec38 894c2460 0f10442460 ", dest, both)):
        bad = inspect(source + target, prep)
        assert "sub_1000(" not in bad, bad

    # Known frame coordinates, both IMUL encodings, and reuse after the first read.
    for load in ("55 4889e5 8b4530 5d", "55 4889e5 6b4530 03 5d",
                 "8b01 0faf442428", "6b442428 03", "8b442428 f30f11642428"):
        result = inspect(load)
        assert "sub_1000(rbx,edx=4,3,2,mem32[rsp+32]=7)" in result, result
    for load in ("65 488b442428", "64 8b442428", "0f10442428 8b442428",
                 "55 4889e5 8b4537 5d", "f30f11642428 8b442428"):
        result = inspect(load)
        assert "call +0x1000" in result and "sub_1000(" not in result, result
    for load, stores, expected in (
        ("48 8b442428", "48 895c2420 ", "mem64[rsp+32]=rbx"),
        ("0fb6442428", "88442420 ", ",al)"),
        ("0fb7442428", "6689442420 ", ",ax)"),
        ("8b442428 03442430", fifth + sixth, ",u32(7),u32(9))"),
        ("8b442428 03442430 03442438 03442440",
         fifth + sixth + "c7442430 05000000 c7442438 01000000 ", ",u32(7),u32(9),u32(5),u32(1))"),
        ("8b442428", "85d2 740a " + fifth + "eb08 " + fifth, ",u32(7))"),
        ("8b442428", "85d2 740a " + fifth + "eb08 c7442420 01000000 ", ",mem32[rsp+32])"),
        ("8b442428", "85d2 7407 b807000000 eb05 b807000000 89442420 31c0 ", ",u32(7))"),
        ("8b442428", "85d2 7407 b807000000 eb05 b809000000 89442420 31c0 ", ",mem32[rsp+32])"),
        ("8b442428", "85d2 7406 89442420 eb04 89442420 908bdb ", ",eax)"),
        ("8b442428", "85d2 7408 89442420 b400 eb04 89442420 90 ", ",mem32[rsp+32])"),
        ("8b442428", "f30f11442420 c5f877 ", ",xmm0.f32)"),
        ("8b442428", "f30f11442420 c5fc77 ", ",mem32[rsp+32])"),
        ("8b442428", "f30f11442420 0fae0b ", ",mem32[rsp+32])"),
        ("8b442428", "660f7e442420 ", ",mem32[rsp+32])"),
        ("488b442428", "0f13442420 ", ",mem64[rsp+32])"),
    ):
        result = inspect(load, stores)
        assert "sub_1000(" in result and expected in result.split("sub_1000(")[1], result
    framed = inspect("4883ec28 8b442450", fifth, prefix + " 4883c428")
    assert "sub_1000(" in framed and "mem32[rsp+32]=7" in framed, framed

    # Four explicit scalar arguments can occupy either four registers
    # or the three remaining after a receiver plus one stack slot.
    def named(types="iiii", read="8b442428", use=prefix, stores=fifth, regs=setup,
              name="_ZN6Canvas6insertE"):
        body = bytes.fromhex(f"{read} {use} c3")
        return pe_call(exe, path, [body], stores + regs, (name + types,), (0x1040, 0x1000), frame=0x48)

    skip_r9 = prefix.replace("44 01 c8", "")
    for result in (named(), named(use=skip_r9), named(read="8b442428 89442428")):
        assert "Canvas::insert(rbx,edx=4,3,2,mem32[rsp+32]=7)" in result, result
    result = named(read="", use="8bc1 03c2 4401c0 4401c8", stores="")
    assert "Canvas::insert(u32(rbx),edx=4,3,2)" in result, result
    # The boolean is on the stack. R9 is still a pointer.
    result = named("iPiPib", "0fb6442428", "0301 03c2 410300 410301",
                   "88442420 ", "4889d9 ba04000000 4989f8 4989d9")
    assert "Canvas::insert(rbx,edx=4,rdi,rbx,al)" in result and "r9b" not in result, result
    for result in (named(stores=""), named(stores=fifth + sixth), named(read="89d0"),
                   named(read="89442428 8b442428"), named(read="8b442428 8b442430", stores=fifth + sixth),
                   named("iii"), named("iiiy"), named(name="_Z6insert"),
                   named(use=prefix.replace("03 01", "01 c8")), named(use=prefix + " 488911 4889c8"),
                   named(use=skip_r9, regs=setup.replace("41 b9 02000000", "")),
                   named(use=skip_r9, regs=setup.replace("41 b9 02000000", "41b1 02"))):
        assert "insert(" not in result, result

    # One open exit keeps the physical slot and its independently
    # proved value. No positional invocation or guessed branch value.
    for stores, suffix in (("31c0 4889442420 90 ", "=0]"),
                           ("488d442438 4889442420 90 ", "=rsp+56]"),
                           ("85d2 7407 b807000000 eb05 b809000000 4889442420 90 ", "]")):
        result = named("iiiy", "488b442428", prefix + " 85d2 7402 0f0b", stores, setup + " 90")
        assert "insert(" not in result and "mem64[rsp+32]" + suffix in result, result
    result = named(use=prefix + " 85d2 7402 0f0b")
    assert result.count("mem32[rsp+32]=7") == 1 and "insert(" not in result, result

    # A declaration cannot shorten the required write or truncate a
    # nonzero high part. A direct store retains its physical width.
    for stores, suffix in (("c7442420 01000000 90 ", "u8(1))"),
                           ("c7442420 01000000 ", "mem32[rsp+32]=1)"),
                           ("c7442420 01010000 90 ", "u32(257))")):
        result = named("iiib", stores=stores)
        assert "Canvas::insert(" in result and suffix in result, result
    result = named("iiib", stores="c6442420 01 90 ")
    assert "insert(" not in result, result

    # Both callers hit the same per-target cache entry. Warming it
    # must not waive a caller definition or erase a promoted width.
    data = coff([("_ZN6Canvas6insertEiiib", 0x90)])
    struct.pack_into("<I", data, 0x98 + 140, 36)
    for index, offset in enumerate((0, 0x40, 0x90)):
        if offset == 0x90:
            raw = bytes.fromhex("8b442428 " + skip_r9 + " c3")
        else:
            regs = setup if not index else setup.replace("41 b9 02000000", "")
            raw = bytes.fromhex("4883ec48 c7442420 01000000 90 " + regs)
            raw += direct(0xe8, 0x1000 + offset + len(raw), 0x1090) + bytes.fromhex("4883c448 c3")
        data[0x200+offset:0x200+offset+len(raw)] = raw
        struct.pack_into("<III", data, 0x400+12*index, 0x1000+offset, 0x1000+offset+len(raw), 0)
    path.write_bytes(data)
    queries = ["explain 1000", "explain 1040"]
    first, other = map(text, run(exe, path, queries))
    cold, warm = map(text, run(exe, path, queries[::-1]))
    assert first == warm and other == cold, (first, warm, other, cold)
    assert "Canvas::insert(" in first and "u8(1)" in first and "insert(" not in other, (first, other)

    # CMOV reads the memory source even on a false condition. A near
    # indirect CALL reads a pointer, independently of the target's ABI.
    conditional = prefix + " 0f45442428"
    callback = prefix + " 4883ec28 ff542450 31c0 4883c428"
    pointer = "48 895c2420 "
    for stores, body, expected in ((fifth, conditional, "mem32[rsp+32]=7"),
                                   (pointer, callback, "mem64[rsp+32]=rbx")):
        result = inspect("31c0", stores, body)
        assert "sub_1000(" in result and expected in result, result
    for stores, body in (("6689442420 ", conditional), (fifth, callback),
                         (pointer, callback.replace("ff542450", "ff544450")),
                         (pointer, callback.replace("ff542450", "65ff542450"))):
        result = inspect("31c0", stores, body)
        assert "sub_1000(" not in result, result

    # The incoming bytes may have a shorter lifetime than the slot.
    # Read-modify-write reads them first. A write on one arm of a
    # diamond must not suppress a read on the other arm.
    for load in ("8b442428 89442428", "83442428 08 8b442428", "ff442428 8b442428",
                 "c6442428 00 8b442428", "85d2 7404 89542428 8b442428",
                 "8b442428 48894c2428 488b442428"):
        result = inspect(load)
        assert "sub_1000(rbx,edx=4,3,2,mem32[rsp+32]=7)" in result, result
    result = inspect("0fb6442429", "6689442420 ")
    assert "sub_1000(rbx,edx=4,3,2,ax)" in result, result
    result = inspect("4883442428 08 488b442428", pointer)
    assert "sub_1000(rbx,edx=4,3,2,mem64[rsp+32]=rbx)" in result, result

    # Full overwrites, unsupplied high bytes and ambiguous writes.
    for result in (inspect("89442428 8b442428"), inspect("8b442428 89442430", fifth + sixth),
                   inspect("c6442428 00 8b442428", "88442420 "), inspect("0fb6442429", "88442420 "),
                   inspect("85d2 7406 89542428 eb04 89542428 8b442428"),
                   inspect("8b442428 0fbb442428"), inspect("8b442428 f083442428 02"),
                   inspect("8b442428 0fb14c2428"), inspect("8b442428 4889442429"),
                   inspect("8b442428 48894c2428 89442428")):
        assert "sub_1000(" not in result, result

    # R9 is saved in its home. Passing a local address to opaque code
    # may change the saved bytes. A reload cannot prove the input or
    # widen it, and returning the pointer could echo a destination.
    def escaped(save="44894c2420", read="4401c8", load="8b442448"):
        before = save + " 8b442428 " + prefix.removesuffix("44 01 c8") + read
        after = "4883ec28 488d4c2420 ff1500010000 " + load + " 4883c428"
        return inspect(before, fifth, after)

    for result in (escaped(), escaped("4c894c2420", "4d85c9", "488b442448")):
        assert "sub_1000(" in result and "mem32[rsp+32]=7" in result, result
    for result in (escaped(read=""), escaped(read="4584c9"),
                   escaped("4c894c2420", "4401c8", "488b442448"),
                   escaped("4c894c2420", "4d85c9 488901", "488b442448")):
        assert "sub_1000(" not in result, result

    # Folding a comparison into a memory read has the same lifetime
    # rules as reloading the exposed home into a temporary first.
    for cmp in ("837c2448 00", "f7442448 01000000", "0fbf442448", "03442448"):
        assert "sub_1000(" in escaped(load=cmp)
        assert "sub_1000(" not in escaped(read="", load=cmp)
    assert "sub_1000(" not in escaped(read="4584c9", load="837c2448 00")
    assert "sub_1000(" not in escaped(load="834c2448 01")

    # A qword folded into arithmetic may still echo a pointer that
    # escaped before the call. Only a separate full read establishes R9.
    for opcode in ("03", "2b", "0b", "23", "33"):
        load = f"48{opcode}442448"
        assert "sub_1000(" in escaped("4c894c2420", "4d85c9", load)
        assert "sub_1000(" not in escaped("4c894c2420", "4401c8", load)
        assert "sub_1000(" not in escaped("4c894c2420", "4d85c9 488901", load)
    for load in ("4809442448", "480b442447", "480b440c48", "488d442420 4803442448"):
        assert "sub_1000(" not in escaped("4c894c2420", "4d85c9", load)

    # The value at a store can differ from the current register. Keep
    # the original writes even when their values fit in the argument list.
    for stores, suffix in (
        ("4889442420 48895c2428", ",rax,rbx)"),
        ("4889442420 b4ff 48895c2428", ",mem64[rsp+32],rbx)"),
        ("4889442420 480f45c3 48895c2428", ",mem64[rsp+32],rbx)"),
        ("488d442438 4889442420 488d442440 4889442428 31c0", ",rsp+56,rsp+64)"),
        ("48c7442420 ffffffff 48c7442428 08000000", ",u64(-1),u64(8))"),
        ("48895c2428 4889442420 7402 31c0", ",mem64[rsp+32],rbx)"),
    ):
        result = inspect("488b442428 4803442430", stores + " ")
        assert "sub_1000(" in result and suffix in result.split("sub_1000(")[1], result
        assert "rsp+32" in result and "rsp+40" in result, result

    # A bit-string operation can write outside its explicit operand.
    for stores in ("", sixth, fifth + sixth, "6689442420 ", "85d2 7408 " + fifth,
                   "89442420 0fbb442408 ", "89442420 0fab442408 ", "89442420 0fb3442408 ",
                   fifth + "c6442421 00 ", fifth + "488903 ", fifth + "ffd0 ",
                   fifth + "4883ec10 4883c410 "):
        result = inspect(stores=stores)
        assert "sub_1000(" not in result, result
    for result in (inspect("8b442430", sixth), inspect("8b442428 03442430"),
                   inspect("488b442428"), inspect("8b442428", fifth, prefix.replace("44 01 c0", "")),
                   inspect("8b442428 488d442428")):
        assert "sub_1000(" not in result, result


def check_wide_stack(exe, path):
    # Two distinct caller bodies hit the same target summary. Exercise
    # all stack widths and both ends of the packed register class range.
    def pair(widths, missing=None, vectors=False):
        read = {8: "0fb64424", 16: "0fb74424", 32: "8b4424", 64: "488b4424"}
        def at(prefix, offset):
            if offset < 128:
                return prefix + f"{offset:02x}"
            return prefix[:-4] + f"{int(prefix[-4:-2], 16) + 64:02x}24" + struct.pack("<I", offset).hex()
        loads = "".join(at(read[w], 40 + 8*i) for i, w in enumerate(widths) if w)
        stores = "".join(at("48895c24", 32 + 8*i) for i in range(len(widths)) if i != missing)
        if vectors:
            inputs = "f20f58c1 f20f58c2 f20f58c3"
            setup = "f20f1003 f20f100b f20f1013 f20f101b"
        else:
            inputs = "0301 f30f2cc1 4401c0 f20f2cc3"
            setup = "4889d9 f30f100b 41b803000000 f20f101b"
        bodies = [bytes.fromhex(loads + inputs + " c3")]
        prolog, epilog = (("4883ec78 ", "4883c478 c3") if len(widths) <= 8 else
                          ("4881ecb8000000 ", "4881c4b8000000 c3"))
        before = bytes.fromhex(prolog + stores + setup)
        for _ in range(2):
            entry = program(bodies + [b"\xc3"])[1][-1]
            bodies.append(before + direct(0xe8, entry + len(before), 0x1000) + bytes.fromhex(epilog))
        data, entries = program(bodies)
        struct.pack_into("<I", data, 0x98 + 16, entries[1])
        path.write_bytes(data)
        first, second = run(exe, path, [f"explain {ip:x}" for ip in entries[1:]])
        assert text(first) == text(second), (first, second)
        return text(first)

    mixed = [8, 16, 32, 64] * 2
    for widths, vectors, args in ((mixed, False, "rcx,xmm1.f32,3,xmm3.f64"),
                                  ([64] * 8, True, "xmm0.f64,xmm1.f64,xmm2.f64,xmm3.f64"),
                                  (mixed + [32], False, "rcx,xmm1.f32,3,xmm3.f64"),
                                  (mixed * 2, False, "rcx,xmm1.f32,3,xmm3.f64"),
                                  ([64] * 16, True, "xmm0.f64,xmm1.f64,xmm2.f64,xmm3.f64")):
        result = pair(widths, vectors=vectors)
        registers = {8: "bl", 16: "bx", 32: "ebx", 64: "rbx"}
        suffix = "".join("," + registers[w] for w in widths)
        assert f"sub_1000({args}{suffix})" in result, result
    for result in (pair(mixed, 4), pair(mixed, 7), pair(mixed * 2, 7), pair(mixed * 2, 8),
                   pair(mixed * 2, 15), pair(mixed + [0, 64]), pair(mixed * 2 + [32])):
        assert "sub_1000(" not in result, result

    # Copy a pair straddling the two 64-byte halves. Either missing
    # caller write invalidates the pair, independently of its neighbor.
    suffix = "".join(f"488b4424{40+8*i:02x}" for i in range(7))
    copy = "4883ec38 0f10842498000000 0f11442420 4883c438 "
    regs = "4889d9 ba04000000 41b803000000 41b902000000"
    target = bytes.fromhex(suffix + copy + "8b01 03c2 4401c0 4401c8 c3")
    for missing in (None, 7, 8):
        stores = "".join(f"48895c24{32+8*i:02x}" for i in range(9) if i != missing)
        before = bytes.fromhex("4883ec68 " + stores + regs)
        entry = program([target, b"\xc3"])[1][1]
        caller = before + direct(0xe8, entry + len(before), 0x1000) + bytes.fromhex("4883c468 c3")
        data, entries = program([target, caller])
        struct.pack_into("<I", data, 0x98 + 16, entry)
        path.write_bytes(data)
        body = text(run(exe, path, [f"explain {entry:x} 128"])[0])
        assert ("sub_1000(" in body) == (missing is None), body

    # More parameter types than there are single-digit MSVC references.
    loads = "".join(f"48034424{40+8*i:02x}" for i in range(8))
    leaf = bytes.fromhex("488b01 480302 490300 490301 " + loads + " c3")
    setup = "".join(f"48895c24{32+8*i:02x}" for i in range(8)) + "4889d9 4889f2"
    for count in (11, 12, 13):
        name = "?blend@@YA_J" + "PEAH" * count + "@Z"
        result = pe_call(exe, path, [leaf], setup, (name,), (0x1070, 0x1000), frame=0x68)
        assert ("blend(" in result) == (count == 12), result


def check_stack_forwarding(exe, path):
    # Four register inputs plus a fifth dword. The wrapper supplies
    # the stack value and can also replace trailing register inputs.
    leaf = bytes.fromhex("8b 44 24 28 03 01 03 c2 44 01 c0 44 01 c8 c3")
    fifth = bytes.fromhex("c7 44 24 20 07000000")
    sixth = bytes.fromhex("c7 44 24 28 09000000")
    setup = "48 89 d9 ba 04000000 41 b8 03000000 41 b9 02000000"

    def check(child, stores, valid, args=setup, tail=False, frame=0x38):
        dest = 0x1000 + (len(child) + 15) // 16 * 16
        before = bytes.fromhex(f"48 83 ec {frame:02x}") + stores
        wrapper = before + direct(0xe8, dest + len(before), 0x1000) + bytes.fromhex(f"48 83 c4 {frame:02x} c3")
        if tail:
            wrapper = direct(0xe9, dest, 0x1000)
        entry = dest + (len(wrapper) + 15) // 16 * 16
        view = pe_call(exe, path, [child, wrapper], args, slots=(dest, entry), frame=0x38)
        assert (f"sub_{dest:x}(" in view) == valid, (child, stores, view)
        return view

    for zeros, args, expected in (
            ("", setup, "rbx,edx=4,3,2"),
            ("45 31 c9", setup.split(" 41 b9")[0], "rbx,edx=4,3"),
            ("45 31 c9 45 31 c0", setup.split(" 41 b8")[0], "rbx,edx=4")):
        assert f"sub_1010({expected})" in check(leaf, fifth + bytes.fromhex(zeros), True, args)

    # Require definite coverage at joins. A stack adjustment or call
    # ends a setup even if the coordinate is subsequently restored.
    check(leaf, bytes.fromhex("85 d2 74 0a") + fifth + bytes.fromhex("eb 08") + fifth, True)
    check(leaf, bytes.fromhex("66 89 54 24 20 66 89 54 24 22"), True)
    for stores in (b"", sixth, bytes.fromhex("66 89 54 24 20"),
                   bytes.fromhex("85 d2 74 08") + fifth, bytes.fromhex("85 d2 74 02 eb 08") + fifth,
                   fifth + bytes.fromhex("ff 15 20000000"), fifth + bytes.fromhex("48 83 ec 10 48 83 c4 10")):
        check(leaf, stores, False)
    check(leaf, b"", False, tail=True)
    wide = leaf[:-1] + b"".join(bytes.fromhex(f"034424{40+8*i:02x}") for i in range(1, 8)) + b"\xc3"
    stores = b"\x31\xc0" + b"".join(bytes.fromhex(f"894424{32+8*i:02x}") for i in range(8))
    check(wide, stores, True, frame=0x68)
    check(wide, stores[:-4], False, frame=0x68)
    check(wide, stores[:-4] + bytes.fromhex("85d2 7404") + stores[-4:], False, frame=0x68)
    check(wide, stores + bytes.fromhex("4883ec10 4883c410"), False, frame=0x68)
    check(b"\x48" + leaf, fifth, False)  # pointer-sized reload
    check(bytes.fromhex("0f b6 44 24 28") + leaf[4:], bytes.fromhex("88 54 24 20"), True)
    folded = leaf[:4] + bytes.fromhex("03 44 24 30") + leaf[4:]
    check(folded, fifth, False)
    check(folded, fifth + sixth, True)
    framed = bytes.fromhex("48 83 ec 28 8b 44 24 50") + leaf[4:-1] + bytes.fromhex("48 83 c4 28 c3")
    check(framed, fifth, True)

    # A sibling transfer restores entry RSP. Its destination's reads
    # use the wrapper's own slots. Every intermediate transfer must
    # preserve the complete value on every path.
    def siblings(target, prefixes, values=fifth + sixth):
        bodies = [target]
        previous = 0x1000
        for part in prefixes:
            dest = previous + (len(bodies[-1]) + 15) // 16 * 16
            prefix = bytes.fromhex(part)
            bodies.append(prefix + direct(0xe9, dest + len(prefix), previous))
            previous = dest
        entry = previous + (len(bodies[-1]) + 15) // 16 * 16
        body = pe_call(exe, path, bodies, values.hex() + " " + setup, slots=(previous, entry), frame=0x38)
        return f"sub_{previous:x}(" in body

    assert siblings(leaf, [""], fifth)
    # A pure jump can relay the complete wide layout. No stack
    # change, private store or narrow setter may satisfy that proof.
    qword = bytes.fromhex("48895c2420")
    for before in ("", "55 4889e5 5d", "f30f1efa"):
        assert siblings(b"\x48" + leaf, [before], qword)
        assert not siblings(b"\x48" + leaf, [before], fifth)
    assert not siblings(b"\x48" + leaf, ["4889442428"], qword)
    assert not siblings(b"\x48" + leaf, ["55 4889e5"], qword)
    assert siblings(folded, ["", "4883ec28 4883c428"])
    assert siblings(framed, ["85d2 7401 90"], fifth)
    assert not siblings(folded, [""], fifth)
    assert not siblings(folded, [""], fifth + bytes.fromhex("6689542428"))
    for bad in ("4883ec28", "c6442428 00", "85d2 7405 c6442428 00", "89542430"):
        assert not siblings(folded, [bad])
    assert not siblings(folded, ["89542430", ""])
    assert not siblings(bytes.fromhex("89542428") + leaf, [""], fifth)
    # RDX newly aliases the wrapper's entry stack. The child reads
    # the fifth position only after changing it via that alias.
    indirect = bytes.fromhex("c74228 00000000") + leaf
    assert not siblings(indirect, ["85d2 4889e2"], fifth)
    assert not siblings(indirect, ["", "85d2 4889e2"], fifth)
    assert siblings(leaf, ["85d2 4889e2"], fifth)


def check_biased_frame(exe, path):
    target = bytes.fromhex("8b442428 0301 03c2 4401c0 4401c8 c3")
    regs = bytes.fromhex("4889d9 ba04000000 41b803000000 41b902000000")
    # A preserved, biased frame pointer can disprove overlap with a
    # private spill. Do not use it to infer the outgoing argument itself.
    def site(spill="48895df8", unwind="010a0365 0a03 05b2 0150 0000", transfer="", vector=""):
        front = bytes.fromhex("55 4883ec60 488d6c2460 " + vector)
        create = front + direct(0xe8, 0x1020 + len(front), 0x1010)
        store = bytes.fromhex("c7442420 07000000 " + transfer + " " + spill)
        ip = 0x1020 + len(create) + len(store) + len(regs)
        code = create + store + regs + direct(0xe8, ip, 0x1000) + bytes.fromhex("4883c460 5d c3")
        data, entries = program([target, bytes.fromhex("31c0 c3"), code])
        struct.pack_into("<I", data, 0x98+16, entries[2])
        if unwind:
            data.extend(bytes.fromhex(unwind))
            struct.pack_into("<I", data, 0x420, 0x2024)
            size = 36 + len(bytes.fromhex(unwind))
            struct.pack_into("<III", data, 0x98+240+40+8, size, 0x2000, size)
        path.write_bytes(data)
        selected, full = run(exe, path, [f"explain call:rva:{ip:x} 1", "explain entry 64"],
                             mode="--session-compact")
        return text(selected), text(full)

    rows = site()
    assert all("sub_1000(" in r for r in rows), rows
    vector = "0f2975e0"
    with_xmm = "010e0565 0e68 0400 0a03 05b2 0150 0000"
    rows = site(vector=vector, unwind=with_xmm)
    assert all("sub_1000(" in r for r in rows), rows
    for rows in (site(vector=vector, unwind=with_xmm.replace("0400", "0500")), site(unwind=""), site(unwind="010a0355 0a03 05b2 0150 0000"),
                 site(unwind="010a0365 0a03 0592 0150 0000"), site(transfer="4889dd"),
                 site("48895dc0"), site("48895dc8"), site("48895dfd"), site("48895c4df8")):
        assert all("sub_1000(" not in r for r in rows), rows


def check_shared_suffix(exe, path):
    # One arm returns directly after using the middle slot. The other
    # arm hands the same stack to a function which reads all three.
    child = "488b442428 4803442430 03442438 480301 4801d0 4c01c0 4c01c8 c3"
    front = "488b442430 480301 4801d0 4c01c0 4c01c8 85d2 7401 c3 "
    values = "48895c2420 48897c2428 89742430 "
    setup = "4889d9 ba04000000 41b803000000 41b902000000"

    def views(edge="", stores=(values, values), reads=child, before=front):
        parts = [bytes.fromhex(reads)]
        entry = 0x1000 + (len(parts[0]) + 15) // 16 * 16
        code = bytes.fromhex(before + edge)
        parts.append(code + direct(0xe9, entry + len(code), 0x1000))
        pcs = []
        for store in stores:
            ip = 0x1000 + sum((len(body) + 15) // 16 * 16 for body in parts)
            code = bytes.fromhex("4883ec48 " + store + setup)
            pcs.append(ip + len(code))
            parts.append(code + direct(0xe8, pcs[-1], entry) + bytes.fromhex("4883c448 c3"))
        data, entries = program(parts)
        struct.pack_into("<I", data, 0x98 + 16, entries[2])
        offset = 12 * len(parts)
        struct.pack_into("<I", data, 0x414, 0x2000 + offset)
        struct.pack_into("<III", data, 0x98+240+40+8, offset+4, 0x2000, offset+4)
        data.extend(bytes.fromhex("01000000"))
        path.write_bytes(data)
        result = run(exe, path, [f"explain call:rva:{ip:x} 1" for ip in pcs], mode="--session-compact")
        return [text(row) for row in result]

    pair = views()
    assert all("sub_1020(" in line for line in pair), pair
    for bad in ("48895c2428", "4883ec28", "4889e2", "c644243001"):
        lines = views(bad)
        assert not any("sub_1020(" in line for line in lines), (bad, lines)
    for stores in ((values,), (values, values[10:]), (values, values, values + "89742438 ")):
        lines = views(stores=stores)
        assert not any("sub_1020(" in line for line in lines), (stores, lines)


def check_tail_replacement(exe, path):
    # The target consumes two dwords. The wrapper reads only a byte
    # in the first slot, then repurposes both slots for the tail jump.
    child = "8b442428 03442430 0301 01d0 4401c0 4401c8 c3"
    front = "0fb6442428 03442430 0301 01d0 4401c0 4401c8 "
    rewrite = "89442428 89442430"
    incoming = "c644242005 c744242807000000 "
    regs = "4889d9 ba04000000 41b803000000 41b902000000"

    def verify(before=front, ending=rewrite, target=child, stores=(incoming, incoming), unwind=False):
        bodies = [bytes.fromhex(target)]
        wrapper = 0x1000 + (len(bodies[0]) + 15) // 16 * 16
        code = bytes.fromhex(before + ending)
        bodies.append(code + direct(0xe9, wrapper + len(code), 0x1000))
        pcs = []
        for store in stores:
            entry = 0x1000 + sum((len(body) + 15) // 16 * 16 for body in bodies)
            put = bytes.fromhex("4883ec38 " + store + regs)
            pcs.append(entry + len(put))
            bodies.append(put + direct(0xe8, pcs[-1], wrapper) + bytes.fromhex("4883c438 c3"))
        data, entries = program(bodies)
        struct.pack_into("<I", data, 0x98 + 16, entries[2])
        if unwind:
            append_unwind(data, ["01050200 0532 0130"])
        path.write_bytes(data)
        rows = run(exe, path, [f"explain call:rva:{pc:x} 1" for pc in pcs], mode="--session-compact")
        return [text(row) for row in rows]

    shown = verify()
    assert all("sub_1020(" in line and "mem8[rsp+32]=5,mem32[rsp+40]=7)" in line for line in shown), shown
    for options in (dict(ending="89442428 6689442430"), dict(ending="89442428"),
                    dict(ending="89442428 85d2 7404 89442430"),
                    dict(ending=rewrite + " 4889e2"), dict(target="89442428 " + child),
                    dict(before=front.replace("03442430", "")), dict(stores=(incoming,)),
                    dict(stores=(incoming, incoming + "89442430 "))):
        rows = verify(**options)
        assert not any("sub_1020(" in line for line in rows), (options, rows)

    # A helper can leave register positions open at an indirect call
    # while reading only known stack bytes on every returning path.
    helper = "53 4883ec20 8b5c2450 035c2458 0319 01d3 4401c3 ff11 01d8 4883c420 5b c3"
    shown = verify(target=helper, unwind=True)
    assert all("sub_1020(" in line and "mem8[rsp+32]=5,mem32[rsp+40]=7)" in line for line in shown), shown
    for rows in (verify(target=helper), verify(target=helper, unwind=True, ending="89442428"),
                 verify(target=helper.replace("8b5c2450", "895c2450"), unwind=True)):
        assert not any("sub_1020(" in line for line in rows), rows


def check_stack_lanes(exe, path):
    regs = "48 89 d9 ba04000000 41b803000000 41b902000000"
    dword = "c744242007000000 "
    qword = "48c744242007000000 "

    def inspect(body, store=dword):
        leaf = bytes.fromhex(body + " 0301 03c2 4401c0 4401c8 c3")
        entry = 0x1000 + (len(leaf) + 15) // 16 * 16
        return pe_call(exe, path, [leaf], store + regs, slots=(0x1000, entry), frame=0x38)

    # An immediate selects the lane of the register, with no
    # displacement or widening of the memory read.
    insert = "660fefc0 660f3a22442428 03 660f3a16c0 03"
    vector = "c5f157c9 c4e3f122442428 01 c4e3f916c0 01"
    for body, store in ((insert, dword), (vector, qword)):
        row = inspect(body, store)
        assert "sub_1000(" in row and "rsp+32]=7" in row, row
    for body, store in ((vector, dword), (insert.replace("2428", "242e"), dword),
                        (insert[9:], dword), (vector[9:], qword)):
        row = inspect(body, store)
        assert "sub_1000(" not in row, (body, row)

    # The low byte was consumed before a full replacement. The
    # following reload does not prove a wider incoming argument.
    extract = "660fefc0 c4e3f916442428 01 488b442428"
    byte = "c644242005 "
    row = inspect("0fb6442428 " + extract, byte)
    assert "sub_1000(" in row and "mem8[rsp+32]=5" in row, row
    for replacement in (extract.replace("2428 01", "2429 01"), extract[9:],
                        extract.replace("c4e3f9", "c4e379")):
        row = inspect("0fb6442428 " + replacement, byte)
        assert "sub_1000(" not in row, (replacement, row)


def check_peer_arithmetic(exe, path):
    leaf = bytes.fromhex("8b442428 0301 03c2 4401c0 4401c8 85d2 7406 ff2500010000 c3")
    fifth = "c7442420 07000000 "
    regs = "4889d9 ba04000000 41b803000000 41b902000000 "

    def first(peer):
        parts = [leaf]
        commands = []
        for setup in (fifth + regs, peer):
            entry = 0x1000 + sum((len(b) + 15) // 16 * 16 for b in parts)
            put = bytes.fromhex("4881ec88010000 " + setup)
            pc = entry + len(put)
            parts.append(put + direct(0xe8, pc, 0x1000) + bytes.fromhex("4881c488010000 c3"))
            commands.append(f"explain call:rva:{pc:x} 1")
        data, entries = program(parts)
        struct.pack_into("<I", data, 0x98 + 16, entries[1])
        path.write_bytes(data)
        a, b = run(exe, path, commands, mode="--session-compact")
        repeat = run(exe, path, commands[::-1], mode="--session-compact")
        assert [text(b), text(a)] == [text(r) for r in repeat]
        return "sub_1000(" in text(a)

    # Scratch operations may separate a slot from the register
    # assignments. A register modified after its setter is different.
    for scratch in ("4801d8", "4883c601", "83ca01", "4898", "c5f877",
                    "4889b42460010000"):
        assert first(fifth + scratch + regs), scratch
    for other in (fifth + regs + "83ca01", fifth + "4898 " + regs.rsplit(" ", 2)[0],
                  fifth + "4831c0 48f7e3 " + regs, fifth + "488903 " + regs,
                  fifth + "4883ec10 4883c410 " + regs, fifth + "f30f101b " + regs,
                  regs + "488d442420 4883c008 4889442420 ",
                  "c744242809000000 " + fifth + "4898 " + regs):
        assert not first(other), other


def check_scalar_homes(exe, path):
    def inspect(body, setup):
        leaf = bytes.fromhex(body)
        entry = 0x1000 + (len(leaf) + 15) // 16 * 16
        return pe_call(exe, path, [leaf], setup, slots=(0x1000, entry), frame=0x38)

    # XMM2 is homed, consumed, then the slot is reused as a
    # scratch object. Each path must retire all of the earlier
    # double or retain a complete scalar in its own home.
    start = "f20f11542418 f20f2cc2 0301 03c2 4401c8 "
    call = "4883ec28 488d4c2440 ff1500010000 4883c428 31c0 c3"
    double = "4889d9 ba04000000 f20f1017 41b902000000"
    full = "48c744241800000000 "
    half = "c744241800000000 "
    for overwrite, valid in ((full, True), ("85d2 7409 " + full, True),
                             (half, False), ("85d2 7408 " + half, False),
                             ("c644241800 ", False), ("4889442419 ", False)):
        row = inspect(start + overwrite + call, double)
        assert ("sub_1000(rcx,4,xmm2.f64,2)" in row) == valid, (overwrite, row)

    # The upper byte and word of the EDX home belong to EDX.
    # Require a separate low-byte use and the original stored bytes.
    head = "89542410 0fb6c2 0301 "
    tail = "01d0 f3440f2cc2 4401c0 c3"
    single = "4889d9 ba04000000 f30f1017"
    for load in ("0fb6542413", "0fb7542412"):
        row = inspect(head + load + tail, single)
        assert "sub_1000(rcx,4,xmm2.f32)" in row, row
    for part in (head + "0fb7542413", head.replace("0fb6c2", "31c0") + "0fb6542413",
                 "66" + head + "0fb6542413", head + "c644241201 0fb7542412"):
        row = inspect(part + tail, single)
        assert "sub_1000(" not in row, (part, row)


def check_mixed_replay(exe, path):
    # The walk stops at the ordinary instruction limit with a
    # mixed register bank. Only a closed retry can remove the
    # need for corroboration at another call.
    def inspect(start, end, setup):
        leaf = bytes.fromhex(start + "90 " * 520 + end)
        entry = 0x1000 + (len(leaf) + 15) // 16 * 16
        return pe_call(exe, path, [leaf], setup, slots=(0x1000, entry), frame=0x38)

    mixed = "f20f2cc2 0301 03c2 4401c8 "
    group = "4889d9 ba04000000 f20f1017 41b902000000"
    row = inspect(mixed, "c3", group)
    assert "sub_1000(rcx,4,xmm2.f64,2)" in row, row
    for stop in ("f30f2cc2 c3", "ff2500010000", "03442428 c3", "0f"):
        row = inspect(mixed, stop, group)
        assert "sub_1000(" not in row, (stop, row)
    pair = "f30f2cc1 0301 85c0 7501 c3 "
    setup = "4889d9 f30f100f"
    row = inspect(pair, "c3", setup)
    assert "sub_1000(rcx,xmm1.f32)" in row, row
    row = inspect(pair, "4883ec28 ff1500010000 4883c428 c3", setup)
    assert "sub_1000(" not in row, row


def check_stack_cmov(exe, path):
    # Select a local buffer or a pointer loaded from an object.
    # Both continuations must reach a valid read of the fifth input.
    def inspect(source="4c8b5908", choose="4d0f44d3", frame="20", read="418b12"):
        body = bytes.fromhex("4883ec38 8b01 03c2 4401c0 4401c8 89442420 "
                             f"4c8d5424{frame} {source} 85d2 {choose} {read} 03442460 03c2 4883c438 c3")
        entry = 0x1000 + (len(body) + 15) // 16 * 16
        setup = "c744242007000000 4889d9 ba04000000 41b803000000 41b902000000"
        row = pe_call(exe, path, [body], setup, slots=(0x1000, entry), frame=0x38)
        return "sub_1000(rbx,edx=4,3,2,mem32[rsp+32]=7)" in row

    memory = "4c0f44542428"
    assert inspect() and inspect("4c8b5908 4c895c2428", memory)
    # Reject a saved entry pointer, another frame coordinate,
    # escaped addresses, partial writes and a read of the return slot.
    assert not inspect("48894c2428", memory)
    assert not inspect("4c8d5c2428")
    assert not inspect("4c8d5c2428 4c895c2428", memory)
    assert not inspect("4989cb")
    assert not inspect(choose="450f44d3")
    assert not inspect(frame="40")
    assert not inspect(read="418b5218")

    # After an address escapes, the second pointer can also reach
    # the frame. Only a direct call before any local use is safe.
    def forwarded(gap="", source="4c8b5908 4c895c2428"):
        code = bytes.fromhex("4883ec48 8b01 03c2 4401c0 4401c8 89442420 " + source +
                             " 4c8d542420 4c89542430 488d4c2420 85d2 480f444c2428 " + gap)
        tail = bytes.fromhex("03442470 4883c448 c3")
        child = 0x1000 + (len(code) + 5 + len(tail) + 15) // 16 * 16
        body = code + direct(0xe8, 0x1000 + len(code), child) + tail
        setup = "c744242007000000 4889d9 ba04000000 41b803000000 41b902000000"
        row = pe_call(exe, path, [body, bytes.fromhex("8b01 c3")], setup,
                      slots=(0x1000, child + 16), frame=0x38)
        return "sub_1000(" in row

    assert forwarded() and forwarded("488b542420 480f44442428")
    for gap in ("4c8b11", "4c8d11", "4889f1", "7401 90", "90 " * 10):
        assert not forwarded(gap), gap
    assert not forwarded(source="48894c2428")


def check_local_index(exe, path):
    # Three local qwords fit at the end of this frame.
    # Check the maximum scaled offset plus the whole access width.
    load = "f30f7e44c420 660f7ec0"
    masked = "83e201 89d0"
    shift = "89d0 c1e81f"

    def inspect(index, op=load, spill=""):
        body = bytes.fromhex("4883ec38 4831c0 4889442420 4889442428 4889442430 " + spill +
                             f" {index} {op} 0301 4401c0 4401c8 03442460 4883c438 c3")
        entry = 0x1000 + (len(body) + 15) // 16 * 16
        setup = "c7442420 07000000 4889d9 ba04000000 41b803000000 41b902000000"
        row = pe_call(exe, path, [body], setup, slots=(0x1000, entry), frame=0x38)
        return "sub_1000(" in row

    # Immediate shifts mask their count according to the operand
    # width. A masked zero count supplies no new bound.
    for index in (masked, shift, "89d0 c1e83f", "89d0 48c1e81f", masked + " c1e001"):
        assert inspect(index), index
    for op in ("ff44c420", "8344c42001", "660fefc0 f20f5844c420 660f7ec0"):
        assert inspect(masked, op), op
    for index in ("89d0 c1e81e", "89d0 c1e820", "89d0 48c1e840", "89d0 d3e8"):
        assert not inspect(index), index
    assert not inspect(shift, "ff44c430")
    assert not inspect(shift, load.replace("c420", "c42c"))
    assert not inspect(shift, spill="48894c2428")


def check_input_terminal(exe, path):
    # One arm returns normally. Windows fast-fail terminates the other
    # and consumes ECX. Bytes following it cannot add a sixth input.
    front = "8b442428 0301 03c2 4401c0 4401c8 85c0 7401 c3 "
    args = "c744242007000000 4889d9 ba04000000 41b803000000 41b902000000"

    def inspect(subsystem=3, stop="b905000000 cd29", prefix=front, setup=args):
        body = bytes.fromhex(prefix + stop + " 03442430 c3")
        entry = 0x1000 + (len(body) + 15) // 16 * 16
        put = bytes.fromhex("4883ec38 " + setup)
        pc = entry + len(put)
        data, entries = program([body, put + direct(0xe8, pc, 0x1000) + bytes.fromhex("4883c438 c3")])
        struct.pack_into("<I", data, 0x98 + 16, entries[1])
        struct.pack_into("<H", data, 0x98 + 68, subsystem)
        path.write_bytes(data)
        row, = run(exe, path, [f"explain call:rva:{pc:x} 1"], mode="--session-compact")
        return text(row)

    for subsystem in (2, 3):
        row = inspect(subsystem)
        assert "sub_1000(rbx,edx=4,3,2,mem32[rsp+32]=7)" in row, row
    for subsystem in (0, 10):
        assert "sub_1000(" not in inspect(subsystem)
    for stop in ("cd2a", "cc", "0f0b", "b8cd290000 cc"):
        assert "sub_1000(" not in inspect(stop=stop)

    # Only the interrupt reads ECX. A local replacement of the code
    # before the interrupt removes that evidence.
    pair = dict(prefix="31c0 85d2 7401 c3 ", setup="b905000000 ba04000000")
    assert "sub_1000(5,edx=4)" in inspect(stop="cd29", **pair)
    assert "sub_1000(" not in inspect(**pair)


def check_register_forwarding(exe, path):
    # The nested pass sees only EDX. An independent walk reaches ECX on
    # the terminating arm. A plain jump preserves both physical inputs.
    args = "b905000000 ba04000000"

    def inspect(prefix="", suffix="", setup=args, stop="cd29", leaf=False):
        body = bytes.fromhex("31c0 85d2 7401 c3 " + stop)
        wrapper = bytes.fromhex(prefix)
        wrapper += direct(0xe9, 0x1010 + len(wrapper), 0x1000) + bytes.fromhex(suffix)
        return pe_call(exe, path, [body, wrapper], setup, slots=(0x1010, 0x1020), leaf_without_unwind=leaf)

    for row in (inspect(), inspect(leaf=True), inspect("f30f1efa 55 488bec 5d", "90cc")):
        assert "sub_1010(5,edx=4)" in row, row
    for row in (inspect("31c9"), inspect(suffix="bb00000000"), inspect(stop="cc"),
                inspect(setup=args + " 41b801000000")):
        assert "sub_1010(" not in row, row


def check_input_call_end(exe, path):
    # One path returns after reading RCX. The other calls an independent
    # helper. Only the helper's proven control flow can close this arm.
    def inspect(helper="b905000000 cd29", after="cc", unwind=True, clear=True):
        wrapper = bytes.fromhex("4883ec28 8b01 85c0 7405 4883c428 c3")
        if clear:
            wrapper += bytes.fromhex("31c9 31d2 4531c0 4531c9")
        wrapper += direct(0xe8, 0x1010 + len(wrapper), 0x1000) + bytes.fromhex(after)
        entry = 0x1010 + (len(wrapper) + 15) // 16 * 16
        put = bytes.fromhex("4883ec28 4889d9")
        pc = entry + len(put)
        caller = put + direct(0xe8, pc, 0x1010) + bytes.fromhex("4883c428 c3")
        data, entries = program([bytes.fromhex(helper), wrapper, caller])
        struct.pack_into("<I", data, 0x98 + 16, entries[2])
        if unwind:
            table = len(data) - 36
            data.extend(bytes.fromhex("01040100 04420000"))
            struct.pack_into("<III", data, 0x98 + 240 + 40 + 8, 44, 0x2000, 44)
            struct.pack_into("<I", data, table + 20, 0x2024)
        path.write_bytes(data)
        row, = run(exe, path, [f"explain call:rva:{pc:x} 1"], mode="--session-compact")
        return text(row)

    for after in ("", "cc", "cc 030a c3"):
        assert "sub_1010(rbx)" in inspect(after=after)
    for helper in ("c3", "b8cd290000 c3", "85c9 7402 cd29 c3"):
        assert "sub_1010(" not in inspect(helper)
    assert "sub_1010(" not in inspect(unwind=False)
    assert "sub_1010(" not in inspect(clear=False)


def check_input_child_stop(exe, path):
    # Both wrappers adjust the incoming pointer. A second wrapper also
    # moves an untouched R9 into R8. Closing the child must not hide that
    # extra setup, even when its summary is warm in either order.
    def inspect(stop, reverse=False):
        bodies = [bytes.fromhex("8b01 85c0 7401 c3 " + stop)]
        for target, start in ((0x1010, "4883c120"), (0x1020, "4d89c8 4883c120")):
            prefix = bytes.fromhex(start)
            bodies.append(prefix + direct(0xe9, target + len(prefix), 0x1000))
        queries = []
        for entry, target in ((0x1030, 0x1010), (0x1050, 0x1020)):
            prefix = bytes.fromhex("4883ec28 4889d9")
            pc = entry + len(prefix)
            bodies.append(prefix + direct(0xe8, pc, target) + bytes.fromhex("4883c428 c3"))
            queries.append(f"explain call:rva:{pc:x} 1")
        data, entries = program(bodies)
        struct.pack_into("<I", data, 0x98 + 16, entries[3])
        path.write_bytes(data)
        if reverse:
            queries.reverse()
        first, second, again = run(exe, path, queries + queries[:1], mode="--session-compact")
        assert text(first) == text(again)
        return (text(second), text(first)) if reverse else (text(first), text(second))

    for reverse in (False, True):
        simple, moved = inspect("b905000000 cd29", reverse)
        assert "sub_1010(rbx)" in simple and "sub_1020(" not in moved, (simple, moved)
    assert "sub_1010(" not in inspect("b905000000 cc")[0]


def check_repeated_stack_setup(exe, path):
    # The ordinary and deduplicated walks see the same slots. The
    # ordinary walk spends its helper allowance before the last call
    # and needs a fresh R9D. Keep that requirement on the merged trial.
    def view(last, *, late=False, read="58", store=True, peer=True):
        opaque = bytes.fromhex("4883ec28 ffd0 4883c428 c3")
        helpers = [bytes.fromhex("4883ec28 85c9 ffd3 4883c428 c3")]
        if late:
            # After coalescing the repeated helper, four distinct
            # callees use the remaining instruction allowance before
            # the second stack read. The refined walk reaches it.
            helpers = [b"\x90"*400 + b"\xc3"] * 4
        offsets = program([opaque, *helpers, b"\xc3"])[1]
        base = offsets[-1]
        save = "4585c9 8b442450" if late else "4489cb"
        body = bytearray.fromhex("53 4883ec20 " + save + " 4885c9 4885d2 4d85c0 31c9 31d2 4531c0 4531c9")
        for _ in range(8):
            body += direct(0xe8, base+len(body), offsets[0])
        if not late:
            body += bytes.fromhex("89d9")
        for target in offsets[1:-1]:
            body += direct(0xe8, base+len(body), target)
        body += bytes.fromhex("8b4424" + (read if late else "50") + " 4883c420 5b ff2500010000")

        def sender(pc, arg4, sixth):
            setup = "4883ec38 c7442420 07000000 "
            if late and sixth:
                setup += "c7442428 09000000 "
            before = bytes.fromhex(setup + "4889d9 4889f2 4989f8 " + arg4)
            return before + direct(0xe8, pc+len(before), base) + bytes.fromhex("4883c438 c3")

        entry = base + (len(body)+15)//16*16
        first = sender(entry, last, store)
        other = entry + (len(first)+15)//16*16
        second = sender(other, "41b902000000", True) if peer else b"\xc3"
        data, starts = program([opaque, *helpers, body, first, second])
        assert starts[-3:] == [base, entry, other]
        struct.pack_into("<I", data, 0x98+16, entry)
        path.write_bytes(data)
        a, _, b = run(exe, path, ["explain entry", f"explain {other:x}", "explain entry"],
                      mode="--session-compact")
        assert text(a) == text(b), (a, b)
        return f"sub_{base:x}(" in text(a)

    full = "41b902000000"
    assert view(full)
    for bad in ("", "41b1ff", full+" 41b101", full+" c7442428 01000000"):
        assert not view(bad), bad
    assert not view(full, peer=False)
    assert view(full, late=True)
    assert not view(full, late=True, read="60")
    assert not view(full, late=True, store=False)
    assert not view(full, late=True, peer=False)


def check_late_helpers(exe, path):
    def wrap(last, repeated=False, gap=""):
        # Only the last target can consume the saved second argument.
        # Repeating one incomplete independent helper has to leave the
        # same argument evidence as six distinct short helpers.
        first = [bytes.fromhex("48 83 ec 28 ff d0 48 83 c4 28 c3")] if repeated else [b"\x31\xc0\xc3"] * 6
        dest = 0x1000 + 16 * len(first)
        base = dest + 16
        code = bytearray.fromhex("53 48 83 ec 20 89 d3 31 d2 45 31 c0 45 31 c9 85 c9")
        for i in range(6):
            code += direct(0xe8, base + len(code), 0x1000 if repeated else 0x1000 + 16*i)
        code += bytes.fromhex("89 d9 " + gap)
        code += direct(0xe8, base + len(code), dest) + bytes.fromhex("48 83 c4 20 5b c3")
        entry = base + 16 * ((len(code) + 15) // 16)
        view = pe_call(exe, path, [*first, bytes.fromhex(last), code], "b9 07000000 ba 0b000000",
                       slots=(base, entry))
        return f"sub_{base:x}(7,edx=11)" in view

    for repeated in (False, True):
        assert wrap("89 c8 c3", repeated)
        assert not wrap("31 c9 89 c8 c3", repeated)
        assert not wrap("89 c8 c3", repeated, gap="31 c9")
        assert not wrap("8b 44 24 28 01 c8 c3", repeated)
    assert wrap("48 83 ec 28 85 c9 ff d3 48 83 c4 28 c3", True)
    assert not wrap("48 83 ec 28 ff d3 48 83 c4 28 c3", True)

    # The final global constant lookup can run out partway through a
    # three-register call. The local R8D setter still applies unless a
    # partial replacement invalidates it.
    for prior in (93, 94, 95, 96):
        for change in (False, True):
            caller = bytearray.fromhex("48 83 ec 28")
            for _ in range(prior):
                caller += direct(0xe8, 0x1020 + len(caller), 0x1000)
            caller += bytes.fromhex("41 b8 0a000000")
            if change:
                caller += bytes.fromhex("41 b0 02")
            caller += bytes.fromhex("85 db")
            pc = 0x1020 + len(caller)
            caller += direct(0xe8, pc, 0x1010) + bytes.fromhex("48 83 c4 28 c3")
            data, _ = program([bytes.fromhex("89 c8 c3"), bytes.fromhex("89 c8 01 d0 44 01 c0 c3"), caller])
            struct.pack_into("<I", data, 0x98 + 16, 0x1020)
            path.write_bytes(data)
            row, = run(exe, path, [f"explain call:rva:{pc:x} 1"], mode="--session-compact")
            assert text(row) == "sub_1010(ecx,edx," + ("r8d" if change else "10") + ")", row


def check_helper_budget(exe, path):
    # A helper with an open continuation overwrites R9 on both arms.
    # A pre-save, address use, partial or conditional write must keep
    # the fourth position open, even if the other arm always kills it.
    for arm, valid in (("45 31 c9", True), ("44 8b 0a", True),
                       ("41 b1 03", False), ("45 0f 45 c8", False),
                       ("41 8b 01 45 31 c9", False), ("41 51 41 59 45 31 c9", False),
                       ("45 89 ca 45 31 c9", False), ("eb fe", False)):
        child = bytes.fromhex("53 85 c9 74 08 41 b9 03000000 eb")
        code = bytes.fromhex(arm)
        child += bytes([len(code)]) + code + bytes.fromhex("5b ff e0")
        dest = 0x1000 + (len(child)+15)//16*16
        wrapper = bytes.fromhex("48 83 ec 28 8b 01 03 02 44 01 c0")
        wrapper += direct(0xe8, dest+len(wrapper), 0x1000) + bytes.fromhex("31 c0 48 83 c4 28 c3")
        entry = dest + 32
        caller = bytes.fromhex("48 83 ec 28") + direct(0xe8, entry+4, dest) + bytes.fromhex("48 83 c4 28 c3")
        data, locations = program([child, wrapper, caller])
        assert locations == [0x1000, dest, entry]
        struct.pack_into("<I", data, 0x98+16, entry)
        # A valid unwind row without a handler excludes an exceptional
        # entry before either overwrite. A missing row proves nothing.
        data[0x200+entry+16-0x1000:0x200+entry+24-0x1000] = bytes.fromhex("01 01 01 00 01 30 00 00")
        struct.pack_into("<I", data, 0x98+240+8, entry+24-0x1000)
        struct.pack_into("<I", data, 0x408, entry+16)
        path.write_bytes(data)
        view = text(run(exe, path, [f"explain {entry:x}"])[0])
        assert (f"sub_{dest:x}(rcx,rdx,r8d)" in view) == valid, (arm, view)

    # An unresolved child can pass the same position into a second
    # helper and then branch on return. Both the nested transfer and
    # every local continuation must exclude the read.
    def nested(leaf, after, *, unwind=True, jump=False):
        helper = bytes.fromhex(leaf)
        child = 0x1010
        if jump:
            bridge = direct(0xe9, child, 0x1000)
        else:
            bridge = bytes.fromhex("48 83 ec 28") + direct(0xe8, child + 4, 0x1000)
            bridge += bytes.fromhex(after + " 48 83 c4 28 ff e0")
        dest = child + (len(bridge) + 15) // 16 * 16
        head = bytes.fromhex("48 83 ec 28 8b 01 03 02 44 01 c0")
        body = head + direct(0xe8, dest + len(head), child) + bytes.fromhex("31 c0 48 83 c4 28 c3")
        entry = dest + 32
        caller = bytes.fromhex("48 83 ec 28") + direct(0xe8, entry + 4, dest) + bytes.fromhex("48 83 c4 28 c3")
        data, locations = program([helper, bridge, body, caller])
        assert locations == [0x1000, child, dest, entry]
        struct.pack_into("<I", data, 0x98 + 16, entry)
        info = entry + 16
        offset = 0x200 + info - 0x1000
        data[offset:offset + 12] = bytes.fromhex("01 00 00 00 01 04 01 00 04 42 00 00")
        struct.pack_into("<I", data, 0x98 + 240 + 8, info + 12 - 0x1000)
        if unwind:
            struct.pack_into("<I", data, 0x408, info)
        struct.pack_into("<I", data, 0x414, info if jump else info + 4)
        path.write_bytes(data)
        query = f"explain {entry:x}"
        cold, = run(exe, path, [query])
        _, _, warm = run(exe, path, ["explain 1000", "explain 1010", query])
        assert cold == warm
        return text(cold).replace(f"sub_{dest:x}(", "wrapper(")

    kill = "45 31 c9 ff e0"
    both = "85 c9 74 05 45 31 c9 eb 03 45 31 c9"
    prefix = "wrapper(rcx,rdx,r8d)"
    assert prefix in nested(kill, both)
    # The second arm can rejoin an earlier block that overwrites R9.
    # A backward edge alone does not rule out a read on either side.
    shared = "85 c0 75 05 45 31 c9 eb 02 eb f9"
    assert prefix in nested(kill, shared)
    assert prefix not in nested(kill, shared, unwind=False)
    assert prefix not in nested(kill, "85 c0 75 05 45 31 c9 eb 05 45 89 ca eb f6")
    assert prefix not in nested(kill, shared.replace("45 31 c9", "41 b1 03"))
    assert prefix not in nested(kill, shared.replace("eb f9", "eb fe"))
    # The two edges of each diamond share the next test. Reusing a
    # completed suffix must not promote one good arm over an open one.
    joins = "85 c0 74 01 90 " * 10
    assert prefix in nested(kill, joins + "45 31 c9")
    for last in ("45 89 ca 45 31 c9", "85 c0 74 03 45 89 ca 45 31 c9", "85 c0 74 02 eb fe 45 31 c9"):
        assert prefix not in nested(kill, joins + last), last
    assert prefix in nested(kill, "", jump=True)
    assert prefix not in nested(kill, both, unwind=False)
    assert prefix not in nested("41 b1 00 ff e0", both)
    assert prefix not in nested("41 8b 01 45 31 c9 ff e0", both)
    for after in ("85 c9 74 05 45 31 c9 eb 03 45 89 ca", "45 0f 45 c8",
                  "41 b1 03", "45 89 ca 45 31 c9", "eb fe", "ff d0 45 31 c9"):
        assert prefix not in nested(kill, after), after

    # Expensive descendants must not hide the wrapper's own return or
    # cause it to be inferred when a late use or truncation prevents it.
    helpers = [b"\x90" * 398 + bytes.fromhex("31 c0 c3")] * 4
    targets = program(helpers + [b"\xc3"])[1]
    dest = targets[-1]
    wrapper = bytes.fromhex("48 83 ec 28 8b 01 31 d2 45 31 c0 45 31 c9")
    for helper in targets[:-1]:
        wrapper += direct(0xe8, dest + len(wrapper), helper)
    end = bytes.fromhex("48 83 c4 28 c3")
    for tail, valid in ((end, True), (bytes.fromhex("8b 44 24 50") + end, False), (b"\x0f", False)):
        body = wrapper + tail
        entry = dest + (len(body) + 15) // 16 * 16
        view = pe_call(exe, path, helpers + [body], "48 89 d9", slots=(dest, entry))
        assert (f"sub_{dest:x}(rbx)" in view) == valid, (tail, view)

    # A short return on one edge used to suppress the retry on the long
    # edge, where the helper work interrupts the parent. A prior indirect
    # call makes the caller unsuitable for the bounded-prefix shortcut.
    guard = bytes.fromhex("48 83 ec 28 8b 01 31 d2 45 31 c0 45 31 c9 85 c0 75 05") + end
    for helper in targets[:-1]:
        guard += direct(0xe8, dest+len(guard), helper)
    for tail, valid in ((end, True), (bytes.fromhex("8b 44 24 50") + end, False), (b"\x0f", False)):
        body = guard + tail
        entry = dest + (len(body)+15)//16*16
        view = pe_call(exe, path, helpers + [body], "ff d0 48 89 d9", slots=(dest, entry))
        assert (f"sub_{dest:x}(rbx)" in view) == valid, (tail, view)

    # The shared work limit interrupts the wrapper before it uses
    # the second register saved in EDI or XMM6. Only the wrapper's
    # later instructions can establish that input and the stack read.
    def interrupted(head, tail, setup):
        body = bytes.fromhex(head)
        for helper in targets[:-1]:
            body += direct(0xe8, dest + len(body), helper)
        body += bytes.fromhex(tail)
        entry = dest + (len(body) + 15) // 16 * 16
        return pe_call(exe, path, helpers + [body], setup, slots=(dest, entry), frame=0x38)

    head = "57 4883ec20 89d7 8b01 4401c0 4401c8 31c9 31d2 4531c0 4531c9"
    end = " 4883c420 5f c3"
    regs = "4889d9 ba04000000 41b803000000 41b902000000"
    stack = regs + " c7442420 07000000"
    assert f"sub_{dest:x}(rbx,edx=4,3,2)" in interrupted(head, "03c7" + end, regs)
    row = interrupted(head, "03c7 03442450" + end, stack)
    assert f"sub_{dest:x}(rbx,edx=4,3,2,mem32[rsp+32]=7)" in row, row
    for use in ("31ff 03c7 03442450", "03442450", "03c7 03442458",
                "03c7 03442450 03442458", "03c7 488b442450"):
        assert f"sub_{dest:x}(" not in interrupted(head, use + end, stack)

    head = "4883ec38 0f29742420 660f28f1 8b01 31c9 31d2 4531c0 4531c9"
    end = " 0f28742420 4883c438 c3"
    setup = "4889d9 f20f100f"
    row = interrupted(head, "f20f2cc6" + end, setup)
    assert f"sub_{dest:x}(rcx,xmm1.f64)" in row, row
    for use in ("", "660f7ef0", "0f57f6 f20f2cc6", "f30f2cc6", "f30f2cc6 f20f2cc6"):
        assert f"sub_{dest:x}(" not in interrupted(head, use + end, setup)

    # The second input is copied aside, then forwarded in RCX only
    # after several distinct callees. Its final consumer must read it.
    read = bytes.fromhex("8b 01 c3")
    for last, valid in ((read, True), (bytes.fromhex("31 c0 c3"), False)):
        helpers = [read] * 8 + [last]
        targets = program(helpers + [b"\xc3"])[1]
        dest = targets[-1]
        wrapper = bytes.fromhex("53 48 83 ec 20 48 89 d3 8b 01 41 03 00 45 31 c9 31 d2")
        for target in targets[:-2]:
            wrapper += bytes.fromhex("48 8d 0c 24")
            wrapper += direct(0xe8, dest + len(wrapper), target)
        wrapper += bytes.fromhex("48 89 d9")
        wrapper += direct(0xe8, dest + len(wrapper), targets[-2]) + bytes.fromhex("48 83 c4 20 5b c3")
        entry = dest + (len(wrapper) + 15) // 16 * 16
        view = pe_call(exe, path, helpers + [wrapper], "48 89 f9 48 89 f2 49 89 d8", slots=(dest, entry))
        assert (f"sub_{dest:x}(rdi,rdx=rsi,rbx)" in view) == valid, (last, view)


def check_explained_assembly(exe, path):
    frame = bytes.fromhex("48 83 ec 28")
    # An instruction-oriented explanation keeps one row per instruction.
    # The manual instruction view remains available before and afterwards.
    moves = bytes.fromhex("f2 0f 10 f7") * 5
    site = 0x1010 + len(frame) + len(moves)
    code = frame + moves + direct(0xe8, site, 0x1000) + moves + bytes.fromhex("48 83 c4 28 c3")
    binary, entries = program([bytes.fromhex("8b 01 c3"), code])
    assert entries == [0x1000, 0x1010]
    struct.pack_into("<I", binary, 0x98+16, entries[1])
    path.write_bytes(binary)
    raw, focused, whole, again = run(exe, path, ["function-asm 1010 20", f"explain call:rva:{site:x}",
                                                "explain 1010 20", "function-asm 1010 20"])
    assert raw == again and "sub_1000(" not in text(raw)
    assert any(row["rva"] == site and "call +0x1000" in row["text"] for row in raw["lines"]), raw
    assert "sub_1000(rcx)" in text(focused) and "sub_1000(rcx)" in text(whole), (focused, whole)
    if whole["scope"].startswith("assembly"):
        assert len(text(whole).splitlines()) == len(raw["lines"]), whole


def check_local_buffers(exe, path):
    def check(code, valid):
        body = bytes.fromhex(code)
        entry = 0x1000 + (len(body) + 15) // 16 * 16
        view = pe_call(exe, path, [body], "b9 03000000", slots=(0x1000, entry))
        assert ("sub_1000(3)" in view) == valid, (code, view)

    # The first local byte is 24 bytes below the return address.
    for access, valid in (
        ("83 e1 0f 0f b6 44 0c 20", True),    # a[ecx & 15]
        ("83 e1 07 8b 44 4c 20", True),
        ("83 e1 1f 0f b6 44 0c 20", False),   # range leaves frame
        ("83 e1 0f 8b 44 0c 27", False),      # last starting byte fits, end doesn't
        ("83 e1 07 8b 44 8c 20", False),      # four-byte scale
        ("83 e1 0f ff c1 8b 44 0c 20", False),
        ("0f b6 44 0c 20", False),            # no upper bound
    ):
        check("48 83 ec 38 " + access + " 48 83 c4 38 c3", valid)
    for init, valid in (
        ("b9 04000000 31 c0 f3 48 ab", True),
        ("b9 08000000 31 c0 f3 ab", True),
        ("b9 20000000 31 c0 f3 aa", True),
        ("b9 06000000 31 c0 f3 48 ab", False),
        ("b9 04000000 31 c0 fd f3 48 ab", False),
        ("b9 04000000 31 c0 fd fc f3 48 ab", True),
        ("b1 04 31 c0 f3 48 ab", False),
        ("b9 04000000 31 c0 ff c1 f3 48 ab", False),
        ("b9 04000000 b8 01000000 f3 48 ab", False),
    ):
        check("57 48 83 ec 40 85 c9 48 8d 7c 24 20 " + init + " 48 83 c4 40 5f c3", valid)


def check_reconverging_values(exe, path):
    # Sixteen independent tests. Each arm can replace RDX with a frame
    # pointer. Only an unconditional full overwrite makes those inputs
    # equivalent before the next split. Include a memory address use.
    for update, tail, valid in (
        ("31 d2", "89 d0", True), ("ba 04000000", "89 d0", True),
        ("b2 04", "48 8b 02", False), ("48 0f 44 d0", "48 8b 02", False),
        ("48 8b 12", "89 d0", False),
    ):
        code = bytearray.fromhex("48 83 ec 38")
        for i in range(16):
            code += b"\xf7\xc1" + struct.pack("<I", 1 << i)
            code += bytes.fromhex("74 05 48 8d 54 24 20 " + update) + b"\x90" * 12
        code += bytes.fromhex(tail + " 48 83 c4 38 c3")
        entry = 0x1000 + (len(code)+15)//16*16
        view = pe_call(exe, path, [code], "b9 03000000", slots=(0x1000, entry))
        assert ("sub_1000(3)" in view) == valid, (update, view)


def check_anonymous_recursion(exe, path):
    # Only the direct re-entry can use the same argument slots. Require
    # an independently reachable normal return and a single unwind extent.
    for escape, target, unwind, valid in (
        ("74 0a", 0x1000, True, True),
        ("90 90", 0x1000, True, False),
        ("74 0a", 0x1004, True, False),
        ("74 0a", 0x1000, False, False),
    ):
        code = bytes.fromhex("48 83 ec 28 85 c9 " + escape + " 01 ca 83 e9 01")
        code += direct(0xe8, 0x1000 + len(code), target) + bytes.fromhex("31 c0 48 83 c4 28 c3")
        call = bytes.fromhex("48 83 ec 28 b9 03000000 ba 07000000")
        call += direct(0xe8, 0x1020 + len(call), 0x1000) + bytes.fromhex("48 83 c4 28 c3")
        data, entries = program([code, call])
        assert entries == [0x1000, 0x1020]
        struct.pack_into("<I", data, 0x98 + 16, entries[1])
        if unwind:
            struct.pack_into("<I", data, 0x408, 0x2018)
            struct.pack_into("<III", data, 0x98 + 240 + 40 + 8, 32, 0x2000, 32)
            data.extend(bytes.fromhex("01 04 01 00 04 42 00 00"))
        path.write_bytes(data)
        outer, inner = map(text, run(exe, path, ["explain entry", "explain 1000"]))
        assert ("sub_1000(3,edx=7)" in outer) == valid, (escape, target, unwind, outer)
        if valid:
            assert "sub_1000(ecx,edx)" in inner, inner


    # The fifth argument is read before recursion. A self edge
    # corroborates that read only with a complete outgoing store on
    # every path, plus an independently reachable exit.
    def recurse(stores, exit_path=True):
        start = bytes.fromhex("4883ec28 8b442450 0301 03c2 4401c0 4401c8 85c0")
        writes = bytes.fromhex(stores)
        branch = bytes([0x74, len(writes)+5]) if exit_path else b"\x90\x90"
        ip = 0x1000 + len(start + branch + writes)
        code = start + branch + writes + direct(0xe8, ip, 0x1000) + bytes.fromhex("31c0 4883c428 c3")
        call = bytes.fromhex("4883ec28 c7442420 07000000 4889d9 ba04000000 41b803000000 41b902000000")
        next_ip = 0x1000 + (len(code)+15)//16*16
        call += direct(0xe8, next_ip+len(call), 0x1000) + bytes.fromhex("4883c428 c3")
        data, entries = program([code, call])
        struct.pack_into("<I", data, 0x98+16, entries[1])
        struct.pack_into("<I", data, 0x408, 0x2018)
        struct.pack_into("<III", data, 0x98+240+40+8, 32, 0x2000, 32)
        data.extend(bytes.fromhex("01 04 01 00 04 42 00 00"))
        path.write_bytes(data)
        # Verify the self call as well as the external caller. The same
        # address reached through a join needs a store on every arm.
        query = f"explain call:rva:{ip:x} 1"
        single, view, body, repeat = run(exe, path, [query, "explain entry", "explain 1000 32", query])
        assert text(single) == text(repeat), (single, repeat)
        inside = "sub_1000(" in text(single)
        assert inside == ("sub_1000(" in text(body)), (body, single)
        return "sub_1000(" in text(view), inside

    assert recurse("89442420") == (True, True)
    assert recurse("85d2 7406 89442420 eb04 89542420") == (True, True)
    assert recurse("89442420", False) == (False, False)
    for bad in ("", "88442420", "85d2 7404 89442420"):
        assert recurse(bad) == (False, False), bad


def check_peer_setups(exe, path):
    def image(leaf, callers):
        data, entries = program([b"\xc3", leaf] + [front + bytes(5) + end for front, end, _ in callers])
        for entry, (front, _, dest) in zip(entries[2:], callers):
            site = entry + len(front)
            at = 0x200 + site - 0x1000
            data[at:at+5] = direct(0xe8, site, entries[dest])
        path.write_bytes(data)
        return [f"explain {entry:x} 64" for entry in entries[2:]]

    # A first call saves the consumed parameters and leaves another one
    # untouched. Require a second, reachable call on each side. Neither
    # dead code nor bypassable writes provide evidence of a fourth slot.
    frame = bytes.fromhex("48 83 ec 38")
    end = bytes.fromhex("48 83 c4 38 c3")
    reset = bytes.fromhex("ff 15 10000000")
    copy = bytes.fromhex("4c 89 ea 48 89 d9")
    third = bytes.fromhex("4d 89 f8")
    fourth = bytes.fromhex("4c 8b 4c 24 40")
    for n in (2, 3):
        leaf = bytes.fromhex("48 8b 01 48 03 02") + (bytes.fromhex("4c 01 c0") if n == 3 else b"") + b"\xc3"
        before = bytes.fromhex("57 56 53 48 83 ec 20 48 89 ce 48 89 d7")
        if n == 3:
            before += bytes.fromhex("4c 89 c3")
        after = bytes.fromhex("0f 57 c0 48 03 06 48 83 c4 20 5b 5e 5f c3")
        extra = fourth if n == 3 else third
        prefix = (third if n == 3 else b"") + copy
        peer = (frame + extra + prefix, end, 1)
        outer = (frame + (bytes.fromhex("45 31 c9") if n == 3 else third) + prefix, end, 2)
        # Loading a pointer through itself supplies a physical value
        # without being an independent reset for the enclosing function.
        via_pointer = (frame + bytes.fromhex("48 8b 51 10 4c 8b 43 20") +
                       (bytes.fromhex("45 31 c9") if n == 3 else b"") +
                       bytes.fromhex("48 8b 09"), end, 2)
        skip = bytes.fromhex("85 c0 74") + bytes([len(extra)])
        expected = "sub_1010(rcx,rdx,r8" + (",r9)" if n == 3 else ")")
        for i, others in enumerate((
                [peer, outer], [peer], [outer],
                [(frame + b"\xc3" + extra + prefix, end, 1), outer],
                [(frame + skip + extra + prefix, end, 1), outer],
                [(frame + skip + extra + prefix, end, 2), peer],
                [peer, outer, (frame + reset + prefix, end, 1)])):
            queries = image(leaf, [(before, after, 1), *others])
            first, *_, repeat = run(exe, path, queries+queries[:1])
            assert first == repeat, (first, repeat)
            assert (expected in text(first)) == (i == 0), (n, i, first)
        queries = image(leaf, [(before, after, 1), peer, via_pointer])
        assert expected in text(run(exe, path, queries[:1])[0])

    # A branch-only block can assemble a buffer and pass its address.
    # It needs an independent, complete reset. Keep stack parameters,
    # disjoint addresses, unseen definitions and extra slots distinct.
    leaf = bytes.fromhex("48 83 ec 28 8b 01 85 c0 74 06 ff 15 20000000 48 83 c4 28 c3")
    branch = bytes.fromhex("85 ff 75 05") + end
    local = bytes.fromhex("48 8d 4c 24 30")
    store = bytes.fromhex("c6 44 24 32 01")
    variants = [local + store, local + bytes.fromhex("89 44 24 20"),
                local + bytes.fromhex("89 44 24 38"), local + bytes.fromhex("ba 09000000") + store,
                bytes.fromhex("48 8d 4c 84 30") + store]
    for fresh in (True, False):
        peer = (frame + (reset if fresh else b"") + bytes.fromhex("48 89 d9"), end, 1)
        queries = image(leaf, [(frame + branch + v, end, 1) for v in variants] + [peer])
        for mode in ("--session", "--session-compact"):
            results = run(exe, path, queries+queries[::-1], mode=mode)
            for i, item in enumerate(results[:len(variants)]):
                assert text(item) == text(results[-1-i]), item
                assert ("sub_1010(" in text(item)) == (fresh and i == 0), (fresh, i, item)

    # Scratch work between a returning call and the peer's first
    # argument is fine. An older saved RDX must not enlarge the group.
    scratch = bytes.fromhex("85 c0 48 89 c6")
    arg = bytes.fromhex("48 89 d9")
    save = bytes.fromhex("48 8b 54 24 50 49 89 d6")
    # An explicit overwrite in a nested call cannot make a previously
    # proven caller setup disappear. One arm of a join contains stale
    # scratch work, but every arm must still enter before the full setup.
    opaque = frame + bytes.fromhex("8b 01 31 d2 45 31 c0 45 31 c9") + reset + bytes.fromhex("31 c0") + end
    older = bytes.fromhex("48 89 fa")
    for fresh, extra, skip, valid in ((True, False, False, True), (False, False, False, False),
                                      (True, True, False, False), (True, False, True, False)):
        before = frame + older + bytes.fromhex("85 ff 75") + bytes([len(end) + (len(arg) if skip else 0)])
        local_group = (older if extra else b"") + arg
        peer = (frame + (reset if fresh else b"") + arg, end, 1)
        queries = image(opaque, [(before + end + local_group, end, 1), peer])
        first, _, again = run(exe, path, queries+queries[:1])
        assert first == again, (first, again)
        assert ("sub_1010(" in text(first)) == valid, (fresh, extra, skip, first)

    for gap, valid in ((scratch, True), (save, False),
                       (bytes.fromhex("85 c0 74 03 48 89 c6"), False)):
        queries = image(leaf, [(frame + branch + local + store, end, 1),
                               (frame + reset + gap + arg, end, 1),
                               (frame + save + arg, end, 1)])
        view = text(run(exe, path, queries[:1])[0])
        assert ("sub_1010(" in view) == valid, (gap, view)

    # A conditional fallthrough needs corroboration by another caller.
    first = (frame + branch + local + store, end, 1)
    for gap, extra, valid in (("85 c0 74 08", True, True), ("85 c0 0f 84 08000000", True, True),
                              ("85 c0 74 08", False, False), ("e2 08", True, False),
                              ("85 c0 74 03", True, False)):
        callers = [first, (frame + reset + bytes.fromhex(gap) + arg, end, 1)]
        if extra:
            callers.append((frame + arg, end, 1))
        queries = image(leaf, callers)
        view = text(run(exe, path, queries[:1])[0])
        assert ("sub_1010(" in view) == valid, (gap, extra, view)

    # Both arms must cross a returning call before the shared setup.
    # An additional independent caller corroborates this joined site.
    for arm, skip, other, valid in (
        (reset, 0, True, True), (reset, 0, False, False), (b"", 0, True, False),
        (reset + bytes.fromhex("89 da"), 0, True, False), (reset, len(arg), True, False),
    ):
        jump = bytes((0xeb, len(arm) + 2))
        arms = bytes.fromhex("85 ff 74 08") + reset + jump + arm + bytes((0xeb, skip))
        callers = [first, (frame + arms + arg, end, 1)]
        if other:
            callers.append((frame + arg, end, 1))
        queries = image(leaf, callers)
        view = text(run(exe, path, queries[:1])[0])
        assert ("sub_1010(" in view) == valid, (arm, skip, other, view)

    # The same two definitions may appear before and after the common
    # CALL. A missing write, an extra slot or a cycle still blocks it.
    bump = bytes.fromhex("48 83 c1 10")
    front = frame + bytes.fromhex("85 ff 74 13") + reset + arg
    for arm, valid in ((reset+arg, True), (reset+arg+bump, True), (reset, False),
                       (reset+bump, False), (reset+arg+fourth, False),
                       (bytes.fromhex("85 c0 74 fc")+arg, False)):
        back = bytes((0xeb, (-len(end)-len(arm)-7) & 255))
        q = image(leaf, [(front, end+arm+back, 1)])
        view = text(run(exe, path, q)[0])
        assert ("sub_1010(" in view) == valid, (arm, view)

    # A full definition must precede a read-modify-write on its path.
    for group, valid in ((arg+bump, True), (bump, False), (bytes.fromhex("b1 05")+bump, False),
                         (arg+bytes.fromhex("48 0f af cf"), True), (bytes.fromhex("48 6b cb 07"), True),
                         (arg+bytes.fromhex("48 f7 eb"), False), (arg+bytes.fromhex("48 83 c2 10"), False),
                         (arg+bytes.fromhex("48 01 d1"), False)):
        q = image(leaf, [(frame+reset+group, end, 1)])
        view = text(run(exe, path, q)[0])
        assert ("sub_1010(" in view) == valid, (group, view)

    # A separate caller can have the same reordered predecessor.
    for gap, valid in ((reset, True), (reset + bytes.fromhex("89 da"), False),
                       (bytes.fromhex("85 c0 74 fc"), False)):
        front = frame + bytes.fromhex("eb 0d") + arg
        back = bytes((0xeb, (-15-len(gap)) & 255))
        q = image(leaf, [first, (front, end+gap+back, 1), (frame+arg, end, 1)])
        view = text(run(exe, path, q[:1])[0])
        assert ("sub_1010(" in view) == valid, (gap, view)

    # A long owner with a small reachable region can still provide a
    # peer. Do not count the same bytes after an unconditional return.
    for prefix, valid in ((b"", True), (end, False)):
        queries = image(leaf, [first, (frame + prefix + reset + arg, end + bytes(8192), 1)])
        view = text(run(exe, path, queries[:1])[0])
        assert ("sub_1010(" in view) == valid, (prefix, view)

    # A forwarded receiver still needs a full save and an aligned
    # frame. Here the second position is supplied locally.
    two = bytes.fromhex("48 83 ec 28 8b 01 85 d2 74 06 ff 15 20000000 48 83 c4 28 c3")
    pre = bytes.fromhex("53 48 83 ec 20")
    post = bytes.fromhex("48 83 c4 20 5b c3")
    second = bytes.fromhex("ba 07000000")
    peer = (frame + reset + arg + second, end, 1)
    for save, valid in (("48 89 cb", True), ("48 89 cb 83 c2 02", True),
                        ("", False), ("89 cb", False), ("48 89 ce", False),
                        ("48 89 cb 41 b8 03000000", False), ("48 89 cb 48 83 c1 01", False),
                        ("48 89 cb 88 54 24 20", False)):
        queries = image(two, [(pre + bytes.fromhex(save) + second, post, 1), peer])
        view = text(run(exe, path, queries[:1])[0])
        assert ("sub_1010(rcx,edx=7)" in view) == valid, (save, view)

    # No private copy of RCX. Require a fresh incoming RCX at
    # the wrapper as well as a separate shape for its outgoing call.
    fp = bytes.fromhex("55 4889e5 4883ec20")
    ep = bytes.fromhex("4883c420 5d c3")
    for front, extra, valid in ((reset + arg, b"", True), (arg, b"", False),
                                (reset + arg + second + third, b"", False),
                                (reset + arg, bytes.fromhex("4883c101"), False),
                                (reset + arg, bytes.fromhex("c644242001"), False)):
        queries = image(two, [(fp + extra + second, ep, 1), (frame + arg + second, end, 1),
                              (frame + front, end, 2)])
        first, *_, repeat = run(exe, path, queries + queries[:1])
        assert first == repeat and ("sub_1010(rcx,edx=7)" in text(first)) == valid, (front, extra, first)

    # Two entry values may be saved independently. Neither a low-half
    # save nor a reused destination proves both values were saved.
    pair = bytes.fromhex("48 83 ec 28 8b 01 03 02 85 c0 74 06 ff 15 20000000 48 83 c4 28 c3")
    both = arg + bytes.fromhex("48 89 f2")
    post2 = bytes.fromhex("48 83 c4 28 5b 5e c3")
    for save, valid in (("48 89 cb 48 89 d6", True), ("48 89 cb 89 d6", False),
                        ("48 89 cb 48 89 d3", False), ("48 89 cb 48 89 d6 48 89 c6", False)):
        prefix = bytes.fromhex("56 53 48 83 ec 28 " + save)
        queries = image(pair, [(prefix, post2, 1), (frame + reset + both, end, 1)])
        view = text(run(exe, path, queries[:1])[0])
        assert ("sub_1010(rcx,rdx)" in view) == valid, (save, view)

    # A call to this wrapper can establish its own reset. Reject
    # additional positions on either side and self-dependent setters.
    receiver = bytes.fromhex("48 89 cb")
    for group, peer, valid in ((reset + arg, arg, True), (arg, arg, False),
                               (reset + both, arg, False), (reset + arg, both, False),
                               (reset + bytes.fromhex("48 89 c9"), arg, False),
                               (reset + bytes.fromhex("48 8d 09"), arg, False),
                               (arg, reset + arg, True)):
        queries = image(leaf, [(pre + receiver, post, 1), (frame + peer, end, 1), (frame + group, end, 2)])
        first, *_, repeat = run(exe, path, queries + queries[:1])
        assert first == repeat and ("sub_1010(rcx)" in text(first)) == valid, (group, peer, first)


def check_local_layout(exe, path):
    # A fixed Win64 frame supplies storage for the outgoing arguments.
    # The second path leaves the observed prefix open at an indirect tail.
    full = "8b442428 0301 03c2 4401c0 4401c8 85c0 7406 ff2500010000 c3"
    integer = "8b01 03c2 85c0 7406 ff2500010000 c3"
    slot = "c744242007000000 "
    bank = "4889d9 ba04000000 41b803000000 41b902000000"
    pair = "4889d9 ba04000000"

    def inspect(body, setup, unwind="01040100 04620000", start="4883ec38", end="4883c438 c3",
                callee="01000000", symbol=None):
        child = bytes.fromhex(body)
        entry = 0x1000 + (len(child)+15)//16*16
        code = bytes.fromhex(start + " " + setup)
        pc = entry + len(code)
        data, _ = program([child, code + direct(0xe8, pc, 0x1000) + bytes.fromhex(end)])
        struct.pack_into("<I", data, 0x98+16, entry)
        append_unwind(data, [callee, unwind])
        if symbol:
            struct.pack_into("<II", data, 0x8c, len(data), 1)
            data.extend(struct.pack("<IIIhHBB", 0, 4, 0, 1, 0x20, 2, 0))
            data.extend(struct.pack("<I", len(symbol)+5) + symbol + b"\0")
        path.write_bytes(data)
        q = f"explain call:rva:{pc:x} 1"
        first, whole, repeat = run(exe, path, [q, "explain entry", q], mode="--session-compact")
        assert text(first) == text(repeat), (first, repeat)
        ordered = "sub_1000(" in text(first)
        assert ordered == ("sub_1000(" in text(whole)), (first, whole)
        return text(first)

    assert inspect(full, slot + bank) == "sub_1000(rbx,edx=4,3,2,mem32[rsp+32]=7)"
    for local in ("c744242c09000000 ", "c744242c09000000 8b44242c ", "c744242c09000000 8b442428 "):
        assert inspect(full, local + slot + bank) == "sub_1000(rbx,edx=4,3,2,mem32[rsp+32]=7)"
    assert inspect(integer, pair) == "sub_1000(rbx,edx=4)"
    # The one-row query starts with a copy. Bring its adjacent
    # definition forward only when the address survives every setup.
    assert inspect(integer, "488d9fa0000000 " + pair) == "sub_1000(rbx=rdi+160,edx=4)"
    assert inspect(integer, "488b5f30 " + pair) == "sub_1000(rbx=[rdi+48],edx=4)"
    assert inspect(integer, "4c8b4f30 4c89c9 ba04000000") == "sub_1000(rcx=r9=[rdi+48],edx=4)"
    for setup in ("488b5a28", "488b5b08", "488d5f20 90", "85c0 7404 488b5f30"):
        assert "rbx=" not in inspect(integer, setup + " " + pair), setup
    assert inspect(integer, "ba04000000") == "sub_1000(entry.rcx,edx=4)"
    assert inspect("8b01 85c0 7406 ff2500010000 c3", "4889d9") == "sub_1000(rbx)"
    assert inspect("b825000000 c3", "") == "sub_1000()"
    # Stores into independent fields or a local beyond the first
    # argument slot do not prepare an input. A saved incoming value
    # may still be forwarded into the first call in this function.
    constant = "b825000000 c3"
    for local in ("488903", "48890500000100", "4889442428", "ff5308 48894c2428"):
        assert inspect(constant, local) == "sub_1000()", local
    for setup in ("4889442420", "488944241c", "48894530", "4889442434",
                  "48894c2428", "f20f114c2428", "488903 4889d9"):
        line = inspect(constant, setup)
        assert "sub_1000()" not in line, (setup, line)
    # The same C++ spelling can denote a static or instance member.
    # An untouched receiver and an explicitly supplied one differ.
    name = b"_ZN4demo4pingEv"
    assert "demo::ping()" in inspect("b803000000 c3", "", symbol=name)
    assert "demo::ping()" not in inspect("b803000000 c3", "4889d9", symbol=name)
    assert "demo::ping()" not in inspect("b803000000 c3", "31c9", symbol=name)
    assert "demo::ping(rbx)" in inspect("8b01 c3", "4889d9", symbol=name)
    assert "demo::ping()" not in inspect("85d2 7401 90 c3", "", symbol=name)
    # The extra byte backs the object passed through R10 in the first
    # case. A pointer to an adjacent object cannot explain that write.
    assert inspect(integer, "4c8d542420 c64424202c 4c89d1 ba04000000") == "sub_1000(rsp+32,edx=4)"

    # A destination returned in RAX might be an implicit result buffer.
    # Match the machine operands here, but not at another caller with
    # no assignments. A gap needs a distinct, local register write.
    writer = "488911 4889c8 c3"
    gap = "4889c8 448901 c3"
    assert inspect(writer, pair) == "sub_1000(rbx,edx=4)"
    # The longer walk sees that the destination can be returned.
    # The physical inputs on both paths still apply at this caller.
    prefix = "8b442428 0301 03c2 4401c0 4401c8 85c0 7401 c3 " + "90"*1100
    fifth = prefix + writer
    sixth = prefix + "03442430 " + writer
    both = slot + "c744242808000000 " + bank
    assert inspect(fifth, slot + bank) == "sub_1000(rbx,edx=4,3,2,mem32[rsp+32]=7)"
    assert inspect(sixth, both).endswith("mem32[rsp+32]=7,mem32[rsp+40]=8)")
    assert "sub_1000(" not in inspect(sixth, slot + bank)
    assert "sub_1000(" not in inspect(fifth, both)
    assert "sub_1000(" not in inspect(fifth, bank)
    for tail in ("0f", "ffe3", "f30f2cc1 c3", "03442434 c3"):
        assert "sub_1000(" not in inspect(prefix + "488911 4889c8 " + tail, slot + bank)
    assert inspect(gap, pair + " 41b803000000") == "sub_1000(rbx,edx=4,3)"
    assert inspect("4889c8 f30f1109 c3", "4889d9 f30f100b").startswith("sub_1000(rbx,xmm1.f32)")
    # Save R8 in its own home and pass that address together with two
    # re-routed registers. A caller may supply only the receiver and
    # forward the three untouched incoming values.
    relay = "4c89442418 4883ec38 488b01 4889d1 4d89c8 488d542450 ff5010 4883c438 c3"
    frame = "01090100 09620000"
    assert inspect(relay, "4889d9", callee=frame) == "sub_1000(rbx,entry.rdx,entry.r8,entry.r9)"
    assert inspect(relay, pair, callee=frame) == "sub_1000(rbx,edx=4,entry.r8,entry.r9)"
    assert inspect(relay.replace("4d89c8", "4d31c0"), "4889d9", callee=frame) == (
        "sub_1000(rbx,entry.rdx,entry.r8)")
    # The caller clobbered volatile registers, or the saved value and
    # address disagree. Neither can justify forwarding all four inputs.
    for body, setup in ((relay, "ff5010 4889d9"), (relay.replace("2450", "2448"), "4889d9"),
                        (relay.replace("2418", "2410"), "4889d9")):
        row = inspect(body, setup, callee=frame)
        assert "sub_1000(" not in row, row

    # Save an argument across a call that clobbers it and restore it
    # before a second call. A surviving register, a conditional copy or
    # an intervening overwrite must not supply a restored position.
    def restored(save, reload, caller=pair):
        body = "56 4883ec20 8b01 " + save + " ff1500010000 " + reload
        return inspect(body + " ff1510010000 4883c420 5e c3", caller, callee="01050200 05320160")

    for save, reload in (("89d6", "89f2"), ("4889d6", "4889f2"), ("4889d6", "89f2")):
        assert restored(save, reload) == "sub_1000(rbx,edx=4)"
    for reload in ("89f2 31d2", "89f2 b200", "89f2 85c0 0f45d0", "4889f2", "90"):
        assert "sub_1000(" not in restored("89d6", reload), reload
    assert "sub_1000(" not in restored("4889d6", "4889f2", "ff5010 4889d9")

    # A restored register in the target also identifies its bank.
    # The current caller needs a verified outgoing area and the same
    # entry value along every predecessor.
    forwarded = "53 4883ec20 4889cb 8b442450 03c2 4401c0 4401c8 31c9 4889d9 ff1500010000 4883c420 5bc3"
    for insert, ok in (("", True), ("ff1500010000", False), ("85c0 7403 4889d9", False)):
        row = inspect(forwarded, slot + insert + bank[6:], callee="01050200 05320130")
        assert ("sub_1000(entry.rcx,edx=4,3,2," in row) == ok, row

    # An extra byte in the next slot, a live address used locally, or
    # an assignment before the last few moves defeats a short prefix.
    for case in ((writer, ""), (writer, bank), (gap, "4889d9 41b803000000"),
                 (full, slot), (full, bank), (full, slot + bank, "01040100 04420000"),
                 (full, slot + "c644242801 " + bank), (integer, "c644242001 " + pair),
                 (integer, "4c8d442440 498900 " + pair),
                 (integer, "4c8d542428 c64424202c 4c89d1 ba04000000"),
                 (integer, "41b808000000 " + "90 " * 16 + pair),
                 (integer, "41b808000000 448903 85c0 7401 90 " + pair),
                 (integer, "85c0 7409 41b808000000 448903 " + pair),
                 (integer, "f30f1013 f30f115304 85c0 7401 90 " + pair),
                 (full, "c744242809000000 8b442428 " + slot + bank),
                 (full, "c644242901 8b442428 " + slot + bank),
                 (integer, "4d89c4 " + pair), ("b825000000 c3", "31c9")):
        row = inspect(*case)
        assert "sub_1000(" not in row, (case, row)


def check_outgoing_space(exe, path):
    # The target has an open continuation. Only a verified, stable
    # allocation and fresh setup can confirm its five physical inputs.
    target = bytes.fromhex("8b442428 0301 03c2 4401c0 4401c8 85c0 7406 ff2500010000 c3")
    args = bytes.fromhex("c744242007000000 4889d9 ba04000000 41b803000000 41b902000000")
    entry = 0x1020

    def inspect(start, unwind, end, gap="", chain="", recur=None, valid=True, restart=False):
        prefix = bytes.fromhex(start)
        code = prefix + bytes.fromhex(gap)
        if recur is not None:
            code += direct(0xe8, entry + len(code), entry + recur)
        pc = entry + len(code) + len(args)
        caller = code + args + direct(0xe8, pc, 0x1000) + bytes.fromhex(end)
        if restart:
            caller += direct(0xe9, entry + len(caller), entry)
        data, starts = program([target, caller])
        assert starts[1] == entry
        struct.pack_into("<I", data, 0x98 + 16, entry)
        if chain:
            section = 0x98 + 240 + 40
            size, rva, _, table = struct.unpack_from("<IIII", data, section + 8)
            split = entry + len(prefix)
            primary = struct.pack("<III", entry, split, rva + size + 12)
            child = struct.pack("<III", split, entry + len(caller), rva + size + 12 + len(bytes.fromhex(unwind)))
            data[table+12:table+24] = primary + child
            data += bytes.fromhex(unwind + chain) + primary
            struct.pack_into("<I", data, 0x98 + 140, size + 12)
            struct.pack_into("<I", data, section + 8, len(data) - table)
            struct.pack_into("<I", data, section + 16, len(data) - table)
        else:
            append_unwind(data, ["01000000", unwind])
        path.write_bytes(data)
        cmd = f"explain call:rva:{pc:x} 1"
        one, whole, again = run(exe, path, [cmd, "explain entry", cmd], mode="--session-compact")
        assert text(one) == text(again), (one, again)
        for row in (one, whole):
            assert ("sub_1000(" in text(row)) == valid, (start, unwind, gap, chain, recur, row)
        if valid:
            assert text(one).strip().replace("edx=", "") == "sub_1000(rbx,4,3,2,mem32[rsp+32]=7)", one

    # Negative ADD, before-allocation RBP, and an entry reached again by CALL.
    add = ("53 4883c480", "01050200 05f20130", "4881c480000000 5b c3")
    inspect(*add)
    inspect(add[0], add[1], "4881c480000000 5b", restart=True)
    inspect(add[0], add[1], "4881c480000000 5f", restart=True, valid=False)
    inspect(add[0], add[1], "4883c460 5b", restart=True, valid=False)
    inspect("55 4889e5 53 4883ec38", "01090405 09620530 04030150", "4883c438 5b5d c3")
    biased = ("55 4883ec40 488d6c2440", "010a0345 0a030572 01500000", "4883c440 5d c3")
    inspect(*biased, recur=0)
    inspect(*biased, recur=1, valid=False)
    fixed = ("4883ec38", "01040100 04620000", "4883c438 c3")
    for layout in (fixed, add):
        for gap in ("55", "4889cc", "e800000000", "4829c4"):
            inspect(*layout, gap=gap, valid=False)
    # A call in a temporary allocation is fine. If an arm shrinks the
    # frame, take the smaller available space regardless of visit order.
    inspect(*fixed, gap="4883ec30 90 4883c430")
    inspect(*fixed, gap="85c0 7404 4883c410")
    inspect(*fixed, gap="4883e4c0")
    inspect(*fixed, gap="4883e47f", valid=False)
    inspect(*fixed, gap="4883ec10 4883c430", valid=False)
    for gap in ("4883c420", "85c0 7404 4883c420", "85c0 7402 eb04 4883c420"):
        inspect(*fixed, gap=gap, valid=False)
    inspect(*add, gap="85c0 7404 4883c460", valid=False)
    for desc in ("01050200 05e20130", "01050200 05f20150", "01050200 04f20130"):
        inspect(add[0], desc, add[2], valid=False)

    # SUB imm32 and ADD imm8 with the sign bit set both reserve 128
    # bytes. Match the PUSH itself too, including its end offset.
    for start, end in ((add[0], "05"), ("53 4881ec80000000", "08")):
        for count, saves, valid in (("02", "0130", True), ("02", "0150", False),
                                    ("02", "0230", False), ("01", "0000", False)):
            inspect(start, f"01{end}{count}00 {end}f2{saves}", add[2], valid=valid)

    # A delayed nonvolatile save may share the SUB offset or occupy a
    # chained range. Never count that slot in the outgoing area.
    inspect("48895c2408 4883ec38", "01090300 09340800 09620000", "488b5c2440 4883c438 c3")
    inspect("4883ec38 48895c2420", "01090300 09340400 04620000", "488b5c2420 4883c438 c3", valid=False)
    inspect("4883ec38 48895c2430", "01090300 09340600 04620000", "488b5c2430 4883c438 c3")
    # Some frames start with an XMM save at offset zero and allocate
    # the entire outgoing area per call. A lost RSP cannot do that.
    saved = ("55 4883ec20 488d6c2420 660f7f75e0", "010f0525 0f680000 0a030532 01500000",
             "4883c430 660f6f75e0 4883c420 5d c3")
    inspect(*saved, gap="4883ec30")
    for gap in ("", "4883ec20", "4889cc 4883ec30", "85c0 7404 4883ec30"):
        inspect(*saved, gap=gap, valid=False)
    split = ("4883ec38", "01040100 04620000", "488b742430 4883c438 c3")
    inspect(*split, gap="4889742430", chain="21050200 05640600")
    inspect(*split, gap="4889742420", chain="21050200 05640400", valid=False)
    inspect(*split, gap="4883ec10", chain="21040100 04120000", valid=False)
    inspect(*split, gap="4889742430", chain="21050100 05640000", valid=False)


def check_empty_fanout(exe, path):
    # A stream of independent guards has a long linear continuation.
    # Expensive earlier exits must leave room for a short final proof.
    start = bytes.fromhex("4883ec28")
    child = start + b"\xff\x15" + struct.pack("<i", 0x2160-0x100a) + b"\xcc"
    guards = 29
    entry = 0x1010
    continuation = b"\x90"*42 + bytes.fromhex("4883c428 c3")
    first = entry + len(start) + guards*9 + len(continuation)
    caller = bytearray(start)
    for i in range(guards):
        caller.extend(bytes([0x83, 0xf8, i, 0x0f]))
        caller.extend(direct(0x84, entry+len(caller), first+i*6))
    caller.extend(continuation)
    for i in range(guards):
        caller.extend(direct(0xe8, entry+len(caller), 0x1000) + b"\xcc")
    data, _ = program([child, caller])
    struct.pack_into("<I", data, 0x98+16, entry)
    add_crt_import(data, "ucrtbase.dll", "abort")
    data[0x480:0x488] = bytes.fromhex("01040100 04420000")
    for i in range(2):
        struct.pack_into("<I", data, 0x408+12*i, 0x2080)
    path.write_bytes(data)
    jobs = [f"explain call:rva:{first+i*6:x} 1" for i in range(guards)]
    replies = run(exe, path, jobs, mode="--session-compact")
    assert len(replies) == guards
    assert all("sub_1000()" in text(row) for row in replies), replies


def check_implicit_selector(exe, path):
    # CPUID always writes ECX. Only some leaves take a subleaf input.
    # Keep a possible selector when a path, conditional write or partial
    # register makes EAX uncertain. An earlier ECX use still counts.
    for code, reads in (
            ("31c0", False), ("b801000000", False), ("31c0 90", False),
            ("b807000000", True), ("b800010000", True), ("b000", True),
            ("31c0 b407", True), ("31c0 0f45c6", True), ("31c0 89ca", True),
            ("31c0 85db 7405 b807000000", True),
            ("b807000000 85db 7402 31c0", True),
            ("31c0 85db 7405 b801000000", False),
            ("85db 7404 31c0 eb05 b801000000", False)):
        target = bytes.fromhex("53 " + code + " 0fa2 89c8 5b c3")
        start = 0x1000 + (len(target) + 15) // 16 * 16
        pc = start + 4
        caller = bytes.fromhex("4883ec28") + direct(0xe8, pc, 0x1000) + bytes.fromhex("4883c428 c3")
        data, _ = program([target, caller])
        struct.pack_into("<I", data, 0x98 + 16, start)
        path.write_bytes(data)
        a, call, _, repeat = run(exe, path, ["guards 1000", f"explain call:rva:{pc:x} 1",
                                             "explain 1000", "guards 1000"])
        assert a == repeat and ("rcx@" in a["scope"]) == reads, (code, a, repeat)
        if not reads:
            assert "entry.ecx" not in text(call) and "sub_1000(ecx" not in text(call), (code, call)
        elif code == "b807000000":
            assert text(call) == "sub_1000(entry.ecx)", call

    # In a partial caller, the local write is only shown when a path can
    # consume ECX. Visiting a non-indexed leaf first must not suppress
    # evidence from the other arm that reaches the same CPUID.
    for first, second in ((0, 7), (7, 0), (7, 1), (1, 7), (0, 1), (1, 0)):
        target = (bytes.fromhex("53 85db 7407 b8") + struct.pack("<I", first)
                  + bytes.fromhex("eb05 b8") + struct.pack("<I", second) + bytes.fromhex("0fa2 89c8 5b c3"))
        caller = bytes.fromhex("4883ec28 b935000000 89c5")
        pc = 0x1020 + len(caller)
        caller += direct(0xe8, pc, 0x1000) + bytes.fromhex("ffe0")
        data, starts = program([target, caller])
        assert starts == [0x1000, 0x1020]
        struct.pack_into("<I", data, 0x98 + 16, starts[1])
        path.write_bytes(data)
        one = f"explain call:rva:{pc:x} 1"
        a, guards, _, repeat = run(exe, path, [one, "guards 1000", "explain entry", one])
        reads = 7 in (first, second)
        assert ("rcx@" in guards["scope"]) == reads, (first, second, guards)
        assert text(a) == text(repeat)
        assert ("[path mov ecx,53@+0x1024]" in text(a)) == reads, (first, second, a)


def check_empty_peers(exe, path):
    # An indirect call can receive untouched arguments. Require a reset
    # here and at least two independent caller bodies with no setup.
    reset = "ff 53 08"
    frame = "01040100 04420000"

    def inspect(*groups, body="ff1500000100", twice=False):
        parts = [bytes.fromhex("4883ec28 " + body + " 4883c428 c3")]
        points = []
        for seq in groups:
            start = 0x1000 + sum((len(p)+15)//16*16 for p in parts)
            prefix = bytes.fromhex("4883ec28 " + seq)
            pc = start + len(prefix)
            points.append(f"explain call:rva:{pc:x} 1")
            code = prefix + direct(0xe8, pc, 0x1000)
            if twice:
                code += direct(0xe8, pc+5, 0x1000)
            parts.append(code + bytes.fromhex("4883c428 c3"))
        data, entries = program(parts)
        append_unwind(data, [frame]*len(parts))
        struct.pack_into("<I", data, 0x98+16, entries[1])
        path.write_bytes(data)
        jobs = points + ["explain entry", points[0]]
        replies = run(exe, path, jobs, mode="--session-compact")
        row = text(replies[0])
        assert row == text(replies[-1]), (groups, replies)
        assert ("sub_1000()" in row) == ("sub_1000()" in text(replies[-2])), replies
        return row

    assert inspect(reset, reset) == "sub_1000()"
    for args, opts in (((reset,), {}), ((reset,), dict(twice=True)),
                       (("", reset, reset), {}), ((reset, "85c0 7403 "+reset), {}),
                       ((reset+" 4889d9", reset, reset), {}),
                       ((reset, reset), dict(body="488b01 ff1500000100")),
                       ((reset, reset), dict(body="f30f58c1 ff1500000100")),
                       ((reset, reset), dict(body="488b442450 ff1500000100"))):
        line = inspect(*args, **opts)
        assert "sub_1000()" not in line, (args, opts, line)
    for setup in ("4889d9", "b101", "c744242007000000", "0f57c0", "f20f100b"):
        line = inspect(reset, reset, reset+" "+setup)
        assert "sub_1000()" not in line, (setup, line)


def check_forwarded_stack_peers(exe, path):
    # An unresolved exit leaves the target's observed prefix open. Two
    # wrappers preserve the integer bank and forward two incoming slots.
    tail = "4803442430 0301 03c2 4401c0 4401c8 85d2 7406 ff2500010000 c3"
    sixth = "4c8b542478 4c89542428"
    group = "8b442470 89442420 " + sixth
    unwind = "01040100 04820000"

    def check(valid, *groups, read="8b442428", suffix=tail, bits=32, peer=unwind):
        parts = [bytes.fromhex(read + " " + suffix)]
        calls = []
        for body in groups:
            start = 0x1000 + sum((len(p)+15)//16*16 for p in parts)
            prefix = bytes.fromhex("4883ec48 " + body)
            pc = start + len(prefix)
            calls.append(f"explain call:rva:{pc:x} 1")
            parts.append(prefix + direct(0xe8, pc, 0x1000) + bytes.fromhex("4883c448 c3"))
        data, entries = program(parts)
        append_unwind(data, ["01000000", unwind] + [peer]*(len(groups)-1))
        struct.pack_into("<I", data, 0x98+16, entries[1])
        path.write_bytes(data)
        replies = run(exe, path, calls + ["explain entry", calls[0]], mode="--session-compact")
        line = text(replies[0])
        assert line == text(replies[-1]) and ("sub_1000(" in line) == valid, (groups, replies)
        assert ("sub_1000(" in text(replies[-2])) == valid, replies
        if valid:
            assert line == ("sub_1000(entry.rcx,entry.edx,entry.r8d,entry.r9d,"
                            f"entry.slot5.u{bits},entry.slot6.u64)"), replies

    for width, load, copy in ((8, "0fb6442428", "8a442470 88442420"),
                              (16, "0fb7442428", "668b442470 6689442420"),
                              (32, "8b442428", "8b442470 89442420"),
                              (64, "488b442428", "488b442470 4889442420")):
        check(True, copy + " " + sixth, sixth + " " + copy, read=load, bits=width)
    check(True, group, group + " 4889d9 ba04000000 41b803000000 41b902000000")
    check(False, group)
    check(False, group, group, peer="01040100 04620000")
    check(False, group, group, suffix=tail.replace("4401c8", ""))
    check(False, "8a442470 88442420 " + sixth, "8a642470 88442420 " + sixth, read="0fb6442428")
    for wrong in ("8b442478 89442420", "8b442470 6689442420", "8b442470 b001 89442420",
                  "c7442470 01000000 8b442470 89442420", "7404 8b442470 89442420"):
        check(False, group, wrong + " " + sixth)
    check(False, group, group + " b101")
    check(False, group, group + " 89442430")
    # A third caller forwarding a longer group keeps the suffix open.
    check(False, group, group, group + " 488b842480000000 4889442430")
    check(False, group, group, group + " c7442430 01000000")
    check(False, group, group, group + " c7442430 01000000 89442438")


def check_msvc_stack_peer(exe, path):
    from test_native_seh import cpp_invoice

    leaf = bytes.fromhex("8b442428 0301 03c2 4401c0 4401c8 85d2 7406 ff2500010000 c3")
    start = bytes.fromhex("53 4883ec30")
    prep = bytes.fromhex("c7442420 07000000 4889d9 ba04000000 41b803000000 41b902000000")
    end = bytes.fromhex("4883c430 5b c3")

    def sender(at, group):
        prefix = start + group
        return prefix + direct(0xe8, at+len(prefix), 0x1080) + end

    caller = sender(0x10a0, prep)

    def check(valid, cleanup, group=prep, thunk=None):
        data = cpp_invoice(3)
        if thunk:
            data[0x2f0:0x2f0+len(thunk)] = thunk
            # Give the import thunk a separate destructor import.
            struct.pack_into("<I", data, 0x500, 0x21c0)
            struct.pack_into("<I", data, 0x50c, 0x218c)
            struct.pack_into("<18s", data, 0x58c, b"VCRUNTIME140.dll")
            for off in (0x5c0, 0x540):
                struct.pack_into("<3Q", data, off, 0x2170, 0x21a0, 0)
            struct.pack_into("<H14s", data, 0x5a0, 0, b"DisposeObject")
        peer = sender(0x1000, group)
        data[0x200:0x241] = peer.ljust(65, b"\xcc")
        data[0x280:0x280+len(leaf)] = leaf
        data[0x2a0:0x2a0+len(caller)] = caller
        data[0x440:0x448] = bytes.fromhex("19 05 02 00 05 52 01 30")
        struct.pack_into("<I", data, 0x98+16, 0x10a0)
        struct.pack_into("<I", data, 0x98+140, 48)
        struct.pack_into("<6I", data, 0x418, 0x1080, 0x1080+len(leaf), 0, 0x10a0, 0x10a0+len(caller), 0)
        if cleanup:
            struct.pack_into("<7I", data, 0x450, 0x19930522, 1, 0x2070, 0, 0, 3, 0x20d0)
            struct.pack_into("<II", data, 0x470, 0xffffffff, cleanup)
            pc = 0x1000 + len(start) + len(group)
            for i, (at, state) in enumerate(((0x1000, -1), (pc, 0), (pc+5, -1))):
                struct.pack_into("<Ii", data, 0x4d0+i*8, at, state)
        path.write_bytes(data)
        commands = ["explain entry", "explain 1000", "explain entry"]
        first, peer, again = run(exe, path, commands, mode="--session-compact")
        assert text(first) == text(again) and ("sub_1080(" in text(first)) == valid, (cleanup, first, peer)

    check(True, 0x1050)
    check(False, 0x1010)
    check(False, 0x1051)
    check(False, 0)
    check(False, 0x1050, prep[8:])

    # A linker stub can be outside .pdata. Require an exact runtime
    # entry or immutable imported jump. Never follow an arbitrary cell.
    check(True, 0x10f0, thunk=direct(0xe9, 0x10f0, 0x1050))
    for dest in (0x1000, 0x1010, 0x1051, 0x10e0, 0x10f0):
        check(False, 0x10f0, thunk=direct(0xe9, 0x10f0, dest))
    check(False, 0x10f0, thunk=direct(0xe8, 0x10f0, 0x1050))
    for slot in (0x2148, 0x2149, 0x2150, 0x2138):
        jump = b"\xff\x25" + struct.pack("<i", slot-0x10f6)
        check(slot == 0x2148, 0x10f0, thunk=jump)

    # For a mixed bank with no stack arguments the external cleanup
    # may corroborate a full setup only. A bypass or a short peer fails.
    leaf = bytes.fromhex("f30f2cc2 0301 03c2 4401c8 85c0 7401 c3 cc")
    mixed = bytes.fromhex("4889d9 ba04000000 f30f1017 41b902000000")
    caller = sender(0x10a0, mixed)
    check(True, 0x1050, mixed)
    check(False, 0x1010, mixed)
    check(False, 0x1050, mixed[:-6])


def check_peer_entries(exe, path):
    from test_native_switch_forms import fixture
    leaf = bytes.fromhex("48 83 ec 28 8b 01 85 c0 74 06 ff 15 20000000 48 83 c4 28 c3")
    frame = bytes.fromhex("48 83 ec 38")
    end = bytes.fromhex("48 83 c4 38 c3")
    src = frame + bytes.fromhex("85 ff 75 05") + end + bytes.fromhex("48 8d 4c 24 30 c6 44 24 32 01")
    caller = src + direct(0xe8, 0x10a0+len(src), 0x1080) + end

    def check(data, table, valid):
        data[0x280:0x280+len(leaf)] = leaf
        data[0x2a0:0x2a0+len(caller)] = caller
        struct.pack_into("<I", data, 0x98+16, 0x10a0)
        struct.pack_into("<I", data, 0x98+140, 36)
        struct.pack_into("<6I", data, table+12, 0x1080, 0x1080+len(leaf), 0, 0x10a0, 0x10a0+len(caller), 0)
        path.write_bytes(data)
        queries = ["explain entry", "explain 1000", "explain entry"]
        first, _, again = run(exe, path, queries)
        assert first == again and ("sub_1080(" in text(first)) == valid, (valid, first)

    # A switch may enter the block at the returning call. A separate
    # edge into its setup, the new call or an interior byte invalidates it.
    guard = frame + bytes.fromhex("83 f9 03 77 37 89 c9 48 8d 15")
    guard += struct.pack("<i", 0x2000 - 0x1000 - len(guard) - 4)
    code = guard + bytes.fromhex("48 63 04 8a 48 01 d0 ff e0")
    block = bytes.fromhex("ff 15 00010000 48 89 d9") + direct(0xe8, 0x1069, 0x1080) + end
    for edge, valid in ((0x1058, True), (0x1066, False), (0x1069, False), (0x1067, False)):
        data = fixture(code)
        # The three runtime rows at RVA 20e0 extend beyond 2100.
        struct.pack_into("<I", data, 0x98+240+40+8, 0x200)
        for off in (0x40, 0x48, 0x50, 0x58):
            data[0x200+off:0x200+off+len(end)] = end
        data[0x260:0x260+len(block)] = block
        struct.pack_into("<4i", data, 0x400, *(x-0x2000 for x in (0x1048, 0x1050, edge, 0x1060)))
        check(data, 0x4e0, valid)

    # A reset before the dispatch can also reach the call through a
    # complete switch. A second case can share a setter or bypass it.
    reset = bytes.fromhex("ff 15 10000000")
    for edge, before, valid in ((0x1058, reset, True), (0x1060, reset, True), (0x1063, reset, False),
                                (0x1058, b"", False), (0x1058, reset + bytes.fromhex("48 89 f2"), False)):
        front = frame + before + bytes.fromhex("83 f8 03 77")
        front += bytes([0x40 - len(front) - 1]) + bytes.fromhex("89 c0 4c 8d 15")
        front += struct.pack("<i", 0x2000 - 0x1000 - len(front) - 4)
        data = fixture(front + bytes.fromhex("49 63 04 82 4c 01 d0 ff e0"))
        for off in (0x40, 0x48, 0x50, 0x58):
            data[0x200+off:0x200+off+len(end)] = end
        action = bytes.fromhex("48 89 d9") + direct(0xe8, 0x1063, 0x1080) + end
        data[0x260:0x260+len(action)] = action
        data[0x280:0x280+len(leaf)] = leaf
        struct.pack_into("<I", data, 0x98+140, 24)
        struct.pack_into("<3I", data, 0x4ec, 0x1080, 0x1080+len(leaf), 0)
        struct.pack_into("<4i", data, 0x400, *(x-0x2000 for x in (0x1048, 0x1050, edge, 0x1060)))
        path.write_bytes(data)
        view = text(run(exe, path, ["explain entry 128"])[0])
        assert ("sub_1080(rbx)" in view) == valid, (edge, before, view)

    # A cleanup outside the argument group does not spoil the reset.
    # A partial protected call, or an exceptional entry after the reset,
    # cannot be used even when the normal path alone looks sufficient.
    for size, pad, valid in ((5, 0x30, True), (4, 0x30, False), (5, 18, False), (5, 21, False)):
        data = gnu_invoice()
        data[0x212:0x21b] = bytes.fromhex("48 89 d9") + direct(0xe8, 0x1015, 0x1080) + b"\x90"
        data[0x21b:0x221] = bytes.fromhex("48 83 c4 30 5b c3")
        data[0x230:0x236] = b"\xff\x15" + struct.pack("<i", 0x22c0-0x1036)
        data[0x44c:0x454] = bytes((255, 255, 1, 4, 13, size, pad, 0))
        check(data, 0x400, valid)


def check_focused_literals(exe, path):
    def view(between="", prefix="31 d2", end="b9 04000000", skip=False,
             after="", body="ff 25 50000000"):
        leaf = bytes.fromhex(body)
        setup = bytes.fromhex(prefix + " " + between + " " + end)
        caller = bytes.fromhex("48 83 ec 38")
        if skip:
            caller += bytes.fromhex("85 db 74") + bytes([len(bytes.fromhex(prefix))])
        caller += setup
        pc = 0x1010 + len(caller)
        caller += direct(0xe8, pc, 0x1000) + bytes.fromhex(after + " 48 83 c4 38 c3")
        data, _ = program([leaf, caller])
        struct.pack_into("<I", data, 0x98+16, 0x1010)
        path.write_bytes(data)
        ask = f"explain call:rva:{pc:x} 1"
        views = ["explain entry", ask, "next", "explain entry", ask]
        whole, row, resume, after, again = run(exe, path, views, mode="--session-compact")
        assert text(whole) == text(after) and text(row) == text(again)
        assert "[prior " not in text(whole) + text(resume)
        return text(row), text(whole)

    row, whole = view()
    assert row == "call +0x1000 [ecx=4] [prior edx=0@+0x1014]", row
    assert "xor edx, edx" in whole
    row, _ = view("48 89 d9 89 74 24 30", "45 31 c0", "")
    assert row == "call +0x1000 [prior r8d=0@+0x1014]", row
    for between in ("b2 02", "0f 44 d0", "8b 02", "ff d3", "48 89 54 24 30"):
        assert "[prior " not in view(between)[0]
    assert "[prior " not in view(skip=True)[0]

    fifth = "c7 44 24 20 00000000 "
    sixth = "c7 44 24 28 09000000 "
    # Break the normal contiguous snapshot so the earlier rows are
    # separate. Only the selected call may repeat those earlier writes.
    def selected(*args, **kwargs):
        return view(*args, end="8b09", **kwargs)[0]

    # A raw call has no reliable signature. Preserve the actual slot,
    # assignment PC and width without turning a prior LEA into a parameter.
    address = "48 8d 54 24 28"
    for between in ("90", "d1 e8", "f3 ab", "48 89 0a"):
        row = selected(between, address)
        assert "[prior rdx=rsp+40@+0x1014]" in row and "sub_1000(" not in row, row
    for between in ("55", "48 83 ec 08", "40 b4 02", "b2 02", "48 0f 45 d1", "f7 f3", "ff d3"):
        assert "rdx=rsp+40" not in selected(between, address), between
    for changed in ("48 8d 54 24 18", "8d 54 24 28", "67 48 8d 54 24 28", "48 8d 54 44 28"):
        assert "rdx=rsp+" not in selected("90", changed), changed
    assert "rdx=rsp+" not in selected("90", address, skip=True)
    # DIV replaces RAX and RDX implicitly. R8 and copies made before
    # the overwrite still refer to the original address.
    assert "r8=rsp+40@+0x1014" in selected("f7 f3", "4c 8d 44 24 28")
    row = selected("48 89 c2 49 89 c0 31 c0", "48 8d 44 24 28")
    assert "rdx=rsp+40@+0x1019" in row and "r8=rsp+40@+0x101c" in row, row
    assert "rdx=rsp+40" not in selected("89 c2 90", "48 8d 44 24 28")

    row = selected(sixth, fifth)
    assert "[prior mem32[rsp+32]=0@+0x1014,mem32[rsp+40]=9@+0x101c]" in row, row
    assert "mem32[rsp+40]" in selected(sixth, "48 89 54 24 20")
    assert "[prior " not in selected(prefix=sixth)
    assert "[prior " not in selected(prefix=fifth, skip=True)
    for op in ("c644242107", "89442420", "8903", "488d442420", "8b442420", "ff d3"):
        assert "[prior " not in selected(op, fifth), op
    assert "[prior " not in selected(fifth, "488d442420")
    assert "[prior " not in selected(sixth, fifth, after="85c0 7404 8b442420")
    # The taken arm skips an overwrite and takes the old slot's address.
    assert "[prior " not in selected(sixth, fifth, after="85c0 7404 89442420 488d542420")
    assert "[prior " not in selected(prefix="c644242007")
    # A prior plain write can survive simplification of the assignment
    # into a text row, or a later change to its source register.
    assert "[prior mem32[rsp+32]=0@+0x1016]" in selected("89442420", "31c0")
    assert "[prior mem32[rsp+32]=85@+0x1019]" in selected("89442420 31c0", "b855000000")
    assert "[prior mem32[rsp+32]=0@+0x1017]" in selected("f30f11642420", "0f57e4")
    for change in ("0f44c3", "b407", "ff d3", "f7e3"):
        assert "mem32[rsp+32]=0@" not in selected(change + " 89442420", "31c0")
    assert "mem32[rsp+32]=0@" not in selected("89442420", "31c0", skip=True)
    assert "mem32[rsp+32]=0@" not in selected("0f28e5 f30f11642420", "0f57e4")
    assert "mem32[rsp+32]=0@" in selected("90 " * 10, fifth)
    assert "mem32[rsp+32]=0@" not in selected("90 " * 18, fifth)

    # Flag branches have one fallthrough. Facts from a different
    # register block stay out, as do slots reachable without the store.
    guarded = selected("7407", "31d2 85c9 " + fifth)
    assert "mem32[rsp+32]=0@" in guarded and "edx=0@" not in guarded, guarded
    assert "mem32[rsp+32]=" not in selected("85c9 7407", fifth)
    assert "mem32[rsp+32]=" not in selected("7407", fifth, skip=True)
    assert "mem32[rsp+32]=" not in selected("e207", fifth)
    assert "mem32[rsp+32]=" not in selected("7407", "85c9 " + fifth + "880424 8903")
    # The register is reused after the store. Only the bits computed
    # before the store, including wraparound, may become its value.
    row = selected("89442420 31c0", "b8feffffff 83c005")
    assert "mem32[rsp+32]=3@" in row, row
    assert "mem32[rsp+32]=" not in selected("89442420", "b8feffffff 83c005", skip=True)

    # A higher slot can justify completing a gap. An isolated low
    # slot cannot justify unrelated higher stores in earlier code.
    gap = "90 " * 17
    row = selected(gap + sixth, fifth)
    assert "mem32[rsp+32]=0@+0x1014" in row and "mem32[rsp+40]=9@" in row, row
    for middle in ("ff d3 ", "48 83 ec 08 ", "48 89 03 ", "48 8d 4c 24 20 "):
        assert "mem32[rsp+40]=9@" not in selected(middle + gap + sixth, fifth)
    assert "mem32[rsp+40]=9@" not in selected(gap + sixth, fifth, skip=True)
    assert "mem32[rsp+32]=0@" not in selected(gap + sixth + "8b442428", fifth)
    assert "mem32[rsp+40]=9@" not in selected(gap + fifth, sixth)
    assert "mem32[rsp+40]=9@" not in selected(2 * gap + sixth, fifth)

    # Continue an actual run of outgoing slots across the short window.
    seventh = "c7442430 0b000000 "
    recent = "90 " * 13 + sixth + fifth
    row = selected("90 " + recent, seventh)
    assert "mem32[rsp+48]=11@" in row, row
    for stop in ("ff d3 ", "4883ec08 ", "488903 ", "488d442430 "):
        assert "mem32[rsp+48]=11@" not in selected(stop + recent, seventh)
    assert "mem32[rsp+48]=11@" not in selected("90 " + recent, seventh, skip=True)

    # A long setup can exceed the per-callee signature storage. Retain
    # observed assignments above that limit with their true coordinates.
    large = b"".join(b"\xc7\x84\x24" + struct.pack("<II", 32 + i*8, i+1)
                     for i in reversed(range(19)))
    row = selected(large.hex(), "4881ec a0000000", after="4881c4 a0000000")
    assert "mem32[rsp+176]=19@" in row and "mem32[rsp+32]=1@" in row, row

    # An isolated byte cannot seed an argument group. A following byte
    # or word can retain its own width if its whole slot is disjoint.
    for setup, width, n in (("c6442428 07", 8, 7), ("66c7442428 0701", 16, 263),
                            ("b407 88642428", 8, 7), ("66b8 0201 88642428", 8, 1),
                            ("30c0 88442428", 8, 0), ("66b8 0201 6689442428", 16, 258)):
        row = selected(setup, fifth)
        assert f"mem{width}[rsp+40]={n}@" in row and "mem32[rsp+40]" not in row, row
    assert "mem8[rsp+40]" not in selected("c6442420 02 c6442428 07", fifth)
    for setup in ("b407 88442428", "b007 88642428", "b007 6689442428", "c6442429 01 c6442428 07",
                  "c6442428 07 c6442429 01", "89442428 c6442428 07", "488d442428 c6442428 07"):
        assert "[rsp+40]=" not in selected(setup, fifth), setup
    for store, width in (("89442420", 32), ("4889442420", 64)):
        row, _ = view(store, "31c0")
        assert f"[mem{width}[rsp+32]=0,ecx=4]" in row and "[prior " not in row, row
    for zero in ("0f57c9", "660fefc9", "c5f057c9"):
        assert "[prior xmm1=0@+0x1014]" in selected(prefix=zero)
        for later in ("f30f100b", "f30f110b", "0f58c1", "c5fc77 0f28c1", "ff d3"):
            assert "[prior " not in selected(later, zero)
        assert "[prior " not in selected(prefix=zero, body="8b01 894104 c3")

    # Scalar arguments can precede the visible rows even when the
    # incoming assignment is within sixteen decoded instructions.
    spaced = "8b0b " * 14
    zero = "660fefc9"
    assert "[prior xmm1=0@+0x1014]" in selected(spaced, zero)
    assert "[prior " not in selected(spaced + "90", zero)
    assert "[prior " not in selected(spaced, zero, skip=True)
    assert "[prior " not in selected(spaced, zero, body="8b01 894104 c3")
    for changed in ("ff d3", "f30f100b", "0f58c1", "0fae09"):
        assert "xmm1=0" not in selected(changed + " " + "8b0b " * 12, zero)


def check_frame_slots(exe, path):
    # All fixtures have the same direct callee with no usable layout.
    # Keep a physical store only when the intervening RBP write cannot
    # replace it or when the closer store supplies its own exact value.
    fifth = "c7442420 07000000 "
    fixed = "55 4883ec60 488d6c2460 "
    before = "55 4889e5 4883ec60 "

    def view(middle, start=fixed, prep=fifth, after=""):
        body = bytearray.fromhex(start + prep + middle + " 8b09")
        pc = 0x1010 + len(body)
        body += direct(0xe8, pc, 0x1000) + bytes.fromhex(after + " 4883c460 5d c3")
        data, (_, entry) = program([bytes.fromhex("ff25 80000000"), body])
        assert entry == 0x1010
        struct.pack_into("<I", data, 0x98 + 16, entry)
        path.write_bytes(data)
        ask = f"explain call:rva:{pc:x} 1"
        full, call, repeat, again = run(exe, path, ["explain entry", ask, "explain entry", ask])
        assert full == repeat and call == again and "[prior " not in text(full)
        return text(call)

    for start in (fixed, before, fixed + "85db 7401 90 "):
        row = view("48895df0", start)
        assert "mem32[rsp+32]=7@" in row and "sub_1000(" not in row, row
    # The RBP slot itself is the closer definition. A partial overlap
    # or a dependent address cannot retain the original value.
    row = view("c745c0 09000000")
    assert "mem32[rsp+32]=9@" in row and "=7@" not in row, row
    for update in ("48895dc0", "c645c100", "48895dba", "48895c05f0",
                   "488d55c0", "48895df0 4889ed 4088cd", "48895df0 4889fd"):
        row = view(update)
        assert "mem32[rsp+32]=7@" not in row, (update, row)
    row = view("48895df0", fixed + "85db 7405 488d6c2430 ")
    assert "mem32[rsp+32]=7@" not in row, row
    row = view("48895df0", after="8b45c0")
    assert "mem32[rsp+32]=7@" not in row, row


def check_padded_writes(exe, path):
    def selected(prep, gap="90", neighbor="53 5b c3", arm="ff15 80000000 90", body="ff25 50000000"):
        target = bytes.fromhex(body)
        entry = 0x1010
        code = bytearray.fromhex("4883ec38 85ff 7500 " + prep + " 8b09")
        pc = entry + len(code)
        code += direct(0xe8, pc, 0x1000) + bytes.fromhex("4883c438 c3")
        code[7] = len(code) - 8
        code += bytes.fromhex(arm)
        data, (_, caller, after) = program([target, code, bytes.fromhex(neighbor)])
        assert caller == entry
        end = caller + len(code)
        data[0x200+end-0x1000:0x200+after-0x1000] = bytes.fromhex(gap) * (after-end)
        struct.pack_into("<I", data, 0x98 + 16, caller)
        path.write_bytes(data)
        ask = f"explain call:rva:{pc:x} 1"
        front, row, again = run(exe, path, ["explain entry", ask, "explain entry"])
        assert front == again and "[prior " not in text(front)
        assert "partial" in front["scope"], front
        assert text(run(exe, path, [ask])[0]) == text(row)
        return text(row)

    fifth = "c7442420 07000000"
    for setup, fact in (("31d2", "edx=0"), ("41b817000000", "r8d=23"),
                        (fifth, "mem32[rsp+32]=7"), ("31c0 89442420", "mem32[rsp+32]=0")):
        row = selected(setup)
        assert f"[prior {fact}@" in row and "sub_1000(" not in row, row
    for setup in ("85db 7408 " + fifth, "85db 7402 31d2", fifth + " c644242101",
                  "31d2 b201", "31c0 f7e3 89442420", fifth + " 4883c408", fifth + " ffd3"):
        row = selected(setup)
        assert "[prior " not in row, (setup, row)
    for option in (dict(gap="cc"), dict(neighbor="eb f0"), dict(arm="ffe0")):
        assert "[prior " not in selected(fifth, **option), option

    # A branch on the other arm can end in verified NOP padding.
    # That adds no new entry between the address setter and this call.
    lea = "488d15e1ffffff"
    assert "[prior rdx=image+0x1000@+0x1018]" in selected(lea)
    # The MOV through RCX is also a real input. Pin its old memory
    # read to the setter and keep the independent address in RDX.
    row = selected(lea, body="8b01 480302 85c9 7402 0f0b c3")
    assert row == "call +0x1000 [in ecx=[rcx]@+0x101f,rdx=image+0x1000]", row
    for option in (dict(gap="cc"), dict(neighbor="eb f0"), dict(arm="ffe0")):
        assert "image+" not in selected(lea, **option)
    for prep in (lea + " b201", "85c0 7407 488d15ddffffff"):
        assert "image+" not in selected(prep)

    # The target consumes a register but a different exit is open.
    # Keep the actual write width in the local physical snapshot once.
    partial = "8b01 03c2 4401c0 85c9 7402 0f0b c3"
    for prep, fact in (("ba01010000", "edx=257"), ("4831d2", "rdx=0")):
        row = selected(prep, body=partial)
        assert row.count(fact) == 1 and "[prior " not in row and "sub_1000(" not in row, row
    for prep in ("85db 7405 ba01010000", "ba01010000 b207", "ba01010000 0f44d3",
                 "ba01010000 ffd3", "ba01010000 f7e3"):
        row = selected(prep, body=partial)
        assert "edx=257" not in row, (prep, row)


def check_table_writes(exe, path):
    # The helper preserves the requested size through a large RBP frame.
    # The switch leads to a call or a restored indirect tail. A damaged
    # probe, reversed saves, conflicting unwind metadata, a known local
    # destination or a bypass must each stop the affected evidence.
    from test_native_switch_forms import fixture
    probe = bytes.fromhex("51 50 48 3d 00100000 48 8d 4c 24 18 72 19 48 81 e9 00100000 "
                          "48 83 09 00 48 2d 00100000 48 3d 00100000 77 e7 "
                          "48 29 c1 48 83 09 00 58 59 c3")
    code = bytearray.fromhex("55 b8 28100000 53")
    code += direct(0xe8, 0x1007, 0x10a0) + bytes.fromhex("4829c4 488dac2480000000")
    code += bytes.fromhex("83f901 77 44 89c9 488d15")
    code += struct.pack("<i", 0x2000-0x1000-len(code)-4)
    code += bytes.fromhex("4863048a 4801d0 ffe0")
    data = fixture(code)
    struct.pack_into("<ii", data, 0x400, 0x1040-0x2000, 0x1060-0x2000)
    setup = bytes.fromhex("41b827000000 c74424202a000000 897c2430")
    setup += direct(0xe8, 0x1052, 0x1090) + bytes.fromhex("eb07")
    data[0x240:0x240+len(setup)] = setup
    data[0x260:0x26b] = bytes.fromhex("4881c428100000 5b 5d ffe2")
    data[0x290:0x292] = bytes.fromhex("ffe0")
    data[0x2a0:0x2a0+len(probe)] = probe
    struct.pack_into("<II", data, 0x98+136, 0x20e0, 24)
    struct.pack_into("<III", data, 0x4e0, 0x1000, 0x106b, 0x20b0)
    struct.pack_into("<III", data, 0x4ec, 0x1090, 0x1092, 0)
    data[0x4b0:0x4c0] = bytes.fromhex("01 17 05 85 17 03 0f 01 05 02 07 30 01 50 00 00")
    for pos, patch in ((0, b""), (0x2a0+len(probe)-2, b"\x5a"), (0x267, b"\x5d"),
                       (0x4b8, b"\x07"), (0x202, b"\x38"), (0x26a, b"\xe0"),
                       (0x404, struct.pack("<i", 0x104e-0x2000))):
        case = data.copy()
        case[pos:pos+len(patch)] = patch
        path.write_bytes(case)
        ask = "explain call:rva:1052 1"
        row, body, repeat = run(exe, path, [ask, "explain entry 80", ask], mode="--session-compact")
        assert text(row) == text(repeat) and " [prior " not in text(body), (row, body)
        assert "unresolved indirect jump" in row["scope"], row
        assert ("r8d=39" in text(row)) == (not patch), (pos, row)
        assert ("mem32[rsp+32]=42" in text(row)) == (not patch), (pos, row)


def check_window_row(exe, path):
    # Move the seam between every pair of operations, including right
    # before and after CALL. A branch can bypass both writes.
    def view(bypass, pad, between="89 7c 24 30"):
        base = 0x1010
        caller = bytearray.fromhex("48 83 ec 38 85 db")
        branch = base + len(caller)
        caller += bytearray(6) + b"\x90" * pad
        start = base + len(caller)
        caller += bytes.fromhex("41 b8 27000000 c7442420 2a000000 " + between)
        pc = base + len(caller)
        caller += direct(0xe8, pc, 0x1000) + bytes.fromhex("48 83 c4 38 c3")
        caller[branch-base:branch-base+6] = b"\x0f\x84" + struct.pack("<i", (start+14 if bypass else start)-branch-6)
        data, _ = program([bytes.fromhex("ffe0"), caller])
        struct.pack_into("<I", data, 0x98+16, base)
        path.write_bytes(data)
        ask = f"explain call:rva:{pc:x} 1"
        row, follow, _, repeat = run(exe, path, [ask, "next", "explain entry", ask], mode="--session-compact")
        assert text(row) == text(repeat)
        assert follow["lines"][0]["rva"] == pc+5, (row, follow)
        return text(row)

    for n in (4300, 4092, 4091, 4090, 4089):
        row = view(False, n)
        assert "r8d=39" in row and "mem32[rsp+32]=42" in row, row
        assert view(True, n) == "call +0x1000"
        assert "r8d=39" not in view(False, n, "41 b0 09")
        assert "mem32[rsp+32]" not in view(False, n, "c6 44 24 21 00")


def check_call_group_history(exe, path):
    # Each bare call can see the move that supplies it. An unrelated
    # assignment separates the move from the call. Recovering a call
    # earlier in the same function must not suppress later evidence.
    target = bytes.fromhex("4885c9 7404 8b4158 c3 31c0 c3")
    for live in (False, True):
        caller = bytearray.fromhex("4883ec28")
        for _ in range(129):
            caller += bytes.fromhex("4c89e1 89c5")
            pc = 0x1010 + len(caller)
            caller += direct(0xe8, pc, 0x1000)
        if live:
            caller += bytes.fromhex("0301")
        caller += bytes.fromhex("4883c428 c3")
        data, _ = program([target, caller])
        struct.pack_into("<I", data, 0x98+16, 0x1010)
        path.write_bytes(data)
        ask = f"explain call:rva:{pc:x} 1"
        a, body, b = run(exe, path, [ask, "explain entry 1024", ask], mode="--session-compact")
        assert text(a) == text(b)
        if live:
            assert text(a) == "sub_1000(r12)" and "rcx=r12\nebp=eax\nsub_1000(rcx)" in text(body)
        else:
            assert text(a) == "sub_1000(r12)" and text(body).count("sub_1000(r12)") == 129
        assert text(body).count("ebp=eax") == 129


def check_prior_copies(exe, path):
    # RCX is read on one arm only. A MOV is useful evidence, but
    # does not establish the number of arguments or a read on all paths.
    def show(target="85c0 7403 488b01 c3", move="4889d9", after=""):
        caller = bytearray.fromhex("4883ec28 " + move + " " + after + " 89c5")
        pc = 0x1010 + len(caller)
        caller += direct(0xe8, pc, 0x1000) + bytes.fromhex("0301 4883c428 c3")
        data, starts = program([bytes.fromhex(target), caller])
        assert starts == [0x1000, 0x1010]
        struct.pack_into("<I", data, 0x98+16, 0x1010)
        path.write_bytes(data)
        ask = f"explain call:rva:{pc:x} 1"
        a, body, b = run(exe, path, [ask, "explain entry 32", ask], mode="--session-compact")
        assert a["lines"] == b["lines"] and "[prior " not in text(body)
        return text(a)

    assert show() == "call +0x1000 [prior rcx=rbx@+0x1014]"
    assert show(move="89d9") == "call +0x1000 [prior ecx=ebx@+0x1014]"
    for target in ("c3", "85c0 7403 488b02 c3", "85c0 7405 31c9 488b01 c3"):
        assert "[prior " not in show(target), target
    for changed in ("b701", "b501", "480f45df", "85ff 7402"):
        assert "[prior " not in show(after=changed), changed


def check_selected_image_inputs(exe, path):
    # The final write can live outside the displayed call row. LEA
    # supplies an address, whereas MOV at the same RIP reads memory.
    def show(op="488d0de5ffffff", middle="", target="4885c9 7404 8b4158 c3 31c0 c3"):
        caller = bytearray.fromhex("4883ec28 " + op + " " + middle + " 89c5")
        pc = 0x1010 + len(caller)
        caller += direct(0xe8, pc, 0x1000) + bytes.fromhex("0301 4883c428 c3")
        data, starts = program([bytes.fromhex(target), caller])
        assert starts == [0x1000, 0x1010]
        struct.pack_into("<I", data, 0x98+16, 0x1010)
        path.write_bytes(data)
        ask = f"explain call:rva:{pc:x} 1"
        before, a, asm, b, after = run(exe, path, ["explain entry 32", ask, "function-asm entry 32",
                                                  ask, "explain entry 32"], mode="--session-compact")
        assert before["lines"] == after["lines"] and a["lines"] == b["lines"]
        return text(a), text(before), text(asm)

    line, body, asm = show()
    assert line == "sub_1000(image+0x1000)", line
    assert "sub_1000(rcx)" in body and "lea rcx" in asm
    assert show("488d0de5efffff")[0] == "sub_1000(image+0x0)"
    assert show("488d0d00000000")[0] == "sub_1000(image+0x101b)"
    assert show(target="488901 4889c8 c3")[0] == "call +0x1000 [in rcx=image+0x1000]"
    assert show("4c8d05e5ffffff")[0] == "call +0x1000 [prior r8=image+0x1000@+0x1014]"
    assert show(target="8bc1 c3")[0] == "sub_1000(ecx)"
    # The load now survives projection. Keep the brackets and the
    # width-carrying destination so it cannot look like an address.
    assert show("488b0de5ffffff")[0] == "sub_1000(rcx=[image+0x1000])"
    for op in ("67488d0de5ffffff", "8d0de5ffffff", "488d0d00008000"):
        assert "image+" not in show(op)[0]
    for clobber in ("b1ff", "b512", "480f45ce", "85c0 7402", "eb00"):
        assert "image+" not in show(middle=clobber)[0]


def check_selected_flag_bytes(exe, path):
    # A later XOR changes flags. Keep the exact condition writer PC,
    # and consume only the byte produced there on every path.
    def show(op, read="32"):
        target = bytes.fromhex("8b01 01d0 4401c0 4401c8 " + read + "442428 c3")
        caller = bytearray.fromhex("4883ec28 4889d9 89f2 4189f8 4589e1 " + op)
        pc = 0x1010 + len(caller)
        caller += direct(0xe8, pc, 0x1000) + bytes.fromhex("4883c428 c3")
        data, starts = program([target, caller])
        assert starts == [0x1000, 0x1010]
        struct.pack_into("<I", data, 0x98+16, 0x1010)
        path.write_bytes(data)
        ask = f"explain call:rva:{pc:x} 1"
        a, b, asm, c = run(exe, path, [ask, "explain entry 32", "function-asm entry 32", ask],
                            mode="--session-compact")
        assert text(a) == text(c)
        return text(a), text(b), asm["lines"]

    prep = "85c0 0f95442420 31c0"
    one, body, asm = show(prep)
    assert one.endswith("mem8[rsp+32]=setnz@+0x1021)"), one
    assert "mem8[rsp+32]=(eax != 0)" in body and "eax=0" in body
    assert any(row["rva"] == 0x1021 and "setnz" in row["text"] for row in asm), asm
    assert "setl@+0x101f" in show("0f9c442420 90")[0]
    for read in ("6603", "03"):
        assert "sub_1000(" not in show(prep, read)[0]
        assert "sub_1000(" not in show("c744242001000000 " + prep, read)[0]
    for invalid in ("85c0 7405 0f95442420 31c0", "85c0 0f95442421 31c0",
                    "85c0 640f95442420 31c0", "85c0 670f95442420 31c0"):
        v = show(invalid)[0]
        assert "sub_1000(" not in v and "setnz@" not in v, v
    replaced = show(prep + " c644242001")[0]
    assert "setnz@" not in replaced and "mem8[rsp+32]=1" in replaced, replaced

    # The operand grew, but the call and its use still fit on one row.
    target = bytes.fromhex("8b01 01d0 4401c0 4401c8 03442428 32442430 03442438 c3")
    caller = bytearray.fromhex("4883ec38 4889d9 89f2 4189f8 4589e1 85c0 0f95442428 89442420 c744243001000000 31c0")
    pc = 0x1020 + len(caller)
    caller += direct(0xe8, pc, 0x1000) + bytes.fromhex("85c0 7406 488b12 488913 31c0 4883c438 c3")
    data, starts = program([target, caller])
    assert starts == [0x1000, 0x1020]
    struct.pack_into("<I", data, 0x98+16, 0x1020)
    path.write_bytes(data)
    a, b = run(exe, path, [f"explain call:rva:{pc:x} 1", "explain entry 32"], mode="--session-compact")
    assert text(a).startswith("if sub_1000(") and text(a).endswith(").eax {"), text(a)
    assert "mem8[rsp+40]=setnz@+0x1031" in text(a) and "if sub_1000(" in text(b)
    assert "mem32[rsp+48]=1" in text(a)


def check_open_copies(exe, path):
    # A possible returned object keeps the layout open. Quote only the
    # observed part of each input register, preserving clobbers and joins.
    for store, move, clobber, inputs in (
            ("488911", "4c89e2", "", "rcx=rbx,rdx=r12"),
            ("8911", "4c89e2", "", "rcx=rbx,edx=r12d"),
            ("668911", "4c89e2", "", "rcx=rbx,dx=r12w"),
            ("8811", "4c89e2", "", "rcx=rbx,dl=r12b"),
            ("488911", "4489e2", "", "rcx=rbx,rdx=u32(r12d)"),
            ("488911", "4c89e2", "41b401", "rcx=rbx"),
            ("488911", "4c89e2", "4d0f45e7", "rcx=rbx"),
            ("488911", "4c89e2", "b504", "rdx=r12"),
            ("488911", "4c89e2", "85c0 7402", "")):
        target = bytes.fromhex(store + " 4889c8 c3")
        caller = bytearray.fromhex("4883ec28 4889d9 " + move + " " + clobber + " 89c5")
        pc = 0x1010 + len(caller)
        caller += direct(0xe8, pc, 0x1000) + bytes.fromhex("4883c428 c3")
        data, starts = program([target, caller])
        assert starts == [0x1000, 0x1010]
        struct.pack_into("<I", data, 0x98 + 16, 0x1010)
        path.write_bytes(data)
        one = f"explain call:rva:{pc:x} 1"
        a, b, again = run(exe, path, [one, "explain entry 24", one], mode="--session-compact")
        expected = "call +0x1000" + (f" [in {inputs}]" if inputs else "")
        assert text(a) == text(again) == expected, (store, move, clobber, a)
        assert "sub_1000(" not in text(b) and "rcx=rbx" in text(b), b


def check_selected_copies(exe, path):
    # The full function needs the RCX assignment after the call. The
    # selected row can still answer a question about its actual value.
    target = bytes.fromhex("4885c9 7404 8b4158 c3 31c0 c3")
    for setup, middle, want in (
            ("4c89e1", "4489442430", "r12"),
            ("4489e1", "", "u32(r12d)"),
            ("4c89e1", "488901", "r12"),
            ("4c89e1", "41b401", "rcx"),       # R12B
            ("4c89e1", "4589ec", "rcx"),       # R12D
            ("4c89e1", "4d0f45e7", "rcx"),     # CMOV
            ("4c89e1", "b102", "rcx"),         # CL
            ("4c89e1", "4885c0 7402", "rcx"),  # alternate predecessor
            ("4889c1", "b407", "rcx"),         # AH
            ("4889c1", "f7e3", "rcx"),         # implicit EAX
            ("4889d1", "99", "entry.rdx"),     # preserved entry, clobbered RDX
            ("4889e1", "", "rcx"),
            # A load or address before the displayed row still identifies
            # the argument. Mark the physical point if a dependency changed.
            ("488b4e10", "", "rcx=[rsi+16]"),
            ("488b4e10", "48891e", "rcx=[rsi+16]"),
            ("488b4e10", "48895e10", "rcx=[rsi+16]@+0x1014"),
            ("488b4e10", "48895e17", "rcx=[rsi+16]@+0x1014"),
            ("488b4e10", "48895e18", "rcx=[rsi+16]"),
            ("488b4e10", "488918", "rcx=[rsi+16]@+0x1014"),
            ("488b4c2430", "c7442428 07000000", "rcx=[rsp+48]"),
            ("488d09", "", "rcx"),
            ("488b4c2430", "c7442434 07000000", "rcx=[rsp+48]@+0x1014"),
            ("488b4e10", "48ffce", "rcx=[rsi+16]@+0x1014"),
            ("488b4e10", "488b3e", "rcx=[rsi+16]"),
            ("488b4910", "", "rcx=[rcx+16]@+0x1014"),
            ("488d4cc608", "", "rcx=rsi+rax*8+8"),
            ("488d4cc608", "b402", "rcx=rsi+rax*8+8@+0x1014"),
            ("488b4c2430", "", "rcx=[rsp+48]"),
            ("480fbece", "", "rcx=i8(sil)"),
            ("0fb64e01", "", "ecx=u8([rsi+1])"),
            ("48634e04", "", "rcx=i32([rsi+4])"),
            ("8b4e04", "", "ecx=[rsi+4]"),
            ("488b4e10", "b101", "rcx"),
            ("488b4e10", "85c0 7402", "rcx=[rsi+16]@+0x1014"),
            ("488b4e10", "85c0 7402 b101", "rcx"),  # partial write on one arm
            ("488b4e10", "85c0 7402 ff13", "rcx"),  # call on one arm
            ("488b4e10", "85c0 7404 488b4e10", "rcx"),  # distinct reads
            ("85c0 7404 488b4e10", "", "rcx"),  # bypass the only load
            ("488b4e10", "85c0 7403 48ffce", "rcx=[rsi+16]@+0x1014"),
            ("488b4e10", "ffcb 75fc", "rcx=[rsi+16]@+0x1014"),
            ("488b4e10", "e2fe", "rcx"),  # loop decrements RCX
            ("488b4e10", "90 " * 20, "rcx=[rsi+16]@+0x1014"),
            ("488b4e10", "ff13", "rcx"),
            ("67488b4e10", "", "rcx"),
            ("64488b4e18", "", "rcx")):
        caller = bytearray.fromhex("4883ec28 " + setup + " " + middle + " 89c5")
        pc = 0x1010 + len(caller)
        caller += direct(0xe8, pc, 0x1000) + bytes.fromhex("0301 4883c428 c3")
        data, starts = program([target, caller])
        assert starts == [0x1000, 0x1010]
        struct.pack_into("<I", data, 0x98 + 16, 0x1010)
        path.write_bytes(data)
        one = f"explain call:rva:{pc:x} 1"
        a, b, c = run(exe, path, [one, "explain entry 32", one], mode="--session-compact")
        assert text(a) == text(c) == f"sub_1000({want})", (setup, middle, a, c)
        assert "sub_1000(rcx)" in text(b) and "eax+=[rcx]" in text(b), b

    # The writer can follow the consumer in address order. A conditional
    # detour also reaches the call directly and must not inherit that load.
    for branch, want in (("eb0e", "rcx=[rsi+16]@+0x1024"), ("85c0 750e", "rcx")):
        caller = bytearray.fromhex("4883ec28 " + branch + " 89c5")
        pc = 0x1010 + len(caller)
        caller += direct(0xe8, pc, 0x1000) + bytes.fromhex("0301 4883c428 c3 488b4e10 ebec")
        data, _ = program([target, caller])
        struct.pack_into("<I", data, 0x98 + 16, 0x1010)
        path.write_bytes(data)
        one = f"explain call:rva:{pc:x} 1"
        a, b, c = run(exe, path, [one, "explain entry 32", one], mode="--session-compact")
        assert text(a) == text(c) == f"sub_1000({want})", (branch, a, c)
        assert "sub_1000(rcx)" in text(b) and "rcx=[rsi+16]" in text(b), b


def check_cross_calls(exe, path):
    # Every function has an exact runtime extent. Jump from the first
    # window to an assignment group in the second (or ninth) window.
    leaf = bytes.fromhex("8b01 0302 4401c0 4401c8 03442428 c3")
    start = bytes.fromhex("4883ec38") + b"\x90"*14
    put = bytes.fromhex("41b827000000 4889da 4889f1 41b908000000 c74424200c000000")
    end = bytes.fromhex("4883c438 c3")
    entry = 0x1010

    def view(write="", bypass=0, second=False, pending=False, padding=4300, table=False):
        body = bytearray(start)
        if second:
            body += bytes.fromhex("85db 0f85") + bytes(4)
        body += bytes.fromhex(write)
        if table:
            # The default arm, containing the padding, is reachable.
            # Another case branches straight to the distant call group.
            body += bytes.fromhex("8b01 83f803 7712 89c0 4c8d1d")
            body += struct.pack("<i", 0x3018-entry-len(body)-4)
            body += bytes.fromhex("49630483 4c01d8 ffe0")
            here = entry + len(body)
        else:
            body += bytes.fromhex("85db 0f84") + bytes(4)
            jump = len(body)
        if pending:
            body += bytes.fromhex("75 02 ff e0")
        body += b"\x90"*padding
        target = entry + len(body)
        if not table:
            struct.pack_into("<i", body, jump-4, target+bypass-entry-jump)
        if second:
            struct.pack_into("<i", body, len(start)+4, target-entry-len(start)-8)
        pc = target + len(put)
        body += put + direct(0xe8, pc, 0x1000) + end
        data, entries = program([leaf, body])
        assert entries[1] == entry
        struct.pack_into("<I", data, 0x98+16, entry)
        if table:
            cases = [here+12, here+28, here+40, target+bypass]
            data += struct.pack("<4i", *(ip-0x3018 for ip in cases))
            struct.pack_into("<III", data, 0x98+240+40+8, 40, 0x3000, 40)
        path.write_bytes(data)
        ask = f"explain call:rva:{pc:x} 1"
        one, tail, _, two = run(exe, path, [ask, "next", "explain entry", ask], mode="--session-compact")
        assert text(one) == text(two) and tail["lines"][0]["rva"] == pc+5, (one, tail, two)
        return text(one)

    complete = "sub_1000(rsi,rdx=rbx,39,8,mem32[rsp+32]=12)"
    for table in (False, True):
        assert complete in view(table=table)
        # An alternate edge can skip the constant without changing the
        # physical argument register. The label still has to survive.
        partial = view(bypass=6, table=table)
        assert "r8d,8,mem32[rsp+32]=12)" in partial and "39" not in partial, partial
        for write in ("c744242809000000", "f30f10d0"):
            assert "sub_1000(" not in view(write, table=table)
    assert complete in view(second=True)
    assert complete in view(padding=33000)
    assert "sub_1000(" not in view("c744242809000000", second=True)
    assert "sub_1000(" not in view(pending=True)


def check_peer_save(exe, path):
    # This callee has no incoming stack reads. Its last register remains
    # open at an unrelated call. Require separate matching callers and a
    # paired save at every competing first stack slot.
    def view(reload="488b4c2420", save="48894c2420", other="", extra=False, peers=2, fifth=""):
        child = bytes.fromhex("4883ec28 8b01 0302 4401c0 85c0 7406 ff1520000000 " + fifth + " 4883c428 c3")
        frame = bytes.fromhex("4883ec38")
        end = bytes.fromhex("4883c438 c3")
        put = bytes.fromhex("41b815000000 4889da 4889f1")
        parts = [child]

        def add(front, tail=b""):
            base = 0x1000 + sum((len(v)+15)//16*16 for v in parts)
            pc = base + len(front)
            parts.append(front + direct(0xe8, pc, 0x1000) + tail + end)
            return pc

        probe = add(frame + bytes.fromhex(other + " 4889c2 4889f1 " + save), bytes.fromhex(reload))
        for _ in range(peers):
            add(frame + bytes.fromhex("ff1520000000") + put)
        if extra:
            add(frame + bytes.fromhex("4889c2 4889f1 48894c2420"))
        front = frame + b"\x90"*12 + bytes.fromhex("85db 0f84") + struct.pack("<i", 4360) + b"\x90"*4360
        pc = add(front + put)
        data, entries = program(parts)
        struct.pack_into("<I", data, 0x98+16, entries[-1])
        path.write_bytes(data)
        asks = [f"explain call:rva:{k:x} 1" for k in (pc, probe, pc)]
        a, b, c = run(exe, path, asks, mode="--session-compact")
        assert text(a) == text(c) and "sub_1000(" not in text(b), (a, b, c)
        return text(a)

    assert "sub_1000(rsi,rdx=rbx,21)" in view()
    for opts in (dict(reload=""), dict(reload="488b542420"), dict(reload="8b4c2420"),
                 dict(save="4889542420"), dict(save="48894c2420 90"), dict(other="41b909000000"),
                 dict(extra=True), dict(peers=1), dict(fifth="03442450")):
        line = view(**opts)
        assert "sub_1000(" not in line, (opts, line)


def check_window_literals(exe, path):
    # A branch in another window can bypass a local setter. Opening
    # the call first must agree with revisiting it after the entry.
    def view(bypass=False, between="89 7c 24 30", late=False, open_window=0):
        leaf = bytes.fromhex("48 83 ec 28 8b 01 03 02 44 01 c0 74 06 ff 15 20000000 48 83 c4 28 c3")
        base = 0x1020
        caller = bytearray.fromhex("48 83 ec 38 85 db")
        branch = base + len(caller)
        caller += b'\x00' * 6
        if open_window:
            caller += bytes.fromhex("75 02 ff e0")
        caller += b'\x90' * (open_window or 4300)
        if late:
            for i in range(300):
                caller += bytes.fromhex("41 b8 08000000 89 7c 24 30")
                caller += direct(0xe8, base+len(caller), 0x1000)
        start = base + len(caller)
        caller += bytes.fromhex("41 b8 27000000 " + between)
        pc = base + len(caller)
        caller += direct(0xe8, pc, 0x1000) + bytes.fromhex("48 83 c4 38 c3")
        caller[branch-base:branch-base+6] = b"\x0f\x84" + struct.pack("<i", (start+6 if bypass else start)-branch-6)
        data, _ = program([leaf, caller])
        struct.pack_into("<I", data, 0x98+16, base)
        path.write_bytes(data)
        ask = f"explain call:rva:{pc:x} 1"
        if open_window:
            row, tail, _, repeat = run(exe, path, [ask, "next", "explain entry", ask], mode="--session-compact")
            assert text(row) == text(repeat) and "partial: unresolved indirect jump" in row["scope"], row
            assert tail["lines"][0]["rva"] == pc+5, tail
            return text(row)
        row, _, repeat = run(exe, path, [ask, "explain entry", ask], mode="--session-compact")
        assert text(row) == text(repeat)
        return text(row)

    for late in (False, True):
        assert view(late=late) == "call +0x1000 [in r8d=39]"
        assert "r8d=39" not in view(True, late=late)
    for op in ("41 b0 04", "45 0f 44 c1", "ff d3", "45 87 c1"):
        assert "r8d=39" not in view(between=op)

    # Both sides of a rendering boundary retain the same local quote.
    # A possible indirect bypass prevents a global value claim. A known
    # branch to the middle of the setup vetoes even that local quote.
    for padding in (4088, 4089, 4090, 4300):
        setter = 0x1030+padding
        assert view(open_window=padding) == f"call +0x1000 [path mov r8d,39@+0x{setter:x}]"
        assert view(True, open_window=padding) == "call +0x1000"
    for op in ("41 b0 04", "45 0f 44 c1", "ff d3"):
        assert "[path " not in view(between=op, open_window=4089)


def check_late_calls(exe, path):
    # Earlier successes in the same function must not displace a later
    # verified call. A known target still needs each site's own checks.
    entry = 0x1020
    leaf = bytes.fromhex("48 89 c8 48 01 d0 c3")
    later = bytes.fromhex("8b442428 0301 03c2 4401c0 4401c8 c3")
    caller = bytearray.fromhex("48 83 ec 38")
    sites = []
    for i in range(302):
        if i == 298:
            # This target first appears after the normal site budget.
            caller += bytes.fromhex("c7442420 07000000 41b803000000 41b902000000")
        if i == 299:
            caller += bytes.fromhex("41 b8 07000000")
        if i == 300:
            caller += bytes.fromhex("c7 44 24 20 02000000")
        caller += bytes.fromhex("48 89 da 48 89 f1")
        sites.append(entry + len(caller))
        caller += direct(0xe8, sites[-1], 0x1010 if i == 298 else 0x1000)
    caller += bytes.fromhex("48 83 c4 38 c3")
    data, _ = program([leaf, later, caller])
    struct.pack_into("<I", data, 0x98 + 16, entry)
    path.write_bytes(data)
    queries = [f"explain call:rva:{sites[i]:x} 1" for i in (301, 300, 299, 256, 255, 301, 298)]
    rows = [text(v) for v in run(exe, path, queries, mode="--session-compact")]
    assert rows[0] == rows[3] == rows[4] == rows[5] == "sub_1000(rcx=rsi,rdx=rbx)", rows
    assert "mem32[rsp+32]=2" in rows[1] and "r8d=7" in rows[2], rows
    assert all("sub_1000(" not in v for v in rows[1:3]), rows
    assert "sub_1010(" in rows[6] and "7" in rows[6], rows[6]


def check_mixed_call_budget(exe, path):
    # A long run of partial calls must neither hide the other independent
    # owner in the peer scan nor displace the fresh call to a second target.
    partial = bytes.fromhex("8b01 03c2 85d2 7406 ff2500010000 c3")
    single = bytes.fromhex("89c8 85c9 7406 ff2500010000 c3")
    pair = bytes.fromhex("4889d9 ba04000000")
    frame = bytes.fromhex("4883ec28")
    leave = bytes.fromhex("4883c428 c3")
    for peer_first in (False, True):
        start = 0x1040 if peer_first else 0x1020
        caller = bytearray(frame)
        for _ in range(266):
            caller += pair
            site = start + len(caller)
            caller += direct(0xe8, site, 0x1000)
        caller += bytes.fromhex("b905000000")
        last = start + len(caller)
        caller += direct(0xe8, last, 0x1010) + leave
        peer = frame + pair
        peer_entry = 0x1020 if peer_first else start + (len(caller) + 15) // 16 * 16
        peer += direct(0xe8, peer_entry + len(peer), 0x1000) + leave
        order = [peer, caller] if peer_first else [caller, peer]
        data, entries = program([partial, single, *order])
        assert entries[2:] == ([peer_entry, start] if peer_first else [start, peer_entry])
        struct.pack_into("<I", data, 0x98 + 16, start)
        path.write_bytes(data)
        commands = [f"explain call:rva:{pc:x} 1" for pc in (site, last)]
        rows = [text(r) for r in run(exe, path, commands, mode="--session-compact")]
        assert rows == ["sub_1000(rcx=rbx,edx=4)", "sub_1010(ecx=5)"], rows


def check_repeated_call_window(exe, path):
    # Each arm passes a three-byte local buffer. A shared continuation
    # outside the last rendering window either kills R8 or reads it on
    # just one path. Both decisions must hold beyond 256 calls.
    leaf = bytes.fromhex("48 83 ec 28 0f b6 02 03 01 44 01 c0 74 06 ff 15 20000000 48 83 c4 28 c3")
    frame = bytes.fromhex("48 83 ec 48")
    end = bytes.fromhex("48 83 c4 48 c3")
    peer = frame + bytes.fromhex("ff 15 10000000 41 b8 03000000 48 89 f2 48 89 d9")
    peer += direct(0xe8, 0x1020+len(peer), 0x1000) + end
    entry = 0x1040
    for reads in (False, True):
        use = bytes.fromhex("85 ff 74 03 44 89 c0") if reads else b""
        join = entry + len(frame) + 2
        prefix = frame + bytes([0xeb, len(use)+len(end)]) + use + end
        caller = bytearray(prefix)
        for i in range(540):
            setup = bytes.fromhex("48 8d 54 24 38 41 b8 03000000 48 89 d9 c6 44 24 3a 04")
            if i % 2:
                # The earlier ECX write only stages bytes in the buffer.
                setup = bytes.fromhex("b9 34120000 66 89 4c 24 38") + setup
            caller += b"\x81\xff" + struct.pack("<I", i) + bytes([0x74, 2, 0xeb, len(setup)+10])
            caller += setup
            site = entry + len(caller)
            caller += direct(0xe8, site, 0x1000) + direct(0xe9, site+5, join)
        caller += direct(0xe9, entry + len(caller), join)
        data, locations = program([leaf, peer, caller])
        assert locations == [0x1000, 0x1020, entry], locations
        struct.pack_into("<I", data, 0x98 + 16, entry)
        path.write_bytes(data)
        line = "sub_1000(rbx,rdx," + ("r8d" if reads else "3") + ")"
        first, second = run(exe, path, ["explain 1040 1800", "explain 1040 4096 1800"], mode="--session-compact")
        lines = text(first).splitlines() + text(second).splitlines()
        assert first["limited"] and not second["limited"], len(lines)
        assert lines.count(line) == 540 and lines[-3] == line, (lines.count(line), lines[-10:])
        assert ("r8d=3" in lines[-8:]) == reads, lines[-10:]
        query = f"explain 1040 1 {len(lines)-3}"
        focused, raw, again = run(exe, path, [query, "asm @1 1", query], mode="--session-compact")
        assert text(focused) == text(again) == line, (focused, again)
        assert focused["lines"][0]["rva"] == raw["lines"][0]["rva"] == site, (focused, raw)


def check_stack_immediates(exe, path):
    # Size-optimized Win64 code often spells a register literal as
    # PUSH imm8/imm32 and POP r64. Query both sides of the assembly
    # view to check that value propagation preserves the real bytes.
    def pair(setup, target="4889c8 4801d0 c3", register="rdx", after=""):
        leaf = bytes.fromhex(target)
        start = 0x1000 + ((len(leaf) + 15) & ~15)
        prefix = bytes.fromhex("4883ec38 " + setup)
        pc = start + len(prefix)
        caller = prefix + direct(0xe8, pc, 0x1000) + bytes.fromhex(after + " 4883c438 c3")
        data, locations = program([leaf, caller])
        assert locations[-1] == start
        struct.pack_into("<I", data, 0x98 + 16, start)
        path.write_bytes(data)
        focused = f"explain call:rva:{pc:x} 1"
        full = f"explain rva:{start:x} 64"
        first, body, origin, assembly, repeat, again = run(exe, path, [
            focused, full, f"origin rva:{pc:x},{register}", f"function-asm rva:{start:x} 64",
            focused, full])
        assert first == repeat and body == again
        assert any(line["rva"] == pc for line in assembly["lines"])
        return tuple(map(text, (first, body, origin, assembly)))

    for setup, literal in (("6a01 5a", "1"), ("6a80 5a", "0xffffffffffffff80"),
                           ("6880000000 5a", "128"), ("6800000080 5a", "0xffffffff80000000")):
        focused, body, origin, assembly = pair(setup)
        assert focused == f"sub_1000(entry.rcx,{literal})", focused
        assert "pop rdx\nstack store: push " in origin, origin
        assert "push " in assembly and "pop rdx" in assembly, assembly
    assert pair("6a20 31c9 5a")[0] == "sub_1000(0,32)"
    assert pair("6a30 5a ffca")[0] == "sub_1000(entry.rcx,47)"
    assert "mov ecx, 0x01" in pair("b901000000 51 5a")[2]
    assert "stack store: mov [rsp], rax" in pair("6a30 48890424 5a")[2]
    assert "stack store: push 0x30" in pair("6a30 5a 488b5424f8")[2]
    # Alternate entries, stack-sensitive instructions and partial writes
    # must prevent a literal from reaching the focused call.
    for setup in ("85c0 7402 6a30 5a", "6a30 48890424 5a", "6a30 488d4c2420 5a",
                  "666a30 665a", "6a30 5c", "6a30 9c 5a", "6a30 5a b201", "6a30 5a 31d2"):
        shown = pair(setup)[0]
        assert ",48)" not in shown, (setup, shown)

    setup = "c744242007000000 6a10 4159 6a0b 4158 6a0d 5a 6a01 59"
    focused, body, origin, assembly = pair(setup, "8b442428 0301 03c2 4401c0 4401c8 c3")
    assert focused == "sub_1000(1,13,11,16,mem32[rsp+32]=7)", focused
    assert "sub_1000(1,13,11,16,u32(7))" in body, body
    assert "push 0x0D" in origin, origin
    assert assembly.count("push ") == 4 and assembly.count("pop ") == 4, assembly

    # Compact bodies can omit a dead temporary, but not a later read of it.
    for op, reg in (("4893", "rbx"), ("4987c0", "r8"), ("4190", "r8d")):
        focused, body, _, assembly = pair("6a01 59", "4889c8 c3", after=op + " 31c0")
        suffix = "eax" if op == "4190" else "rax"
        assert focused == f"{reg}=sub_1000(1).{suffix}", focused
        assert focused in body and "push " not in body and "pop " not in body and "xchg " not in body, body
        assert "push " in assembly and "pop rcx" in assembly and "xchg " in assembly, assembly
        full, = run(exe, path, ["decompile rva:1010 32"])
        assert "push " in text(full) and "xchg " in text(full), text(full)
    live = pair("6a01 59", "4889c8 c3", after="4889c8")[1]
    assert "push 1\npop rcx" in live and "rax=rcx" in live, live
    # Keeping the old destination in RAX, swapping with memory, and
    # partial exchanges all need both writes to remain visible.
    for after in ("4893", "4893 4801d8", "48870424 31c0", "86f8 31c0", "4894 31c0", "4887da 31c0"):
        focused, body, _, _ = pair("6a30 5a", after=after)
        assert "xchg " in body and "=sub_1000" not in focused, (after, focused, body)
    shown = pair(setup, "8b442428 0301 03c2 4401c0 4401c8 c3", after="31d2")[1]
    assert "push " not in shown and "pop " not in shown and "sub_1000(1,13,11,16," in shown, shown


def check_register_transfers(exe, path):
    def probe(target, setup=""):
        leaf = bytes.fromhex(target)
        start = 0x1000 + ((len(leaf) + 15) & ~15)
        prefix = bytes.fromhex("4883ec28 " + setup)
        pc = start + len(prefix)
        data, _ = program([leaf, prefix + direct(0xe8, pc, 0x1000) + bytes.fromhex("4883c428 c3")])
        struct.pack_into("<I", data, 0x98 + 16, start)
        path.write_bytes(data)
        row, = run(exe, path, [f"explain call:rva:{pc:x} 1"], mode="--session-compact")
        return text(row)

    # Moving a value is not consumption. Both sides of an exchange
    # retain their origins, with independent 32-bit zero extensions.
    assert probe("4892 4889c8 c3") == "sub_1000(entry.rcx)"
    assert probe("92 89c8 c3") == "sub_1000(entry.ecx)"
    assert probe("4892 4801c8 c3") == "sub_1000(entry.rcx,entry.rdx)"
    assert probe("92 4801c8 c3") == "sub_1000(entry.rcx,entry.edx)"
    assert probe("4887d1 4889d0 4801c8 c3") == "sub_1000(entry.rcx,entry.rdx)"
    assert probe("4c87c2 4889c8 4801d0 4c01c0 c3", "41b807000000 ba04000000") == (
        "sub_1000(entry.rcx,edx=4,7)")
    assert probe("488712 4889c8 c3") == "sub_1000(entry.rcx,entry.rdx)"
    assert probe("4891 c3") == "sub_1000(entry.rcx)"
    assert "sub_1000(" not in probe("4889c8 4991 c3")
    assert probe("4891 488910 c3") == "call +0x1000 [in rcx=entry.rcx,rdx=entry.rdx]"
    # A saturated OR doesn't need the old destination. A memory bit
    # string uses the full index, even when a register test wraps it.
    assert probe("4883caff 4889c8 c3") == "sub_1000(entry.rcx)"
    assert probe("4883cafe 4889c8 c3") == "sub_1000(entry.rcx,entry.rdx)"
    assert probe("89c8 0fa3d0 0f92c0 c3", "b201") == "sub_1000(entry.ecx,dl=1)"
    assert "sub_1000(entry.rcx,edx)" in probe("89c8 0fa311 0f92c0 c3", "b201")
    broadcast = "660f6eca 660f60c9 660f61c9 660f70c9{} 660fd609 c3"
    assert probe(broadcast.format("00"), "b208") == "sub_1000(entry.rcx,dl=8)"
    assert "sub_1000(entry.rcx,dx)" in probe(broadcast.format("55"), "b208")
    # The only use of R8 is guarded by an impossible fallthrough in
    # the first case. A partial update invalidates the zero proof.
    guard = "4889c8 4831c9 {} 4885c9 7403 4c01c0 4801d0 c3"
    assert probe(guard.format("")) == "sub_1000(entry.rcx,entry.rdx)"
    assert probe(guard.format("80c101")) == "sub_1000(entry.rcx,entry.rdx,entry.r8)"

    # The consumer of the third argument may be behind two transfers.
    # A simple leaf reads the displaced register. Merely moving it to
    # another ordinal or replacing it first supplies no such evidence.
    def relay(leaf="8b01 c3", transfer="4889d1", incoming="4c89c2"):
        bodies = [bytes.fromhex(leaf)]
        for before, after, jump in (
            ("53 4883ec20 4889cb " + transfer, "0303 4883c420 5b c3", False),
            ("4531c0", "", True),
            ("53 4883ec20 4889d3 " + incoming, "0303 4883c420 5b c3", False),
            ("4883ec28 4889f9 4889da 4989f0", "4883c428 c3", False),
        ):
            start = 0x1000 + sum((len(body) + 15) & ~15 for body in bodies)
            target = start - ((len(bodies[-1]) + 15) & ~15)
            prefix = bytes.fromhex(before)
            pc = start + len(prefix)
            bodies.append(prefix + direct(0xe9 if jump else 0xe8, pc, target) + bytes.fromhex(after))
        data, locations = program(bodies)
        struct.pack_into("<I", data, 0x98 + 16, locations[-1])
        path.write_bytes(data)
        outer = f"explain call:rva:{pc:x} 1"
        inner = f"explain rva:{locations[1]:x} 8"
        row, nested = run(exe, path, [outer, inner])
        first, repeat = run(exe, path, [inner, outer])
        assert row == repeat and nested == first, (row, repeat, nested, first)
        return text(row)

    assert relay() == "sub_1040(rdi,rdx=rbx,rsi)"
    for wrong in (dict(leaf="31c0 c3"), dict(transfer="31c9"), dict(incoming="31d2")):
        assert "sub_1040(" not in relay(**wrong), wrong


def check_pushed_allocation(exe, path):
    # Separate runtime extents and unwind records. The pushed RAX is
    # an allocation only when its original bytes never supply a read.
    def check(code, unwind="01010100 0102 0000", valid=True, many=False):
        target = bytes.fromhex(code)
        entry = 0x1000 + ((len(target) + 15) & ~15)
        caller = bytes.fromhex("4883ec38 b907000000")
        if many:
            caller += bytes.fromhex("ba02000000 41b803000000 41b904000000 c7442420 05000000")
        caller += direct(0xe8, entry + len(caller), 0x1000) + bytes.fromhex("4883c438 c3")
        data, addresses = program([target, caller])
        assert addresses == [0x1000, entry]
        struct.pack_into("<I", data, 0x98 + 16, entry)
        if unwind:
            info = bytes.fromhex(unwind)
            header = 0x98 + 240 + 40
            table = struct.unpack_from("<I", data, header + 20)[0]
            length = len(data) - table
            struct.pack_into("<I", data, header + 8, length + len(info))
            struct.pack_into("<I", data, header + 16, length + len(info))
            struct.pack_into("<I", data, table + 8, 0x2000 + length)
            data += info
        path.write_bytes(data)
        a, _, b = run(exe, path, ["explain entry", "explain 1000", "explain entry"])
        assert a == b and ("sub_1000(" in text(a)) == valid, (code, unwind, a)
        if many and valid:
            assert ",u32(5))" in text(a) or "mem32[rsp+32]=5" in text(a), a

    body = "50 894c2404 8b442404 59 c3"
    check(body)
    check("50 894c2403 8b442403 4883c408 c3")
    check("50 894c2404 8b442404 03c2 4401c0 4401c8 03442430 59 c3", many=True)
    check("55 50 4889e5 894d04 8b4504 4883c408 5d c3", "01050305 0503 0202 0150 0000")
    check("53 50 894c2404 8b442404 4883c408 5b c3", "01020200 0202 0130")
    for info in ("", "01010100 0112 0000", "01010100 0100 0000", "01010100 0202 0000"):
        check(body, info, valid=False)
    for unsafe in ("50 894c2404 488b0424 59 c3", "50 894c2404 8b442404 58 c3",
                   "50 894c2404 8b442404 59 01c8 c3", "50 894c2404 488d0424 59 c3",
                   "50 85c9 7404 894c2404 8b442404 59 c3", "50 894c2404 8b442403 59 c3",
                   "50 4889e2 894c2404 8b02 59 c3"):
        check(unsafe, valid=False)


def variable_stack(exe, path, probe, guard):
    # RBP is exactly entry RSP - 8. The extent below RBP can vary.
    # The length is rounded to a 16-byte multiple before the page walk.
    def image(helper=probe, *, prep="89c8 4883e0f0", gap="", step="4829c4", before="", tail="",
              patch=(), origin=False, pushed=""):
        helper = bytearray(helper)
        if patch:
            helper[patch[0]] = patch[1]
        target = 0x1000 + (len(helper) + 15) // 16 * 16
        start = "55 53 50 " + pushed if pushed else "55 4883ec40 488d6c2440"
        head = bytes.fromhex(start + " " + prep)
        if step:
            head += direct(0xe8, target + len(head), 0x1000)
        head += bytes.fromhex(" ".join([gap, step, before]))
        if origin:
            store = target + len(head)
            head += bytes.fromhex("c744242007000000 " + tail)
            at = target + len(head)
            head += bytes.fromhex("ffd3")
        else:
            head += bytes.fromhex(("8b4540" if pushed else "8b4530") + " 0301 03c2 4401c0 4401c8")
        body = head + bytes.fromhex("488d6508 5b 5d c3" if pushed else "4889ec 5d c3")
        entry = target + (len(body) + 15) // 16 * 16
        setup = bytes.fromhex("4883ec38 c7442420 09000000 4889d9 ba04000000 41b803000000 41b902000000")
        pc = entry + len(setup)
        caller = setup + direct(0xe8, pc, target) + bytes.fromhex("4883c438 c3")
        data, offsets = program([helper, body, caller])
        assert offsets == [0x1000, target, entry]
        info = "010a0345 0a03 0572 0150 0000"
        if pushed:
            end = len(bytes.fromhex(start))
            info = f"01{end:02x}0405 {end:02x}03 0302 0230 0150"
        append_unwind(data, ["01000000", info, "01040100 04620000"])
        struct.pack_into("<I", data, 0x98+16, entry)
        path.write_bytes(data)
        return (store, at) if origin else (target, pc)

    def match(expected, **case):
        target, pc = image(**case)
        ask = f"explain call:rva:{pc:x} 1"
        first, whole, again = run(exe, path, [ask, "explain entry", ask], mode="--session-compact")
        assert text(first) == text(again), (first, again)
        for item in (first, whole):
            line = text(item)
            assert (f"sub_{target:x}(" in line) == expected, (case, line)
            if expected:
                assert "(rbx,edx=4,3,2,mem32[rsp+32]=9)" in line, line

    align = dict(prep="", gap="4883e4e0", step="")
    match(True)
    match(True, helper=guard)
    match(True, **align)
    match(True, gap="8b19")
    # A copied upper bound is still a bound. The four-byte read at
    # offset 68 can end exactly at entry RSP. One byte more can alias.
    for offset, expected in (("04", True), ("05", False)):
        match(expected, before="4889e3 4883c340 8b43" + offset)
    match(True, before="4c8d5c2440 458b13")
    for instr in ("8b442470", "4889e3 8b4370", "c744247000000000", "488d642440"):
        match(False, before=instr)
    # i = ecx & 127. The allocation is (4*i + 19) & -16.
    # At i = 3 (mod 4) only four bytes remain after 4*i. A dword
    # at +72 can end at entry SP. One more byte cannot be excluded.
    mask = "4189ca 4183e27f "
    size = mask + "428d049513000000 83e0f0"
    base = "4989e3 "
    for bump, limit in (("", 72), ("4589d2 ", 72), ("4183c202 ", 64), ("458d5202 ", 64)):
        for extra in (0, 1):
            access = base + bump + "43895493" + f"{limit+extra:02x}"
            match(not extra, prep=size, before=access)
    for disp in ("48", "49"):
        match(disp == "48", prep=size, before=base + "4f8d5c93" + disp + " 418913")
    last = "4389549348"
    for change in ("4189d2", "41b27f", "4585c0 440f45d2", "41ffc2"):
        match(False, prep=size, before=base + change + " " + last)
    for value in (mask + "428d04950f000000 83e0f0", mask + "428d045513000000 83e0f0",
                  mask + "428d049513000000 2500010000", "4189ca 428d049513000000 83e0f0"):
        match(False, prep=value, before=base + last)

    # A PUSH RAX allocation contains uninitialized bytes. The array
    # ends below the scratch, even when both are addressed indirectly.
    for pushed in ("4889e5", "488d2c24"):
        for access, ok in (("00", True), ("01", False), ("00 8b4500", False), ("00 8b4504", False)):
            match(ok, prep=size, before=base + "43895493" + access, pushed=pushed)

    # A saved copy of the checked amount can survive a new RAX.
    # A clobber of the copy, including CMOV, breaks that identity.
    for gap, ok in (("31c0", True), ("4589c3", False), ("41b301", False),
                    ("85d2 4d0f45d8", False), ("4983c310", False)):
        match(ok, prep=size + " 4989c3", gap=gap, step="4c29dc", before=base + last)
    for test, ok in (("4939c3 770a", True), ("4c39d8 770a", False), ("4939c3 720a", False)):
        guarded = (mask + "4a8d049504000000 4c8d580f " + test +
                   " 49bb 0000000000000000 4983e3f0 4c89d8")
        match(ok, prep=guarded, gap="31c0", step="4c29dc", before=base + last)

    match(True, prep="31c0 488d00 83e0f0")
    match(False, prep="89c8")
    for gap in ("b001", "4883ec08", "85d2 480f45c1", "85d2 0f45c1", "48f7e2"):
        match(False, gap=gap)
    # Changed page step, branch landing, destructive touch or restore.
    for patch in ((19, 8), (14, 24), (25, 1), (len(probe)-2, 0x5a)):
        match(False, patch=patch)

    def spill(expected, tail="c645e401", **case):
        store, pc = image(origin=True, tail=tail, **case)
        ask = f"origin rva:{pc:x},mem32[rsp+32]"
        point = f"origin rva:{pc:x},mem32[rbp-32]"
        first, other, again = run(exe, path, [ask, point, ask], mode="--session-compact")
        assert first["lines"] == again["lines"]
        if expected:
            assert first["lines"] == [{"rva": store, "text": "u32(7)"}], first
        else:
            assert "u32(7)" not in text(first), (case, first)
        # A floor of 64 cannot translate a distinct RBP query by 64.
        assert "u32(7)" not in text(other), (case, other)

    for case in ({}, align, dict(helper=guard)):
        spill(True, **case)
        spill(False, "c645e301", **case)
    for tail in ("c645df01", "c645e401 88442423", "4889dd c645e401", "884600"):
        spill(False, tail)
    spill(False, gap="4889c8")
    spill(False, patch=(25, 1))


def check_stack_probe(exe, path):
    # Win64 stack probes save RCX and RAX during a page walk. The
    # allocation in the unwind table must match the code as well.
    probe = bytes.fromhex("51 50 48 3d 00100000 48 8d 4c 24 18 72 19 48 81 e9 00100000 "
                          "48 83 09 00 48 2d 00100000 48 3d 00100000 77 e7 "
                          "48 29 c1 48 83 09 00 58 59 c3")
    func = bytes.fromhex("b8 28100000") + direct(0xe8, 0x1045, 0x1000) + bytes.fromhex(
        "48 29 c4 89 c8 01 d0 48 81 c4 28100000 c3")
    setup = bytes.fromhex("48 83 ec 28 b9 07000000 ba 09000000")
    caller = setup + direct(0xe8, 0x1060 + len(setup), 0x1040) + bytes.fromhex("48 83 c4 28 c3")
    data, offsets = program([probe, func, caller])
    assert offsets == [0x1000, 0x1040, 0x1060]
    struct.pack_into("<I", data, 0x98 + 16, offsets[-1])
    section = 0x98 + 240 + 40
    size, rva, raw, table = struct.unpack_from("<IIII", data, section + 8)
    info = bytes.fromhex("01 0d 02 00 0d 01 0502")
    struct.pack_into("<III", data, section + 8, size + len(info), rva, raw + len(info))
    struct.pack_into("<I", data, table + 12 + 8, rva + size)
    # Wrong restore, memory mutation, jump into an operand, wrong size.
    for off, byte in ((0, 0), (len(probe)-2, 0x5a), (25, 1), (14, 0x1a), (0x41, 0x30)):
        sample = data + info
        if off:
            sample[0x200 + off] = byte
        path.write_bytes(sample)
        result, first, size = run(exe, path, ["explain 1060", "origin 104d,rcx", "origin 104a,rax"])
        assert ("sub_1040(7,edx=9)" in text(result)) == (off == 0), (off, result)
        assert ("entry rcx" in text(first)) == (off == 0), (off, first)
        assert (size["lines"][0]["rva"] == 0x1040) == (off == 0), (off, size)

    # The caller can have its own stack probe before saving a
    # forwarded argument. It preserves RCX and does not supply the
    # independent prior call. Mutate the helper, unwind size or peer.
    leaf = bytes.fromhex("4883ec28 8b01 85d2 7406 ff1520000000 4883c428 c3")
    head = bytes.fromhex("53 b8 20100000") + direct(0xe8, 0x1066, 0x1000)
    head += bytes.fromhex("4829c4 4889cb ba07000000")
    tail = bytes.fromhex("4881c420100000 5b c3")
    end = bytes.fromhex("4883c428 c3")
    for corrupt, wrong, fresh in ((False, False, True), (True, False, True),
                                  (False, True, True), (False, False, False)):
        body = head + direct(0xe8, 0x1060+len(head), 0x1040) + tail
        peer = bytes.fromhex("4883ec28" + (" ff1510000000" if fresh else "") + " 4889d9 ba08000000")
        peer += direct(0xe8, 0x1090+len(peer), 0x1040)+end
        case, where = program([probe, leaf, body, peer])
        assert where == [0x1000, 0x1040, 0x1060, 0x1090]
        struct.pack_into("<I", case, 0x98+16, where[2])
        size, rva, raw, table = struct.unpack_from("<IIII", case, section+8)
        unwind = bytes.fromhex("010e0300 0e01 0402 0130 0000")
        struct.pack_into("<III", case, section+8, size+len(unwind), rva, raw+len(unwind))
        struct.pack_into("<I", case, table+2*12+8, rva+size)
        if corrupt:
            case[0x200+len(probe)-2] = 0x5a
        if wrong:
            case[0x262] = 0x28
        path.write_bytes(case+unwind)
        row = text(run(exe, path, ["explain 1060 64"])[0])
        assert ("sub_1040(rcx,edx=7)" in row) == (fresh and not wrong and not corrupt), row

    # A thread-limit probe has no pushes. The two scratch registers,
    # the loop edges and the caller's unwind allocation all have to agree.
    # Address the final slot through a biased RBP defined before the SUB.
    guard = bytes.fromhex(
        "4883ec10 4c891424 4c895c2408 4d31db 4c8d542418 4929c2 4d0f42d3 "
        "654c8b1c2510000000 4d39da 7316 664181e200f0 "
        "4d8d9b00f0ffff 41c60300 4d39da 75f0 4c8b1424 4c8b5c2408 4883c410 c3")
    variable_stack(exe, path, probe, guard)
    target = 0x1000 + (len(guard) + 15) // 16 * 16
    head = bytes.fromhex("55 488dac24e0f0ffff b820100000")
    probe_site = target + len(head)
    head += direct(0xe8, probe_site, 0x1000) + bytes.fromhex("4829c4")
    cookie = bytes.fromhex("488b0570000000 4833c4 488985100f0000")
    body = head + cookie + bytes.fromhex(
        "8b85500f0000 0301 03c2 4401c0 4401c8 4881c420100000 5d c3")
    entry = target + (len(body) + 15) // 16 * 16
    setup = bytes.fromhex("4883ec38 c7442420 09000000 4889d9 ba04000000 41b803000000 41b902000000")
    caller = setup + direct(0xe8, entry + len(setup), target) + bytes.fromhex("4883c438 c3")
    data, offsets = program([guard, body, caller])
    assert offsets == [0x1000, target, entry]
    struct.pack_into("<I", data, 0x98 + 16, entry)
    size, rva, raw, table = struct.unpack_from("<IIII", data, section + 8)
    info = bytes([1, len(head + cookie), 3, 0, len(head), 1, 4, 2, 1, 0x50, 0, 0])
    struct.pack_into("<III", data, section + 8, size + len(info), rva, raw + len(info))
    struct.pack_into("<I", data, table + 12 + 8, rva + size)
    for ref, pos, value in (
            ("", 0, 0), ("654c8b1c25", 0, 0x64), ("654c8b1c25", 5, 0x18),
            ("7316", 1, 0x17), ("75f0", 1, 0xf1), ("41c60300", 2, 0x02),
            ("4c8b5c2408", 4, 0), ("4883c410", 3, 8), ("4929c2", 2, 0xc1),
            ("488dac24", 2, 0xa4), ("b820100000", 1, 0x28), ("4833c4", 1, 0x31)):
        sample = data + info
        if ref:
            sample[sample.index(bytes.fromhex(ref), 0x200) + pos] = value
        path.write_bytes(sample)
        reply, source = run(exe, path, [f"explain {entry:x}", f"origin {probe_site+5:x},rcx"])
        assert (f"sub_{target:x}(" in text(reply)) == (not ref), (ref, pos, reply)
        assert ("entry rcx" in text(source)) == (not ref), (ref, pos, source)

    # The last byte belongs to a chained region. A pre-allocation
    # register save and SUB share the same unwind offset in the root.
    early = bytes.fromhex("48895c2408 55 488dac24e0f0ffff b820100000")
    probe_site = target + len(early)
    early += direct(0xe8, probe_site, 0x1000) + bytes.fromhex("4829c4")
    alternate = early + body[len(head):]
    entry = target + (len(alternate) + 15) // 16 * 16
    caller = setup + direct(0xe8, entry + len(setup), target) + bytes.fromhex("4883c438 c3")
    data, _ = program([guard, alternate, caller])
    struct.pack_into("<I", data, 0x98 + 16, entry)
    size, rva, _, table = struct.unpack_from("<IIII", data, section + 8)
    info = bytes([1, len(early + cookie), 5, 0, len(early), 0x34, 6, 2,
                  len(early), 1, 4, 2, 6, 0x50, 0, 0])
    split = target + len(early + cookie) + 6
    primary = struct.pack("<III", target, split, rva + size + 12)
    child = struct.pack("<III", split, target + len(alternate), rva + size + 12 + len(info))
    data[table+12:table+24] = primary + child
    data += info + bytes.fromhex("21000000") + primary
    struct.pack_into("<I", data, 0x98 + 140, size + 12)
    struct.pack_into("<I", data, section + 8, len(data) - table)
    struct.pack_into("<I", data, section + 16, len(data) - table)
    for valid in (True, False):
        sample = bytearray(data)
        if not valid:
            sample[table + size + 12 + 10] ^= 1
        path.write_bytes(sample)
        reply, source = run(exe, path, [f"explain {entry:x}", f"origin {probe_site+5:x},rcx"])
        assert (f"sub_{target:x}(" in text(reply)) == valid, (valid, reply)
        assert ("entry rcx" in text(source)) == valid, (valid, source)


def check_constant_guards(exe, path):
    # A branch chosen by a preserved register can guard the only read
    # of a further input. Check both outcomes and a conflicting join.
    def inspect(assign, test, jump="74", helper="", after=""):
        prologue = bytes.fromhex("57 4883ec20 8b442450 0301 03c2 4401c0 4401c8 " + assign)
        call = direct(0xe8, 0x1000 + len(prologue), 0x1050) if helper else b""
        done = bytes.fromhex("4883c420 5f c3")
        guard = bytes.fromhex(after + " eb01 90 " + test + " " + jump + "06")
        target = prologue + call + guard + done + bytes.fromhex("8b442458") + done
        parts = [target.ljust(80, b"\xcc")]
        if helper:
            parts.append(bytes.fromhex(helper))
        setup = "c7442420 07000000 4889d9 ba04000000 41b803000000 41b902000000"
        return pe_call(exe, path, parts, setup, slots=(0x1000, 0x1060 if helper else 0x1050), frame=0x38)

    for put, use, jump, helper, more in (
            ("40b701", "4084ff", "74", "", ""),
            ("40b701", "4080ff00", "74", "31c0 c3", ""),
            ("bf00000000", "85ff", "75", "", ""),
            ("40b7ff", "84c0", "74", "", "4088f8"),
            ("85d2 7405 40b701 eb03 40b702", "4084ff", "74", "", "")):
        result = inspect(put, use, jump, helper, more)
        assert "sub_1000(" in result and "mem32[rsp+32]" in result, (put, result)
    for put, use, jump, helper, more in (
            ("40b700", "4084ff", "74", "", ""),
            ("40b701", "4084ff", "75", "", ""),
            ("40b701", "4084ff", "74", "", "408a39"),
            ("40b701", "4084ff", "74", "", "0f45f9"),
            ("bf00010000 40b700", "85ff", "75", "", ""),
            ("b801000000", "84e4", "74", "", ""),
            ("41b201", "4584d2", "74", "4531d2 c3", ""),
            ("85d2 7405 40b701 eb03 40b700", "4084ff", "74", "", ""),
            ("85d2 7405 40b700 eb03 40b701", "4084ff", "74", "", "")):
        result = inspect(put, use, jump, helper, more)
        assert "sub_1000(" not in result, (put, result)


def check_trial_shrink(exe, path):
    # An opaque call can keep the final register open. A conditional
    # R8 use in a disjoint block is infeasible only on the zero path.
    def read(flag, calls):
        pre = "4883ec28 8b01 0302 85c0 750c "
        cold = flag + " 85c0 7403 410300 eb09 4531c0 ff1570010000 "
        target = bytes.fromhex(pre + cold + "31c0 4883c428 c3")
        parts = [target]
        for k in calls:
            pc = program(parts + [b"\xc3"])[1][-1]
            front = bytes.fromhex("4883ec28 4889d9 4889fa " + ("4989f0" if k == 3 else ""))
            parts.append(front + direct(0xe8, pc + len(front), 0x1000) + bytes.fromhex("4883c428 c3"))
        data, offsets = program(parts)
        struct.pack_into("<I", data, 0x98 + 16, offsets[1])
        path.write_bytes(data)
        return text(run(exe, path, [f"explain {offsets[1]:x}"])[0])
    for k in ((2,), (2, 2), (2, 2, 3)):
        for op in ("31c0 90", "8b01 90", "0fb6c2"):
            row = read(op, k)
            assert ("sub_1000(" in row) == (op == "31c0 90" and k == (2, 2)), (op, k, row)


def check_joined_kills(exe, path):
    # The branch after the join chooses two different ways to kill EDX.
    # A partial/conditional overwrite, address, or implicit read on just
    # one branch must keep the extra argument live.
    def view(other):
        first = bytes.fromhex("85 c9 75 03 31 c0 c3")
        first += bytes.fromhex("85 c9 74 01 90") * 46
        first += bytes.fromhex("f6 c1 01 74 02 31 d2 f6 c1 02")
        arm = bytes.fromhex(other)
        leaf = first + bytes([0x75, len(arm)+2]) + arm + bytes.fromhex("eb 02 31 d2")
        leaf += bytes.fromhex("89 c8 c3")
        entry = 0x1000 + (len(leaf)+15)//16*16
        return pe_call(exe, path, [leaf], "b9 09000000", slots=(0x1000, entry))
    for op in ("ba 04000000", "31 d2", "b2 01 01 d1", "0f 44 d1 01 d1", "8b 0a", "89 c8 f7 f1"):
        out = view(op)
        if op in ("ba 04000000", "31 d2"):
            assert "sub_1000(9)" in out, out
        else:
            assert ("sub_1000(9,rdx)" if op == "8b 0a" else "sub_1000(9,edx)") in out, out

    # Many joins differ in EDX on arrival. Both arms replace it before
    # use. Replaying all those continuations used to exhaust the probe.
    group = bytes.fromhex("89 ca f6 c1 01 74 02 31 d2 f6 c1 02")
    group += bytes.fromhex("8d 41 08 8d 40 08 89 c0") * 2
    group += bytes.fromhex("75 04 31 d2 eb 02 89 ca")
    leaf = bytes.fromhex("85 c9 75 03 31 c0 c3") + group * 39 + bytes.fromhex("89 c8 c3")
    entry = 0x1000 + (len(leaf)+15)//16*16
    out = pe_call(exe, path, [leaf], "b9 09000000", slots=(0x1000, entry))
    assert "sub_1000(9)" in out, out


def check_long_joins(exe, path):
    # Neither the first 40 states nor the short retry reaches the
    # return. A late read can add a position or invalidate the prefix.
    step = bytes.fromhex("85 c9 74 01 90 90 90 90 90")

    def inspect(head, count, tail):
        leaf = bytes.fromhex(head) + step*count + bytes.fromhex(tail)
        entry = 0x1000 + (len(leaf)+15)//16*16
        return pe_call(exe, path, [leaf], "b9 07000000", slots=(0x1000, entry))

    for count in (190, 241):
        for tail, expected in (("89 c8 c3", "sub_1000(7)"), ("8b 02 c3", "sub_1000(7,rdx)"),
                               ("8b 44 24 28 c3", None), ("0f", None)):
            out = inspect("85 c9", count, tail)
            assert (expected in out if expected else "sub_1000(" not in out), (count, tail, out)
    assert "sub_1000(" not in inspect("85 c9", 272, "8b 44 24 28 c3")

    # One arm forwards R8D and the other supplies zero. A later use,
    # unlike a full overwrite, must retain R8D in either branch order.
    for branch in ("74 04 31 d2 eb 03 44 89 c2", "74 05 44 89 c2 eb 02 31 d2"):
        for tail, expected in (("89 d0 c3", "sub_1000(7,edx,r8d)"),
                               ("31 d2 89 d0 c3", "sub_1000(7,edx)")):
            out = inspect("85 c9 85 d2 " + branch, 84, tail)
            assert expected in out, (branch, tail, out)

    # A return on one path and an indirect tail on another can still
    # support a caller check. An extra supplied argument or a live
    # suffix without any local preparation must keep the call open.
    for delay in (0, 550, 1300):
        leaf = bytes.fromhex("48 85 c9 75 03 31 c0 c3") + b"\x90"*delay + bytes.fromhex("ff 21")
        entry = 0x1000 + (len(leaf)+15)//16*16
        for setup, valid in (("ff d0 48 89 d9", True), ("ff d0 48 89 d9 48 89 f2", False),
                             ("48 89 d9", False)):
            out = pe_call(exe, path, [leaf], setup, slots=(0x1000, entry))
            assert ("sub_1000(rbx)" in out) == valid, (delay, setup, out)


def check_joined_inputs(exe, path):
    # A returning call kills the spare slots on both arms. An input
    # prepared by only one arm is insufficient, as is any path with
    # additional integer, stack, or vector arguments.
    leaf = bytes.fromhex("48 83 ec 28 85 c9 74 06 ff 15 20000000 48 83 c4 28 c3")
    first = bytes.fromhex("b9 07000000")
    reset = "ff 15 10000000 "
    for i, (start, second) in enumerate((
            (reset, "b9 09000000"), (reset, "90"), (reset, "b9 09000000 ba 02000000"),
            (reset, "b9 09000000 89 44 24 20"), ("", "b9 09000000"),
            (reset, "b9 09000000 0f 57 c9"))):
        other = bytes.fromhex(second)
        setup = bytes.fromhex(start+"85 ff 74") + bytes([len(first)+2]) + first + bytes([0xeb, len(other)]) + other
        out = pe_call(exe, path, [leaf], setup.hex(), frame=0x38)
        assert ("sub_1000(ecx)" in out) == (i == 0), (i, out)


def check_result_origins(exe, path):
    # Writing an input before calling an integer reader is different
    # from echoing that pointer as a possible aggregate result.
    for i, child in enumerate(("8b 01 83 c0 01 c3", "48 89 c8 c3", "48 89 c8 83 01 01 c3",
                               "48 8b c1 85 d2 74 02 31 c0 c3")):
        pre = bytes.fromhex("48 83 ec 28 c7 01 11000000")
        parent = pre + direct(0xe8, 0x1010+len(pre), 0x1000) + bytes.fromhex("48 83 c4 28 c3")
        out = pe_call(exe, path, [bytes.fromhex(child), parent], "48 8d 4c 24 30",
                      slots=(0x1010, 0x1030), frame=0x48)
        assert ("sub_1010(rsp+48)" in out) == (i == 0), (i, out)


def check_leaf_copies(exe, path):
    # An optimized callee can save its second input in R9 across a
    # local leaf call. Even a conditional or partial write invalidates
    # the guarantee. A helper call of unknown provenance cannot supply it.
    start = bytes.fromhex("48 83 ec 28 49 89 d1 8b 09")
    finish = bytes.fromhex("41 03 01 48 83 c4 28 c3")
    for i, code in enumerate(("89 c8", "89 c8 41 b1 00", "89 c8 85 c9 74 03 45 31 c9",
                              "89 c8 85 c9 44 0f 44 c9", "89 c8 ff 15 10000000")):
        child = bytes.fromhex(code + " c3")
        parent = start + direct(0xe8, 0x1010 + len(start), 0x1000) + finish
        out = pe_call(exe, path, [child, parent], "48 8d 4c 24 30 48 8d 54 24 38",
                      slots=(0x1010, 0x1030), frame=0x48)
        assert ("sub_1010(rsp+48,rdx=rsp+56)" in out) == (i == 0), (i, out)

    # A second helper must also preserve the saved pointer on every path.
    for code, valid in (("8b 01", True), ("8b 01 45 31 c0", True), ("8b 01 45 31 c9", False),
                        ("8b 01 85 c9 74 03 45 31 c9", False)):
        child = bytes.fromhex(code + " c3")
        middle = bytes.fromhex("48 83 ec 28") + direct(0xe8, 0x1014, 0x1000) + bytes.fromhex("48 83 c4 28 c3")
        head = bytes.fromhex("48 83 ec 28 49 89 d1")
        parent = head + direct(0xe8, 0x1020+len(head), 0x1010) + finish
        out = pe_call(exe, path, [child, middle, parent], "48 8d 4c 24 30 48 8d 54 24 38",
                      slots=(0x1020, 0x1040), frame=0x48)
        assert ("sub_1020(rsp+48,rdx=rsp+56)" in out) == valid, (code, out)

    # A direct store after the helper uses the original third pointer
    # only when no possible path in the helper writes R8.
    for code, valid in (("8b 01", True), ("8b 01 45 31 c0", False)):
        child = bytes.fromhex(code + " c3")
        parent = bytes.fromhex("48 83 ec 28 85 d2") + direct(0xe8, 0x1016, 0x1000)
        parent += bytes.fromhex("41 89 00 48 83 c4 28 c3")
        out = pe_call(exe, path, [child, parent], "48 8d 4c 24 30 ba 03000000 4c 8d 44 24 38",
                      slots=(0x1010, 0x1030), frame=0x48)
        assert ("sub_1010(rsp+48,edx=3,rsp+56)" in out) == valid, (code, out)


def check_partial_sources(exe, path):
    # SBB of a register with itself uses the incoming carry only.
    # Keep both encodings, an absent carry and a different source.
    for code, valid in (("83 f9 04 19 c0 83 e0 07", True), ("83 f9 04 1b c0", True),
                        ("89 c8 19 d2 89 d0", False), ("83 f9 04 19 d0", False)):
        leaf = bytes.fromhex(code + " c3")
        view = pe_call(exe, path, [leaf], "b9 03000000", slots=(0x1000, 0x1010))
        assert ("sub_1000(3)" in view) == valid, (code, view)

    # A wide merge of byte predicates carries stale upper bytes of EBP.
    # They can die in a byte read, but not in flags, a full result or
    # a memory write on even one arm of a branch.
    prefix = "55 44 0f b6 09 85 d2 40 0f 94 c5 41 09 e9 "
    for after, valid in (("83 fa 03 40 0f 94 c5 41 08 e9 41 0f b6 c1", True),
                         ("44 89 cd 40 88 29 40 84 ed 0f b6 c5", True),
                         ("44 89 cd 89 29 40 84 ed 0f b6 c5", False),
                         ("44 89 cd 40 0f 94 c5 40 84 ed 31 c0", False),
                         ("83 fa 03 44 88 09", True), ("83 fa 03 44 89 09", False),
                         ("83 fa 03 44 89 c8", False), ("0f 94 c0 41 0f b6 c1", False),
                         # A local jump can reach the common flag setter.
                         # It cannot hide a wide use or skip a flag read.
                         ("eb 03 44 89 09 83 fa 03 41 0f b6 c1", True),
                         ("e9 02000000 90 90 41 0f b6 c1 83 fa 03", True),
                         ("eb 02 85 d2 0f 94 c0 41 0f b6 c1", False),
                         ("eb 02 85 d2 83 fa 03 44 89 09", False),
                         ("eb fe 83 fa 03 41 0f b6 c1", False),
                         ("eb 7f 83 fa 03 41 0f b6 c1", False),
                         ("83 fa 03 74 03 44 89 09 41 0f b6 c1", False)):
        leaf = bytes.fromhex(prefix + after + " 5d c3")
        view = pe_call(exe, path, [leaf], "48 89 d9 ba 02000000")
        assert ("sub_1000(rbx,edx=2)" in view) == valid, (after, view)

    # A return with stale high bytes is ambiguous. With OR the flags
    # and upper result bytes must both be killed before dropping R8.
    for tail, count in (("44 89 c0", 0), ("44 09 c0", 3),
                        ("44 09 c0 0f b6 c0 85 d2", 2),
                        ("44 09 c0 0f b6 c0 0f 94 c0", 3),
                        ("44 09 c0 89 c2 0f b6 c0 85 d2", 3)):
        leaf = bytes.fromhex("8b 01 85 d2 41 0f 94 c0 " + tail + " c3")
        out = pe_call(exe, path, [leaf, b"\xc3"] if len(leaf)<=16 else [leaf])
        call = next((s for s in out.splitlines() if s.startswith("sub_1000(")), "")
        assert (call.count(",")+1 if call else 0) == count, (tail, out)

    # CMOV can select stale upper bytes from either operand. A byte
    # store ignores them. A wider store, flag dependency or address
    # calculation still makes R8 observable.
    prefix = "44 8a 02 44 89 c0 83 e0 e0 45 89 c2 41 83 ca 07 "
    setup = "ff 15 10000000 48 89 f2 48 89 f9"
    for suffix, extra in (("84 d2 41 0f 44 c2 88 01", False),
                          ("84 d2 41 0f 44 c2 89 01", True),
                          ("41 0f 44 c2 88 01", True),
                          ("84 d2 41 0f 44 c2 88 04 01", True)):
        child = bytes.fromhex(prefix + suffix + " c3")
        view = pe_call(exe, path, [child], setup)
        assert "sub_1000(" in view and (",r8d)" in view) == extra, (suffix, view)
    unconfirmed = pe_call(exe, path, [bytes.fromhex(prefix + "84 d2 41 0f 44 c2 88 01 c3")],
                          "48 89 f2 48 89 f9")
    assert "sub_1000(" not in unconfirmed, unconfirmed

    # R8B is local, R8D still carries the other three incoming bytes.
    # After the conditional copy to R9D every successor must discard them.
    for suffix, extra in (("41 0f b6 c1", False), ("41 0f b7 c1", True),
                          ("45 84 c9 74 03 44 88 09 31 c0", False),
                          ("45 84 c9 74 03 44 89 09 31 c0", True),
                          ("45 84 c9 74 03 41 8b 01 31 c0", True),
                          ("45 84 c9 74 03 44 89 c8", True),
                          ("45 84 c9 75 fb 31 c0", True)):
        child = bytes.fromhex("8b 01 41 b0 00 45 31 c9 85 d2 45 0f 45 c8 " + suffix + " c3")
        view = pe_call(exe, path, [child], "48 89 d9 ba 02000000")
        assert "sub_1000(rbx,edx=2" in view and (",r8d)" in view) == extra, (suffix, view)

    # Carry and borrow propagate up, not down. A wide comparison or
    # branch on the original arithmetic flags still consumes old EAX.
    for ops, valid in (("83 e8 05 3c 04 0f b6 c0", True), ("83 c0 05 84 c0 0f b6 c0", True),
                       ("83 c0 05 85 c0 74 03 0f b6 c0", False), ("83 e8 05 72 03 0f b6 c0", False)):
        child = bytes.fromhex("8a 01 " + ops + " c3")
        view = pe_call(exe, path, [child, b"\xc3"], "48 89 d9")
        assert ("sub_1000(" in view) == valid, (ops, view)

    # A loop overwrites only the low byte. The mask retains high bytes
    # but only a wide compare consumes them on the back edge.
    for comparison, extra in (("41 80 f8 40", False), ("41 81 f8 40000000", True)):
        child = bytes.fromhex("8b 02 44 8a 01 41 83 e0 c0 " + comparison)
        child += bytes((0x75, 256-len(child), 0xc3))
        view = pe_call(exe, path, [child, b"\xc3"] if len(child)<=16 else [child])
        assert ("sub_1000(rcx,rdx,r8d)" if extra else "sub_1000(rcx,rdx)") in view, view

    # R8B is local. Updating a counter kills the mask flags before the
    # loop test. A wide use of the result or a live arithmetic carry
    # still observes R8D, even through a copy and a partial flag update.
    for ops, extra in (("41 83 e0 e0 ff c0 41 80 f8 40", False),
                       ("41 83 c8 07 45 89 c2 48 ff c0 41 80 fa 40", False),
                       ("41 83 f0 07 45 89 c2 ff c0 45 85 d2", True),
                       ("41 83 e0 e0 0f 94 c0 41 80 f8 40", True),
                       ("41 83 c0 05 ff c0 0f 92 c0 41 80 f8 40", True),
                       ("41 83 e8 05 ff c0 41 80 f8 40", False)):
        child = bytes.fromhex("31 c0 8b 12 44 8a 01 " + ops)
        child += bytes((0x75, 256+4-len(child)-2, 0xc3))
        bodies = [child, b"\xc3"] if len(child)<=16 else [child]
        view = pe_call(exe, path, bodies, "48 89 d9 48 89 f2")
        expected = "sub_1000(rbx,rdx=rsi" + (",r8d)" if extra else ")")
        assert expected in view, (ops, view)


def check_spilled_results(exe, path):
    # The first helper is opaque. Its result may be a pointer to the
    # stored argument even after a spill and a second forwarding helper.
    # A subsequent integer conversion breaks that chain.
    prefix = bytes.fromhex("48 83 ec 38 c7 01 11000000 ff 15 40000000")
    setup = "ff 15 20000000 48 8d 4c 24 30"
    for copy in ("48 89 c1", "48 89 44 24 28 48 8b 4c 24 28"):
        for reader in (True, False):
            child = bytes.fromhex("8b 01 c3" if reader else "48 89 c8 c3")
            start = prefix + bytes.fromhex(copy)
            parent = start + direct(0xe8, 0x1010 + len(start), 0x1000) + bytes.fromhex("48 83 c4 38 c3")
            entry = 0x1010 + (len(parent)+15)//16*16
            out = pe_call(exe, path, [child, parent], setup, slots=(0x1010, entry), frame=0x48)
            assert ("sub_1010(rsp+48)" in out) == reader, (copy, reader, out)


def check_separate_returns(exe, path):
    # The helper returns its input on one arm and writes it on the
    # other. An actual write-and-return must still block both wrappers.
    for echo in (False, True):
        last = "48 89 c8" if echo else "31 c0"
        leaf = bytes.fromhex("85 d2 74 04 48 89 c8 c3 89 11 " + last + " c3")
        for write in (False, True):
            start = bytes.fromhex("48 83 ec 28")
            parent = start + direct(0xe8, 0x1014, 0x1000)
            if write:
                parent += bytes.fromhex("c7 00 09000000")
            parent += bytes.fromhex("48 83 c4 28 c3")
            entry = 0x1010 + (len(parent)+15)//16*16
            out = pe_call(exe, path, [leaf, parent], "48 8d 4c 24 30 ba 07000000",
                          slots=(0x1010, entry), frame=0x48)
            assert ("sub_1010(" in out) == (not echo and not write), (echo, write, out)

    # If a later write runs only for a null result, no 64-bit copy of
    # that result can alias the destination. Keep partial tests separate.
    for i, test in enumerate(("48 85 c0 75", "48 85 db 75", "85 c0 75", "48 85 c0 74")):
        leaf = bytes.fromhex("48 89 c8 c3")
        pre = bytes.fromhex("56 53 48 83 ec 28 48 89 ce")
        parent = pre + direct(0xe8, 0x1010+len(pre), 0x1000)
        parent += bytes.fromhex("48 89 c3 " + test + " 06 c7 06 01000000 48 89 d8 48 83 c4 28 5b 5e c3")
        out = pe_call(exe, path, [leaf, parent], "48 8d 4c 24 30", slots=(0x1010, 0x1040), frame=0x48)
        assert ("sub_1010(" in out) == (i < 2), (test, out)


def check_helper_return_width(exe, path):
    # The callee writes through RCX and may return an opaque result.
    # Its other arm computes a status before a direct helper call.
    # Only a full EAX definition survives as independent evidence.
    def view(helper, *, status="31c0 85d2 0f94c0", other="ff1500010000", after="",
             mixed=False, terminal="b905000000 cd29", handler=False):
        last = "f30f2cc3" if mixed else "4401c8"
        front = bytes.fromhex("53 4883ec20 8b442450 0301 03c2 4401c0 " + last + " 8901 85d2")
        branch, value, post = map(bytes.fromhex, (other, status, after))
        front += bytes((0x74, len(branch)+2)) + branch + bytes((0xeb, len(value)+5+len(post))) + value
        wrapper = front + direct(0xe8, 0x1020+len(front), 0x1000) + post + bytes.fromhex("4883c420 5bc3")
        setup = bytes.fromhex("4883ec48 c7442420 07000000 4889d9 ba04000000 41b803000000 " +
                              ("f30f101f" if mixed else "41b902000000"))
        entry = 0x1020 + (len(wrapper)+15)//16*16
        pc = entry + len(setup)
        caller = setup + direct(0xe8, pc, 0x1020) + bytes.fromhex("4883c448 c3")
        data, entries = program([helper, bytes.fromhex(terminal), wrapper, caller])
        assert entries == [0x1000, 0x1010, 0x1020, entry]
        append_unwind(data, ("09000000 10100000" if handler else "01000000", "01000000"))
        struct.pack_into("<I", data, 0x98+16, entry)
        path.write_bytes(data)
        command = f"explain call:rva:{pc:x} 1"
        first, _, _, last = run(exe, path, [command, "explain 1000", "explain 1020", command],
                                mode="--session-compact")
        assert text(first) == text(last)
        return text(first)

    guarded = bytes.fromhex("85c9 7401 c3") + direct(0xe9, 0x1005, 0x1010)
    integer = "sub_1020(rbx,edx=4,3,2,mem32[rsp+32]=7)"
    assert integer in view(guarded)
    # MOV RCX,RBX survives across the XMM load. Preserve both origins.
    assert "sub_1020(rbx,4,3,xmm3.f32,mem32[rsp+32]=7) [prior xmm3.lo32=[rdi]@" in view(guarded, mixed=True)
    assert integer in view(bytes.fromhex("85c9 7401 90 c3"))
    for kwargs in (dict(status="488b01 85d2 0f94c0"), dict(other="4889c8"), dict(after="488b01"),
                   dict(handler=True), dict(terminal="4889c8 c3"), dict(terminal="ff e2"),
                   dict(terminal="b905000000 cc")):
        assert "sub_1020(" not in view(guarded, **kwargs), kwargs
    # AH has an implicit writer. A conditional assignment and a write
    # on just one path also invalidate the preservation guarantee.
    for body in ("9f c3", "31c0 480f45c1 c3", "85c9 7402 b001 c3", "85c9 7402 31c0 c3"):
        assert "sub_1020(" not in view(bytes.fromhex(body)), body
    # A helper that produces a fresh zero-extended value on every RET
    # need not preserve the caller's RAX. One wide path defeats it.
    for final, valid in (("8b01", True), ("488b01", False), ("4889c8", False)):
        body = bytes.fromhex("85c9 7403 31c0 c3 " + final + " c3")
        assert (integer in view(body, status="488b01")) == valid, final
    # An update through the first input does not change the width
    # of a separately returned status. The original alias still vetoes.
    assert integer in view(bytes.fromhex("ff01 8b01 c3"), status="488b01")
    assert "sub_1020(" not in view(bytes.fromhex("ff01 4889c8 c3"))
    # A preserved RAX can still be the exact destination or the
    # possible echo of an earlier call. Neither risk disappears at
    # a helper that only reads or writes memory.
    keep = bytes.fromhex("90 c3")
    for helper in (keep, bytes.fromhex("ff01 c3")):
        assert "sub_1020(" not in view(helper, other="31c0", status="4889c8")
    assert integer in view(bytes.fromhex("8b01 c3"), other="31c0", status="4889c8")
    assert integer in view(keep, other="31c0", status="4889c8", after="31c0")
    opaque = dict(other="488b01", status="ff1500010000")
    assert "sub_1020(" not in view(keep, **opaque)
    assert integer in view(keep, after="31c0", **opaque)
    for op, valid in (("48c1e820", True), ("48c1e81f", False), ("48c1f820", False),
                      ("4825 ffff0000", True), ("4883e0ff", False), ("480fb6c2", True)):
        assert (integer in view(guarded, status="488b01 " + op)) == valid, op

    # An early narrow return must not shorten the existing retry.
    # With every register position already accounted for, only the
    # other arm exposes the fifth argument beyond the first cutoff.
    start = bytes.fromhex("4883ec28 0f57c0 0f57c9 0f57d2 0f57db 8b01 03c2 4401c0 4401c8 85c0 740a")
    short = direct(0xe8, 0x1010+len(start), 0x1000) + bytes.fromhex("4883c428 c3")
    wrapper = start + short + b"\x90"*1100 + bytes.fromhex("03442450 4883c428 c3")
    entry = 0x1010 + (len(wrapper)+15)//16*16
    setup = bytes.fromhex("4883ec48 c7442420 07000000 4889d9 ba04000000 41b803000000 41b902000000")
    caller = setup + direct(0xe8, entry+len(setup), 0x1010) + bytes.fromhex("4883c448 c3")
    data, entries = program([bytes.fromhex("ff01 8b01 c3"), wrapper, caller])
    assert entries == [0x1000, 0x1010, entry]
    append_unwind(data, ("01000000", "01000000"))
    struct.pack_into("<I", data, 0x98+16, entry)
    path.write_bytes(data)
    result, = run(exe, path, [f"explain {entry:x}"])
    assert "sub_1010(rbx,edx=4,3,2,mem32[rsp+32]=7)" in text(result), result

    # A tail helper returns directly to the original caller. Its last
    # write must establish the width on every returning path.
    for final, valid in (("31c0", True), ("b001", False), ("4885c0 7402 31c0", False)):
        helper = bytes.fromhex("4883ec28 8b01 ff15 00010000 " + final + " 4883c428 c3")
        wrapper = bytes.fromhex("4883ec28 8b01 f30f2cc1 85c0 740b 8901 4883c428")
        wrapper += direct(0xe9, 0x1020+len(wrapper), 0x1000) + bytes.fromhex("31c0 4883c428 c3")
        setup = bytes.fromhex("4883ec48 4889d9 f30f100b")
        caller = setup + direct(0xe8, 0x1040+len(setup), 0x1020) + bytes.fromhex("4883c448 c3")
        data, entries = program([helper, wrapper, caller])
        assert entries == [0x1000, 0x1020, 0x1040]
        append_unwind(data, ("01000000", "01000000"))
        struct.pack_into("<I", data, 0x98+16, 0x1040)
        path.write_bytes(data)
        result, = run(exe, path, ["explain 1040"])
        assert ("sub_1020(rcx,xmm1.f32)" in text(result)) == valid, (final, result)


def check_forwarded_scalar_reads(exe, path):
    # The wrapper sends its fourth input to the helper's fifth slot
    # and moves its third input to XMM3. RDX is first read after the
    # floating operation. Neither slot number is a source declaration.
    def view(load="f20f104530", use="f20f58d8", store="f20f115c2420", move="0f28da", end="",
             set_r8="41b807000000", single=False, handler=False):
        helper = bytes.fromhex("55 4889e5 " + load + use + " 8b01 0302 4401c0 " + end + " 5dc3")
        target = 0x1000 + (len(helper)+15)//16*16
        assert target == 0x1020
        wrapper = bytes.fromhex("4883ec38 8b01 " + store + move + set_r8)
        wrapper += direct(0xe8, target+len(wrapper), 0x1000) + bytes.fromhex("4883c438 c3")
        entry = target + (len(wrapper)+15)//16*16
        setup = bytes.fromhex("4883ec38 4889d9 4889f2 " + ("f30f1013 f30f101e" if single else "f20f1013 f20f101e"))
        caller = setup + direct(0xe8, entry+len(setup), target) + bytes.fromhex("4883c438 c3")
        data, entries = program([helper, wrapper, caller])
        assert entries == [0x1000, target, entry]
        append_unwind(data, ("09000000 10100000" if handler else "01000000", "01000000"))
        struct.pack_into("<I", data, 0x98+16, entry)
        path.write_bytes(data)
        cmd = f"explain {entry:x}"
        first, _, _, repeat = run(exe, path, [cmd, f"explain {target:x}", "explain 1000", cmd])
        assert first == repeat
        return text(first)

    assert "sub_1020(rcx,rdx,xmm2.f64,xmm3.f64)" in view()
    assert "sub_1020(rcx,rdx,xmm2.f64,xmm3.f64)" in view(load="660f2edb f20f104530")
    assert "sub_1020(rcx,rdx,xmm2.f32,xmm3.f32)" in view(
        load="f30f104530", use="f30f58d8", store="f30f115c2420", single=True)
    # A later opaque call can leave the register suffix open without
    # erasing a preceding scalar comparison in the helper.
    assert "sub_1020(rcx,rdx,xmm2.f32,xmm3.f32)" in view(
        load="", use="0f2edb", end="4883ec20 ff15 00010000 4883c420", store="f30f58db", single=True)
    # Missing or conditional setup, a partial slot, a pointer load,
    # a copy alone, a killed value, conflicting banks or precisions,
    # a write through an input, an echo or an open edge.
    for kwargs in (dict(store=""), dict(store="85c0 7406 f20f115c2420"), dict(store="f30f115c2420"),
                   dict(load="f20f104538"), dict(load="488b4530", use="660f2edb"), dict(use="0f28c3"),
                   dict(move="0f28da 660fefdb"), dict(set_r8=""), dict(use="660f2ed8 0f2ed8"),
                   dict(end="ff01"), dict(end="4889c8"), dict(end="ffe0"), dict(handler=True)):
        assert "sub_1020(" not in view(**kwargs), kwargs
    # MOVQ can return the input address or use it as a write target.
    assert "sub_1020(" not in view(use="660f2ed8", store="f20f58db 48894c2420", end="66480f7ec0")
    assert "sub_1020(" not in view(use="660f2ed8", end="66480f7ec0 440100")


def check_home_cursor(exe, path):
    # The loop visits exactly the eight bytes spilled from RDX. Reading
    # one byte past the home or walking away from the boundary must fail.
    for end in ("18", "19", "10"):
        loop = bytes.fromhex("48 89 54 24 10 4c 8d 4c 24 10 4c 8d 44 24 " + end +
                             " 8b 01 41 32 01 49 83 c1 01 4d 39 c1 75 f4 c3")
        out = pe_call(exe, path, [loop], "48 8d 4c 24 30 48 ba 0100000000000000",
                      slots=(0x1000, 0x1020), frame=0x48)
        assert ("sub_1000(rsp+48,rdx=1)" in out) == (end == "18"), (end, out)


def check_nested_lifetime_inputs(exe, path):
    # The complete and base variants share code. A possible hidden VTT
    # would put the last explicit input in R8. Its survival in the base
    # must still block a complete interpretation in the wrapper.
    for clear, extra in ((True, False), (False, False), (True, True)):
        kill = "45 31 c0" if clear else ""
        base = bytes.fromhex(f"48 83 ec 28 48 8b 01 85 d2 {kill} ff 10 48 83 c4 28 c3")
        start = bytes.fromhex("53 57 48 83 ec 28 48 89 cb 89 d7")
        finish = bytes.fromhex("89 7b 08 48 83 c4 28 5f 5b c3")
        args = bytes.fromhex("48 83 ec 48 48 8d 4c 24 30 ba 07000000")
        if extra:
            args += bytes.fromhex("41 b8 09000000")
        caller = args + bytes(5) + bytes.fromhex("48 83 c4 48 c3")
        data, (first, target, entry) = program([base, start + bytes(5) + finish, caller])
        struct.pack_into("<I", data, 0x98 + 16, entry)
        for ip, dest in ((target + len(start), first), (entry + len(args), target)):
            at = 0x200 + ip - 0x1000
            data[at:at+5] = direct(0xe8, ip, dest)
        strings = bytearray(4)
        struct.pack_into("<II", data, 0x8c, len(data), 4)
        for name, ip in (("Base", first), ("Item", target)):
            for variant in (1, 2):
                data.extend(struct.pack("<IIIhHBB", 0, len(strings), ip-0x1000, 1, 0x20, 2, 0))
                strings.extend(f"_ZN4{name}C{variant}Ej".encode() + b"\0")
        struct.pack_into("<I", strings, 0, len(strings))
        path.write_bytes(data + strings)
        command = f"explain {entry:x} 32"
        result, _, repeat = run(exe, path, [command, f"explain {target:x} 32", command])
        assert result == repeat
        assert (f"sub_{target:x}(" in text(result)) == (clear and not extra), (clear, extra, result)


def check_string_count_literals(exe, path):
    def selected(code, leaf="ff25 80000000"):
        caller = bytes.fromhex("4883ec38 " + code)
        pc = 0x1010 + len(caller)
        caller += direct(0xe8, pc, 0x1000) + bytes.fromhex("4883c438 c3")
        data, _ = program([bytes.fromhex(leaf), caller])
        struct.pack_into("<I", data, 0x98 + 16, 0x1010)
        path.write_bytes(data)
        ask = f"explain call:rva:{pc:x} 1"
        row, source, body, again = run(exe, path, [ask, f"origin rva:{pc:x},rcx", "explain entry", ask],
                                      mode="--session-compact")
        assert text(row) == text(again) and "[prior " not in text(body)
        return text(row), text(source), text(body)

    for code, name in (("f348ab", "stosq"), ("f3a5", "movsd"), ("f3ad", "lodsd")):
        row, source, body = selected(code)
        assert row == "call +0x1000 [prior rcx=0@+0x1014]", row
        assert source == f"rep {name} ; rcx = 0" and f"rep {name}" in body
        row, _, body = selected(code, "89c8 c3")
        assert row == "sub_1000(0)" and "sub_1000(0)" in body
    row, _, _ = selected("f348ab 48894c2420 8b09")
    assert "mem64[rsp+32]=0@+0x1017" in row and "prior rcx=0" not in row

    # Comparisons may stop before RCX reaches zero. Neither a 32-bit
    # address override nor an F3 mandatory prefix proves the full count.
    for code in ("f3a7", "f2ae", "ab", "67f3ab", "f30f100b", "f348ab b107"):
        row, source, _ = selected(code)
        assert "rcx=0" not in row and "rcx = 0" not in source, (row, source)
    row, source, _ = selected("85db 7403 f348ab")
    assert "rcx=0" not in row and "entry rcx" in source and "rep stosq" in source


def check_recursive_stack_writes(exe, path):
    # No independent layout. The selected row may still describe exact
    # preceding writes on a self call to the actual entry.
    def selected(change="", offset=0):
        caller = bytes.fromhex("4883ec38 31c0 c7442428 ffffffff 89442420 " + change + " 8b09")
        pc = 0x1000 + len(caller)
        caller += direct(0xe8, pc, 0x1000 + offset) + bytes.fromhex("4883c438 c3")
        data, _ = program([caller])
        struct.pack_into("<I", data, 0x98 + 16, 0x1000)
        path.write_bytes(data)
        ask = f"explain call:rva:{pc:x} 1"
        first, body, repeat = run(exe, path, [ask, "explain entry", ask], mode="--session-compact")
        assert text(first) == text(repeat) and "[prior " not in text(body)
        return text(first)

    row = selected()
    assert row == "call +0x1000 [prior mem32[rsp+32]=0@+0x100e,mem32[rsp+40]=0xffffffff@+0x1006]", row
    assert "mem32[rsp+32]" not in selected("8b442420")
    assert "[prior " not in selected("ffd3")
    assert "[prior " not in selected("488d442420")
    assert "[prior " not in selected(offset=4)


def check_recursive_and_atomic(exe, path):
    # The same entry called recursively is independently read as a
    # two-slot function. A call to its interior cannot use that proof.
    for offset in (0, 4):
        start = 0x1020
        code = bytes.fromhex("48 83 ec 28 85 c9 74 0a 01 ca 83 e9 01")
        code += direct(0xe8, start+len(code), start+offset) + bytes.fromhex("31 c0 48 83 c4 28 c3")
        pe_call(exe, path, [code], "b9 03000000 ba 07000000", ("_Z5totalii",), (start, 0x1000))
        body, asm = run(exe, path, ["explain 1020 32", "function-asm 1020 32"])
        assert ("total(" in text(body)) == (offset == 0), body
        assert f"call +0x{start+offset:x}" in text(asm), asm

    # Moving the constant into a recursive expression replaces the CALL
    # row. Opening the call must still select its actual continuation page.
    code = bytes.fromhex("48 83 ec 28 85 c9 74 3e 01 ca") + bytes.fromhex("01 ca 31 d1") * 12
    code += bytes.fromhex("ba 03000000 ff c9")
    ip = start + len(code)
    code += direct(0xe8, ip, start) + bytes.fromhex("31 d2") + bytes.fromhex("01 ca 31 ca") * 7
    code += bytes.fromhex("89 d0 48 83 c4 28 c3")
    pe_call(exe, path, [code], "b9 03000000 ba 07000000", ("_Z5totalii",), (start, 0x1000))
    for mode in ("--session", "--session-compact"):
        listing, selected, after, home, second, expected, following = run(exe, path, [
            "calls direct:1020", "explain @1", "next", "explain 1020", "next", "next", "next"], mode=mode)
        assert listing["lines"][0]["rva"] == ip
        assert "total(ecx,3)" in text(expected) and "total(" not in text(home)+text(second)
        for actual, normal in ((selected, expected), (after, following)):
            assert actual["lines"] == normal["lines"] and actual.get("next_skip") == normal.get("next_skip"), actual

    # The expected value in EAX/RAX must be defined before CMPXCHG.
    for op in ("f0 01 11", "f0 0f c1 11", "f0 29 51 08", "31 c0 f0 0f b1 11 0f 94 c0",
               "48 8b 01 f0 48 0f b1 11 75 f9"):
        view = pe_call(exe, path, [bytes.fromhex(op + " 31 c0 c3"), b"\xc3"],
                       "48 8d 4c 24 10 ba 07000000")
        assert "sub_1000(" in view, view
    for op in ("f0 01 54 24 28", "f0 01 11 48 89 c8", "f0 0f b1 11", "31 c0 f0 0f b1 54 24 10"):
        view = pe_call(exe, path, [bytes.fromhex(op + " c3"), b"\xc3"],
                       "48 8d 4c 24 10 ba 07000000")
        assert "sub_1000(" not in view, view


def check_thread_loads(exe, path):
    # Load through GS with a constant or an address input. A frame
    # coordinate with a segment base or a segment store is not a load.
    for i, op in enumerate(("65 48 8b 04 25 30000000 03 01", "65 67 48 8b 01",
                            "65 48 8b 04 24 03 01", "65 48 89 04 25 30000000 03 01")):
        out = pe_call(exe, path, [bytes.fromhex(op + " c3"), b"\xc3"], "48 8d 4c 24 10")
        assert ("sub_1000(" in out) == (i < 2), (op, out)


def set_call_literal(data, kind, number, writable=False, reloc=False, offset=0x20):
    # A literal past the runtime function records.
    sh = 0x98 + 240 + 40
    data.extend(bytes(0x440 - len(data)))
    for field in (8, 16):
        struct.pack_into("<I", data, sh + field, 0x40)
    struct.pack_into("<I", data, sh + 36, 0xc0000040 if writable else 0x40000040)
    struct.pack_into("<" + kind, data, 0x400 + offset, number)
    if reloc:
        struct.pack_into("<II", data, 0x98 + 112 + 5 * 8, 0x2030, 12)
        struct.pack_into("<IIHH", data, 0x430, 0x2000, 12, 0xa000 + offset, 0)


def check_stack_load_literals(exe, path):
    # Separate the outgoing store from its call and reuse the register
    # so only the reaching source can supply a numeric argument.
    def selected(code, writable=False, reloc=False, reuse=True, gap=0):
        callee = bytes.fromhex("488b442428 01c8 01d0 4401c0 4401c8 c3")
        caller = bytes.fromhex("4883ec38 " + code + " 4889442420")
        caller += bytes.fromhex(("31c0 " if reuse else "") + "90 " * gap + "8b09 4989d9 4989f0 4c89e2 4c89e9")
        pc = 0x1010 + len(caller)
        caller += direct(0xe8, pc, 0x1000) + bytes.fromhex("4883c438 c3")
        data, _ = program([callee, caller])
        struct.pack_into("<I", data, 0x98 + 16, 0x1010)
        set_call_literal(data, "Q", 0x1234567890abcdef, writable, reloc)
        path.write_bytes(data)
        ask = f"explain call:rva:{pc:x} 1"
        row, body, again = run(exe, path, [ask, "explain entry", ask], mode="--session-compact")
        assert text(row) == text(again)
        return text(body), text(row)

    load = "488b05 05100000"
    choose = "85db 7409 488b05 01100000 "
    for code, value in ((load, "0x1234567890abcdef"), ("8b05 06100000", "0x90abcdef"),
                        ("488b3d 05100000 4889f8 31ff", "0x1234567890abcdef"),
                        (choose + "eb07 488b05 f80f0000", "0x1234567890abcdef"),
                        ("bf07000000 4889f8 31ff", "7")):
        body, row = selected(code)
        assert f",u64({value}))" in body and f",mem64[rsp+32]={value})" in row, (body, row)

    # The call-time RAX has already been cleared. Only its value at
    # the actual store can explain a slot without a proven constant.
    def unknown(code, **options):
        body, row = selected(code, **options)
        store = 0x1014 + len(bytes.fromhex(code))
        assert ",mem64[rsp+32])" in body and f",mem64[rsp+32]=rax@+0x{store:x})" in row, (body, row)

    # Writable and relocated contents are not numeric constants. The
    # address of the original load remains available on the focused row.
    for options in (dict(writable=True), dict(reloc=True)):
        body, row = selected(load, **options)
        assert ",mem64[rsp+32])" in body and row.endswith(",u64([image+0x2020])@+0x1014)"), (body, row)
        assert "0x1234567890abcdef" not in row, row
    for code in (load + " b400", "85db 7407 488b05 01100000", "4889f8 31ff"):
        unknown(code)

    # Different incoming numbers cannot be merged. The store's source
    # is still available if every path leaves the register unchanged.
    split = "85db 7407 bf07000000 eb05 bf02000000 4889f8 31ff"
    for code in (choose + "eb05 b807000000", split):
        for result in selected(code, reuse=False):
            assert ",rax)" in result and ",u64(" not in result, result
        unknown(code)

    # The bounded layout walk can find the store before it reaches
    # the defining instruction. Continue only that exact physical value.
    for code, value in (("b807000000", 7), ("b807000000 83c001", 8),
                        ("b807000000 " + "90 " * 16, 7)):
        body, row = selected(code, gap=10)
        assert f",u64({value}))" in body and f",mem64[rsp+32]={value})" in row
    for code in ("b807000000 b400", "85db 7405 b807000000", "b807000000 ffd3",
                 "b807000000 " + "90 " * 16 + "4889d8"):
        unknown(code, gap=10)


def check_copied_store_literals(exe, path):
    # A call without a signature can show the physical assignment and
    # the exact bits in its outgoing slot. Keep the instruction boundary
    # at the last assignment, even if the literal came from another register.
    def selected(code, number=1.25, writable=False, reloc=False):
        caller = bytes.fromhex("4883ec38 " + code + " 8b09")
        pc = 0x1010 + len(caller)
        caller += direct(0xe8, pc, 0x1000) + bytes.fromhex("4883c438 c3")
        data, _ = program([bytes.fromhex("ff25 80000000"), caller])
        struct.pack_into("<I", data, 0x98 + 16, 0x1010)
        set_call_literal(data, "d" if code.startswith("f2") else "f", number, writable, reloc)
        path.write_bytes(data)
        ask = f"explain call:rva:{pc:x} 1"
        origin = f"origin rva:{pc:x},mem64[rsp+32]"
        body, row, value, again, repeat = run(exe, path, ["explain entry", ask, origin, ask, "explain entry"],
                                              mode="--session-compact")
        assert text(row) == text(again) and text(body) == text(repeat)
        assert "[prior " not in text(body) and "sub_1000(" not in text(row)
        return text(row), text(value)

    row, _ = selected("660fefd2 660f28ca")
    assert "xmm1=0@+0x1018,xmm2=0@+0x1014" in row
    row, _ = selected("660fefd2 660f28ca 0f58d0")
    assert "xmm1=0@+0x1018" in row and "xmm2=0" not in row
    for move in ("0f28cc", "c5f828cc", "660f6fcc"):
        assert "xmm1=0@+0x1018" in selected("660fefe4 " + move + " 0f58e0")[0]
    for move in ("f30f10cc", "c5ea10cc"):
        assert "xmm1.f32=0@+0x1018" in selected("660fefe4 " + move)[0]
    for prefix, bits, value in (("f3", 32, 1.25), ("f2", 64, -0.0)):
        code = prefix + "0f1025 04100000 0f28cc"
        assert f"xmm1.f{bits}={value}@+0x101c" in selected(code, value)[0]
        spaced = prefix + "0f100d 04100000 " + "8b0b " * 14
        assert f"xmm1.f{bits}={value}@+0x1014" in selected(spaced, value)[0]
        assert "xmm1" not in selected(spaced, value, reloc=True)[0]
        for case in (dict(writable=True), dict(reloc=True), dict(number=float("nan"))):
            assert "xmm1" not in selected(code, **case)[0]
    for prefix in ("85db 7404 660fefe4", "660fefe4 0f58e0", "660fefe4 0fae09",
                   "660fefe4 c5fc77", "660fefe4 ffd3"):
        assert "xmm1=0" not in selected(prefix + " 0f28cc")[0]
    row, value = selected("660fefe4 0f28cc 0f58e0 f20f114c2420")
    assert "mem64[rsp+32]=0@+0x101e" in row and "u64(0) ; from +0x1014" in value, (row, value)
    # A low single-precision copy cannot prove the upper half of a double.
    row, value = selected("660fefe4 f30f10cc f20f114c2420")
    assert "mem64[rsp+32]=0" not in row and "u64(0)" not in value

    wide = "48b8 78563412 11223344 "
    for move, literal in (("4889c7", "0x4433221112345678"), ("89c7", "0x12345678")):
        row, value = selected(wide + move + " 31c0 48897c2420")
        assert f"mem64[rsp+32]={literal}@" in row and f"u64({literal}) ; from +0x1014" in value
    for change in ("b400", "0f44c3", "f7e3", "ffd3"):
        row, value = selected(wide + change + " 4889c7 48897c2420")
        assert "mem64[rsp+32]=" not in row and "u64(0x4433221112345678)" not in value


def check_scalar_constants(exe, path):
    def selected(kind, number, writable=False, reloc=False, setup=""):
        prefix = "f3" if kind == "f" else "f2"
        callee = bytes.fromhex(prefix + "0f2cc1 01c8 c3")
        caller = bytes.fromhex("4883ec28 " + prefix + "0f100d 04100000 " + setup + " b906000000")
        pc = 0x1010 + len(caller)
        caller += direct(0xe8, pc, 0x1000) + bytes.fromhex("4883c428 c3")
        data, _ = program([callee, caller])
        struct.pack_into("<I", data, 0x98+16, 0x1010)
        set_call_literal(data, kind, number, writable, reloc)
        path.write_bytes(data)
        cmd = f"explain call:rva:{pc:x} 1"
        row, assembly, again = run(exe, path, [cmd, "function-asm entry 24", cmd], mode="--session-compact")
        assert text(row) == text(again)
        assert any(line["rva"] == 0x1014 for line in assembly["lines"])
        return text(row)

    for kind, width in (("f", 32), ("d", 64)):
        for number in (-0.0, 1.25, -37.5):
            assert selected(kind, number) == f"sub_1000(6,f{width}({number}))"
        # Writable or relocated bytes support only the physical load.
        # A later copy can still identify its immediate register source.
        for case in (dict(writable=True), dict(reloc=True)):
            assert selected(kind, 1.25, **case) == (
                f"sub_1000(6,xmm1.f{width}) [prior xmm1.lo{width}=[image+0x2020]@+0x1014]")
        for number in (float("inf"), float("nan")):
            assert selected(kind, number) == f"sub_1000(6,xmm1.f{width})"
        assert selected(kind, 1.25, setup="0f57c9") == f"sub_1000(6,f{width}(0))"
        name = f"xmm1.f{width}"
        scalar = "f30f10f1 0f57c9 c5f210ce" if width == 32 else "f20f10f1 0f57c9 c5f310ce"
        for copies, source in (("0f28f1 0f57c9 0f28ce 0f57f6", "xmm1=xmm6@+0x1022"),
                               ("c5f828f1 c5f057c9 c5f828ce", "xmm1=xmm6@+0x1024"),
                               (scalar, f"xmm1.lo{width}=xmm6.lo{width}@+0x1023")):
            assert selected(kind, -0.0, setup=copies) == f"sub_1000(6,f{width}(-0.0))"
            assert selected(kind, 1.25, setup=copies, writable=True) == f"sub_1000(6,{name}) [prior {source}]"
        assert selected(kind, 1.25, setup="0f57f6 0f28ce") == f"sub_1000(6,f{width}(0))"
        for changed in ("0f28f1 0f58f0 0f28ce", "85db 7403 0f57c9 0f28f1 0f28ce",
                        "0f28f1 0f57f6 85db 7403 0f28f1 0f28ce"):
            pc = 0x101c + len(bytes.fromhex(changed)) - 3
            assert selected(kind, 1.25, setup=changed) == f"sub_1000(6,{name}) [prior xmm1=xmm6@+0x{pc:x}]"
        if width == 64:
            assert selected(kind, 1.25, setup="0f28f1 f30f10f7 0f28ce") == "sub_1000(6,xmm1.f64)"


def check_packed_scalars(exe, path):
    def view(code, setup):
        raw = bytes.fromhex(code + " c3")
        return pe_call(exe, path, [raw], setup + " 4889d9", slots=(0x1000,0x1000 + (len(raw)+15)//16*16))

    for single in (False, True):
        unpack = ("0f14ca", "c5f014ca") if single else ("660f14ca", "c5f114ca")
        store = " 0f1309" if single else " 0f1109"
        setup = "f30f100b f30f1013" if single else "f20f100b f20f1013"
        wrong = "f20f100b f20f1013" if single else "f30f100b f30f1013"
        for pair in unpack:
            kind = "f32" if single else "f64"
            row = view(pair + store, setup)
            assert f"sub_1000(rbx,xmm1.{kind},xmm2.{kind})" in row, row
            row = view(pair + store, "660fefd2 0f28ca")
            assert f"sub_1000(rbx,{kind}(0),{kind}(0))" in row, row
            for code, args in ((pair + store, wrong), (pair + store, setup.split(" ")[0]),
                               (pair + " 0f28cb " + store, setup), (pair + " 0f15ca " + store, setup)):
                row = view(code, args)
                assert "sub_1000(" not in row, row
    # An untyped integer shuffle, an upper half, a single source or
    # a raw vector store cannot establish a second scalar position.
    for code in ("660f6cca", "660f15ca", "660f14c9", "0f14ca", "0f28ca"):
        row = view(code + " 0f1109", "f20f100b f20f1013")
        assert "sub_1000(" not in row, (code, row)
    # One low scalar can fill either or both words of the stored
    # pair. A separate typed source is still necessary.
    for code in ("0fc6c9e0 0f1309", "0f57d2 0f14d1 0f1311", "0f57d2 0f14ca 0f1309",
                 "c5e857d2 c5f014ca c5f81309"):
        assert "sub_1000(rbx,xmm1.f32)" in view(code, "f30f100b"), code
        for wrong in ("f20f100b", "0f28cb", "f30f100b ba04000000"):
            assert "sub_1000(" not in view(code, wrong), (code, wrong)
    for code in ("0fc6c9e4 0f1309", "0fc6c9e1 0f1309", "0fc6c9e0 0f1109"):
        assert "sub_1000(" not in view(code, "f30f100b"), code


def check_packed_scalar_math(exe, path):
    def call(code, args):
        raw = bytes.fromhex(code + " c3")
        return pe_call(exe, path, [raw], args + " 4889d9", slots=(0x1000, 0x1000 + (len(raw)+15)//16*16))

    one = "f30f100b"
    pair = one + " f30f1013"
    # Merge two low scalars, operate on all four words, then discard
    # the high results. Publishing the high pair instead is ambiguous.
    for setup in ("0f14ca 0f59c9", "c5f014ca c5f059c9", "0f14ca 0f59c9 0f58c9"):
        row = call(setup + " 0f1309", pair)
        assert "sub_1000(rbx,xmm1.f32,xmm2.f32)" in row, row
        for store in ("0f1109", "0f1709", "0f28c1 0f1101", "0f1309 0f1709"):
            row = call(setup + " " + store, pair)
            assert "sub_1000(" not in row, row
    # A floating shuffle may broadcast one scalar. Selecting the
    # original high part or changing the element size invalidates it.
    for args, broadcast, math, bits in ((one, "0fc6c900", "0f59c9", 32),
                                         ("f20f100b", "660f14c9", "660f59c9", 64)):
        row = call(broadcast + " " + math + " 0f1109", args)
        assert f"sub_1000(rbx,xmm1.f{bits})" in row, row
        for start in ("", "0fc6c939", "660f15c9", "0f15c9"):
            row = call(start + " " + math + " 0f1109", args)
            assert "sub_1000(" not in row, row
    for setup in ("660f14c9 0f59c9", "0fc6c900 660f59c9"):
        row = call(setup + " 0f1109", one)
        assert "sub_1000(" not in row, row
    # Packed conversion through integers retains unverified upper
    # words. Only the low scalar consumed separately is established.
    for read, pair, use, bits in (
        ("f20f2cd1", "660fe6c1 f30fe6c0", "f20f5cc8", 64),
        ("f30f2cd1", "f30f5bc1 0f5bc0", "f30f5cc8", 32),
        ("f20f2cd1", "c5f9e6c1 c5fae6c0", "f20f5cc8", 64),
        ("f30f2cd1", "c5fa5bc1 c5f85bc0", "f30f5cc8", 32),
    ):
        double = "f20f100b"
        args, wrong = (one, double) if bits == 32 else (double, one)
        row = call(read + pair + use + " 8b01", args)
        assert f"sub_1000(rbx,xmm1.f{bits})" in row, row
        assert "sub_1000(" not in call(read + pair + use + " 8b01", wrong)
        assert "sub_1000(" not in call(pair + use + " 8b01", args)
        for wide in ("0f1101", "0f1701", "0fc6c0ff " + use):
            assert "sub_1000(" not in call(read + pair + wide + " 8b01", args)
    # MOVQ to memory covers a whole double but carries no type.
    # Require the caller to supply the width and class.
    for setup in ("f30f7e0b", "f20f100b", one):
        row = call("660fd609 8b41fc", setup)
        assert ("sub_1000(rbx,xmm1.f64)" in row) == (setup == "f20f100b"), row


def check_mixed_scalars(exe, path):
    single = "f3 0f 10 0b "
    double = "f2 0f 10 0b "
    first = "b9 06000000 "
    leaf = "f3 0f 2c c1 01 c8 c3"

    def view(code=leaf, setup=single + first, name=None):
        raw = bytes.fromhex(code)
        if name:
            return pe_call(exe, path, [raw], setup, (name,), (0x1060, 0x1000))
        return pe_call(exe, path, [raw], setup, slots=(0x1000, 0x1000 + (len(raw)+15)//16*16))

    for name in (None, "_Z5blendjf", "?blend@@YAIIM@Z"):
        result = view(name=name)
        assert ("blend(" if name else "sub_1000(") + "6,xmm1.f32)" in result, result
    for name in ("_Z5blendjfd", "?blend@@YAIIMN@Z"):
        result = view("f30f2cc1 f20f2cd2 01d0 01c8 c3", single + "f20f1013 " + first, name)
        assert "blend(6,xmm1.f32,xmm2.f64)" in result, result
    for name in ("_ZN4Tree5blendEf", "?blend@Tree@@QEAAHM@Z"):
        result = view("f30f2cc1 0301 c3", single + "4889d9 ", name)
        assert "Tree::blend(rbx,xmm1.f32)" in result, result
    result = view("f30f2cc1 4401c0 01c8 c3", single + first + "41b803000000")
    assert "sub_1000(6,xmm1.f32,3)" in result, result
    result = view("f30f58c1 c3", "f30f1003 " + single)
    assert "sub_1000(xmm0.f32,xmm1.f32)" in result, result
    result = view("f20f2cc1 01c8 c3", double + first)
    assert "sub_1000(6,xmm1.f64)" in result, result
    # Legacy scalar conversion preserves the high lane. Reading that lane still
    # needs an input. Integer comparisons with identical operands yield constants.
    for code in ("f20f2ac9 f20f2cc1", "660f76c9 89c8", "660f66c9 89c8"):
        result = view(code + " c3", first)
        assert "sub_1000(6)" in result, result
    for code in ("f20f2ac9 0f110a f20f2cc1", "660f76ca 89c8", "0f5ec9 89c8"):
        result = view(code + " c3", first)
        assert "call +0x1000" in result and "sub_1000(" not in result, result
    # A register MOVQ transports bits. Only a consumer can establish the scalar type.
    for code in ("f30f7ee1 f20f2cc4 03c1", "f30f7ec9 f20f2cc1 03c1"):
        result = view(code + " c3", double + first)
        assert "sub_1000(6,xmm1.f64)" in result, result
    for code in ("f30f7ee1 89c8", "f30f7ee1 0f59e4 f20f2cc4 03c1"):
        result = view(code + " c3", double + first)
        assert "call +0x1000" in result and "sub_1000(" not in result, result
    # Follow an entire register assignment until the used lane is known.
    # An unrelated packed operation must not be interpreted as a scalar.
    for code in ("0f28d1 f30f2cc2 01c8 c3", "440f28d1 f3410f2cc2 01c8 c3",
                 "0fc6c9 00 f30f2cc1 01c8 c3", "0f57d2 0f14ca f30f2cc1 01c8 c3",
                 "660f70d1 1b 0f57d2 f30f2cc2 f30f2cc1 01c8 c3",
                 "660f70d1 1b f30f10d1 f30f2cc2 01c8 c3",
                 "0f28d1 0f54d2 f30f2cc2 01c8 c3", "0f28d1 f30fc2d1 06 89c8 c3"):
        result = view(code)
        assert "sub_1000(6,xmm1.f32)" in result, result
    for prep in ("0f57c9 ", "660fefc9 ", "c5f057c9 ", "85c0 7405 0f57c9 eb04 660fefc9 "):
        result = view(setup=prep + first)
        assert "sub_1000(6,f32(0))" in result, result
    for prep in ("85c0 7406 " + single + "eb04 " + single,
                 "85c0 7405 0f57c9 eb04 " + single, "0f57c9 " + single):
        result = view(setup=prep + first)
        assert "sub_1000(6,xmm1.f32)" in result, result
    for prep in ("", double, single + double, "f30f1013 ", "85c0 7404 " + single,
                 single + "ba 03000000 ", single + "ffd0 "):
        result = view(setup=prep + first)
        assert "sub_1000(" not in result, result
    for code in ("f20f2cc1 01c8 c3", "f30f2cc1 01d0 01c8 c3",
                 "0fc6c9 01 f30f2cc1 01c8 c3", "0f57d2 0f15ca f30f2cc1 01c8 c3",
                 "0fc6c9 00 f20f2cc1 01c8 c3",
                 "660f70d1 1b f30f10d1 f20f2cc2 01c8 c3",
                 "0f28d1 0f58d1 f30f2cc2 01c8 c3", "0f28d1 0f57d2 f30f2cc2 01c8 c3",
                 "0f28d1 f30f10d1 f20f2cc2 01c8 c3", "0f28d1 0f1101 89c8 c3"):
        result = view(code)
        assert "sub_1000(" not in result, result
    for name in ("_Z5blendjd", "_Z5blendjfz", "?blend@@YAIIN@Z", "?blend@@YAIIMZZ"):
        result = view(name=name)
        assert "blend(" not in result, result

    # Across a call, XMM6 is nonvolatile on Win64 while XMM2 is not.
    for prefix, suffix in (("f3", "32"), ("f2", "64")):
        for copy, reg in (("0f28d1", "2"), ("0f28f1", "6")):
            start = bytes.fromhex("53 4883ec30 0f29742420 " + copy + " 89cb")
            start += direct(0xe8, 0x1000+len(start), 0x1030)
            start += bytes.fromhex(prefix + "0f2cc" + reg + " 01d8 0f28742420 4883c430 5b c3")
            result = pe_call(exe, path, [start, bytes.fromhex("b8 07000000 c3")],
                             (single if suffix == "32" else double) + first, slots=(0x1000, 0x1040))
            if reg == "6":
                assert f"sub_1000(6,xmm1.f{suffix})" in result, result
            else:
                assert "sub_1000(" not in result, result

    stack = "f30f10442428 31c0 0301 03c2 4401c0 4401c8 c3"
    prep = "f30f11442420 4889d9 ba03000000 41b802000000 41b901000000"
    for name in ("_Z5blendPijjjf", "?blend@@YAIPEAHIIIM@Z"):
        result = view(stack, prep, name)
        assert "blend(rbx,edx=3,2,1,xmm0.f32)" in result, result
        # Keep XMM0 out of the candidate argument bank. The fifth slot
        # retains the old value of scratch XMM4 despite the later load.
        result = view(stack, "0f57e4 " + prep.replace("114424", "116424") + " f30f1026", name)
        assert "blend(rcx,3,2,1,f32(0))" in result, result
    for name in ("_Z5blendPijjjd", "_Z5blendPijjjjj"):
        result = view(stack, prep, name)
        assert "blend(" not in result, result

    # A cached mixed layout must retain its private-spill proof. Force a
    # different caller on the second request so no rendered body is reused.
    parts = [bytes.fromhex(leaf)]
    for ip, value in ((0x1010, 5), (0x1030, 6)):
        start = bytes.fromhex("4883ec38 f30f100b 89542420 b9") + struct.pack("<I", value)
        parts.append(start + direct(0xe8, ip + len(start), 0x1000) + bytes.fromhex("8b542420 4883c438 c3"))
    data, entries = program(parts)
    assert entries == [0x1000, 0x1010, 0x1030]
    struct.pack_into("<I", data, 0x98 + 16, entries[1])
    path.write_bytes(data)
    commands = ["explain 1010", "explain 1030"]
    answers = run(exe, path, commands)
    assert answers == run(exe, path, commands[::-1])[::-1]
    for value, answer in enumerate(answers, 5):
        assert f"sub_1000({value},xmm1.f32)" in text(answer), answer


def check_vector_parts(exe, path):
    # A merged XMM register has both new and untouched lanes. Only a
    # later read of the untouched lanes establishes a vector input.
    for merge, use, known in (
        ("0f 12 d1", "66 48 0f 7e d0", True),   # movhlps, movq
        ("0f 16 d1", "66 48 0f 7e d0", False),  # movlhps, movq
        ("0f 12 d1", "0f 11 11", False),        # movhlps, store all
        ("0f 16 d1", "0f 17 11", True),         # movlhps, store high
        ("0f 12 12", "0f 13 11", True),         # movlps load and store
        ("0f 12 12", "0f 17 11", False),
        ("f3 0f 10 d1", "66 0f 7e d0", True),   # movss, movd
        ("f3 0f 10 d1", "66 48 0f 7e d0", False),
        ("f2 0f 10 12", "0f 11 11", True),      # memory movsd clears high
    ):
        leaf = bytes.fromhex(f"f3 0f 6f 0a {merge} {use} 85 c9 c3")
        view = pe_call(exe, path, [leaf, b"\xc3"], "48 8d 4c 24 10 48 8d 54 24 18")
        assert ("sub_1000(" in view) == known, (merge, use, view)


def check_early_literals(exe, path):
    # The final call reads a constant prepared before one or two
    # other calls. Neither a conditional clobber nor an implicit
    # multiply result can be treated as preservation.
    for helper, count, extra, ok in (("8b01 c3", 1, "", True),
                                     ("8b01 c3", 2, "", True),
                                     ("488901 c3", 2, "", True),
                                     ("8b01 c3", 2, "b6ff", False),
                                     ("8b01 c3", 1, "f7e6", False),
                                     ("85c9 7402 ffc2 c3", 1, "", False),
                                     ("0f45d0 c3", 1, "", False),
                                     ("8b01 c3", 1, "48870a", True),
                                     ("8b01 c3", 1, "488713", False),
                                     ("8b01 c3", 1, "85ff 7405 ba05000000", False),
                                     ("8b01 c3", 1, "ff1510000000", False)):
        # The fixed padding keeps the two targets at separate addresses.
        cases = [bytes.fromhex("8b01 01d0 c3"), bytes.fromhex(helper)]
        code = bytes.fromhex("ba 25000000")
        for _ in range(count):
            code += direct(0xe8, 0x1024+len(code), 0x1010)
        code += bytes.fromhex(extra+" 4889d9")
        view = pe_call(exe, path, cases, code.hex())
        assert ("sub_1000(rbx,37)" in view) == ok, (helper, count, extra, view)
    for consume, write, ok in (("0fb6c2", "b27b", True), ("0fb7c2", "66bafa01", True),
                               ("0fb6c2", "b67b", False), ("0fb7c2", "b27b", False),
                               ("89d0", "66bafa01", False), ("0fb6c2", "b27b 0f95c2", False)):
        view = pe_call(exe, path, [bytes.fromhex(consume+" 0301 c3"), b"\xc3"], write+" 4889d9 4889c7")
        assert any(f"sub_1000(rbx,{v})" in view for v in (123, 506)) == ok, (consume, write, view)


def check_cleanup_inputs(exe, path):
    # A cleanup pad has its own entry. Prove every argument after
    # that entry, even if the protected call had matching assignments.
    # An unassigned RDX can still carry the exception selector.
    for setup, reads, offset, valid in (("89 d9 31 d2", "85 c9 85 d2", 0, True),
                                        ("89 d9", "85 c9 85 d2", 0, False),
                                        ("89 d9", "85 c9", 0, False),
                                        ("89 d9 31 d2", "85 c9 85 d2", 2, False),
                                        ("89 d9 31 d2 45 31 c0", "85 c9 85 d2", 0, False)):
        data = gnu_invoice()
        leaf = bytes.fromhex("48 83 ec 28 " + reads + " 74 06 ff 15 20000000 48 83 c4 28 c3")
        data[0x250:0x250+len(leaf)] = leaf
        struct.pack_into("<I", data, 0x410, 0x1050+len(leaf))
        data[0x44c:0x454] = bytes((255, 255, 1, 4, 13, 5, 24+offset, 0))
        pad = bytes.fromhex(setup)
        pad += direct(0xe8, 0x1018+len(pad), 0x1050)
        pad += b"\xff\x15" + struct.pack("<i", 0x22c0-0x1018-len(pad)-6)
        data[0x218:0x218+len(pad)] = pad
        path.write_bytes(data)
        shown = text(run(exe, path, ["explain 1000"], mode="--session-compact")[0])
        assert ("EH sub_1050(ecx,edx)" in shown) == valid, (setup, reads, offset, shown)

    def cleanup(setup, offset, target, tail="", save=0x30):
        data = gnu_invoice()
        if tail:
            body = bytes.fromhex(tail)
            data[0x23b:0x23b+len(body)] = body
            struct.pack_into("<I", data, 0x404, 0x103b+len(body))
            data[0x447] = save
        leaf = bytes.fromhex(target)
        data[0x250:0x250+len(leaf)] = leaf
        struct.pack_into("<I", data, 0x410, 0x1050+len(leaf))
        data[0x44c:0x454] = bytes((255, 255, 1, 4, 13, 5, 24+offset, 0))
        pad = bytes.fromhex(setup)
        pc = 0x1018+len(pad)
        pad += direct(0xe8, pc, 0x1050)
        pad += b"\xff\x15" + struct.pack("<i", 0x22c0-0x1018-len(pad)-6)
        data[0x218:0x218+len(pad)] = pad
        path.write_bytes(data)
        query = f"explain call:rva:{pc:x} 1"
        first, normal, repeat = run(exe, path, [query, "explain 1000", query], mode="--session-compact")
        assert first == repeat and text(first).startswith("EH "), first
        if tail:
            assert "unresolved indirect jump" in normal["scope"], normal
        return first

    # A resolved integer layout still needs a write on every entry.
    # Check the two definitions independently at a shared landing call.
    def single(setup, offset=0):
        return text(cleanup(setup, offset, "488b01 c3"))

    assert single("488d4b10") == "EH sub_1050(rbx+16)"
    assert single("488d4b10 c5f877") == "EH sub_1050(rbx+16)"
    assert single("4889d9 4883c308") == "EH sub_1050(rbx@+0x1018)"
    assert single("7405 4889d9 eb03 4889f1") == "EH sub_1050(one of {rbx, rsi})"
    assert "sub_1050(" not in single("488d4b10 c5f877", 4)
    for other in ("7404 488d4b10", "488d4b10 31d2", "4889d9 41b801000000"):
        assert "sub_1050(" not in single(other), other

    # A point request can show a landing pad's own writes. A later
    # entry, a path skipping one write or an overlapping byte clobber
    # must not inherit the earlier value from a neighboring block.
    def check_prior(setup, offset, expected, tail="", save=0x30):
        first = cleanup(setup, offset, "4883ec28 85c9 85d2 7406 ff1520000000 4883c428 c3", tail, save)
        seen = tuple(v for v in ("ecx=0", "edx=0") if v in text(first))
        assert seen == expected, (setup, offset, first)

    for setup, offset, expected in (("31c9 31d2", 0, ("ecx=0", "edx=0")),
                                    ("31c9 31d2", 2, ("edx=0",)),
                                    ("31c9 31d2", 4, ()),
                                    ("7402 31c9 31d2", 0, ("edx=0",)),
                                    ("31c9 31d2 b632", 0, ("ecx=0",))):
        check_prior(setup, offset, expected)

    # The normal exit keeps its unknown target. Only recover constants
    # in the pad after independently checking the complete teardown.
    both = ("ecx=0", "edx=0")
    check_prior("31c9 31d2", 0, both, "4883c430 5b ffe0")
    check_prior("31c9 31d2", 0, both, "4883c430 5b ff20")
    check_prior("31c9 31d2", 2, ("edx=0",), "4883c430 5b ffe0")
    check_prior("31c9 31d2", 0, (), "4883c430 5b ffe0", save=0x60)
    for tail in ("4883c430 5e ffe0", "4883c428 5b ffe0", "4883c430 5b ff24c8", "ffe0"):
        check_prior("31c9 31d2", 0, (), tail)

    def view(*, saved_input=False, short_range=False, wrong_module=False, returns=False, branch=False,
             second=False, cut_start=False):
        data = gnu_invoice()
        struct.pack_into("<I", data, 0x98 + 16, 0x1050)
        data[0x702:0x722] = b"__cxa_free_exception".ljust(32, b"\0")
        if wrong_module:
            data[0x6a0] = ord("x")
        # The protected call consumes RCX. R8 is saved, but only one
        # variant actually needs it upon entering the cleanup.
        code = bytearray.fromhex("53 48 83 ec 20 4c 89 c3 85 d2")
        def indirect(slot):
            code.extend(b"\xff\x15" + struct.pack("<i", slot-0x1000-len(code)-6))
        if branch:
            code += bytes.fromhex("74 02 89 d2")
        start = len(code)
        indirect(0x2150)
        if second:
            code += bytes.fromhex("48 89 c1")
            indirect(0x2150)
        indirect(0x2148)
        pad = len(code)
        code += bytes.fromhex("48 89 d9" if saved_input else "48 89 c1")
        if returns:
            code += bytes.fromhex("48 83 c4 20 5b c3")
        else:
            indirect(0x22c0)
        data[0x200:0x200+len(code)] = code
        struct.pack_into("<I", data, 0x404, 0x1000+len(code))
        data[0x444:0x448] = bytes.fromhex("05 32 01 30")
        ranges = bytes((start+cut_start, 5 if short_range else 6, pad, 0))
        if second:
            ranges += bytes((start+9, 6, pad, 0))
        data[0x44c:0x450] = bytes((255, 255, 1, len(ranges)))
        data[0x450:0x450+len(ranges)] = ranges
        head = bytes.fromhex("48 83 ec 28 48 8d 4c 24 10 ba 07000000")
        caller = head + direct(0xe8, 0x1050+len(head), 0x1000) + bytes.fromhex("48 83 c4 28 c3")
        data[0x250:0x250+len(caller)] = caller
        struct.pack_into("<I", data, 0x410, 0x1050+len(caller))
        path.write_bytes(data)
        return text(run(exe, path, ["explain 1050"])[0])
    shown = view()
    assert "sub_1000(" in shown, shown
    for invalid in (dict(short_range=True), dict(wrong_module=True), dict(returns=True),
                    dict(branch=True, second=True, short_range=True), dict(cut_start=True)):
        shown = view(**invalid)
        assert "sub_1000(" not in shown, (invalid, shown)
    for options in ({}, dict(branch=True), dict(second=True), dict(branch=True, second=True)):
        shown = view(saved_input=True, **options)
        assert "sub_1000(" in shown and ",r8)" in shown, (options, shown)


def check_forwarding(exe, path):
    # The caller copies an indirect call's RAX to the declared second
    # slot, which the callee ignores. Another volatile register is unknown.
    for move, valid in (("48 89 c2", True), ("48 89 ca", False)):
        view = pe_call(exe, path, [bytes.fromhex("8b 01 c3")],
                       "ff d3 " + move + " 48 8d 4c 24 20", ("_Z5totalPKiPv",), (0x1040, 0x1000))
        assert ("total(" in view) == valid and "call rbx" in view, view

    # Preserve a pointer across an opaque call, then forward it in RDX.
    # Neither a truncated copy nor a stale register proves that width.
    for move, valid in (("48 89 f2", True), ("89 f2", False), ("90", False)):
        body = bytes.fromhex("56 48 89 ce 48 83 ec 20 31 c9 ff 15 00020000 " + move +
                             " 48 89 c1 ff 15 00020000 0f 0b")
        view = pe_call(exe, path, [body], "48 8d 4c 24 20", ("_ZN4Bill5quoteEPKc",), (0x1040, 0x1000))
        assert ("Bill::quote(rsp+32)" in view) == valid, view


def check_remote_trials(exe, path):
    # The two callers can be far from the target and from one another.
    # One owner seen in two overlapping windows still counts only once.
    near = "4889d9 41b803000000 f20f100f"
    bad = near+" 41b907000000"
    wide = "4889d9 ba04000000 41b803000000 41b902000000 c7442420 07000000"
    mixed = "f20f2cc1 0301 4401c0 85c0 7401 c3 cc"
    stack = "8b442428 0301 03c2 4401c0 4401c8 85d2 7406 ff2500010000 c3"

    def check(code, callers, expect, double=False):
        bodies = [bytes.fromhex(code)]
        where = []
        pos = 0x1000+(len(bodies[0])+15)//16*16
        for start, setup in callers:
            if start > pos:
                bodies.append(b"\xc3"+b"\xcc"*(start-pos-1))
            prefix = bytes.fromhex("4881ec08010000")
            for _ in range(2 if double else 1):
                prefix += bytes.fromhex(setup)
                pc = start+len(prefix)
                where.append(pc)
                prefix += direct(0xe8, pc, 0x1000)
            bodies.append(prefix+bytes.fromhex("4881c408010000 c3"))
            pos = start+(len(bodies[-1])+15)//16*16
        data, _ = program(bodies)
        struct.pack_into("<I", data, 0x98+16, callers[0][0])
        path.write_bytes(data)
        queries = [f"explain call:rva:{pc:x} 1" for pc in where]
        result = run(exe, path, queries + queries[::-1], mode="--session-compact")
        rows = [text(x) for x in result]
        assert rows == rows[::-1], rows
        assert all(("sub_1000(" in row) == expect for row in rows), rows

    integer = "8b01 03c2 85c0 7401 c3 cc"
    pair = "4889d9 ba04000000"
    for code, group, longer in ((mixed, near, bad), (stack, wide, wide+" c7442428 03000000"),
                                (integer, pair, pair+" 41b803000000")):
        check(code, [(0x62100, group), (0x64100, group)], True)
        check(code, [(0x62100, group)], False, True)
        check(code, [(0x40100, group), (0x42100, group)], True)
        check(code, [(0x40100, group)], False, True)
        check(code, [(0x40100, group), (0x42100, longer)], False)
        check(code, [(0x30100, longer), (0x62100, group), (0x64100, group)], False)
        check(code, [(0x62100, group), (0x64100, group), (0x66100, longer)], False)
    check(integer, [(0x30100, pair+" c7442420 03000000"), (0x62100, pair), (0x64100, pair)], False)
    check(mixed, [(0x61100, near+" 48898424e8000000"), (0x65100, near)], True)


def check_indirect_child(exe, path):
    # The leaf either returns or jumps indirectly. The parent takes
    # an unchanged first parameter and prepares its own second input.
    for before, read, write, valid in (
        ("", "8b01", "f20f100b 4889f9", True),
        ("", "8b02", "f20f100b 4889f9", False),
        ("", "4889d1 8b01", "f20f100b 4889f9", False),
        ("4889d9", "8b01", "f20f100b 4889f9", False),
        ("", "8b01", "f30f100b 4889f9", False),
        ("", "8b01", "f20f100b", False),
    ):
        start = bytes.fromhex("4883ec38 f20f114c2420 488d542420 " + before)
        parent = start + direct(0xe8, 0x1000+len(start), 0x1020) + bytes.fromhex("4883c438 c3")
        child = bytes.fromhex(read+" 85c0 7402 ff22 c3")
        setup = bytes.fromhex("4883ec28 " + write)
        caller = setup + direct(0xe8, 0x1030+len(setup), 0x1000) + bytes.fromhex("4883c428 c3")
        data, entries = program([parent, child, caller])
        assert entries == [0x1000, 0x1020, 0x1030]
        struct.pack_into("<I", data, 0x98+16, 0x1030)
        data[0x40c:0x418] = data[0x418:0x424]
        struct.pack_into("<I", data, 0x98+140, 24)
        path.write_bytes(data)
        view, = run(exe, path, ["explain entry"], mode="--session-compact")
        assert ("sub_1000(rdi,xmm1.f64)" in text(view)) == valid, view


def check_scalar_home_slot(exe, path):
    # Only the low bytes stored in the original Win64 home qualify.
    def ask(save, suffix="", use="488d542438", setup="f20f100b 4889f9", before=""):
        body = bytes.fromhex("4883ec28 8b01 " + before + " " + save + " " + suffix + " " + use +
                            " ff15 01010000 4883c428 c3")
        entry = 0x1000 + (len(body)+15)//16*16
        return pe_call(exe, path, [body], setup, slots=(0x1000, entry))
    store = "f20f114c2438"
    assert "sub_1000(rdi,xmm1.f64)" in ask(store)
    assert "sub_1000(rdi,xmm1.f32)" in ask("f30f114c2438", setup="f30f100b 4889f9")
    for v in [ask(store, suffix="c644243a 01"), ask(store, use="488d542439"),
              ask("f20f114c2430", use="488d542430"), ask(store, setup="f30f100b 4889f9"),
              ask(store, before="85c0 7406"), ask("0f57c9 "+store)]:
        assert "sub_1000(" not in v, v


def check_scalar_scratch(exe, path):
    def ask(prefix):
        leaf = bytes.fromhex("f30f2cc1 0301 4883ec28 ff1500010000 4883c428 c3")
        return pe_call(exe, path, [leaf], prefix, slots=(0x1000, 0x1020))
    before = "f30f100b "
    pointer = "4889f9 "
    # Consume XMM0 locally before setting RCX, or consume RDX
    # as the address of the final typed load for XMM1.
    for x in ("0f57c0 "+before+"0f2fc1 "+pointer,
              "f30f1003 "+before+"f30f58c8 "+pointer,
              "4889f2 f30f100a "+pointer):
        view = ask(x)
        assert "sub_1000(rdi,xmm1.f32)" in view, view
    for x in ("4889f2 f30f100b "+pointer,
              before+"f30f1003 "+pointer, before+"0f57c0 0f2fc1 ",
              "0f57c0 "+before+"0f2fc1 660f7ec1 ",
              "4889f2 f30f100a ba00000000 "+pointer):
        view = ask(x)
        assert "sub_1000(" not in view, view


    # An integer assignment can precede a scratch XMM computation.
    # An earlier GPR can supply a conversion or a checked address.
    for x in (pointer + "f30f1003 " + before + "f30f58c8",
              "4889f2 f30f2aca " + pointer, "4889f2 8b02 " + before + pointer,
              "4889f2 85d2 7401 90 " + before + pointer):
        view = ask(x)
        assert "sub_1000(" in view and "xmm1.f32" in view, (x, view)

    # No integer setter on every path, a late low byte write, a bit
    # copy, a competing assignment, or a use only after the XMM write.
    for x in ("85db 7403 " + pointer + "f30f1003 " + before + "f30f58c8",
              pointer + "f30f1003 " + before + "f30f58c8 b104",
              "4889f2 8b02 660f6eca " + pointer, "4889f2 8b02 ba04000000 " + before + pointer,
              "4889f2 " + before + "8b02 " + pointer, "4889f2 89d0 " + before + pointer):
        view = ask(x)
        assert "sub_1000(" not in view, (x, view)


def check_stack_scalar_types(exe, path):
    first = "8b01 01d0 4401c0 4401c8 "
    prep = "4889d9 ba04000000 41b803000000 41b902000000 "
    def show(code, val="0000803f", named=None, gap=""):
        stack = "c7442420 "+val if len(val)==8 else "48b8 "+val+" 4889442420"
        body = bytes.fromhex(first + code + " c3")
        entry = 0x1000+((len(body)+15)//16*16)
        return pe_call(exe, path, [body], prep+stack+gap, names=(named,) if named else (),
                       slots=(0x1060, 0x1000) if named else (0x1000, entry), frame=0x38)

    read = "f30f104c2428 "
    math = "0f57c0 f30f58c1"
    mem = "0f57c0 f30f58442428"
    # Keep the same type when the last store is folded into the call.
    # A move alone, an overwrite or a mixed-width use is insufficient.
    for gap in ("", " 90"):
        for code in (mem, read+math, read+"0f28d1 0f57c0 f30f58c2",
                     "f30f2c442428", "c5fa2c442428", "0f57c0 f30fc244242803", "f30f5a442428"):
            assert "f32(1)" in show(code, gap=gap)
        for code in (read, read+"0f57c9 "+math, read+"f20f58c9", "0f57c0 f20f2a442428",
                     "03442428 "+mem, read+"660f7ec8", read+"f30f10ca "+math):
            assert "0x3f800000" in show(code, gap=gap)
        assert "f32(-0.0)" in show(mem, "00000080", gap=gap)
        assert "0x7f800000" in show(mem,"0000807f", gap=gap)
        assert "0x7fc01234" in show(mem,"3412c07f", gap=gap)
        assert "f32(0.1)" in show(mem,"cdcccc3d", gap=gap)
        assert "f64(0.75)" in show("0f57c0 f20f58442428","000000000000e83f", gap=gap)
        assert "f32(1)" in show(read, named="_Z5blendPjjjjf", gap=gap)
        assert "0x3f800000" in show(read, named="_Z5blendPjjjjj", gap=gap)

    show(mem)
    pc = 0x1020 + 4 + len(bytes.fromhex(prep)) + 8
    focus = f"explain call:rva:{pc:x} 1"
    one, body, asm, two = run(exe, path, [focus, "explain 1020", "function-asm 1020 64", focus])
    assert one == two and "mem32[rsp+32]=0x3f800000" in text(one)
    assert "f32(1)" in text(body) and "0x3f800000" in text(asm).lower()

    # MOVSS/MOVSD can put a live XMM source on the stack. The focused
    # argument may use its earlier value only while this name stays valid.
    def carried(width=32, number=None, helper="89c8 c3", after="90", numeric=True, repeat=False,
                incoming=False, **attrs):
        prefix = "f3" if width == 32 else "f2"
        use = "0f58442428" if numeric else "0f10442428"
        if repeat:
            use += " " + prefix + "0f58442430"
            after = prefix + "0f11742428 " + after
        callee = bytes.fromhex(first + "0f57c0 " + prefix + use + " c3")
        source = "0f28f2" if number is None else prefix + "0f1035 ec0f0000"
        if incoming:
            source = prefix + "0f10742460"
        head = bytes.fromhex("4883ec38 " + source)
        head += direct(0xe8, 0x1030 + len(head), 0x1020)
        head += bytes.fromhex(prep + prefix + "0f11742420 " + after)
        pc = 0x1030 + len(head)
        caller = head + direct(0xe8, pc, 0x1000) + bytes.fromhex("4883c438 c3")
        data, starts = program([callee, bytes.fromhex(helper), caller])
        assert starts == [0x1000, 0x1020, 0x1030]
        struct.pack_into("<I", data, 0x98 + 16, starts[-1])
        if number is not None:
            set_call_literal(data, "f" if width == 32 else "d", number, offset=0x28, **attrs)
        path.write_bytes(data)
        focus = f"explain call:rva:{pc:x} 1"
        one, body, two = run(exe, path, [focus, "explain entry 64", focus], mode="--session-compact")
        assert one["lines"] == two["lines"] and "entry.xmm" not in text(body)
        return text(one)

    for width in (32, 64):
        assert carried(width) == f"sub_1000(rbx,4,3,2,entry.xmm2.f{width})"
        assert carried(width, incoming=True) == f"sub_1000(rbx,4,3,2,entry.slot5.f{width})"
        assert carried(width, 1.25, repeat=True) == f"sub_1000(rbx,4,3,2,f{width}(1.25),f{width}(1.25))"
        for number in (1.25, -0.0):
            assert carried(width, number) == f"sub_1000(rbx,4,3,2,f{width}({number}))"
        for opts in (dict(helper="0f57f6 c3"), dict(numeric=False), dict(writable=True), dict(reloc=True)):
            assert carried(width, 1.25, **opts) == f"sub_1000(rbx,4,3,2,xmm6.f{width})"
        assert carried(width, 1.25, after="0f57f6") == (
            f"sub_1000(rbx,4,3,2,mem{width}[rsp+32]=xmm6.lo{width}@+0x1055)")

    # The load reaches a numeric use in the queued arm, or across a
    # join. A clobber on one incoming edge removes the common origin.
    for arm in ("85c0 7401 c3 ", "85c0 7401 90 "):
        assert "f32(1)" in show(read + arm + math)
    for arm in ("85c0 7403 0f57c9 ", "85c0 7401 90 0f57c9 "):
        assert "0x3f800000" in show(read + arm + math)

    # A real helper overwrites XMM1. Only the nonvolatile low lane
    # survives, and restoring the saved register before use kills it.
    setup = prep + "c7442420 0000803f"
    for reg, restore, numeric in ((6, False, True), (6, True, False), (1, False, False)):
        save = "4883ec38 0f29742420 "
        load = "f30f10742460" if reg == 6 else "f30f104c2460"
        add = "0f57c0 f30f58c6 " if reg == 6 else "0f57c0 f30f58c1 "
        pop = "0f28742420 "
        head = bytes.fromhex(first + save + load)
        code = head + direct(0xe8, 0x1000 + len(head), 0x1030)
        code += bytes.fromhex((pop + add if restore else add + pop) + "4883c438 c3")
        helper = bytes.fromhex("0f57c9 31c0 c3")
        result = pe_call(exe, path, [code, helper], setup, slots=(0x1000, 0x1040), frame=0x38)
        assert ("f32(1)" if numeric else "0x3f800000") in result, result

    # Only the longer pass sees the numeric use or the conflicting
    # integer use. The open arm requires another caller for the trial.
    for early, late, numeric in (("", mem, True), (mem, "03442428", False)):
        code = bytes.fromhex(first + early) + b"\x90" * 500 + bytes.fromhex(late + " 85d2 7402 0f0b c3")
        at = 0x1000 + (len(code) + 15) // 16 * 16
        peer = bytes.fromhex("4883ec38 " + setup)
        peer += direct(0xe8, at + len(peer), 0x1000) + bytes.fromhex("4883c438 c3")
        entry = at + (len(peer) + 15) // 16 * 16
        result = pe_call(exe, path, [code, peer], setup, slots=(0x1000, entry), frame=0x38)
        assert "sub_1000(" in result and ("f32(1)" if numeric else "0x3f800000") in result, result


def check_focused_scalar_sources(exe, path):
    # Knowing a scalar's position and width does not tell us which
    # assignment supplied it. Only the selected call needs this detail.
    def selected(setup, body="f30f2cc1 0301 c3", tail="4889d9"):
        head = bytes.fromhex("4883ec38 " + setup + " " + tail)
        pc = 0x1010 + len(head)
        caller = head + direct(0xe8, pc, 0x1000) + bytes.fromhex("4883c438 c3")
        data, starts = program([bytes.fromhex(body), caller])
        assert starts == [0x1000, 0x1010]
        struct.pack_into("<I", data, 0x98 + 16, starts[1])
        path.write_bytes(data)
        focus = f"explain call:rva:{pc:x} 1"
        first, whole, again = run(exe, path, [focus, "explain entry 64", focus], mode="--session-compact")
        assert first["lines"] == again["lines"] and "[prior " not in text(whole)
        return text(first)

    load = "f30f104f04 "
    for setup, expected in ((load, "xmm1.lo32=[rdi+4]"), ("0f28ce", "xmm1=xmm6"),
                            ("660f6ecb", "xmm1.lo32=ebx"), ("f30f58ce 90", "addss xmm1, xmm6")):
        assert selected(setup) == f"sub_1000(rbx,xmm1.f32) [prior {expected}@+0x1014]"
    assert selected("f30f5ace", "f20f2cc1 0301 c3") == (
        "sub_1000(rbx,xmm1.f64) [prior cvtss2sd xmm1, xmm6@+0x1014]")
    assert selected(load + "f30f104f08") == "sub_1000(rbx,xmm1.f32) [prior xmm1.lo32=[rdi+8]@+0x1019]"
    assert selected("0f57c0 f30f104f08", "f30f58c1 c3", "") == (
        "sub_1000(f32(0),xmm1.f32) [prior xmm1.lo32=[rdi+8]@+0x1017]")
    for setup in (load + "0f57c9", load + "0f28f1", load + "ffd3", "85c0 7405 " + load):
        assert "[prior " not in selected(setup)

    # The declaration retains the second position, but no instruction
    # of the leaf uses XMM1. Do not add a setter for an unused scalar.
    pe_call(exe, path, [bytes.fromhex("8b01 c3")], load + "4889d9", ("_Z5blendPjf",), (0x1060, 0x1000))
    row = text(run(exe, path, ["explain call:rva:100c 1"])[0])
    assert "blend(rbx,xmm1.f32)" in row and "[prior " not in row, row

    # Low XMM lanes retain the original copy's address. A later
    # assignment on just one predecessor invalidates the projection.
    assert selected("0f28f2 85db 7403 0f28f2 0f28ce") == (
        "sub_1000(rbx,entry.xmm2.f32) [prior xmm1=xmm6@+0x101e]")
    for write in ("0f28f3", "0f57f6", "c5fc77"):
        assert selected(f"0f28f2 85db 7403 {write} 0f28ce") == (
            "sub_1000(rbx,xmm1.f32) [prior xmm1=xmm6@+0x101e]")

    # The incoming slot must still hold its original value. Neither
    # shadow space nor an address taken before a byte write suffices.
    for prefix, width in (("f3", 32), ("f2", 64)):
        body = prefix + "0f2cc1 0301 c3"
        entry = f"sub_1000(rbx,entry.slot5.f{width})"
        load = prefix + "0f10742460 0f28ce"
        assert selected(prefix + "0f104c2460", body) == (
            entry + f" [prior xmm1.lo{width}=[rsp+96]@+0x1014]")
        assert selected(load, body) == entry + " [prior xmm1=xmm6@+0x101a]"
        assert selected("4889e5 " + prefix + "0f107560 0f28ce", body).startswith(entry)
        assert selected("488d542458 8802 " + load, body).startswith(entry)
        same = prefix + "0f10742460 " + prefix + "0f107c2460 85db 7403 0f28f7 0f28ce"
        assert selected(same, body).startswith(entry)
        for setup in ("88442461 " + load, "488d542460 8802 " + load, "8807 " + load, "ffd3 " + load,
                      same.replace("7c2460", "7c2468"),
                      "85db 7401 90 " + load, prefix + "0f10742458 0f28ce",
                      prefix + "0f10742464 0f28ce"):
            assert selected(setup, body).startswith(f"sub_1000(rbx,xmm1.f{width}) [prior xmm1=xmm6@")

    def carried(width=32, value=None, helper="89c8 c3", before="", copy="0f28ce",
                writable=False, reloc=False, unwind=False):
        prefix = "f3" if width == 32 else "f2"
        callee = bytes.fromhex(prefix + "0f2cc1 0301 c3")
        src = "0f28f2" if value is None else prefix + "0f1035 fc0f0000"
        head = bytes.fromhex("4883ec38 " + src + " " + before)
        head += direct(0xe8, 0x1020 + len(head), 0x1010) if helper else bytes.fromhex("ffd3")
        head += bytes.fromhex(copy + " 4889d9")
        pc = 0x1020 + len(head)
        caller = head + direct(0xe8, pc, 0x1000) + bytes.fromhex("4883c438 c3")
        data, starts = program([callee, bytes.fromhex(helper or "c3"), caller])
        assert starts == [0x1000, 0x1010, 0x1020]
        struct.pack_into("<I", data, 0x98 + 16, starts[-1])
        set_call_literal(data, "f" if width == 32 else "d", 0 if value is None else value,
                         writable, reloc, offset=0x28)
        if unwind:
            struct.pack_into("<I", data, 0x414, 0x2024)
            data[0x424:0x428] = bytes.fromhex("01000000")
        path.write_bytes(data)
        focus = f"explain call:rva:{pc:x} 1"
        first, whole, again = run(exe, path, [focus, "explain entry 64", focus], mode="--session-compact")
        assert first["lines"] == again["lines"] and "[prior " not in text(whole) and "entry.xmm" not in text(whole)
        return text(first), first["scope"]

    for width in (32, 64):
        assert carried(width)[0] == f"sub_1000(rbx,entry.xmm2.f{width}) [prior xmm1=xmm6@+0x102c]"
        prior = " [prior xmm1=xmm6@+0x1031]"
        for value in (1.25, -0.0):
            assert carried(width, value)[0] == f"sub_1000(rbx,f{width}({value}))" + prior
        clear = "85db 7403 0f57f6"
        assert f"sub_1000(rbx,f{width}(0))" in carried(width, 0.0, before=clear)[0]
        assert f"sub_1000(rbx,xmm1.f{width})" in carried(width, -0.0, before=clear)[0]
        other = ("f2" if width == 32 else "f3") + "0f1035 f40f0000"
        assert f"sub_1000(rbx,xmm1.f{width})" in carried(width, 1.25, before=other)[0]
        for value, options in ((1.25, dict(writable=True)), (1.25, dict(reloc=True)),
                               (float("inf"), {}), (float("nan"), {})):
            assert carried(width, value, **options)[0] == f"sub_1000(rbx,xmm1.f{width})" + prior
    assert carried(copy="c5f210ce")[0] == (
        "sub_1000(rbx,entry.xmm2.f32) [prior xmm1.lo32=xmm6.lo32@+0x102c]")
    assert "entry.xmm2.f32" in carried(before="c5f877")[0]
    for options in (dict(before="c5fc57f6"), dict(before="0f28e2", copy="0f28cc"), dict(helper="")):
        assert "sub_1000(rbx,xmm1.f32)" in carried(**options)[0]
    for helper in ("0f57f6 c3", "85db 7403 0f57f6 c3", "0f57f6 ffd3 c3", "c5fc77 ffd3 c3"):
        assert "sub_1000(rbx,xmm1.f32)" in carried(helper=helper, unwind=True)[0]
    row, scope = carried(helper="ffd3 c3", unwind=True)
    assert "entry.xmm2.f32" in row and "assumes Win64 callee-save" in scope


def check_nested_scalar(exe, path):
    def call(prefix="", child="f30f2cc1 01c8 c3", prepare="f30f100b b906000000"):
        start = bytes.fromhex("4883ec28 " + prefix)
        worker = start + direct(0xe8, 0x1000 + len(start), 0x1020) + bytes.fromhex("83c001 4883c428 c3")
        leaf = bytes.fromhex(child)
        return pe_call(exe, path, [worker, leaf], prepare, slots=(0x1000, 0x1030))
    assert "sub_1000(6,xmm1.f32)" in call()
    # XMM2 becomes XMM1. EDX remains the second input of the outer function.
    result = call("01d1 0f28ca", prepare="f30f1013 ba02000000 b906000000")
    assert "sub_1000(6,edx=2,xmm2.f32)" in result, result
    assert "sub_1000(6)" in call("0f57c9", prepare="b906000000")
    double = "f20f2cc1 01c8 c3"
    assert "sub_1000(6,xmm1.f64)" in call(child=double, prepare="f20f100b b906000000")
    for result in (call(child=double), call("0fc6c901"), call(child="f30f2cc1 01c8 f20f2cc1 c3")):
        assert "sub_1000(" not in result, result


def check_scalar_preservation(exe, path):
    # A direct integer helper leaves the scalar live. Compiler-local
    # register allocation may use a volatile lane across this call.
    def view(helper, before="", use="f30f58c1"):
        start = bytes.fromhex("4883ec28 " + before)
        worker = start + direct(0xe8, 0x1000+len(start), 0x1020)
        worker += bytes.fromhex("f30f2ac0 " + use + " 4883c428 c3")
        child = bytes.fromhex(helper + " 89c8 c3")
        caller = bytes.fromhex("4883ec28 f30f100b b906000000")
        caller += direct(0xe8, 0x1030+len(caller), 0x1000) + bytes.fromhex("4883c428 c3")
        data, slots = program([worker, child, caller])
        assert slots == [0x1000, 0x1020, 0x1030]
        struct.pack_into("<I", data, 0x98+16, 0x1030)
        # Verify the worker's allocation and the helper's leaf record.
        for off in (8, 16):
            struct.pack_into("<I", data, 0x98+240+40+off, 48)
        struct.pack_into("<I", data, 0x408, 0x2024)
        struct.pack_into("<I", data, 0x414, 0x202c)
        data[0x424:0x430] = bytes.fromhex("01040100 04420000 01000000")
        path.write_bytes(data)
        brief, = run(exe, path, ["explain entry"])
        return text(brief)

    for helper in ("", "0f57c0", "0f57d2", "c5f877", "85c9 7403 0f57d2"):
        row = view(helper)
        assert "sub_1000(6,xmm1.f32)" in row, row
    # All paths, including an alternate overwrite. Treat a write
    # through the YMM alias or a state reset as a clobber.
    for helper in ("0f57c9", "c5f457c9", "c5fc77", "85c9 7403 0f57c9", "ffd0"):
        row = view(helper)
        assert "xmm1.f32" not in row, row
    for helper, kept in (("0f57c9", True), ("0f57e4", False)):
        row = view(helper, "0f28e1", "f30f58c4")
        assert ("sub_1000(6,xmm1.f32)" in row) == kept, row


def check_after_chained_rows(exe, path):
    # The last row of a coalesced function is followed by a two-byte
    # gap and a leaf. The byte at the end of the gap must be padding.
    start = bytes.fromhex("4883ec28 b906000000 f30f100b")
    caller = start + direct(0xe8, 0x1030+len(start), 0x1020) + bytes.fromhex("4883c428 c3")
    before = bytes.fromhex("4883ec28") + b"\x90"*21 + bytes.fromhex("4883c428 c3")
    leaf = bytes.fromhex("f30f2cc1 01c8 c3")
    data, slots = program([before, leaf, caller])
    assert slots == [0x1000, 0x1020, 0x1030]
    struct.pack_into("<I", data, 0x98+16, 0x1030)
    for off in (8, 16):
        struct.pack_into("<I", data, 0x98+240+40+off, 60)
    main = (0x1000, 0x1010, 0x2024)
    struct.pack_into("<6I", data, 0x400, *main, 0x1010, 0x101e, 0x202c)
    data[0x424:0x430] = bytes.fromhex("01040100 04420000 21000000")
    data[0x430:0x43c] = struct.pack("<3I", *main)
    for gap, valid in (("cccc", True), ("9090", True), ("eb00", False), ("b800", False)):
        data[0x21e:0x220] = bytes.fromhex(gap)
        path.write_bytes(data)
        brief, = run(exe, path, ["explain entry"])
        assert ("sub_1020(6,xmm1.f32)" in text(brief)) == valid, (gap, brief)


def check_dispatch_inputs(exe, path):
    from test_native_switch_forms import fixture

    # Load a selector and update the object before dispatch. A local
    # switch does not pass this object to an unknown tail callee.
    code = bytearray.fromhex("8b 01 89 41 04 83 f8 03 77 36 89 c0 48 8d 15")
    code += struct.pack("<i", 0x2000 - 0x1000 - len(code) - 4)
    code += bytes.fromhex("48 63 04 82 48 01 d0 ff e0")
    data = fixture(code)
    struct.pack_into("<4i", data, 0x400, *(x-0x2000 for x in (0x1048, 0x1050, 0x1058, 0x1060)))
    dest = 0x1080
    prefix = bytes.fromhex("48 83 ec 28 48 8d 4c 24 20")
    caller = prefix + direct(0xe8, dest+len(prefix), 0x1000) + bytes.fromhex("48 83 c4 28 c3")
    data[0x280:0x280+len(caller)] = caller
    struct.pack_into("<II", data, 0x98+136, 0x20e0, 24)
    struct.pack_into("<III", data, 0x4ec, dest, dest+len(caller), 0)
    struct.pack_into("<I", data, 0x98+16, dest)
    # An extra argument in one arm, an invalid table entry, or echoing
    # the written pointer as a result all prevent closing the layout.
    for pos, patch in ((0, b""), (0x258, bytes.fromhex("44 89 c8 c3")),
                       (0x40c, struct.pack("<i", 0x1051-0x2000)), (0x248, bytes.fromhex("48 89 c8 c3"))):
        variant = data.copy()
        variant[pos:pos+len(patch)] = patch
        path.write_bytes(variant)
        brief, _, again = run(exe, path, ["explain entry", "explain 1000", "explain entry"])
        assert brief == again and ("sub_1000(rsp+32)" in text(brief)) == (not patch), (pos, brief)

    # With no unwind row, a closed leaf can still have an in-range
    # table. An edge into a neighboring function is not a local case.
    for offset in (0x1060, 0x1051, dest):
        variant = data.copy()
        struct.pack_into("<II", variant, 0x98+136, 0x20ec, 12)
        struct.pack_into("<i", variant, 0x40c, offset-0x2000)
        path.write_bytes(variant)
        brief, = run(exe, path, ["explain entry"])
        assert ("sub_1000(rsp+32)" in text(brief)) == (offset == 0x1060), brief

    # The same local dispatch is reachable through a direct helper.
    # Validate all its arms under the parent's usual probe allowance.
    target = 0x10a0
    wrapper = bytes.fromhex("48 83 ec 28") + direct(0xe8, dest+4, 0x1000) + bytes.fromhex("48 83 c4 28 c3")
    outer = prefix + direct(0xe8, target+len(prefix), dest) + bytes.fromhex("48 83 c4 28 c3")
    data[0x280:0x280+len(wrapper)] = wrapper
    data[0x2a0:0x2a0+len(outer)] = outer
    struct.pack_into("<II", data, 0x98+136, 0x20e0, 36)
    struct.pack_into("<III", data, 0x4ec, dest, dest+len(wrapper), 0)
    struct.pack_into("<III", data, 0x4f8, target, target+len(outer), 0)
    struct.pack_into("<I", data, 0x98+16, target)
    for valid in (True, False):
        if not valid:
            data[0x258:0x25c] = bytes.fromhex("44 89 c8 c3")
        path.write_bytes(data)
        answer = text(run(exe, path, ["explain entry"])[0])
        assert ("sub_1080(rsp+32)" in answer) == valid, (valid, answer)

    # A single dissenting switch arm invalidates an otherwise exact
    # consensus, even when the call is also a shared jump target.
    data = fixture(code)
    struct.pack_into("<4i", data, 0x400, *(x-0x2000 for x in (0x1048, 0x1050, 0x1058, 0x1060)))
    for offset in range(0x48, 0x68, 8):
        data[0x200+offset:0x205+offset] = direct(0xe9, 0x1000+offset, 0x1070)
    data[0x270:0x276] = direct(0xe8, 0x1070, dest) + b"\xc3"
    data[0x280:0x283] = bytes.fromhex("8b 01 c3")
    struct.pack_into("<II", data, 0x98+136, 0x20e0, 24)
    struct.pack_into("<III", data, 0x4ec, dest, dest+3, 0)
    for conflict in (False, True):
        if conflict:
            data[0x258:0x260] = bytes.fromhex("4c 89 c1") + direct(0xe9, 0x105b, 0x1070)
        path.write_bytes(data)
        line, = run(exe, path, ["explain call:rva:1070 1"], mode="--session-compact")
        assert ("sub_1080(rcx)" if conflict else "sub_1080(entry.rcx)") in text(line), line


def check_bounded_frame_indices(exe, path):
    setup = bytes.fromhex("4883ec38 c744242007000000 41b904000000 41b803000000 ba02000000 4889d9")
    pc = 0x1000 + len(setup)
    epilogue = bytes.fromhex("4883c428 c3")
    for guard, access, valid in (
        ("89c8 83f803 77", "8b448418", True),
        ("89c8 83f802 77", "01448418 8b44841c", True),
        ("89c8 83f803 77", "01448418 8b44841c", False),  # second access crosses the frame
        ("89c8 83f804 77", "8b448418", False),
        ("83f903 77", "8b448c18", False),  # high half of RCX unknown
        ("89c8 83f803 7f", "8b448418", False),  # signed compare permits negative values
        ("89c8 85d2 7405 83f803 77", "8b448418", False),  # bypass the upper bound
        ("89c8 83f803 77", "03448418 85d2 75f8", False),  # loop bypasses the guard
        ("89c8 83f801 77", "660f57c0 f20f1144c418", True),
        ("89c8 83f802 77", "660f57c0 f20f1144c418", False),
    ):
        taken = bytes.fromhex(access + " 01d0 4401c0 4401c8 03442450") + epilogue
        body = bytes.fromhex("4883ec28 " + guard) + bytes([len(taken)]) + taken + epilogue
        caller = setup + direct(0xe8, pc, 0x1030) + bytes.fromhex("4883c438 c3")
        data, offsets = program([caller, body])
        assert offsets == [0x1000, 0x1030]
        # A 40-byte frame with no exception handler.
        section = 0x98+240+40
        struct.pack_into("<I", data, len(data)-4, 0x2018)
        data += bytes.fromhex("01 04 01 00 04 42 0000")
        struct.pack_into("<III", data, section+8, 32, 0x2000, 32)
        path.write_bytes(data)
        query = f"explain call:rva:{pc:x} 1"
        first, _, again = run(exe, path, [query, "explain 1030", query], mode="--session-compact")
        assert first["lines"] == again["lines"]
        if valid:
            assert text(first) == "sub_1030(rbx,edx=2,3,4,mem32[rsp+32]=7)", (guard, access, first)
        else:
            assert "sub_1030(" not in text(first), (guard, access, first)


def check_loop_switch_inputs(exe, path):
    from test_native_switch_forms import fixture

    # A back edge from a case enters after the table base was loaded.
    # Preserve the slot order when several selectors share an arm.
    dest = 0x1080
    code = bytearray.fromhex("53 4c8d1d")
    code += struct.pack("<i", 0x2000-0x1000-len(code)-4)
    code += bytes.fromhex("8b01 83f803 7731 89c0 49630483 4c01d8 ffe0")
    data = fixture(code)
    data[0x240:0x244] = bytes.fromhex("31c0 5b c3")
    data[0x258:0x260] = bytes.fromhex("4489c0 4401c8 5bc3")
    data[0x268:0x26e] = bytes.fromhex("8b442430 5bc3")
    struct.pack_into("<4i", data, 0x400, *(v-0x2000 for v in (0x1068,0x1058,0x1048,0x1068)))
    setup = bytes.fromhex("4883ec38 c744242007000000 41b904000000 41b803000000 ba02000000 4889d9")
    pc = dest+len(setup)
    caller = setup + direct(0xe8, pc, 0x1000) + bytes.fromhex("4883c438 c3")
    data[0x280:0x280+len(caller)] = caller
    struct.pack_into("<II", data, 0x98+136, 0x20e0, 24)
    struct.pack_into("<III", data, 0x4ec, dest, dest+len(caller), 0)
    struct.pack_into("<I", data, 0x98+16, dest)
    for change,entry in ((False,0x100a), (True,0x100a), (False,0x100f)):
        variant = data.copy()
        update = bytes.fromhex("89d0" + (" 4983c304" if change else ""))
        case = update + direct(0xe9,0x1048+len(update),entry)
        variant[0x248:0x248+len(case)] = case
        path.write_bytes(variant)
        query = f"explain call:rva:{pc:x} 1"
        first, body, again = run(exe,path,[query,"explain 1000",query],mode="--session-compact")
        assert first["lines"] == again["lines"]
        expected = "sub_1000(rbx,edx=2,3,4,mem32[rsp+32]=7)"
        if change or entry != 0x100a:
            assert "sub_1000(" not in text(first), (change,entry,first)
            assert "unresolved indirect jump" in body["scope"], body
        else:
            assert text(first) == expected, first


def check_window_switch_inputs(exe, path):
    # The jump is in the initial input window. Its last case, including
    # the first use of the fifth argument, is outside that window.
    for fault in ("", "extra", "neighbor", "interior", "bypass", "unmapped"):
        body = bytearray(b"\xcc"*0x870)
        code = bytearray.fromhex("53 8b01 83f803 7738 89c0 4c8d1d")
        code += struct.pack("<i", 0x2018-0x1000-len(code)-4)
        code += bytes.fromhex("49630483 4c01d8 ffe0")
        body[:len(code)] = code
        body[0x40:0x44] = bytes.fromhex("31c0 5b c3")
        cases = [0x1048, 0x1050, 0x1830, 0x1850]
        for ip, read in zip(cases, ("89d0","4489c0","4489c8","8b442430")):
            arm = bytes.fromhex(read+" 5bc3")
            body[ip-0x1000:ip-0x1000+len(arm)] = arm
        if fault == "extra":
            body[0x850:0x85a] = bytes.fromhex("8b442430 03442438 5bc3")
        if fault == "bypass":
            body[0x850:0x855] = direct(0xe9, 0x1850, 0x1008)
        dest = 0x1870
        setup = bytes.fromhex("4883ec38 c744242007000000 41b904000000 41b803000000 ba02000000 4889d9")
        pc = dest+len(setup)
        caller = setup + direct(0xe8, pc, 0x1000) + bytes.fromhex("4883c438 c3")
        data, offsets = program([body, caller])
        assert offsets == [0x1000,dest]
        struct.pack_into("<I", data, 0x98+16, dest)
        if fault == "neighbor":
            cases[-1] = dest
        if fault == "interior":
            cases[-1] = 0x1831
        if fault == "unmapped":
            cases[-1] = 0x3000
        data += struct.pack("<4i", *(ip-0x2018 for ip in cases))
        section = 0x98+240+40
        struct.pack_into("<III", data, section+8, 40, 0x2000, 40)
        path.write_bytes(data)
        query = f"explain call:rva:{pc:x} 1"
        first, _, again = run(exe, path, [query, "explain 1000", query], mode="--session-compact")
        assert first["lines"] == again["lines"]
        if fault:
            assert "sub_1000(" not in text(first), (fault, first)
        else:
            assert text(first) == "sub_1000(rbx,edx=2,3,4,mem32[rsp+32]=7)", first


def check_shared_switch_inputs(exe, path):
    from test_native_switch_forms import fixture

    # Each case copies a different incoming value to R10. The common
    # tail has to be visited with all four origins to see the fifth slot
    # and close the register layout. The default arm returns directly.
    code = bytearray.fromhex("53 8b01 83f803 7738 89c0 4c8d1d")
    code += struct.pack("<i", 0x2000-0x1000-len(code)-4)
    code += bytes.fromhex("49630483 4c01d8 ffe0")
    data = fixture(code)
    struct.pack_into("<I", data, 0x98+240+8, 0x200)
    data[0x240:0x244] = bytes.fromhex("31c0 5b c3")
    cases = (0x1048, 0x1050, 0x1058, 0x1060)
    struct.pack_into("<4i", data, 0x400, *(ip-0x2000 for ip in cases))
    for ip,move in zip(cases, ("4989ca","4989d2","4d89c2","4d89ca")):
        start = ip-0x1000+0x200
        data[start:start+8] = bytes.fromhex(move) + direct(0xe9, ip+3, 0x1080)
    dest = 0x11c0
    setup = bytes.fromhex("4883ec38 c744242007000000 41b904000000 41b803000000 ba02000000 4889d9")
    pc = dest+len(setup)
    caller = setup + direct(0xe8, pc, 0x1000) + bytes.fromhex("4883c438 c3")
    data[0x3c0:0x3c0+len(caller)] = caller
    struct.pack_into("<II", data, 0x98+136, 0x20e0, 24)
    struct.pack_into("<III", data, 0x4ec, dest, dest+len(caller), 0)
    struct.pack_into("<I", data, 0x98+16, dest)
    query = f"explain call:rva:{pc:x} 1"
    for invalid, extra in ((False,False), (True,False), (False,True)):
        variant = data.copy()
        if invalid:
            struct.pack_into("<i", variant, 0x40c, 0x1061-0x2000)
        tail = b"\x90"*260 + bytes.fromhex("4489d0 03442430 " + ("03442438 " if extra else "") + "5bc3")
        variant[0x280:0x280+len(tail)] = tail
        struct.pack_into("<I", variant, 0x4e4, 0x1080+len(tail))
        path.write_bytes(variant)
        first, _, again = run(exe,path,[query,"guards 1000",query],mode="--session-compact")
        assert first == again
        if invalid or extra:
            assert "sub_1000(" not in text(first), first
        else:
            assert text(first) == "sub_1000(rbx,edx=2,3,4,mem32[rsp+32]=7)", first


def check_elf(exe, path):
    data = elf(0)
    strings = b"_Z8subtotaljh\0"
    name_offset = 0x70
    data[0x600 + name_offset:0x600 + name_offset + len(strings)] = strings
    struct.pack_into("<Q", data, 0x700 + 5 * 64 + 32, name_offset + len(strings))
    leaf = bytes.fromhex("40 0f b6 c6 01 f8 c3")
    for row in (0x430, 0x530):
        struct.pack_into("<I", data, row, name_offset)
        struct.pack_into("<Q", data, row + 16, len(leaf))
    data[0x220:0x220 + len(leaf)] = leaf
    setup = bytes.fromhex("bf 09000000 be 07000000")
    caller = setup + direct(0xe8, 0x1030 + len(setup), 0x1020) + b"\xc3"
    data[0x230:0x230 + len(caller)] = caller
    struct.pack_into("<Q", data, 0x448 + 16, len(caller))
    path.write_bytes(data)
    first, repeat = run(exe, path, ["explain 1030", "explain 1030"])
    assert first == repeat
    assert "subtotal(" in text(first) and all(word in text(first) for word in ("9", "7")), first

    # The same template encoding selects the SysV EDI/ESI positions.
    strings = b"_ZN10arithmetic6selectIjEET_S1_S1_\0"
    data[0x600 + name_offset:0x600 + name_offset + len(strings)] = strings
    struct.pack_into("<Q", data, 0x700 + 5 * 64 + 32, name_offset + len(strings))
    leaf = bytes.fromhex("8d 47 0e c3")
    for row in (0x430, 0x530):
        struct.pack_into("<Q", data, row + 16, len(leaf))
    data[0x220:0x220 + len(leaf)] = leaf
    setup = bytes.fromhex("48 83 ec 08 bf 09000000 be 27000000")
    caller = setup + direct(0xe8, 0x1050 + len(setup), 0x1020) + bytes.fromhex("48 83 c4 08 c3")
    data[0x250:0x250 + len(caller)] = caller
    struct.pack_into("<Q", data, 0x700 + 64 + 32, 0x50 + len(caller))
    struct.pack_into("<QQ", data, 0x448 + 8, 0x1050, len(caller))
    path.write_bytes(data)
    first, = run(exe, path, ["explain 1050"])
    assert "arithmetic::select<...>(" in text(first) and "39" in text(first), first


def check_elf_entry_prefix(exe, path):
    data = elf(0)
    # Stripped ET_DYN: only the bounded GNU unwind records establish entries.
    struct.pack_into("<Q", data, 24, 0)
    struct.pack_into("<Q", data, 40, 0)
    struct.pack_into("<HHHH", data, 56, 4, 0, 0, 0)
    struct.pack_into("<QQ", data, 64 + 2*56 + 32, 0x80, 0x80)
    struct.pack_into("<IIQQQQQQ", data, 64 + 3*56, 0x6474e550, 4,
                     0x300, 0x2000, 0x2000, 36, 36, 4)
    entries = (0x1000, 0x1018, 0x1040)
    callee = entries[-1]

    def caller(entry, update):
        setup = bytes.fromhex("48 83 ec 08") + update + bytes.fromhex("be 25000000")
        return setup + direct(0xe8, entry + len(setup), callee) + bytes.fromhex("48 83 c4 08 83 f0 05 c3")

    # TEST EDI,EDI is before the branch and recursive CALL. The second
    # caller overwrites EDI before calling the very same target.
    head = bytes.fromhex("89 f0 85 ff 75 01 c3 53 89 fb 31 f3 8d 76 03 c1 ef 04")
    target = head + direct(0xe8, callee + len(head), callee) + bytes.fromhex("01 d8 5b c3")
    code = (caller(entries[0], b""), caller(entries[1], bytes.fromhex("83 c7 09")), target)
    struct.pack_into("<IiI", data, 0x300, 0x3b031b01, 32, len(entries))
    cie, first_fde = 36, 56
    struct.pack_into("<II12s", data, 0x300 + cie, 16, 0,
                     bytes.fromhex("01 7a 52 00 01 78 10 01 1b"))
    for i, (ip, body) in enumerate(zip(entries, code)):
        offset = 0x200 + ip - 0x1000
        data[offset:offset + len(body)] = body
        fde = first_fde + 20*i
        struct.pack_into("<ii", data, 0x30c + 8*i, ip - 0x2000, fde)
        struct.pack_into("<IIiiI", data, 0x300 + fde, 16, fde + 4 - cie,
                         ip - (0x2000 + fde + 8), len(body), 0)
    path.write_bytes(data)
    first, overwrite, again = run(exe, path, ["explain 1000", "explain 1018", "explain 1000"])
    reverse, warmed = run(exe, path, ["explain 1018", "explain 1000"])
    assert first == again == warmed and overwrite == reverse
    assert "call +0x1040 [esi=37] [in edi=entry.edi]" in text(first), first
    assert "entry.edi" not in text(overwrite) and "call +0x1040" in text(overwrite), overwrite


def check_elf_cutoff_prefix(exe, path):
    # Two callers to one owned entry; only the first keeps incoming R9D.
    # The fallthrough RET is visited before the oversized queued branch.
    positive = "41 54 45 89 cc 45 85 e4 41 5c"
    cases = (
        (positive, True),
        ("41 54 4d 89 cc 45 85 e4 41 5c", False),  # 64-bit physical source
        ("41 54 66 45 89 cc 66 45 85 e4 41 5c", False),
        ("45 31 c9 " + positive, False),  # overwrite before read
        ("85 ff 74 0a " + positive, False),  # bypass read
        ("ff 37 " + positive + " 48 83 c4 08", False),  # memory PUSH, not save
    )
    for head, expected in cases:
        data = elf(0)
        struct.pack_into("<Q", data, 24, 0)  # stripped: no entry or sections
        struct.pack_into("<Q", data, 40, 0)
        struct.pack_into("<HHHH", data, 56, 4, 0, 0, 0)
        struct.pack_into("<QQ", data, 64 + 56 + 32, 0x300, 0x300)
        struct.pack_into("<QQ", data, 64 + 2*56 + 8, 0x500, 0x2000)
        struct.pack_into("<QQ", data, 64 + 2*56 + 32, 0x80, 0x80)
        struct.pack_into("<IIQQQQQQ", data, 64 + 3*56, 0x6474e550, 4,
                         0x500, 0x2000, 0x2000, 36, 36, 4)
        entries = (0x1000, 0x1018, 0x1040)
        def caller(entry, update=b""):
            setup = bytes.fromhex("48 83 ec 08") + update
            return setup + direct(0xe8, entry+len(setup), entries[-1]) + bytes.fromhex("48 83 c4 08 c3")
        target = bytes.fromhex(head + " 85 f6 75 03 31 c0 c3") + b"\x90"*520 + bytes.fromhex("31 c0 c3")
        bodies = (caller(entries[0]), caller(entries[1], bytes.fromhex("41 b9 01000000")), target)
        struct.pack_into("<IiI", data, 0x500, 0x3b031b01, 32, len(entries))
        cie, first_fde = 36, 56
        struct.pack_into("<II12s", data, 0x500+cie, 16, 0, bytes.fromhex("01 7a 52 00 01 78 10 01 1b"))
        for i, (ip, body) in enumerate(zip(entries, bodies)):
            offset = 0x200 + ip-0x1000
            data[offset:offset+len(body)] = body
            fde = first_fde+20*i
            struct.pack_into("<ii", data, 0x50c+8*i, ip-0x2000, fde)
            struct.pack_into("<IIiiI", data, 0x500+fde, 16, fde+4-cie,
                             ip-(0x2000+fde+8), len(body), 0)
        path.write_bytes(data)
        first, changed, again = run(exe, path, ["explain 1000", "explain 1018", "explain 1000"])
        reversed_first, warmed = run(exe, path, ["explain 1018", "explain 1000"])
        assert first == again == warmed and changed == reversed_first
        assert "call +0x1040" in text(first) and "call +0x1040" in text(changed)
        assert ("r9d=entry.r9d" in text(first)) == expected, (head, first)
        assert "r9d=entry.r9d" not in text(changed), changed


def check_itanium_templates(exe, path):
    # These spellings follow GCC's ordinary Itanium lowering, including
    # substitutions that refer to the dependent type rather than its value.
    cases=(
        ("_ZN10arithmetic6selectIjEET_S1_S1_", "8d 41 0e c3",
         "b9 09000000 ba 27000000", "arithmetic::select<...>(9,edx=39)"),
        ("_ZNK10arithmetic6BufferIjE6appendIjEET_S3_S3_", "8b 01 01 d0 c3",
         "48 c7 c1 09000000 ba 07000000 41 b8 29000000", "arithmetic::Buffer<...>::append<...>(9,edx=7,41)"),
        ("_ZN10arithmetic3sumIJjsEEEjDpT_", "0f bf c2 01 c8 c3",
         "b9 09000000 ba 07000000", "arithmetic::sum<...>(9,7)"),
        ("_ZN10arithmetic7layeredIjLj7EEET_PKS1_S1_S1_", "8b 01 01 d0 c3",
         "48 c7 c1 09000000 ba 07000000 41 b8 29000000", "arithmetic::layered<...>(9,edx=7,41)"),
        ("_ZN10arithmetic5weaveIjsEET_S1_T0_S2_S1_", "0f bf c2 45 0f bf c0 44 01 c0 01 c8 c3",
         "b9 09000000 ba 07000000 41 b8 03000000 41 b9 05000000", "arithmetic::weave<...>(9,7,3,5)"),
        ("_ZN10arithmetic4CellIjEC1EPVj", "48 89 11 c3",
         "48 c7 c1 09000000 48 c7 c2 07000000", "arithmetic::Cell<...>::Cell(9,rdx=7)"),
        ("_ZN10arithmetic4CellIjED1Ev", "83 29 01 c3",
         "48 c7 c1 09000000", "arithmetic::Cell<...>::~Cell(9)"),
    )
    for linkage,body,setup,expected in cases:
        call=pe_call(exe,path,[bytes.fromhex(body)],setup,(linkage,),(0x1040,0x1000))
        assert expected in call, (linkage,call)

    for name, linkage in (("floating", "_ZN10arithmetic8floatingIdEEjjT_"),
                          ("varargs", "_ZN10arithmetic7varargsIjEEjT_z")):
        call=pe_call(exe,path,[bytes.fromhex("8d 04 49 c3")],"b9 09000000",
                     (linkage,),(0x1020,0x1000))
        assert f"{name}<...>(" not in call and "ecx=9" in call, call

    # A long owner still participates in matching the complete symbol. Two
    # long aliases sharing that prefix cannot select a call layout.
    owner = "n" * 300
    long_names = tuple(f"_ZN{len(owner)}{owner}6{leaf}IjEET_S1_S1_" for leaf in ("select", "adjust"))
    body = bytes.fromhex("8d 41 0e c3")
    setup = "b9 09000000 ba 27000000"
    resolved = pe_call(exe, path, [body], setup, long_names[:1], (0x1040, 0x1000))
    assert "sub_1040(" in resolved and "39" in resolved, resolved
    ambiguous = pe_call(exe, path, [body], setup, long_names, (0x1040, 0x1000))
    assert "sub_1040(" not in ambiguous, ambiguous
    oversized = "_ZN5000" + "n" * 5000 + "6adjustIjEET_S1_S1_"
    incomplete = pe_call(exe, path, [body], setup, (cases[0][0], oversized), (0x1040, 0x1000))
    assert "select<...>(" not in incomplete and "sub_1040(" not in incomplete, incomplete


def check_stack_replay(exe, path):
    # The fifth position is read before a scalar conversion. The remaining
    # path outlives the register-only probe, even with an earlier RET.
    def view(tail="c3", prefix="f3", padding=1200, branch=False, sixth=False):
        early = bytes.fromhex("8b442428 0301 " + prefix + "0f2cc1 4401c0 4401c8")
        if branch:
            early += bytes.fromhex("85c0 7401 c3")
        body = early + b"\x90"*padding + bytes.fromhex(tail)
        caller = "c7442420 07000000 " + ("c7442428 09000000 " if sixth else "")
        caller += "4889d9 " + prefix + "0f100b 41b8 03000000 41b9 02000000"
        entry = 0x1000 + (len(body)+15)//16*16
        return pe_call(exe, path, [body], caller, slots=(0x1000,entry), frame=0x48)

    assert "sub_1000(rcx,xmm1.f32,3,2,u32(7))" in view()
    assert "sub_1000(rcx,xmm1.f64,3,2,u32(7))" in view(prefix="f2", padding=2140, branch=True)
    late = view("03442430 c3", sixth=True)
    assert "sub_1000(rcx,xmm1.f32,3,2,u32(7),u32(9))" in late, late
    # Reject a skipped stack slot, mixed register banks, a conflicting
    # scalar width, an open jump, an invalid suffix and a second cutoff.
    for tail in ("03442438 c3", "03c2 c3", "f20f2cc1 c3", "ffe3", "0f"):
        bad = view(tail, branch=True)
        assert "sub_1000(" not in bad, (tail,bad)
    assert "sub_1000(" not in view(padding=3900, branch=True)


def check_possible_result_replay(exe, path):
    # The short walk sees a store through RCX and an opaque return.
    # The later arm must supply independent evidence while preserving
    # every input. The caller still has to prepare the entire bank.
    def view(suffix="31c0", padding=1200, stack=True, vector=False, sixth=False):
        start = "4883ec28 " + ("8b442450 0301 " if stack else "8b01 ")
        start += ("f30f2cc1 " if vector else "03c2 ") + "4401c0 4401c8 85c0"
        possible = bytes.fromhex("8901 ff15 00010000 4883c428 c3")
        body = bytes.fromhex(start) + bytes((0x74, len(possible))) + possible
        body += b"\x90"*padding + bytes.fromhex(suffix + " 4883c428 c3")
        setup = ("c7442420 07000000 " if stack else "") + ("c7442428 08000000 " if sixth else "")
        setup += "4889d9 " + ("f30f100b " if vector else "ba04000000 ") + "41b803000000 41b902000000"
        entry = 0x1000 + (len(body)+15)//16*16
        return pe_call(exe, path, [body], setup, slots=(0x1000, entry), frame=0x48)

    assert "sub_1000(rbx,edx=4,3,2,mem32[rsp+32]=7)" in view(padding=2090)
    assert "sub_1000(rcx,xmm1.f32,3,2,u32(7))" in view(vector=True)
    assert "sub_1000(rcx,xmm1.f32,3,2)" in view(vector=True, stack=False)
    assert "3,2,u32(7),u32(8))" in view("03442458", sixth=True)
    # Missing sixth setup, a direct echo, an unknown pointer, an
    # open jump or trap, and a mixed scalar conflict.
    for suffix in ("03442458", "4889c8", "8901 4889c8", "488b01", "ffe3", "0f0b"):
        assert "sub_1000(" not in view(suffix), suffix
    assert "sub_1000(" not in view("f20f2cc1", vector=True)
    assert "sub_1000(" not in view(padding=3900)


def check_pending_register(exe, path):
    # One argument is assigned in pieces. The full write can precede
    # the normal lookback even though the last write is close to CALL.
    # The indirect exit requires independent support from a second caller.
    leaf = bytes.fromhex("8b 44 24 28 03 01 03 c2 44 01 c0 44 01 c8 85 d2 74 06 ff 25 00 01 00 00 c3")
    rest = "48 89 d9 41 b8 03000000 41 b9 02000000 c7442420 07000000"

    prefix = bytes.fromhex("48 83 ec 38 ba 04000000 " + rest)
    peer = prefix + direct(0xe8, 0x1020 + len(prefix), 0x1000) + bytes.fromhex("48 83 c4 38 c3")
    entry = 0x1020 + (len(peer) + 15) // 16 * 16

    def inspect(early, late):
        code = early + "90 " * 14 + "85 c0 " + late + rest
        return pe_call(exe, path, [leaf, peer], code, slots=(0x1000, entry), frame=0x38)

    # Both arms commit a full EDX. A missing setter, a write of only
    # DL, a preceding call or a still unproved loop must remain open.
    for late in ("0f 45 d0 ", "b2 03 "):
        for early in ("89 f2 ", "85 ff 74 04 89 f2 eb 02 89 da "):
            row = inspect(early, late)
            assert "sub_1000(" in row and "rsp+32" in row, row
        for early in ("", "85 ff 74 02 89 f2 ", "85 ff 74 04 89 f2 eb 02 b2 04 ",
                      "89 f2 ff d3 ", "85 ff 74 fc "):
            row = inspect(early, late)
            assert "sub_1000(" not in row, row


def check_stack_joins(exe, path):
    setup = "c7442420 07000000 4889d9 ba 04000000 41b8 03000000 41b9 02000000"

    def view(count, finish="", conditional=True):
        body = bytes.fromhex("8b442428 0301 03c2 4401c0 4401c8 4881ecc8000000")
        for j in range(count):
            offset = 32 + 8*j
            store = bytes.fromhex("48898c24") + offset.to_bytes(4, "little")
            if conditional:
                body += bytes.fromhex("85d2 74") + bytes([len(store)])
            body += store
        body += bytes.fromhex(finish + " 4881c4c8000000 c3")
        entry = 0x1000 + (len(body)+15)//16*16
        return pe_call(exe, path, [body], setup, slots=(0x1000, entry), frame=0x48)

    # Every join has a real incoming path carrying all earlier copies.
    # An actual readback from a possible result buffer is still decisive.
    assert "sub_1000(" in view(12)
    assert "sub_1000(" in view(16, conditional=False)
    assert "sub_1000(" not in view(17, conditional=False)
    for count, conditional in ((9, False), (12, True)):
        assert "sub_1000(" not in view(count, "8901 488b442460", conditional)

    # Store through one pointer and return the other. Combining arms
    # would invent an alias. Changing one write makes it real.
    split = "85d2 7409 8901 4889542478 eb07 "
    assert "sub_1000(" in view(5, split + "8902 48894c2478 488b442478")
    assert "sub_1000(" not in view(5, split + "8901 48894c2478 488b442478")
    joins = "85d2 740190 "
    assert "sub_1000(" in view(0, joins * 290)
    assert "sub_1000(" not in view(0, joins * 550)

    # An opaque call may return a written pointer. A distinct arm with a
    # 32-bit exit rules out a hidden result. Keep that witness at the join.
    wide = bytes.fromhex("48c7c0 ffffffff")
    for result, valid in ((bytes.fromhex("31c0"), True), (wide, False)):
        body = bytes.fromhex("4883ec28 8911 4531c0 4531c9") + b"\x90" * 590
        body += bytes.fromhex("f6c201 740b ff15 00010000 4883c428 c3 85d2 7409")
        body += wide + bytes((0xeb, len(result))) + result + bytes.fromhex("4883c428 c3")
        entry = 0x1000 + (len(body)+15)//16*16
        reply = pe_call(exe, path, [body], "4889d9 ba 07000000", slots=(0x1000, entry), frame=0x38)
        assert ("sub_1000(rbx,edx=7)" in reply) == valid, reply


def check_bounded_peer(exe, path):
    def view(count=2, late="31c0 c3", competing="", visits=530):
        # Keep a normally returning arm. The other arm has too many
        # distinct branch destinations for the call-input worklist.
        body = bytes.fromhex("89c8 01d0 4401c0 85c0 7501 c3 4531c9")
        body += bytes.fromhex("660fefc0 660fefc9 660fefd2 660fefdb")
        body += bytes.fromhex("7401 90") * visits + bytes.fromhex(late)
        call = bytes.fromhex("53 4883ec30 " + competing + " 41b807000000 ba02000000 b903000000")
        caller = call + bytes(5) + bytes.fromhex("4883c430 5b c3")
        data, locs = program([b"\xc3", body] + [caller] * count)
        for address in locs[2:]:
            pc = address + len(call)
            offset = pc-0x1000+512
            data[offset:offset+5] = direct(0xe8, pc, 0x1010)
        # A leaf frame with no language handler.
        table = 0x98+240+40
        _, size, base = struct.unpack_from("<III", data, table+12)
        struct.pack_into("<I", data, base+20, 0x2000+size)
        struct.pack_into("<III", data, table+8, size+4, 0x2000, size+4)
        data += bytes.fromhex("01 00 00 00")
        path.write_bytes(data)
        cmd = f"explain {locs[2]:x}"
        first, second = run(exe, path, [cmd, cmd])
        assert first == second
        return text(first)

    assert "sub_1010(3,edx=2,7)" in view()
    assert "sub_1010(" not in view(count=1)
    for extra in ("41b904000000", "c744242009000000"):
        assert "sub_1010(" not in view(competing=extra)
    # If replay discovers a late stack input or an instruction crossing
    # the function end, peers must not rescue the old short bank.
    for suffix in ("03442428 c3", "0f"):
        late = view(visits=160, late=suffix)
        assert "sub_1010(" not in late and "r8d=7" in late, late
    assert "sub_1010(" not in view(late="0f")


def check_bounded_target(exe, path):
    narrow_exit = bytes.fromhex("89 c8 c3")
    late_exit = bytes.fromhex("31 c0 c3")
    kill_integer = bytes.fromhex("31 d2 45 31 c0 45 31 c9")
    kill_other_xmm = bytes.fromhex("66 0f ef c0 66 0f ef d2 66 0f ef db")
    kill_xmm = kill_other_xmm + bytes.fromhex("66 0f ef c9")
    kill = kill_integer + kill_xmm
    vector_exit = bytes.fromhex("f2 0f 2c c1 c3")
    stack_exit = bytes.fromhex("8b 44 24 30 c3")
    sixth_setup = "c7 44 24 28 2a000000"

    def view(early, late, killed=kill, extra="", padding=500, setup="b9 09000000"):
        body = bytes.fromhex("85 c9 75") + bytes([len(early)]) + early
        body += killed + b"\x90" * padding + late
        entry = 0x1000 + (len(body) + 15) // 16 * 16
        return pe_call(exe, path, [body], setup + " " + extra, slots=(0x1000, entry), frame=0x38)

    positive = view(narrow_exit, late_exit)
    assert "sub_1000(9)" in positive, positive
    # A bounded prefix alone needs an isolated, straight-line caller.
    # Completing the other arm proves the same slot across an earlier
    # call or a control-flow join. A larger read can change the width.
    before = "ff 15 10000000 b9 09000000"
    branch = "85 ff 74 07 b9 09000000 eb 05 b9 0a000000"
    assert "sub_1000(9)" in view(narrow_exit, late_exit, setup=before)
    assert "sub_1000(ecx)" in view(narrow_exit, late_exit, setup=branch)
    assert "sub_1000(u32(9))" in view(narrow_exit, bytes.fromhex("48 89 c8 c3"), setup=before)
    joins = bytes.fromhex("85 c9 74 01 90") * 47
    assert "sub_1000(9)" in view(narrow_exit, joins + late_exit, padding=0, setup=before)
    # A hidden stack read or a bad instruction invalidates the original
    # prefix even when this caller never visibly prepared another slot.
    for finish in (stack_exit, bytes.fromhex("0f")):
        for setup in ("b9 09000000", before, branch):
            partial = view(narrow_exit, finish, setup=setup)
            assert "sub_1000(" not in partial and "call +0x1000" in partial, partial
    # A second, larger probe reaches the conversion on the other path.
    # It still has to see the complete path and prove one scalar width.
    mixed = dict(killed=kill_integer+kill_other_xmm, extra="66 0f ef c9")
    complete = view(narrow_exit, vector_exit, **mixed)
    assert "sub_1000(9,f64(0))" in complete, complete
    # The old cutoff at 960 visits hid the second argument. The longer
    # retry now reaches the scalar conversion and its return. Keep a
    # separate case beyond even the expanded visit allowance.
    delayed = view(narrow_exit, vector_exit, padding=1200, **mixed)
    assert "sub_1000(9,f64(0))" in delayed, delayed
    variable = view(narrow_exit, vector_exit, killed=kill_integer+kill_other_xmm, extra="f2 0f 10 0b")
    assert "sub_1000(9,xmm1.f64)" in variable, variable
    for negative in (view(narrow_exit, stack_exit, extra=sixth_setup),
                     view(narrow_exit, vector_exit, padding=3900, **mixed),
                     view(narrow_exit, vector_exit[:-1] + stack_exit, padding=1200, **mixed),
                     view(narrow_exit, vector_exit[:-1]+bytes.fromhex("f3 0f 2c c1 c3"), **mixed),
                     view(narrow_exit, vector_exit[:-1]+stack_exit, **mixed),
                     view(stack_exit, late_exit, extra=sixth_setup),
                     view(narrow_exit, bytes.fromhex("44 89 c8 c3"), killed=kill_integer[:-3]+kill_xmm,
                          extra="41 b9 07000000")):
        assert "sub_1000(" not in negative, negative

    target = 0x1000 + (len(kill) + 5 + 15) // 16 * 16
    wrapper = kill + direct(0xe9, 0x1000 + len(kill), target)
    body = bytes.fromhex("85 c9 75 03") + narrow_exit + kill + b"\x90" * 500 + stack_exit
    entry = target + (len(body) + 15) // 16 * 16
    transferred = pe_call(exe, path, [wrapper, body], "b9 09000000 " + sixth_setup,
                          slots=(0x1000, entry), frame=0x38)
    assert "sub_1000(" not in transferred, transferred

    # The same cutoff in a child with its own outgoing area should not
    # invalidate a complete parent. Still require fresh preparation and
    # reject an incoming stack argument at the outer call.
    child = bytes.fromhex("85 c9 75 03") + narrow_exit + kill + b"\x90" * 500 + late_exit
    target = 0x1000 + (len(child) + 15) // 16 * 16
    parent = bytes.fromhex("48 83 ec 28 85 c9") + direct(0xe8, target+6, 0x1000)
    parent += bytes.fromhex("48 83 c4 28 c3")
    reset = "ff 15 10000000 b9 07000000"
    for setup, valid in ((reset, True), (reset + " " + sixth_setup, False), ("b9 07000000", False)):
        view = pe_call(exe, path, [child, parent], setup, slots=(target, target+16), frame=0x38)
        assert (f"sub_{target:x}(7)" in view) == valid, (setup, view)

    # The second input is consumed only after reloading its home. An
    # opaque nested call keeps the suffix open even on a complete scan.
    def reload(setup, padding=560, result="31 c0"):
        body = bytes.fromhex("89542410 4883ec28 85c9") + b"\x90" * padding
        body += bytes.fromhex("8b542438 01d1 ff1510000000 " + result + " 4883c428 c3")
        entry = 0x1000 + (len(body) + 15) // 16 * 16
        return pe_call(exe, path, [body], setup, slots=(0x1000, entry), frame=0x38)

    args = "b909000000 ba07000000"
    ready = "ff1510000000 " + args
    for padding in (5, 560, 1200):
        assert "sub_1000(9,edx=7)" in reload(ready, padding)
    for negative in (reload(args), reload("ff1510000000 b909000000"),
                     reload(ready + " 41b803000000"), reload(ready, result="8b442458")):
        assert "sub_1000(" not in negative, negative


def check_lifetime_aliases(exe, path):
    ctor = ("_ZN7grammar7CounterC1Ej", "_ZN7grammar7CounterC2Ej")
    dtor = ("_ZN7grammar7CounterD1Ev", "_ZN7grammar7CounterD2Ev")
    deleting = "_ZN7grammar7CounterD0Ev"
    prepared = "48 c7 c1 09000000 ba 07000000"
    store = bytes.fromhex("89 11 c3")
    destroy = bytes.fromhex("83 29 01 c3")
    vtt = bytes.fromhex("8b 02 44 01 c0 89 01 c3")

    def view(body, names, setup):
        return pe_call(exe, path, [body], setup, names, (0x1040, 0x1000))

    assert "sub_1040(9,edx=7)" in view(store, ctor, prepared)
    assert "sub_1040(9)" in view(destroy, dtor, "48 c7 c1 09000000")
    # A possible VTT survives into the opaque call unless RDX is killed.
    def nested(setup):
        return bytes.fromhex(f"48 83 ec 28 48 8b 01 {setup} ff 10 48 83 c4 28 c3")
    assert "sub_1040(" in view(nested("31 d2"), dtor, "48 c7 c1 09000000")
    assert "sub_1040(" not in view(nested(""), dtor, "48 c7 c1 09000000")
    assert "sub_1040(" not in view(nested("31 d2"), dtor, prepared)
    # The receiver must be consumed as a full address. An ordinary scalar
    # argument read narrowly still needs its declared width at the call.
    wide_ctor = tuple(name[:-1] + "y" for name in ctor)
    byte_store = bytes.fromhex("88 11 c3")
    assert "sub_1040(" in view(byte_store, wide_ctor, "48 c7 c1 09000000 48 c7 c2 07000000")
    for body, names, setup in (
        (bytes.fromhex("8d 41 07 c3"), dtor, "48 c7 c1 09000000"),
        (byte_store, wide_ctor, "48 c7 c1 09000000 b2 07"),
        (vtt, ctor, "48 c7 c1 09000000 48 c7 c2 07000000 41 b8 03000000"),
        (store, ctor, prepared + " 41 b8 03000000"),
        (destroy, dtor + (deleting,), "48 c7 c1 09000000"),
        (destroy, (deleting, dtor[0]), "48 c7 c1 09000000"),
        (store, ("_ZN7grammar9CounterC11fEj", "_ZN7grammar9CounterC21fEj"), prepared),
    ):
        shown = view(body, names, setup)
        assert "sub_1040(" not in shown and "call +0x1040" in shown, shown

    # A complete/base constructor pair with stack parameters. The last
    # input supplies a callback. An extra caller slot (possible VTT
    # shift), missing setter or disagreement in the body must veto it.
    shared = tuple(name[:-1] + "PviyPvPy" for name in ctor)
    six = ("48c744242809000000 48c744242007000000 "
           "41b909000000 41b802000000 ba04000000 b901000000")
    constructor = ("4883ec28 488911 44894108 4c894910 "
                   "488b442450 48894118 ff542458 4883c428 c3")

    def stacked(code=constructor, names=shared, setup=six):
        return pe_call(exe, path, [bytes.fromhex(code)], setup, names, (0x1060, 0x1000), frame=0x38)

    assert "sub_1060(1,4,2,9,u64(7),u64(9))" in stacked()
    floats = tuple(name.replace("viy", "vfy") for name in shared)
    mixed = constructor.replace("44894108", "f30f115108")
    single = six.replace("41b802000000", "f30f1017")
    assert "sub_1060(1,4,xmm2.f32,9,u64(7),u64(9))" in stacked(mixed, floats, single)
    for change in ("b901000000", "ba04000000", "41b909000000", "48c744242007000000"):
        assert "sub_1060(" not in stacked(setup=six.replace(change, ""))
    for row in (stacked(setup="48c744243006000000 " + six),
                stacked(constructor.replace("44894108", "")),
                stacked(constructor.replace("488b442450", "488b442460")),
                stacked(constructor.replace("488b442450", "0fb6442457")),
                stacked(constructor.replace("488b442450", "8b442454")),
                stacked(constructor.replace("488b442450", "31c0 89442450 488b442450")),
                stacked(constructor.replace("ff542458", "488b442458 4889c8")),
                stacked(names=tuple(name.replace("iy", "yy") for name in shared)),
                stacked(names=tuple(name.replace("CounterC", "CounterD") for name in shared)),
                stacked(mixed, floats, single.replace("f30f1017", "f20f1017"))):
        assert "sub_1060(" not in row, row

    def export_case(coff_names):
        data = coff([(name, 0x40) for name in coff_names])
        head = bytes.fromhex("48 83 ec 28 " + prepared)
        body = head + direct(0xe8, 0x1000 + len(head), 0x1040) + bytes.fromhex("48 83 c4 28 c3")
        data[0x200:0x200 + len(body)] = body
        data[0x240:0x240 + len(store)] = store
        struct.pack_into("<I", data, 0x404, 0x1000 + len(body))
        struct.pack_into("<II", data, 0x40c, 0x1040, 0x1040 + len(store))
        struct.pack_into("<II", data, 0x98 + 112, 0x2040, 0x100)
        struct.pack_into("<5I", data, 0x440 + 20, 1, 2, 0x2080, 0x2090, 0x20a0)
        struct.pack_into("<I", data, 0x480, 0x1040)
        struct.pack_into("<II", data, 0x490, 0x20b0, 0x20d0)
        for offset, name in zip((0x4b0, 0x4d0), ctor):
            data[offset:offset + len(name) + 1] = name.encode() + b"\0"
        path.write_bytes(data)
        result, = run(exe, path, ["explain 1000"])
        return text(result)

    assert "sub_1040(9,edx=7)" in export_case((ctor[0],))
    disjoint = export_case(("other_name",))
    assert "sub_1040(" not in disjoint and "call +0x1040" in disjoint, disjoint

    # The ELF dynamic and static names agree on a template's complete and
    # base variants. The original symbol spelling still resolves by address.
    data = elf(0)
    first = b"_ZN7grammar7CounterIjEC1Ej\0"
    second = b"_ZN7grammar7CounterIjEC2Ej\0"
    name_offset = 0x70
    data[0x600 + name_offset:0x600 + name_offset + len(first) + len(second)] = first + second
    struct.pack_into("<Q", data, 0x700 + 5 * 64 + 32, name_offset + len(first) + len(second))
    leaf = bytes.fromhex("89 37 c3")
    for row in (0x430, 0x530):
        struct.pack_into("<I", data, row, name_offset)
        struct.pack_into("<Q", data, row + 16, len(leaf))
    struct.pack_into("<IBBHQQ", data, 0x400 + 24 * 6, name_offset + len(first), 0x12, 0, 1, 0x1020, len(leaf))
    struct.pack_into("<Q", data, 0x700 + 3 * 64 + 32, 7 * 24)
    data[0x220:0x220 + len(leaf)] = leaf
    setup = bytes.fromhex("48 83 ec 08 48 c7 c7 09000000 be 07000000")
    caller = setup + direct(0xe8, 0x1050 + len(setup), 0x1020) + bytes.fromhex("48 83 c4 08 c3")
    data[0x250:0x250 + len(caller)] = caller
    struct.pack_into("<Q", data, 0x700 + 64 + 32, 0x50 + len(caller))
    struct.pack_into("<QQ", data, 0x448 + 8, 0x1050, len(caller))
    path = path.with_suffix(".so")
    path.write_bytes(data)
    result, original = run(exe, path, ["explain 1050", "calls 1050"])
    shown = text(result)
    assert "grammar::Counter<...>::Counter(" in shown and "9" in shown and "7" in shown, shown
    assert original["lines"][0]["rva"] == 0x1050 + len(setup), original


def add_crt_import(data, module, symbol, *, writable=False, delayed=False):
    runtime = 0x2000
    slot = runtime + 0x160
    section = 0x98 + 240 + 40
    _, rva, _, file = struct.unpack_from("<IIII", data, section + 8)
    assert rva == runtime
    data.extend(bytes(file + 512 - len(data)))
    struct.pack_into("<IIII", data, section + 8, 512, rva, 512, file)
    if writable:
        struct.pack_into("<I", data, section + 36, 0xc0000040)
    if delayed:
        struct.pack_into("<II", data, 0x98 + 216, runtime + 0x100, 64)
        struct.pack_into("<8I", data, file + 0x100, 1, runtime + 0x170, 0, slot, runtime + 0x140, 0, 0, 0)
    else:
        struct.pack_into("<II", data, 0x98 + 120, runtime + 0x100, 40)
        struct.pack_into("<5I", data, file + 0x100, runtime + 0x140, 0, 0, runtime + 0x170, slot)
    for off in (0x140, 0x160):
        struct.pack_into("<Q", data, file + off, runtime + 0x1a0)
    assert len(module.encode()) < 48
    struct.pack_into("<48s", data, file + 0x170, module.encode())
    struct.pack_into("<64s", data, file + 0x1a2, symbol.encode())


def check_focused_stack_entries(exe, path):
    # R13 is a temporary. Inspect the value before the outgoing store,
    # including all predecessors, independently of R13 at the call.
    bank = "4889d9 ba04000000 41b803000000 41b902000000"
    same = "4d89c5 85c0 7403 4d89c5"
    different = "4d89c5 85c0 7403 4d89cd"
    narrow = "4d89c5 85c0 7403 4589c5"

    def inspect(prefix, after="", *, wide=False, store64=False, last=False, delayed=None,
                mode="--session-compact"):
        child = bytes.fromhex(("488b442428" if wide else "8b442428") +
                              " 0301 03c2 4401c0 4401c8 85c0 7406 ff2500010000 c3")
        head = bytes.fromhex("4883ec38 " + prefix)
        if delayed is not None:
            head += b"\xff\x15" + struct.pack("<i", 0x2160 - 0x1020 - len(head) - 6)
        store = "4c896c2420" if store64 else "44896c2420"
        head += bytes.fromhex(" ".join([bank, store] if last else [store, after, bank]))
        pc = 0x1020 + len(head)
        data, entries = program([child, head + direct(0xe8, pc, 0x1000) + bytes.fromhex("4883c438 c3")])
        assert entries == [0x1000, 0x1020]
        struct.pack_into("<I", data, 0x98+16, entries[1])
        if delayed is not None:
            add_crt_import(data, "ucrtbase.dll", "malloc", delayed=delayed)
        append_unwind(data, ["01000000", "01040100 04620000"])
        path.write_bytes(data)
        q = f"explain call:rva:{pc:x} 1"
        first, body, repeat = run(exe, path, [q, "explain entry", q], mode=mode)
        old, after_body = run(exe, path, ["explain entry", q], mode=mode)
        assert first["lines"] == repeat["lines"] == after_body["lines"], (first, repeat, after_body)
        assert body["lines"] == old["lines"], (body, old)
        return text(first), first.get("scope", "")

    for mode in ("--session-compact", "--session"):
        assert inspect(same, mode=mode)[0].endswith(",entry.r8d)")
        assert inspect(same, "4d89cd", mode=mode)[0].endswith(",entry.r8d)")
        assert inspect(same, last=True, mode=mode)[0].endswith(",entry.r8d)")
        assert "entry." not in inspect(different, "4d89c5", mode=mode)[0]
    assert inspect(narrow)[0].endswith(",entry.r8d)")
    assert "entry." not in inspect(narrow, wide=True, store64=True)[0]
    assert inspect(same, wide=True, store64=True)[0].endswith(",entry.r8)")
    assert "mem64[rsp+32]=entry.r8@" in inspect(same, store64=True)[0]
    assert "entry." not in inspect(same + " 41b501")[0]
    assert "entry." not in inspect(same, "c744242003000000")[0]
    assert inspect("4d89c5 " + "90 " * 40)[0].endswith(",entry.r8d)")
    # The back edge reaches the very same store with a new value.
    assert inspect("4d89c5", "4d89c5 85c0 75f4")[0].endswith(",entry.r8d)")
    assert "entry." not in inspect("4d89c5", "4d89cd 85c0 75f4")[0]
    line, scope = inspect("4d89c5", delayed=False)
    assert line.endswith(",entry.r8d)") and "callee-save" in scope, (line, scope)
    line, scope = inspect("4d89c5", delayed=True)
    assert "entry." not in line and "callee-save" not in scope, (line, scope)

    # A complete positional slot needs a width, not a second copy of its
    # offset. A changed byte makes the load historical, even if RSP and
    # the outgoing slot are untouched. Check both ends of each interval.
    for tail in ("", "8844242f", "c744243403000000"):
        assert inspect("448b6c2430", tail)[0].endswith(",u32([rsp+48]))"), tail
    for tail in ("88442430", "88442433", "8944242d", "89442433"):
        assert inspect("448b6c2430", tail)[0].endswith(",u32([rsp+48])@+0x1024)"), tail
    # The outgoing store may alias RSI. LEA depends on the base only.
    assert inspect("448b6e08")[0].endswith(",u32([rsi+8])@+0x1024)")
    for tail, value in (("", "rsi+8"), ("4889de", "rsi+8@+0x1024")):
        assert inspect("4c8d6e08", tail, wide=True, store64=True)[0].endswith("," + value + ")")
    assert inspect("4c8b6c2460", wide=True, store64=True)[0].endswith(",entry.slot5.u64)")
    assert "mem64[rsp+32]=entry.slot5.u64@" in inspect("4c8b6c2460", store64=True)[0]
    # A historical read names the load itself. The same instruction
    # can run again with a different base, or the bytes can change.
    load = "448b6e0c"
    expected = ",u32([rsi+12])@+0x1024)"
    for tail in ("85ff 7403 4889de", "c7460c03000000", "4883c604 85c0 75f4", "4d89eb 4d89dd"):
        assert inspect(load + " " + tail)[0].endswith(expected), tail
    assert inspect(load + " 85ff 7403 4889de", "41b501")[0].endswith(expected)
    line, scope = inspect(load, delayed=False)
    assert line.endswith(expected) and "callee-save" in scope, (line, scope)
    line, scope = inspect(load, delayed=True)
    assert "rsi+12" not in line and "callee-save" not in scope, (line, scope)
    # A second load with identical syntax can observe different data.
    for tail in ("85ff 7404 " + load, "85ff 7403 4d89cd", "41b501", "41ffc5", "4d0f45e8"):
        line, _ = inspect(load + " " + tail)
        assert "rsi+12" not in line and "r13d" in line, (tail, line)
    for prefix, value in (("488b4608 4989c5", "u64([rsi+8])@+0x1024"),
                          ("4c8d6e0c 85ff 7403 4889de", "rsi+12@+0x1024"),
                          ("4c8d2dd5ffffff 85ff 7403 4889de", "image+0x1000"),
                          ("4c8b6c2460 85ff 7403 4889de", "entry.slot5.u64")):
        line, _ = inspect(prefix, wide=True, store64=True)
        assert line.endswith("," + value + ")"), line
    line, _ = inspect("488b4608 4189c5", wide=True, store64=True)
    assert "rsi+8" not in line, line
    for opcode, rhs in (("440fb66e08", "u8"), ("440fbe6e08", "i8")):
        line, _ = inspect(opcode + " 85ff 7403 4889de")
        assert line.endswith(",u32(" + rhs + "([rsi+8]))@+0x1024)"), line


def check_focused_origins(exe, path):
    # A one-line selection has no surrounding assignments. Publish only
    # the bits common to all incoming paths at the actual CALL.
    def select(setup="", *, mode="--session-compact", delayed=None, reverse=False, save="48 89 d3"):
        head = bytes.fromhex("48 83 ec 28")
        if delayed is not None:
            head += bytes.fromhex(save)
            head += b"\xff\x15" + struct.pack("<i", 0x2160 - 0x1010 - len(head) - 6)
        head += bytes.fromhex(setup)
        pc = 0x1010 + len(head)
        caller = head + direct(0xe8, pc, 0x1000) + bytes.fromhex("48 83 c4 28 c3")
        data, entries = program([bytes.fromhex("8b 01 c3"), caller])
        assert entries == [0x1000, 0x1010]
        struct.pack_into("<I", data, 0x98 + 16, entries[1])
        if delayed is not None:
            add_crt_import(data, "ucrtbase.dll", "malloc", delayed=delayed)
        path.write_bytes(data)
        query = f"explain call:rva:{pc:x} 1"
        commands = [query, "explain entry 64", f"asm rva:{pc:x} 1"]
        first, body, raw, again, repeat = run(exe, path, commands + commands[:2], mode=mode)
        assert first["lines"] == again["lines"] and body["lines"] == repeat["lines"]
        assert raw["lines"][0]["rva"] == pc and text(raw).startswith("call ")
        if reverse:
            old, after = run(exe, path, [commands[1], query], mode=mode)
            assert body["lines"] == old["lines"] and first["lines"] == after["lines"]
        return text(first), text(body), first.get("scope", "")

    for mode in ("--session", "--session-compact"):
        assert select(mode=mode)[0] == "sub_1000(entry.rcx)"
        line, body, _ = select("48 89 d1", mode=mode, reverse=True)
        assert line == "sub_1000(entry.rdx)" and "sub_1000(rdx)" in body, (line, body)
    # The selected address can belong to an action folded into a guard,
    # or to a call whose register setup moved past an unrelated write.
    line, body, _ = select("85 db 74 08 48 89 d1", reverse=True)
    assert line == "if (ebx) sub_1000(entry.rdx)" and "if (ebx) sub_1000(rdx)" in body
    assert select("85 db 74 08 48 89 d9")[0] == "if (ebx) sub_1000(rbx)"
    assert select("85 db 74 08 48 8b 0a")[0] == "if (ebx) sub_1000(mem64[rdx])"
    line, body, _ = select("48 89 d1 89 77 10", reverse=True)
    assert line == "sub_1000(entry.rdx)" and "[rdi+16]=esi\nsub_1000(rdx)" in body
    assert select("48 89 d1 89 77 10 b1 00")[0] == "cl=0; sub_1000(rcx)"
    # Replaying the projected RAX copy must not hide its proven address.
    line, _, _ = select("48 8d 44 24 20 90 48 89 c1 89 77 10", reverse=True)
    assert line == "sub_1000(rsp+32)"
    assert select("48 89 d1 85 c0 74 03 48 89 d1")[0] == "sub_1000(entry.rdx)"
    assert select("48 89 d1 48 89 01")[0] == "sub_1000(entry.rdx)"
    # ECX=EDX zero-extends the low half. The folded setter still needs
    # its explicit cast when RCX is used as an address.
    assert select("89 d1", reverse=True)[0] == "sub_1000(u32(entry.edx))"
    for setup in (
        "48 89 d1 85 c0 74 03 4c 89 c1",  # RDX or R8
        "48 89 d1 48 01 c1 75 fb",        # loop-carried update
        "48 89 d1 b1 00",                 # CL
        "48 89 d1 85 c0 74 02 89 c9",     # high half cleared on one path only
        "48 99 48 89 d1",                 # CQO implicitly replaces RDX
        "48 89 d3 ff d0 48 89 d9",        # no trusted call boundary
    ):
        line = select(setup)[0]
        assert "sub_1000(" in line and "entry." not in line, (setup, line)
    line, body, scope = select("48 89 d9", delayed=False)
    assert line == "sub_1000(entry.rdx)" and "callee-save" in scope and "sub_1000(rbx)" in body
    for setup, delayed in (("48 89 d9", True), ("48 89 d1", False)):
        line, _, scope = select(setup, delayed=delayed)
        assert "entry." not in line and "callee-save" not in scope, (line, scope)

    # An address can reach the final copy through a join, a loop or a
    # preserved register. The folded copy and a separate row agree.
    same = "488d442420 85d2 7405 488d442420 4889c1"
    for code in (same, same + " 90", same + " 897708", "488d442420 48ffc9 75fb 4889c1",
                 "488d442420 " + "90 " * 20 + "4889c1"):
        line, _, _ = select(code, reverse=True)
        assert line == "sub_1000(rsp+32)", (code, line)
    for code in ("488d442420 488d4804", "488d442420 488d5804 4889d9"):
        assert select(code)[0] == "sub_1000(rsp+36)"
    for code in ("488d442420 85d2 7405 488d442424 4889c1", "488d442420 48ffc8 75fb 4889c1",
                 "488d442420 85d2 7402 89c0 4889c1", "488d5c2420 85d2 7402 b301 4889d9",
                 "488d442420 4883ec08 4883c408 4889c1", "488d442420 50 58 4889c1",
                 "488d442420 f7e7 4889c1", "488d442420 67488d4804", "488d442420 8d4804"):
        line, _, _ = select(code)
        assert "sub_1000(" in line and "rsp+" not in line, (code, line)
    line, body, scope = select("4889d9", delayed=False, save="488d5c2420", reverse=True)
    assert line == "sub_1000(rsp+32)" and "callee-save" in scope and "sub_1000(rbx)" in body
    assert "rsp+" not in select("4889d9", delayed=True, save="488d5c2420")[0]
    assert select("4889d3 85c0 7403 4889d3 4889d9")[0] == "sub_1000(entry.rdx)"
    assert select("4889d3 85c0 7403 4c89c3 4889d9")[0] == "sub_1000(rbx)"

    # The sixth SysV integer input is R9. Only one of these two joins
    # has the same origin on both incoming edges.
    data = elf(0)
    leaf = bytes.fromhex("8b 07 c3")
    for row in (0x430, 0x530):
        struct.pack_into("<Q", data, row + 16, len(leaf))
    data[0x220:0x220 + len(leaf)] = leaf
    for move, expected in (("4c 89 cf", "entry.r9"), ("48 89 d7", "rdi")):
        setup = bytes.fromhex("48 83 ec 08 4c 89 cf 85 c0 74 03 " + move)
        pc = 0x1050 + len(setup)
        caller = setup + direct(0xe8, pc, 0x1020) + bytes.fromhex("48 83 c4 08 c3")
        data[0x250:0x250 + len(caller)] = caller
        struct.pack_into("<Q", data, 0x700 + 64 + 32, 0x50 + len(caller))
        struct.pack_into("<QQ", data, 0x448 + 8, 0x1050, len(caller))
        path.write_bytes(data)
        line, = run(exe, path, [f"explain call:rva:{pc:x} 1"], mode="--session-compact")
        assert text(line) == f"add_tax({expected})", line


def check_direct_math(exe, path):
    import json
    import subprocess

    expected = {"pow": "f64(0),f64(0)", "ldexp": "f64(0),edx=3", "sin": "f64(0)", "sinf": "xmm0.f32"}
    for name, args in (("pow", "660fefc0 0f28c8"), ("ldexp", "660fefc0 ba03000000"),
                       ("sin", "660fefc0"), ("sinf", "f30f1003")):
        prep = bytes.fromhex("4883ec28 " + args)
        where = 0x1000+len(prep)
        body = prep + bytes.fromhex("ff15") + struct.pack("<i", 0x2160-where-6) + bytes.fromhex("4883c428 c3")
        data, _ = program([body])
        add_crt_import(data, "ucrtbase.dll", name)
        path.write_bytes(data)
        cmd = f"explain call:rva:{where:x} 1"
        row, brief, raw, again = run(exe, path, [cmd, "explain entry", "function-asm entry 32", cmd], mode="--session-compact")
        call = f"iat[ucrtbase.dll!{name}]({expected[name]})"
        assert text(row) == text(again) == call and call in text(brief), (row, brief)
        assert any(x["rva"] == where and "call [" in x["text"] for x in raw["lines"]), raw

    for change in ("writable", "delayed", "register"):
        data, _ = program([body if change != "register" else prep + bytes.fromhex("ffd0 4883c428 c3")])
        add_crt_import(data, "ucrtbase.dll", "sinf", writable=change == "writable", delayed=change == "delayed")
        path.write_bytes(data)
        row = json.loads(subprocess.check_output([exe, path, "--session-compact"], input=(cmd+"\n").encode(),
                         creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0)))
        assert "error" in row, (change, row)


def check_fixed_helper(exe, path):
    # A large helper uses only a fixed math import. The first
    # branch returns before the local walk reaches its limit.
    for n, extra in ((80, ""), (520, ""), (520, " 03442450 ")):
        head = bytes.fromhex("85c9 7503 31c0 c3 4883ec28 660fefc0 f20f2ac1")
        where = 0x1010 + len(head)
        helper = head + b"\xff\x15" + struct.pack("<i", 0x2160-where-6)
        helper += b"\x90"*n + bytes.fromhex("f20f2cc0 " + extra + " 4883c428 c3")
        body = bytes.fromhex("4883ec28") + direct(0xe8, 0x1004, 0x1010) + bytes.fromhex("4883c428 c3")
        entry = 0x1010 + ((len(helper)+15)//16)*16
        start = bytes.fromhex("53 4883ec20 b906000000")
        caller = start + direct(0xe8, entry+len(start), 0x1000) + bytes.fromhex("4883c420 5b c3")
        data, entries = program([body, helper, caller])
        struct.pack_into("<I", data, 0x98+16, entry)
        add_crt_import(data, "ucrtbase.dll", "sin")
        path.write_bytes(data)
        first, middle = run(exe, path, ["explain entry", "explain 1000"], mode="--session-compact")
        assert entries[-1] == entry
        assert ("sub_1000(6)" in text(first)) == (not extra), (first, middle)


def check_math_import(exe, path):
    def wrapper(module, symbol, setup, thunk=False, **options):
        slot = 0x2160
        start = bytes.fromhex("4883ec28")
        dest = 0x1010
        instruction = (direct(0xe8, 0x1004, dest) if thunk else
                       b"\xff\x15" + struct.pack("<i", slot - 0x100a))
        body = start + instruction + bytes.fromhex("4883c428 c3")
        parts = [body]
        if thunk:
            parts.append(b"\xff\x25" + struct.pack("<i", slot - 0x1016))
        # Both distinct callers use one cached summary.
        commands = []
        for i in range(2):
            pc = (0x1020 if thunk else 0x1010) + 0x20*i
            args = start + bytes.fromhex(setup)
            site = pc + len(args)
            parts.append(args + direct(0xe8, site, 0x1000) + bytes.fromhex("4883c428 c3"))
            commands.append(f"explain call:rva:{site:x} 1")
        data, entries = program(parts)
        assert entries[-2:] == ([0x1020, 0x1040] if thunk else [0x1010, 0x1030]), entries
        struct.pack_into("<I", data, 0x98+16, entries[-2])
        add_crt_import(data, module, symbol, **options)
        path.write_bytes(data)
        rows = run(exe, path, [*commands, "explain 1000", commands[0]], mode="--session-compact")
        first = text(rows[0])
        assert first == text(rows[-1]), rows
        # Only the layout is shared. Each load address is local to the
        # selected caller, even when both rows use the same registers.
        second = first
        if "sub_1000(" in first:
            for i, (ins, reg) in enumerate(zip(setup.split(), ("rbx", "rsi", "rdi"))):
                if ins.startswith(("f2", "f3")):
                    bits = 64 if ins.startswith("f2") else 32
                    load = entries[-2] + 4 + 4 * i
                    assert f"xmm{i}.lo{bits}=[{reg}]@+0x{load:x}" in first, rows
                    second = second.replace(f"@+0x{load:x}", f"@+0x{load+32:x}")
        assert text(rows[1]) == second, rows
        return first

    crt = "api-ms-win-crt-math-l1-1-0.dll"
    for thunk in (False, True):
        for module, name, prep, expected in (
            (crt, "sin", "f20f1003", "xmm0.f64"),
            ("ucrtbase.dll", "erf", "f20f1003", "xmm0.f64"),
            ("msvcrt.dll", "powf", "f30f1003 f30f100e", "xmm0.f32,xmm1.f32"),
            (crt, "ldexp", "f20f1003 ba03000000", "xmm0.f64,edx=3"),
            (crt, "fma", "f20f1003 f20f100e f20f1017", "xmm0.f64,xmm1.f64,xmm2.f64"),
        ):
            row = wrapper(module, name, prep, thunk)
            assert f"sub_1000({expected})" in row, row
        for module, name, options in (("other.dll", "sin", {}), (crt, "sinf", {}), (crt, "sinx", {}),
                                      (crt, "sin", dict(writable=True)), (crt, "sin", dict(delayed=True))):
            row = wrapper(module, name, "f20f1003", thunk, **options)
            assert "sub_1000(" not in row, row


def check_declared_scalar_cache(exe, path):
    # Both callers forward the same Win64 register without a setter.
    # Re-reading a known import must not turn it into an inferred bank.
    jump = b"\xff\x25" + struct.pack("<i", 0x2160 - 0x1006)
    def wrapper(at):
        return bytes.fromhex("4883ec28") + direct(0xe8, at+4, 0x1000) + bytes.fromhex("4883c428 c3")
    data, entries = program([jump, wrapper(0x1010), wrapper(0x1020)])
    struct.pack_into("<I", data, 0x98+16, 0x1010)
    add_crt_import(data, "ucrtbase.dll", "floor")
    path.write_bytes(data)
    first, other, again = run(exe, path, ["explain 1010", "explain 1020", "explain 1010"], mode="--session-compact")
    assert "floor(xmm0.f64)" in text(first) and text(first) == text(other) == text(again), (first, other, again)


def check_packed_preparation(exe, path):
    # Consumers identify the low scalar. The producing instruction
    # must have the corresponding element width, even for a select.
    for bits, convert, good, bad in (
        (32, "f30f2cc1", ("0f5bce", "0f56ce", "0f57ce", "0f59ce", "0fc6ceff"),
         ("f30fe6ce", "660f56ce", "660f57ce", "660f59ce")),
        (64, "f20f2cc1", ("f30fe6ce", "660f54ce", "660f57ce", "660f59ce"),
         ("0f5bce", "0f56ce", "0f57ce", "0f59ce")),
    ):
        for result in (*good, *bad, "660fefce", "660fdbce"):
            row = pe_call(exe, path, [bytes.fromhex(convert + " 01c8 c3")],
                          result + " b906000000", slots=(0x1000, 0x1010))
            assert (f"sub_1000(6,xmm1.f{bits})" in row) == (result in good), (result, row)


def check_byte_import(exe, path):
    def wrapper(symbol, write="b2 ff", module="ucrtbase.dll", thunk=False):
        head = bytes.fromhex("48 83 ec 28 41 b8 20000000 " + write)
        slot, stub, entry = 0x2160, 0x1020, 0x1030
        pc = 0x1000 + len(head)
        call = direct(0xe8, pc, stub) if thunk else b"\xff\x15" + struct.pack("<i", slot - pc - 6)
        code = head + call + bytes.fromhex("48 83 c4 28 c3")
        jump = b"\xff\x25" + struct.pack("<i", slot - stub - 6)
        caller = bytes.fromhex("48 83 ec 28 48 89 d9")
        caller += direct(0xe8, entry + len(caller), 0x1000) + bytes.fromhex("48 83 c4 28 c3")
        data, entries = program([code, jump, caller])
        assert entries[-1] == entry
        struct.pack_into("<I", data, 0x98 + 16, entry)
        add_crt_import(data, module, symbol)
        path.write_bytes(data)
        return text(run(exe, path, ["explain entry"])[0])

    for thunk in (False, True):
        for name in ("memset", "memchr"):
            assert "sub_1000(rbx)" in wrapper(name, thunk=thunk)
            assert "sub_1000(rbx,edx)" in wrapper(name, write="", thunk=thunk)
            assert "sub_1000(rbx,edx)" in wrapper(name, write="b6 ff", thunk=thunk)
            assert "sub_1000(" not in wrapper(name, module="other.dll", thunk=thunk)
            assert "sub_1000(rbx,dx)" in wrapper("w" + name, thunk=thunk)
        assert "sub_1000(rbx,rdx)" in wrapper("memcpy", thunk=thunk)


def check_import_budget(exe, path):
    # One normal exit, one path with several helpers followed by an
    # import thunk. A returning or unverified import cannot close the path.
    for count in (1, 6, 9):
        helpers = [bytes.fromhex("31 c0 c3")] * count
        head = bytes.fromhex("48 83 ec 28 85 c9 75 07 31 c0 48 83 c4 28 c3")
        _, addrs = program([head + bytes(5 * (count + 1) + 1), *helpers, bytes(6), bytes(16)])
        thunk, entry = addrs[-2:]
        for dest in addrs[1:-1]:
            head += direct(0xe8, 0x1000 + len(head), dest)
        jump = bytes.fromhex("ff 25") + struct.pack("<i", 0x2160 - thunk - 6)
        caller = bytes.fromhex("48 83 ec 28 b9 03000000")
        caller += direct(0xe8, entry + len(caller), 0x1000) + bytes.fromhex("48 83 c4 28 c3")
        for module, symbol, valid in (("ucrtbase.dll", "abort", True), ("ucrtbase.dll", "strlen", False),
                                      ("other.dll", "abort", False)):
            data, entries = program([head + b"\x90", *helpers, jump, caller])
            assert entries == addrs
            struct.pack_into("<I", data, 0x98 + 16, entry)
            add_crt_import(data, module, symbol)
            path.write_bytes(data)
            view = text(run(exe, path, ["explain entry"])[0])
            assert ("sub_1000(3)" in view) == valid, (count, module, symbol, view)


def check_empty_terminal(exe, path):
    def inspect(setup="", helper="", *, supply="b9 03000000", through=True, symbol="exit",
                module="ucrtbase.dll", padding="cc", unwind=True, writable=False):
        frame = bytes.fromhex("4883ec28")
        child = frame + bytes.fromhex(helper)
        child += b"\xff\x15" + struct.pack("<i", 0x2160 - 0x1000 - len(child) - 6) + b"\xcc"
        wrapper = frame + bytes.fromhex(supply)
        caller = frame + bytes.fromhex("8b03 83c001 83c002 83c003 83c004 " + setup)
        _, middle, entry = program([child, wrapper + bytes(5) + bytes.fromhex(padding), caller])[1]
        wrapper += direct(0xe8, middle + len(wrapper), 0x1000) + bytes.fromhex(padding)
        target = middle if through else 0x1000
        pc = entry + len(caller)
        caller += direct(0xe8, pc, target) + bytes.fromhex("4883c428 c3")
        data, _ = program([child, wrapper, caller])
        struct.pack_into("<I", data, 0x98 + 16, entry)
        add_crt_import(data, module, symbol, writable=writable)
        data[0x480:0x488] = bytes.fromhex("01 04 01 00 04 42 00 00")
        for i in range(3):
            if i or unwind:
                struct.pack_into("<I", data, 0x408 + 12*i, 0x2080)
        path.write_bytes(data)
        point = f"explain call:rva:{pc:x} 1"
        body = f"explain {entry:x}"
        first, full, repeat = run(exe, path, [point, body, point], mode="--session-compact")
        assert text(first) == text(repeat), (first, repeat)
        shown = f"sub_{target:x}()"
        assert (shown in text(first)) == (shown in text(full)), (first, full)
        return shown in text(full), text(full)

    for opts in ({}, dict(through=False, symbol="abort"), dict(through=False, helper="31c9"),
                 dict(supply="488d0d 13000000"), dict(setup="4889c2 48c1ea3d 7501 90"),
                 # Only the taken edge enters a verified no-input terminal.
                 dict(setup="488b4b18 4885c9 7405 4883c428 c3"),
                 # A nested branch can return without entering the loop.
                 dict(setup="4889d9 85c0 740b 85d2 7502 ebfe 4883c428 c3")):
        valid, view = inspect(**opts)
        assert valid, (opts, view)
    for opts in (dict(supply="ba 07000000"), dict(supply="b1 03"), dict(supply="4889d9"),
                 dict(through=False), dict(helper="488b442430"), dict(helper="85d2"),
                 dict(helper="f30f58c1"), dict(helper="488b442450"), dict(unwind=False),
                 dict(symbol="strlen"), dict(module="other.dll"), dict(writable=True),
                 dict(padding="c3cc"), dict(through=False, symbol="abort", helper="ffd0")):
        valid, view = inspect(**opts)
        assert not valid, (opts, view)
    for setup in ("4889d9", "b2 02", "41b1 07", "0f57db", "4889442420", "48894530",
                  "85c07402 31c9", "85c07402 0fa2", "0fa2", "b901000000 85c9 7401 90",
                  "85c0 4889d9 7401 90", "85c0 7401 90 4889d9", "85c0 75fc",
                  "4889d9 4885c9 7401 90", "4889d9 4889c8 85c0 7401 90", "53 4883ec20",
                  "488b4b18 4885c9 7405 4883c428 c3 4889d9",
                  "4889d9 85c0 7402 eb00"):
        valid, view = inspect(setup)
        assert not valid, (setup, view)

    # Only a verified cleanup may consume the protected call's exception.
    # A nonvolatile copy of an outer argument is still live on that edge.
    for save, pad, action, valid in (("4889cb", "4889d9", 0, True),
                                    ("4889d3", "4889d9", 0, False),
                                    ("4889cb", "488b4c2460", 0, False),
                                    ("4889cb", "4889d9", 1, False)):
        data = gnu_invoice()
        # A fixed import consumes RCX supplied by the wrapper. The next
        # opaque call is protected, followed by a known unwind.
        def indirect(at, slot):
            return b"\xff\x15" + struct.pack("<i", slot - at - 6)

        data[0x702:0x71e] = b"__cxa_allocate_exception".ljust(28, b"\0")
        head = bytes.fromhex("53 4883ec30 " + save) + indirect(0x1008, 0x2150)
        head += bytes.fromhex("ffd0") + indirect(0x1010, 0x2148)
        cleanup = bytes.fromhex(pad)
        cleanup += indirect(0x1016 + len(cleanup), 0x22c0)
        wrapper = bytes.fromhex("4883ec28 b908000000") + direct(0xe8, 0x1059, 0x1000) + b"\xcc"
        caller = bytes.fromhex("4883ec28 8b03 83c001 83c002 83c003 83c004")
        caller += direct(0xe8, 0x1080 + len(caller), 0x1050) + bytes.fromhex("4883c428 c3")
        for i, (rva, body, unwind) in enumerate(((0x1000, head + cleanup, 0x2040),
                                                 (0x1050, wrapper, 0x20c0),
                                                 (0x1080, caller, 0x20c0))):
            at = rva - 0xe00
            data[at:at + len(body)] = body
            struct.pack_into("<III", data, 0x400 + 12*i, rva, rva + len(body), unwind)
        struct.pack_into("<I", data, 0x98 + 16, 0x1080)
        struct.pack_into("<I", data, 0x98 + 140, 36)
        data[0x440:0x448] = bytes.fromhex("19 05 02 00 05 52 01 30")
        data[0x44c:0x454] = bytes((255, 255, 1, 4, 14, 2, 22, action))
        data[0x4c0:0x4c8] = bytes.fromhex("01 04 01 00 04 42 00 00")
        path.write_bytes(data)
        view = text(run(exe, path, ["explain entry"], mode="--session-compact")[0])
        assert ("sub_1050()" in view) == valid, (save, pad, action, view)


def check_import_extent(exe, path):
    def inspect(symbol="_assert", module="ucrtbase.dll", end="90", gap="90", neighbor="",
                unwind=True, thunk=False, normal=True, extra="", **options):
        head = bytes.fromhex("48 83 ec 28 85 c9")
        if normal:
            head += bytes.fromhex("75 07 31 c0 48 83 c4 28 c3")
        head += bytes.fromhex("41 b8 06000000 48 8d 15 30000000 48 8d 0d 35000000")
        ip = 0x1000 + len(head)
        tail = bytes.fromhex(end)
        start = bytes.fromhex(neighbor + " 48 83 ec 28 " + extra + " b9 07000000")
        finish = bytes.fromhex("48 83 c4 28 c3")
        _, entries = program([head + bytes(5 if thunk else 6) + tail, start + bytes(5) + finish, bytes(6)])
        _, entry, stub = entries
        target = bytes.fromhex("ff 25") + struct.pack("<i", 0x2160 - stub - 6)
        inner = direct(0xe8, ip, stub) if thunk else bytes.fromhex("ff 15") + struct.pack("<i", 0x2160 - ip - 6)
        first = head + inner + tail
        caller = start + direct(0xe8, entry + len(start), 0x1000) + finish
        data, addresses = program([first, caller, target])
        assert entries == addresses
        hole = entry - 0x1000 - len(first)
        fill = bytes.fromhex(gap)
        assert hole >= len(fill)
        data[0x200 + len(first):0x200 + len(first) + hole] = fill.ljust(hole, b"\x90")
        add_crt_import(data, module, symbol, **options)
        if unwind:
            struct.pack_into("<I", data, 0x408, 0x2080)
            data[0x480:0x488] = bytes.fromhex("01 04 01 00 04 42 00 00")
        struct.pack_into("<I", data, 0x98 + 16, entry)
        path.write_bytes(data)
        outer, inner, again = run(exe, path, ["explain entry", "explain 1000 40", "explain entry"])
        assert outer == again, (outer, again)
        return text(outer), inner

    for options in ({}, dict(symbol="strlen", end="66 90"), dict(thunk=True),
                    dict(symbol="_wassert", module="api-ms-win-crt-runtime-l1-1-0.dll")):
        call, body = inspect(**options)
        assert "sub_1000(7)" in call, (options, call, body)
        assert "falls through to" in text(body) and "noreturn" not in text(body), body
    for options in (dict(symbol="unlisted"), dict(module="other.dll"), dict(end=""),
                    dict(unwind=False), dict(normal=False), dict(end="89 da 90"), dict(gap="eb f1"),
                    dict(neighbor="eb ef"), dict(delayed=True), dict(writable=True),
                    dict(extra="ba 04000000")):
        call, body = inspect(**options)
        assert "sub_1000(" not in call, (options, call, body)

    # A stack trial ending in the same alignment still needs all four
    # direct register uses, a full read, and an independent caller.
    reads = "8b442450 03c1 03c2 4401c0 4401c8 "
    registers = "4889d9 ba04000000 41b803000000 41b902000000"
    args = "c7442420 07000000 " + registers

    def padded_stack(prefix=reads, setup=args, peer=args, fill=b"\x90", result="31c0"):
        head = bytes.fromhex("4883ec28 " + prefix + "85c0 7507 " + result + " 4883c428 c3 "
                             "41b806000000 488d1530000000 488d0d35000000")
        parts = [head + b"\xff\x15" + struct.pack("<i", 0x2160 - 0x1000 - len(head) - 6) + b"\x90"]
        for group in (setup, peer):
            if group is None:
                continue
            start = bytes.fromhex("4883ec38 " + group)
            ip = 0x1000 + sum((len(x) + 15) // 16 * 16 for x in parts)
            parts.append(start + direct(0xe8, ip + len(start), 0x1000) + bytes.fromhex("4883c438 c3"))
        data, entries = program(parts)
        hole = entries[1] - 0x1000 - len(parts[0])
        assert hole > 0
        data[0x200+len(parts[0]):0x200+len(parts[0])+hole] = fill * hole
        add_crt_import(data, "ucrtbase.dll", "_assert")
        struct.pack_into("<I", data, 0x408, 0x2080)
        data[0x480:0x488] = bytes.fromhex("01 04 01 00 04 42 00 00")
        struct.pack_into("<I", data, 0x98 + 16, entries[1])
        path.write_bytes(data)
        return text(run(exe, path, ["explain entry"])[0])

    assert "sub_1000(rbx,edx=4,3,2,mem32[rsp+32]=7)" in padded_stack()
    mixed = args.replace("ba04000000", "f30f100f")
    row = padded_stack("f30f2cc1 03442450 03c1 4401c0 4401c8 ", mixed, mixed)
    assert "sub_1000(" in row and "xmm1.f32" in row, row
    for change in (dict(peer=None), dict(peer=registers), dict(peer="c7442428 09000000 " + args),
                   dict(fill=b"\xcc"), dict(result="89c8"), dict(prefix=reads.replace("4401c0", "")),
                   dict(prefix=reads.replace("8b442450", "0fb6442451"))):
        assert "sub_1000(" not in padded_stack(**change), change


def check_local_setup_before_gap(exe, path):
    # The caller has a separate path ending at alignment. On the other
    # path, a complete post-call reset can establish the register bank.
    # A caller without a reset still needs a corroborated callee layout.
    prologue = "53 48 83 ec 30"
    reset = "ff 15 30000000"
    def inspect(frame=prologue, before=reset, kill=False, extra="", fill="90", neighbor="31 c0 c3"):
        target = bytes.fromhex("48 83 ec 28 85 c9")
        if kill:
            target += bytes.fromhex("31 d2 45 31 c0 45 31 c9")
        target += bytes.fromhex("ff 15 70000000 48 83 c4 28 c3")
        _, entry = program([target, bytes(5)])[1]
        body = bytearray.fromhex(frame + " 85 ff 75 00")
        where = len(body) - 1
        body += bytes.fromhex(before + extra + " b9 07000000")
        pc = entry + len(body)
        body += direct(0xe8, pc, 0x1000) + bytes.fromhex("48 83 c4 30 5b c3")
        body[where] = len(body) - where - 1
        body += bytes.fromhex("ff 15 80000000 90")
        data, (_, caller, after) = program([target, body, bytes.fromhex(neighbor)])
        assert entry == caller
        end = caller + len(body)
        data[0x200+end-0x1000:0x200+after-0x1000] = bytes.fromhex(fill) * (after-end)
        struct.pack_into("<I", data, 0x98 + 16, entry)
        path.write_bytes(data)
        view, call, repeat = run(exe, path, ["explain entry", f"explain call:rva:{pc:x} 1", "explain entry"])
        assert view == repeat and "extent ends at fall-through" in view["scope"], view
        return text(call)
    for options in ({}, dict(before="", kill=True), dict(frame="f3 0f 1e fa " + prologue, before="", kill=True)):
        row = inspect(**options)
        assert "sub_1000(7)" in row, (options, row)
    for options in (dict(before=""), dict(extra="ba 08000000"), dict(extra="0f 57 c9"),
                    dict(extra="89 44 24 20"), dict(neighbor="eb d0"), dict(fill="cc"),
                    dict(before="", kill=True, frame="53 48 83 ec 28"),
                    dict(before="", kill=True, extra="48 83 c4 08"),
                    dict(before="", kill=True, extra="c6 44 24 23 01")):
        row = inspect(**options)
        assert "sub_1000(" not in row, (options, row)


def check_restored_register_exit(exe, path):
    # The caller uses a callback after its own frame is gone. The
    # destination remains unknown, and only local registers are shown.
    callee = bytes.fromhex("48 83 ec 28 85 c9 74 06 ff 15 70000000 48 83 c4 28 c3")
    restore = "48 83 c4 30 5b ff e0"
    for close, save, setup, valid in (
        (restore, 0x30, "", True),
        ("85 db 74 02 31 db " + restore, 0x30, "", True),
        (restore, 0x60, "", False),                   # unwind disagrees
        ("48 83 c4 30 5e ff e0", 0x30, "", False),  # wrong register
        ("48 83 c4 28 5b ff e0", 0x30, "", False),
        ("48 83 c4 30 5b ff 20", 0x30, "", False),
        ("85 db 74 04 " + restore, 0x30, "", False), # entry after ADD
        ("ff e0", 0x30, "", False),
        (restore, 0x30, "ba 01000000", False),
    ):
        body = bytes.fromhex("53 48 83 ec 30 ff 15 30000000 " + setup + " b9 07000000")
        pc = 0x1020 + len(body)
        body += direct(0xe8, pc, 0x1000) + bytes.fromhex(close)
        data, entries = program([callee, body])
        assert entries == [0x1000, 0x1020]
        struct.pack_into("<I", data, 0x98 + 16, 0x1020)
        struct.pack_into("<I", data, 0x414, 0x2018)
        struct.pack_into("<III", data, 0x98 + 240 + 40 + 8, 32, 0x2000, 32)
        data.extend(bytes.fromhex("01 05 02 00 05 52 01") + bytes([save]))
        path.write_bytes(data)
        point = f"explain call:rva:{pc:x} 1 source-map"
        row, view, asm, again = run(exe, path, [point, "explain entry 48 source-map",
                                               "function-asm entry 48", point])
        assert row == again and "mov ecx, 0x07" in text(asm)
        assert ("sub_1000(ecx=7)" in text(view)) == valid, (close, save, setup, row, view)
        assert ("sub_1000(ecx=7)" in text(row)) == valid, (close, save, setup, row, view)
        if valid:
            assert text(view).count("ecx=7") == 1
            for a in (view, row):
                sources = [src for line in a["lines"] for name, src in
                           zip(line["text"].splitlines(), line["src"]) if "sub_1000(" in name]
                assert sources == [[pc-5, pc]], (close, a)
        else:
            assert "sub_1000(" not in text(row) and "sub_1000(" not in text(view)
        assert "sub_1000(7)" not in text(row) and "unresolved indirect jump" in view["scope"], view


def check_tail_writes(exe, path):
    # A complete outer-frame teardown can rule out an unseen local
    # predecessor. It cannot tell us the destination of the exit.
    plain = "53 4883ec30"
    close = "4883c430 5b "
    unwind = "01 05 02 00 05 52 01 30"
    def inspect(tail, start=plain, info=unwind, extra=""):
        callee = bytes.fromhex("8b01 01d0 c3")
        caller = bytes.fromhex(start + " 4889f9 ba5d000000 " + extra + " 4889fb")
        pc = 0x1010 + len(caller)
        caller += direct(0xe8, pc, 0x1000) + bytes.fromhex(tail)
        data, entries = program([callee, caller])
        assert entries == [0x1000, 0x1010]
        struct.pack_into("<I", data, 0x414, 0x2018)
        data.extend(bytes.fromhex(info))
        size = len(data) - 0x400
        struct.pack_into("<III", data, 0x98 + 240 + 40 + 8, size, 0x2000, size)
        path.write_bytes(data)
        focus = f"explain call:rva:{pc:x} 1"
        first, body, raw, again = run(exe, path, [focus, "explain 1010", "function-asm 1010 48", focus])
        assert first == again and "unresolved indirect jump" in body["scope"], body
        assert "mov edx, 0x5D" in text(raw), raw
        return text(first)

    for jmp in ("ffe0", "ff20", "ff6008", "ff2570000000"):
        assert "edx=93@+0x1018" in inspect(close + jmp)
    # All exits must agree, including any alternative epilogue.
    assert "edx=93" in inspect("85db 7407 " + close + "ffe0 " + close + "ff20")
    for tail in ("ffe0", "4883c428 5b ffe0", "4883c430 5e ffe0", "85db 7404 " + close + "ffe0",
                 close + "ff2488", close + "ff2424", "85db 7407 " + close + "ffe0 ffe1"):
        assert "edx=93" not in inspect(tail)
    fp = "55 4883ec30 488d6c2420"
    frame = "01 0a 03 25 0a03 0552 0150 0000"
    assert "edx=93" in inspect("4883c430 5d ffe0", fp, frame)
    assert "edx=93" not in inspect("4883c430 5d ffe0", fp, frame.replace("25", "15"))
    xmm = plain + " 0f29742420"
    spill = "01 0a 04 00 0a68 0200 0552 0130"
    assert "edx=93" in inspect("0f28742420 " + close + "ff20", xmm, spill)
    for load in ("0f28742410", "0f287c2420", ""):
        assert "edx=93" not in inspect(load + " " + close + "ff20", xmm, spill)
    assert "edx=0@" in inspect(close + "ffe0", extra="31d2")
    for extra in ("b204", "0f45d3", "ff13", "85db 7403"):
        assert "edx=93" not in inspect(close + "ffe0", extra=extra)


def check_crt_transfer(exe, path):
    def fixture(module, symbol="strlen", *, writable=False, delayed=False, sysv=False, local=False,
                thunk=False, writable_code=False):
        # The second incoming value reaches the call through a copy. There
        # is no separate read of the pointer in this wrapper's machine code.
        runtime = 0x2000
        slot = runtime + 0x160
        reg = "d7" if sysv else "d1"
        head = bytes.fromhex("85 c9 74 12 48 83 ec 28 48 89 " + reg)
        at = 0x1000 + len(head)
        if local or thunk:
            # Keep the guard's two-byte jump target fixed in both fixtures.
            inner = direct(0xe8, at, 0x1020) + b"\x90"
        else:
            inner = bytes.fromhex("ff 15") + struct.pack("<i", slot - at - 6)
        wrapper = head + inner + bytes.fromhex("48 83 c4 28 c3 31 c0 c3")
        assert wrapper[0x16:] == bytes.fromhex("31 c0 c3")
        entry = 0x1030 if local or thunk else 0x1020
        setup = bytes.fromhex("48 83 ec 28 b9 09000000 48 c7 c2 07000000")
        caller = setup + direct(0xe8, entry + len(setup), 0x1000) + bytes.fromhex("48 83 c4 28 c3")
        bodies = [wrapper]
        if thunk:
            bodies.append(bytes.fromhex("ff 25") + struct.pack("<i", slot - 0x1026))
        if local:
            bodies.append(bytes.fromhex("31 c0 c3"))
        bodies.append(caller)
        data, entries = program(bodies)
        assert entries[-1] == entry
        struct.pack_into("<I", data, 0x98 + 16, entry)
        if writable_code:
            struct.pack_into("<I", data, 0x98 + 240 + 36, 0xe0000020)
        if local:
            struct.pack_into("<II", data, 0x8c, len(data), 1)
            data += struct.pack("<8sIhHBBI", b"strlen", 0x20, 1, 0x20, 2, 0, 4)
        else:
            add_crt_import(data, module, symbol, writable=writable, delayed=delayed)
        path.write_bytes(data)
        rows = run(exe, path, [f"explain {entry:x}", "calls 1000"])
        return tuple(map(text, rows))

    for thunk in (False, True):
        for module, symbol in (("KERNEL32.dll", "EnterCriticalSection"),
                               ("kernelbase.dll", "ReleaseSRWLockExclusive"),
                               ("libgcc_s_seh-1.dll", "__emutls_get_address"),
                               ("libstdc++-6.dll", "__cxa_guard_acquire"),
                               ("LIBC++.dll", "__cxa_guard_acquire"),
                               ("libc++abi.dll", "__cxa_free_exception"),
                               ("ucrtbase.dll", "_time64"), ("msvcrt.dll", "getenv")):
            view, _ = fixture(module, symbol, thunk=thunk)
            assert "sub_1000(" in view, (module, symbol, view)
            other, _ = fixture("other.dll", symbol, thunk=thunk)
            assert "sub_1000(" not in other, (module, symbol, other)
        for symbol in ("fclose", "fflush", "ftell"):
            view, _ = fixture("api-ms-win-crt-stdio-l1-1-0.dll", symbol, thunk=thunk)
            assert "sub_1000(" in view, (symbol, view)
        for symbol, known in (("_ZNSt13runtime_errorC2EPKc", True), ("_ZNSt11logic_errorC1EPKc", True),
                              ("_ZNSt13runtime_errorC3EPKc", False), ("_ZNSt11logic_errorC1EPKci", False)):
            view, _ = fixture("libstdc++-6.dll", symbol, thunk=thunk)
            assert ("sub_1000(" in view) == known, (symbol, view)
        unknown, _ = fixture("other.dll", "_ZNSt13runtime_errorC2EPKc", thunk=thunk)
        assert "sub_1000(" not in unknown, unknown
        for module in ("libssp-0.dll", "LIBSSP-0.DLL", "unknown.dll"):
            _, shown = fixture(module, "__stack_chk_fail", thunk=thunk)
            assert ("noreturn" in shown) == (module!="unknown.dll"), (module, shown)
        good, linked = fixture("UCRTBase.dll", thunk=thunk)
        assert "strlen" in linked and "sub_1000(" in good, (good, linked)
    for module, kwargs in (("textutils.dll", {}), ("ucrtbase.dll", {"writable": True}),
                           ("ucrtbase.dll", {"delayed": True}), ("ucrtbase.dll", {"sysv": True}),
                           ("ucrtbase.dll", {"symbol": "printf"}), ("ucrtbase.dll", {"local": True}),
                           ("ucrtbase.dll", {"thunk": True, "writable_code": True})):
        view, linked = fixture(module, **kwargs)
        assert "sub_1000(" not in view, (module, kwargs, view, linked)

    for thunk in (False, True):
        for name in ("_Znwy", "_Znay", "_ZdlPvy", "_ZdaPv", "_ZnwyPv", "_ZnwyRKSt9nothrow_t",
                     "__cxa_allocate_exception", "__cxa_free_exception", "__cxa_begin_catch"):
            view, linked = fixture("LIBSTDC++-6.DLL", name, thunk=thunk)
            assert "sub_1000(" in view, (name, thunk, view, linked)
    for name in ("_Znwyz", "_Znwyd", "_Znwy4Blob", "_Znwyiiii", "_ZdlPcy", "_ZN5OwnernwEy",
                 "_ZnwySt11align_val_t", "_ZnwyPv!bad", "_Znwm", "__cxa_release_unknown"):
        view, linked = fixture("libstdc++-6.dll", name, thunk=True)
        assert "sub_1000(" not in view, (name, view, linked)
    for module, options in (("private.dll", {}), ("libstdc++-6.dll", {"writable": True}),
                            ("libstdc++-6.dll", {"delayed": True}), ("libstdc++-6.dll", {"sysv": True}),
                            ("libstdc++-6.dll", {"thunk": True, "writable_code": True})):
        view, linked = fixture(module, "_Znwy", **options)
        assert "sub_1000(" not in view, (module, options, view, linked)


def check_alternate_returns(exe, path):
    # A helper may return the pointer that was written through. An
    # independent normal exit can exclude an implicit return buffer,
    # but a possible overwrite, a reload after writing, or a direct
    # alias must not serve as evidence against one.
    frame = bytes.fromhex("48 83 ec 28")
    end = bytes.fromhex("48 83 c4 28 c3")
    writer = bytes.fromhex("c7 01 11000000 ff 15 20000000") + end
    prefix = frame + bytes.fromhex("85 d2 74") + bytes([len(writer)]) + writer
    for other, valid in (("31 c0", True), ("48 8b 41 08 c7 01 11000000", True),
                         ("48 89 c8", False), ("c7 01 11000000 48 8b 41 08", False),
                         ("31 c0 48 0f 44 c1", False), ("48 8b 41 08 c7 01 11000000 48 0f 44 c1", False)):
        leaf = prefix + bytes.fromhex(other) + end
        entry = 0x1000 + (len(leaf) + 15) // 16 * 16
        view = pe_call(exe, path, [leaf], "ff 15 10000000 48 89 d9 ba 07000000", slots=(0x1000, entry))
        assert ("sub_1000(rbx,edx=7)" in view) == valid, (other, view)

    # Three independent exits: a helper result after a store, a direct
    # echo and a scalar. A path with an escaped or conditional destination
    # cannot provide independent evidence. A real write+echo always wins.
    for scalar,echo,valid in (("31 c0", "48 89 c8", True),
                              ("89 c8", "48 89 c8", False),
                              ("31 c0 48 0f 44 c1", "48 89 c8", False),
                              ("c7 01 11000000 31 c0", "48 89 c8", False),
                              ("31 c0", "c7 01 11000000 48 89 c8", False),
                              ("31 c0 ff e0", "48 89 c8", False)):
        arms = prefix[len(frame):] + bytes.fromhex(echo) + end
        leaf = frame + bytes.fromhex("83 fa 01 74") + bytes([len(arms)]) + arms + bytes.fromhex(scalar) + end
        entry = 0x1000 + (len(leaf) + 15) // 16 * 16
        out = pe_call(exe, path, [leaf], "ff 15 10000000 48 89 d9 ba 07000000", slots=(0x1000, entry))
        assert ("sub_1000(rbx,edx=7)" in out) == valid, (scalar, echo, out)


def check_result_positions(exe, path):
    # A store through a later input followed by a copy into RAX does
    # not make that input an implicit Win64 destination. The entry
    # position must survive moves in either direction.
    setup = "ff 15 10000000 48 89 d9 48 89 f2 49 89 f8 "
    for body, extra, valid in (
        ("48 8b 01 48 03 02 49 89 00 4c 89 c0 c3", "", True),
        ("49 8b 00 48 03 02 48 89 01 48 89 c8 c3", "", False),
        ("49 8b 00 48 03 01 48 89 02 48 89 d0 c3", "", False),
        ("48 8b 01 48 03 02 4c 89 c1 48 89 01 48 89 c8 c3", "", True),
        ("49 8b 00 48 03 02 49 89 c8 49 89 00 4c 89 c0 c3", "", False),
        ("48 8b 01 48 03 02 49 03 00 49 89 01 4c 89 c8 c3", "4d 89 e1", True),
        ("48 83 ec 28 48 8b 01 48 03 02 49 89 00 4c 89 c1 ff 15 20000000 48 83 c4 28 c3", "", True),
    ):
        leaf = bytes.fromhex(body)
        entry = 0x1000 + (len(leaf) + 15) // 16 * 16
        view = pe_call(exe, path, [leaf], setup + extra, slots=(0x1000, entry))
        assert ("sub_1000(" in view) == valid, (body, view)
        if valid:
            args = "rbx,rdx=rsi,rdi" + (",r12" if extra else "")
            assert f"sub_1000({args})" in view, (body, view)
        else:
            assert "call +0x1000 [rcx=rbx,rdx=rsi,r8=rdi]" in view, (body, view)

    # An outer result in RCX may travel to a helper in R8. Preserve its
    # effect in both a tail jump and a returning call, even after that
    # helper has already been inspected as an independent target.
    helper = bytes.fromhex("48 8b 01 48 03 02 49 89 00 4c 89 c0 c3")
    for tail in (False, True):
        front = b"" if tail else bytes.fromhex("48 83 ec 28")
        front += bytes.fromhex("49 89 c9 4c 89 c1 4d 89 c8")
        back = b"" if tail else bytes.fromhex("48 83 c4 28 c3")
        outer = front + direct(0xe9 if tail else 0xe8, 0x1010 + len(front), 0x1000) + back
        prefix = bytes.fromhex("48 83 ec 28 " + setup)
        caller = prefix + bytes(5) + bytes.fromhex("48 83 c4 28 c3")
        data, (first, second, a, b) = program([helper, outer, caller, caller])
        for entry, target in ((a, first), (b, second)):
            ip = entry + len(prefix)
            offset = 0x200 + ip - 0x1000
            data[offset:offset + 5] = direct(0xe8, ip, target)
        struct.pack_into("<I", data, 0x98 + 16, a)
        path.write_bytes(data)
        direct_view, relay, repeat = run(exe, path, [f"explain {ip:x}" for ip in (a, b, a)])
        reverse, cold = run(exe, path, [f"explain {ip:x}" for ip in (b, a)])
        assert direct_view == repeat == cold and relay == reverse
        assert "sub_1000(rbx,rdx=rsi,rdi)" in text(direct_view), (tail, direct_view)
        assert "sub_1010(" not in text(relay) and "call +0x1010" in text(relay), (tail, relay)


def check_return_storage(exe, path):
    pointer_writer = bytes.fromhex("48 89 c8 c7 01 11000000 c7 41 04 01000000 c3")
    void_writer = bytes.fromhex("c7 01 11000000 31 c0 c3")
    pointer_reader = bytes.fromhex("48 89 c8 44 8b 01 c3")
    call_through = bytes.fromhex("48 83 ec 28 e8 00000000 48 83 c4 28 c3")
    save_register = bytes.fromhex("53 48 83 ec 20 48 89 cb e8 00000000 48 89 d8 48 83 c4 20 5b c3")
    save_argument = bytes.fromhex("48 83 ec 38 48 89 4c 24 28 e8 00000000 48 8b 44 24 28 48 83 c4 38 c3")
    save_result = bytes.fromhex("48 83 ec 38 e8 00000000 48 89 44 24 28 31 c0 48 8b 44 24 28 48 83 c4 38 c3")

    def run_case(outer, target, forward_at, risk):
        setup = bytes.fromhex("48 83 ec 58 48 8d 4c 24 20")
        if risk:
            setup += bytes.fromhex("48 8d 54 24 40")
        call = b"\xe8" + bytes(4)
        caller = setup + call + bytes.fromhex("8b 44 24 20 48 83 c4 58 c3")
        data, (start, entry, leaf) = program([caller, outer, target])

        def set_edge(address, destination, opcode):
            offset = 0x200 + address - 0x1000
            data[offset:offset + 5] = direct(opcode, address, destination)

        set_edge(start + len(setup), entry, 0xe8)
        if forward_at is not None:
            address = entry + forward_at
            set_edge(address, leaf, outer[forward_at])

        helper = "?store@@YAXPEAH@Z" if target == void_writer else "?store@@YAPEAHPEAH@Z"
        strings = bytearray(4)
        struct.pack_into("<II", data, 0x8c, len(data), 2)
        struct.pack_into("<I", data, 0x98 + 16, start)
        for name, address in (("_Z8subtotalPi", entry), (helper, leaf)):
            data.extend(struct.pack("<IIIhHBB", 0, len(strings), address - 0x1000, 1, 0x20, 2, 0))
            strings.extend(name.encode() + b"\0")
        struct.pack_into("<I", strings, 0, len(strings))
        path.write_bytes(data + strings)
        first, repeat = run(exe, path, [f"explain {start:x}", f"explain {start:x}"])
        assert first == repeat
        shown = text(first)
        if risk:
            assert "subtotal(" not in shown and "[rcx=rsp+32,rdx=rsp+64]" in shown, shown
        else:
            assert "subtotal(" in shown, shown

    # The outer function may return an aggregate in RCX even though the
    # pointer is stored and returned by a separately typed ordinary helper.
    run_case(pointer_writer, pointer_writer, None, True)
    run_case(call_through, pointer_writer, 4, True)
    run_case(b"\xe9" + bytes(4), pointer_writer, 0, True)
    run_case(save_register, void_writer, 8, True)
    run_case(save_argument, void_writer, 9, True)
    run_case(save_result, pointer_writer, 4, True)
    run_case(call_through, pointer_reader, 4, False)


def check_return_storage_display(exe, path):
    # Writing through RCX and returning that same pointer keeps the
    # logical positions open. Expose only independently read registers
    # whose entry values actually reach the call.
    def entry_inputs(setup="", body="488911 4889c8 c3"):
        shown = pe_call(exe, path, [bytes.fromhex(body)], setup, slots=(0x1000, 0x1010))
        assert "sub_1000(" not in shown, shown
        return next(line for line in shown.splitlines() if "call +0x1000" in line)

    assert entry_inputs() == "call +0x1000 [in rcx=entry.rcx,rdx=entry.rdx]"
    assert entry_inputs(body="488909 4889c8 c3") == "call +0x1000 [in rcx=entry.rcx]"
    assert entry_inputs("31c9 90") == "call +0x1000 [in rcx=0,rdx=entry.rdx]"
    assert entry_inputs("b101 90") == "call +0x1000 [in rdx=entry.rdx]"
    for barrier in ("85c0 7402 31d2 90", "ff1500020000 90"):
        assert "entry." not in entry_inputs(barrier)

    setup = bytes.fromhex(
        "48 83 ec 58 c7 44 24 38 07000000 48 8d 4c 24 28 ba 07000000 48 85 c9 74 01 90"
    )
    caller = setup + b"\xe8" + bytes(4) + bytes.fromhex("48 83 c4 58 c3")
    relay = bytes.fromhex("48 83 ec 28 e8 00000000 e8 00000000 48 83 c4 28 c3")
    writer = bytes.fromhex("89 11 48 89 c8 c3")
    separate_result = bytes.fromhex("48 b8 78563412ffffffff c3")
    data, (forwarding, immediate, relay_at, writer_at, result_at) = program(
        [caller, caller, relay, writer, separate_result]
    )
    for address, target in ((forwarding + len(setup), relay_at), (immediate + len(setup), writer_at),
                            (relay_at + 4, writer_at), (relay_at + 9, result_at)):
        offset = 0x200 + address - 0x1000
        data[offset:offset + 5] = direct(0xe8, address, target)

    names = bytearray(4)
    struct.pack_into("<II", data, 0x8c, len(data), 2)
    for symbol, address in (("_Z7relayToPii", relay_at), ("_Z10writeValuePii", writer_at)):
        data.extend(struct.pack("<IIIhHBB", 0, len(names), address - 0x1000, 1, 0x20, 2, 0))
        names.extend(symbol.encode() + b"\0")
    struct.pack_into("<I", names, 0, len(names))
    path.write_bytes(data + names)

    forward_query = f"explain rva:{forwarding:x} 32"
    direct_query = f"explain rva:{immediate:x} 32"
    forward, visible, repeat = run(exe, path, [forward_query, direct_query, forward_query])
    cold_visible, cold_forward = run(exe, path, [direct_query, forward_query])
    assert forward == repeat == cold_forward and visible == cold_visible
    assert "-> relayTo [in rcx,edx=7]" in text(forward), forward
    call_line = next(line for line in text(visible).splitlines() if "call " in line)
    assert call_line == f"call +0x{writer_at:x} -> writeValue [in edx=7]", visible

    assembly, calls = run(exe, path, [f"function-asm rva:{immediate:x} 32", f"calls rva:{immediate:x} 32"])
    call_at = immediate + len(setup)
    row_index = next(i for i, row in enumerate(assembly["lines"]) if row["rva"] == call_at)
    cold_asm, = run(exe, path, [f"function-asm rva:{immediate:x} 1 {row_index}"])
    assert cold_asm["lines"] == [assembly["lines"][row_index]] and calls["lines"][0]["rva"] == call_at
    pages = run(exe, path, [f"explain rva:{immediate:x} 1 {i}" for i in range(len(text(visible).splitlines()))])
    cold_call = next(row for page in pages for row in page.get("lines", []) if "call " in row["text"])
    assert cold_call == {"rva": call_at, "text": call_line}, cold_call


def check_win64_homes(exe, path):
    setup = bytes.fromhex("48 83 ec 48 48 8d 4c 24 28 48 8d 54 24 38")
    call_bytes = b"\xe8" + bytes(4)
    epilogue = bytes.fromhex("48 83 c4 48 c3")

    def check(body, name, arguments="", children=()):
        prefix = setup + bytes.fromhex(arguments)
        code = prefix + call_bytes + epilogue
        data, (entry, target, *rest) = program([code, body, *children])
        site = entry + len(prefix)
        transfers = [(site, target)]
        next_call = 0
        for dest in rest:
            offset = body.index(call_bytes, next_call)
            transfers.append((target + offset, dest))
            next_call = offset + len(call_bytes)
        for ip, dest in transfers:
            offset = 0x200 + ip - 0x1000
            data[offset:offset + 5] = direct(0xe8, ip, dest)

        spelling = name.encode() + b"\0"
        struct.pack_into("<II", data, 0x8c, len(data), 1)
        data.extend(struct.pack("<IIIhHBB", 0, 4, target - 0x1000, 1, 0x20, 2, 0))
        data.extend(struct.pack("<I", len(spelling) + 4) + spelling)
        path.write_bytes(data)

        query = f"explain rva:{entry:x} 32"
        visible, assembly, calls, repeat = run(exe, path, [query, f"function-asm rva:{entry:x} 32",
                                                         f"calls rva:{entry:x} 32", query])
        assert visible == repeat
        assert calls["lines"][0]["rva"] == site
        raw_index = next(i for i, row in enumerate(assembly["lines"]) if row["rva"] == site)
        cold_asm, = run(exe, path, [f"function-asm rva:{entry:x} 1 {raw_index}"])
        assert cold_asm["lines"] == [assembly["lines"][raw_index]]
        return text(visible)

    # Win64 R9's own home is a spill. Only a later use can consume it.
    spill = "4c 89 4c 24 20 "
    first_three = "8b 01 03 02 44 01 c0 "
    arguments = "41 b8 11000000 " + "90 " * 14
    for tail, expected in (
        ("c3", "home_check(rcx,rdx,17)"),
        ("45 31 c9 4c 8b 4c 24 20 c3", "home_check(rcx,rdx,17)"),
        ("45 31 c9 4c 8b 4c 24 20 41 03 01 c3", "home_check(rcx,rdx,17,r9)"),
        ("48 c7 44 24 20 19000000 44 8b 4c 24 20 44 01 c8 c3", "home_check(rcx,rdx,17)"),
        ("c7 44 24 24 00000000 44 8b 4c 24 20 44 01 c8 c3", "home_check(rcx,rdx,17,r9d)"),
        ("c7 44 24 20 19000000 44 8b 4c 24 20 44 01 c8 c3", "home_check(rcx,rdx,17)"),
        ("48 8d 44 24 20 c3", "call home_check [in r8d=17]"),
    ):
        visible = check(bytes.fromhex(spill + first_three + tail), "home_check", arguments)
        assert expected in visible, visible

    # The error logger reads its format and passes the va_list address to
    # opaque code. The normal path gives its four-slot helper its own R9.
    save_stack = bytes.fromhex("48 83 ec 28")
    restore_stack = bytes.fromhex("48 83 c4 28 c3")
    normal = save_stack + bytes.fromhex("49 89 c9") + call_bytes + restore_stack
    error = save_stack + call_bytes + restore_stack
    handler = bytes.fromhex("8b 01 03 02 45 85 c0") + bytes((0x74, len(normal))) + normal + error
    logger = bytes.fromhex("4c 89 44 24 18 4c 89 4c 24 20 0f b6 02 48 8d 44 24 18")
    helper = bytes.fromhex("8b 01 03 02 44 01 c0 41 03 01 c3")
    logger += save_stack + bytes.fromhex("49 89 c0 ff 15 00010000") + restore_stack
    visible = check(handler, "handle_request", arguments, children=(helper, logger))
    assert "call handle_request [in r8d=17]" in visible, visible

    # Reload RCX's home through a pushed and allocated frame after writing
    # all 24 result bytes. An unknown-Itanium result stays in physical form.
    writer = "53 48 83 ec 20 48 89 4c 24 30 48 8b 1a 48 89 19 48 89 59 08 48 89 59 10 "
    reload = "48 8b 44 24 30 "
    finish = "48 83 c4 20 5b c3"
    for tail, expected in (
        (reload, "-> Box::build [rcx=rsp+40,rdx=rsp+56]"),
        ("8b 02 ", "Box::build(rsp+40,rdx=rsp+56)"),
        ("48 c7 44 24 30 19000000 " + reload, "Box::build(rsp+40,rdx=rsp+56)"),
    ):
        visible = check(bytes.fromhex(writer + tail + finish), "_ZN3Box5buildEPKj")
        assert expected in visible, visible

    # A negative frame address can still alias the home via a callee write.
    visible = check(bytes.fromhex(writer + "48 8d 4c 24 10 ") + call_bytes + bytes.fromhex(reload + finish),
                    "_ZN3Box5buildEPKj", children=(bytes.fromhex("48 c7 41 20 19000000 c3"),))
    assert "-> Box::build [rcx=rsp+40,rdx=rsp+56]" in visible, visible


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(sys.argv[1]).resolve()
        root = Path(tmp)
        check_pe(exe, root / "invoice.dll")
        check_fresh_setup(exe, root / "prepared.dll")
        check_nested_inputs(exe, root / "nested.dll")
        check_carried_temporary(exe, root / "temporaries.dll")
        check_vector_saves(exe, root / "vector-save.dll")
        check_private_spill(exe, root / "spill.dll")
        check_frame_addresses(exe, root / "frame-addresses.dll")
        check_scalar_trials(exe, root / "scalar-trials.dll")
        check_stack_arguments(exe, root / "physical-stack.dll")
        check_wide_stack(exe, root / "wide-stack.dll")
        check_stack_forwarding(exe, root / "stack-forward.dll")
        check_shared_suffix(exe, root / "shared-suffix.dll")
        check_tail_replacement(exe, root / "tail-replacement.dll")
        check_stack_lanes(exe, root / "stack-lanes.dll")
        check_peer_arithmetic(exe, root / "peer-arithmetic.dll")
        check_scalar_homes(exe, root / "scalar-homes.dll")
        check_mixed_replay(exe, root / "mixed-replay.dll")
        check_stack_cmov(exe, root / "stack-cmov.dll")
        check_local_index(exe, root / "local-index.dll")
        check_input_terminal(exe, root / "input-terminal.dll")
        check_register_forwarding(exe, root / "register-forwarding.dll")
        check_input_call_end(exe, root / "input-call-end.dll")
        check_input_child_stop(exe, root / "input-child-stop.dll")
        check_biased_frame(exe, root / "biased-frame.dll")
        check_helper_budget(exe, root / "helper-budget.dll")
        check_late_helpers(exe, root / "late-helpers.dll")
        check_repeated_stack_setup(exe, root / "repeated-stack-setup.dll")
        check_late_calls(exe, root / "late-calls.dll")
        check_explained_assembly(exe, root / "explained-assembly.dll")
        check_local_buffers(exe, root / "buffers.dll")
        check_reconverging_values(exe, root / "diamonds.dll")
        check_anonymous_recursion(exe, root / "anonymous.dll")
        check_peer_setups(exe, root / "peers.dll")
        check_local_layout(exe, root / "local-layout.dll")
        check_outgoing_space(exe, root / "outgoing-space.dll")
        check_focused_stack_entries(exe, root / "stack-entries.dll")
        check_forwarded_stack_peers(exe, root / "forwarded-stack-peers.dll")
        check_msvc_stack_peer(exe, root / "msvc-stack-peer.dll")
        check_peer_entries(exe, root / "peer-entries.dll")
        check_mixed_call_budget(exe, root / "mixed-budget.dll")
        check_repeated_call_window(exe, root / "repeated.dll")
        check_call_group_history(exe, root / "group-history.dll")
        check_selected_copies(exe, root / "selected-copies.dll")
        check_open_copies(exe, root / "open-copies.dll")
        check_selected_flag_bytes(exe, root / "flag-bytes.dll")
        check_selected_image_inputs(exe, root / "image-inputs.dll")
        check_prior_copies(exe, root / "prior-copies.dll")
        check_cross_calls(exe, root / "cross-calls.dll")
        check_peer_save(exe, root / "peer-save.dll")
        check_window_literals(exe, root / "window-literals.dll")
        check_table_writes(exe, root / "table-writes.dll")
        check_window_row(exe, root / "window-row.dll")
        check_focused_literals(exe, root / "focused-literals.dll")
        check_padded_writes(exe, root / "padded-writes.dll")
        check_frame_slots(exe, root / "frame-slots.dll")
        check_stack_immediates(exe, root / "stack-immediates.dll")
        check_register_transfers(exe, root / "register-transfers.dll")
        check_pushed_allocation(exe, root / "pushed-allocation.dll")
        check_stack_probe(exe, root / "stack-probe.dll")
        check_joined_inputs(exe, root / "joins.dll")
        check_long_joins(exe, root / "long-joins.dll")
        check_constant_guards(exe, root / "constant-guards.dll")
        check_trial_shrink(exe, root / "trial-shrink.dll")
        check_joined_kills(exe, root / "joined-kills.dll")
        check_result_origins(exe, root / "result-origins.dll")
        check_leaf_copies(exe, root / "leaf-copies.dll")
        check_partial_sources(exe, root / "partial-sources.dll")
        check_spilled_results(exe, root / "spilled-results.dll")
        check_separate_returns(exe, root / "separate-returns.dll")
        check_helper_return_width(exe, root / "helper-return-width.dll")
        check_forwarded_scalar_reads(exe, root / "forwarded-scalar-reads.dll")
        check_home_cursor(exe, root / "cursor.dll")
        check_nested_lifetime_inputs(exe, root / "base.dll")
        check_string_count_literals(exe, root / "string-count-literals.dll")
        check_recursive_stack_writes(exe, root / "recursive-stack-writes.dll")
        check_recursive_and_atomic(exe, root / "recursive.dll")
        check_thread_loads(exe, root / "thread-loads.dll")
        check_vector_parts(exe, root / "vector.dll")
        check_packed_scalar_math(exe, root / "packed-math.dll")
        check_mixed_scalars(exe, root / "scalars.dll")
        check_packed_scalars(exe, root / "packed-scalars.dll")
        check_stack_load_literals(exe, root / "stack-load-literals.dll")
        check_copied_store_literals(exe, root / "copied-store-literals.dll")
        check_scalar_constants(exe, root / "scalar-constants.dll")
        check_early_literals(exe, root / "early-literals.dll")
        check_cleanup_inputs(exe, root / "cleanup.dll")
        check_forwarding(exe, root / "forwarding.dll")
        check_focused_origins(exe, root / "origins.dll")
        check_remote_trials(exe, root / "remote-trials.dll")
        check_indirect_child(exe, root / "indirect-child.dll")
        check_scalar_home_slot(exe, root / "scalar-home-slot.dll")
        check_scalar_scratch(exe, root / "scalar-scratch.dll")
        check_stack_scalar_types(exe, root / "stack-scalar-types.dll")
        check_focused_scalar_sources(exe, root / "focused-scalar-sources.dll")
        check_nested_scalar(exe, root / "nested-scalars.dll")
        check_scalar_preservation(exe, root / "preserved-lanes.dll")
        check_after_chained_rows(exe, root / "after-chain.dll")
        check_dispatch_inputs(exe, root / "dispatch.dll")
        check_shared_switch_inputs(exe, root / "shared-switch.dll")
        check_window_switch_inputs(exe, root / "window-switch.dll")
        check_bounded_frame_indices(exe, root / "bounded-frame.dll")
        check_loop_switch_inputs(exe, root / "loop-switch.dll")
        check_elf(exe, root / "invoice.so")
        check_elf_entry_prefix(exe, root / "entry-prefix.so")
        check_elf_cutoff_prefix(exe, root / "cutoff-prefix.so")
        check_itanium_templates(exe, root / "arithmetic.dll")
        check_bounded_peer(exe, root / "bounded-peer.dll")
        check_bounded_target(exe, root / "bounded.dll")
        check_stack_replay(exe, root / "stack-replay.dll")
        check_possible_result_replay(exe, root / "possible-result-replay.dll")
        check_pending_register(exe, root / "pending-register.dll")
        check_stack_joins(exe, root / "stack-joins.dll")
        check_lifetime_aliases(exe, root / "lifetime.dll")
        check_packed_preparation(exe, root / "scalar-producers.dll")
        check_fixed_helper(exe, root / "fixed-helper.dll")
        check_direct_math(exe, root / "direct-math.dll")
        check_math_import(exe, root / "math-import.dll")
        check_declared_scalar_cache(exe, root / "math-cache.dll")
        check_byte_import(exe, root / "byte-import.dll")
        check_import_budget(exe, root / "import-budget.dll")
        check_empty_terminal(exe, root / "empty-terminal.dll")
        check_implicit_selector(exe, root / "implicit-selector.dll")
        check_empty_peers(exe, root / "empty-peers.dll")
        check_empty_fanout(exe, root / "empty-fanout.dll")
        check_import_extent(exe, root / "import-extent.dll")
        check_local_setup_before_gap(exe, root / "local-setup.dll")
        check_restored_register_exit(exe, root / "register-exit.dll")
        check_tail_writes(exe, root / "tail-writes.dll")
        check_crt_transfer(exe, root / "receipt.dll")
        check_alternate_returns(exe, root / "alternate-exits.dll")
        check_result_positions(exe, root / "slots.dll")
        check_return_storage(exe, root / "result.dll")
        check_return_storage_display(exe, root / "result-display.dll")
        check_win64_homes(exe, root / "win64-home.dll")
    print("[PASS] native call input boundaries, registers, and linkage evidence")
