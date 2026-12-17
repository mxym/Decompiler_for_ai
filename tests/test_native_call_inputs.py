"""Check call input recovery from bounded x86-64 code and linkage names."""
import json
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

from test_native_callsite import run, text
from test_native_coff import fixture as coff
from test_native_elf import image as elf
from test_native_query import program


def direct(opcode, ip, target):
    return bytes([opcode]) + struct.pack("<i", target - ip - 5)


def pe_call(exe, path, bodies, setup="", names=(), slots=(0x1000, 0x1020),
            leaf_without_unwind=False, target_offset=0, alignment=b"", frame=0x28):
    dest, entry = slots
    allocate = bytes.fromhex("48 83 ec") + bytes([frame]) + bytes.fromhex(setup)
    caller = allocate + direct(0xe8, entry + len(allocate), dest + target_offset)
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
    commands = [f"explain {entry:x}", f"function-asm {entry:x}", f"explain {entry:x}"]
    first, asm, repeat = run(exe, path, commands)
    assert first == repeat
    assert any(line["rva"] == entry + len(allocate) for line in asm["lines"])
    return text(first)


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

    def view(early, late, killed=kill, extra=""):
        body = bytes.fromhex("85 c9 75") + bytes([len(early)]) + early
        body += killed + b"\x90" * 500 + late
        entry = 0x1000 + (len(body) + 15) // 16 * 16
        return pe_call(exe, path, [body], "b9 09000000 " + extra, slots=(0x1000, entry), frame=0x38)

    positive = view(narrow_exit, late_exit)
    assert "sub_1000(9)" in positive, positive
    for negative in (view(narrow_exit, stack_exit, extra=sixth_setup),
                     view(narrow_exit, vector_exit, killed=kill_integer+kill_other_xmm, extra="66 0f ef c9"),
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
            section = 0x98 + 240 + 40
            _, rva, _, file = struct.unpack_from("<IIII", data, section + 8)
            assert rva == runtime
            data.extend(bytes(file + 512 - len(data)))
            struct.pack_into("<IIII", data, section + 8, 512, rva, 512, file)
            if writable:
                struct.pack_into("<I", data, section + 36, 0xc0000040)
            if delayed:
                struct.pack_into("<II", data, 0x98 + 216, runtime + 0x100, 64)
                struct.pack_into("<8I", data, file + 0x100, 1, runtime + 0x180, 0, slot, runtime + 0x140, 0, 0, 0)
            else:
                struct.pack_into("<II", data, 0x98 + 120, runtime + 0x100, 40)
                struct.pack_into("<5I", data, file + 0x100, runtime + 0x140, 0, 0, runtime + 0x180, slot)
            for off in (0x140, 0x160):
                struct.pack_into("<Q", data, file + off, runtime + 0x1a0)
            struct.pack_into("<32s", data, file + 0x180, module.encode())
            struct.pack_into("<64s", data, file + 0x1a2, symbol.encode())
        path.write_bytes(data)
        rows = run(exe, path, [f"explain {entry:x}", "calls 1000"])
        return tuple(map(text, rows))

    for thunk in (False, True):
        good, linked = fixture("UCRTBase.dll", thunk=thunk)
        assert "strlen" in linked and "sub_1000(" in good, (good, linked)
    for module, kwargs in (("textutils.dll", {}), ("ucrtbase.dll", {"writable": True}),
                           ("ucrtbase.dll", {"delayed": True}), ("ucrtbase.dll", {"sysv": True}),
                           ("ucrtbase.dll", {"symbol": "printf"}), ("ucrtbase.dll", {"local": True}),
                           ("ucrtbase.dll", {"thunk": True, "writable_code": True})):
        view, linked = fixture(module, **kwargs)
        assert "sub_1000(" not in view, (module, kwargs, view, linked)

    for thunk in (False, True):
        for name in ("_Znwy", "_Znay", "_ZdlPvy", "_ZdaPv", "_ZnwyPv", "_ZnwyRKSt9nothrow_t"):
            view, linked = fixture("LIBSTDC++-6.DLL", name, thunk=thunk)
            assert "sub_1000(" in view, (name, thunk, view, linked)
    for name in ("_Znwyz", "_Znwyd", "_Znwy4Blob", "_Znwyiiii", "_ZdlPcy", "_ZN5OwnernwEy",
                 "_ZnwySt11align_val_t", "_ZnwyPv!bad", "_Znwm"):
        view, linked = fixture("libstdc++-6.dll", name, thunk=True)
        assert "sub_1000(" not in view, (name, view, linked)
    for module, options in (("private.dll", {}), ("libstdc++-6.dll", {"writable": True}),
                            ("libstdc++-6.dll", {"delayed": True}), ("libstdc++-6.dll", {"sysv": True}),
                            ("libstdc++-6.dll", {"thunk": True, "writable_code": True})):
        view, linked = fixture(module, "_Znwy", **options)
        assert "sub_1000(" not in view, (module, options, view, linked)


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


def xmm_first_read_image(path):
    a,b,c,clean = 0x1000,0x3ac0,0x2300,0x2340
    def index(target):
        return ((target ^ (target>>12))*2654435761 & 0xffffffff)>>18
    assert a!=b and index(a)==index(b)==0x574
    # Two different first reads in the very same old cache slot.
    funcs={a:bytes.fromhex("66 0f 7e c0 c3"), b:bytes.fromhex("f2 0f 59 c1 c3"),
           c:bytes.fromhex("85 ff 74 05 66 0f 7e c0 c3 31 c0 c3"), clean:bytes.fromhex("31 c0 c3")}
    calls = {}
    def caller(start,target,copy=False,prefix=b"",witness=True):
        code=bytes.fromhex("48 83 ec 08")+prefix+bytes.fromhex("66 0f 28 c1" if copy else "")
        call=start+len(code)
        funcs[start]=code+b"\xe8"+struct.pack("<i",target-call-5)+bytes.fromhex("48 83 c4 08 c3")
        calls[start]=(call,target,(32 if target==a else 64) if witness else 0,int(copy))
    for ip,target,copy in ((0x2800,a,False),(0x2840,b,False),(0x2880,a,True),
                           (0x28c0,a,False),(0x2900,b,True)):
        caller(ip,target,copy)
    # A genuine overwrite, a two-entry caller merge, and a preceding
    # real CALL must not inherit an incoming vector fact. A conditional
    # callee read likewise cannot masquerade as an entry-prefix read.
    caller(0x2940,a,prefix=bytes.fromhex("66 0f ef c0"),witness=False)
    caller(0x2980,a,prefix=bytes.fromhex("85 ff 74 04 66 0f 28 c1"),witness=False)
    caller(0x29c0,a,prefix=direct(0xe8,0x29c4,clean),witness=False)
    caller(0x2a00,c,witness=False)
    d=bytearray(0x4400)
    d[:16]=b"\x7fELF"+bytes([2,1,1])+bytes(9)
    struct.pack_into("<HHIQQQIHHHHHH",d,16,3,62,1,0,64,0,0,64,56,4,0,0,0)
    for i,(kind,flags,off,size) in enumerate(((1,4,0,0x200),(1,5,0x1000,0x3000),
                                             (1,4,0x4000,0x400),(0x6474e550,4,0x4000,12+8*len(funcs)))):
        struct.pack_into("<IIQQQQQQ",d,64+56*i,kind,flags,off,off,off,size,size,4)
    cie=0x4000+12+8*len(funcs)
    struct.pack_into("<IiI",d,0x4000,0x3b031b01,cie-0x4004,len(funcs))
    struct.pack_into("<II12s",d,cie,16,0,bytes.fromhex("01 7a 52 00 01 78 10 01 1b"))
    fde=cie+20
    for j,(ip,code) in enumerate(sorted(funcs.items())):
        d[ip:ip+len(code)]=code
        struct.pack_into("<ii",d,0x4000+12+j*8,ip-0x4000,fde-0x4000)
        struct.pack_into("<IIiiI",d,fde,16,fde+4-cie,ip-(fde+8),len(code),0)
        fde+=20
    path.write_bytes(d)
    return calls

def check_first_xmm_read(exe, path):
    calls=xmm_first_read_image(path)
    for mode in ("--session","--session-compact"):
        forward=tuple(calls)
        saved={}
        for order in (forward,tuple(reversed(forward))):
            commands="".join(f"explain rva:{ip:x}\n" for ip in order)
            result=subprocess.run([exe,path,mode,"--json","--gpu=off"],input=commands.encode(),
                                  capture_output=True,check=True,timeout=20)
            assert not result.stderr,result.stderr
            rows=[json.loads(line) for line in result.stdout.splitlines()]
            assert len(rows)==len(order),result.stdout
            scope=None
            for ip,row in zip(order,rows):
                if "scope_ref" in row:
                    assert row.pop("scope_ref")=="prev" and scope is not None,row
                    assert "scope" not in row,row
                    row["scope"]=scope
                else:
                    scope=row.get("scope")
                assert "error" not in row and not row["limited"],row
                _,target,width,source=calls[ip]
                line=next(line for line in text(row).splitlines() if f"call +0x{target:x}" in line)
                if width:
                    suffix=f" [in xmm0.lo{width}=entry.xmm{source}.lo{width}]"
                    assert line==f"call +0x{target:x}"+suffix and text(row).count(" [in xmm")==1,row
                else:
                    assert " [in xmm" not in text(row),row
                if ip in saved:
                    assert row==saved[ip],(mode,hex(ip),saved[ip],row)
                saved[ip]=row

def check_paid_cutoff_entry32(exe, root):
    from test_native_elf_split import framed, jump
    PRIMARY,COLLISION,TAIL=0x1400,0x3ec0,0x4f00
    def cache_index(x):
        return (((x^(x>>12))*2654435761)&0xffffffff)>>18
    assert PRIMARY!=COLLISION and cache_index(PRIMARY)==cache_index(COLLISION)
    head=bytes.fromhex("4885ff 4885f6 4885d2 4885c9")
    read=bytes.fromhex("4489c0 4489ca") # EAX <- R8D, EDX <- R9D
    long=bytes.fromhex("90")*500+b"\xc3"
    start=bytes.fromhex("f30f1efa")
    setup=bytes.fromhex("4883ec08")
    finish=bytes.fromhex("4883c408 c3")

    def caller(at,target,pre=b""):
        body=start+setup+pre
        return body+jump(b"\xe8",at+len(body),target)+finish

    def make(kind):
        primary=start+head+read+bytes.fromhex("85c0 85d2")+long
        if kind=="conditional":
            # An alternate edge bypasses exactly the two physical reads.
            primary=start+head+bytes.fromhex("85ff 7406")+read+long
        elif kind=="aliased-callee":
            # R8B overwrites the demanded low 32-bit version.
            primary=start+head+bytes.fromhex("41b007")+read+long
        elif kind=="aliased-client":
            pass
        elif kind=="tail":
            prefix=start+read
            primary=prefix+jump(b"\xe9",PRIMARY+len(prefix),TAIL)
        elif kind=="terminal":
            primary=start+read+bytes.fromhex("0f0b")
        elif kind=="closed":
            primary=start+read+b"\xc3"
        elif kind=="client-join":
            pass
        elif kind!="collision":
            raise AssertionError(kind)
        sink=start+bytes.fromhex("b804000000 c3")
        prefix=bytes.fromhex("85ff 7403 4531c0") if kind=="client-join" else (
            bytes.fromhex("41b007 41b108") if kind=="aliased-client" else b"")
        rows=[(0x1000,caller(0x1000,PRIMARY,prefix),""),
              (0x1040,caller(0x1040,PRIMARY,bytes.fromhex("41b007 41b108")),""),
              (0x1080,caller(0x1080,COLLISION),""),
              (PRIMARY,primary,""),(COLLISION,sink,""),(TAIL,sink,"")]
        # framed generates small GNU unwind records. Move its data segment
        # to a disjoint file range so these larger NOP fixtures stay mapped.
        raw=framed([(a,b"\xc3","") for a,_,_ in rows],frame_address=0x8000)
        frame=bytearray(raw[0x300:0x500])
        data=bytearray(raw[:0x200])+bytearray(0x5000)
        data[0x5000:0x5200]=frame
        struct.pack_into("<QQ",data,64+56+32,0x4000,0x4000)
        for index in (2,3):
            struct.pack_into("<Q",data,64+56*index+8,0x5000)
        for a,body,_ in rows:
            pos=0x200+a-0x1000
            data[pos:pos+len(body)]=body
        cursor=12+8*len(rows)+8+16
        for _,body,_ in rows:
            struct.pack_into("<I",data,0x5000+cursor+12,len(body))
            cursor+=20
        return data

    # The three CALL sites share a target, or share the exact cache slot.
    # Bind only the first unchanged site, never the overwritten call.
    for case in ("collision", "conditional", "aliased-callee", "aliased-client",
                 "client-join", "tail", "terminal", "closed"):
        path=root/(case+".elf")
        path.write_bytes(make(case))
        for mode in ("--session","--session-compact"):
            forward=(0x1000,0x1040,0x1080,0x1000,0x1040)
            reverse=(0x1080,0x1040,0x1000,0x1080,0x1000)
            saved={}
            for order in (forward,reverse):
                result=subprocess.run([exe,path,mode,"--json","--gpu=off"],
                    input="".join(f"explain {ip:x}\n" for ip in order).encode(),
                    capture_output=True,check=True,timeout=20)
                assert not result.stderr,result.stderr
                rows=[json.loads(line) for line in result.stdout.splitlines()]
                assert len(rows)==len(order),result.stdout
                scope=None
                for ip,row in zip(order,rows):
                    if "scope_ref" in row:
                        assert row.pop("scope_ref")=="prev" and scope is not None,row
                        row["scope"]=scope
                    else:
                        scope=row.get("scope")
                    assert not row.get("error") and not row["limited"],row
                    content=text(row)
                    if ip==0x1000 and case=="collision":
                        assert "call +0x1400 [in r8d=entry.r8d,r9d=entry.r9d]" in content,row
                    else:
                        assert "r8d=entry.r8d" not in content and "r9d=entry.r9d" not in content,row
                    if ip==0x1040 and case=="collision":
                        assert "call +0x1400 [r8b=7,r9b=8] [in r8d,r9d]" in content,row
                    if ip in saved:
                        assert row==saved[ip],(case,mode,hex(ip),saved[ip],row)
                    saved[ip]=row


def check_paid_projected_entry64(exe, root):
    from test_native_elf_split import framed, jump

    original, collision, ret_target=0x1400,0x3ec0,0x4f00
    index=lambda rva: (((rva^(rva>>12))*2654435761)&0xffffffff)>>18
    assert original!=collision and index(original)==index(collision)

    def fixture(kind):
        enter=bytes.fromhex("f30f1efa 4883ec08")
        leave=bytes.fromhex("4883c408 c3")

        def caller(ip,target,setup=b"",use=b""):
            prefix=enter+setup
            return prefix+jump(b"\xe8",ip+len(prefix),target)+use+leave

        copy=bytes.fromhex("89c1 31c0 8d4103")  # ECX from original EAX; independently kill old RAX.
        reads=bytes.fromhex("8b07 8b16 85c0 85d2 4489c0 4489ca 85c0 85d2 4885d2 4885c9")
        if kind=="conditional":
            # A real branch can bypass the two wide reads; no prefix fact.
            reads=bytes.fromhex("85d2 7404 8b07 8b16")+reads[4:]
        if kind=="overwrite":
            # Entry RDI is replaced, RSI is not. Do not lose the latter.
            reads=bytes.fromhex("4889d7")+reads
        leaf=bytes.fromhex("f30f1efa")+reads+b"\x90"*500+b"\xc3"
        sink=bytes.fromhex("f30f1efa b804000000 c3")
        rows=[
            (0x1000,caller(0x1000,original,use=copy),""),
            (0x1040,caller(0x1040,original,bytes.fromhex("4889d7 4889ce"),copy),""),
            (0x1080,caller(0x1080,original),""),
            (0x10c0,caller(0x10c0,collision),""),
            (0x10e0,caller(0x10e0,original,bytes.fromhex("85d2 7403 4889d7"),copy),""),
            (original,leaf,""),(collision,sink,""),(ret_target,sink,""),
        ]
        raw=framed([(a,b"\xc3","") for a,_,_ in rows],frame_address=0x8000)
        result=bytearray(raw[:0x200])+bytearray(0x5000)
        result[0x5000:0x5200]=raw[0x300:0x500]
        struct.pack_into("<QQ",result,64+56+32,0x4000,0x4000)
        for index in (2,3):
            struct.pack_into("<Q",result,64+56*index+8,0x5000)
        fde=12+8*len(rows)+8+16
        for ip,body,_ in rows:
            offset=0x200+ip-0x1000
            result[offset:offset+len(body)]=body
            struct.pack_into("<I",result,0x5000+fde+12,len(body))
            fde+=20
        return result

    for kind in ("normal","conditional","overwrite"):
        file=root/(kind+"-projected.so")
        file.write_bytes(fixture(kind))
        for mode in ("--session","--session-compact"):
            for order in ((0x1000,0x1040,0x1080,0x10c0,0x10e0,0x1000,0x1080),
                          (0x10c0,0x10e0,0x1040,0x1080,0x1000,0x10c0,0x1000)):
                queries="".join(f"explain {ip:x}\n" for ip in order)
                result=subprocess.run([exe,file,mode,"--json","--gpu=off"],input=queries.encode(),
                                      capture_output=True,check=True,timeout=20)
                assert not result.stderr,result.stderr
                rows=[json.loads(line) for line in result.stdout.splitlines()]
                assert len(rows)==len(order),result.stdout
                saved={}
                scope=None
                for ip,row in zip(order,rows):
                    if "scope_ref" in row:
                        assert row.pop("scope_ref")=="prev" and scope is not None,row
                        row["scope"]=scope
                    else:
                        scope=row.get("scope")
                    assert not row.get("error") and not row["limited"],row
                    lines=text(row).splitlines()
                    if ip==0x1000:
                        expected="ecx=call(+0x1400).eax"
                        if kind=="normal":
                            expected+=" /* in rdi=entry.rdi,rsi=entry.rsi */"
                        elif kind=="overwrite":
                            expected+=" /* in rsi=entry.rsi */"
                        assert lines==["endbr64",expected,"eax=0","return u32(rcx+3)"],row
                    elif ip==0x1040:
                        assert lines==["endbr64","ecx=call(+0x1400,rdi=rdx,rsi=rcx).eax",
                                       "eax=0","return u32(rcx+3)"],row
                    elif ip==0x1080:
                        expected="call +0x1400"
                        if kind!="conditional":
                            expected+=" [in r8d=entry.r8d,r9d=entry.r9d]"
                        assert lines==["endbr64",expected,"ret"],row
                    elif ip==0x10c0:
                        assert lines==["endbr64","call +0x3ec0","ret"],row
                    else:
                        assert any("call" in line and "+0x1400" in line for line in lines),row
                        assert not any("=entry." in line for line in lines),row
                    if ip in saved:
                        assert row==saved[ip],(kind,mode,ip,row,saved[ip])
                    saved[ip]=row


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(sys.argv[1]).resolve()
        root = Path(tmp)
        check_pe(exe, root / "invoice.dll")
        check_elf(exe, root / "invoice.so")
        check_first_xmm_read(exe, root / "entry-lane.so")
        check_paid_cutoff_entry32(exe, root)
        check_paid_projected_entry64(exe, root)
        check_itanium_templates(exe, root / "arithmetic.dll")
        check_bounded_target(exe, root / "bounded.dll")
        check_lifetime_aliases(exe, root / "lifetime.dll")
        check_crt_transfer(exe, root / "receipt.dll")
        check_return_storage(exe, root / "result.dll")
        check_return_storage_display(exe, root / "result-display.dll")
        check_win64_homes(exe, root / "win64-home.dll")
    print("[PASS] native call input boundaries, registers, and linkage evidence")
