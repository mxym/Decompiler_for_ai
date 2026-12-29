"""Versioned ELF import proofs and recovered loop fields. Fixtures are never executed."""
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

from test_native_elf import image, sectionless


def version_hash(version):
    h = 0
    for ch in version.encode():
        h = (h << 4) + ch
        h = (h ^ ((h & 0xf0000000) >> 24)) & 0x0fffffff
    return h


def invoice(*, name="abort", version="GLIBC_2.2.5", soname="libc.so.6", info=0x12, visibility=0,
            flags=0, version_id=2, defined=False, extra=False, indirect=False, plain=False,
            duplicate=False, kind=None, binding=0, missing=False, trailer=b"", register=False):
    data = sectionless(False)
    struct.pack_into("<Q", data, 24, 0)
    symbol = name.encode()
    strings = b"\0invoice\0" + symbol + b"\0" + soname.encode() + b"\0" + version.encode() + b"\0"
    data[0x600:0x600+len(strings)] = strings
    # Save the bill pointer, loop over its cents field, or call an external function.
    loop = bytes.fromhex("53 48 89 fb 85 f6 78 09 8b 43 18 ff ce 75 f9 5b c3")
    dest = 0x32e0
    if indirect:
        tail = b"\xff\x15" + struct.pack("<i", dest-0x1017)
    elif register:
        tail = b"\xff\xd0"
    else:
        tail = b"\xe8" + struct.pack("<i", 0x1050-0x1016)
    code = loop + tail + trailer
    data[0x200:0x200+len(code)] = code
    prefix = b"" if plain else bytes.fromhex("f3 0f 1e fa f2")
    data[0x250:0x250+len(prefix)+6] = prefix + b"\xff\x25" + struct.pack("<i", dest-0x1056-len(prefix))
    struct.pack_into("<IBBHQQ", data, 0x518, 1, 0x12, 0, 1, 0x1000, len(code))
    struct.pack_into("<IBBHQQ", data, 0x530, strings.index(symbol), info, visibility, int(defined), binding, 0)
    # Loader records are independent of section names.
    tags = [(1, strings.index(soname.encode())), (5, 0x3200), (10, len(strings)), (6, 0x3100),
            (11, 24), (4, 0x3270), (0x6ffffff0, 0x3290), (0x6ffffffe, 0x3298), (0x6fffffff, 1)]
    if missing:
        tags = tags[1:]
    tags += ([(7, 0x32b8), (8, 24), (9, 24)] if indirect else [(23, 0x32b8), (2, 48 if duplicate else 24), (20, 7)])
    if extra:
        tags.append((0x6ffffff0, 0x3290))
    tags.append((0, 0))
    size = len(tags)*16
    struct.pack_into("<IIQQQQQQ", data, 64+4*56, 2, 6, 0x400, 0x3000, 0x3000, size, size, 8)
    for n, pair in enumerate(tags):
        struct.pack_into("<QQ", data, 0x400+n*16, *pair)
    struct.pack_into("<3H", data, 0x690, 0, 1, version_id)
    struct.pack_into("<HHIII", data, 0x698, 1, 1, strings.index(soname.encode()), 16, 0)
    struct.pack_into("<IHHII", data, 0x6a8, version_hash(version), flags, 2, strings.index(version.encode()), 0)
    if kind is None:
        kind = 6 if indirect else 7
    struct.pack_into("<QQQ", data, 0x6b8, dest, (2 << 32) | kind, 0)
    if duplicate:
        struct.pack_into("<QQQ", data, 0x6d0, dest, 8, 0x1020)
    return data


def marked_plt(*, marker=0x1050, plate=(0x1040, 0x20, 16), now=True,
               duplicate_tag=False, alternate_slot=False, **options):
    data = invoice(plain=True, **options)
    # Keep the fixture's code and ELF tables in place; only relocate the
    # dynamic table to make room for the normally emitted GNU tags.
    ph = 64+4*56
    size = struct.unpack_from("<Q", data, ph+32)[0]
    tags = list(struct.iter_unpack("<QQ", data[0x400:0x400+size]))[:-1]
    for key, value in zip((0x70000000, 0x70000001, 0x70000003), plate):
        if value is not None:
            tags.append((key, value))
    if duplicate_tag:
        tags.append((0x70000000, plate[0]))
    if now:
        tags.append((0x6ffffffb, 1))
    tags.append((0, 0))
    dyntab = b"".join(struct.pack("<QQ", *pair) for pair in tags)
    end = 0x740 + len(dyntab)
    if len(data) < end:
        data.extend(b"\0"*(end-len(data)))
    struct.pack_into("<QQ", data, 64+3*56+32, end-0x400, end-0x400)
    struct.pack_into("<IIQQQQQQ", data, ph, 2, 6, 0x740, 0x3340, 0x3340,
                     len(dyntab), len(dyntab), 8)
    data[0x740:end] = dyntab
    struct.pack_into("<Q", data, 0x6c8, marker)
    if alternate_slot:
        struct.pack_into("<i", data, 0x252, 0x32e8-0x1056)
    return data


def imported_tail(*, restore=True, **options):
    # A block split separates the word load from the upper guard.
    # One arm restores the frame and tail-jumps outside every local FDE.
    data = invoice(name="publish", **options)
    code = bytearray.fromhex("53 0f b7 4f 10 45 85 c0 75 00 eb 01 cc 66 83 f9 02 77 00 48 8d 15")
    code += struct.pack("<i", 0x2000 - 0x1000 - len(code) - 4)
    code += bytes.fromhex("48 63 04 8a 48 01 d0 ff e0")
    first = len(code)
    code += bytes.fromhex("31 c0 5b c3 90 b0 02 5b c3")
    tail = len(code)
    code[9] = tail - 10
    code[18] = tail - 19
    code += bytes.fromhex("5b e9" if restore else "90 e9")
    code += struct.pack("<i", 0x1050 - 0x1000 - len(code) - 4)
    data[0x200:0x200+len(code)] = code
    struct.pack_into("<Q", data, 0x528, len(code))
    struct.pack_into("<3i", data, 0x300, *(slot - 0x1000 for slot in (first, tail, first+5)))
    return data


def check_imported_tails(query):
    def check(data, closed):
        listing, catalog = query(data, b"function-asm 1000 64\nswitches 1000 8\n")
        assert ("partial" in listing["scope"]) != closed, listing
        assert len(catalog["lines"]) == 1, catalog
        text = catalog["lines"][0]["text"]
        assert text.startswith(("switch " if closed else "possible ") + "cx[0..2]"), catalog
        assert not any("noreturn" in line["text"] for line in listing["lines"]), listing

    for options in ({}, dict(plain=True), dict(indirect=True)):
        check(imported_tail(**options), True)
    for options in (dict(restore=False), dict(defined=True), dict(info=0x22), dict(info=0x11),
                    dict(visibility=1), dict(duplicate=True), dict(kind=1), dict(kind=6),
                    dict(binding=0x1050), dict(indirect=True, kind=7)):
        check(imported_tail(**options), False)
    for offset, value in ((0x6c8, 1), (0x6d0, 0x32e7), (0x6d0, 0x32da), (0x6d0, 0x1051)):
        data = imported_tail(duplicate=offset == 0x6d0)
        struct.pack_into("<Q", data, offset, value)
        check(data, False)


def check_marked_plt(query):
    name = dict(name="__stack_chk_fail", version="GLIBC_2.4")
    call, body, raw = query(marked_plt(**name), b"calls 1000\nexplain 1000 80\nasm 1011\n")
    assert [line["rva"] for line in call["lines"]] == [0x1011], call
    assert "noreturn" in call["lines"][0]["text"] and "partial:" not in body["scope"], (call, body)
    assert "ret" in body["lines"][0]["text"] and "falls through" not in str(body), body
    assert raw["lines"][0]["rva"] == 0x1011 and "noreturn" not in str(raw), raw

    negatives = [dict(marker=0x1040), dict(marker=0x1051), dict(marker=0x1060),
                 dict(plate=(0x1040, 0x20, None)), dict(plate=(0x1040, 0x20, 8)),
                 dict(plate=(0x1040, 0x400, 16)), dict(duplicate_tag=True), dict(now=False),
                 dict(alternate_slot=True), dict(duplicate=True), dict(indirect=True),
                 dict(soname="invoice.so"), dict(info=0x22), dict(name="invoice_stop")]
    for extra in negatives:
        call, body = query(marked_plt(**(name | extra)), b"calls 1000\nexplain 1000 80\n")
        assert "extent ends at fall-through" in body["scope"] and "noreturn" not in str(call), (extra, call, body)


def wrapper(prefix="50", suffix="", *, size=None, catch=False, **options):
    # The invoice ends at its call to a separate local helper at 1030.
    data = invoice(**options)
    head = bytes.fromhex(prefix)
    code = head + b"\xe8" + struct.pack("<i", 0x1050-0x1035-len(head)) + bytes.fromhex(suffix)
    data[0x230:0x230+len(code)] = code
    struct.pack_into("<i", data, 0x212, 0x1030-0x1016)
    n = struct.unpack_from("<Q", data, 0x428)[0]
    extra = b"helper\0" + (b"__cxa_begin_catch\0CXXABI_1.3\0" if catch else b"")
    data[0x600+n:0x600+n+len(extra)] = extra
    struct.pack_into("<Q", data, 0x428, n+len(extra))
    struct.pack_into("<IBBHQQ", data, 0x548, n, 0x12, 0, 1, 0x1030, len(code) if size is None else size)
    struct.pack_into("<8I", data, 0x670, 1, 5 if catch else 4, 1, 0, 2, 3, 4 if catch else 0, 0)
    struct.pack_into("<Q", data, 0x468, 0x3180)
    struct.pack_into("<5H", data, 0x580, 0, 1, 2, 1, 3)
    if catch:
        # A second versioned PLT entry for the setup call at 1031.
        struct.pack_into("<IBBHQQ", data, 0x560, n+7, 0x12, 0, 0, 0, 0)
        struct.pack_into("<Q", data, 0x498, 0x31a0)
        struct.pack_into("<Q", data, 0x4a8, 48)
        data[0x5a0:0x5b8] = data[0x6b8:0x6d0]
        struct.pack_into("<QQQ", data, 0x5b8, 0x32f0, (4 << 32) | 7, 0)
        struct.pack_into("<H", data, 0x69a, 2)
        struct.pack_into("<I", data, 0x6b4, 16)
        struct.pack_into("<IHHII", data, 0x6b8, version_hash("CXXABI_1.3"), 0, 3,
                         n+extra.index(b"CXXABI_1.3"), 0)
        data[0x260:0x266] = b"\xff\x25" + struct.pack("<i", 0x32f0-0x1066)
    return data


def check_wrappers(query):
    terminate = dict(name="_ZSt9terminatev", soname="libstdc++.so.6", version="GLIBCXX_3.4")
    setup = "50 e8 2a000000"
    for data in (wrapper("50 58 bf 02000000 4883ec08", name="__assert_fail"),
                 wrapper(setup, catch=True, **terminate), wrapper(**terminate)):
        fields, body = query(data)
        assert "partial:" not in fields["scope"] and "partial:" not in body["scope"], (fields, body)
        assert fields["lines"] == [{"rva": 0x1008, "text": "arg1+0x18 read32"}]
    weak = wrapper(setup, catch=True, **terminate)
    weak[0x564] = 0x22
    for data in (weak, wrapper(size=0), wrapper(size=5), wrapper(suffix="c3"), wrapper("50 7400"),
                 wrapper("50 ffd0"), wrapper("58 50"), wrapper("50 48892424"), wrapper(setup, **terminate),
                 wrapper(name="_Unwind_Resume", soname="libgcc_s.so.1", version="GCC_3.0"),
                 wrapper(**dict(terminate, version="GLIBCXX_3.4.21"))):
        fields, body = query(data)
        assert "extent ends at fall-through" in body["scope"] and not fields["lines"], (fields, body)
    _, body = query(wrapper(trailer=bytes.fromhex("b8 2a000000 c3")))
    assert "42" in str(body) or "0x2a" in str(body), body


def closed_frames(*helpers, trailer="", personality=False, writable=False, imports=None, caller=None, spacing=32):
    # An indexed FDE per body. The first function calls 1020 after a push.
    data = image(0) if imports is None else invoice(**imports)
    ph = 3 if imports is None else 5
    struct.pack_into("<Q", data, 40, 0)
    struct.pack_into("<HHHH", data, 56, ph+1, 0, 0, 0)
    if writable:
        struct.pack_into("<I", data, 64+56+4, 7)
    rows = [caller or "50 e8 1a000000 "+trailer, *helpers]
    if imports is not None:
        struct.pack_into("<Q", data, 0x528, len(bytes.fromhex(rows[0])))
    header = 12 + 8*len(rows)
    struct.pack_into("<IIQQQQQQ", data, 64+2*56, 1, 4, 0x300, 0x2000, 0x2000, 0x100, 0x100, 4)
    struct.pack_into("<IIQQQQQQ", data, 64+ph*56, 0x6474e550, 4, 0x300, 0x2000, 0x2000, header, header, 4)
    struct.pack_into("<IiI", data, 0x300, 0x3b031b01, header-4, len(rows))
    if personality:
        cie = (bytes.fromhex("01 7a504c5200 01 78 10 07 9b") + struct.pack("<i", 0xf8-header-19)
               + bytes.fromhex("1b 1b 0c0708 9001 0000"))
        struct.pack_into("<Q", data, 0x3f8, 0x1000)
    else:
        cie = bytes.fromhex("01 7a5200 01 78 10 01 1b 0c0708 9001 0000")
    struct.pack_into("<II", data, 0x300+header, len(cie)+4, 0)
    data[0x308+header:0x308+header+len(cie)] = cie
    for i, text in enumerate(rows):
        code = bytes.fromhex(text)
        off = header + 8 + len(cie) + i*24
        rva = 0x1000 + spacing*i
        data[0x200+i*spacing:0x200+i*spacing+len(code)] = code
        struct.pack_into("<ii", data, 0x30c+i*8, rva-0x2000, off)
        rules = b"\x04"+struct.pack("<i", 0xec-off-17) if personality else b"\x00"
        if code[0] in (0x50, 0x55):
            rules += b"\x41\x0e\x10"
        struct.pack_into("<IIii8s", data, 0x300+off, 20, off+4-header, rva-(0x2000+off+8), len(code), rules)
    return data


def check_closed_frames(query):
    loop = "55 48 89 e5 85 ff 74 02 ff d0 eb f8"
    forward, back = "50 e8 1a000000", "50 e8 daffffff"
    cases = [(closed_frames(*bodies), True) for bodies in (
        (loop,), ("50 b8 c3000000 eb f9",), (forward, back), (forward, loop), ("eb fe",))]
    cases += [(closed_frames(*bodies), False) for bodies in (
        (forward, "50 85 ff 74 01 c3 eb f9"),  # one path returns
        (forward, "50 e8 1a000000", "c3"),    # a returning third routine
        ("50 85 ff 74 02 90 eb fd",),          # branch inside the final JMP
        ("50 ff e0 eb fc",), ("50 74 03 90 eb fb",),  # unknown tail or escaped edge
        ("50 eb fd",), ("50 48 89 c4 eb fb",),        # repeated push or changed RSP
        ("50 58 ff d0 eb fc",), ("50 0f 0b eb fc",),  # misaligned call or trap
        ("50 74 00",), ("50 74 02 ff d0 eb f9",))]
    cases += [(closed_frames(loop, writable=True), False), (closed_frames(loop, personality=True), False)]
    # Every alternate entry into a constant guard defeats the proof.
    guard = "50 b8 00000000 48 85 c0 74 05 e8 00ffffff"
    cases += [(closed_frames(guard+" eb fe"), True),
              (closed_frames(guard.replace("74 05", "75 05")+" eb fe"), False),
              (closed_frames(guard.replace("b8 00", "b8 01")+" eb fe"), False)]
    for target in (6, 9, 11):
        cases.append((closed_frames(guard+f" eb {256+target-18:02x}"), False))
    # The trap arm can resume into a separately reached terminal call.
    # Changing the cold callee or adding a continuation invalidates it.
    cold = "50 85 ff 75 03 cc 0f0b e9 13000000"
    arm = "e8 0b000000"
    cases += [(closed_frames(cold, arm, imports={}), True),
              (closed_frames(cold, arm+" c3", imports={}), False),
              (closed_frames(cold, arm, imports=dict(name="ordinary")), False)]
    # A conditional transfer may reach a separately indexed exit arm.
    # The fall-through must independently close, and imports must never
    # be promoted to the wholly local proof used for in-body joins.
    split = "50 85 ff 74 1b eb fe"
    cases += [(closed_frames(split, arm, imports={}), True),
              (closed_frames(split, arm, imports=dict(name="ordinary")), False),
              (closed_frames(split, arm+" c3", imports={}), False),
              (closed_frames(split.replace("74 1b", "74 1c"), arm, imports={}), False),
              (closed_frames("85 ff 74 1c eb fe", arm, imports={}), False),
              (closed_frames("50 85 ff 74 1b 85 f6 74 02 58 c3 eb fe", arm, imports={}), False)]
    throwing = dict(name="__cxa_throw", soname="libstdc++.so.6", version="CXXABI_1.3")
    end = "50 e8 2a000000"
    cases += [(closed_frames(end, imports=throwing), True),
              (closed_frames(end, imports=throwing, personality=True), False),
              (closed_frames(end, imports=dict(throwing, info=0x22)), False)]
    for data, expected in cases:
        assembly, body, batch, calls, fields = query(data, (
            b"function-asm 1000\nexplain 1000\nfunction-asm 1000,1020\ncalls 1000\nfields 1000\n"))
        assert "inferred extent" not in assembly["scope"]
        first = batch["functions"][0]["answer"]
        for result in (assembly, body, first, calls):
            assert ("noreturn" in str(result)) == expected, (expected, result)
        assert ("extent ends at fall-through" in fields["scope"]) != expected, fields
    # A proven closed callee never removes an in-body continuation.
    data = closed_frames(loop, trailer="b8 2a000000 c3")
    raw, = query(data, b"function-asm 1000\n")
    assert [x["rva"] for x in raw["lines"]] == [0x1000, 0x1001, 0x1006, 0x100b]
    assert "noreturn" not in str(raw)


def check_closed_joins(query):
    # Both the entry branch and the instruction after CALL reach the same
    # load. A closed callee cannot contribute a different RDI to that join.
    prefix = "50 85 f6 75 05 e8 16000000 "
    ordinary = prefix+"8b 47 14 59 c3"
    repeated = prefix+"8b 47 14 85 c0 75 f0 59 c3"
    direct = "31 ff eb fe"
    cycle = ("50 e8 1a000000", "50 e8 daffffff")
    for caller in (ordinary, repeated):
        for helpers, options, closed in [
            ((direct,), {}, True), (cycle, {}, True),
            (("31 ff c3",), {}, False),  # returning path writes RDI
            ((cycle[0], "50 85 ff 74 01 c3 eb f9"), {}, False),
            ((direct,), dict(personality=True), False), ((direct,), dict(writable=True), False),
            (("50 e8 2a000000",), dict(imports={}), False),  # dynamically resolved abort
            (("50 85 ff 74 1b eb fe", "e8 0b000000"), dict(imports={}), False),
        ]:
            data = closed_frames(*helpers, caller=caller, **options)
            struct.pack_into("<Q", data, 24, 0)
            commands = [b"function-asm 1000", b"calls 1000", b"fields 1000", b"explain 1000 80"]
            raw, calls, fields, body = query(data, b"\n".join(commands)+b"\n")
            reverse = query(data, b"\n".join(reversed(commands))+b"\n")
            assert reverse == [body, fields, calls, raw], (helpers, options, reverse)
            assert 0x100a in [r["rva"] for r in raw["lines"]], raw
            for page in (raw, calls, body):
                assert ("noreturn" in str(page)) == closed, (helpers, options, page)
            if closed:
                assert fields["lines"] == [{"rva": 0x100a, "text": "arg1+0x14 read32"}], fields
            if helpers == ("31 ff c3",):
                assert not fields["lines"], fields

    # Counting incoming edges alone would allow a self-loop, or two
    # continuations that would lose their only outside inputs together.
    for caller in ("50 e8 1a000000 85 c0 75 fc 59 c3",
                   "50 85 f6 75 07 e8 16000000 eb 05 e8 0f000000 eb f7"):
        data = closed_frames(direct, caller=caller)
        raw, calls = query(data, b"function-asm 1000\ncalls 1000\n")
        assert "noreturn" not in str((raw, calls)), (raw, calls)


def exit_dispatch(helper=True, gap="66 90", terminal=True, peer=True, independent=True, **options):
    # The slow arm destroys the hoisted base before calling a terminal
    # helper. Its apparent continuation is another case with a back edge.
    code = bytearray.fromhex("53 48 8d 1d")
    code += struct.pack("<i", 0x20c0 - 0x1008)
    code += bytes.fromhex("89 f8 85 ff 75 02 89 f0")
    guard = len(code)
    code += bytes.fromhex("83 f8 02 77 00 48 63 0c 83 48 01 d9 ff e1")
    cold = len(code)
    code += bytes.fromhex("31 db e8")
    code += struct.pack("<i", (0x40 if helper else 0x50) - len(code) - 4)
    code += bytes.fromhex(gap)
    again = len(code)
    code += bytes.fromhex("89 f0 eb")
    code += bytes([(guard - len(code) - 1) & 255])
    done = len(code)
    code += bytes.fromhex("5b c3")
    code[guard+4] = len(code) - guard - 5
    if peer:
        code += b"\xe8"
        code += struct.pack("<i", 0x50 - len(code) - 4)
    else:
        code += bytes.fromhex("5b c3")
    assert len(code) <= 64
    leaf = "50 e8 0a000000" + ("" if terminal else " 58 c3")
    data = closed_frames(leaf, caller=code.hex(), imports=options, spacing=64)
    struct.pack_into("<3i", data, 0x3c0, *(v - 0x10c0 for v in (cold, again if independent else done, done)))
    return data


def check_exit_dispatch(query):
    cmds = [b"function-asm 1000 64", b"switches 1000 8", b"calls 1000 8", b"explain 1000 64",
            b"explain 101c[*] 8"]
    for opts, closed in (
            ({}, True), (dict(helper=False), True), (dict(gap="90"), True),
            (dict(gap="89 c0"), False),  # The gap can change upper bits.
            (dict(peer=False), False),   # No corroborating import in caller.
            (dict(independent=False), False),  # Case lacks an independent predecessor.
            (dict(name="ordinary"), False), (dict(terminal=False), False),
            (dict(info=0x22), False)):
        data = exit_dispatch(**opts)
        views = query(data, b"\n".join(cmds)+b"\n")
        assert query(data, b"\n".join(reversed(cmds))+b"\n") == views[::-1], (opts, views)
        raw, catalog, calls, body, cases = views
        for view in (raw, catalog, calls, body):
            assert ("partial" not in view["scope"]) == closed, (opts, view)
        assert len(catalog["lines"]) == 1 and catalog["lines"][0]["rva"] == 0x101c, catalog
        assert catalog["lines"][0]["text"].startswith(("switch " if closed else "possible ") +
                                                     "eax[0..2] default "), catalog
        assert ("noreturn" in next(r["text"] for r in raw["lines"] if r["rva"] == 0x1020)) == closed, raw
        if closed:
            shift = len(bytes.fromhex(opts.get("gap", "66 90")))
            assert [r["rva"] for r in cases["lines"]] == [0x101e, 0x1025+shift, 0x1029+shift], cases
            assert cases["scope"] == "switch; 3 slots", cases


def check_same_frame_import_joins(query):
    # E8 at +1005 has a distinct live incoming edge to +100a. E8 at
    # +1010 is the exact last instruction of the same indexed frame.
    body = "50 85 f6 75 05 e8 46 00 00 00 85 ff 75 02 59 c3 e8 3b 00 00 00"
    for code, options, expected in (
        (body, {}, [0x1005, 0x1010]),
        (body.replace("75 05", "75 0b"), {}, [0x1010]),
        (body, dict(imports=dict(name="ordinary")), []),
    ):
        data = closed_frames(caller=code, **({"imports": {}} | options))
        raw, calls, body_page = query(data, b"function-asm 1000\ncalls 1000\nexplain 1000 80\n")
        assert [r["rva"] for r in raw["lines"] if "noreturn" in r["text"]] == expected, raw
        assert 0x100a in [r["rva"] for r in raw["lines"]], raw
        assert any(r["text"] == "ret" for r in raw["lines"]), raw
        assert not raw["limited"] and not calls["limited"] and not body_page["limited"]
        assert (("noreturn" in str(calls)) == bool(expected)), calls


def check_detached_joins(query):
    # An ordinary path reaches the load beyond a run of true NOPs.
    # A preserved register or flag change in the gap is a continuation.
    for gap, imports, closed in (
            ("90", {}, True), ("66 90 0f 1f 40 00", {}, True),
            ("0f 1f 40 00", dict(name="ordinary"), False),
            ("89 c0", {}, False), ("f8", {}, False), ("f3 90", {}, False)):
        d = 5 + len(bytes.fromhex(gap))
        caller = f"50 85 f6 75 {d:02x} e8 46 00 00 00 {gap} 8b 47 14 59 c3"
        data = closed_frames(caller=caller, imports=imports)
        cmds = (b"function-asm 1000", b"calls 1000", b"explain 1000 80")
        raw, calls, body = query(data, b"\n".join(cmds)+b"\n")
        assert [body, calls, raw] == query(data, b"\n".join(reversed(cmds))+b"\n")
        positions = {line["rva"] for line in raw["lines"]}
        assert {0x1005, 0x100a, 0x1005+d} <= positions, (gap, raw)
        for view in (raw, calls, body):
            assert ("noreturn" in str(view)) == closed, (gap, view)
    # An unresolved sibling may keep the function partial, but neither
    # that sibling nor a speculative jump can witness a local join.
    for caller, imports, closed in (
            ("50 85 f6 74 0e 85 ff 75 05 e8 42000000 8b 47 14 59 c3 ff e0", {}, True),
            ("50 85 f6 74 10 85 ff 75 07 e8 42000000 66 90 8b 47 14 59 c3 ff e0", {}, True),
            ("50 85 f6 74 0e 85 ff 75 05 e8 42000000 8b 47 14 59 c3 ff e0", dict(name="ordinary"), False),
            ("50 85 f6 74 0f 85 ff eb 00 e8 42000000 85 c0 75 fc 59 c3 ff e0", {}, False)):
        data = closed_frames(caller=caller, imports=imports)
        raw, calls = query(data, b"function-asm 1000\ncalls 1000\n")
        for view in (raw, calls):
            assert "partial:" in view["scope"], view
            assert ("noreturn" in str(view)) == closed, (caller, view)
        assert any(row["rva"] == 0x100e for row in raw["lines"]), raw
    # Padding plus a self-loop is not an independent predecessor.
    data = closed_frames(caller="50 e8 4a000000 66 90 85 c0 75 fc 59 c3", imports={})
    assert "noreturn" not in str(query(data, b"function-asm 1000\ncalls 1000\n"))
    # The ordinary arm survives even in an LSDA frame. An invalid LSDA
    # cannot be treated as a plain zR record and used to certify the cut.
    for pad, known, closed in ((15, True, True), (40, True, False), (15, False, False)):
        caller = "50 85 f6 75 05 e8 46000000 8b 47 14 59 c3 59 c3"
        data = closed_frames(caller=caller, imports={}, personality=True)
        data[0x3ec:0x3f4] = bytes([0xff, 0xff, 1, 4, 5, 5, pad, 0])
        # Independent, dynamically named personality, separate from
        # the versioned exit import and its relocation.
        symbol = b"__gxx_personality_v0\0" if known else b"foreign_personality\0"
        data[0x648:0x648+len(symbol)] = symbol
        data[0x240] = 0xc3
        struct.pack_into("<Q", data, 0x428, 0x48+len(symbol))
        struct.pack_into("<IBBHQQ", data, 0x548, 0x48, 0x12, 0, 1, 0x1040, 1)
        struct.pack_into("<7I", data, 0x670, 1, 4, 1, 0, 2, 3, 0)
        struct.pack_into("<H", data, 0x696, 1)
        struct.pack_into("<H", data, 16, 2)
        struct.pack_into("<Q", data, 0x3f8, 0x1040)
        raw, calls, body, handlers = query(
            data, b"function-asm 1000\ncalls 1000\nexplain 1000 80\nhandlers 1000\n")
        for page in (raw, calls, body):
            assert ("noreturn" in str(page)) == closed, (pad, page, handlers)
        if closed:
            assert handlers["scope"] == "ELF LSDA" and handlers["lines"][0]["rva"] == 0x100f, handlers
        elif not known:
            assert "unverified" in handlers["scope"], handlers


def check_call_groups(query):
    # Only the last call has a proven terminal position. The other sites
    # must keep their continuation, even past the callback preview limit.
    for count in (2, 5):
        data = invoice()
        code = bytearray([0x85, 0xf6, 0x74, (count-1)*5+1])
        for i in range(count):
            if i+1 == count:
                code.append(0xc3)
            site = 0x1000+len(code)
            code += b"\xe8"+struct.pack("<i", 0x1050-site-5)
        data[0x200:0x200+len(code)] = code
        struct.pack_into("<Q", data, 0x528, len(code))
        first, raw, again = query(data, b"calls 1000\nfunction-asm 1000\ncalls 1000\n")
        assert first == again and len(first["lines"]) == 1, (first, again)
        assert first["lines"][0]["text"].endswith(f" x{count} ; at +0x{site:x} noreturn"), first
        assert [r["rva"] for r in raw["lines"] if "noreturn" in r["text"]] == [site], raw
        assert any(r["text"] == "ret" for r in raw["lines"]), raw


def check_version_lists(query):
    # LLD may place the two Verneed headers first and their auxiliary
    # lists afterwards. Exercise non-contiguous records in both lists.
    data = invoice()
    old_size = struct.unpack_from("<Q", data, 0x428)[0]
    other = b"libm.so.6\0"
    data[0x600+old_size:0x600+old_size+len(other)] = other
    struct.pack_into("<Q", data, 0x428, old_size+len(other))
    struct.pack_into("<Q", data, 0x478, 0x3180)
    struct.pack_into("<Q", data, 0x488, 2)
    struct.pack_into("<QQ", data, 0x4c0, 1, old_size)
    struct.pack_into("<QQ", data, 64+4*56+32, 224, 224)
    struct.pack_into("<HHIII", data, 0x580, 1, 1, old_size, 32, 16)
    libc = data.index(b"libc.so.6")-0x600
    struct.pack_into("<HHIII", data, 0x590, 1, 2, libc, 32, 0)
    data[0x5a0:0x5b0] = data[0x6a8:0x6b8]
    struct.pack_into("<H", data, 0x5a6, 3)
    data[0x5b0:0x5c0] = data[0x6a8:0x6b8]
    struct.pack_into("<HHI", data, 0x5b4, 0, 4, 1)
    struct.pack_into("<I", data, 0x5bc, 32)
    data[0x5d0:0x5e0] = data[0x6a8:0x6b8]
    fields, body = query(data)
    assert "partial:" not in fields["scope"] and "[noreturn]" in str(body), (fields, body)
    for offset, fmt, value in [(0x58c, "I", 4), (0x58c, "I", 0xfffffff0), (0x598, "I", 31),
                               (0x598, "I", 16), (0x59c, "I", 16), (0x5bc, "I", 0),
                               (0x5bc, "I", 0xfffffff0), (0x5dc, "I", 16), (0x5d6, "H", 3),
                               (0x694, "H", 3), (0x584, "I", libc)]:
        broken = data.copy()
        struct.pack_into("<"+fmt, broken, offset, value)
        fields, body = query(broken)
        assert "extent ends at fall-through" in fields["scope"] and not fields["lines"], (offset, fields, body)


def check_packed_relocations(query):
    def packed(*words, indirect=False, va=0x3180, size=None, stride=8):
        data = invoice(indirect=indirect)
        struct.pack_into("<QQ", data, 64+4*56+32, 256, 256)
        struct.pack_into("<QQQQQQQQ", data, 0x4c0, 36, va, 35, 8*len(words) if size is None else size,
                         37, stride, 0, 0)
        struct.pack_into("<"+"Q"*len(words), data, 0x580, *words)
        return data

    # A direct RELR address, the low/high bits of a bitmap and two
    # consecutive bitmaps can all reach the same loader slot at 0x32e0.
    for data in (packed(0x32d8, 5), packed(0x30e8, 1 << 62 | 1, indirect=True),
                 packed(0x30e0, 1, 5), packed(0x32e8, 0x32d8)):
        fields, body = query(data)
        assert "partial:" not in fields["scope"] and "[noreturn]" in str(body), (fields, body)
    for data in (packed(0x32e0), packed(0x32de), packed(0x32d8, 3, indirect=True),
                 packed(0x30e8, 1 << 63 | 1), packed(0x30e0, 1, 3), packed(0x32da, 3),
                 packed(3), packed(0x32d8, 1 << 63 | 1), packed(0xfffffffffffffffe),
                 packed(0x32d8, size=7), packed(0x32d8, stride=4), packed(0x32d8, va=0x32fc)):
        fields, body = query(data)
        assert "extent ends at fall-through" in fields["scope"] and not fields["lines"], (fields, body)
    # The write may start more than seven bytes below the target.
    for address, info in [(0x32d8, 36), (0x32d0, (1 << 32) | 5)]:
        data = invoice(duplicate=True)
        struct.pack_into("<QQQ", data, 0x6d0, address, info, 0)
        fields, _ = query(data)
        assert "extent ends at fall-through" in fields["scope"], fields


def check_large_relocations(query):
    # The RELATIVE prefix of a large PIE needs no symbol lookups. Exercise
    # the direct PLT and indirect GOT paths without relying on section names.
    for indirect in (False, True):
        data = invoice(indirect=indirect)
        count = (1 << 20) if indirect else 64
        extra = 1 if indirect else 33
        begin = len(data)
        row_bytes = (count+extra)*24
        ph = 64+3*56
        offset, va = struct.unpack_from("<QQ", data, ph+8)
        table = va+begin-offset
        size = begin+row_bytes-offset
        struct.pack_into("<QQ", data, ph+32, size, size+count*8)
        if indirect:
            struct.pack_into("<QQQQ", data, 0x490, 7, table, 8, row_bytes)
        else:
            struct.pack_into("<QQQQQQQQ", data, 0x4c0, 7, table, 8, row_bytes, 9, 24, 0, 0)
            struct.pack_into("<QQ", data, 64+4*56+32, 256, 256)
        data.extend(bytes(row_bytes))
        for i in range(count):
            struct.pack_into("<QQQ", data, begin+i*24, va+size+i*8, 8, 0x1020)
        for i in range(extra):
            slot = 0x32e0 if indirect else 0x3300+i*8
            struct.pack_into("<QQQ", data, begin+(count+i)*24, slot, (2 << 32) | 6, 0)
        fields, body = query(data)
        assert "partial:" not in fields["scope"] and "partial:" not in body["scope"], (fields, body)
        assert fields["lines"] == [{"rva": 0x1008, "text": "arg1+0x18 read32"}], fields
        assert "abort" in str(body) and "[noreturn]" in str(body), body
        # An overlapping relocation in the prefix must invalidate the
        # binding, including when the call uses a separate DT_JMPREL table.
        struct.pack_into("<Q", data, begin, 0x32e1 if indirect else 0x32de)
        fields, body = query(data)
        assert "extent ends at fall-through" in fields["scope"] and not fields["lines"], fields
        assert "[noreturn]" not in str(body), body
        if indirect:
            # Import work remains bounded. An unread last entry could
            # alias the first binding, so don't publish that prefix.
            row = struct.pack("<QQQ", 0x32e0, (2 << 32) | 6, 0)
            data[begin:begin+24] = row
            data[begin+24:] = struct.pack("<QQQ", 0, (2 << 32) | 6, 0)*count
            fields, body = query(data)
            assert not fields["lines"] and "abort" not in str(body), (fields, body)


def check(exe, root):
    path = root / "invoice.so"
    env = dict(os.environ, DFA_CACHE=str(root / "cache"))

    def query(data, commands=b"fields 1000\nexplain 1000 80\n"):
        path.write_bytes(data)
        result = subprocess.check_output([exe, path, "--session-compact", "--gpu=off"],
                                         input=commands, env=env, timeout=20)
        return list(map(json.loads, result.splitlines()))

    resume = dict(name="_Unwind_Resume", soname="libgcc_s.so.1", version="GCC_3.0")
    throwing = dict(name="__cxa_throw", soname="libstdc++.so.6", version="CXXABI_1.3")
    length = dict(throwing, name="_ZSt20__throw_length_errorPKc", version="GLIBCXX_3.4")
    bounds = dict(throwing, name="_ZSt24__throw_out_of_range_fmtPKcz", version="GLIBCXX_3.4.20")
    positive = [{}, dict(plain=True), dict(name="exit"), dict(name="_exit"), dict(name="__assert_fail"),
                dict(name="__stack_chk_fail", version="GLIBC_2.4"), dict(name="quick_exit", version="GLIBC_2.24"),
                dict(indirect=True), resume, dict(resume, indirect=True), throwing, dict(throwing, name="__cxa_rethrow")]
    negative = [dict(name="invoice_stop"), dict(version="GLIBC_2.4"), dict(soname="invoice.so"), dict(info=0x22),
                dict(info=0x1a), dict(info=0x10), dict(defined=True), dict(binding=0x1040), dict(visibility=2),
                dict(visibility=3), dict(flags=2), dict(version_id=1), dict(version_id=0x8002), dict(register=True),
                dict(extra=True), dict(missing=True), dict(duplicate=True), dict(kind=37), dict(kind=6),
                dict(indirect=True, kind=7), dict(resume, missing=True), dict(resume, soname="libc.so.6"),
                dict(resume, version="GCC_3.3"), dict(resume, name="_Unwind_Resume_or_Rethrow"),
                dict(throwing, name="__cxa_begin_catch"), dict(throwing, version="CXXABI_1.3.9"),
                dict(throwing, soname="libgcc_s.so.1"), dict(throwing, flags=2), dict(throwing, duplicate=True)]
    positive += [length, bounds, dict(bounds, indirect=True),
                 dict(length, name="_ZSt20__throw_system_errori", version="GLIBCXX_3.4.11"),
                 dict(length, name="_ZSt25__throw_bad_function_callv", version="GLIBCXX_3.4.14"),
                 dict(length, name="_ZSt19__throw_regex_errorNSt15regex_constants10error_typeE", version="GLIBCXX_3.4.15"),
                 dict(length, name="_ZSt19__throw_ios_failurePKci", version="GLIBCXX_3.4.26"),
                 dict(length, name="_ZSt28__throw_bad_array_new_lengthv", version="GLIBCXX_3.4.29")]
    negative += [dict(bounds, version="GLIBCXX_3.4"), dict(length, soname="other.so"),
                 dict(length, name="_ZSt20__throw_length_errorPKci"), dict(bounds, info=0x22)]
    for options in positive:
        fields, body = query(invoice(**options))
        assert "partial:" not in fields["scope"] and "partial:" not in body["scope"], (options, fields, body)
        assert fields["lines"] == [{"rva": 0x1008, "text": "arg1+0x18 read32"}], (options, fields)
    for options in negative:
        fields, body = query(invoice(**options))
        assert "extent ends at fall-through" in fields["scope"] and not fields["lines"], (options, fields, body)
    # Ambiguous relocations, invalid version records and unsupported modes.
    for pos, fmt, value in [(0x6a8, "I", 1), (0x69c, "I", 1), (0x69e, "H", 1), (0x6c8, "Q", 8),
                            (0x6d0, "Q", 0x32e1), (0x6d0, "Q", 0x32dc), (0x4c0, "Q", 36),
                            (64+3*56+4, "I", 4), (0x6b0, "I", 1)]:
        data = invoice(duplicate=pos == 0x6d0, extra=pos == 0x4c0)
        struct.pack_into("<"+fmt, data, pos, value)
        fields, _ = query(data)
        assert "extent ends at fall-through" in fields["scope"], (hex(pos), fields)
    data = invoice(**resume, extra=True)
    struct.pack_into("<QQ", data, 0x4c0, 1, data.index(b"libgcc_s.so.1")-0x600)
    fields, _ = query(data)
    assert "extent ends at fall-through" in fields["scope"], fields
    check_wrappers(query)
    check_call_groups(query)
    check_closed_frames(query)
    check_closed_joins(query)
    check_same_frame_import_joins(query)
    check_exit_dispatch(query)
    check_detached_joins(query)
    check_version_lists(query)
    check_imported_tails(query)
    check_marked_plt(query)
    check_packed_relocations(query)
    check_large_relocations(query)
    # A local jump on its own cannot certify a wrapper.
    data = invoice()
    data[0x240:0x242] = bytes.fromhex("eb 0e")
    struct.pack_into("<i", data, 0x212, 0x1040-0x1016)
    fields, _ = query(data)
    assert "extent ends at fall-through" in fields["scope"], fields
    # A real continuation always wins.
    for options in ({}, dict(indirect=True), resume, dict(throwing, indirect=True), bounds):
        _, body = query(invoice(**options, trailer=bytes.fromhex("b8 2a000000 c3")))
        assert "42" in str(body) or "0x2a" in str(body), body


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(sys.argv[1]).resolve(), Path(tmp))
    print("[PASS] Versioned ELF terminal calls and fall-through scope")
