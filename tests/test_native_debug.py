"""Static source-name recovery from small, generated DWARF 4 and 5 fixtures."""
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

from test_native_elf import image as elf
from test_native_query import image as pe
from cli_views import view_args


def u32(n):
    return struct.pack("<I", n)


def metadata(va, indexed=False, issue=None, coverage=None, unnamed=None):
    # All abbreviation codes, forms and attributes below fit in one ULEB byte.
    # DWARF 4 uses inline strings and addresses. DWARF 5 exercises Clang's
    # indexed spellings plus GCC's implicit_const for the pointer size.
    abbrev = bytearray()
    strings, offsets = bytearray(), bytearray()
    spelling = 0x25 if indexed else 8

    def name(s):
        data = s.encode("ascii") + b"\0"
        if not indexed:
            return data
        index = len(offsets) // 4
        offsets.extend(u32(len(strings)))
        strings.extend(data)
        return bytes([index])

    def code(num, tag, children, *attrs):
        abbrev.extend((num, tag, children, *attrs, 0, 0))

    root = [0x72, 0x17, 0x73, 0x17] if indexed else []
    attrs = bytearray()
    ranges = {}
    if coverage == "pc":
        root += [0x11, 1, 0x12, 6]
        attrs += struct.pack("<QI", va, 9)
    elif coverage == "legacy":
        root += [0x11, 1, 0x55, 23]
        attrs += struct.pack("<QI", va, 0)
        ranges[".debug_ranges"] = struct.pack("<QQQQ", 0, 9, 0, 0)
    elif coverage == "index":
        root += [0x74, 23, 0x55, 35]
        attrs += u32(12) + b"\0"
        # DW_RLE_startx_length referring to the first .debug_addr entry.
        ranges[".debug_rnglists"] = struct.pack("<IHBBII", 16, 5, 8, 0, 1, 4) + bytes([3, 0, 9, 0])
    elif coverage == "offset":
        root += [0x55, 23]
        attrs += u32(12)
        ranges[".debug_rnglists"] = struct.pack("<IHBBIBQBB", 19, 5, 8, 0, 0, 7, va, 9, 0)
    code(1, 0x11, 1, *root)
    code(2, 0x24, 0, 0x0b, 11, 0x3e, 11)                  # base type
    code(3, 0x13, 1, 3, spelling, 0x0b, 11, 0x36, 11)      # C++ pass-by-value record
    code(4, 0x0d, 0, 3, spelling, 0x49, 19, 0x38, 11)      # member
    code(5, 0x0f, 0, 0x49, 19, *([0x0b, 33, 8] if indexed else []))
    code(6, 0x2e, 1, 3, spelling, 0x49, 19, 0x11, 27 if indexed else 1, 0x12, 6, 0x36, 11)
    code(7, 5, 0, 3, spelling, 0x49, 19)                    # parameter
    code(8, 0x0d, 0, 3, spelling, 0x49, 19, 0x0d, 11, 0x6b, 11)
    code(9, 0x18, 0)                                         # variadic
    code(10, 0x13, 0, 3, spelling, 0x3c, 25)                # forward declaration
    code(11, 0x0f, 0)                                       # void pointer
    code(12, 0x15, 0, 0x49, 19)                             # subroutine type
    code(13, 0x17, 1, 3, spelling, 0x0b, 11)                # union
    enumeration = issue and issue.startswith("enum_")
    if enumeration:
        underlying = [] if issue == "enum_missing" else [0x49, 19]
        encoding = [] if issue == "enum_clang" else [0x3e, 11]
        code(14, 4, 0, 3, spelling, 0x0b, 11, *underlying, *encoding, 0x3c, 12)
        code(15, 0x16, 0, 0x49, 19)
    if unnamed:
        code(16, 5, 0, 0x49, 19, 2, 24)                 # unnamed, with location
        code(17, 0x34, 0, 3, spelling)                   # local
        code(18, 0x0b, 1)                                # lexical block
        code(19, 0x10, 0, 0x49, 19)                      # reference
        code(20, 5, 0, 0x49, 19)                         # no location
    abbrev.append(0)

    info = bytearray(4)
    if indexed:
        info += struct.pack("<HBBIBII", 5, 1, 8, 0, 1, 8, 8)
    else:
        info += struct.pack("<HIBB", 4, 0, 8, 1)
    info += attrs
    scalar = len(info)
    widths = {"bool": 1, "width": 4, "union_pair": 8}
    enc = {"bool": 2, "enum_signed": 5, "enum_float": 4}.get(issue, 7)
    info += bytes([2, widths.get(issue, 2), enc])
    if enumeration:
        alias = len(info)
        info += b"\x0f" + u32(scalar)
        scalar = len(info)
        info += b"\x0e" + name("TaxCode") + bytes([4 if issue == "enum_size" else 2])
        if underlying:
            info += u32(alias)
        if encoding:
            info += bytes([5 if issue in ("enum_signed", "enum_disagree") else 7])
        info += bytes([issue == "enum_forward"])
    field_type = scalar
    if issue == "union_pair":
        pair_type = len(info)
        info += b"\x03" + name("Pair") + bytes([16, 5])
        info += b"\x04" + name("first") + u32(scalar) + b"\0"
        info += b"\x04" + name("second") + u32(scalar) + b"\x08\0"
    if issue and issue.startswith("union"):
        field_type = len(info)
        storage = {"union_pair": 16, "union_width": 4}.get(issue, 2)
        info += b"\x0d" + name("Payload") + bytes([storage])
        info += b"\x04" + name("value") + u32(scalar) + b"\0"
        if issue == "union_pair":
            info += b"\x04" + name("parts") + u32(pair_type) + b"\0"
        else:
            candidate = {"union_long": "a"*32, "union_invalid": "x|y",
                         "union_duplicate": "value"}.get(issue, "amount")
            info += b"\x04" + name(candidate) + u32(scalar) + bytes([issue == "union_offset"])
            if issue == "union_many":
                info += b"\x04" + name("other") + u32(scalar) + b"\0"
        info += b"\0"
    unit = len(info)
    info += b"\x03" + name("Unit") + bytes([24 if issue == "union_pair" else 12, 5])
    # No whole-byte load should ever be rendered as an individual flag.
    info += b"\x08" + name("flag") + u32(scalar) + bytes([1, 48 if issue == "bit" else 0])
    info += b"\x04" + name("tax") + u32(field_type) + bytes([8 if issue == "union_pair" else 6])
    if issue == "overlap":
        info += b"\x04" + name("fee") + u32(scalar) + b"\x06"
    if issue == "union_repeat":
        info += b"\x04" + name("fee") + u32(field_type) + b"\x08"
    info += b"\0"
    unit_ptr = len(info)
    info += b"\x05" + u32(field_type if issue == "union_pointer" else unit)
    if issue in ("shadow", "arg_collision", "layouts"):
        other = len(info)
        info += b"\x03" + name("Unit") + b"\x0c\x05"
        info += b"\x04" + name("discountDue" if issue == "layouts" else "discount") + u32(scalar) + b"\x06\0"
        other_ptr = len(info)
        info += b"\x05" + u32(other)
    order = len(info)
    if issue == "opaque":
        info += b"\x0a" + name("Order")
    else:
        info += b"\x03" + name("Order") + b"\x18\x05"
        inline = issue in ("inline", "union_repeat")
        info += b"\x04" + name("line") + u32(unit if inline else unit_ptr) + b"\x08"
        if issue in ("shadow", "layouts"):
            info += b"\x04" + name("another") + u32(other_ptr) + b"\x10"
        info += b"\0"
    order_ptr = len(info)
    info += bytes([19 if unnamed == "reference" else 5]) + u32(order + (issue == "bad_ref"))
    fp = {"fp32": 4, "fp64": 8, "fp80": 10}.get(issue)
    extra_params = issue in ("inline", "double", "too_deep", "callback", "arg_collision") or fp is not None
    if issue == "arg_collision":
        source, state = unit_ptr, other_ptr
    elif extra_params:
        char = len(info)
        info += bytes([2, 1, 6])
        source = char if issue == "inline" else order_ptr
        if issue == "callback":
            source = len(info)
            info += b"\x0c" + u32(scalar)
        if fp:
            source = len(info)
            info += bytes([2, fp, 4])
        for _ in range(8 if issue == "too_deep" else 1):
            ref, source = source, len(info)
            info += b"\x05" + u32(ref)
        state = len(info)
        info += b"\x0b"
    address = bytes([1 if issue == "addr_index" else 0]) if indexed else struct.pack("<Q", va)
    function = b"\x06" + name("add_tax") + u32(scalar) + address + u32(10 if issue == "range" else 9)
    function += bytes([3 if issue == "calling" else 1])
    if unnamed:
        win = va > 0xffffffff
        registers = (0x52, 0x51) if win else (0x55, 0x54)
        if unnamed == "integer":
            function += b"\x07" + name("order") + u32(order_ptr)
        if unnamed == "stack":
            for i in range(4 if win else 6):
                function += b"\x07" + name(f"slot{i}") + u32(scalar)
        if unnamed == "missing":
            function += b"\x14" + u32(order_ptr)
        elif unnamed == "empty":
            function += b"\x07" + name("") + u32(order_ptr)
        else:
            function += b"\x10" + u32(scalar if unnamed == "integer" else order_ptr)
            function += bytes([1, registers[unnamed in ("integer", "register")]])
        if unnamed == "parameter":
            function += b"\x07" + name("arg1") + u32(order_ptr)
        if unnamed == "local":
            function += b"\x12\x11" + name("arg1") + b"\0"
    else:
        function += b"\x07" + name("order" if issue != "name" else "bad name") + u32(order_ptr)
    if extra_params:
        function += b"\x07" + name("source") + u32(source) + b"\x07" + name("state") + u32(state)
    if issue == "layouts":
        def sibling(label, delta):
            return function.replace(b"add_tax\0", name(label)).replace(address, struct.pack("<Q", va+delta))

        first = b"\x07" + name("item") + u32(unit_ptr)
        second = b"\x07" + name("part") + u32(other_ptr)
        function = b"\0".join((function+first, sibling("refund", 16)+second,
                               sibling("discount", 32)+first+second))
    function += b"\x09\0" if issue == "variadic" else b"\0"
    info += function * (2 if issue == "duplicate" else 1) + b"\0"
    info[:4] = u32(len(info) if issue == "length" else len(info) - 4)
    sections = {".debug_info": info, ".debug_abbrev": abbrev, **ranges}
    if indexed:
        sections.update({
            ".debug_str": strings,
            ".debug_str_offsets": struct.pack("<IHH", len(offsets)+4, 5, 0) + offsets,
            ".debug_addr": struct.pack("<IHBBQ", 12, 5, 8, 0, va),
        })
    return sections


def large_units(va, coverage, conflict=False):
    sections = metadata(va, indexed=coverage in ("index", "offset"), coverage=coverage)
    # No .debug_aranges. The first unit has a large constant and belongs to
    # a different function. Only its header and root are needed for lookup.
    abbrev = sections[".debug_abbrev"]
    other = bytearray(4)
    other += struct.pack("<HIBBQI", 4, len(abbrev), 8, 1, va if conflict else va+16, 6)
    abbrev += bytes([1, 0x11, 1, 0x11, 1, 0x12, 6, 0, 0, 2, 0x34, 0, 0x1c, 4, 0, 0, 0])
    other += b"\x02" + u32(4 << 20) + bytes(4 << 20) + b"\0"
    other[:4] = u32(len(other)-4)
    sections[".debug_info"] = other + sections[".debug_info"]
    return sections


def with_elf(sections):
    data = elf()
    data[0x220:0x229] = bytes.fromhex("48 8b 47 08 0f b7 40 06 c3")
    for size in (0x440, 0x540):
        struct.pack_into("<Q", data, size, 9)
    # Keep the original section and symbol indices, including .strtab.
    table = data[0x700:0x880]
    strings = data[0x600:0x700]
    for name, content in sections.items():
        table += struct.pack("<IIQQQQIIQQ", len(strings), 1, 0, 0, len(data), len(content), 0, 0, 1, 0)
        strings += name.encode() + b"\0"
        data += content
    struct.pack_into("<QQ", table, 5*64+24, len(data), len(strings))
    data += strings
    data += bytes(-len(data) % 8)
    struct.pack_into("<Q", data, 40, len(data))
    struct.pack_into("<H", data, 60, len(table)//64)
    return data + table


def with_pe(sections):
    data = pe()
    data[0x220:0x229] = bytes.fromhex("48 8b 41 08 0f b7 40 06 c3")
    data[0x200:0x200] = bytes(512)  # room for debug section headers
    struct.pack_into("<H", data, 0x86, 2+len(sections))
    struct.pack_into("<II", data, 0x98+56, (3+len(sections))*4096, 0x400)
    for i in range(2):
        struct.pack_into("<I", data, 0x98+240+40*i+20, 0x400+512*i)
    names = bytearray(4)
    for i, (name, content) in enumerate(sections.items(), 2):
        # MinGW PE stores /decimal references into the COFF string table.
        header = 0x98 + 240 + 40*i
        struct.pack_into("<8sIIII", data, header, f"/{len(names)}".encode(),
                         len(content), (i+1)*4096, 512, len(data))
        struct.pack_into("<I", data, header+36, 0x42000040)
        names += name.encode() + b"\0"
        data += content + bytes(512-len(content))
    names[:4] = u32(len(names))
    struct.pack_into("<I", data, 0x8c, len(data))
    return data + names


def packed_win64(issue=None):
    # One exported MinGW-style C++ function with a complete two-lane result.
    body = bytes.fromhex({
        "packed": "f3 0f 7e 05 d80f0000 0f 58 c0 66 48 0f 7e c0 c3",
        "narrow": "8b 05 da0f0000 c3",
        "xmm": "f3 0f 7e 05 d80f0000 c3",
        "unknown": "66 48 0f 7e c0 c3",
        "store": "48 89 11 48 8b 05 d60f0000 c3",
        "sret": "48 89 11 48 89 c8 c3",
        "early": "74 07 48 8b 05 d70f0000 c3",
        "far": "48 8b 05 d90f0000 cb",
        "pointer": "48 8b 01 c3",
        "shifted": "48 8b 01 c3",
        "implicit": "48 8b 01 c3",
    }.get(issue, "48 8b 05 d90f0000 c3"))
    abbrev = bytes([
        1, 0x11, 1, 0, 0,
        2, 0x24, 0, 0x0b, 11, 0x3e, 11, 0, 0,
        3, 0x13, 1, 3, 8, 0x0b, 11, 0x36, 11, 0, 0,
        4, 0x0d, 0, 3, 8, 0x49, 19, 0x38, 11, 0, 0,
        5, 0x2e, 1, 3, 8, 0x49, 19, 0x11, 1, 0x12, 6, 0x6e, 8, 0, 0,
        6, 0x2e, 0, 3, 8, 0, 0,
        7, 0x0f, 0, 0x49, 19, 0, 0,
        8, 5, 0, 3, 8, 0x49, 19, 2, 24, 0, 0,
        9, 0x16, 0, 3, 8, 0x49, 19, 0, 0, 0])
    info = bytearray(4) + struct.pack("<HBBI", 5, 1, 8, 0) + b"\x01"
    scalar = len(info)
    info += bytes([2, 4, 7 if issue == "unsigned" else 4])
    if issue == "unsigned":
        alias = len(info)
        info += b"\x09uint32_t\0" + u32(scalar)
        scalar = alias
    pair = len(info)
    info += b"\x03Point\0\x08" + bytes([4 if issue == "indirect" else 5])
    info += b"\x04x\0" + u32(scalar) + b"\0"
    info += b"\x04y\0" + u32(scalar) + bytes([0 if issue == "overlap" else 4])
    if issue == "destructor":
        info += b"\x06~Point\0"
    info += b"\0"
    ptr = len(info)
    info += b"\x07" + u32(pair)
    pointer = issue in ("pointer", "shifted")
    raw = b"_Z5clickP5Point\0" if pointer else b"_Z5clickv\0"
    info += b"\x05click\0" + u32(pair) + struct.pack("<QI", 0x140001020, len(body)) + raw
    if pointer:
        info += b"\x08src\0" + u32(ptr) + bytes([1, 0x51 if issue == "shifted" else 0x52])
    info += b"\0\0"
    info[:4] = u32(len(info)-4)
    return exported_pe(info, abbrev, body, raw if issue != "link" else b"_Z5wrongv\0", issue)


def exported_pe(info, abbrev, body, raw, issue=None, frames=None, locations=None):
    sections = {".debug_info": info, ".debug_abbrev": abbrev}
    if frames:
        sections[".debug_frame"] = frames
    if locations:
        sections[".debug_loclists"] = locations
    data = with_pe(sections)
    data[0x420:0x420+len(body)] = body
    struct.pack_into("<II", data, 0x98+112, 0x2020, 0x90)
    struct.pack_into("<7I", data, 0x62c, 0x20a0, 1, 1, 1, 0x2050, 0x2054, 0x2058)
    struct.pack_into("<IIH", data, 0x650, 0x1020, 0x2060, 0)
    data[0x660:0x660+len(raw)] = raw
    data[0x6a0:0x6a9] = b"view.dll\0"
    if issue != "missing":
        struct.pack_into("<II", data, 0x98+136, 0x20c0, 12)
        struct.pack_into("<III", data, 0x6c0, 0x1020, 0x1020+len(body)+(issue=="extent"), 0x20e0)
        data[0x6e0] = 1
    return data


def returned_record(body="8b 40 04 85 c0 74 02 ff c0", issue=None):
    # invoice(Order *bill) calls Line *add_tax(Order *order). The member
    # read from the result and the forwarded Order access have distinct PCs.
    caller = bytes.fromhex("48 83 ec 08 e8 17000000 " + body + " 48 83 c4 08 c3")
    callee = bytes.fromhex("48 8b 46 08 c3" if issue == "abi" else "48 8b 47 08 c3")
    abbrev = bytes([
        1, 0x11, 1, 0, 0,
        2, 0x24, 0, 0x0b, 11, 0x3e, 11, 0, 0,
        3, 0x13, 1, 3, 8, 0x0b, 11, 0, 0,
        4, 0x0d, 0, 3, 8, 0x49, 19, 0x38, 11, 0, 0,
        5, 0x0f, 0, 0x49, 19, 0, 0,
        6, 0x2e, 1, 3, 8, 0x49, 19, 0x11, 1, 0x12, 6, 0, 0,
        7, 5, 0, 3, 8, 0x49, 19, 0, 0,
        8, 0x34, 0, 3, 8, 0x49, 19, 2, 24, 0, 0, 0,
    ])
    info = bytearray(struct.pack("<IHIBB", 0, 4, 0, 8, 1))
    scalar = len(info)
    info += b"\x02\x04\x07"
    line = len(info)
    info += b"\x03Line\0\x08\x04fee\0" + u32(scalar) + b"\x04\0"
    result = len(info)
    info += b"\x05" + u32(line)
    order = len(info)
    info += b"\x03Order\0\x10\x04line\0" + u32(result) + b"\x08\0"
    arg = len(info)
    info += b"\x05" + u32(order)
    info += b"\x06invoice\0" + u32(scalar) + struct.pack("<QI", 0x401000, len(caller))
    info += b"\x07bill\0" + u32(arg)
    if issue == "local":
        info += b"\x08chosen\0" + u32(result) + b"\x01\x50"
    info += b"\0\x06" + (b"add_fee\0" if issue == "name" else b"add_tax\0")
    info += u32(scalar if issue == "scalar" else result) + struct.pack("<QI", 0x401020, len(callee))
    info += b"\x07order\0" + u32(arg) + b"\0\0"
    info[:4] = u32(len(info)-4)
    data = with_elf({".debug_info": info, ".debug_abbrev": abbrev})
    data[0x200:0x200+len(caller)] = caller
    data[0x220:0x220+len(callee)] = callee
    for at in (0x400, 0x500):
        struct.pack_into("<Q", data, at+40, len(caller))
        struct.pack_into("<Q", data, at+64, len(callee))
    data[0x230:0x236] = bytes.fromhex("48 8b 07 c3 90 90")  # refund reads a different slot
    return data


def linked_call(issue=None, hint=None):
    # Two calls to billing::add_tax(unsigned). Only the declaration
    # behind an abstract origin carries the linkage name.
    raw = b"_ZN7billing7add_taxEjf" if hint else b"_ZN7billing7add_taxEj"
    if issue in ("long", "long_other"):
        raw = b"_ZN90" + b"L"*90 + b"7add_taxEj"
    elif issue == "oversize":
        raw = b"_ZN250" + b"L"*250 + b"7add_taxEj"
    elif issue == "clone":
        raw += b".constprop.0"
    elif issue in ("plain", "plain_other"):
        raw = b"add_tax" if issue == "plain" else b"add_fee"
    link = raw if issue not in ("other", "long_other") else raw[:-1] + b"i"
    indexed = issue in ("indexed", "conflict")
    abbrev = bytearray()

    def code(number, tag, children, *attrs):
        abbrev.extend((number, tag, children, *attrs, 0, 0))

    code(1, 0x11, 1, *([0x72, 23] if indexed else []))
    code(2, 0x24, 0, 0x0b, 11, 0x3e, 11)
    code(3, 5, 0, 3, 8, 0x49, 19)
    code(4, 0x2e, 0, 3, 8, 0x49, 19, 0x11, 1, 0x12, 6)
    attribute = [0x87, 0x40] if issue == "mips" else [0x6e]
    spelling = [] if issue in ("missing", "plain", "plain_other") else attribute + [37 if indexed else 8]
    result_type = [] if hint == "void" else [0x49, 19]
    code(5, 0x2e, 1, 3, 8, *result_type, 0x3c, 25, *spelling)
    code(6, 0x2e, 0, 0x47, 19, *([0x6e, 8] if issue == "conflict" else []))
    code(7, 0x2e, 0, 0x31, 19, 0x11, 1, 0x12, 6)
    code(8, 0x2f, 0, 0x49, 19)
    code(9, 0x2e, 1, 3, 8, 0x49, 19, 0x11, 1, 0x12, 6, 0x6e, 8)
    code(10, 0x13, 0, 3, 8, 0x0b, 11)
    code(11, 5, 0, 3, 8, 0x49, 19, 2, 24)
    abbrev.append(0)
    info = bytearray(4)
    info += struct.pack("<HBBIBI", 5, 1, 8, 0, 1, 8) if indexed else struct.pack("<HIBB", 4, 0, 8, 1)
    scalar = len(info)
    info += b"\x02\x04\x07"
    info += b"\x04invoice\0" + u32(scalar) + struct.pack("<QI", 0x401000, 21)
    result = scalar
    if hint:
        # A second floating argument prevents a full integer prototype.
        floating = len(info)
        info += b"\x02\x04\x04"
        if hint == "f32":
            result = floating
        elif hint == "record":
            result = len(info)
            info += b"\x0aPrice\0\x08"
        elif hint == "invalid":
            result = 0xffffff
    declaration = len(info)
    info += b"\x05add_tax\0" + (u32(result) if result_type else b"")
    if spelling:
        info += b"\0" if indexed else link + b"\0"
    info += b"\x03amount\0" + u32(scalar)
    if hint:
        info += b"\x03factor\0" + u32(floating)
    if issue == "template":
        info += b"\x08" + u32(scalar)
    info += b"\0"
    abstract = len(info)
    info += b"\x06" + u32(declaration)
    if issue == "conflict":
        info += raw[:-1] + b"i\0"
    if issue == "positions":
        info += b"\x09add_tax\0" + u32(result) + struct.pack("<QI", 0x401020, 4) + link + b"\0"
        info += b"\x0bamount\0" + u32(scalar) + b"\x01\x55"
        info += b"\x0bfactor\0" + u32(floating) + b"\x01\x61\0"
    else:
        info += b"\x07" + u32(abstract) + struct.pack("<QI", 0x401020, 4)
    other = b"_ZN7billing7add_taxEi\0" if issue == "overload" else b""
    if other:
        signed = len(info)
        info += b"\x02\x04\x05"
        info += b"\x09add_tax\0" + u32(scalar) + struct.pack("<QI", 0x401030, 4) + other
        info += b"\x03amount\0" + u32(signed) + b"\0"
    info += b"\0"
    info[:4] = u32(len(info)-4)
    sections = {".debug_info": info, ".debug_abbrev": abbrev}
    if indexed:
        sections.update({".debug_str": link+b"\0", ".debug_str_offsets": struct.pack("<IHHI", 8, 5, 0, 0)})
    data = with_elf(sections)
    data[0x200:0x215] = bytes.fromhex("bf 19000000 e8 16000000 bf 07000000 e8 0c000000 c3")
    data[0x220:0x224] = bytes.fromhex("8d 47 07 c3")
    # Point both symbol tables at the same spelling unless testing aliases.
    table = struct.unpack_from("<Q", data, 40)[0]
    strings, size = struct.unpack_from("<QQ", data, table + 5*64 + 24)
    struct.pack_into("<QQ", data, table + 5*64 + 24, len(data), size+len(raw)+1+len(other))
    data += data[strings:strings+size] + raw + b"\0" + other
    if other:
        data[0x210] = 0x1c
        data[0x230:0x234] = bytes.fromhex("8d 47 05 c3")
        struct.pack_into("<I", data, 0x448, size+len(raw)+1)
        struct.pack_into("<Q", data, 0x458, 4)
    for at in (0x400, 0x500):
        struct.pack_into("<Q", data, at+40, 21)
        if issue != "alias" or at == 0x400:
            struct.pack_into("<I", data, at+48, size)
        struct.pack_into("<Q", data, at+64, 4)
    return data


def pointer_result(issue=None, win=False):
    # Cursor first(Cursor*) returns a complete one-pointer class by value.
    # Clang often marks DW_CC_pass_by_value. GCC may omit it.
    abbrev = bytearray()
    conv = issue != "gcc"

    def code(i, tag, children, *attrs):
        abbrev.extend((i, tag, children, *attrs, 0, 0))

    code(1, 0x11, 1)
    code(2, 0x13, 0, 3, 8, 0x0b, 11)
    code(3, 0x0f, 0, 0x49, 19)
    code(4, 2, 1, 3, 8, 0x0b, 11, *([0x36, 11] if conv else []))
    code(5, 0x0d, 0, 3, 8, 0x49, 19, 0x38, 11)
    code(6, 0x2e, 1, 3, 8, 0x49, 19, 0x11, 1, 0x12, 6, 0x6e, 8)
    code(7, 5, 0, 3, 8, 0x49, 19, 2, 24)
    code(8, 0x2e, 0, 0x4c, 11)
    code(9, 0x1c, 0, 0x49, 19, 0x38, 11)
    code(10, 0x2e, 0, 3, 8)
    abbrev.append(0)
    body = bytes.fromhex("8a 07 c3" if issue == "partial" else "48 8b 07 c3")
    if win:
        body = bytes.fromhex({
            "guard": "48 8b 01 48 85 c0 74 03 48 8b 00 c3",
            "defined": "31 c0 48 8b 11 48 85 d2 74 03 48 8b 02 c3",
            "hidden": "48 89 d0 c3",
            "branch": "48 8b 01 48 85 c0 74 03 48 8b 02 c3",
            "narrow": "66 31 d2 48 89 d0 c3",
            "call": "e8 0b 00 00 00 c3",
            "jump": "eb 10 c3",
        }.get(issue, "48 8b 01 c3"))
    info = bytearray(struct.pack("<IHBBIB", 0, 5, 1, 8, 0, 1))
    node = len(info)
    info += b"\x02Cursor\0\x08" if issue == "ambiguous" else b"\x02Node\0\x08"
    pointer = len(info)
    info += b"\x03" + u32(node)
    cursor = len(info)
    info += b"\x04Cursor\0" + bytes([16 if issue == "padding" else 8])
    if conv:
        info.append(4 if issue == "indirect" else 5)
    info += b"\x05item\0" + u32(pointer) + bytes([issue == "offset"])
    if issue == "multiple":
        info += b"\x05other\0" + u32(pointer) + b"\0"
    if issue == "virtual":
        info += b"\x08\x01"
    if issue == "base":
        info += b"\x09" + u32(node) + b"\0"
    if issue == "destructor":
        info += b"\x0a~Cursor\0"
    info += b"\0"
    argument = len(info)
    info += b"\x03" + u32(node if issue == "ambiguous" else cursor)
    raw = b"_Z5firstP6Cursor\0"
    va = 0x140001020 if win else 0x401020
    info += b"\x06first\0" + u32(cursor) + struct.pack("<QI", va, len(body)) + raw
    if issue != "no_input":
        first, second = (0x52, 0x51) if win else (0x55, 0x54)
        info += b"\x07list\0" + u32(argument) + bytes([1, second if issue == "sret" else first])
    info += b"\0\0"
    info[:4] = u32(len(info)-4)
    if issue == "identity":
        raw = b"_Z5otherP6Cursor\0"
    if win:
        cie = bytes.fromhex("14 00 00 00 ff ff ff ff 01 00 01 78 20 0c 07 08 a0 01 00 00 00 00 00 00")
        fde = struct.pack("<IIQQ", 20, 0, va, len(body))
        return exported_pe(info, abbrev, body, raw, frames=None if issue == "frame" else cie+fde)
    data = with_elf({".debug_info": info, ".debug_abbrev": abbrev})
    data[0x220:0x220+len(body)] = body
    return named_function(data, raw, len(body))


def named_function(data, raw, length):
    table = struct.unpack_from("<Q", data, 40)[0]
    strings, size = struct.unpack_from("<QQ", data, table + 5*64 + 24)
    struct.pack_into("<QQ", data, table + 5*64 + 24, len(data), size+len(raw))
    data += data[strings:strings+size] + raw
    for at in (0x400, 0x500):
        struct.pack_into("<I", data, at+48, size)
        struct.pack_into("<Q", data, at+64, length)
    return data


def hidden_result(issue=None, win=False):
    # Source inputs start one slot after the hidden result address.
    first, second, third = (0x52, 0x51, 0x58) if win else (0x55, 0x54, 0x51)
    where = 8 if win and issue == "short" else 16
    abbrev = bytearray()
    postfix = issue in ("postfix", "bad_postfix")

    def code(i, tag, children, *attrs):
        abbrev.extend((i, tag, children, *attrs, 0, 0))

    code(1, 0x11, 1)
    code(2, 0x24, 0, 0x0b, 11, 0x3e, 11)
    code(3, 0x13, 1, 3, 8, 0x0b, 11, 0x36, 11)
    code(4, 0x0d, 0, 3, 8, 0x49, 19, 0x38, 11)
    code(5, 0x0f, 0, 0x49, 19)
    code(6, 0x2e, 1, 3, 8, 0x49, 19, 0x11, 1, 0x12, 6, 0x6e, 8, *([0x64, 19] if postfix else []))
    code(7, 5, 0, 3, 8, 0x49, 19, 0x34, 12, 2, 24)
    code(8, 5, 0, 0x49, 19, 2, 24)
    code(9, 0x18, 0)
    code(10, 0x34, 0, 3, 8, 0x49, 19)
    code(11, 0x16, 0, 3, 8, 0x49, 19, *([0x0b, 11] if issue == "alias_size" else []))
    abbrev.append(0)
    info = bytearray(struct.pack("<IHBBIB", 0, 5, 1, 8, 0, 1))
    integer = len(info)
    info += b"\x02\x04\x05"
    double = len(info)
    info += b"\x02\x08\x04"
    record = len(info)
    info += b"\x03Totals\0" + bytes([16 if issue == "short" else 24, 6 if issue == "convention" else 5])
    info += b"\x04amount\0" + u32(integer) + b"\0"
    if issue != "padding":
        info += b"\x04tax\0" + u32(integer) + bytes([2 if issue == "overlap" else where])
    info += b"\0"
    pointer = len(info)
    info += b"\x05" + u32(record)
    name = b"operator++" if postfix else b"totals"
    if issue in ("alias", "alias_size"):
        alias = len(info)
        info += b"\x0bentry\0" + u32(record)
        if issue == "alias_size":
            info += b"\x04"
        record = alias
    raw = b"_ZN6TotalsppEi\0" if postfix else b"_Z6totalsP6Totalsi\0"
    if issue == "mixed":
        raw = b"_Z6totalsdP6Totalsi\0"
    body = bytes.fromhex("48 89 f8 8b 0e 89 0f 89 57 10 c3")
    if win:
        body = bytes.fromhex("48 89 c8 44 8b 0a 44 89 09 44 89 41") + bytes([where, 0xc3])
    va = 0x140001020 if win else 0x401020
    info += b"\x06" + name + b"\0" + u32(record) + struct.pack("<QI", va, len(body)) + raw
    if postfix:
        info += u32(len(info)+4)
    if issue in ("mixed", "no_integer"):
        info += b"\x07rate\0" + u32(double) + b"\0\x01\x61"
    if issue != "no_integer":
        arg = b"this" if postfix else b"sret" if issue == "conflict" else b"order"
        info += b"\x07" + arg + b"\0" + u32(pointer) + bytes([postfix, 1, first if issue == "first" else second])
        if postfix:
            info += b"\x08" + u32(pointer if issue == "bad_postfix" else integer)
        else:
            info += b"\x07units\0" + u32(integer) + b"\0"
        info += b"\0" if issue == "missing" else bytes([1, second if issue == "second" else third])
    if issue == "variadic":
        info += b"\x09"
    if issue == "local":
        info += b"\x0asret\0" + u32(pointer)
    info += b"\0\0"
    info[:4] = u32(len(info)-4)
    if issue == "identity":
        raw = b"_Z6otherxP6Totalsi\0"
    if win:
        return exported_pe(info, abbrev, body, raw)
    data = with_elf({".debug_info": info, ".debug_abbrev": abbrev})
    data[0x220:0x220+len(body)] = body
    return named_function(data, raw, len(body))


def lifetime_method(issue=None, win=False, destructor=False, template=None):
    # A concrete constructor or destructor and its declaration in Order.
    # The GCC destructor also has a phase parameter on the abstract DIE.
    abbrev = bytearray()

    def code(i, tag, children, *attrs):
        abbrev.extend((i, tag, children, *attrs, 0, 0))

    code(1, 0x11, 1)
    code(2, 0x24, 0, 0x0b, 11, 0x3e, 11)
    code(3, 0x13, 1, 3, 8, 0x0b, 11)
    code(4, 0x0d, 0, 3, 8, 0x49, 19, 0x38, 11)
    code(5, 0x0f, 0, 0x49, 19)
    code(6, 0x2e, 1, 3, 8, 0x3c, 25, *((0x6e, 8) if destructor else ()))
    code(7, 5, 0, 0x49, 19, 0x34, 12)
    code(8, 0x2e, 1, 0x31 if destructor else 0x47, 19, 0x64, 19, 0x11, 1, 0x12, 6, 0x6e, 8)
    code(9, 5, 0, 3, 8, 0x49, 19, 0x34, 12, 2, 24)
    code(10, 0x2e, 1, 0x47, 19, 0x64, 19)
    code(11, 5, 0, 3, 8, 0x49, 19, 0x34, 12)
    code(12, 5, 0, 0x31, 19, 2, 24)
    code(13, 0x30, 0, 0x49, 19, 0x1c, 11)
    code(14, 0x2f, 0, 0x49, 19)
    code(15, 0x13, 0, 3, 8, 0x0b, 11)
    code(16, 0x24, 0, 0x0b, 11, 0x3e, 11, 3, 8)
    abbrev.append(0)
    info = bytearray(struct.pack("<IHBBIB", 0, 5, 1, 8, 0, 1))
    integer = len(info)
    info += b"\x10\x04\x05int\0"
    line = len(info)
    info += b"\x0fLine\0\x04"
    pointer = len(info)
    info += b"\x05" + u32(pointer + 5)
    if template == "value":
        info += b"\x03Order<5>\0\x08\x0d" + u32(integer) + b"\x05"
        encoding = b"ILi6EE" if issue == "encoding" else b"ILi5EE"
    elif template == "type":
        info += b"\x03Order<Line>\0\x08\x0e" + u32(line)
        encoding = b"I4BillE" if issue == "encoding" else b"I4LineE"
    else:
        info += b"\x03Order\0\x08"
        encoding = b""
    info += b"\x04due\0" + u32(integer) + b"\x04"
    method = len(info)
    info += b"\x06~Order\0" if destructor else b"\x06Order\0"
    if destructor:
        info += b"_ZN5OtherD4Ev\0" if issue == "conflict" else b"_ZN5Order" + encoding + b"D4Ev\0"
    info += b"\x07" + u32(pointer) + b"\x01\x07" + u32(integer) + bytes([destructor, 0, 0])
    if destructor:
        abstract = len(info)
        info += b"\x0a" + u32(method) + u32(abstract + 9)
        info += b"\x0bthis\0" + u32(pointer) + b"\x01\x0b"
        info += b"extra\0" if issue == "phase" else b"__in_chrg\0"
        info += u32(integer) + b"\x01\0"
        body = bytes.fromhex("8b 41 04 c3" if win else "8b 47 04 c3")
        raw = b"_ZN5OrderD0Ev\0" if issue == "deleting" else b"_ZN5Order" + encoding + b"D2Ev\0"
    else:
        body = bytes.fromhex("89 51 04 48 89 c8 c3" if win else "89 77 04 48 89 f8 c3")
        raw = b"_ZN5OtherC2Ei\0" if issue == "owner" else b"_ZN5OrderC2Ei\0"
    info += b"\x08" + u32(abstract if destructor else method)
    info += u32(len(info)+16+len(raw)) + struct.pack("<QI", 0x140001020 if win else 0x401020, len(body)) + raw
    first, second = (0x52, 0x51) if win else (0x55, 0x54)
    if destructor:
        info += b"\x0c" + u32(abstract + 9)
    else:
        info += b"\x09this\0" + u32(pointer) + b"\x01"
    info += bytes([1, second if issue == "slot" else first])
    if not destructor:
        info += b"\x09units\0" + u32(integer) + bytes([0, 1, first if issue == "argument" else second])
    info += b"\0\0"
    info[:4] = u32(len(info)-4)
    if win:
        data = exported_pe(info, abbrev, body, raw, issue)
        other = raw.replace(b"2E", b"1E")
        if issue == "alias":
            other = other.replace(b"Ei", b"Ej").replace(b"Ev", b"Ei")
        # Two sorted names with the same entry.
        struct.pack_into("<I", data, 0x638, 2)
        struct.pack_into("<I", data, 0x644, 0x205c)
        struct.pack_into("<IIHH", data, 0x654, 0x2060, 0x2080, 0, 0)
        data[0x660:0x660+len(other)] = other
        data[0x680:0x680+len(raw)] = raw
        return data
    data = with_elf({".debug_info": info, ".debug_abbrev": abbrev})
    data[0x220:0x220+len(body)] = body
    return named_function(data, raw, len(body))


def template_method(issue=None, win=False):
    # A direct type or integer argument DIE corroborates the spelling.
    abbrev = bytearray()

    def code(i, tag, children, *attrs):
        abbrev.extend((i, tag, children, *attrs, 0, 0))

    code(1, 0x11, 1)
    code(2, 0x24, 0, 0x0b, 11, 0x3e, 11)
    code(3, 0x13, 1, 3, 8, 0x0b, 11)
    code(4, 0x0d, 0, 3, 8, 0x49, 19, 0x38, 11)
    code(5, 0x0f, 0, 0x49, 19)
    code(6, 0x2e, 1, 3, 8, 0x49, 19, 0x11, 1, 0x12, 6, 0x6e, 8, 0x64, 19)
    code(7, 5, 0, 3, 8, 0x49, 19, 0x34, 12, 2, 24)
    code(8, 0x30, 0, 0x49, 19, 0x1c, 11)
    code(9, 0x2f, 0, 0x49, 19)
    code(10, 0x13, 0, 3, 8, 0x0b, 11)
    abbrev.append(0)
    info = bytearray(struct.pack("<IHBBIB", 0, 5, 1, 8, 0, 1))
    integer = len(info)
    info += bytes([2, 4, 5 if issue == "signed" else 7])
    item = len(info)
    info += b"\x0aOther\0\x04" if issue == "wrong_type" else b"\x0aItem\0\x04"
    record = len(info)
    typed = issue in ("type", "wrong_type")
    arg = b"Item" if typed else b"80U" if issue in ("unsigned", "signed") else b"80"
    info += b"\x03Ledger<" + arg + b">\0\x08"
    if typed:
        info += b"\x09" + u32(item)
    elif issue != "missing":
        info += b"\x08" + u32(integer) + bytes([81 if issue == "value" else 80])
    if issue == "extra":
        info += b"\x09" + u32(item)
    info += b"\x04due\0" + u32(integer) + b"\x04\0"
    pointer = len(info)
    info += b"\x05" + u32(record)
    raw = b"_ZN6LedgerI4ItemE5totalEj\0" if typed else b"_ZN6LedgerILj80EE5totalEj\0"
    info += b"\x06total\0" + u32(integer) + struct.pack("<QI", 0x140001020 if win else 0x401020, 6) + raw
    info += u32(len(info)+4)
    first, second = (0x52, 0x51) if win else (0x55, 0x54)
    info += b"\x07this\0" + u32(pointer) + bytes([1, 1, first])
    info += b"\x07units\0" + u32(integer) + bytes([0, 1, first if issue == "slot" else second])
    info += b"\0\0"
    info[:4] = u32(len(info)-4)
    if issue == "identity":
        raw = raw.replace(b"80", b"81")
    if win:
        return exported_pe(info, abbrev, bytes.fromhex("8b 41 04 01 d0 c3"), raw)
    data = with_elf({".debug_info": info, ".debug_abbrev": abbrev})
    data[0x220:0x226] = bytes.fromhex("8b 47 04 01 f0 c3")
    return named_function(data, raw, 6)


def indexed_frame(data, length, rules):
    # One indexed zR FDE with initial CFA=RSP+8.
    struct.pack_into("<H", data, 56, 4)
    struct.pack_into("<QQ", data, 64+2*56+32, 0xa0, 0xa0)
    struct.pack_into("<IIQQQQQQ", data, 64+3*56, 0x6474e550, 4, 0x320, 0x402020, 0x402020, 20, 20, 4)
    struct.pack_into("<IiIii", data, 0x320, 0x3b031b01, 28, 1, -0x1000, 0x38)
    data[0x340:0x358] = bytes.fromhex("14 00 00 00 00 00 00 00 01 7a 52 00 01 78 10 01 1b 0c 07 08 90 01 00 00")
    struct.pack_into("<IIiiB6sx", data, 0x358, 20, 28, 0x1020-0x2060, length, 0, rules)
    return data


def mixed_record(issue=None, win=False, sysv_body=None):
    # (double, Order*, float, unsigned) occupies XMM0, RDI, XMM1, RSI.
    # The integer return intentionally reads only the two GPR inputs.
    abbrev = bytearray()
    stacked = win and issue and issue.startswith("stack_")
    sysv_stack = not win and issue and issue.startswith("sysv_")

    def code(i, tag, children, *attrs):
        abbrev.extend((i, tag, children, *attrs, 0, 0))

    code(1, 0x11, 1)
    code(2, 0x24, 0, 0x0b, 11, 0x3e, 11)
    code(3, 0x13, 1, 3, 8, 0x0b, 11)
    code(4, 0x0d, 0, 3, 8, 0x49, 19, 0x38, 11)
    code(5, 0x10 if issue == "reference" else 0x0f, 0, 0x49, 19)
    code(6, 0x2e, 1, 3, 8, 0x49, 19, 0x11, 1, 0x12, 6, *([0x6e, 8] if win else []),
         *([0x40, 24] if stacked or sysv_stack else []))
    code(7, 5, 0, 3, 8, 0x49, 19, 2, 24)
    code(8, 0x18, 0)
    code(9, 5, 0, 3, 8, 0x49, 19, 2, 23)
    code(10, 0x10, 0, 0x49, 19)
    abbrev.append(0)
    leaf = bool(issue and issue.startswith("scalar_"))
    pe = win or issue == "win"
    va = 0x140001020 if pe else 0x401020
    info = bytearray(struct.pack("<IHBBIB", 0, 5, 1, 8, 0, 1))
    scalar = len(info)
    info += b"\x02\x04\x07"
    wide = len(info)
    info += b"\x02\x08\x04"
    single = len(info)
    info += b"\x02\x04\x04"
    record = len(info)
    if leaf:
        info += b"\x03Order\0\x10\x04price\0" + u32(single if issue == "scalar_field" else wide) + b"\x08\0"
    else:
        info += b"\x03Order\0\x08\x04price\0" + u32(scalar) + b"\x04\0"
    pointer = len(info)
    info += b"\x05" + u32(record)
    body = bytes.fromhex("f2 0f 58 47 08 c3" if leaf else "8b 47 04 01 f0 c3")
    if leaf and sysv_body is not None:
        body = bytes.fromhex(sysv_body)
    if sysv_stack:
        reference = len(info)
        info += b"\x0a" + u32(record)
        body = bytes.fromhex(sysv_body or "8b 44 24 08 89 47 04 c3")
    stack_leaf = issue in ("stack_leaf", "stack_width")
    if win:
        body = bytes.fromhex("f2 0f 58 42 08 c3" if leaf else "8b 42 04 44 01 c8 c3")
        if issue == "holes":
            body = bytes.fromhex("8b 41 04 44 01 c0 c3")
        raw = b"_Z5totaldR5Orderfj\0" if issue == "reference" else b"_Z5totaldP5Orderfj\0"
        if stacked:
            body = bytes.fromhex("f2 0f 10 44 24 28 c3" if stack_leaf else "8b 44 24 28 c3")
            raw = raw[:-1]+(b"df\0" if issue == "stack_leaf" else b"ff\0" if stack_leaf or issue == "stack_float" else b"jf\0")
    info += b"\x06total\0" + u32(wide if leaf or stack_leaf else scalar) + struct.pack("<QI", va, len(body))
    if win:
        info += raw
    if stacked or sysv_stack:
        info += b"\x01\x57" if issue in ("stack_rsp", "sysv_rsp") else b"\x01\x9c"

    def param(name, ref, expr):
        info.extend(b"\x07" + name + b"\0" + u32(ref) + bytes([len(expr)]) + expr)

    if issue == "scalar_gprs":
        param(b"v1", pointer, b"\x55")
        param(b"v3", pointer, b"\x54")
    else:
        tax = b"v1" if issue in ("scalar_collision", "scalar_reserved") else b"tax"
        fee = b"v2" if issue == "scalar_reserved" else b"fee"
        param(tax, single if issue == "scalar_input" else wide, b"\x61")
        param(b"arg2" if issue == "scalar_collision" else b"order", pointer, b"\x51" if win else b"\x55")
        param(fee, single, {"duplicate": b"\x61", "piece": b"\x62\x93\x04",
                               "missing": b"", "dense": b"\x62"}.get(issue, b"\x63" if win else b"\x62"))
        param(b"units", scalar, b"\x51" if issue == "gpr" else (b"\x59" if win else b"\x54"))
    if issue == "variadic":
        info += b"\x08"
    if issue == "stack":
        for i, reg in enumerate((0x51, 0x52, 0x58, 0x59, 0x50)):
            param(f"item{i}".encode(), scalar, bytes([reg]))
    if sysv_stack:
        for i, reg in enumerate((0x51, 0x52, 0x58, 0x59)):
            param(f"item{i}".encode(), scalar, bytes([reg]))
        param(b"tip", scalar, b"\x91\x00\x93\x04" if issue == "sysv_piece" else b"\x91\x00")
        param(b"rate", single, b"\x91\x08" if issue == "sysv_lane" else b"\x63")
        param(b"invoice", reference, b"\x91\x00" if issue == "sysv_duplicate" else b"\x91\x08")
    frames = locations = None
    if stacked:
        if issue.startswith("stack_loc"):
            info += b"\x09tip\0" + u32(scalar) + u32(12)
            skip = issue == "stack_loc_late"
            change = 3 if issue == "stack_loc_overlap" else 4
            rows = b"\x08" + struct.pack("<QB", va+skip, 4-skip) + b"\x02\x91\x20"
            rows += b"\x08" + struct.pack("<QB", va+change, 1) + b"\x01\x50\0"
            locations = struct.pack("<IHBBI", len(rows)+8, 5, 8, 0, 0) + rows
        else:
            typ = wide if issue == "stack_leaf" else single if issue in ("stack_width", "stack_float") else scalar
            param(b"tip", typ, b"\x91\x20\x93\x04" if issue == "stack_piece" else b"\x91\x20")
        param(b"rate", single, b"\x91\x20" if issue == "stack_duplicate" else b"\x91\x28")
        cie = bytes.fromhex("14 00 00 00 ff ff ff ff 01 00 01 78 20 0c 07 08 a0 01 00 00 00 00 00 00")
        rules = bytes.fromhex("0e 10 00 00") if issue == "stack_cfa" else bytes(4)
        fde = struct.pack("<IIQQ", 24, 0, va, len(body)+(issue=="stack_extent")) + rules
        if issue != "stack_missing":
            frames = cie + fde * (2 if issue == "stack_conflict" else 1)
    info += b"\0\0"
    info[:4] = u32(len(info)-4)
    if win:
        return exported_pe(info, abbrev, body, b"_Z5totaldP5Orderfd\0" if issue == "identity" else raw,
                           frames=frames, locations=locations)
    data = (with_pe if pe else with_elf)({".debug_info": info, ".debug_abbrev": abbrev})
    start = 0x420 if pe else 0x220
    data[start:start+len(body)] = body
    if sysv_stack:
        named_function(data, b"total\0", len(body))
        if issue != "sysv_missing":
            indexed_frame(data, len(body)+(issue=="sysv_extent"), b"\x0e\x10" if issue == "sysv_cfa" else b"\x41")
    return named_function(data, b"total\0", len(body)) if leaf else data


def matrix_budget_record(mode):
    # Reuse a Channel DIE so one small record covers 16 x 16 scalar leaves.
    # The same Order* prototype is used by all three functions in this CU.
    alias, floating, mixed = mode == "alias", mode == "floating", mode == "mixed"
    abbrev = bytes([
        1, 0x11, 1, 0x13, 11, 0, 0,
        2, 0x24, 0, 0x0b, 11, 0x3e, 11, 0, 0,
        3, 1, 1, 0x49, 19, 0, 0,
        4, 0x21, 0, 0x37, 11, 0, 0,
        5, 0x13, 1, 3, 8, 0x0b, 6, 0, 0,
        6, 0x0d, 0, 3, 8, 0x49, 19, 0x38, 6, 0, 0,
        7, 0x0f, 0, 0x49, 19, 0, 0,
        8, 0x2e, 1, 3, 8, 0x49, 19, 0x11, 1, 0x12, 6, 0, 0,
        9, 5, 0, 3, 8, 0x49, 19, 2, 24, 0, 0,
        10, 0x34, 0, 3, 8, 0x49, 19, 2, 24, 0, 0, 0])
    info = bytearray(struct.pack("<IHBBIBB", 0, 5, 1, 8, 0, 1, 0x1d))

    def member(name, tid, offset):
        return b"\x06" + name.encode() + b"\0" + u32(tid) + u32(offset)

    def record(name, size, fields):
        start = len(info)
        info.extend(b"\x05" + name.encode() + b"\0" + u32(size) + b"".join(fields) + b"\0")
        return start

    scalar = len(info)
    info += b"\x02\x02\x07"
    word = len(info)
    info += b"\x02\x04\x07"
    matrix = len(info)
    info += b"\x03" + u32(scalar) + b"\x04\x02\x04\x03\0"
    channel = record("Channel", 32, [member(f"value{i}", scalar, 2*i) for i in range(16)])
    fields = [member("data", matrix, 0)]
    base = 12
    if mixed:
        fields.append(member("second", matrix, base))
        base += 12
    if floating or mixed:
        fp = len(info)
        info += b"\x02\x04\x04"
        bank = record("Bank", 64, [member(f"value{i}", fp, 4*i) for i in range(16)])
        banks = 7 if mixed else 8
        fields += [member(f"bank{i}", bank, base+64*i) for i in range(banks)]
        base += 64*banks
        if mixed:
            fields += [member(f"sample{i}", fp, base+4*i) for i in range(15)]
            base += 60
    fields += [member(f"c{i}", channel, base+32*i) for i in range(15 if alias else 16)]
    if alias:
        # 255 scalar fields; a function-local cast can use the last slot.
        fields += [member(f"tail{i}", scalar, base+480+2*i) for i in range(15)]
        detail = record("Detail", 524, [member("checksum", scalar, 522)])
        detail_ptr = len(info)
        info += b"\x07" + u32(detail)
    else:
        fields.append(member("extra", scalar, base+512))
    order = record("Order", base+512 if alias else base+516, fields)
    pointer = len(info)
    info += b"\x07" + u32(order)
    for ip, name in ((0x1020, b"add_tax"), (0x1030, b"refund"), (0x1040, b"discount")):
        result = word if ip == 0x1040 and floating else scalar
        info += b"\x08" + name + b"\0" + u32(result) + struct.pack("<QI", 0x400000+ip, 9)
        info += b"\x09order\0" + u32(pointer) + b"\x01\x55"  # DW_OP_reg5
        if alias and ip == 0x1020:
            info += b"\x0adetail\0" + u32(detail_ptr) + b"\x01\x55"
        info += b"\0"
    info += b"\0"
    info[:4] = u32(len(info)-4)
    image = with_elf({".debug_info": info, ".debug_abbrev": abbrev})
    for size_field in (0x458, 0x488):
        struct.pack_into("<Q", image, size_field, 9)
    control = {"ordinary": 524, "alias": 522, "floating": 520, "mixed": 20}[mode]
    for start, offset in ((0x220, base+510), (0x230, 8), (0x240, control)):
        load = b"\x8b\x87" if start == 0x240 and floating else b"\x0f\xb7\x87"
        image[start:start+9] = (load + u32(offset) + b"\xc3").ljust(9, b"\x90")
    return image


def array_record(*, legacy=False, count=4, offset=4, width=2, issue=None, fp=0,
                 dimensions=(), ordering=None, scalar_twin=False, untyped=False, signed_body=None):
    # Order has an embedded Line at +8. Line.data is a contiguous u16 array
    # beginning at +2. No array elements are materialized in this fixture.
    va = 0x140001020 if legacy else 0x401020
    abbrev = bytearray()
    info = bytearray(4)
    info += struct.pack("<HIB", 4, 0, 8) if legacy else struct.pack("<HBBI", 5, 1, 8, 0)

    def code(num, tag, children, *attrs):
        abbrev.extend((num, tag, children, *attrs, 0, 0))

    shape = [0x2f if legacy else 0x37, 6]  # inclusive upper bound or element count
    dimension = u32(count-1 if legacy else count)
    if issue == "flexible":
        shape, dimension = [], b""
    elif issue == "dynamic":
        shape, dimension = [0x37, 24], b"\x01\x51"
    elif issue in ("one_based", "explicit_zero"):
        shape += [0x22, 11]
        dimension += bytes([issue == "one_based"])
    elif issue == "conflicting":
        shape += [0x2f, 6]
        dimension += u32(count+1)
    extra, data = {
        "stride": ([0x51, 11], b"\x04"),
        "bit_stride": ([0x2e, 11], b"\x08"),
        "wrong_size": ([0x0b, 11], b"\x03"),
        "vector": ([0x87, 0x42, 25], b""),  # DW_AT_GNU_vector
    }.get(issue, ([], b""))
    if ordering is not None:
        extra += [0x09, 11]  # DW_AT_ordering
        data += bytes([ordering])
    code(1, 0x11, 1, 0x13, 11)
    code(2, 0x24, 0, 0x0b, 11, 0x3e, 11)
    code(3, 1, 1, 0x49, 19, *extra)
    code(4, 0x21, 0, *shape)
    code(5, 0x13, 1, 3, 8, 0x0b, 6)
    code(6, 0x0d, 0, 3, 8, 0x49, 19, 0x38, 11)
    code(7, 0x0f, 0, 0x49, 19)
    code(8, 0x2e, 1, 3, 8, 0x49, 19, 0x11, 1, 0x12, 6)
    code(9, 5, 0, 3, 8, 0x49, 19)
    if issue == "second_dynamic":
        code(10, 0x21, 0, 0x37, 24)
    elif issue == "second_one_based":
        code(10, 0x21, 0, *shape, 0x22, 11)
    abbrev.append(0)
    info += bytes([1, 0x08 if issue in ("fortran", "explicit_zero") else 0x1d])
    scalar = len(info)
    info += bytes([2, width if fp else 2, 5 if signed_body else 7])
    result, length = scalar, 9
    if signed_body:
        # Actual signed word storage, separately declared unsigned result.
        assert not legacy and not fp and width == 2 and len(signed_body) <= length
        result, length = len(info), len(signed_body)
        info += bytes([2, 4, 7])
    element = scalar
    if fp:
        element = len(info)
        info += bytes([2, fp, 4])
    array = len(info)
    info += b"\x03" + u32(element) + data
    if dimensions:
        for i, value in enumerate(dimensions):
            bound = u32(value-1 if legacy else value)
            if i == 1 and issue == "second_dynamic":
                info += b"\x0a\x01\x51"  # exprloc, not a fixed count
            elif i == 1 and issue == "second_one_based":
                info += b"\x0a" + bound + b"\x01"
            else:
                info += b"\x04" + bound + dimension[4:]
        info += b"\0"
    else:
        info += (b"\x04" + dimension) * (2 if issue == "multi" else 1) + b"\0"
    line = len(info)
    size = 2 + (0 if issue == "flexible" else (fp or 2)*min(count, 1 << 24))
    info += b"\x05Line\0" + u32(size)
    if not fp:
        info += b"\x06id\0" + u32(scalar) + b"\0"
    if scalar_twin:
        info += b"\x06value\0" + u32(scalar) + bytes([2+offset, 0])
    else:
        info += b"\x06data\0" + u32(array) + b"\x02\0"
    order = len(info)
    info += b"\x05Order\0" + u32(size+8) + b"\x06line\0" + u32(line) + b"\x08\0"
    pointer = len(info)
    info += b"\x07" + u32(order)
    info += b"\x08rate\0" + u32(result) + struct.pack("<QI", va, length)
    info += b"\x09order\0" + u32(pointer) + b"\0\0"
    info[:4] = u32(len(info)-4)
    sections = {} if untyped else {".debug_info": info, ".debug_abbrev": abbrev}
    image = (with_pe if legacy else with_elf)(sections)
    start = 0x420 if legacy else 0x220
    load = {1: b"\x0f\xb6", 2: b"\x0f\xb7", 4: b"\x8b", 8: b"\x48\x8b"}[width]
    body = load + bytes([0x81 if legacy else 0x87]) + u32(10+offset) + b"\xc3"
    if signed_body:
        body = signed_body
        for size in (0x440, 0x540):
            struct.pack_into("<Q", image, size, length)
    image[start:start+9] = body.ljust(9, b"\x90")
    return image


def cast_record(kind, issue=None, local=False):
    # Detail *line = (Detail *)order. Only the load at +4..+8 is covered
    # by the intersection of the two variables' live register intervals.
    win = kind == "legacy"
    indexed = kind == "index"
    va, reg = (0x140001020, 0x52) if win else (0x401020, 0x55)
    begin = 5 if issue == "late" else 4
    end = 7 if issue == "short" else 8
    location_reg = 0x50 if local else reg
    expression = bytes([0x54 if issue == "other_reg" else location_reg])
    if issue == "entry_value":
        expression = bytes([0xa3, 1, location_reg, 0x9f])
    if win:
        records = struct.pack("<QQH", begin, end, len(expression)) + expression + bytes(16)
        location = u32(0)
    else:
        body = (bytes([4, begin, end]) if indexed else struct.pack("<BQB", 8, va+begin, end-begin))
        body += bytes([len(expression)]) + expression + b"\0"
        size = 8 + 4*indexed + len(body)
        records = struct.pack("<IHBBI", size, 5, 8, 0, indexed) + (u32(4) if indexed else b"") + body
        location = b"\0" if indexed else u32(12)
    if issue == "truncated":
        records = records[:-1]

    # Number 1 has DW_AT_low_pc and optionally DW_AT_loclists_base (ULEB 0x8c).
    abbrev = bytearray([1, 0x11, 1, 0x11, 1])
    if indexed:
        abbrev += bytes([0x8c, 1, 23])
    abbrev += bytes([0, 0,
                     2, 0x24, 0, 0x0b, 11, 0x3e, 11, 0, 0,
                     3, 0x13, 0, 3, 8, 0x3c, 25, 0, 0,
                     4, 0x13, 1, 3, 8, 0x0b, 11, 0, 0,
                     5, 0x0d, 0, 3, 8, 0x49, 19, 0x38, 11, 0, 0,
                     6, 0x0f, 0, 0x49, 19, 0, 0,
                     7, 0x2e, 1, 3, 8, 0x49, 19, 0x11, 1, 0x12, 6, 0, 0,
                     8, 5, 0, 3, 8, 0x49, 19, 2, 24, 0, 0,
                     9, 0x34, 0, 3, 8, 0x49, 19, 2, 34 if indexed else 23, 0, 0, 0])
    info = bytearray(4)
    info += struct.pack("<HIB", 4, 0, 8) if win else struct.pack("<HBBI", 5, 1, 8, 0)
    info += b"\x01" + struct.pack("<Q", va) + (u32(12) if indexed else b"")
    scalar = len(info)
    info += b"\x02\x02\x07"
    order = len(info)
    info += b"\x03Order\0"
    detail = len(info)
    info += b"\x04Detail\0\x08\x05tax\0" + u32(scalar) + b"\x06\0"
    order_ptr = len(info)
    info += b"\x06" + u32(order)
    detail_ptr = len(info)
    info += b"\x06" + u32(detail)
    info += b"\x07add_tax\0" + u32(scalar) + struct.pack("<QI", va, 9)
    info += b"\x08order\0" + u32(order_ptr) + bytes([1, 0x54 if issue == "abi" else reg])
    spelling = b"order" if issue == "collision" else b"line"
    info += b"\x09" + spelling + b"\0" + u32(scalar if issue == "scalar" else detail_ptr) + location
    if issue == "ambiguous":
        info += b"\x09item\0" + u32(detail_ptr) + location
    info += b"\0\0"
    info[:4] = u32(len(info)-4)
    sections = {".debug_info": info, ".debug_abbrev": abbrev,
                ".debug_loc" if win else ".debug_loclists": records}
    data = with_pe(sections) if win else with_elf(sections)
    start = 0x420 if win else 0x220
    if local:
        # Load the local pointer into RAX independently of the parameter.
        head = bytes([0x48, 0x8b, 0x01 if win else 0x07, 0x90])
        data[start:start+9] = head + bytes.fromhex("66 ff 40 06 c3")
    else:
        data[start:start+9] = bytes.fromhex("f3 0f 1e fa 0f b7") + bytes([0x41 if win else 0x47, 6, 0xc3])
    return data



def stack_record(issue=None, cfi=False, intervals=None, win=False):
    # A fixed allocation with a direct RSP frame base and DW_OP_fbreg.
    abbrev = bytes([
        1, 0x11, 1, 0, 0,
        2, 0x24, 0, 0x0b, 11, 0x3e, 11, 0, 0,
        3, 0x13, 1, 3, 8, 0x0b, 11, 0, 0,
        4, 0x0d, 0, 3, 8, 0x49, 19, 0x38, 11, 0, 0,
        5, 0x2e, 1, 3, 8, 0x49, 19, 0x11, 1, 0x12, 6, 0x40, 24, 0, 0,
        6, 5, 0, 3, 8, 0x49, 19, 0, 0,
        7, 0x34, 0, 3, 8, 0x49, 19, 2, 23 if intervals is not None else 24, 0, 0,
        8, 5, 0, 3, 8, 0x49, 19, 2, 24, 0, 0,
        9, 0x0b, 1, 0, 0, 0])
    code = bytes.fromhex("48 83 ec 18 89 3c 24")
    code += bytes.fromhex("0f b7 04 24" if issue == "narrow" else "8b 04 24")
    code += bytes.fromhex("48 83 c4") + bytes([0x20 if issue == "unbalanced" else 0x18, 0xc3])
    if win:
        code = bytes.fromhex("53 48 83 ec 10 89 0c 24 8b 04 24 48 83 c4 10 5b c3")
    va = 0x140001020 if win else 0x401020
    info = bytearray(4) + struct.pack("<HBBI", 5, 1, 8, 0) + b"\x01"
    scalar = len(info)
    info += b"\x02\x04\x07"
    line = len(info)
    info += b"\x03Line\0\x08\x04fee\0" + u32(scalar) + b"\0\0"
    info += b"\x05add_tax\0" + u32(scalar) + struct.pack("<QI", va, len(code))
    info += bytes([1, 0x9c if cfi else {"rbp": 0x56, "cfa": 0x9c}.get(issue, 0x57)])
    location = {"below": b"\x91\x7c", "past": b"\x91\x18", "short": b"\x91\x80",
                "overlap": b"\x91\x14", "piece": b"\x91\0\x93\x04"}.get(issue, b"\x91\0")
    if cfi:
        location = b"\x91\x60"  # -32 from caller's stack pointer
    if issue == "spill":
        info += b"\x08cents\0" + u32(scalar) + bytes([len(location)]) + location
    else:
        info += b"\x06cents\0" + u32(scalar)
    info += b"\x07draft\0" + u32(scalar if issue == "scalar" else line)
    info += u32(12) if intervals is not None else bytes([len(location)]) + location
    if issue == "nested":
        info += b"\x09\x07temp\0" + u32(scalar) + bytes([len(location)]) + location + b"\0"
    if issue == "ambiguous":
        info += b"\x07other\0" + u32(line) + bytes([len(location)]) + location
    info += b"\0\0"
    info[:4] = u32(len(info)-4)
    sections = {".debug_info": info, ".debug_abbrev": abbrev}
    if intervals is not None:
        rows = b"".join(struct.pack("<BQBB", 8, va+start, size, len(location)) + location
                        for start, size in intervals) + b"\0"
        sections[".debug_loclists"] = struct.pack("<IHBBI", len(rows)+8, 5, 8, 0, 0) + rows
    if win:
        # MinGW CIE, FDE and native unwind info agree on PUSH RBX / SUB rsp,16.
        cie = bytes.fromhex("14 00 00 00 ff ff ff ff 01 00 01 78 20 0c 07 08 a0 01 00 00 00 00 00 00")
        rules = bytes.fromhex("41 0e 10 83 02 44 0e 20 4a 0e 10 41 c3 0e 08 00")
        fde = struct.pack("<IIQQ", 36, 0, va, len(code)) + rules
        if issue != "missing":
            sections[".debug_frame"] = cie + fde * (2 if issue == "duplicate" else 1)
        data = with_pe(sections)
        data[0x420:0x420+len(code)] = code
        struct.pack_into("<II", data, 0x98+136, 0x2020, 12)
        struct.pack_into("<III", data, 0x620, 0x1020, 0x1020+len(code), 0x2060)
        data[0x660:0x668] = bytes.fromhex("01 05 02 00 05 12 01 30")
        return data
    data = with_elf(sections)
    data[0x220:0x220+len(code)] = code
    for size in (0x440, 0x540):
        struct.pack_into("<Q", data, size, len(code))
    if cfi:
        # After SUB rsp,24 the CFA is rsp+32.
        rules = bytes([0x44, 0x0e, 32, 0x4a, 0x0e, 8])
        indexed_frame(data, len(code), rules)
    return data


def method(issue=None, win=False):
    # A C++ declaration, a concrete function plus an optional GCC abstract
    # instance. The base at byte zero can supply inherited fields.
    abbrev = bytearray()
    inherited_object = bool(issue and issue.startswith("origin_"))
    abstract = issue == "abstract" or inherited_object
    operator = bool(issue and issue.startswith("op_"))
    object_attr = [0x64, 19] if inherited_object else []

    def code(n, tag, children, *attrs):
        abbrev.extend((n, tag, children, *attrs, 0, 0))

    code(1, 0x11, 1)
    code(2, 0x24, 0, 0x0b, 11, 0x3e, 11)
    code(3, 2, 1, 3, 8, 0x0b, 11)                       # class
    code(4, 0x1c, 0, 0x49, 19, 0x38, 11, 0x4c, 11)       # inheritance
    code(5, 0x0d, 0, 3, 8, 0x49, 19, 0x38, 11)
    code(6, 0x2e, 1, 3, 8, 0x49, 19, 0x3c, 25, *object_attr, *([0x6e, 8] if operator else []))
    code(7, 5, 0, 0x49, 19, 0x34, 12)
    code(8, 0x0f, 0, 0x49, 19)
    code(9, 0x42 if issue == "rvalue" else 0x10, 0, 0x49, 19)
    concrete_pointer = [] if inherited_object else [0x64, 19]
    code(10, 0x2e, 1, 0x31 if abstract else 0x47, 19, *concrete_pointer, 0x11, 1, 0x12, 6)
    code(11, 5, 0, 3, 8, 0x49, 19, 0x34, 12, 2, 24)      # named argument and location
    code(12, 0x2e, 1, 0x47, 19, *object_attr)            # abstract instance
    code(13, 5, 0, 3, 8, 0x49, 19, 0x34, 12)
    code(14, 5, 0, 0x47 if issue == "origin_spec_arg" else 0x31, 19, 2, 24)
    code(15, 0x0d, 0, 3, 8, 0x49, 19, 0x38, 11, 0x34, 25)
    code(16, 0x15, 0)
    abbrev.append(0)
    info = bytearray(struct.pack("<IHBBIB", 0, 5, 1, 8, 0, 1))
    integer = len(info)
    info += b"\x02\x04\x07"
    byte = len(info)
    info += b"\x02\x01\x08"
    vptr = issue in ("vptr", "clang_vptr", "wrong_owner", "wrong_type", "wrong_offset")
    if vptr:
        target = len(info)
        info += b"\x10\x08" + u32(target)
        table = len(info)
        info += b"\x08" + u32(byte if issue == "wrong_type" else target+1)
    marker = len(info)
    size = {"inherited": 12, "overlap": 12, "shadow": 4, "too_large": 16}.get(issue, 8 if vptr else 1)
    info += b"\x03Marker\0" + bytes([size])
    if issue == "nonempty":
        info += b"\x05tag\0" + u32(byte) + b"\0"
    elif issue in ("inherited", "shadow"):
        info += b"\x05subtotal\0" + u32(integer) + bytes([8 if issue == "inherited" else 0])
    elif issue == "overlap":
        info += b"\x05tag\0" + u32(integer) + b"\x08"
    elif vptr:
        name = {"clang_vptr": b"_vptr$Marker", "wrong_owner": b"_vptr.Other"}.get(issue, b"_vptr.Marker")
        info += b"\x0f" + name + b"\0" + u32(table) + bytes([issue == "wrong_offset"])
    info += b"\0"
    bill = len(info)
    parent = u32(bill if issue == "cycle" else marker)
    info += b"\x03Invoice\0\x0c\x04" + parent + bytes([issue == "nonzero", issue == "virtual"])
    if issue == "multiple":
        info += b"\x04" + parent + b"\0\0"
    if issue != "inherited":
        info += b"\x05subtotal\0" + u32(integer) + b"\x08"
    if operator:
        boolean = len(info)
        info += b"\x02\x01\x02"
        assign = issue in ("op_assign", "op_ptr")
        word = {"op_space": b"== other", "op_ctrl": b"==\nnext", "op_other": b"+=",
                "op_arity": b"!"}.get(issue, b"=" if assign else b"==")
        raw = b"_ZN7InvoiceaSERKS_\0" if assign else b"_ZNK7InvoiceeqERKS_\0"
    source = len(info)
    if operator:
        info += b"\x06operator" + word + b"\0"
        returned = len(info)
        info += u32(integer if issue == "op_result" else boolean) + raw
    else:
        info += b"\x06compare\0" + u32(integer)
    if inherited_object:
        info += u32(len(info)+4+(6 if issue == "origin_wrong_decl" else 0))
    pointer = len(info)+14
    if operator and assign:
        info[returned:returned+4] = u32(pointer if issue == "op_ptr" else pointer+5)
    declared_rhs = pointer if issue == "signature" else pointer+5
    info += b"\x07" + u32(pointer) + b"\x01\x07" + u32(declared_rhs) + b"\0\0\0"
    assert len(info) == pointer
    info += b"\x08" + u32(bill) + b"\x09" + u32(bill)
    if abstract:
        declaration, source = source, len(info)
        info += b"\x0c" + u32(declaration)
        if inherited_object:
            info += u32(len(info)+4+(11 if issue == "origin_wrong_abstract" else 0))
        first = len(info)
        info += b"\x0dthis\0" + u32(pointer) + b"\x01"
        second = len(info)
        info += b"\x0drhs\0" + u32(pointer+5) + b"\0\0"
    info += b"\x0a" + u32(source)
    if not inherited_object:
        info += u32(len(info)+16+(issue == "bad_object"))
    body = bytes.fromhex("8b 47 08 2b 46 08 c3")
    if operator:
        body = bytes.fromhex("48 89 f8 c3" if assign else "8b 47 08 3b 46 08 0f 94 c0 c3")
        if win:
            body = bytes.fromhex("48 89 c8 c3" if assign else "8b 41 08 3b 42 08 0f 94 c0 c3")
    info += struct.pack("<QI", 0x140001020 if win else 0x401020, len(body))
    if abstract:
        if issue != "origin_omitted":
            info += b"\x0e" + u32(first) + bytes([1, 0x54 if issue == "origin_abi" else 0x55])
        info += b"\x0e" + u32(second) + b"\x01\x54"
    else:
        first, second = (0x52, 0x51) if win else (0x55, 0x54)
        info += b"\x0bthis\0" + u32(pointer) + bytes([issue != "explicit", 1, second if issue == "abi" else first])
        wrong = issue in ("op_slot", "reference_abi")
        info += b"\x0brhs\0" + u32(pointer+5) + bytes([0, 1, first if wrong else second])
    info += b"\0\0"
    info[:4] = u32(len(info)-4)
    if issue == "op_identity":
        raw = b"_ZNK7InvoiceneERKS_\0"
    if win:
        return exported_pe(info, abbrev, body, raw)
    data = with_elf({".debug_info": info, ".debug_abbrev": abbrev})
    data[0x220:0x220+len(body)] = body
    if operator:
        return named_function(data, raw, len(body))
    for size in (0x440, 0x540):
        struct.pack_into("<Q", data, size, 7)
    return data


def check_integer_locations(exe, path, env, query):
    # Two ordinary u32 functions with no locals. Each parameter has a
    # direct location, an optional complex expression, or no location.
    normal = (b"\x55", b"\x54", b"\x51", b"\x52")  # RDI, RSI, RDX, RCX
    default_body = bytes.fromhex("8d 04 7f 01 f0 c3")  # 3*EDI + ESI
    shifted_body = bytes.fromhex("8d 04 49 01 d0 c3")  # 3*ECX + EDX

    def pair(body, locations):
        abbrev = bytes((
            1, 0x11, 1, 0, 0,
            2, 0x24, 0, 0x0b, 11, 0x3e, 11, 0, 0,
            3, 0x2e, 1, 3, 8, 0x49, 19, 0x11, 1, 0x12, 6, 0, 0,
            4, 5, 0, 3, 8, 0x49, 19, 2, 24, 0, 0,
            5, 5, 0, 3, 8, 0x49, 19, 0, 0, 0))
        info = bytearray(struct.pack("<IHBBIB", 0, 5, 1, 8, 0, 1))
        scalar = u32(len(info))
        info += b"\x02\x04\x07"
        for va, name, regs in ((0x401020, b"add_tax", locations), (0x401030, b"refund", normal)):
            info += b"\x03" + name + b"\0" + scalar + struct.pack("<QI", va, 6)
            for arg, expr in zip((b"units", b"duty", b"prior", b"credit"), regs):
                info += bytes([5 if expr is None else 4]) + arg + b"\0" + scalar
                if expr is not None:
                    info += bytes([len(expr)]) + expr
            info += b"\0"
        info += b"\0"
        info[:4] = u32(len(info)-4)
        data = with_elf({".debug_abbrev": abbrev, ".debug_info": info})
        data[0x220:0x229] = body + b"\x90"*3
        data[0x230:0x236] = default_body
        for at in (0x440, 0x540):
            struct.pack_into("<Q", data, at, len(body))
        return data

    shifted = pair(shifted_body, (b"\x52", b"\x51", b"\x58", b"\x59"))
    path.write_bytes(shifted)
    cmds = ("explain 1020\nasm func:1020\nexplain 1030\nexplain detail=full 1020\n"
            "fields 1020\nexplain 1020 1 1\nexplain 1030\nexplain 1020\n")
    output = subprocess.check_output([exe, path, "--json=v1", "--session=full"], env=env, input=cmds.encode(), timeout=30)
    first, raw, neighbor, full, fields, page, after, last = map(json.loads, output.splitlines())
    expected = "return u32(units * 3 + duty)"
    assert neighbor == after and neighbor["lines"] == [{"rva": 0x1030, "text": expected}], neighbor
    assert "DWARF u32 refund(" in neighbor["scope"] and "EAX result" in neighbor["scope"], neighbor
    assert [line["rva"] for line in raw["lines"]] == [0x1020, 0x1023, 0x1025], raw
    assert "rcx" in raw["lines"][0]["text"] and "add eax, edx" == raw["lines"][1]["text"], raw
    for answer in (first, full):
        assert answer["lines"] == raw["lines"] and not answer["limited"], answer
        assert "input locations conflict" in answer["scope"] and "assumes" not in answer["scope"], answer
    assert first == last and page["limited"] and page["lines"] == raw["lines"][1:2], page
    assert "DWARF u32 add_tax(" in fields["scope"] and "conflict" not in fields["scope"], fields

    # A conflicting second parameter is sufficient; unrelated inputs may
    # be optimized away. Missing or fragmented evidence alone is not.
    second = pair(bytes.fromhex("8d 04 7f 01 d0 c3"), (b"\x55", b"\x51", None, None))
    assert query(second)["lines"] == query(second, "--asm=func:1020")["lines"]
    unclear = pair(default_body, (None, b"\x5a\x93\x02\x93\x02", b"\xa3\x01\x58\x9f", b"\x52"))
    assert query(unclear)["lines"] == [{"rva": 0x1020, "text": expected}]
    # The local input evidence does not change callers or user declarations.
    unlocated = pair(shifted_body, (None,)*4)
    assert query(shifted, "--explain=1000") == query(unlocated, "--explain=1000")
    override = path.with_suffix(".dfa")
    override.write_text("1020 u32 manual(u32 a, u32 b, u32 fee, u32 base)\n")
    answer = query(shifted, "--explain=1020", "--project="+str(override))
    assert "base * 3 + fee" in str(answer["lines"]) and "DWARF" not in answer["scope"], answer


def check_units(exe, path, env):
    # Each unit has the same relative DIE offsets but names its own
    # routine and member. Alternate, evict and revisit units in one session.
    count = 144
    start = 0x401100
    sections = metadata(start)
    info, index = bytearray(), bytearray()
    for i in range(count):
        va = start+16*i
        raw = metadata(va)[".debug_info"].replace(b"add_tax\0", b"tax%04d\0" % i)
        raw = raw.replace(b"tax\0", b"f%02x\0" % i)
        if i == 3:
            raw[4] = 9   # unsupported DWARF version for this CU only
        index += struct.pack("<IHIBB4xQQQQ", 44, 2, len(info), 8, 0, va, 9, 0, 0)
        info += raw
    sections[".debug_info"] = info
    sections[".debug_aranges"] = index
    data = with_elf(sections)
    offset = (len(data)+255) & ~255
    table, = struct.unpack_from("<Q", data, 40)
    code = bytes(data[0x200:0x280])+bytes(128)
    code += (bytes(data[0x220:0x229])+bytes(7))*count
    struct.pack_into("<Q", data, 64+56+8, offset)
    struct.pack_into("<QQ", data, 64+56+32, len(code), len(code))
    struct.pack_into("<QQ", data, table+64+24, offset, len(code))
    path.write_bytes(data+bytes(offset-len(data))+code)
    order = [1, 2, 1, 3, 0, 3, 2, *range(count), 1, count-1, 0, 3, 1]
    cmds = "".join(f"explain {0x1100+16*i:x}\n" for i in order)
    output = subprocess.check_output([exe, path, "--json=v1", "--session=full"], env=env, input=cmds.encode(), timeout=30)
    results = list(map(json.loads, output.splitlines()))
    assert len(results) == len(order)
    first = {}
    for i, item in zip(order, results):
        assert item == first.setdefault(i, item), (i, item)
        if i == 3:
            assert "DWARF" not in item["scope"] and "error" not in item, item
        else:
            assert f"tax{i:04d}(" in item["scope"], (i, item)
            assert f"order->line->f{i:02x}" in str(item["lines"]), (i, item)


def check(exe, root):
    path = root / "order.bin"
    env = dict(os.environ, DFA_CACHE=str(root / "cache"))
    check_units(exe, path, env)

    def query(data, option="--explain=1020", *extra):
        path.write_bytes(data)
        out = subprocess.check_output([exe, path, option, "--json=v1", *extra], env=env, timeout=30)
        return json.loads(out)

    check_integer_locations(exe, path, env, query)
    for issue in (None, "pointer", "packed", "unsigned"):
        answer = query(packed_win64(issue))
        src = "Point* src" if issue == "pointer" else ""
        kind = "u32" if issue == "unsigned" else "f32"
        assert f"DWARF Point click({src}), RAX={kind}{{x,y}}" in answer["scope"], answer
        assert "RAX result?" not in answer["scope"], answer
    for issue in ("narrow", "xmm", "unknown", "store", "sret", "early", "shifted", "implicit",
                  "indirect", "overlap", "destructor", "link", "missing", "extent", "far"):
        answer = query(packed_win64(issue))
        assert "Point" not in answer["scope"], (issue, answer)
    record = returned_record()
    for mode in ("explain", "explain detail=full"):
        for issue, operand in ((None, "rax->fee"), ("local", "chosen->fee")):
            answer = query(returned_record(issue=issue), *view_args(mode, "1000"))
            assert operand in str(answer["lines"]), answer
    asm = query(record, "--asm=func:1000")
    assert "fee" not in str(asm) and "rax" in str(asm), asm
    rows = query(record, "--fields=1000")["lines"]
    assert [(row["rva"], row["text"]) for row in rows] == [
        (0x1009, "rax@1004->fee +0x4 read32"),
        (0x1020, "bill->line +0x8 read64 via +0x1004")], rows
    multiple = query(returned_record("8b 40 04 e8 1f000000"), "--fields=1000")
    assert [r["text"] for r in multiple["lines"]] == [
        "rax@1004->fee +0x4 read32", "bill->line +0x8 read64 via +0x1004",
        "bill+0x0 read64 via +0x100c"], multiple
    copy = query(returned_record("48 89 c1 31 c0 8b 41 04"), "--fields=1000")
    assert "rax@1004->fee" in str(copy), copy
    for issue in ("abi", "name", "scalar"):
        invalid = returned_record(issue=issue)
        assert "->fee" not in str(query(invalid, "--explain=1000")), issue
        assert "rax@" not in str(query(invalid, "--fields=1000")), issue
    for body in ("0f b7 40 04", "b0 01 8b 40 04", "89 c1 8b 41 04",
                 "85 d2 74 03 48 89 d0 8b 40 04"):
        invalid = returned_record(body)
        assert "->fee" not in str(query(invalid, "--explain=1000")), body
        assert "rax@" not in str(query(invalid, "--fields=1000")), body

    va = 0x401020
    for make, sections in ((with_elf, metadata(va)), (with_elf, metadata(va, True)),
                           (with_pe, metadata(0x140001020))):
        data = make(sections)
        for mode in ("explain", "explain detail=full"):
            answer = query(data, *view_args(mode, "1020"))
            assert "DWARF u16 add_tax(Order* order)" in answer["scope"], answer
            assert "return order->line->tax" in answer["lines"][0]["text"], answer
        asm = query(data, "--asm=func:1020")
        assert "DWARF" not in str(asm) and "order" not in str(asm), asm
        assert [line["rva"] for line in asm["lines"]] == [0x1020, 0x1024, 0x1028]
        assert path.read_bytes() == data

    for issue in ("duplicate", "bad_ref", "name", "range", "length", "overlap", "bit", "variadic",
                  "addr_index", "calling", "too_deep"):
        ans = query(with_elf(metadata(va, True, issue)))
        assert "DWARF" not in ans["scope"] and "->tax" not in str(ans), (issue, ans)
    width = query(with_elf(metadata(va, issue="width")))
    assert "->tax" not in str(width), width
    boolean = with_elf(metadata(va, issue="bool"))
    boolean[0x225] = 0xb6
    answer = query(boolean)
    assert "DWARF bool add_tax(Order* order)" in answer["scope"] and "order->line->tax" in str(answer), answer
    for kind in (None, "mips", "indexed", "long"):
        sample = linked_call(kind)
        text = query(sample, "--explain=entry")["lines"][0]["text"].splitlines()
        assert text[0].startswith("+0x1020 -> ") and text[0].endswith("::add_tax(25)"), text
        assert text[1] == "+0x1020 -> add_tax(7)", text
        page = query(sample, "--explain=entry", "--native-limit=1", "--native-skip=1")
        assert page["lines"][0]["text"] == text[1], page
        source = query(sample, "--explain=entry", "--detail=full")["lines"][0]["text"]
        assert source.count("/* +0x1020 */") == 2 and "add_tax(25)" in source, source
    overload = query(linked_call("overload"), "--explain=entry")["lines"][0]["text"]
    assert "+0x1020 -> billing::add_tax(25)" in overload and "+0x1030 -> billing::add_tax(7)" in overload
    for result in ("u32", "void", "f32"):
        sample = linked_call("indexed", hint=result)
        answer = query(sample, "--explain=1020", "--detail=full")
        assert f"DWARF return {result}" in answer["scope"] and "factor" not in str(answer)
        if result != "u32":
            assert "return " not in str(answer["lines"]), answer
        assert "[edi=25]" in str(query(sample, "--explain=entry"))
        assert "DWARF" not in str(query(sample, "--asm=func:1020"))
    # The returned object consists solely of item. A partial write to AL
    # still does not provide the full 64-bit result.
    for kind in (None, "gcc"):
        answer = query(pointer_result(kind))
        assert "DWARF Cursor first(Cursor* list), .item in RAX" in answer["scope"], answer
        assert "return list->item" in str(answer["lines"]), answer
    # A hidden second argument must be excluded on every reachable path.
    for kind in (None, "guard", "defined"):
        answer = query(pointer_result(kind, win=True))
        assert "DWARF Cursor first(Cursor* list), .item in RAX" in answer["scope"], answer
    for kind in ("hidden", "branch", "narrow", "call", "jump", "indirect", "multiple", "offset",
                 "sret", "virtual", "base", "identity", "frame", "destructor"):
        answer = query(pointer_result(kind, win=True))
        assert ".item in RAX" not in answer["scope"], (kind, answer)
    partial = query(pointer_result("partial"), "--explain=1020", "--detail=full")
    assert "return " not in str(partial["lines"]), partial
    for kind in ("indirect", "multiple", "offset", "padding", "virtual", "base", "sret",
                 "no_input", "identity", "ambiguous"):
        assert "DWARF " not in query(pointer_result(kind))["scope"], kind
    # Lifetime functions preserve the raw RAX copy without returning an
    # object. Only exact base/complete pairs may share a symbol address.
    for win in (False, True):
        for destructor in (False, True):
            answer = query(lifetime_method(None, win, destructor))
            signature = ("destructor ~Order(Order* this)" if destructor else
                         "constructor Order(Order* this, i32 units)")
            assert "DWARF " + signature in answer["scope"], answer
            text = str(answer["lines"])
            assert "this->due" in text and "return " not in text, answer
            assert destructor or ("this->due=units" in text and "rax=this" in text), answer
            cases = ("slot",) + (("deleting", "phase", "conflict") if destructor else ("owner", "argument"))
            for case in cases + (("alias", "extent") if win else ()):
                answer = query(lifetime_method(case, win, destructor))
                assert "DWARF" not in answer["scope"] and "this->due" not in str(answer["lines"]), answer

    # An exact symbol pair with an argument that disagrees with the
    # receiver's own template DIE is still insufficient.
    for template, value in (("value", "5"), ("type", "Line")):
        for win in (False, True):
            answer = query(lifetime_method(None, win, True, template))
            assert f"destructor ~Order(Order<{value}>* this)" in answer["scope"], answer
            assert "this->due" in str(answer["lines"]), answer
            answer = query(lifetime_method("encoding", win, True, template))
            assert "DWARF" not in answer["scope"] and "this->due" not in str(answer["lines"]), answer

    # The literal class specialization belongs to this receiver only.
    answer = query(template_method(win=True))
    assert "Ledger<80>* this" in answer["scope"] and "this->due + units" in str(answer["lines"]), answer
    for case in ("wrong_type", "value", "slot", "identity"):
        assert "Ledger<" not in query(template_method(case, win=True))["scope"], case
    for case, arg in ((None, "80"), ("unsigned", "80U"), ("type", "Item")):
        sample = template_method(case)
        answer = query(sample)
        assert f"DWARF u32 total(Ledger<{arg}>* this, u32 units)" in answer["scope"], answer
        assert "this->due + units" in str(answer["lines"]), answer
    for case in ("missing", "extra", "signed", "value", "wrong_type", "slot", "identity"):
        answer = query(template_method(case), "--fields=1020")
        assert "Ledger<" not in answer["scope"] and "due" not in str(answer["lines"]), (case, answer)
    # MinGW puts sret before this. The RCX slot is not a source parameter.
    for case in (None, "short", "postfix", "alias"):
        sample = hidden_result(case, win=True)
        receiver = "this" if case == "postfix" else "order"
        label = "operator++(Totals* this, i32 arg3)" if case == "postfix" else "totals(Totals* order, i32 units)"
        answer = query(sample, "--fields=1020")
        assert f"DWARF Totals {label}, sret@rcx (result address)" in answer["scope"], answer
        assert receiver+"->amount" in str(answer["lines"]) and "sret->tax" in str(answer["lines"]), answer
        body = query(sample, "--explain=1020", "--detail=full")
        assert "return " not in str(body["lines"]) and "result?" not in body["scope"], body
        assert "rax=sret" in str(body["lines"]).replace(" ", ""), body
    for case in ("first", "second", "missing", "padding", "overlap", "mixed", "conflict",
                 "identity", "variadic", "bad_postfix", "alias_size"):
        answer = query(hidden_result(case, win=True), "--fields=1020")
        assert "sret" not in str(answer) and "Totals" not in answer["scope"], (case, answer)
    caller = query(hidden_result(win=True), "--explain=entry")
    assert "sret" not in str(caller), caller
    # Hidden storage occupies RDI without becoming a source parameter.
    for case in (None, "mixed", "postfix", "alias"):
        sample = hidden_result(case)
        answer = query(sample, "--fields=1020")
        if case == "postfix":
            name = "Totals operator++(Totals* this, i32 arg3)"
        else:
            fp = "f64 rate@xmm0, " if case == "mixed" else ""
            name = f"Totals totals({fp}Totals* order, i32 units)"
        assert "DWARF "+name+", sret@rdi (result address)" in answer["scope"], answer
        for detail in ("compact", "full"):
            body = query(sample, "--explain=1020", "--detail=" + detail)
            assert "return " not in str(body["lines"]) and "result?" not in body["scope"], body
            assert "rax=sret" in str(body["lines"]).replace(" ", ""), body
        receiver = "this" if case == "postfix" else "order"
        assert receiver+"->amount" in str(answer["lines"]) and "sret->tax" in str(answer["lines"]), answer
        assert "DWARF" not in str(query(sample, "--asm=func:1020"))
    result = query(hidden_result(), "--explain=1020", "--detail=full")
    assert "sret->amount = order->amount" in str(result["lines"]) and "sret->tax = units" in str(result["lines"])
    caller = query(hidden_result(), "--explain=entry")
    assert "sret" not in str(caller) and "totals(" not in str(caller["lines"]), caller
    for case in ("first", "second", "short", "padding", "overlap", "identity", "convention", "missing",
                 "no_integer", "conflict", "local", "variadic", "bad_postfix"):
        answer = query(hidden_result(case), "--fields=1020")
        assert "sret" not in str(answer) and "Totals" not in answer["scope"], (case, answer)
    # Register evidence is local to the current body. Call reconstruction
    # must not reduce a mixed signature to its integer arguments.
    located = linked_call("positions", "u32")
    assert "f32 factor@xmm0" in query(located)["scope"]
    assert "[edi=25]" in str(query(located, "--explain=entry"))
    # A fully located floating signature still uses XMM0 for the result.
    sample = linked_call("positions", "f32")
    sample[0x220:0x224] = bytes.fromhex("0f 57 c0 c3")
    answer = query(sample)
    assert "DWARF f32 add_tax(u32 amount, f32 factor@xmm0)" in answer["scope"], answer
    assert "return xmm0.f32" in str(answer["lines"]), answer
    assert "[edi=25]" in str(query(sample, "--explain=entry"))
    sample[0x220:0x224] = bytes.fromhex("8d 47 07 c3")
    assert "return " not in str(query(sample)["lines"])
    # A floating leaf may name a direct read and a separate XMM input
    # only at their own widths. Preserve temporary and raw slot names.
    for case, expected in (("ok", "tax + order->price"), ("field", "tax + f64[arg1 + 8]"),
                           ("input", "xmm0.f64 + order->price"), ("collision", "xmm0.f64 + f64[arg1 + 8]")):
        answer = query(mixed_record("scalar_"+case))
        assert expected in str(answer["lines"]), (case, answer)

    # Two reads force a temporary for the rounded sum. SysV projects
    # floating inputs out of the integer slots, not out of the declaration.
    ordered = "f2 0f 58 07 f2 0f 5c 47 08 c3"
    raw = None
    for case, tax, fee, temp, price in (
            ("ok", "tax", "fee", "v1", "order->price"),
            ("collision", "v1", "fee", "v2", "f64[arg1 + 8]"),
            ("reserved", "v1", "v2", "v3", "order->price")):
        data = mixed_record("scalar_"+case, sysv_body=ordered)
        answer = query(data)
        assert f"f64 {tax}@xmm0" in answer["scope"] and f"f32 {fee}@xmm1" in answer["scope"], answer
        first = "xmm0.f64" if tax == "v1" else tax
        assign = f"{temp} = {first} + f64[arg1]"
        result = f"return {temp} - {price}"
        assert answer["lines"] == [{"rva": 0x1020, "text": assign+"\n"+result}], answer
        page = query(data, "--explain=1020", "--native-skip=1", "--native-limit=1")
        assert page["lines"] == [{"rva": 0x1024, "text": result}], page
        full = query(data, "--explain=1020", "--detail=full")
        assert full["lines"] == [{"rva": 0x1020, "text": assign+";\n"+result+";"}], full
        asm = query(data, "--asm=func:1020")["lines"]
        assert [(r["rva"], r["text"].split()[0]) for r in asm] == [
            (0x1020, "addsd"), (0x1024, "subsd"), (0x1029, "ret")], asm
        assert raw is None or asm == raw, asm
        raw = asm

    # A floating result with only integer-register inputs uses the
    # contiguous parameter list, not the mixed input mask. Keep its gap.
    data = mixed_record("scalar_gprs", sysv_body="f2 0f 10 47 08 f2 0f 5c 46 08 c3")
    answer = query(data)
    assert "f64 total(Order* v1, Order* v3)" in answer["scope"], answer
    assert answer["lines"] == [{"rva": 0x1020, "text":
                                 "v2 = f64[arg1 + 8]\nreturn v2 - f64[arg2 + 8]"}], answer

    for kind in (None, "reference"):
        mixed = mixed_record(kind)
        answer = query(mixed)
        assert "f64 tax@xmm0" in answer["scope"] and "f32 fee@xmm1, u32 units" in answer["scope"], answer
        price = "order.price" if kind else "order->price"
        assert f"{price} + units" in str(answer["lines"]), answer
        assert price in str(query(mixed, "--fields=1020")["lines"])
        assert "fee" not in str(query(mixed, "--explain=1020", "--detail=full")["lines"])
    for kind in ("duplicate", "piece", "missing", "gpr", "variadic", "stack", "win"):
        assert "DWARF " not in query(mixed_record(kind))["scope"], kind
    # MinGW uses the same physical slot number for GPR and XMM inputs.
    for kind in (None, "reference", "scalar_ok"):
        mixed = mixed_record(kind, win=True)
        answer = query(mixed)
        assert "f64 tax@xmm0" in answer["scope"] and "f32 fee@xmm2, u32 units" in answer["scope"], answer
        price = "order.price" if kind == "reference" else "order->price"
        expected = "tax + "+price if kind == "scalar_ok" else price+" + units"
        assert expected in str(answer["lines"]), answer
        assert "tax" not in str(query(mixed, "--explain=entry")), answer
    body = query(mixed_record("holes", win=True), "--explain=1020", "--detail=full")["lines"]
    assert not any(word in str(body) for word in ("price", "fee", "tax", "units")), body
    # Two independent SysV register sequences. The seventh integer is
    # at CFA+0, even with an XMM argument on either side of that slot.
    answer = query(mixed_record("sysv_ok"))
    assert "u32 tip, f32 rate@xmm2, Order& invoice)" in answer["scope"], answer
    assert "order->price" in str(answer["lines"]) and "=tip" in str(answer["lines"]), answer
    for kind in ("piece", "duplicate", "lane", "rsp", "missing", "extent", "cfa"):
        answer = query(mixed_record("sysv_"+kind))
        assert "xmm2" not in answer["scope"] and "order->price" not in str(answer["lines"]), answer

    # An integer leaf can retain the name of an intact SysV stack slot.
    # Preserve repeated reads, width mismatches and the user's declaration.
    def stack_leaf(body, issue="sysv_ok"):
        return mixed_record(issue, sysv_body=body)

    added = "8b 44 24 08 03 47 04 c3"
    for body, expected in (
        (added, "tip + order->price"),
        ("f3 0f 1e fa "+added, "tip + order->price"),
        ("8b 44 24 08 03 44 24 08 c3", "tip + tip"),
        ("48 8b 44 24 10 8b 40 04 c3", "return invoice.price"),
        ("8b 44 24 0c 03 47 04 c3", "mem32[rsp + 12]"),
        ("8b 44 24 10 03 47 04 c3", "mem32[rsp + 16]"),
        ("8b 44 24 18 03 47 04 c3", "mem32[rsp + 24]"),
        ("0f b6 44 24 08 03 47 04 c3", "mem8[rsp + 8]"),
    ):
        answer = query(stack_leaf(body))
        assert expected in str(answer["lines"]), answer
    answer = query(stack_leaf(added, "sysv_missing"))
    assert "mem32[rsp + 8]" in str(answer["lines"]) and "tip" not in str(answer["lines"]), answer
    answer = query(stack_leaf("48 83 ec 08 8b 44 24 08 48 83 c4 08 c3"))
    assert "tip" not in str(answer["lines"]), answer
    user = root / "stack.dfa"
    user.write_text("1020 u32 bill(Order* item, u32 a, u32 b, u32 c, u32 d, u32 e, u32 charge)\n"
                    "Order+4 u32 amount\n")
    answer = query(stack_leaf(added), "--explain=1020", "--project="+str(user))
    assert "charge + item->amount" in str(answer["lines"]) and "DWARF" not in answer["scope"], answer

    # Win64's fifth argument at CFA+32 starts 40 bytes above entry RSP.
    for kind in ("int", "float", "loc", "leaf", "width"):
        answer = query(mixed_record("stack_"+kind, win=True))
        assert "f32 rate@rsp+48" in answer["scope"] and "xmm5" not in answer["scope"], answer
        assert ("tip" in str(answer["lines"])) == (kind in ("int", "loc", "leaf")), answer
    for kind in ("missing", "conflict", "cfa", "extent", "duplicate", "piece", "rsp",
                 "loc_late", "loc_overlap"):
        answer = query(mixed_record("stack_"+kind, win=True))
        assert "rate@" not in answer["scope"] and "tip" not in str(answer["lines"]), (kind, answer)
    for kind in ("duplicate", "piece", "missing", "dense", "gpr", "variadic", "stack", "identity"):
        answer = query(mixed_record(kind, win=True))
        assert "tax@xmm" not in answer["scope"] and "order" not in str(answer["lines"]), (kind, answer)
    assert "DWARF return f32" in query(linked_call("plain", "f32"))["scope"]
    assert "DWARF return" not in query(linked_call("plain_other", "f32"))["scope"]
    for kind in ("missing", "other", "alias", "conflict", "clone"):
        assert "DWARF" not in str(query(linked_call(kind, hint="u32")))
    for result in ("record", "invalid"):
        assert "DWARF" not in str(query(linked_call(hint=result)))
    for kind in ("conflict", "missing", "other", "long_other", "oversize", "template", "alias", "clone"):
        sample = linked_call(kind)
        text = query(sample, "--explain=entry")["lines"][0]["text"]
        assert "[edi=25]" in text and "add_tax(25)" not in text, (kind, text)
        assert "DWARF u32 add_tax" in query(sample)["scope"]
    slot = with_elf(metadata(va, issue="union"))
    assert "return bits16(order->line->tax)" in str(query(slot))
    assert "order->line->tax +0x6 read16 union? value|amount" in str(query(slot, "--fields=1020"))
    for mode in ("explain", "explain detail=full", "asm func:"):
        assert "union?" not in str(query(slot, *view_args(mode, "1020")))
    for issue in ("union_many", "union_long", "union_invalid", "union_duplicate", "union_offset"):
        raw = with_elf(metadata(va, issue=issue))
        text = str(query(raw, "--fields=1020"))
        assert "tax +0x6 read16 union" in text and "union?" not in text, text
    repeat = with_elf(metadata(va, indexed=True, issue="union_repeat"))
    repeat[0x220:0x229] = bytes.fromhex("0f b7 47 0e 0f b7 57 10 c3")
    both = query(repeat, "--fields=1020")["lines"]
    assert len(both) == 2 and "union? value|amount" in both[0]["text"]
    assert both[1]["text"].endswith("read16 union")
    assert query(repeat, "--fields=1020", "--native-skip=1")["lines"] == both[1:]
    smaller = query(with_elf(metadata(va, issue="union_width")))
    assert "mem16[&order->line->tax]" in str(smaller) and "bits32" not in str(smaller), smaller
    pointer = with_elf(metadata(va, issue="union_pointer"))
    pointer[0x227] = 0  # both union members would match the address and width
    assert "return mem16[order->line]" in str(query(pointer))
    pair = with_elf(metadata(va, issue="union_pair"))
    pair[0x224:0x228] = bytes.fromhex("48 8b 40 10")
    assert "mem64[&order->line->tax + 8]" in str(query(pair))
    assert "union? parts.second" in str(query(pair, "--fields=1020"))
    pair[0x227] = 8
    assert "union? value|parts.first" in str(query(pair, "--fields=1020"))
    pair[0x227] = 20  # the eight-byte load would cross the end of the union
    assert "->tax" not in str(query(pair))
    opaque = query(with_elf(metadata(va, issue="opaque")))
    assert "Order* order" in opaque["scope"] and "->" not in str(opaque["lines"]), opaque
    embedded = with_elf(metadata(va, issue="inline"))
    embedded[0x220:0x229] = bytes.fromhex("f3 0f 1e fa 0f b7 47 0e c3")
    answer = query(embedded)
    assert "DWARF u16 add_tax(Order* order, i8* source, void* state)" in answer["scope"], answer
    assert "order->line.tax" in str(answer["lines"]), answer
    # The two Unit pointers refer to different DIEs. Never reuse tax
    # through the second pointer, even with identical offsets and widths.
    shadow = with_elf(metadata(va, issue="shadow"))
    assert "order->line->tax" in str(query(shadow)["lines"])
    shadow[0x223] = 16
    other = query(shadow)
    assert "DWARF " in other["scope"] and "->tax" not in str(other)
    # Same CU, same source names and first root. A different second
    # root selects another Unit layout. Both together remain ambiguous.
    shared = with_elf(metadata(va, issue="layouts"))
    for start, size_field in ((0x230, 0x458), (0x240, 0x488)):
        shared[start:start+9] = shared[0x220:0x229]
        struct.pack_into("<Q", shared, size_field, 9)
    shared[0x233] = 16
    path.write_bytes(shared)
    order = (0x1020, 0x1030, 0x1040, 0x1030, 0x1020)
    cmds = "".join(f"explain {ip:x}\n" for ip in order)
    output = subprocess.check_output([exe, path, "--json=v1", "--session=full"], env=env, input=cmds.encode(), timeout=30)
    a, b, conflict, again_b, again_a = map(json.loads, output.splitlines())
    assert "order->line->tax" in str(a["lines"]) and a == again_a, a
    assert "order->another->discountDue" in str(b["lines"]) and b == again_b, b
    assert "DWARF " not in conflict["scope"] and "order->" not in str(conflict["lines"]), conflict
    for issue in ("arg_collision", "fp80"):
        assert "DWARF " not in query(with_elf(metadata(va, issue=issue)))["scope"]
    for issue, spelling in (("double", "Order**"), ("callback", "fn*"), ("fp32", "f32*"), ("fp64", "f64*")):
        answer = query(with_elf(metadata(va, issue=issue)))
        assert f"Order* order, {spelling} source, void* state" in answer["scope"], answer
    for kind, integer in (("enum_clang", "u16"), ("enum_signed", "i16"), ("enum_unsigned", "u16")):
        answer = query(with_elf(metadata(va, kind == "enum_clang", issue=kind)), "--fields=1020")
        assert f"DWARF {integer} add_tax(Order* order)" in answer["scope"], answer
        assert "order->line->tax +0x6 read16" in str(answer["lines"]), answer
    for kind in ("enum_missing", "enum_size", "enum_disagree", "enum_float", "enum_forward"):
        assert "DWARF" not in str(query(with_elf(metadata(va, issue=kind)))), kind
    for make, address in ((with_elf, va), (with_pe, 0x140001020)):
        answer = query(make(metadata(address, unnamed="pointer")))
        assert "Order* arg1" in answer["scope"] and "arg1->line->tax" in str(answer["lines"]), answer
        second = query(make(metadata(address, unnamed="integer")))
        assert "Order* order, u16 arg2" in second["scope"], second
        for kind in ("missing", "empty", "reference", "register", "stack", "parameter", "local"):
            assert "DWARF" not in str(query(make(metadata(address, unnamed=kind)))), kind
    for mode in ("ordinary", "alias", "floating", "mixed"):
        data = matrix_budget_record(mode)
        name = "((Detail*)order)->checksum" if mode == "alias" else "order->c15.value15"
        tail = query(data)
        assert f"return {name}" in str(tail["lines"]), (mode, tail)
        # Query both prototype-cache orders in fresh sessions, including
        # an identical access without the function-local cast in alias mode.
        for first, second in ((0x1020, 0x1030), (0x1030, 0x1020)):
            cmds = "".join(f"fields {ip:x}\n" for ip in (first, second, 0x1040, first))
            output = subprocess.check_output([exe, path, "--json=v1", "--session=full"], env=env, input=cmds.encode(), timeout=30)
            a, b, control, again = map(json.loads, output.splitlines())
            assert a == again, (mode, a, again)
            last, matrix = (a, b) if first == 0x1020 else (b, a)
            offset = {"ordinary": 522, "alias": 522, "floating": 1034, "mixed": 1042}[mode]
            assert last["lines"] == [{"rva": 0x1020, "at": "0x1020", "text": f"{name} +{offset:#x} read16"}], (mode, last)
            if mode == "floating":
                # At 256 ordinary + 128 floating leaves, only the new matrix
                # name is omitted to preserve the original total limit.
                expected = "order+0x8 read16 zero-extended to 32"
                other = "order->bank7.value15 +0x208 read32"
            else:
                expected = "order->data[1][1] +0x8 read16"
                # At 127 floats only the earliest of two matrices fits.
                raw = {"ordinary": 524, "alias": 522, "mixed": 20}[mode]
                other = f"order+{raw:#x} read16 zero-extended to 32"
            assert matrix["lines"] == [{"rva": 0x1030, "at": "0x1030", "text": expected}], (mode, matrix)
            assert control["lines"] == [{"rva": 0x1040, "at": "0x1040", "text": other}], (mode, control)
    for legacy in (False, True):
        data = array_record(legacy=legacy)
        answer = query(data)
        assert "return order->line.data[2]" in str(answer["lines"]), answer
        assert query(data, "--fields=1020")["lines"] == [
            {"rva": 0x1020, "text": "order->line.data[2] +0xe read16"}]
    for count in (1, 1 << 24):
        answer = query(array_record(count=count, offset=2*(count-1)))
        assert f"order->line.data[{count-1}]" in str(answer["lines"]), answer
    for params in ({"width": 1}, {"width": 4}, {"offset": 3}, {"offset": 8},
                   {"count": 0}, {"count": 0xffffffff}):
        assert "line.data" not in str(query(array_record(**params))), params
    for issue in ("flexible", "dynamic", "one_based", "fortran", "multi", "stride",
                  "bit_stride", "vector", "wrong_size", "conflicting"):
        assert "line.data" not in str(query(array_record(issue=issue))), issue
    assert "order->line.id" in str(query(array_record(issue="flexible", offset=-2)))
    assert "order->line.data[2]" in str(query(array_record(issue="explicit_zero")))

    # Same record offsets and physical read as the GCC C17 rank-2 oracle.
    matrix = array_record(dimensions=(2, 2))
    scalar_twin = array_record(scalar_twin=True)
    bare = array_record(dimensions=(2, 2), untyped=True)
    # Preserve the exact GCC MOVZX/RET; padding beyond RET is not a read.
    movzx_ret = bytes.fromhex("0f b7 47 0e c3")
    for candidate in (matrix, scalar_twin, bare):
        candidate[0x220:0x229] = movzx_ret + b"\x90"*4
    matrix_body = query(matrix)
    assert "return order->line.data[1][0]" in str(matrix_body["lines"]), matrix_body
    assert matrix_body["lines"][0]["rva"] == 0x1020, matrix_body
    assert query(matrix, "--fields=1020")["lines"] == [
        {"rva": 0x1020, "text": "order->line.data[1][0] +0xe read16"}]
    scalar_body = query(scalar_twin)
    assert "return order->line.value" in str(scalar_body["lines"]), scalar_body
    assert "line.data" not in str(scalar_body["lines"]), scalar_body
    bare_body = query(bare)
    assert "order->line" not in str(bare_body["lines"]), bare_body
    machine = query(bare, "--asm=func:1020")["lines"]
    assert [row["rva"] for row in machine] == [0x1020, 0x1024], machine
    for candidate in (matrix, scalar_twin):
        assert query(candidate, "--asm=func:1020")["lines"] == machine
    # The same six cells and the same read at +0x10 have different column
    # numbers. A flat index or a hard-wired zero column must fail here.
    pair = []
    for shape, delta, indices in (((2, 3), 6, "[1][0]"), ((3, 2), 6, "[1][1]"),
                                  ((2, 3), 10, "[1][2]")):
        sample = array_record(count=6, dimensions=shape, offset=delta, ordering=0)
        field = "order->line.data" + indices
        shown = query(sample)
        assert shown["lines"] == [{"rva": 0x1020, "text": "return " + field}], shown
        assert query(sample, "--fields=1020")["lines"] == [
            {"rva": 0x1020, "text": f"{field} +0x{10 + delta:x} read16"}]
        raw = query(sample, "--asm=func:1020")["lines"]
        assert [row["rva"] for row in raw] == [0x1020, 0x1027], raw
        if delta == 6:
            pair.append((sample[0x220:0x229], raw))
    assert pair[0] == pair[1], pair

    # A signed short read as unsigned before addition. For -1 the result
    # is 65542, not 6. The conversion belongs on the cell, not the sum.
    added = bytes.fromhex("0f b7 47 10 83 c0 07 c3")
    matrix = array_record(count=6, dimensions=(2, 3), offset=6, signed_body=added)
    expected = "return u16(order->line.data[1][0]) + 7"
    assert query(matrix)["lines"] == [{"rva": 0x1020, "text": expected}]
    assert query(matrix, "--fields=1020")["lines"] == [
        {"rva": 0x1020, "text": "order->line.data[1][0] +0x10 read16"}]
    asm = query(matrix, "--asm=func:1020")["lines"]
    assert [row["rva"] for row in asm] == [0x1020, 0x1024, 0x1027], asm
    bare = array_record(count=6, dimensions=(2, 3), offset=6, signed_body=added, untyped=True)
    assert query(bare, "--asm=func:1020")["lines"] == asm
    getter = bytes.fromhex("0f b7 47 10 c3")
    for params, member in (({}, "data[3]"), ({"scalar_twin": True}, "value")):
        existing = array_record(count=6, offset=6, signed_body=getter, **params)
        assert query(existing)["lines"] == [{"rva": 0x1020, "text": f"return u16(order->line.{member})"}]

    # +0x12..+0x15 covers exactly the last two u16s. It is in bounds,
    # but a single 32-bit machine read cannot be named as either element.
    across = array_record(count=6, dimensions=(2, 3), offset=8, width=4, ordering=0)
    plain = query(across)
    assert plain["lines"] and "line.data" not in str(plain["lines"]), plain
    assert query(across, "--fields=1020")["lines"] == [
        {"rva": 0x1020, "text": "order+0x12 read32"}]
    raw = query(across, "--asm=func:1020")["lines"]
    assert [row["rva"] for row in raw] == [0x1020, 0x1026], raw
    for negative in (
        {"dimensions": (2, 2, 2), "count": 8}, {"dimensions": (2, 0)},
        {"dimensions": (65536, 65536)}, {"dimensions": (65535, 65536)},
        {"dimensions": (2, 3)}, {"ordering": 1}, {"ordering": 2},
        {"issue": "second_dynamic"}, {"issue": "second_one_based"},
        {"issue": "explicit_zero"}, {"issue": "stride"}, {"issue": "wrong_size"},
        {"offset": 3}, {"offset": 8}, {"width": 1}, {"width": 4},
    ):
        missed = query(array_record(**({"dimensions": (2, 2)} | negative)))
        assert "line.data" not in str(missed["lines"]), (negative, missed)

    for size, legacy in ((4, False), (8, True)):
        data = array_record(legacy=legacy, width=size, fp=size, offset=size)
        assert f"bits{8*size}(order->line.data[1])" in str(query(data)["lines"])
        assert "order->line.data[1]" in str(query(data, "--fields=1020")["lines"])
        start = 0x420 if legacy else 0x220
        prefix = 0xf3 if size == 4 else 0xf2
        field = "order->line.data[1]"
        lane = f"xmm0.f{8*size}"
        for op, expr in ((0x10, "xmm0 = {"+field+(",0,0,0}" if size == 4 else ",0}")),
                         (0x11, field+" = "+lane), (0x58, lane+" += "+field)):
            data[start:start+9] = bytes([prefix, 0x0f, op, 0x41 if legacy else 0x47,
                                         10+size, 0x31, 0xc0, 0x90, 0xc3])
            full = query(data, "--explain=1020", "--detail=full")
            assert expr in str(full["lines"]) and "bits" not in str(full["lines"]), full
    for fp, width, offset in ((2, 2, 2), (8, 4, 4), (4, 8, 0), (4, 4, 2)):
        assert "line.data" not in str(query(array_record(fp=fp, width=width, offset=offset)))
    for kind in ("legacy", "index", "direct"):
        answer = query(cast_record(kind))
        assert "DWARF u16 add_tax(Order* order)" in answer["scope"], answer
        assert "return ((Detail*)order)->tax" in answer["lines"][0]["text"], answer
        fields = query(cast_record(kind), "--fields=1020")
        assert fields["lines"] == [{"rva": 0x1024, "text": "((Detail*)order)->tax +0x6 read16"}], fields
        for issue in ("short", "late", "entry_value", "truncated", "other_reg", "abi", "ambiguous"):
            answer = query(cast_record(kind, issue))
            assert "DWARF u16 add_tax(Order* order)" in answer["scope"], (kind, issue, answer)
            assert "->tax" not in str(answer) and "Detail" not in str(answer), (kind, issue, answer)

        local = cast_record(kind, local=True)
        for mode in ("explain", "explain detail=full"):
            answer = query(local, *view_args(mode, "1020"))
            assert "mem16[&line->tax]++" in str(answer["lines"]), answer
        asm = query(local, "--asm=func:1020")
        assert "line->" not in str(asm) and "rax" in str(asm), asm
        for issue in ("short", "late", "entry_value", "truncated", "other_reg", "ambiguous", "collision", "scalar"):
            answer = query(cast_record(kind, issue, local=True))
            assert "DWARF u16 add_tax(Order* order)" in answer["scope"], (kind, issue, answer)
            assert "->tax" not in str(answer), (kind, issue, answer)

    data = stack_record()
    answer = query(data)
    assert "draft.fee=cents" in str(answer["lines"]), answer
    assert "mem32[&draft.fee]" in str(query(data, "--explain=1020", "--detail=full")["lines"])
    assert "draft" not in str(query(data, "--asm=func:1020"))
    assert "draft=cents" in str(query(stack_record("scalar"))["lines"])
    narrow = query(stack_record("narrow"))
    assert str(narrow["lines"]).count("draft.fee") == 1, narrow
    for issue in ("rbp", "cfa", "below", "past", "short", "piece", "overlap", "ambiguous", "unbalanced"):
        answer = query(stack_record(issue))
        assert "DWARF u32 add_tax(u32 cents)" in answer["scope"], (issue, answer)
        assert "draft" not in str(answer["lines"]) and "other" not in str(answer["lines"]), (issue, answer)

    for cfi in (False, True):
        for conflict in ("spill", "nested"):
            answer = query(stack_record(conflict, cfi=cfi))
            assert "DWARF" in answer["scope"] and "draft" not in str(answer["lines"]), answer
    for intervals in (None, [(4, 6)], [(4, 3), (7, 3)]):
        answer = query(stack_record(cfi=True, intervals=intervals))
        assert str(answer["lines"]).count("draft.fee") == 2, (intervals, answer)
    partial = query(stack_record(cfi=True, intervals=[(4, 3), (8, 2)]))
    assert str(partial["lines"]).count("draft.fee") == 1, partial
    for intervals in ([], [(5, 4)], [(4, 3), (6, 4)], [(4, 12)]):
        assert "draft" not in str(query(stack_record(cfi=True, intervals=intervals))["lines"])
    # Contradictory index, register, allocation and instruction boundaries.
    for pos, byte in ((0x320, 2), (0x352, 6), (0x353, 16), (0x364, 14), (0x369, 0x43),
                      (0x36a, 0x0d), (0x36b, 24), (0x36c, 0x49), (0x36e, 16), (0x36f, 0x0b)):
        data = stack_record(cfi=True)
        data[pos] = byte
        answer = query(data)
        assert "draft" not in str(answer["lines"]), (pos, answer)

    data = stack_record(cfi=True, win=True)
    answer = query(data)
    assert "draft.fee=cents" in str(answer["lines"]), answer
    assert "draft" not in str(query(data, "--asm=func:1020"))
    for issue in ("missing", "duplicate", "spill", "nested"):
        answer = query(stack_record(issue, cfi=True, win=True))
        assert "DWARF" in answer["scope"] and "draft" not in str(answer["lines"]), answer
    # Contradictory .pdata, .xdata, instruction, CIE and FDE evidence.
    for pos, byte in ((0x624, 0x32), (0x660, 0x21), (0x664, 4), (0x665, 0x22),
                      (0x667, 0x60), (0x42f, 0x5e), (0xc0e, 6), (0xc1c, 8),
                      (0xc28, 16), (0xc34, 3), (0xc37, 24), (0xc3e, 16)):
        data = stack_record(cfi=True, win=True)
        data[pos] = byte
        answer = query(data)
        assert "DWARF" in answer["scope"] and "draft" not in str(answer["lines"]), (pos, answer)
    for case in (None, "abstract", "origin_only", "nonempty", "inherited", "vptr", "clang_vptr"):
        answer = query(method(case))
        assert "DWARF u32 compare(Invoice* this, Invoice& rhs)" in answer["scope"], answer
        assert "this->subtotal - rhs.subtotal" in str(answer["lines"]), answer
    # A matched operator is local evidence. A return hint may survive
    # when the complete declaration is unavailable.
    for win in (False, True):
        answer = query(method("op_equal", win), "--fields=1020")
        assert "DWARF bool operator==(Invoice* this, Invoice& rhs)" in answer["scope"], answer
        assert "this->subtotal" in str(answer["lines"]) and "rhs.subtotal" in str(answer["lines"]), answer
        answer = query(method("op_assign", win))
        assert "DWARF Invoice& operator=(Invoice* this, Invoice& rhs)" in answer["scope"], answer
    for case in ("slot", "identity", "arity", "ptr"):
        answer = query(method("op_"+case, win=True), "--fields=1020")
        assert "operator" not in answer["scope"] and "subtotal" not in str(answer["lines"]), (case, answer)
    for case in ("slot", "identity", "arity", "ptr", "result", "space", "ctrl", "other"):
        answer = query(method("op_"+case), "--fields=1020")
        assert "operator" not in answer["scope"] and "subtotal" not in str(answer["lines"]), (case, answer)
    vptr_read = method("vptr")
    vptr_read[0x222] = 0
    storage = query(vptr_read, "--fields=1020")
    assert storage["lines"][0]["text"] == "this+0x0 read32" and "_vptr" not in str(storage), storage
    for issue in ("rvalue", "virtual", "bad_object", "explicit", "abi", "reference_abi", "signature",
                  "nonzero", "multiple", "cycle", "shadow", "overlap", "too_large",
                  "origin_wrong_decl", "origin_wrong_abstract", "origin_spec_arg", "origin_omitted", "origin_abi",
                  "wrong_owner", "wrong_type", "wrong_offset"):
        answer = query(method(issue))
        assert "DWARF" not in str(answer) and "subtotal" not in str(answer), (issue, answer)
    assert "DWARF" not in str(query(with_elf(metadata(va+1))))
    assert "DWARF" not in str(query(with_elf({})))

    # When Clang omits the index, every small compilation unit participates
    # in the uniqueness and overlap checks, regardless of its file order.
    for delta in (0, -4, 4, 16):
        sections = metadata(va)
        sections[".debug_info"] += metadata(va+delta)[".debug_info"]
        answer = query(with_elf(sections))
        assert ("DWARF" in answer["scope"]) == (delta == 16), answer

    declarations = root / "billing.dfa"
    declarations.write_text("1020 u16 rate(Invoice* bill)\nInvoice+8 Line* item\nLine+6 u16 fee\n")
    override = query(packed_win64(), "--explain=1020", "--project="+str(declarations))
    assert "Point" not in override["scope"] and "DWARF" not in override["scope"], override
    override = query(hidden_result(win=True), "--explain=1020", "--project="+str(declarations))
    assert "sret" not in str(override) and "DWARF" not in override["scope"], override
    override = query(linked_call("positions", "f32"), "--explain=1020", "--project="+str(declarations))
    assert "DWARF" not in str(override) and "f32" not in str(override), override
    answer = query(with_elf(metadata(va)), "--explain=1020", "--project="+str(declarations))
    assert "bill->item->fee" in str(answer) and "DWARF" not in str(answer), answer
    answer = query(with_elf(metadata(va, issue="enum_clang")), "--explain=1020", "--project="+str(declarations))
    assert "bill->item->fee" in str(answer) and "DWARF" not in str(answer), answer

    # A CU may follow megabytes of unrelated data. Use its address index
    # when present and avoid an unbounded walk when the index is absent.
    sections = metadata(va)
    skip = 5 << 20
    sections[".debug_info"] = bytes(skip) + sections[".debug_info"]
    assert "DWARF" not in str(query(with_elf(sections)))
    sections[".debug_aranges"] = struct.pack("<IHIBB4xQQQQ", 44, 2, skip, 8, 0, va, 9, 0, 0)
    assert "order->line->tax" in str(query(with_elf(sections)))
    sections[".debug_aranges"] += struct.pack("<IHIBB4xQQQQ", 44, 2, 0, 8, 0, va, 9, 0, 0)
    assert "DWARF" not in str(query(with_elf(sections)))
    for coverage in ("pc", "legacy", "index", "offset"):
        answer = query(with_elf(large_units(va, coverage)))
        assert "order->line->tax" in str(answer), (coverage, answer)
    assert "DWARF" not in str(query(with_elf(large_units(va, "pc", conflict=True))))
    # A mixed link can include .debug_aranges for only the GCC unit. A
    # later Clang unit can provide its own independent range information.
    mixed = large_units(va, "index")
    mixed[".debug_aranges"] = struct.pack("<IHIBB4xQQQQ", 44, 2, 0, 8, 0, va+16, 6, 0, 0)
    assert "order->line->tax" in str(query(with_elf(mixed)))
    target = metadata(va, coverage="pc")
    target[".debug_aranges"] = struct.pack("<IHIBB4xQQQQ", 44, 2, 0, 8, 0, va+16, 6, 0, 0)
    assert "DWARF" not in str(query(with_elf(target)))
    broken = large_units(va, "index")
    broken[".debug_rnglists"] = broken[".debug_rnglists"][:-1]
    assert "DWARF" not in str(query(with_elf(broken)))


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(sys.argv[1]).resolve(), Path(tmp))
