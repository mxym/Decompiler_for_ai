"""Read compiler-independent MSF 7 fixtures through the public CLI."""
import json
import os
from pathlib import Path
from struct import pack, pack_into, unpack_from
import subprocess
import sys
import tempfile

from test_native_query import program


GUID = bytes.fromhex("21 32 43 54 65 76 87 98 a9 ba cb dc ed fe 0f 10")
AGE = 3
BODIES = [
    bytes.fromhex("8b 41 08 0f af 41 0c 2b 41 10 c3"),
    bytes.fromhex("48 8b 01 0f b7 40 04 c3"),
    bytes.fromhex("01 51 14 c7 41 18 03 00 00 00 c3"),
    bytes.fromhex("0f b7 41 08 c3"),  # narrower access than the declared quantity
    bytes.fromhex("8b 41 08 c3"),     # no corresponding procedure
    bytes.fromhex("48 8b 11 8a 42 06 c3"),
    bytes.fromhex("48 8b 11 66 8b 42 04 c3"),
    bytes.fromhex("48 8b 11 8a 42 06 c3"),  # AL alone cannot supply AX
    bytes.fromhex("48 8b 01 66 8b 40 04 c3"),  # declared low byte of a word
    bytes.fromhex("0f b7 41 28 c3"),  # embedded header.totals.fee
    bytes.fromhex("48 8b 41 30 0f b7 40 04 c3"),  # embedded header, pointer buyer
    bytes.fromhex("8b 41 1c c3"),  # reads storage shared by two bit fields
    bytes.fromhex("41 8b 40 08 41 2b 41 0c 03 44 24 28 c3"),  # R8, R9 and fifth argument
    bytes.fromhex("48 8b 01 8b 40 08 c3"),  # Invoice** has an extra indirection
    bytes.fromhex("48 8b 41 38 c3"),  # named union, complete storage
    bytes.fromhex("8b 41 38 c3"),  # only the low half of the union
    bytes.fromhex("8a 41 40 c3"),  # bool in AL
    bytes.fromhex("48 8b 01 c3"),  # opaque union pointer
    bytes.fromhex("48 8b 41 50 c3"),  # second half of a 16-byte slot
    bytes.fromhex("48 8b 41 3c c3"),  # crosses separate members
    bytes.fromhex("8b 41 08 03 42 0c c3"),  # Invoice& plus Invoice*
    bytes.fromhex("0f b7 41 2e c3"),  # header.rates[1]
    bytes.fromhex("0f b7 41 2c c3"),  # header.rates[0]
    bytes.fromhex("0f b7 41 2d c3"),  # straddles two elements
    bytes.fromhex("8b 41 2c c3"),     # combines two elements
    bytes.fromhex("0f b6 41 2e c3"),  # half an element
    bytes.fromhex("0f b7 41 30 c3"),  # one past the array
    bytes.fromhex("48 83 ec 28 89 14 24 8b 04 24 48 83 c4 28 c3"),  # local post
]


def image(path, decorated=None):
    data, starts = program(BODIES)
    assert starts == list(range(0x1000, 0x1000 + 16*len(BODIES), 16))
    sh = 0x98 + 240 + 40
    length, rva, _, raw = unpack_from("<IIII", data, sh + 8)
    assert raw + length == len(data)
    cv = b"RSDS" + GUID + pack("<I", AGE) + str(path).encode() + b"\0"
    data += pack("<IIHHIIII", 0, 0, 0, 0, 2, len(cv), rva+length+28, raw+length+28) + cv
    pack_into("<II", data, 0x98+112+6*8, rva+length, 28)
    if decorated:
        # A typed caller forwards its own pointer to two parameters of mix.
        data[512:523] = bytes.fromhex("48 89 ca e8 38 01 00 00 90 90 c3")
        export = rva + len(data) - raw
        directory = bytes(16) + pack("<IIIIII", 1, 1, 1, export+40, export+44, export+48)
        directory += pack("<IIH", 0x1140, export+50, 0) + decorated + b"\0"
        pack_into("<II", data, 0x98+112, export, len(directory))
        data += directory
    pack_into("<III", data, sh+8, len(data)-raw, rva, len(data)-raw)
    return data


def record(kind, payload=b""):
    payload += bytes(-len(payload) % 4)
    return pack("<HH", len(payload)+2, kind) + payload


def invoice_type(method):
    if method.startswith("dtor_spec"):
        return b"orders::Invoice<Rate>"
    if not method.startswith("spec_"):
        return b"orders::Invoice"
    arg = {"spec_size": b"32", "spec_space": b" Rate", "spec_nested": b"Box<Rate>",
           "spec_extra": b"Rate,Fee", "spec_control": b"Rate\nnext", "spec_empty": b"",
           "spec_number": b"032", "spec_scope": b"sales::::Rate"}.get(method, b"sales::Rate")
    return b"orders::Invoice<" + arg + b">"


def types(pointer=0x1000c, customer=b"Customer", callback=0x2009, storage=b"code", union=b"Code",
          reference=0x1002c, referent=0x2006, array_kind=0x1503, element=0x21, index=0x23, extent=4,
          method=None, enum_base=None, enum_flags=0, enum_list=0x202d, zero_return=None, result_type=0x75,
          part_fields=0x2022, floating=False, inherit=None, distant=None, overlap=None,
          row_bytes=None, row_index=0x23, row_kind=0x1503, matrix_issue=None):
    def member(name, tid, offset):
        data = pack("<HHIH", 0x150d, 3, tid, offset) + name + b"\0"
        return data + bytes(range(0xf0 + (-len(data) % 4), 0xf0, -1))

    def struct(name, count=0, fields=0, size=0):
        data = pack("<HHIIIH", count, 0 if fields else 0x80, fields, 0, 0, size)
        return record(0x1505, data + name + b"\0")

    # The requested types are beyond the first 4096 records. Seek via
    # the hash stream's second (type index, byte offset) checkpoint.
    first = record(0x1201, bytes(4)) * 4096
    quantity = 0x75 if enum_base is None else 0x202c
    fields = b"".join([member(b"buyer", 0x2003, 0), member(b"quantity", quantity, 8),
                       member(b"price", 0x40 if floating else 0x75, 12), member(b"rebate", 0x75, 16),
                       member(b"paid", 0x75, 20), member(b"state", 0x75, 24),
                       member(b"verified", 0x200e, 28), member(b"active", 0x200f, 28),
                       member(b"header", 0x2013, 32), member(storage, 0x41 if floating else 0x201c, 56),
                       member(b"ready", 0x30, 64), member(b"wide", 0x2025, 72)])
    items = [
        record(0x1203, member(b"tier", 0x21, 4) + member(b"month", 0x10, 6)),
        struct(customer, 2, 0x2000, 8),
        struct(b"Customer"), record(0x1002, pack("<II", 0x2002, pointer)),
        record(0x1203, fields), struct(b"Invoice", 12, 0x2004, 88), struct(b"Invoice"),
        record(0x1002, pack("<II", 0x2006, 0x1000c)),
        record(0x1201, pack("<II", 1, 0x2007)),
        record(0x1008, pack("<IHHI", quantity, 0, 1, 0x2008)),
        record(0x1201, pack("<III", 2, 0x2007, 0x75)),
        record(0x1008, pack("<IHHI", 3, 0, 2, 0x200a)),
        record(0x1008, pack("<IHHI", 0x10, 0, 1, 0x2008)),
        record(0x1008, pack("<IHHI", 0x21, 0, 1, 0x2008)),
        record(0x1205, pack("<IBB", 0x75, 1, 0)), record(0x1205, pack("<IBB", 0x75, 1, 1)),
        record(0x1203, member(b"amount", 0x75, 0) + member(b"fee", 0x21, 4)),
        struct(b"Totals", 2, 0x2010, 8),
        record(0x1203, member(b"id", 0x75, 0) + member(b"totals", 0x2011, 4) +
               member(b"rates", 0x2029, 12) + member(b"buyer", 0x2003, 16)),
        struct(b"Header", 4, 0x2012, 24),
        record(0x1002, pack("<II", 0x2007, 0x1000c)),  # Invoice**
        record(0x1002, pack("<II", callback, 0x1000c)),
        record(0x1201, pack("<6I", 5, 0x2015, 0x2014, 0x2007, 0x2007, 0x75)),
        record(0x1008, pack("<IHHI", 0x75, 0, 5, 0x2016)),
        record(0x1201, pack("<II", 1, 0x2014)),
        record(0x1008, pack("<IHHI", 0x75, 0, 1, 0x2018)),
        record(0x1203, member(b"id", 0x77, 0) + member(b"ptr", 0x603, 0)),
        record(0x1506, pack("<HHIH", 2, 0, 0x201a, 8) + union + b"\0"),
        record(0x1506, pack("<HHIH", 0, 0x80, 0, 0) + b"Code\0"),
        record(0x1002, pack("<II", 0x201c, 0x1000c)),
        record(0x1201, pack("<II", 1, 0x201d)),
        record(0x1008, pack("<IHHI", 0x77, 0, 1, 0x201e)),
        record(0x1008, pack("<IHHI", 0x77, 0, 1, 0x2008)),
        record(0x1008, pack("<IHHI", 0x30, 0, 1, 0x2008)),
        record(0x1203, member(b"low", 0x77, 0) + member(b"high", 0x77, 8)),
        struct(b"Parts", 2, part_fields, 16),
        record(0x1203, member(b"parts", 0x2023, 0) + member(b"value", 0x77, 0)),
        record(0x1506, pack("<HHIH", 2, 0, 0x2024, 16) + b"Wide\0"),
        record(0x1002, pack("<II", referent, reference)),
        record(0x1201, pack("<III", 2, 0x2026, 0x2007)),
        record(0x1008, pack("<IHHI", 0x75, 0, 2, 0x2027)),
        record(array_kind, pack("<IIH", 0x202a, index, extent) + b"\0"),
        record(0x1001, pack("<IH", element, 1)),  # const element
        record(0x1503, pack("<IIH", 0x21, 0x23, 2) + b"\0"),  # nested dimension
    ]
    if row_bytes is not None:
        # Same +0x2e read16: an independent scalar at +14, or the fourth
        # u16 in a matrix starting at Header+8. Header starts at Invoice+32.
        tail = (member(b"value", 0x21, 14) if matrix_issue == "scalar"
                else member(b"rates", 0x2029, 8))
        if matrix_issue == "partial":
            tail += pack("<HH", 0x7777, 0)
        items[0x12] = record(0x1203, member(b"id", 0x75, 0) + tail)
        items[0x13] = struct(b"Header", 2, 0x2012, 24)

        def dimension(kind, target, idx, size):
            stride = pack("<I", 8) if kind == 0x1516 else b""
            return record(kind, pack("<II", target, idx) + stride + pack("<H", size) + b"\0")

        if matrix_issue in ("modifier", "alias", "rank3"):
            if matrix_issue == "alias":
                items[0x2a] = record(0x150a, pack("<I", element) + b"Cell\0")
            if matrix_issue == "rank3":
                items[0x2a] = dimension(0x1503, element, index, 2)
            element = 0x202a
        items[0x29] = dimension(array_kind, 0x202b, index, extent)
        items[0x2b] = dimension(row_kind, element, row_index, row_bytes)
        if matrix_issue == "dynamic":
            # LF_DIMVARU: one variable upper bound, no symbol (T_VOID).
            items[0x2a] = record(0x1209, pack("<III", 1, row_index, 3))
            items[0x2b] = record(0x1508, pack("<II", element, 0x202a) + b"\0")
    if method:
        # The this pointer is separate from LF_ARGLIST in LF_MFUNCTION.
        static = method in ("static", "free", "plain", "spurious_this")
        args = [0x202e]*2 if static else [0x2033 if method == "separate" else 0x202e]
        if method == "floating":
            args = [0x40]
        if method.startswith("mixed_"):
            args = [0x40, 0x75]
            if method.startswith("mixed_stack_"):
                args += [0x75, 0x75, 0x41]
        if method.startswith("op_"):
            args = [0x2034]
        self_type = 0 if static else 0x2007 if method == "wrong_type" else 0x202e
        flags = {"stdcall": 7, "hidden_result": 0x100}.get(method, 0)
        pointee = 0x202d
        if method.startswith("ctor_"):
            flags = {"ctor_virtual": 0x600, "ctor_hidden": 0x300, "ctor_plain": 0}.get(method, 0x200)
            pointee = 0x202d if method == "ctor_const" else 0x202c
            args = [0x75]
        if method.startswith("dtor_"):
            flags = {"dtor_plain": 0, "dtor_ctor": 0x200, "dtor_flags": 0x900}.get(method, 0x800)
            pointee = 0x202d if method == "dtor_const" else 0x202c
            args = [0x75] if method == "dtor_delete" else []
            if method == "dtor_static":
                self_type = 0
        if method.startswith("spec_"):
            args = [0x75]
            if method == "spec_size":
                pointee = 0x202c
            if method == "spec_receiver":
                pointee = 0x2032
            if method == "spec_static":
                self_type = 0
        if method.startswith("out_"):
            flags = 0 if method in ("out_plain", "out_direct", "out_no_flag") else 0x100
            args = [0x75]
            if method == "out_mixed":
                args += [0x41]
            if method.startswith("out_stack_"):
                args += [0x41, 0x75, 0x40]
            if method == "out_static":
                self_type = 0
            result_type = 0x2035
        items += [
            struct(invoice_type(method), 12, 0x2004, 88),
            record(0x1001, pack("<IH", 0x202c, 1)),  # const orders::Invoice
            record(0x1002, pack("<II", pointee, 0x1000c)),
            record(0x1201, pack("<I", len(args)) + b"".join(pack("<I", t) for t in args)),
            record(0x1008, pack("<IHHI", result_type, flags, len(args), 0x202f))
            if method in ("free", "plain", "out_free", "out_plain", "out_direct") else
            record(0x1009, pack("<IIIHHII", result_type, 0x202c, self_type, flags, len(args), 0x202f,
                                8 if method == "adjusted" else 0)),
            record(0x1203, member(b"balance", 0x75, 12)),
            struct(b"other::Invoice", 1, 0x2031, 16),
            record(0x1002, pack("<II", 0x2032, 0x1000c)),
        ]
        if method.startswith("op_"):
            items += [record(0x1002, pack("<II", 0x202c, 0x1002c))]  # orders::Invoice&
        if method.startswith("out_"):
            size = 8 if method in ("out_small", "out_direct") else 16
            offset = 2 if method == "out_overlap" else size//2
            items += [
                record(0x1203, member(b"amount", 0x75, 0) + member(b"tax", 0x75, offset)),
                struct(b"orders::Totals", 2, 0x2034, size),
            ]
    elif enum_base is not None:
        items += [
            record(0x1507, pack("<HHII", 1, enum_flags, enum_base, enum_list) + b"Quantity\0"),
            record(0x1203, pack("<HHH", 0x1502, 3, 1) + b"Single\0"),
        ]
    if zero_return is not None:
        assert len(items) == 0x2c
        items += [record(0x1201, pack("<I", 0)),
                  record(0x1008, pack("<IHHI", zero_return, 0, 0, 0x202c))]
    if inherit:
        assert method == "instance" and not floating
        split = fields.index(member(storage, 0x201c, 56))
        parent = 0x2000 + len(items) + 1
        items += [record(0x1203, fields[:split]),
                  struct(b"orders::Base", 9, parent-1, 64 if inherit == "overlap" else 56)]
        target = {"recursive": 0x202c, "unknown": 0x3000}.get(inherit, parent)
        bases = pack("<HHIH", 0x1400, 3, target, 8 if inherit == "adjust" else 0) + b"\xf2\xf1"
        own = fields[split:]
        if inherit == "multiple":
            bases += bases
        elif inherit == "virtual":
            bases = pack("<HHIIHH", 0x1401, 3, parent, 0x2007, 0, 4)
        elif inherit == "hidden":
            own = own.replace(member(b"ready", 0x30, 64), member(b"header", 0x30, 64))
            own += pack("<HHI", 0x150e, 3, 0x75) + b"quantity\0\xf3\xf2\xf1"
        elif inherit == "partial":
            own += pack("<HH", 0x7777, 0)
        items[4] = record(0x1203, bases + own)
        count = 4 + int(inherit in ("multiple", "hidden", "partial"))
        items[5] = struct(b"Invoice", count, 0x2004, 88)
        items[0x2c] = struct(b"orders::Invoice", count, 0x2004, 88)
    if overlap == "customer":
        items[0] = record(0x1203, member(b"tier", 0x21, 4) + member(b"ratio", 0x40, 4))
    if overlap == "invoice":
        items[4] = record(0x1203, fields.replace(member(b"price", 0x75, 12), member(b"price", 0x75, 8)))
    if distant:
        # Put the Customer definition 4098 type indices before its
        # declaration. A second, incompatible layout must veto both.
        dummy = record(0x1201, bytes(4))
        definition = items[1]
        if distant == "conflict":
            definition = struct(customer, 2, 0x2000, 16)
        else:
            items[1] = dummy
        if distant == "identity":
            definition = record(0x1505, pack("<HHIIIH", 2, 0x200, 0x2000, 0, 0, 8) +
                                customer + b"\0.?AUCustomer@other@@\0")
        first = definition + first[len(dummy):]
        if distant != "small":
            items += [dummy] * (131072 if distant == "large" else 4608)
    records = first + b"".join(items)
    hashes = bytearray(4 * (4096 + len(items)))
    # V1 buckets for full definitions in an MSVC-generated billing PDB.
    pack_into("<I", hashes, 4*4097, 0x2e265)
    pack_into("<I", hashes, 4*4101, 0x3c8b9)
    pack_into("<I", hashes, 4*(4096+0x1b), 0xbfe0)
    if distant:
        pack_into("<I", hashes, 0, 0x2e265)
        if distant == "crowded":
            for i in range(1, 130):
                pack_into("<I", hashes, 4*i, 0x2e265)
    hdr = pack("<IIIIIHHIIIIIIII", 20040203, 56, 0x1000, 0x2000+len(items), len(records),
               6, 0xffff, 4, 0x3ffff, 0, len(hashes), len(hashes), 16, 0, 0)
    return hdr+records, hashes+pack("<IIII", 0x1000, 0, 0x2000, len(first))


def symbols(method=None, compiler=b"", zero=False, stack=b"", indices=None):
    # The first S_GPROC32 straddles two nonadjacent pages.
    syms = pack("<I", 4) + record(0x1101, bytes(480)) + compiler
    functions = ((b"subtotal", 0x2009), (b"tier", 0x2009), (b"post", 0x200b), (b"narrow", 0x2009),
                 (b"", 0), (b"month", 0x200c), (b"level", 0x200d), (b"wrong", 0x200d), (b"low", 0x200c),
                 (b"fee", 0x2009), (b"rank", 0x2009), (b"flags", 0x2009),
                 (b"charge", 0x2017), (b"quantity", 0x2019), (b"code", 0x2020),
                 (b"partial", 0x2009), (b"ready", 0x2021), (b"raw_code", 0x201f),
                 (b"second", 0x2020), (b"crossing", 0x2020), (b"mix", 0x2028),
                 (b"last_rate", 0x2009), (b"first_rate", 0x2009), (b"unaligned", 0x2009),
                 (b"two_rates", 0x2009), (b"byte", 0x2009), (b"past", 0x2009), (b"local_post", 0x200b))
    assert len(functions) == len(BODIES)
    for i, (name, type_id) in enumerate(functions):
        if not name or (indices is not None and i not in indices):
            continue

        def proc(end):
            payload = pack("<IIIIIIIIHB", 0, end, 0, len(BODIES[i]), 0, 0, type_id, i*16, 1, 0)
            return record(0x1110, payload + name + b"\0")

        params = record(0x113e, pack("<IH", 0x2007, 1) + b"bill\0")
        if i == 0 and zero:
            type_id, params = 0x202d, b""
        if i == 2 or name == b"local_post":
            params += record(0x113e, pack("<IH", 0x75, 1) + b"cents\0")
        if name == b"local_post":
            params += stack
        if i == 3:
            # Unoptimized compilers can describe home slots with S_REGREL32.
            params = record(0x1111, pack("<IIH", 8, 0x2007, 335) + b"bill\0")
        if name == b"charge":
            names = ((0x2015, b"callback"), (0x2014, b"out"), (0x2007, b"first"),
                     (0x2007, b"second"), (0x75, b"revision"))
            params = b"".join(record(0x113e, pack("<IH", tid, 1) + arg + b"\0") for tid, arg in names)
        if name == b"quantity":
            params = record(0x113e, pack("<IH", 0x2014, 1) + b"out\0")
        if name == b"raw_code":
            params = record(0x113e, pack("<IH", 0x201d, 1) + b"slot\0")
        if name == b"mix":
            params = (record(0x113e, pack("<IH", 0x2026, 1) + b"sale\0") +
                      record(0x113e, pack("<IH", 0x2007, 1) + b"item\0"))
            if method:
                type_id = 0x2030
                name = {"wrong_class": b"other::Invoice::mix", "bad_name": b"orders::::Invoice::mix",
                        "constructor": b"orders::Invoice::Invoice", "free": b"orders::mix", "plain": b"mix",
                        "control": b"orders::Invoice::mix\nnext", "space": b"orders::Invoice::mix 1",
                        "bad_method": b"orders::Invoice::extra::mix"}.get(method, b"orders::Invoice::mix")
                first = b"sale" if method in ("static", "free", "plain", "missing_this") else b"this"
                local_type = 0x2007 if method in ("wrong_local", "wrong_type") else 0x202e
                item_type = 0x2033 if method == "separate" else 0x202e
                if method == "floating":
                    item_type = 0x40
                params = (record(0x113e, pack("<IH", local_type, 1) + first + b"\0") +
                          record(0x113e, pack("<IH", item_type, 1) + b"item\0"))
                if method == "unoptimized":
                    params = (record(0x1111, pack("<IIH", 8, 0x202e, 335) + b"this\0") +
                              record(0x1111, pack("<IIH", 16, 0x202e, 335) + b"item\0"))
                def location(reg, offset=0, gaps=b""):
                    return record(0x1141, pack("<HHIHH", reg, 0, i*16+offset, 1, 7-offset) + gaps)

                if method.startswith("dtor_"):
                    owner = invoice_type(method)
                    word = {"dtor_name": b"Order", "dtor_ctrl": b"Invoice\nnext",
                            "dtor_spec_wrong": b"Invoice<Tax>"}.get(method, owner.split(b"::")[-1])
                    name = owner + b"::~" + word
                    params = record(0x113e, pack("<IH", 0x202e, 1) + b"this\0")
                    if method != "dtor_missing":
                        params += location(331 if method == "dtor_slot" else 330)
                    if method == "dtor_delete":
                        params += record(0x113e, pack("<IH", 0x75, 1) + b"flags\0") + location(19)
                if method.startswith("out_"):
                    free = method in ("out_free", "out_plain", "out_direct")
                    instance = not free and method != "out_static"
                    name = b"orders::total" if free else b"orders::Invoice::total"
                    params = b""
                    if instance:
                        params += record(0x113e, pack("<IH", 0x202e, 1) + b"this\0")
                        params += location(331 if method == "out_receiver" else 330)
                    arg = b"sret" if method == "out_conflict" else b"units"
                    params += record(0x113e, pack("<IH", 0x75, 1) + arg + b"\0")
                    if method != "out_missing":
                        params += location(360 if instance and method != "out_slot" else 19)
                    if method == "out_mixed":
                        params += record(0x113e, pack("<IH", 0x41, 1) + b"rate\0") + location(197)
                    if method.startswith("out_stack_"):
                        case = method.removeprefix("out_stack_")
                        params += record(0x113e, pack("<IH", 0x41, 1) + b"rate\0")
                        params += location(196 if case == "register" else 197)
                        for offset, typ, arg in ((40, 0x75, b"bonus"), (48, 0x40, b"tax")):
                            params += record(0x113e, pack("<IH", typ, 1) + arg + b"\0")
                            params += record(0x1144, pack("<I", offset-8*(case == "frame")))
                            params += record(0x1145, pack("<HHIIHH", 335, 0, offset-8*(case == "entry"), i*16, 1, 1))
                        params += record(0x1012, bytes(22)+pack("<I", 1<<16))
                if method.startswith("spec_"):
                    owner = invoice_type("spec_size" if method == "spec_wrong" else method)
                    name = owner + (b"::Invoice" if method == "spec_ctor" else b"::total")
                    reg = 336 if method == "spec_slot" else 330
                    params = (record(0x113e, pack("<IH", 0x202e, 1) + b"this\0") + location(reg) +
                              record(0x113e, pack("<IH", 0x75, 1) + b"units\0") + location(19))
                if method.startswith("ctor_"):
                    if method != "ctor_name":
                        name = b"orders::Invoice::Invoice"
                    reg = 360 if method == "ctor_slot" else 19
                    receiver = b"" if method == "ctor_home_only" else location(330)
                    frame = b""
                    if method.startswith("ctor_home"):
                        offset = 16 if method == "ctor_home_slot" else 8
                        receiver += record(0x1144, pack("<I", offset)) * (2 if method == "ctor_home_twice" else 1)
                        flags = 0x20000 if method == "ctor_home_rbp" else 0x10000
                        if method != "ctor_home_missing":
                            frame = record(0x1012, pack("<IIIIIHI", 0, 0, 0, 0, 0, 0, flags))
                    params = (record(0x113e, pack("<IH", 0x202e, 1) + b"this\0") + receiver +
                              record(0x113e, pack("<IH", 0x75, 1) + b"units\0") + location(reg) + frame)
                if method.startswith("op_"):
                    owner = b"other" if method == "op_owner" else b"orders"
                    word = {"op_arity": b"!", "op_assign": b"=", "op_ptr": b"=",
                            "op_space": b"== bad", "op_ctrl": b"==\nnext"}.get(method, b"==")
                    name = owner + b"::Invoice::operator" + word
                    regs = b"" if method == "op_missing" else location(336 if method == "op_slot" else 331)
                    params = (record(0x113e, pack("<IH", 0x202e, 1) + b"this\0") + location(330) +
                              record(0x113e, pack("<IH", 0x2034, 1) + b"item\0") + regs)
                if method.startswith("mixed_"):
                    # The XMM1 scalar is in slot two. R8D stays in slot
                    # three even if the procedure does not read the float.
                    regs = location(166)
                    if method == "mixed_late":
                        regs = location(166, 1)
                    elif method == "mixed_gap":
                        regs = location(166, gaps=pack("<HH", 0, 1))
                    elif method == "mixed_wrong":
                        regs = location(162)
                    elif method == "mixed_conflict":
                        regs += location(170)
                    elif method == "mixed_missing":
                        regs = b""
                    scalar = 19 if method == "mixed_packed" else 360
                    params = (record(0x113e, pack("<IH", 0x202e, 1) + b"this\0") + location(330) +
                              record(0x113e, pack("<IH", 0x40, 1) + b"factor\0") + regs +
                              record(0x113e, pack("<IH", 0x75, 1) + b"units\0") + location(scalar))
                    if method.startswith("mixed_stack_"):
                        case = method.removeprefix("mixed_stack_")
                        params += record(0x113e, pack("<IH", 0x75, 1) + b"base\0")
                        if case != "no_register":
                            params += location(361)
                        params += record(0x1144, pack("<I", 24 if case == "wrong_home" else 32))
                        for offset, typ, arg in ((40, 0x75, b"tip"), (48, 0x41, b"rate")):
                            params += record(0x113e, pack("<IH", typ, 1) + arg + b"\0")
                            disp = 40 if case == "wrong_slot" else offset
                            entry = record(0x1145, pack("<HHIIHH", 334 if case == "rbp" else 335,
                                case == "flags", disp, i*16+(case == "late"), 1, 1))
                            if case == "range":
                                frame = record(0x1142, pack("<IIHH", offset, i*16, 1, 7))
                            else:
                                frame = record(0x1144, pack("<I", offset+8 if case == "wrong_frame" else offset))
                            if case != "no_frame_slot":
                                params += frame
                            if case != "no_entry":
                                params += entry * (2 if case == "conflict" else 1)
                            if case == "register":
                                params += location(330)
                        if case != "missing":
                            flags = 2 if case == "dynamic" else 1
                            params += record(0x1012, bytes(22)+pack("<I", flags<<16))
        syms += proc(len(syms) + len(proc(0)) + len(params)) + params + record(6)
    return syms


def publics(name, error=None):
    # S_PUB32 names can span a physical MSF page boundary.
    records = record(0x1101, bytes(484))
    offsets = []
    for pos in (0x100, 0x140, 0x170):
        if pos == 0x140:
            symbol = name
            if error == "address":
                pos += 1
        else:
            symbol = b"another"
            if error == "duplicate" and pos == 0x170:
                pos = 0x140
        offsets.append(len(records))
        records += record(0x110e, pack("<IIH", 0 if error == "flags" else 2, pos, 1) + symbol + b"\0")
    if error == "index":
        offsets[1] = len(records)
    h = pack("<IIII", 0xffffffff, 0xf12f091a, 24, 0) + bytes(24)
    table = pack("<II20x", len(h), 8 if error == "size" else 12) + h + pack("<III", *offsets)
    return table, records


def pdb(guid=GUID, age=AGE, dbi_age=AGE, public=None, stack=b"", second_compiler=None, **options):
    split = 0x16 if second_compiler is not None else len(BODIES)
    syms = symbols(options.get("method"), options.pop("compiler", b""),
                   options.get("zero_return") is not None, stack, range(split))
    tpi, hashes = types(**options)
    info = pack("<III", 20000404, 1, age) + guid
    modules = bytearray(64) + b"ld\0\0" + bytearray(64) + b"a\0b\0"
    pack_into("<HI", modules, 68+34, 5, len(syms))
    if second_compiler is not None:
        assert not public
        more = symbols(compiler=second_compiler, indices=range(split, len(BODIES)))
        modules += bytearray(64) + b"c\0d\0"
        pack_into("<HI", modules, 136+34, 7, len(more))
    contributions = pack("<I", 0xf12eba2d)
    for i, body in enumerate(BODIES):
        contributions += pack("<HHIIIHHII", 1, 0, i*16, len(body), 0x60000020, 1 + (i >= split), 0, 0, 0)
    dbi = bytearray(64)
    pack_into("<III", dbi, 0, 0xffffffff, 19990903, dbi_age)
    pack_into("<II", dbi, 24, len(modules), len(contributions))
    pack_into("<H", dbi, 58, 0x8664)
    if public:
        pack_into("<H2xH", dbi, 16, 7, 8)
    streams = [b"", info, tpi, dbi+modules+contributions, b"", syms, hashes]
    if public:
        streams.extend(public)
    if second_compiler is not None:
        streams.append(more)
    directory = pack("<I", len(streams)) + b"".join(pack("<I", len(s)) for s in streams)
    block = 4096 if options.get("distant") else 512
    pages = [bytearray(block) for _ in range(5)]
    for data in streams:
        for start in range(0, len(data), block):
            directory += pack("<I", len(pages))
            pages.extend((data[start:start+block].ljust(block, b"\0"), bytes(block)))
    assert len(directory) <= block
    pages[4][:len(directory)] = directory
    pack_into("<I", pages[3], 0, 4)
    pages[0][:32] = b"Microsoft C/C++ MSF 7.00\r\n\x1aDS\0\0\0"
    pack_into("<IIIIII", pages[0], 32, block, 1, len(pages), len(directory), 0, 3)
    return b"".join(pages)

def check(exe, root):
    folder = root / "账单"
    folder.mkdir()
    dll = folder / "books.dll"
    external = root / "records.pdb"
    local = folder / "books.pdb"
    other = folder / "records.pdb"
    dll.write_bytes(image(external.resolve()))
    external.write_bytes(pdb())
    env = dict(os.environ, DFA_CACHE=str(root / "cache"))

    def query(*args):
        raw = subprocess.check_output([exe, dll, *args, "--json=v1"], env=env, timeout=30)
        return json.loads(raw)

    def body(answer):
        return "\n".join(row["text"] for row in answer["lines"])

    assert query("--header")["pdb_path"] == str(external.resolve())
    strings = query("--header=paths")
    assert strings["pdb_path"] == str(external.resolve()) and strings["paths"] == []
    dll.write_bytes(image("bad\npath.pdb"))
    assert "pdb_path" not in query("--header")
    dll.write_bytes(image(external.resolve()))

    # Even an existing, matching absolute RSDS path outside the input
    # directory is ignored. A wrong GUID or either wrong age is ignored too.
    default = query("--explain=entry")
    raw = query("--asm=func:entry")
    raw_byte = query("--asm=func:1050")
    assert "return " not in body(query("--explain=1050", "--detail=full"))
    assert "return " not in body(query("--explain=1060", "--detail=full"))
    # A prior write to RAX can supply the other bits of a partial write.
    assert "0xffffffffffff0000" in body(query("--explain=1080", "--detail=full"))
    assert "PDB " not in default["scope"] and "arg1" in body(default)
    if os.name != "nt":
        local.symlink_to(external)
        assert query("--explain=entry") == default
        local.unlink()
    for data in (pdb(guid=bytes(16)), pdb(age=4), pdb(dbi_age=4), pdb()[:-1024]):
        local.write_bytes(data)
        assert query("--explain=entry") == default

    # Try the RSDS basename even if a stale same-stem PDB is present.
    other.write_bytes(pdb())
    subtotal = query("--explain=entry")
    assert "PDB u32 subtotal(Invoice* bill)" in subtotal["scope"]
    assert body(subtotal) == "return u32(bill->quantity * bill->price - bill->rebate)"
    assert query("--asm=func:entry") == raw
    assert "PDB " not in query("--explain=1040")["scope"]
    assert "PDB " not in query("--explain=1000", "--from=1003")["scope"]

    dll.write_bytes(image(r"X:\build\records.pdb"))
    assert query("--explain=entry") == subtotal
    local.write_bytes(other.read_bytes())
    other.unlink()
    cmd = b"explain 1010\nexplain 1020 1\nnext\nexplain 1030\nexplain 1000\n"
    answers = subprocess.check_output([exe, dll, "--json=v1", "--session=full"], input=cmd, env=env, timeout=30)
    nested, first, second, narrow, again = map(json.loads, answers.splitlines())
    assert again == subtotal
    assert body(nested) == "return bill->buyer->tier"
    assert "PDB void post(Invoice* bill, u32 cents)" in first["scope"]
    assert body(first) == "bill->paid += cents" and body(second) == "bill->state = 3"
    assert second["lines"][0]["rva"] == 0x1023
    assert "PDB u32 narrow(Invoice* bill)" in narrow["scope"]
    assert body(narrow) == "return mem16[bill + 8]"
    byte = query("--explain=1050")
    word = query("--explain=1060")
    assert body(byte) == "return bill->buyer->month" and "AL result" in byte["scope"]
    assert body(word) == "return bill->buyer->tier" and "AX result" in word["scope"]
    assert "return " not in body(query("--explain=1070", "--detail=full"))
    assert body(query("--explain=1080")) == "return u8(bill->buyer->tier)"
    assert raw_byte == query("--asm=func:1050") and "mov al, [rdx+0x06]" in body(raw_byte)
    assert body(query("--explain=1090")) == "return bill->header.totals.fee"
    assert body(query("--explain=10a0")) == "return bill->header.buyer->tier"
    assert body(query("--explain=10b0")) == "return mem32[bill + 28]"
    charge = query("--explain=10c0")
    assert "PDB u32 charge(fn* callback, Invoice** out, Invoice* first, Invoice* second, u32 revision)" in charge["scope"]
    assert body(charge) == "return u32(first->quantity - second->price + revision)"
    quantity = query("--explain=10d0")
    assert "PDB u32 quantity(Invoice** out)" in quantity["scope"]
    assert body(quantity) == "return mem32[mem64[out] + 8]"
    assert body(query("--explain=10e0")) == "return bits64(bill->code)"
    assert body(query("--explain=10f0")) == "return mem32[&bill->code]"
    assert body(query("--fields=10e0")) == "bill->code +0x38 read64 union? id|ptr"
    assert body(query("--fields=10f0")) == "bill->code +0x38 read32 union"
    ready = query("--explain=1100")
    assert "PDB bool ready(Invoice* bill)" in ready["scope"] and body(ready) == "return bill->ready"
    opaque = query("--explain=1110")
    assert "PDB u64 raw_code(Code* slot)" in opaque["scope"] and body(opaque) == "return mem64[slot]"
    assert body(query("--explain=1120")) == "return mem64[&bill->wide + 8]"
    assert body(query("--fields=1120")) == "bill->wide[+0x8] +0x50 read64 union? parts.high"
    assert body(query("--explain=1130")) == "return mem64[bill + 60]"
    assert "union?" not in body(query("--fields=1130"))
    mixed = query("--explain=1140")
    assert "PDB u32 mix(Invoice& sale, Invoice* item)" in mixed["scope"]
    assert body(mixed) == "return u32(sale.quantity + item->price)"
    assert body(query("--explain=1150")) == "return bill->header.rates[1]"
    assert "return bill->header.rates[0];" in body(query("--explain=1160", "--detail=full"))
    assert body(query("--fields=1150")) == "bill->header.rates[1] +0x2e read16"
    for entry in ("1170", "1180", "1190", "11a0"):
        assert "rates" not in body(query("--explain="+entry))
    for data in (pdb(element=0x202b), pdb(element=0x2007), pdb(array_kind=0x1516),
                 pdb(index=0x2007), pdb(extent=0), pdb(extent=3), pdb(extent=6)):
        local.write_bytes(data)
        assert "rates" not in body(query("--fields=1150"))
    local.write_bytes(pdb(element=0x70))
    assert "bill->header.rates[2]" in body(query("--fields=1190"))
    local.write_bytes(pdb(element=0x71))
    assert "bill->header.rates[1]" in body(query("--fields=1150"))
    # A pair of nested LF_ARRAY lengths is measured in bytes. The same
    # six-element payload can have two columns or three; no layout guesses.
    def matrix_compiler(lang, machine=0xd0):
        return record(0x113c, pack("<IH", lang, machine) + bytes(16) + b"compiler\0")

    def matrix(**opts):
        return pdb(**({"compiler": matrix_compiler(0), "row_bytes": 6, "extent": 12} | opts))

    local.write_bytes(matrix(matrix_issue="scalar"))
    assert body(query("--explain=1150")) == "return bill->header.value"
    scalar_asm = query("--asm=func:1150")
    for row, sub, prev in ((6, "[1][0]", "[0][2]"), (4, "[1][1]", "[1][0]")):
        local.write_bytes(matrix(row_bytes=row))
        label = "bill->header.rates" + sub
        assert body(query("--explain=1150")) == "return " + label
        assert query("--fields=1150")["lines"] == [{"rva": 0x1150, "text": label + " +0x2e read16"}]
        assert "return bill->header.rates" + prev + ";" in body(query("--explain=1160", "--detail=full"))
        assert query("--asm=func:1150")["lines"] == scalar_asm["lines"]
        for entry in ("1170", "1180", "1190"):
            assert "rates" not in body(query("--explain=" + entry))
    local.write_bytes(matrix(extent=8, row_bytes=4))
    assert "rates" not in body(query("--explain=11a0"))  # one past the matrix
    for negative in (
        {"extent": 0}, {"extent": 10}, {"extent": 18}, {"row_bytes": 0},
        {"row_bytes": 3}, {"row_bytes": 24}, {"index": 0x30}, {"row_index": 0x2007},
        {"row_kind": 0x1516, "row_bytes": 8, "extent": 16}, {"array_kind": 0x1516, "extent": 16},
        {"element": 0x40}, {"element": 0x2007}, {"element": 0x202c, "enum_base": 0x21},
        {"matrix_issue": "modifier"}, {"matrix_issue": "alias"}, {"matrix_issue": "rank3"},
        {"matrix_issue": "dynamic"}, {"matrix_issue": "partial"},
        {"compiler": b""}, {"compiler": matrix_compiler(3)},
        {"compiler": matrix_compiler(4)}, {"compiler": matrix_compiler(0, 0x03)},
        {"compiler": record(0x113c, pack("<IH", 0, 0xd0))},
        {"compiler": matrix_compiler(4) + matrix_compiler(0)},
        {"compiler": matrix_compiler(1) + matrix_compiler(3)},
        {"guid": bytes(16)}, {"age": AGE+1}, {"dbi_age": AGE+1},
    ):
        local.write_bytes(matrix(**negative))
        assert "rates" not in body(query("--fields=1150")), negative
    local.write_bytes(matrix(row_bytes=0))
    assert body(query("--explain=1000")) == body(subtotal)  # unaffected sibling fields
    local.write_bytes(pdb(element=0x202b, compiler=matrix_compiler(0)))  # intervening modifier
    assert "rates" not in body(query("--fields=1150"))

    # Both modules refer to the same TPI id. The language belongs to
    # the owning module, not the first reader that populated the cache.
    for first_c in (False, True):
        local.write_bytes(matrix(compiler=matrix_compiler(0 if first_c else 4),
                                 second_compiler=matrix_compiler(4 if first_c else 1)))
        for order in (("1150", "1160"), ("1160", "1150")):
            pages = order + order[::-1]
            cmds = "".join("explain " + entry + "\n" for entry in pages)
            rows = subprocess.check_output([exe, dll, "--json=v1", "--session=full"], input=cmds.encode(), env=env, timeout=30)
            answers = [json.loads(row) for row in rows.splitlines()]
            assert len(answers) == len(pages)
            for addr, answer in zip(pages, answers):
                assert "PDB " in answer["scope"], answer
                assert ("header.rates[" in body(answer)) == ((addr == "1150") == first_c), answer
    # Integer arithmetic on the object representation is not an FP multiply.
    local.write_bytes(pdb(floating=True, element=0x40))
    assert "bill->quantity * bits32(bill->price)" in body(query("--explain=1000"))
    assert body(query("--explain=10e0")) == "return bits64(bill->code)"
    assert body(query("--fields=10e0")) == "bill->code +0x38 read64"
    assert "bill->code" not in body(query("--explain=10f0"))
    assert "bits32(bill->header.rates[0])" in body(query("--explain=1180"))
    assert "rates" not in body(query("--fields=1150"))
    # MASM labels can share a void() placeholder even when the code
    # consumes RCX and returns EAX. Other languages keep genuine void().
    for kind in (1, 0x1013, 0x1116, 0x113c):
        language = record(kind, (b"\xd0" if kind == 1 else b"") + b"\x03" + bytes(27))
        local.write_bytes(pdb(compiler=language, zero_return=3))
        assert "PDB " not in query("--explain=entry")["scope"]
        assert query("--asm=func:entry") == raw
        local.write_bytes(pdb(compiler=language, zero_return=0x75))
        assert "PDB u32 subtotal()" in query("--explain=entry")["scope"]
    for language in (0, 1, 21):
        compiler = record(0x113c, pack("<I", 0x300 | language) + bytes(24))
        local.write_bytes(pdb(compiler=compiler, zero_return=3))
        assert "PDB void subtotal()" in query("--explain=entry")["scope"]
    for kind in ("instance", "unoptimized", "static", "free"):
        local.write_bytes(pdb(method=kind))
        answer = query("--explain=1140")
        receiver = "sale" if kind in ("static", "free") else "this"
        name = "orders::mix" if kind == "free" else "orders::Invoice::mix"
        assert f"PDB u32 {name}(orders::Invoice* {receiver}, orders::Invoice* item)" in answer["scope"], answer
        assert body(answer) == f"return u32({receiver}->quantity + item->price)", answer
    local.write_bytes(pdb(method="separate"))
    cmd = b"explain 1140\nexplain 1000\n"
    output = subprocess.check_output([exe, dll, "--json=v1", "--session=full"], input=cmd, env=env, timeout=30)
    scoped, unscoped = map(json.loads, output.splitlines())
    assert "orders::Invoice* this, other::Invoice* item" in scoped["scope"], scoped
    assert body(scoped) == "return u32(this->quantity + item->balance)"
    assert unscoped == subtotal
    for kind in ("wrong_type", "wrong_local", "adjusted", "stdcall", "hidden_result", "spurious_this",
                 "control", "space",
                 "wrong_class", "bad_name", "constructor", "missing_this", "bad_method"):
        local.write_bytes(pdb(method=kind))
        assert "PDB " not in query("--explain=1140")["scope"], kind
    # Rvalue references, non-64-bit references, pointer references and
    # references to primitives or unions do not establish a record layout.
    for data in (pdb(reference=0x1008c), pdb(reference=0x802c), pdb(referent=0x2007),
                 pdb(referent=0x75), pdb(referent=0x201c)):
        local.write_bytes(data)
        assert "PDB " not in query("--explain=1140")["scope"]
    for data in (pdb(storage=b""), pdb(union=b"Other")):
        local.write_bytes(data)
        assert body(query("--explain=10e0")) == "return mem64[bill + 56]"
    local.write_bytes(pdb(callback=0x2008))  # a type list is not a procedure
    assert "PDB " not in query("--explain=10c0")["scope"]
    # LF_POINTER may also wrap a CodeView simple pointer. Floating
    # pointees do not consume a floating argument slot.
    for primitive, spelling in ((0x40, "f32*"), (0x41, "f64*"), (0x640, "f32**")):
        local.write_bytes(pdb(callback=primitive))
        assert f"charge({spelling} callback," in query("--fields=10c0")["scope"]
    local.write_bytes(pdb(callback=0x42))
    assert "PDB " not in query("--fields=10c0")["scope"]
    local.write_bytes(pdb())
    project = folder / "books.dfa"
    project.write_text("1000 u32 user_total(Invoice* chosen)\n", encoding="utf8")
    custom = query("--explain=entry", "--project=" + str(project))
    assert "chosen" in body(custom) and "PDB " not in custom["scope"]
    for tid, integer in ((0x74, "i32"), (0x75, "u32")):
        local.write_bytes(pdb(enum_base=tid))
        answer = query("--fields=entry")
        assert f"PDB {integer} subtotal" in answer["scope"], answer
        assert "bill->quantity +0x8 read32" in body(answer), answer
        assert query("--explain=entry", "--project="+str(project)) == custom
    for data in (pdb(enum_base=0x40), pdb(enum_base=0x603), pdb(enum_base=0x2006),
                 pdb(enum_base=0x75, enum_flags=0x80), pdb(enum_base=0x75, enum_list=0x2008)):
        local.write_bytes(data)
        assert "PDB " not in query("--explain=entry")["scope"]

    # A matching name hash alone cannot identify a type. Nor does a
    # non-pointer CodeView mode establish the same indirection.
    for data in (pdb(customer=b"Different"), pdb(pointer=0x1002c)):
        local.write_bytes(data)
        assert "->tier" not in body(query("--explain=1010"))

    # A far TPI entry can identify a small record. The same spelling
    # with different type identity or multiple layouts is insufficient.
    for case in ("small", "indexed", "identity", "conflict", "crowded", "large"):
        local.write_bytes(pdb(distant=case))
        answer = query("--explain=1010")
        assert "PDB " in answer["scope"], (case, answer)
        assert ("->tier" in body(answer)) == (case in ("small", "indexed")), (case, answer)

    # An ambiguous pointee must not leak partial field names or discard
    # the separately verified pointer signature and unrelated records.
    local.write_bytes(pdb(overlap="customer"))
    assert query("--explain=entry") == subtotal
    buyer = body(query("--explain=1010"))
    assert "bill->buyer" in buyer and "tier" not in buyer and "ratio" not in buyer
    local.write_bytes(pdb(overlap="invoice"))
    issue = query("--explain=entry")
    assert issue["scope"] == subtotal["scope"] and "bill->" not in body(issue)
    local.write_bytes(pdb(method="instance", result_type=0x2006, overlap="invoice"))
    assert "PDB " not in query("--explain=1140")["scope"]  # by-value record result

    # A complete nonvirtual base can supply both the receiver and an
    # embedded field. A declaration can hide the entire inherited path.
    local.write_bytes(pdb(method="instance", inherit="direct"))
    assert body(query("--explain=1140")) == "return u32(this->quantity + item->price)"
    assert body(query("--explain=1090")) == "return bill->header.totals.fee"
    local.write_bytes(pdb(method="instance", inherit="hidden"))
    hidden = body(query("--explain=1140"))
    assert "quantity" not in hidden and "item->price" in hidden
    assert "totals" not in body(query("--fields=1090"))
    for case in ("adjust", "overlap", "multiple", "virtual", "recursive", "unknown", "partial"):
        local.write_bytes(pdb(method="instance", inherit=case))
        answer = query("--fields=1140")
        assert "PDB " in answer["scope"] and "quantity" not in body(answer), (case, answer)
        if case != "virtual":
            assert "bill->ready" in body(query("--fields=1100"))

    decorated = b"?mix@Invoice@orders@@QEAAIPEBU12@@Z"
    dll.write_bytes(image(external, decorated))
    local.write_bytes(pdb(method="instance", public=publics(decorated)))
    text = body(query("--explain=entry"))
    assert "+0x1140 -> orders::Invoice::mix(" in text, text
    assert "/* +0x1140 */" in body(query("--explain=entry", "--detail=full"))
    for error in ("address", "duplicate", "flags", "size", "index"):
        local.write_bytes(pdb(method="instance", public=publics(decorated, error)))
        text = body(query("--explain=entry"))
        assert "orders::Invoice::mix(" not in text and "rdx" in text, text
    for wrong in (b"?other@Invoice@orders@@QEAAIPEBU12@@Z", b"?mix@Invoice@others@@QEAAIPEBU12@@Z",
                  b"??$mix@H@Invoice@orders@@QEAAIXZ"):
        dll.write_bytes(image(external, wrong))
        local.write_bytes(pdb(method="instance", public=publics(wrong)))
        assert "orders::Invoice::mix(" not in body(query("--explain=entry"))
    for symbol in (decorated, decorated[:-1]+b"PEAU12@"*12+b"Z"):
        dll.write_bytes(image(external, symbol))
        local.write_bytes(pdb(method="instance", public=publics(symbol[:-1]+b"X")))
        assert "orders::Invoice::mix(" not in body(query("--explain=entry"))

    # The hidden slot shifts both the last register and the first stack slot.
    data = image(external.resolve())
    data[0x340:0x347] = bytes.fromhex("44 89 02 48 89 d0 c3")
    dll.write_bytes(data)
    local.write_bytes(pdb(method="out_stack_ok"))
    answer = query("--explain=1140")
    assert "f64 rate@xmm3, u32 bonus, f32 tax@rsp+48" in answer["scope"], answer
    assert "sret@rdx" in answer["scope"] and "return sret" not in body(answer), answer
    for case in ("frame", "entry", "register"):
        local.write_bytes(pdb(method="out_stack_"+case))
        assert "sret" not in query("--fields=1140")["scope"], case

    # A free function reserves RCX. A nonstatic method keeps this in
    # RCX and reserves RDX. In both cases the next register corroborates
    # the exact slot, even for a C++ result only eight bytes wide.
    for case in ("free", "static", "plain", "instance", "mixed", "small"):
        instance = case in ("instance", "mixed", "small")
        data = image(external.resolve())
        data[0x340:0x347] = bytes.fromhex("44 89 02 48 89 d0 c3" if instance else "89 11 48 89 c8 90 c3")
        dll.write_bytes(data)
        local.write_bytes(pdb(method="out_"+case))
        answer = query("--explain=1140")
        assert "PDB orders::Totals orders::" in answer["scope"], (case, answer)
        assert ("sret@rdx" if instance else "sret@rcx") in answer["scope"]
        assert ("* this" in answer["scope"]) == instance
        if case == "mixed":
            assert "f64 rate@xmm3" in answer["scope"]
        assert "sret->amount=units" in body(answer).replace(" ", ""), answer
        assert "return sret" not in body(answer) and "result?" not in answer["scope"]
        assert "sret" not in str(query("--explain=entry"))
    for case in ("receiver", "no_flag", "direct", "slot", "conflict", "overlap", "missing"):
        local.write_bytes(pdb(method="out_"+case))
        answer = query("--fields=1140")
        assert "sret" not in str(answer) and "PDB " not in answer["scope"], (case, answer)

    # The literal specialized name may label a corroborated receiver.
    # A different type index or argument spelling cannot supply a layout.
    data = image(external.resolve())
    data[0x340:0x347] = bytes.fromhex("8b 41 08 03 c2 90 c3")
    dll.write_bytes(data)
    for case in ("rate", "size"):
        method = "spec_"+case
        local.write_bytes(pdb(method=method))
        answer = query("--fields=1140")
        owner = invoice_type(method).decode()
        assert f"PDB u32 {owner}::total({owner}* this, u32 units)" in answer["scope"]
        assert "this->quantity +0x8 read32" in body(answer)
        assert owner not in body(query("--explain=entry"))
    for case in ("wrong", "slot", "static", "receiver", "nested", "extra", "space", "number",
                 "ctor", "control", "empty", "scope"):
        local.write_bytes(pdb(method="spec_"+case))
        answer = query("--fields=1140")
        assert "PDB " not in answer["scope"] and "quantity" not in body(answer), (case, answer)

    # A destructor needs the exact receiver and CodeView marking. A
    # deleting variant with an additional input is not the same signature.
    data = image(external, b"??1Invoice@orders@@QEAA@XZ")
    data[0x340:0x347] = bytes.fromhex("8b 41 08 90 90 90 c3")
    dll.write_bytes(data)
    for case in ("ok", "spec"):
        method = "dtor_"+case
        owner = invoice_type(method).decode()
        local.write_bytes(pdb(method=method, result_type=3))
        answer = query("--fields=1140")
        assert f"PDB destructor {owner}::~{owner.split('::')[-1]}({owner}* this)" in answer["scope"], answer
        assert "this->quantity" in body(answer) and "return " not in body(query("--explain=1140"))
        assert "destructor " not in str(query("--explain=entry"))
    for case in ("name", "ctrl", "const", "plain", "ctor", "flags", "slot", "static", "delete",
                 "missing", "spec_wrong", "result"):
        local.write_bytes(pdb(method="dtor_"+case, result_type=0x75 if case == "result" else 3))
        answer = query("--fields=1140")
        assert "PDB " not in answer["scope"] and "quantity" not in body(answer), (case, answer)

    # A constructor has no declared return type. Win64 RAX observations
    # must survive even though the LF_MFUNCTION has the void type index.
    symbol = b"??0Invoice@orders@@QEAA@I@Z"
    data = image(external, symbol)
    data[0x340:0x347] = bytes.fromhex("89 51 08 48 89 c8 c3")
    dll.write_bytes(data)
    local.write_bytes(pdb(method="ctor_ok", result_type=3, public=publics(symbol)))
    answer = query("--fields=1140")
    assert "PDB constructor orders::Invoice::Invoice(orders::Invoice* this, u32 units)" in answer["scope"]
    assert "this->quantity +0x8 write32" in body(answer)
    assert "orders::Invoice::Invoice(" not in body(query("--explain=entry"))
    for detail in ("compact", "full"):
        view = query("--explain=1140", "--detail=" + detail)
        assert "return " not in body(view) and "result?" not in view["scope"], view
        assert "rax=this" in body(view).replace(" ", ""), view
    local.write_bytes(pdb(method="ctor_home", result_type=3))
    assert body(query("--fields=1140")) == body(answer)
    for case in ("const", "name", "virtual", "hidden", "plain", "slot", "result",
                 "home_only", "home_slot", "home_rbp", "home_missing", "home_twice"):
        local.write_bytes(pdb(method="ctor_"+case, result_type=0x75 if case == "result" else 3))
        answer = query("--fields=1140")
        assert "constructor" not in answer["scope"] and "quantity" not in body(answer), (case, answer)

    # Only specific C++ member operators with corroborated physical
    # slots and exact result types may use the non-identifier spelling.
    dll.write_bytes(image(external, b"??8Invoice@orders@@QEBA_NAEBU01@@Z"))
    local.write_bytes(pdb(method="op_equal", result_type=0x30))
    answer = query("--fields=1140")
    assert "PDB bool orders::Invoice::operator==(orders::Invoice* this, orders::Invoice& item)" in answer["scope"]
    assert "this->quantity" in body(answer) and "item.price" in body(answer)
    for case in ("arity", "owner", "slot", "missing", "result", "ptr", "space", "ctrl"):
        returned = {"result": 0x75, "ptr": 0x202e}.get(case, 0x30)
        local.write_bytes(pdb(method="op_"+case, result_type=returned))
        answer = query("--fields=1140")
        assert "operator" not in answer["scope"] and "quantity" not in body(answer), (case, answer)
    data = image(external, b"??4Invoice@orders@@QEAAAEAU01@AEBU01@@Z")
    data[0x340:0x347] = bytes.fromhex("48 89 c8 90 90 90 c3")
    dll.write_bytes(data)
    local.write_bytes(pdb(method="op_assign", result_type=0x2034))
    assert "PDB orders::Invoice& orders::Invoice::operator=(" in query("--explain=1140")["scope"]

    # Position and width must match every register at entry. The
    # declaration is local and must never type a call with a missing XMM.
    symbol = b"?mix@Invoice@orders@@QEAAIMI@Z"
    data = image(external, symbol)
    local.write_bytes(pdb(method="mixed_ok", public=publics(symbol)))
    dll.write_bytes(data)
    assert "price" not in body(query("--fields=1140"))  # RDX has no integer input
    assert "factor" not in body(query("--explain=1140", "--detail=full"))
    data[0x340:0x347] = bytes.fromhex("8b 41 08 44 01 c0 c3")
    dll.write_bytes(data)
    answer = query("--explain=1140")
    assert "orders::Invoice* this, f32 factor@xmm1, u32 units" in answer["scope"], answer
    assert body(answer) == "return u32(this->quantity + units)", answer
    assert "orders::Invoice::mix(" not in body(query("--explain=entry"))
    for case in ("late", "gap", "wrong", "conflict", "missing", "packed"):
        local.write_bytes(pdb(method="mixed_"+case))
        assert "PDB " not in query("--fields=1140")["scope"], case

    # Both the entry RSP location and frame-relative slot must agree.
    data[0x340:0x347] = bytes.fromhex("8b 44 24 28 03 c0 c3")
    dll.write_bytes(data)
    for case in ("ok", "range"):
        local.write_bytes(pdb(method="mixed_stack_"+case))
        answer = query("--explain=1140")
        assert "u32 tip, f64 rate@rsp+48" in answer["scope"] and "tip" in body(answer), answer
    for case in ("late", "wrong_frame", "wrong_slot", "wrong_home", "flags", "rbp", "dynamic",
                 "missing", "no_entry", "no_frame_slot", "no_register", "register", "conflict"):
        local.write_bytes(pdb(method="mixed_stack_"+case))
        assert "tip" not in query("--fields=1140")["scope"], case
    data[0x340:0x347] = bytes.fromhex("f2 0f 10 44 24 30 c3")
    dll.write_bytes(data)
    local.write_bytes(pdb(method="mixed_stack_ok", result_type=0x41))
    assert body(query("--explain=1140")) == "return rate"

    # A located float signature can bind this without allowing the
    # scalar result path to replace XMM0 with an integer or void result.
    data = image(external.resolve())
    data[0x340:0x347] = bytes.fromhex("f3 0f 10 41 0c 90 c3")
    dll.write_bytes(data)
    manual = folder / "price.dfa"
    manual.write_text("1140 u32 manual(Invoice* order)\n", encoding="utf8")
    for tid, spelling in ((0x40, "f32"), (0x41, "f64")):
        local.write_bytes(pdb(method="mixed_ok", result_type=tid, floating=True))
        answer = query("--explain=1140")
        assert f"PDB {spelling} orders::Invoice::mix(" in answer["scope"], answer
        assert "this->price +0xc read32" in body(query("--fields=1140"))
        assert ("return " in body(answer)) == (tid == 0x40), answer  # MOVSS does not establish a double
        if tid == 0x40:
            assert "return this->price" in body(answer), answer
        override = query("--explain=1140", "--project="+str(manual))
        assert "PDB " not in override["scope"] and "XMM0" not in override["scope"]
    # A result from a corroborated method is independent of its floating
    # parameter. Do not present it as a function with no arguments.
    for tid, encoding, expected in ((3, b"X", "void"), (0x40, b"M", "f32"), (0x75, b"I", "u32"),
                                    (0x640, b"PEAM", "pointer"), (0x2026, b"AEAU12@", "reference")):
        symbol = b"?mix@Invoice@orders@@QEAA" + encoding + b"M@Z"
        dll.write_bytes(image(external, symbol))
        local.write_bytes(pdb(method="floating", public=publics(symbol), result_type=tid))
        answer = query("--explain=1140", "--detail=full")
        assert f"PDB return {expected}" in answer["scope"] and "mix(" not in str(answer), answer
        if expected in ("void", "f32"):
            assert "return " not in body(answer), answer
        assert "rdx" in body(query("--explain=entry"))
        local.write_bytes(pdb(method="floating", public=publics(symbol, "duplicate"), result_type=tid))
        scope = query("--explain=1140")["scope"]
        assert "PDB " not in scope and "MSVC export" not in scope

    dll.write_bytes(image(external, b"mix"))
    for code, expected in ((0x40, "f32"), (0x41, "f64")):
        local.write_bytes(pdb(method="plain", public=publics(b"mix"), result_type=code))
        assert "PDB return "+expected in query("--explain=1140")["scope"]
        local.write_bytes(pdb(method="plain", public=publics(b"other"), result_type=code))
        assert "PDB return" not in query("--explain=1140")["scope"]

    # Optimized CodeView can place FRAMEPROC after the local's range.
    dll.write_bytes(image(external))

    def frame(size=40, saved=0, flags=0x4000):
        return record(0x1012, pack("<IIIIIHI", size, 0, 0, saved, 0, 0, flags))

    def var(name=b"amount", tid=0x75, flags=0):
        return record(0x113e, pack("<IH", tid, flags) + name + b"\0")

    def span(first=0x1b4, length=6, section=1, offset=0, gap=b""):
        return record(0x1142, pack("<IIHH", offset, first, section, length) + gap)

    def storage(*records, **options):
        local.write_bytes(pdb(stack=b"".join(records), **options))
        result = query("--explain=11b0")
        assert "PDB void local_post" in result["scope"], result
        return body(result)

    raw = query("--asm=func:11b0")
    for records in ((var(), span(), frame()), (frame(), var(), record(0x1144, pack("<I", 0))),
                    (frame(), record(0x1111, pack("<IIH", 0, 0x75, 335) + b"amount\0"))):
        result = storage(*records)
        assert "amount=cents" in result and "eax=amount" in result, result
        assert "mem32[&amount]" in body(query("--explain=11b0", "--detail=full"))
        assert query("--asm=func:11b0") == raw
        row = query("--explain=11b0", "--native-limit=1", "--native-skip=1")
        assert row["lines"] == [{"rva": 0x11b4, "text": "amount=cents"}], row
    one = storage(var(), span(length=3), frame())
    assert "amount=cents" in one and "eax=[rsp]" in one, one
    reused = storage(var(), span(length=3), var(b"balance"), span(0x1b7, 3), frame())
    assert "amount=cents" in reused and "eax=balance" in reused, reused
    for records in ((var(), span(), frame(32)), (var(), span(), frame(saved=8)),
                    (var(), span(), frame(flags=0x8000)), (var(), span(), frame(flags=0x4001)),
                    (var(), span(0x1b5, 4), frame()), (var(), span(section=2), frame()),
                    (var(), span(length=12), frame()), (var(), span(gap=pack("<HH", 0, 2)), frame()),
                    (var(tid=0x77), span(), frame()), (var(flags=4), span(), frame()),
                    (var(), span(), var(b"balance"), span(), frame()), (var(), span()),
                    (var(b"eax"), span(), frame()), (var(b"bill"), span(), frame()),
                    (var(), span(), var(), span(offset=8), frame())):
        result = storage(*records)
        assert result.count("[rsp]") == 2, result

    # Unsupported overlapping members in one object cannot hide a
    # distinct, independently described scalar elsewhere in the frame.
    overlap = (var(b"event", 0x2023), span(offset=8))
    kept = storage(var(), span(), *overlap, frame(), part_fields=0x201a)
    assert "amount=cents" in kept and "eax=amount" in kept, kept
    hidden = storage(var(b"event", 0x2023), span(), frame(), part_fields=0x201a)
    assert hidden.count("[rsp]") == 2, hidden

    # Keep the PE and PDB boundaries fixed while varying a single access.
    def access(instruction, *records, **options):
        patch = bytes.fromhex(instruction)
        assert len(patch) <= 6
        data = image(external)
        data[512+0x1b4:512+0x1ba] = patch.ljust(6, b"\x90")
        dll.write_bytes(data)
        return storage(*records, frame(), **options)

    header = (var(b"draft", 0x2013), span())
    assert "draft.totals.amount=cents" in access("89 54 24 04", *header)
    assert "mem32[&draft.totals.amount]" in body(query("--explain=11b0", "--detail=full"))
    raw = body(query("--asm=func:11b0"))
    assert "[rsp" in raw and "draft" not in raw, raw
    assert "draft.rates[1]" in access("0f b7 44 24 0e", *header)
    assert "rax=draft.buyer" in access("48 8b 44 24 10", *header)
    assert "rax=&draft" in access("48 8d 04 24", *header)
    assert "rax=&amount" in access("48 8d 44 24 08", var(), span(offset=8))
    array = (var(b"costs", 0x2029), span())
    assert "costs[1]" in access("0f b7 44 24 02", *array)
    assert "rax=&costs" in access("48 8d 04 24", *array)
    for instruction in ("8b 04 24", "8a 04 24", "0f b7 44 24 01", "0f b7 44 24 04"):
        assert "costs" not in access(instruction, *array)
    # Narrow, crossing, padding, indexed and truncated addresses.
    for instruction in ("0f b7 44 24 04", "48 8b 44 24 04", "8a 44 24 0a",
                        "48 8d 04 84", "8d 04 24", "48 8d 44 24 01"):
        assert "draft" not in access(instruction, *header)
    for records in ((var(b"draft", 0x2013), span(offset=24)),
                    (var(b"draft", 0x2013, 8), span()),
                    (var(b"draft", 0x2013), span(length=3)),
                    (*header, var(), span(offset=4))):
        assert "draft" not in access("89 54 24 04", *records)
    assert "draft" not in access("48 8b 04 24", var(b"draft", 0x201b), span())

    # CV_AMD64_RBX is 329. Register locations may contain holes,
    # including a gap covering just one byte of an instruction.
    def register(reg=329, attr=0, start=0x1b4, length=6, section=1, gaps=()):
        holes = b"".join(pack("<HH", pos, count) for pos, count in gaps)
        return record(0x1141, pack("<HHIHH", reg, attr, start, section, length) + holes)

    ptr = var(b"line", 0x2007)
    pair = "8b 43 08 8b 53 0c"
    result = access(pair, ptr, register())
    assert "eax=line->quantity" in result and "edx=line->price" in result, result
    assert "mem32[&line->quantity]" in body(query("--explain=11b0", "--detail=full"))
    raw = body(query("--asm=func:11b0"))
    assert "[rbx" in raw and "line->" not in raw, raw
    assert "line->quantity=cents" in access("89 53 08", ptr, register())
    assert "line->header.rates[1]" in access("0f b7 43 2e", ptr, register())
    # Stack variables and live pointees cannot represent two subscripts.
    options = {"compiler": matrix_compiler(0), "row_bytes": 6, "extent": 12}
    assert "rates" not in access("0f b7 43 2e", ptr, register(), **options)
    assert "rates" not in access("0f b7 44 24 0e", *header, **options)
    assert "costs" not in access("0f b7 44 24 06", *array, **options)
    assert "amount" not in access("8b 04 24", *array, var(), span(), **options)
    assert "line->quantity" in access("41 8b 47 08", ptr, register(343))
    assert "bill->quantity" in access("8b 41 08", ptr, register(330))
    first = access(pair, ptr, register(gaps=((4, 1),)))
    assert "line->quantity" in first and "line->price" not in first, first
    second = access(pair, ptr, register(gaps=((0, 3),)))
    assert "line->quantity" not in second and "line->price" in second, second
    split = access(pair, ptr, register(length=3), var(b"next", 0x2007), register(start=0x1b7, length=3))
    assert "line->quantity" in split and "next->price" in split, split
    for where in (register(328), register(335), register(section=2), register(attr=1),
                  register(start=0x1b5, length=4), register(length=12), register(gaps=((0, 6),)),
                  register(gaps=((5, 2),)), register(gaps=((1, 2), (2, 3)))):
        assert "line->" not in access(pair, ptr, where)
    for other in (var(b"line", 0x2014), var(b"line", 0x75), var(b"line", 0x2007, 8),
                  var(b"line", 0x2007, 4), var(b"line", 0x2007, 0x20)):
        assert "line->" not in access(pair, other, register())
    conflict = access(pair, ptr, register(), var(b"other", 0x2007), register())
    assert "line->" not in conflict and "other->" not in conflict, conflict
    for cell in ("0f b7 43 08", "48 8b 43 08", "8b 44 8b 08", "67 8b 43 08", "64 8b 43 08"):
        assert "line->" not in access(cell, ptr, register())


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(sys.argv[1]).resolve(), Path(tmp))
    print("[PASS] local MSF 7 PDB metadata")
