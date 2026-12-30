"""Synthetic PE64 dispatch. Only static analysis is used."""
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

from test_native_transfer_paths import BASE, program
from cli_views import session_row

raw = bytes.fromhex


def relocations(data, *offsets, at=0xc0):
    entries = [0xa000 + off for off in offsets]
    if len(entries) % 2:
        entries.append(0)
    size = 8 + len(entries) * 2
    struct.pack_into("<II", data, 0x98 + 152, 0x2000+at, size)
    struct.pack_into("<II" + "H" * len(entries), data, 0x400+at, 0x2000, size, *entries)


def object_image(code):
    data = program(code)
    data.extend(bytes(0x200))
    struct.pack_into("<III", data, 0x98 + 240 + 40 + 8, 0x400, 0x2000, 0x400)
    # A primary table for Widget. The current function is its first method.
    struct.pack_into("<QQQQ", data, 0x460, 0, BASE + 0x20a0, BASE + 0x1000, BASE + 0x1080)
    struct.pack_into("<QQ", data, 0x4a0, BASE + 0x2160, BASE + 0x20b0)
    data[0x4b0:0x4b8] = b"6Widget\0"
    struct.pack_into("<II", data, 0x98 + 120, 0x2100, 40)
    struct.pack_into("<IIIII", data, 0x500, 0x2140, 0, 0, 0x2170, 0x2150)
    for slot in (0x540, 0x550):
        struct.pack_into("<Q", data, slot, 0x2190)
    data[0x570:0x578] = b"cpp.dll\0"
    name = b"_ZTVN10__cxxabiv117__class_type_infoE\0"
    data[0x592:0x592 + len(name)] = name
    relocations(data, 0x68, 0x70, 0x78, 0xa0, 0xa8)
    return data


def export_entry(data, name):
    struct.pack_into("<II", data, 0x98+112, 0x2380, 0x80)
    struct.pack_into("<5I", data, 0x780+20, 1, 1, 0x23b0, 0x23b4, 0x23b8)
    struct.pack_into("<IIH", data, 0x7b0, 0x1000, 0x23c0, 0)
    struct.pack_into("64s", data, 0x7c0, name)


def gnu_views():
    # Widget : Panel, Clickable. Clickable : Control. Only the concrete
    # object has a callable table. The Control view lives at offset eight.
    data = object_image(raw("48 8b 02 ff 60 08"))
    export_entry(data, b"_ZN6Widget5paintERK7Control")
    struct.pack_into("<5I", data, 0x500, 0x22e0, 0, 0, 0x2170, 0x2300)
    for pos in (0x6e0, 0x700):
        struct.pack_into("<4Q", data, pos, 0x2190, 0x21c0, 0x2320, 0)
    struct.pack_into("48s", data, 0x5c2, b"_ZTVN10__cxxabiv120__si_class_type_infoE")
    struct.pack_into("48s", data, 0x722, b"_ZTVN10__cxxabiv121__vmi_class_type_infoE")
    struct.pack_into("<Q", data, 0x468, BASE+0x2200)
    struct.pack_into("<QQII4Q", data, 0x600, BASE+0x2320, BASE+0x20b0, 0, 2,
                     BASE+0x2280, 2, BASE+0x2240, 8*256+2)
    struct.pack_into("<3Q", data, 0x640, BASE+0x2318, BASE+0x2290, BASE+0x2260)
    struct.pack_into("<2Q", data, 0x660, BASE+0x2310, BASE+0x22a0)
    struct.pack_into("<2Q", data, 0x680, BASE+0x2310, BASE+0x22b0)
    struct.pack_into("16s16s16s", data, 0x690, b"9Clickable", b"7Control", b"5Panel")
    struct.pack_into("<q3Q", data, 0x6c0, -8, BASE+0x2200, BASE+0x1090, BASE+0x10a0)
    relocations(data, 0x68, 0x70, 0x78, 0x218, 0x228, 0x250, 0x2c8, 0x2d0, 0x2d8)
    return data


def release_image():
    # Two classes with a common GNU atomic control-block base. Their
    # concrete instance, and therefore the dispatch edge, remains unknown.
    data = gnu_views()
    struct.pack_into("<II", data, 0x98+112, 0, 0)
    head = raw("53 48 83 ec 20 48 8b 59 08 48 8b 43 08 48 ba 01 00 00 00 01 00 00 00 48 39 d0")
    body = raw("48 8b 03 48 89 d9 48 c7 43 08 00 00 00 00 ff 50 10 "
               "48 8b 03 48 89 d9 48 8b 40 18 48 83 c4 20 5b ff e0")
    code = head + bytes([0x75, len(body)]) + body + raw("48 83 c4 20 5b c3")
    data[0x200:0x200+len(code)] = code
    struct.pack_into("<I", data, 0x4e4, 0x1000+len(code))
    for offset, meta, name, target in ((0x70, 0x2200, 0x2290, 0x1080), (0xa0, 0x2218, 0x22a0, 0x1090)):
        struct.pack_into("<6Q", data, 0x400+offset-16, 0, BASE+meta, BASE+0x10a0, BASE+0x10a0,
                         BASE+0x10a0, BASE+target)
        struct.pack_into("<3Q", data, 0x400+meta-0x2000, BASE+0x2318, BASE+name, BASE+0x2240)
    struct.pack_into("<3Q", data, 0x640, BASE+0x2318, BASE+0x2380, BASE+0x2260)
    struct.pack_into("<2Q", data, 0x660, BASE+0x2310, BASE+0x2340)
    struct.pack_into("64s64s", data, 0x740, b"St11_Mutex_baseILN9__gnu_cxx12_Lock_policyE2EE",
                     b"St16_Sp_counted_baseILN9__gnu_cxx12_Lock_policyE2EE")
    relocations(data, 0x68, 0x70, 0x78, 0x80, 0x88, 0x98, 0xa0, 0xa8, 0xb0, 0xb8)
    return data, 0x1000 + len(head) + len(body)


def owner_image(vector=False, field=8, overwrite=False, duplicate=False):
    data, _ = release_image()
    data += bytes(512)
    struct.pack_into("<I", data, 0x98+240+8, 0x200)
    struct.pack_into("<III", data, 0x98+240+40+8, 0x600, 0x2000, 0x600)
    # Multiple vptrs give different conditional destinations. The only
    # reason for highlighting one is the owner's actual constructor store.
    offsets = [0x68, 0x70, 0x78, 0x80, 0x88, 0x98, 0xa0, 0xa8, 0xb0, 0xb8]
    for pos in (0x410, 0x440, 0x470):
        struct.pack_into("<6Q", data, 0x400+pos-16, 0, BASE+0x2200, BASE+0x10a0, BASE+0x10a0,
                         BASE+0x10a0, BASE+0x10a0)
        offsets.extend(range(pos-8, pos+32, 8))
    records = [0xa000+off for off in offsets]+[0]
    size = 8+2*len(records)
    struct.pack_into("<II", data, 0x98+152, 0x2500, size)
    struct.pack_into("<II"+"H"*len(records), data, 0x900, 0x2000, size, *records)
    struct.pack_into("16s", data, 0x722, b"_Znwy")
    ctor = raw("53 48 83 ec 20 48 89 cb b9 18 00 00 00 ff 15 fd 11 00 00")
    store = (raw("66 48 0f 6e c0 0f 11 43") if vector else raw("48 89 43"))+bytes([field])
    if vector:
        ctor += store
    ctor += raw("48 8d 15")+struct.pack("<i", 0x2070-(0x1100+len(ctor)+7))+raw("48 89 10")
    if not vector:
        ctor += store
    if overwrite:
        ctor += raw("48 c7 43 08 00 00 00 00")
    ctor += raw("48 83 c4 20 5b c3")
    data[0x300:0x300+len(ctor)] = ctor
    struct.pack_into("<I", data, 0x98+140, 24)
    struct.pack_into("<III", data, 0x4ec, 0x1100, 0x1100+len(ctor), 0)
    symbols = [("D1Ev", 0), ("D2Ev", 0), ("C1Ev", 0x100), ("C2Ev", 0x100)]
    if duplicate:
        symbols.append(("C1Ev", 0x90))
    struct.pack_into("<II", data, 0x8c, len(data), len(symbols))
    names = bytearray(4)
    for suffix, rva in symbols:
        data += struct.pack("<IIIhHBB", 0, len(names), rva, 1, 0x20, 2, 0)
        names += b"_ZN5Owner"+suffix.encode()+b"\0"
    struct.pack_into("<I", names, 0, len(names))
    return data+names


def forwarded_image(vector=False, base=b"5Panel", table=0x2070, extra=b"", replace=b"", member=0x38, probe=b""):
    # A stripped PE. One named overload builds a concrete object on its
    # stack. The other passes a record containing that reference to an
    # internal helper. Neither the helper nor its record has a symbol.
    data = gnu_views()
    data += bytes(512)
    struct.pack_into("<I", data, 0x98+240+8, 0x200)
    struct.pack_into("<III", data, 0x98+240+40+8, 0x600, 0x2000, 0x600)
    struct.pack_into("<5I", data, 0x780+20, 2, 2, 0x23b0, 0x23b8, 0x23c0)
    struct.pack_into("<4I2H", data, 0x7b0, 0x1100, 0x1150, 0x23c8, 0x23e8, 0, 1)
    struct.pack_into("32s24s", data, 0x7c8, b"_ZNK6Output4emitER"+base, b"_ZNK6Output5flushEv")
    helper = raw("48 8b 49 18 48 8b 01 ff 60 08")
    prologue = raw("b8 58 00 00 00 e8 a6 00 00 00 48 29 c4") if probe else raw("48 83 ec 58")
    typed = prologue+raw("48 89 54 24")+bytes([member])+extra+raw("48 8d 4c 24 20")
    typed += b"\xe8"+struct.pack("<i", 0x1000-0x1100-len(typed)-5)+raw("48 83 c4 58 c3")
    wrapper = raw("48 83 ec 58 48 8d 05")+struct.pack("<i", table-0x115b)
    if vector:
        wrapper += raw("66 48 0f 6e c0 66 0f 6c c1 0f 29 44 24 30")
    else:
        wrapper += raw("48 89 44 24 30")
    wrapper += replace+raw("48 8d 54 24 30")
    wrapper += b"\xe8"+struct.pack("<i", 0x1100-0x1150-len(wrapper)-5)+raw("48 83 c4 58 c3")
    struct.pack_into("<II", data, 0x98+136, 0x2450, 36)
    for i, (entry, code) in enumerate(((0x1000, helper), (0x1100, typed), (0x1150, wrapper))):
        data[entry-0xe00:entry-0xe00+len(code)] = code
        struct.pack_into("<3I", data, 0x850+12*i, entry, entry+len(code), 0x2490 if i else 0)
    data[0x890:0x898] = raw("01 04 01 00 04 a2 00 00")
    if probe:
        data[0x3b0:0x3b0+len(probe)] = probe
        struct.pack_into("<I", data, 0x864, 0x2498)
        data[0x898:0x8a0] = raw("01 0d 01 00 0d a2 00 00")
    return data


def writer_image(code, reference=False):
    """A small DWARF 4 unit with one Control* or Control& member."""
    data = gnu_views()
    data[0x200:0x200+len(code)] = code
    struct.pack_into("<II", data, 0x98+112, 0, 0)
    struct.pack_into("<I", data, 0x4e4, 0x1000+len(code))
    abbrev = raw("01 11 01 00 00 "                      # compile unit
                 "02 13 00 03 08 3c 19 00 00 "          # declaration
                 "03 0f 00 49 13 00 00 "                # pointer
                 "04 13 01 03 08 0b 0b 00 00 "          # class
                 "05 0d 00 03 08 49 13 38 0b 00 00 "    # member
                 "06 2e 01 03 08 11 01 12 06 00 00 "    # function
                 "07 05 00 03 08 49 13 00 00 "          # parameter
                 "08 10 00 49 13 00 00 00")             # reference
    info = bytearray(struct.pack("<IHIBB", 0, 4, 0, 8, 1))
    control = len(info)
    info += b"\x02Control\0"
    member = len(info)
    info += struct.pack("<BI", 8 if reference else 3, control)
    writer = len(info)
    info += b"\x04Writer\0\x10\x05sink\0" + struct.pack("<IBB", member, 8, 0)
    pointer = len(info)
    info += struct.pack("<BI", 3, writer)
    info += b"\x06paint\0" + struct.pack("<QI", BASE+0x1000, len(code))
    info += b"\x07draw\0" + struct.pack("<I", pointer) + b"\0\0"
    struct.pack_into("<I", info, 0, len(info)-4)
    # Leave room for the two extra COFF section headers.
    data[0x200:0x200] = bytes(512)
    struct.pack_into("<H", data, 0x86, 4)
    struct.pack_into("<II", data, 0x98+56, 0x5000, 0x400)
    names = bytearray(4)
    for i, (label, section) in enumerate(((b".debug_info", info), (b".debug_abbrev", abbrev))):
        struct.pack_into("<I", data, 0x98+240+40*i+20, 0x400+512*i)
        header = 0x98+240+40*(i+2)
        struct.pack_into("<8sIIII", data, header, f"/{len(names)}".encode(), len(section),
                         (i+3)*4096, 512, len(data))
        struct.pack_into("<I", data, header+36, 0x42000040)
        data += section + bytes(512-len(section))
        names += label+b"\0"
    struct.pack_into("<I", names, 0, len(names))
    struct.pack_into("<I", data, 0x8c, len(data))
    return data+names


def check_slot_queries(exe, root):
    # The selector has no upper bound. No primary edge or reverse
    # reference can be derived from these physical rows.
    base = program(raw("488d15 39100000 4863048a 4801d0 ffe0"))
    struct.pack_into("<iii", base, 0x440, 0x1020 - 0x2040, 0x1030 - 0x2040, 0)
    base[0x220:0x22f] = raw("b9 2a000000 85d2 7405 e8 52000000 c3")
    base[0x230] = 0xc3
    path = root / "slot-query.exe"
    at = "explain call:rva:1029 1"

    def run_slot(data, *commands):
        path.write_bytes(data)
        text = ("\n".join(commands) + "\n").encode()
        lines = subprocess.check_output([exe, path, "--json=v1", "--gpu=off", session], input=text, timeout=20)
        pages = list(map(json.loads, lines.splitlines()))
        for i, reply in enumerate(pages):
            if reply.pop("scope_ref", None) == "prev":
                assert i and "scope" in pages[i-1], pages
                reply["scope"] = pages[i-1]["scope"]
        return pages

    for session in ("--session=full", "--session"):
        for trap in (False, True):
            data = bytearray(base)
            if trap:
                data[0x230:0x232] = raw("cc c3")
            page, rest, source, guards, before, calls, again, after = run_slot(
                data, at, "next", "origin 1029,ecx", "guards 1029", "xref call:1080",
                "calls entry", at, "xref call:1080")
            for reply in (page, rest, source, guards, again):
                assert "conditional slot +0x100e[0]" in reply.get("scope", ""), reply
                assert "selector range unproven" in reply["scope"], reply
            assert page["limited"] and page["lines"] == again["lines"], page
            assert "+0x1080" in str(page["lines"]) and rest["lines"] != page["lines"], rest
            assert source["lines"][0]["rva"] == 0x1020 and "0x2A" in str(source["lines"]), source
            assert guards["lines"][0]["rva"] == 0x1027, guards
            assert not before["lines"] and not after["lines"] and not calls["lines"]

        data = bytearray(base)
        data[0x230:0x237] = raw("b9 2b000000 eb ee")
        source, page, calls = run_slot(data, "origin 1029,ecx", at, "calls entry")
        assert {row["rva"] for row in source["lines"]} == {0x1020, 0x1030}, source
        for item in (source, page):
            assert "+0x100e[0..1]" in item["scope"], item
        assert page["lines"] == [{"rva": 0x1029, "text": "call +0x1080"}] and not calls["lines"], page

        data = bytearray(base)
        indices = (0x1020, 0x1030, 0x1020, 0x1020, 0x1020, 0x1030, 0x1020)
        struct.pack_into("<8i", data, 0x440, *(ip - 0x2040 for ip in indices), 0)
        branch, page = run_slot(data, "branch 1027", at)
        assert [row["rva"] for row in branch["lines"]] == [0x1027, 0x1025], branch
        for item in (branch, page):
            assert "+0x100e[0,2..4,6]" in item["scope"], item

        # The higher-address table is loaded first. Reading its first
        # word relative to the other base would point into the E8.
        data = program(raw("85d2 7410 488d15 3d100000 4863048a 4801d0 ffe0 "
                           "488d15 25100000 4863048a 4801d0 ffe0"))
        struct.pack_into("<iiii", data, 0x440, 0x1030-0x2040, 0x1048-0x2040, 0x1044-0x2048, 0)
        data[0x230:0x23f] = raw("b9 2a000000 85d2 7405 e8 42000000 c3")
        data[0x244] = data[0x248] = 0xc3
        page, calls = run_slot(data, "explain call:rva:1039 1", "calls entry")
        assert "+0x1022[0]" in page.get("scope", "") and "+0x1080" in str(page["lines"]), page
        assert not calls["lines"], calls

        # The encoded table still has row 0. Some partial selector
        # writes make that row impossible, others leave it available.
        for prefix, possible in (("b1 01", False), ("b1 00", True), ("b5 01", False),
                                 ("83 c9 01", False), ("83 e1 fe", True),
                                 ("0f b6 08 83 c1 02", False), ("0f b6 08 83 e9 02", True),
                                 ("b1 01 83 e9 01", True)):
            data = bytearray(base)
            start = raw(prefix)
            head = (start + raw("488d15") + struct.pack("<i", 0x1039-len(start)) +
                    raw("4863048a 4801d0 ffe0"))
            data[0x200:0x200+len(head)] = head
            page, slots = run_slot(data, at, f"explain {0x100e+len(start):x}[*] 4")
            assert bool(page.get("lines")) == possible, (prefix, page)
            assert slots["lines"][0]["rva"] == 0x1020, (prefix, slots)

        # Both unbounded tables must appear in the conditional path. A
        # chain is never an unconditional call edge or reverse reference.
        data = bytearray(base)
        data[0x220:0x230] = raw("488d15 39100000 4863048a 4801d0 ffe0")
        struct.pack_into("<iii", data, 0x460, 0x1038-0x2060, 0x1040-0x2060, 0)
        data[0x238:0x23f] = raw("90 e8 42000000 c3")
        data[0x240] = 0xc3
        nested = "explain call:rva:1039 1"
        before, page, calls, after, again = run_slot(
            data, "xref call:1080", nested, "calls entry", "xref call:1080", nested)
        assert "conditional slot path +0x100e[0] -> +0x102e[0]" in page.get("scope", ""), page
        assert "selector ranges unproven" in page["scope"] and page["lines"] == again["lines"], again
        assert "1080" in str(page["lines"]) and not calls["lines"], calls
        assert before["lines"] == after["lines"] == [], after
        for fault in ("index", "entry", "overlap", "trap", "unrelated", "self"):
            broken = bytearray(data)
            if fault == "index":
                # RCX is unchanged. Row 0 cannot lead to row 1 here.
                struct.pack_into("<ii", broken, 0x460, 0x1040-0x2060, 0x1038-0x2060)
            if fault == "entry":
                struct.pack_into("<i", broken, 0x460, 0x1039-0x2060)
            if fault == "overlap":
                struct.pack_into("<i", broken, 0x444, 0x103b-0x2040)
            if fault == "trap":
                broken[0x238] = 0xcc
            if fault == "unrelated":
                broken[0x220] = 0xc3
            if fault == "self":
                struct.pack_into("<i", broken, 0x460, 0x1020-0x2060)
            page, calls = run_slot(broken, nested, "calls entry")
            assert "error" in page and not calls["lines"], (fault, page, calls)

        # Same register name, new independent index. A third table
        # dispatches on the new RCX. The immediately preceding writes are
        # usable for both register and stack origins in the selected arm.
        longer = bytearray(base)
        struct.pack_into("<I", longer, 0x4e4, 0x107c)
        def arm(ip, table, prefix=""):
            head = raw(prefix) + raw("488d15")
            code = head + struct.pack("<i", table-ip-len(head)-4) + raw("4863048a 4801d0 ffe0")
            longer[ip-0xe00:ip-0xe00+len(code)] = code
        arm(0x1020, 0x2060, "4489c1")
        arm(0x1040, 0x2080)
        longer[0x238] = 0xc3
        longer[0x258] = 0xc3
        struct.pack_into("<ii", longer, 0x440, 0x1020-0x2040, 0)
        struct.pack_into("<iii", longer, 0x460, 0x1038-0x2060, 0x1040-0x2060, 0)
        struct.pack_into("<iii", longer, 0x480, 0x1058-0x2080, 0x1060-0x2080, 0)
        tail = raw("b92a000000 894c2420 85d2 7405 e8 0e000000 c3")
        longer[0x260:0x260+len(tail)] = tail
        multi = "explain call:106d 1"
        page, source, store, condition, calls, again = run_slot(
            longer, multi, "origin 106d,ecx", "origin 106d,mem32[rsp+32]", "guards 106d", "calls entry", multi)
        assert page["lines"] == again["lines"] and not calls["lines"], (page, calls)
        for item in (page, source, store, condition):
            assert "+0x100e[0] -> +0x1031[1] -> +0x104e[1]" in item.get("scope", ""), item
        assert source["lines"][0]["rva"] == 0x1060 and "0x2A" in str(source["lines"]), source
        assert store["lines"][0]["rva"] == 0x1065, store
        assert condition["lines"][0]["rva"] == 0x106b, condition
        # Query the downstream table first, including pagination. Do not
        # depend on warm-up from asking about a contained instruction.
        listing = "explain 104e[*] 1"
        head, rest, fragment, repeated, again = run_slot(
            longer, listing, "next", "explain 104e[1] 1", multi, listing)
        assert head["limited"] and head["lines"] == again["lines"], (head, again)
        assert [r["rva"] for v in (head, rest) for r in v["lines"]] == [0x1058, 0x1060]
        assert "+0x100e[0] -> +0x1031[1]" in head["scope"], head
        assert fragment["lines"][0]["rva"] == 0x1060 and "conditional" in fragment["scope"], fragment
        assert page["lines"] == repeated["lines"] and page["scope"] == repeated["scope"], repeated

        for failure in ("return", "immediate", "overlap", "writable", "trap", "decode", "root"):
            data = bytearray(base)
            if failure == "return":
                data[0x220] = 0xc3
            elif failure == "immediate":
                data[0x227:0x232] = raw("48 b8 e8 52000000 000000 c3")
            elif failure == "overlap":
                struct.pack_into("<i", data, 0x444, 0x102b - 0x2040)
            elif failure == "writable":
                struct.pack_into("<I", data, 0x98+240+40+36, 0xc0000040)
            elif failure == "decode":
                data[0x225:0x229] = raw("f0 90 90 90")
            elif failure == "root":
                struct.pack_into("<i", data, 0x440, 0x1029 - 0x2040)
            else:
                data[0x225:0x229] = raw("cc 90 90 90")
            page, calls = run_slot(data, at, "calls entry")
            assert "error" in page and not calls["lines"], (failure, page, calls)


def run(exe, root):
    check_slot_queries(exe, root)

    def check(name, data, want=None, reject=None, *extra):
        path = root / (name + ".exe")
        path.write_bytes(data)
        queries = ["asm func:entry", "explain entry", "explain detail=full entry", "xref 1080", *extra]
        if name.startswith("owner-"):
            queries[:3] = [q+" 96" for q in queries[:3]]
        output = subprocess.check_output([exe, path, "--json=v1", "--gpu=off", "--session=full"],
                                         input=("\n".join(queries) + "\n").encode(), timeout=20)
        pages = list(map(json.loads, output.splitlines()))
        proven = name in ("constructed-bp", "constructed-bx")
        for page in pages[:3]:
            text = "\n".join(item["text"] for item in page["lines"])
            assert ("unresolved indirect jump" in page.get("scope", "")) != (proven or name == "import"), (name, page)
            if name == "two-exits":
                assert page["scope"].count("interrupt transfer") == 1, page
                assert "conditional slots" not in page["scope"], page
            if want:
                assert want in text, (name, page)
            if reject:
                assert reject not in text, (name, page)
        assert any(row["text"] == "indirect-jump" for row in pages[3]["lines"]) == proven, (name, pages[3])
        return pages[4:]

    data = program(raw("ff 25 52 10 00 00"))
    struct.pack_into("<I", data, 0x98 + 240 + 40 + 36, 0xc0000040)
    check("unrelocated", data, None, "initial")
    relocations(data, 0x58)
    check("initializer", data, "initial +0x1080 (writable)", " -> +0x1080")
    # Duplicate records do not corroborate each other.
    relocations(data, 0x58, 0x58)
    check("duplicate", data, None, "initial")

    # A writable callback initially points to a local import wrapper.
    # Its tail transfer is conditional and does not add a caller xref.
    data = object_image(raw("ff 25 52 10 00 00"))
    struct.pack_into("<I", data, 0x98 + 240 + 40 + 36, 0xc0000040)
    struct.pack_into("<Q", data, 0x458, BASE+0x1080)
    relocations(data, 0x58)
    data[0x592:0x597] = b"free\0"
    data[0x280:0x285] = raw("e9 0b 00 00 00")
    data[0x290:0x296] = raw("ff 25 ba 10 00 00")
    check("initial-thunk", data, "if unchanged, jmp @+0x1080 => +0x1090 (cpp.dll!free)")
    data[0x280:0x286] = raw("ff 25 ca 10 00 00")
    check("initial-import", data, "if unchanged, jmp @+0x1080 => cpp.dll!free")
    data[0x280:0x288] = raw("75 02 ff 25 c8 10 00 00")
    check("initial-branch", data, "initial +0x1080", "if unchanged")

    # A null check selects a tail through a local epilogue. Report the
    # tested value at its own PC, without assuming the field is constant.
    guarded = data.copy()
    struct.pack_into("<II", guarded, 0x98+136, 0x2200, 36)
    struct.pack_into("<9I", guarded, 0x600, 0x1000,0x1050,0, 0x1080,0x1090,0, 0x10a0,0x10a1,0)
    guarded[0x280:0x28c] = raw("53 48 85 d2 74 02 5b c3 5b eb 15 90")
    refs, = check("initial-guard", guarded, "if unchanged, rdx == 0 @+0x1081, jmp @+0x1089 => +0x10a0",
                  " -> +0x1080", "xref 10a0")
    assert not any(v["text"].startswith("indirect-") for v in refs["lines"]), refs
    unowned = guarded.copy()
    struct.pack_into("<I", unowned, 0x98+140, 24)
    check("initial-unknown-tail", unowned, "initial +0x1080", "if unchanged")
    guarded[0x286:0x289] = raw("48 89 db")
    check("initial-overlap", guarded, "initial +0x1080", "if unchanged")
    guarded[0x284:0x286] = raw("74 1a")
    check("initial-outside", guarded, "initial +0x1080", "if unchanged")

    # The wrapper calls a second mutable slot through the actual object
    # passed by its caller. A nearby pointer is not evidence for a call.
    data = program(raw("48 8d 0d 19 10 00 00 ff 25 4b 10 00 00"))
    struct.pack_into("<I", data, 0x98 + 240 + 40 + 36, 0xc0000040)
    struct.pack_into("<I", data, 0x98 + 140, 24)
    struct.pack_into("<III", data, 0x4ec, 0x1080, 0x1088, 0)
    struct.pack_into("<Q", data, 0x428, BASE+0x10a0)
    data[0x280:0x288] = raw("53 48 89 cb ff 53 08 c3")
    relocations(data, 0x58, 0x28)
    refs, = check("initial-object", data, "if both slots unchanged, call @+0x1084 via [image+0x2020+0x8] => +0x10a0",
                  " -> +0x1080", "xref 10a0")
    assert not any(line["text"].startswith("indirect-") for line in refs["lines"]), refs
    relocations(data, 0x58)
    check("initial-missing", data, "initial +0x1080", "both slots")
    relocations(data, 0x58, 0x28, 0x28)
    check("initial-duplicate", data, "initial +0x1080", "both slots")
    relocations(data, 0x58, 0x28)
    data[0x281:0x284] = raw("48 31 db")
    check("initial-clobber", data, "initial +0x1080", "both slots")
    data[0x281:0x284] = raw("48 89 cb")
    data[0x200:0x20f] = raw("75 07 48 8d 0d 17 10 00 00 ff 25 49 10 00 00")
    check("initial-bypass", data, "initial +0x1080", "both slots")
    data[0x280:0x286] = raw("ff 25 a2 0f 00 00")
    check("initial-forward", data, "if both slots unchanged, jmp @+0x1080 via [image+0x2028] => +0x10a0")
    data[0x280:0x286] = raw("ff 25 d2 0f 00 00")
    check("initial-repeated", data, "initial +0x1080", "both slots")

    data, jump = release_image()
    check("owner-fast", data, "if vptr=+0x2070 => +0x1080", " -> +0x1080")
    # The equal branch may be taken. A non-shadow stack slot can carry
    # the receiver past the first call, but a different reload cannot.
    spilled = data.copy()
    code = raw("53 48 83 ec 30 48 8b 49 08 48 8b 41 08 4c 8d 41 08 "
               "48 ba 01 00 00 00 01 00 00 00 48 39 d0 74 06 48 83 c4 30 5b c3 "
               "48 8b 01 48 89 4c 24 20 48 c7 41 08 00 00 00 00 ff 50 10 "
               "48 8b 4c 24 20 48 8b 01 48 8b 40 18 48 83 c4 30 5b ff e0")
    spilled[0x200:0x200+len(code)] = code
    struct.pack_into("<I", spilled, 0x4e4, 0x1000+len(code))
    check("owner-spill", spilled, "if vptr=+0x2070 => +0x1080", " -> +0x1080")
    spilled[0x204+code.index(raw("48 8b 4c 24 20"))] = 0x28
    check("owner-other-spill", spilled, None, "_M_destroy")
    for name, before, after in (
        ("owner-count", "01 00 00 00 01 00 00 00", "01 00 00 00 02 00 00 00"),
        ("owner-predicate", "48 39 d0 75", "48 39 d0 74"),
        ("owner-mismatch", "48 c7 43 08", "48 c7 42 08"),
        ("owner-live", "48 c7 43 08 00", "48 c7 43 08 01"),
        ("owner-other-slot", "ff 50 10", "ff 50 08"),
        ("owner-stale", "ff 50 10 48 8b 03", "ff 50 10 48 8b 01"),
        ("owner-receiver", "48 89 d9 48 8b 40", "48 89 d1 48 8b 40"),
        ("owner-weak", "48 8b 40 18", "48 8b 40 10"),
    ):
        invalid = data.copy()
        pos = invalid.index(raw(before), 0x200, 0x280)
        invalid[pos:pos+len(raw(before))] = raw(after)
        check(name, invalid, None, "_M_destroy")
    invalid = data.copy()
    invalid[0x780+len(b"St16_Sp_counted_baseILN9__gnu_cxx12_Lock_policyE")] = ord("1")
    check("owner-policy", invalid, None, "_M_destroy")
    invalid = data.copy()
    struct.pack_into("<Q", invalid, 0x650, BASE+0x2240)
    check("owner-cycle", invalid, None, "_M_destroy")
    for vector in (False, True):
        check(f"owner-ctor-{vector}", owner_image(vector),
              "if ctor +0x1100 field +0x8 retains vptr=+0x2070 => +0x1080", " -> +0x1080")
    check("owner-other-field", owner_image(field=16), "5 RTTI vptr mappings [*]", "if ctor")
    check("owner-overwritten", owner_image(overwrite=True), "5 RTTI vptr mappings [*]", "if ctor")
    check("owner-ambiguous", owner_image(duplicate=True), "5 RTTI vptr mappings [*]", "if ctor")
    # Distinct stubs can share one terminal jump. Count mappings, keep
    # the exception explicit, and never turn a conditional tail into an edge.
    thunks = owner_image()
    for addr in (0x1080, 0x1090, 0x10a0):
        pos = addr - 0xe00
        code = raw("ba 18 00 00 00 e9") + struct.pack("<i", 0x10c0-addr-10)
        thunks[pos:pos+len(code)] = code
    thunks[0x2c0] = 0xc3
    check("owner-same-tail", thunks, "all tail +0x10c0")
    thunks[0x290] = 0xc3
    check("owner-one-exception", thunks, "4/5 tail +0x10c0, vptr +0x20a0 => +0x1090", "all tail")
    thunks[0x280] = 0xc3
    check("owner-two-exceptions", thunks, "5 RTTI vptr mappings [*]", "tail +0x10c0")
    query = f"explain {jump:x}"
    first, second, picked, absent = check("owner-query", data, "if vptr=+0x20a0 => +0x1090", "[*]",
        query+"[*] 1", query+"[*] 1 1", query+"[0x20a0]", query+"[0x20a8]")
    assert first["limited"] and len(first["lines"]) == 1 and first["lines"][0]["rva"] == 0x1080, first
    assert "vptr +0x2070" in first["lines"][0]["text"], first
    assert not second["limited"] and len(second["lines"]) == 1 and second["lines"][0]["rva"] == 0x1090, second
    assert "vptr +0x20a0" in second["lines"][0]["text"], second
    assert "if vptr=+0x20a0" in picked.get("scope", ""), picked
    assert "no matching vptr" in absent.get("error", ""), absent

    # Named global object, with an exported initializer. The low and
    # high callbacks may be installed by the same unaligned vector store.
    def callback_writer_image(off=0x30, *, call=False, tail="", change="", another=False, direct=False, scalar=False):
        def disp(target, end):
            return struct.pack("<i", target-end)
        if direct:
            entry = raw("ff 15" if call else "ff 25") + disp(0x2100, 0x1006)
        else:
            entry = raw("48 8b 15") + disp(0x2100, 0x1007) + raw("48 8b 42") + bytes([off])
            entry += raw("ff d0" if call else "ff e0")
        data = program(entry + raw("c3"))
        data.extend(bytes(0x200))
        struct.pack_into("<III", data, 0x98+240+40+8, 0x400, 0x2000, 0x400)
        struct.pack_into("<I", data, 0x98+240+40+36, 0xc0000040)
        struct.pack_into("<I", data, 0x98+240+8, 0x200)
        count = 3 if another else 2
        struct.pack_into("<II", data, 0x98+112, 0x2300, 0x90)
        struct.pack_into("<5I", data, 0x700+20, count, count, 0x2330, 0x2340, 0x2350)
        struct.pack_into("<3I", data, 0x730, 0x2100, 0x1100, 0x1180)
        struct.pack_into("<3I", data, 0x740, 0x2360, 0x2370, 0x2380)
        struct.pack_into("<3H", data, 0x750, 0, 1, 2)
        struct.pack_into("16s16s16s", data, 0x760, b"Current", b"Install", b"Replace")
        struct.pack_into("<I", data, 0x98+140, 12*count)
        writes = []
        for i in range(1,count):
            at = 0x1100+(i-1)*0x80
            start = at-0xe00
            init = b"" if direct else raw("48 8b 0d") + disp(0x2100, at+7)
            init += raw("48 8d 05") + disp(0x1080 if i==1 else 0x10a0, at+len(init)+7)
            if direct:
                writes.append(at+len(init))
                init += raw("48 89 05") + disp(0x2100, at+len(init)+7)
            elif scalar:
                init += raw(change)
                writes.append(at+len(init))
                init += raw("48 89 41 30")
            else:
                init += raw("66 48 0f 6e c0")
                init += raw("48 8d 05") + disp(0x1090, at+len(init)+7)
                init += raw("66 48 0f 6e c8 66 0f 6c c1") + raw(change)
                writes.append(at+len(init))
                init += raw("0f 11 41 30")
            init += raw(tail)+raw("c3")
            data[start:start+len(init)] = init
            struct.pack_into("<III", data, 0x4e0+12*i, at, at+len(init), 0)
        return data, writes

    for n, options, expected in (
        ("low", {}, [0x1080]),
        ("high", {"off":0x38}, [0x1090]),
        ("multiple", {"another":True}, [0x1080,0x10a0]),
        ("scalar", {"scalar":True}, [0x1080]),
        ("call", {"call":True}, [0x1080]),
        ("direct", {"direct":True}, [0x1080]),
        ("direct-call", {"direct":True,"call":True}, [0x1080]),
        ("direct-byte", {"direct":True,"tail":"c6 05 ec 0f 00 00 00"}, []),
        ("direct-before", {"direct":True,"tail":"89 05 ea 0f 00 00"}, []),
        ("direct-next", {"direct":True,"tail":"c6 05 f3 0f 00 00 00"}, [0x1080]),
        ("overwrite", {"tail":"c6 41 34 00"}, []),
        ("sibling", {"off":0x38,"tail":"c6 41 34 00"}, [0x1090]),
        ("clobbered", {"change":"31 c9"}, []),
        ("high-copy", {"change":"66 0f 6d c0","off":0x38}, [0x1090]),
        ("call-clobber", {"change":"ff d2"}, []),
        ("vector-clobber", {"change":"66 0f ef c0"}, []),
        ("zeroall", {"change":"c5 fc 77"}, []),
        ("upper-only", {"change":"c5 f8 77"}, [0x1080]),
        ("restore", {"change":"0f ae 0a"}, []),
        ("partial", {"scalar":True,"change":"b0 00"}, []),
        ("join", {"scalar":True,"change":"85 d2 74 02 31 c0"}, []),
        ("skipped", {"scalar":True,"change":"eb 04"}, []),
        ("wrong-field", {"off":0x28}, []),
    ):
        image_bytes, writes = callback_writer_image(**options)
        path = root / f"writer-{n}.exe"
        path.write_bytes(image_bytes)
        command = "calls" if options.get("call") else "asm func:"
        site = 0x1000 if options.get("direct") else 0x100b
        requests = [session_row(command, "entry"),f"explain {site:x}[*]",f"explain {site:x}[0x{writes[0]:x}]",
                    "xref 1080", "xref 1090"]
        result = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"],
            input=("\n".join(requests)+"\n").encode(), timeout=20)
        view, listing, selection, first, second = map(json.loads, result.splitlines())
        assert ("retained" in str(view["lines"]))==bool(expected), (n, view)
        assert [r["rva"] for r in listing.get("lines",[])]==expected, (n, listing)
        if expected:
            assert [r["text"] for r in listing["lines"]]==[f"write +0x{x:x}" for x in writes], listing
            assert f"if write +0x{writes[0]:x} retained" in selection["scope"], selection
            assert selection["lines"][0]["rva"]==expected[0], selection
        for refs in (first, second):
            assert not any(r["text"] in ("indirect-call","indirect-jump") for r in refs["lines"]), refs

    # A caller can install a third, completely external target. Keep
    # this witness separate from the literal target mapping and xrefs.
    for n, direct, code, reg in (
        ("open", True, "48 89 0d 79 0f 00 00 c3", "rcx"),
        ("external-only", True, "48 89 0d 79 0f 00 00 c3", "rcx"),
        ("forward", True, "4c 89 c8 48 89 05 76 0f 00 00 c3", "r9"),
        ("guard", True, "48 85 c9 74 07 48 89 0d 74 0f 00 00 c3", None),
        ("truncated", True, "89 c9 48 89 0d 77 0f 00 00 c3", None),
        ("replaced", True, "48 89 0d 79 0f 00 00 c6 05 73 0f 00 00 00 c3", None),
        ("object", False, "48 8b 05 79 0f 00 00 48 89 50 30 c3", "rdx"),
        ("other", False, "48 8b 05 79 0f 00 00 48 89 50 38 c3", None),
    ):
        data, _ = callback_writer_image(another=True, direct=direct)
        if n == "external-only":
            data[0x300] = 0xc3
        setter = raw(code)
        data[0x380:0x380+len(setter)] = setter
        struct.pack_into("<I", data, 0x4e0+12*2+4, 0x1180+len(setter))
        path = root / f"setter-{n}.exe"
        path.write_bytes(data)
        site = 0x1000 if direct else 0x100b
        result = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"],
            input=f"asm func:entry\nexplain {site:x}[*]\nxref 1080\n".encode(), timeout=20)
        view, listing, refs = map(json.loads, result.splitlines())
        text = str(view["lines"])
        assert ("setter " in text) == bool(reg), (n, view)
        if reg:
            assert f"setter +0x1180({reg})" in text, (n, view)
        if n == "external-only":
            assert listing.get("error") and "retained" not in text, (listing, view)
        else:
            assert [r["rva"] for r in listing["lines"]] == [0x1080], (n, listing)
        assert not any(r["text"] == "indirect-jump" for r in refs["lines"]), refs

    # Only the entry points are exported. The private callback is both
    # installed by a literal store and replaceable through a separate API.
    # The second qword of a struct copy has its own field and destination.
    for n, prefix, source, target, tail, expected in (
        ("private", "", "48 89 15", 0x2100, "c3", "(rdx)"),
        ("leaf", "", "48 89 15", 0x2100, "c3", "(rdx)"),
        ("no-ret", "", "48 89 15", 0x2100, "cc", None),
        ("high", "83 f9 01 74 01 c3", "f3 0f 6f 42 10 0f 29 05", 0x20f8, "c3", "([rdx+0x18]) if ecx=0x1"),
        ("low", "85 c9 75 0c", "f3 0f 6f 42 10 0f 11 05", 0x2100, "c3", "([rdx+0x10]) if ecx=0x0"),
        ("scalar", "83 f9 01 74 05 83 f9 02 74 01 c3", "48 8b 42 20 48 89 05", 0x2100, "c3",
         "([rdx+0x20]) if ecx=0x2"),
        ("duplicate", "83 f9 01 74 05 83 f9 01 74 01 c3", "48 89 15", 0x2100, "c3", None),
        ("wrong-lane", "", "f3 0f 6f 42 10 0f 29 05", 0x2108, "c3", None),
        ("address", "", "48 8d 42 20 48 89 05", 0x2100, "c3", None),
        ("index", "", "48 8b 04 0a 48 89 05", 0x2100, "c3", None),
        ("truncated", "", "8b 42 20 48 89 05", 0x2100, "c3", None),
        ("clobbered", "", "48 8b 42 20 48 89 05", 0x2100, "c6 05 6e 0f 00 00 00 c3", None),
    ):
        data, writes = callback_writer_image(another=True, direct=True)
        struct.pack_into("<I", data, 0x730, 0)
        code = raw(prefix)+raw(source)
        code += struct.pack("<i", target-(0x1180+len(code)+4))+raw(tail)
        data[0x380:0x380+len(code)] = code
        struct.pack_into("<I", data, 0x4e0+12*2+4, 0x1180+len(code))
        if n in ("leaf", "no-ret"):
            struct.pack_into("<I", data, 0x98+140, 24)
        path = root / f"private-setter-{n}.exe"
        path.write_bytes(data)
        output = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"],
            input=b"asm func:entry\nexplain 1000[*]\nxref 1080\n", timeout=20)
        view, listing, refs = map(json.loads, output.splitlines())
        text = str(view["lines"])
        assert ("setter " in text) == bool(expected), (n, view)
        if expected:
            assert "setter +0x1180"+expected in text, (n, view)
        assert [(x["rva"], x["text"]) for x in listing["lines"]] == [(0x1080, f"write +0x{writes[0]:x}")], listing
        assert not any(r["text"] == "indirect-jump" for r in refs["lines"]), refs

    # Exported descriptors with a common self-typed header. This layout
    # is independent of any runtime library, name convention or ABI offset.
    data = program(raw("48 8b 41 10 48 8b 40 28 48 8b 40 18 ff e0"))
    data.extend(bytes(0x200))
    struct.pack_into("<III", data, 0x98+240+40+8, 0x400, 0x2000, 0x400)
    struct.pack_into("<I", data, 0x98+240+40+36, 0xc0000040)
    struct.pack_into("<II", data, 0x98+112, 0x2300, 0x90)
    struct.pack_into("<5I", data, 0x700+20, 3, 3, 0x2330, 0x2340, 0x2350)
    struct.pack_into("<3I", data, 0x730, 0x2100, 0x2140, 0x2180)
    struct.pack_into("<3I", data, 0x740, 0x2360, 0x2370, 0x2380)
    struct.pack_into("<3H", data, 0x750, 0, 1, 2)
    struct.pack_into("16s16s16s", data, 0x760, b"Alpha", b"Beta", b"Meta")
    cells = {0x110:0x2180, 0x150:0x2180, 0x190:0x2180, 0x128:0x21c0, 0x168:0x2200,
             0x1d8:0x1080, 0x218:0x1090}
    for offset, value in cells.items():
        struct.pack_into("<Q", data, 0x400+offset, BASE+value)
    relocations(data, *sorted(cells))
    both, first, second, missing = check("descriptors", data, "2 exported descriptor mappings [*] if slots unchanged",
        " -> +0x1080", "explain 100c[*] 8", "explain 100c[0x2100]", "explain detail=full 100c[0x2140]", "explain 100c[0x2180]")
    assert [(v["rva"],v["text"]) for v in both["lines"]] == [
        (0x1080, "descriptor +0x2100 Alpha"), (0x1090, "descriptor +0x2140 Beta")], both
    assert "if descriptor=+0x2100 and slots unchanged" in first["scope"], first
    assert "if descriptor=+0x2140 and slots unchanged" in second["scope"], second
    assert "no matching descriptor" in missing["error"], missing
    # A descriptor may hold the method inline. The receiver may also
    # come from a previous call. The two loads do not read the pointee
    # of the method as if it were another table.
    direct = data.copy()
    struct.pack_into("<Q", direct, 0x528, BASE+0x1080)
    struct.pack_into("<Q", direct, 0x568, BASE+0x1090)
    for name, prefix, site in (("argument", "48 8b 41 10", "1004"),
                               ("result", "e8 8b000000 48 8b 40 10", "1009")):
        inline = direct.copy()
        body = raw(prefix+" ff 60 28")
        inline[0x200:0x200+len(body)] = body
        inline[0x290:0x293] = raw("ff e2 cc")
        listed, chosen = check("inline-"+name, inline, "2 exported descriptor mappings [*] if slots unchanged",
                               " -> +0x1080", f"explain {site}[*]", f"explain {site}[0x2140]")
        assert listed["lines"] == both["lines"], listed
        assert "if descriptor=+0x2140 and slots unchanged" in chosen["scope"], chosen
        struct.pack_into("<Q", inline, 0x568, BASE+0x2100)  # data, not a method
        check("inline-data-"+name, inline, None, "descriptor mappings")
    # Fill the layout cache with misses in one session, then request
    # another method. Its pages must outlive the temporary result vector.
    many = direct.copy()
    body = raw("48 89 cb") + b"".join(
        raw("48 8b 43 10 ff 90") + struct.pack("<I", 0x100+8*i) for i in range(66))
    tail = 0x1100 + len(body) + 4
    body += raw("48 8b 43 10 ff 60 28")
    struct.pack_into("<III", many, 0x4e0, 0x1100, 0x1100+len(body), 0)
    struct.pack_into("<III", many, 0x98+240+8, 0x400, 0x1000, 0x400)
    struct.pack_into("<I", many, 0x98+240+40+20, 0x600)
    many[0x400:0x400] = bytes(512)
    many[0x300:0x300+len(body)] = body
    path = root / "many-layouts.exe"
    path.write_bytes(many)
    commands = f"asm func:1100 200\nexplain {tail:x}[*] 1\nnext\nexplain {tail:x}[0x2140]\n"
    pages = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"], input=commands.encode(), timeout=20)
    view, a, b, choice = map(json.loads, pages.splitlines())
    assert "2 exported descriptor mappings" in str(view["lines"]), view["lines"][-3:]
    assert a["lines"] + b["lines"] == both["lines"], (a, b)
    assert "if descriptor=+0x2140" in choice["scope"], choice
    # A method pointer at offset zero and an RBP-held descriptor table
    # are common for arithmetic and comparison protocols. A call through
    # the table retains a fall-through and supports the same selection.
    for name, suffix, site, call, abi in (
        ("jump", "ff 65 00", 0x1008, False, False),
        ("call", "ff 55 00 c3", 0x1008, True, False),
        ("register", "48 8b 45 00 ff d0 c3", 0x100c, True, False),
        ("nested", "e8 53 00 00 00 ff 65 00", 0x100d, False, False),
        ("saved", "e8 53 00 00 00 ff 65 00", 0x100d, False, True),
    ):
        mixed = data.copy()
        body = raw("48 8b 41 10 48 8b 68 28 " + suffix)
        mixed[0x200:0x200+len(body)] = body
        mixed[0x260:0x266] = raw("55 ff d2 5d c3 90" if abi else "e8 3b 00 00 00 c3")
        struct.pack_into("<II", mixed, 0x98+136, 0x20e0, 24)
        struct.pack_into("<III", mixed, 0x4ec, 0x1060, 0x1066, 0)
        struct.pack_into("<Q", mixed, 0x5c0, BASE+0x1080)
        struct.pack_into("<Q", mixed, 0x600, BASE+0x1090)
        relocations(mixed, *sorted([*cells,0x1c0,0x200]))
        path = root / ("descriptor-"+name+".exe")
        path.write_bytes(mixed)
        command = "calls" if call else "asm func:"
        commands = session_row(command, "entry 64") + f"\nexplain {site:x}[*]\nexplain {site:x}[0x2140]\nxref 1090\n"
        out = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"], input=commands.encode(), timeout=20)
        view, listed, selected, refs = map(json.loads, out.splitlines())
        assert "2 exported descriptor mappings" in str(view["lines"]), (name, view)
        assert [v["rva"] for v in listed["lines"]] == [0x1080,0x1090], (name, listed)
        assert "slots unchanged" in selected["scope"], (name, selected)
        for page in (listed, selected):
            assert ("assumes ABI" in page["scope"]) == abi, (name, page)
        assert not any(v["text"] in ("indirect-call","indirect-jump") for v in refs["lines"]), refs
    for reason in ("cycle", "duplicate", "loader", "missing", "inside"):
        bad = data.copy()
        if reason=="cycle":
            struct.pack_into("<Q", bad, 0x590, BASE+0x2140)
        elif reason=="duplicate":
            relocations(bad, *sorted(cells), 0x1d8)
        elif reason=="loader":
            struct.pack_into("<II", bad, 0x98+112+12*8, 0x21d8, 8)
        elif reason=="missing":
            relocations(bad, *(x for x in cells if x!=0x168))
        else:
            struct.pack_into("<Q", bad, 0x618, BASE+0x1001)
        check("bad-descriptor-"+reason, bad, None, "exported descriptor mappings")

    # A typed child receives the address of a separate object embedded
    # in the factory owner. Both primary vptr stores must be present.
    def linked_image(*, offset=0x20, member=8, owner=b"5Board", other=False, guarded=False,
                     overwrite="", factory_tail="", vector=False, static=False, bad_guard=False, adjust=""):
        field = raw("48 8b 49 08 48 8b 01 ff 60 08")
        if static:
            field = raw("4c 8b 01 4d 8b 00 48 8d 05")+struct.pack("<i", (0x1080 if bad_guard else 0x1090)-0x100d)+raw("49 39 c0 75 01 90")+field
        data = object_image(field)
        struct.pack_into("<I", data, 0x98+240+8, 0x200)
        for tab, info, string, name in ((0x2220,0x2280,0x22b0,b"5Board"),(0x2250,0x2290,0x22c0,b"4Node")):
            struct.pack_into("<3Q", data, tab-0x1c10, 0, BASE+info, BASE+0x1090)
            struct.pack_into("<QQ", data, info-0x1c00, BASE+0x2160, BASE+string)
            struct.pack_into("16s", data, string-0x1c00, name)
        struct.pack_into("<Q", data, 0x6d0, BASE+0x2250)
        relocations(data, 0x68,0x70,0x78,0xa0,0xa8,0x218,0x220,0x248,0x250,0x2d0)

        def rip(at, code, op, target):
            code += raw(op)
            code += struct.pack("<i", target-(at+len(code)+4))

        ctor = bytearray()
        rip(0x1100, ctor, "48 8d 05", 0x2220)
        ctor += raw("48 89 01")
        rip(0x1100, ctor, "48 8d 05", 0x2070)
        ctor += raw("48 89 41 20")+raw(overwrite)+raw("c3")
        factory = bytearray()
        if vector:
            rip(0x1160, factory, "f3 0f 7e 05", 0x22d0)
            factory += raw("66 0f 6c c0")
        if adjust:
            factory += raw(adjust)
        else:
            factory += raw("4c 8b 51 18 49 8d 42" if guarded else "48 8d 41")
            factory.append(offset)
        at = 0x1160+len(factory)
        factory += raw("48 89 4a" if adjust else "48 89 42")+bytes([member])
        if vector:
            factory += raw("0f 11 02")
        else:
            rip(0x1160, factory, "48 8d 05", 0x2250)
            factory += raw("49 89 00" if other else "48 89 02")
        if guarded:
            factory += raw("4d 8b 5a 20 4d 8b 1b")
            rip(0x1160, factory, "48 8d 05", 0x10a0 if bad_guard else 0x1000)
            factory += raw("49 39 c3 74 01 90")
        factory += raw(factory_tail)+raw("c3")
        data[0x300:0x300+len(ctor)] = ctor
        data[0x360:0x360+len(factory)] = factory
        struct.pack_into("<II", data, 0x98+136, 0x2300, 36)
        struct.pack_into("<9I", data, 0x700, 0x1000,0x1050,0,0x1100,0x1100+len(ctor),0,0x1160,0x1160+len(factory),0)
        struct.pack_into("<II", data, 0x98+112, 0x2330, 0xd0)
        struct.pack_into("<5I", data, 0x730+20, 3,3,0x2360,0x2370,0x2380)
        struct.pack_into("<3I", data, 0x760, 0x1000,0x1100,0x1160)
        labels = [b"_ZN5Board4showEP4Node" if static else b"_ZNK4Node4showEv",
                  b"_ZN5BoardC2Ev", b"_ZN"+owner+b"4makeEv"]
        order = sorted(range(3), key=labels.__getitem__)
        struct.pack_into("<3I", data, 0x770, *(0x2390+32*i for i in order))
        struct.pack_into("<3H", data, 0x780, *order)
        struct.pack_into("32s32s32s", data, 0x790, *labels)
        return data, at, 0x1000+len(field)-3

    for reason, options in (("direct", {}), ("vector", dict(vector=True, member=0x18)),
                            ("add", dict(adjust="48 83 c1 20")), ("sub", dict(adjust="48 83 c1 30 48 83 e9 10")),
                            ("independent", dict(guarded=True, owner=b"4Else")), ("static", dict(static=True))):
        data, at, site = linked_image(**options)
        if reason=="vector":
            data[0x203] = 0x18
        listed, target = check("factory-"+reason, data, f"from +0x{at:x} retains Widget => +0x1080", " -> +0x1080",
                               f"explain {site:x}[*]", f"explain {site:x}[0x2070] 1")
        assert [r["rva"] for r in listed["lines"]] == [0x1080], listed
        assert "field set +0x" in listed["lines"][0]["text"] and "field set +0x" in target["scope"], target
    for reason, options in (("offset", dict(offset=0x28)), ("member", dict(member=0x10)),
                            ("owner", dict(owner=b"4Else")), ("other", dict(other=True)),
                            ("partial", dict(overwrite="c6 41 22 00")), ("index", dict(factory_tail="c6 04 0a 00")),
                            ("narrow", dict(adjust="83 c1 20")), ("wrong-delta", dict(adjust="48 83 c1 28")),
                            ("guard", dict(guarded=True,bad_guard=True)), ("static-guard", dict(static=True,bad_guard=True)),
                            ("overlap", dict(vector=True)), ("clobber", dict(factory_tail="c6 42 0e 00"))):
        data, _, _ = linked_image(**options)
        check("factory-invalid-"+reason, data, None, "=> +0x1080")

    # COFF type identities come from the locator and its base graph.
    # No imported C++ runtime or exported function name is required.
    def ms_table(code):
        data = program(code)
        data.extend(bytes(0x200))
        struct.pack_into("<III", data, 0x98 + 240 + 40 + 8, 0x400, 0x2000, 0x400)
        struct.pack_into("<QQQ", data, 0x468, BASE+0x2100, BASE+0x1000, BASE+0x1080)
        struct.pack_into("<6I", data, 0x500, 1, 0, 0, 0x2180, 0x2120, 0x2100)
        struct.pack_into("<4I", data, 0x520, 0, 0, 1, 0x2130)
        struct.pack_into("<I", data, 0x530, 0x2140)
        struct.pack_into("<7I", data, 0x540, 0x2180, 0, 0, 0xffffffff, 0, 0x40, 0x2120)
        struct.pack_into("<QQ", data, 0x580, BASE+0x2220, 0)
        name = b".?AVWidget@draw@@\0"
        data[0x590:0x590+len(name)] = name
        relocations(data, 0x68, 0x70, 0x78, 0x180)
        return data

    # Four tables share one implementation. The alternate override and
    # the identities of all five classes must remain individually usable.
    aliases = object_image(raw("48 8b 01 ff 60 08"))
    offsets = [0x68, 0x70, 0x78, 0xa0, 0xa8]
    for i, off in enumerate((0x210, 0x240, 0x270, 0x2a0)):
        meta, name = 0x2c0+i*16, 0x300+i*16
        struct.pack_into("<4Q", aliases, 0x400+off-16, 0, BASE+0x2000+meta,
                         BASE+0x1000, BASE+(0x1090 if i == 3 else 0x1080))
        struct.pack_into("<2Q", aliases, 0x400+meta, BASE+0x2160, BASE+0x2000+name)
        struct.pack_into("16s", aliases, 0x400+name, f"6Thing{i}".encode())
        offsets.extend((off-8, off, off+8, meta, meta+8))
    relocations(aliases, *sorted(offsets), at=0x360)
    listed, chosen = check("virtual-aliases", aliases,
                           "4 vptrs => +0x1080, Thing3 => +0x1090 ; +0x1003[*]", ", ...",
                           "explain 1003[*] 8", "explain 1003[0x22a0] 1")
    assert [r["rva"] for r in listed["lines"]] == [0x1080]*4+[0x1090], listed
    for row, name in zip(listed["lines"], ("Widget", "Thing0", "Thing1", "Thing2", "Thing3")):
        assert name in row["text"], row
    assert "if vptr=+0x22a0 Thing3" in chosen["scope"], chosen

    ms = ms_table(raw("48 8b 01 ff 60 08"))
    listed, selected, missing = check("ms-tail", ms, "if draw::Widget => +0x1080", " -> +0x1080",
                                      "explain 1003[*]", "explain 1003[0x2070] 1", "explain 1003[0x2078]")
    assert [r["rva"] for r in listed["lines"]] == [0x1080] and "vptr +0x2070 draw::Widget" in listed["lines"][0]["text"], listed
    assert "if vptr=+0x2070" in selected["scope"] and "no matching vptr" in missing["error"], (selected, missing)
    # The RDX argument has a different subobject layout from the method's
    # RCX receiver. The MSVC namespace backreference is significant.
    def ms_views(code, name=b""):
        data = ms_table(raw(code))
        if name:
            export_entry(data, name)
        struct.pack_into("<2I", data, 0x524, 1, 2)
        struct.pack_into("<I", data, 0x534, 0x21b0)
        struct.pack_into("<I", data, 0x544, 1)
        struct.pack_into("<6I", data, 0x5b0, 0x21d0, 0, 8, 0xffffffff, 0, 0)
        struct.pack_into("<QQ24s", data, 0x5d0, BASE+0x2220, 0, b".?AVCanvas@draw@@")
        struct.pack_into("<6I", data, 0x600, 1, 8, 0, 0x2180, 0x2120, 0x2200)
        struct.pack_into("<3Q", data, 0x638, BASE+0x2200, BASE+0x1090, BASE+0x10a0)
        relocations(data, 0x68, 0x70, 0x78, 0x180, 0x1d0, 0x238, 0x240, 0x248)
        return data

    argument = ms_views("48 8b 02 ff 60 08", b"?paint@Widget@draw@@UEAAHPEAVCanvas@2@@Z")
    check("ms-argument", argument, "if draw::Widget@+0x8 => +0x10a0", "=> +0x1080")
    check("ms-offset", ms_views("48 8b 41 08 ff 60 08"), "draw::Widget@+0x8 => +0x10a0", "=> +0x1080")
    for off, bad in ((0x5b8, 16), (0x5bc, 0), (0x5c4, 4), (0x604, 16), (0x544, 0)):
        other = argument.copy()
        struct.pack_into("<I", other, off, bad)
        check(f"ms-view-invalid-{off:x}", other, None, "=>")
    export_entry(argument, b"?paint@Widget@draw@@UEAAHPEAVCanvas@other@@@Z")
    check("ms-view-namespace", argument, None, "=>")
    for vector in (False, True):
        mapping, selected = check(f"forward-{vector}", forwarded_image(vector),
            "if field +0x18 from +0x1100 (call +0x110e) retains Widget => +0x1080", " -> +0x1080",
            "explain 1007[*]", "explain 1007[0x2070]")
        assert len(mapping["lines"]) == 1 and mapping["lines"][0]["rva"] == 0x1080, mapping
        assert "if vptr=+0x2070" in selected.get("scope", ""), selected
    # Reload a saved receiver after a direct call. Its stack position is
    # outside the home area, but a callee can still write through an alias.
    # Check both sides of the interval and the conditional mapping as well.
    for label, setup, helper, live in (
        ("read", "488d4c2420", "488b01", True),
        ("next", "488d4c2428", "488911", True),
        ("before", "488d4c2420", "488951f8", True),
        ("homes", "", "4889542420", True),
        ("reload", "488d442428 4889442430 488b4c2430", "488911", True),
        ("reload-hit", "488d442420 4889442430 488b4c2430", "488911", False),
        ("torn", "488d442428 4889442430 c644243107 488b4c2430", "488911", False),
        ("nested-home", "", "4889542420", True),
        ("nested-local", "", "4889542428", True),
        ("nested-return", "", "4889542430", False),
        ("nested-both", "488d4c2420", "4889542420 48895108", True),
        ("nested-outer", "", "4889542458", False),
        ("nested-last", "", "668954245f", False),
        ("nested-next", "", "4889542460", True),
        ("opaque", "", "ffe0", True),
        ("escaped", "488d4c2420", "ffe0", False),
        ("escape-kill", "488d4c2420 0fc8", "488911", False),
        ("escape-barrier", "488d4c2420 0faee8", "488911", False),
        ("prior-kill", "", "0fc8 4889542428", False),
        ("prior-call", "", "4883ec28 ffd0 48895c2450 4883c428", False),
        ("unknown-first", "", "85c0 7403 41ffe1 4889542428", False),
        ("unknown-second", "", "85c0 7406 4889542428 c3 41ffe1", False),
        ("partial-rmw", "", "6687542427", False),
        ("disjoint", "488d4c2420", "85d2 7405 48895108 c3 48895110", True),
        ("replace", "488d4c2420", "488911", False),
        ("last", "4c8d442420", "6641895007", False),
        ("first", "488d4c2428", "668951f7", False),
        ("join", "488d4c2420", "85d2 7403 488911", False),
        ("direct", "", "4889542428", False),
        ("unknown", "488d4c2420", "498911", False),
        ("copied", "488d442428 4889c1", "488951f8", False),
    ):
        data = forwarded_image()
        body = raw("4883ec38 48894c2420 " + setup)
        body += b"\xe8" + struct.pack("<i", 0x1070 - (0x1000 + len(body) + 5))
        body += raw("488b4c2420 4883c438 488b4918 488b01 ff6008")
        data[0x200:0x200+len(body)] = body
        struct.pack_into("<I", data, 0x854, 0x1000+len(body))
        child = raw(helper+" c3")
        if label.startswith("nested-"):
            data[0x260:0x260+len(child)] = child
            child = raw("4883ec28 e8") + struct.pack("<i", 0x1060-0x1079) + raw("4883c428 c3")
        data[0x270:0x270+len(child)] = child
        site = 0x1000+len(body)-3
        marker = "if saved stack slot unchanged"
        want = marker if label == "opaque" else "retains Widget => +0x1080"
        (mapping,) = check("forward-spill-"+label, data,
                           want if live else None,
                           " -> +0x1080" if live else "=> +0x1080", f"explain {site:x}[*]")
        assert any(r["rva"] == 0x1080 for r in mapping.get("lines", [])) == live, (label, mapping)
        if live:
            assert (marker in mapping.get("scope", "")) == (label == "opaque"), (label, mapping)

    check("forward-secondary", forwarded_image(base=b"7Control", table=0x22d0), "Widget@+0x8 => +0x10a0")
    check("forward-mismatched-base", forwarded_image(base=b"7Control"), None, "Widget")
    check("forward-other-field", forwarded_image(member=0x40), None, "Widget")
    check("forward-changed-field", forwarded_image(extra=raw("48 89 44 24 38")), None, "Widget")
    check("forward-changed-vptr", forwarded_image(replace=raw("89 4c 24 34")), None, "Widget")
    check("forward-unknown-index", forwarded_image(extra=raw("66 42 89 54 04 20")), None, "Widget")
    # The unsigned bound keeps a two-byte write below the pointer. One
    # byte more permits overlap. The other branch skips the call entirely.
    check("forward-bound", forwarded_image(extra=raw("49 83 f8 16 77 10 66 42 89 54 04 20")),
          "Widget => +0x1080")
    check("forward-overlap", forwarded_image(extra=raw("49 83 f8 17 77 10 66 42 89 54 04 20")),
          None, "Widget")
    check("forward-probe", forwarded_image(probe=raw("51 48 85 c0 74 03 48 29 c1 59 c3")),
          "Widget => +0x1080")
    check("forward-clobbered", forwarded_image(probe=raw("51 48 85 c0 74 03 48 29 c2 59 c3")),
          None, "Widget")
    data = forwarded_image()
    data[0x208:0x20b] = raw("50 08 c3")  # The same transfer as a call followed by RET.
    struct.pack_into("<I", data, 0x854, 0x100b)
    path = root / "forward-call.exe"
    path.write_bytes(data)
    output = subprocess.check_output([exe, path, "--json=v1", "--gpu=off", "--session=full"],
        input=b"asm func:entry\nexplain 1007[*]\nxref 1080\n", timeout=20)
    body, mapping, refs = map(json.loads, output.splitlines())
    assert "retains Widget => +0x1080" in str(body["lines"]), body
    assert len(mapping["lines"]) == 1 and mapping["lines"][0]["rva"] == 0x1080, mapping
    assert all(line["text"] != "indirect-call" for line in refs["lines"]), refs
    gnu = gnu_views()
    check("gnu-ancestor", gnu, "if Widget@+0x8 => +0x10a0", "=> +0x1080")
    # A second implementation of Control shares the same method address.
    # The destination is listed once, retaining both receiver conditions.
    shared = gnu.copy()
    struct.pack_into("<4Q", shared, 0x440, 0, BASE+0x2360, BASE+0x1090, BASE+0x10a0)
    struct.pack_into("16s", shared, 0x750, b"6Gadget")
    struct.pack_into("<3Q", shared, 0x760, BASE+0x2318, BASE+0x2350, BASE+0x2260)
    relocations(shared, 0x48, 0x50, 0x58, 0x68, 0x70, 0x78, 0x218, 0x228, 0x250, 0x2c8, 0x2d0, 0x2d8)
    check("shared-override", shared, "if Gadget | Widget@+0x8 => +0x10a0", "=> +0x10a0,")
    static = gnu.copy()
    static[0x202] = 1  # RCX may be a static helper's first explicit argument.
    struct.pack_into("<Q", static, 0x470, BASE+0x1090)
    check("static-or-member", static, None, "=>")
    export_entry(static, b"_ZNK6Widget5paintERK7Control")
    check("qualified-member", static, "if Widget => +0x1080", "=> +0x10a0")

    field = raw("48 8b 49 08 48 8b 01 ff 60 08")
    record = writer_image(field)
    refs, = check("field", record, "if draw->sink (Control*) is Widget@+0x8 => +0x10a0", "=> +0x1080",
                  "xref 10a0")
    assert all(row["text"] != "indirect-jump" for row in refs["lines"]), refs
    # The complete type is a template specialization with its own table.
    struct.pack_into("16s", record, 0x6b0, b"6WidgetILi4EE")
    check("field-template", record, "Widget<4>@+0x8 => +0x10a0")
    struct.pack_into("16s", record, 0x8b0, b"N3alt7ControlE")
    check("field-ambiguous", record, None, "=>")
    frame = raw("48 83 ec 38 48 89 4c 24 28 e8 82000000 48 8b 4c 24 28") + field[:-3] + raw("48 83 c4 38 ff 60 08")
    check("field-reference", writer_image(frame, True),
          "if draw->sink (Control&) is Widget@+0x8 => +0x10a0 (Win64 ABI)")
    check("field-shadow", writer_image(frame.replace(b"\x24\x28", b"\x24\x18")), None, "=>")
    check("field-partial", writer_image(frame[:14]+raw("c6 44 24 2a 00")+frame[14:]), None, "=>")
    check("field-conflict", writer_image(raw("85 c0 74 06 48 8b 4a 08 eb 04")+field), None, "=>")
    check("field-interior", writer_image(field.replace(b"\x49\x08", b"\x49\x04")), None, "=>")
    for off, bad in ((0x630, 0x803), (0x630, 0x800), (0x650, BASE+0x2200), (0x6c0, -16)):
        other = gnu.copy()
        struct.pack_into("<q", other, off, bad)
        check(f"gnu-ancestor-invalid-{off:x}-{bad:x}", other, None, "=>")

    # A checked conversion from Panel* to Control* in a separate getter.
    # Both the source and the destination must occur in the same object.
    cast = gnu.copy()
    cast.extend(bytes(0x200))
    struct.pack_into("<III", cast, 0x98+240+40+8, 0x600, 0x2000, 0x600)
    struct.pack_into("<II", cast, 0x98+112, 0, 0)
    struct.pack_into("<II", cast, 0x98+136, 0x20e0, 24)
    struct.pack_into("<III", cast, 0x4ec, 0x1060, 0x107f, 0)
    struct.pack_into("<I", cast, 0x500, 0x2400)
    struct.pack_into("16s", cast, 0x570, b"libstdc++-6.dll")
    for pos in (0x800, 0x700):
        struct.pack_into("<5Q", cast, pos, 0x2190, 0x21c0, 0x2440, 0x2480, 0)
    struct.pack_into("48s", cast, 0x842, b"_ZTVN10__cxxabiv121__vmi_class_type_infoE")
    struct.pack_into("18s", cast, 0x882, b"__dynamic_cast")
    cast[0x200:0x20b] = raw("e8 5b000000 48 8b 00 ff 60 08")
    cast[0x260:0x274] = raw("48 8d 15 19120000 4c 8d 05 f2110000 ff 25 a4120000")
    check("cross-cast", cast, "if Widget@+0x8 => +0x10a0", "=> +0x1080")
    cast[0x263] += 1
    check("cross-cast-unrelated", cast, None, "=>")
    cast[0x263] -= 1
    cast[0x570] = ord("x")
    check("cross-cast-unknown", cast, None, "=>")
    cast[0x570] = ord("l")
    # A typeid comparison identifies the dynamic type. It does not select
    # the primary address point when the receiver's own offset is unknown.
    # Return the receiver on a type match and delegate to a fallback on
    # mismatch. A receiver-or-null getter can be simplified by pointer flow.
    type_check = raw("48 8d 15 99110000 48 8b 01 48 39 50 f8 75 04 48 89 c8 c3 41 ff d0 c3")
    cast[0x260:0x260+len(type_check)] = type_check
    check("typeid", cast, "if Widget => +0x1080, Widget@+0x8 => +0x10a0")
    cast[0x26e] = 0x74  # Returning the input on mismatch proves no type.
    check("typeid-inverse", cast, None, "=>")
    for fault in (0x500, 0x508, 0x514, 0x528, 0x540, 0x544, 0x558, 0x590):
        broken = ms.copy()
        broken[fault] ^= 1
        check(f"ms-bad-{fault:x}", broken, None, "Widget")
    for style, fixture in (("ms", ms_table), ("gnu", object_image)):
        path = root / f"{style}-virtual-call.exe"
        path.write_bytes(fixture(raw("48 8b 01 ff 50 08 c3")))
        output = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"],
             input=b"calls entry\nasm func:entry\nexplain entry\nexplain detail=full entry\nxref 1080\n", timeout=20)
        *views, refs = map(json.loads, output.splitlines())
        for view in views:
            assert "Widget => +0x1080" in str(view["lines"]), view
            assert "unresolved indirect jump" not in view["scope"], view
        assert all(row["text"] != "indirect-call" for row in refs["lines"]), refs

    data = object_image(raw("48 8b 01 ff 60 08"))
    check("virtual", data, "if Widget => +0x1080", " -> +0x1080")
    data[0x592] = ord("X")
    check("untyped", data, None, "Widget")
    data = object_image(raw("48 8b 01 ff 60 10"))
    struct.pack_into("<Q", data, 0x480, BASE + 0x1090)
    check("adjacent", data, None, "Widget")
    # The normal method was inlined. Only an override reaches JMP.
    data = object_image(raw("48 8d 15 79 00 00 00 48 8b 01 48 8b 40 08 48 39 d0 74 02 ff e0 c3"))
    paths, arm, missing = check("override", data, "!= +0x1080", "Widget =>",
                                "explain 1013[*]", "explain 1013[0x2070]", "explain 1013[0x2078]")
    assert [r["rva"] for r in paths["lines"]] == [0x1015] and "match at +0x1011" in str(paths), paths
    assert "match at +0x1011" in arm.get("scope", "") and arm["lines"][0]["rva"] == 0x1015, arm
    assert "no matching vptr" in missing["error"], missing
    # Swap the successors. The equal arm now falls through to an inlined
    # return, while a different class using this method still dispatches.
    fall = object_image(raw("48 8d 15 79 00 00 00 48 8b 01 48 8b 40 08 48 39 d0 75 06 b8 2a 00 00 00 c3 ff e0"))
    struct.pack_into("<4Q", fall, 0x600, 0, BASE+0x2240, BASE+0x1000, BASE+0x1090)
    struct.pack_into("<2Q", fall, 0x640, BASE+0x2160, BASE+0x2260)
    struct.pack_into("12s", fall, 0x660, b"5Panel")
    relocations(fall, 0x68, 0x70, 0x78, 0xa0, 0xa8, 0x208, 0x210, 0x218, 0x240, 0x248)
    paths, arm, method, refs = check("override-pair", fall, "Panel => +0x1090", "Widget =>",
        "explain 1019[*]", "explain detail=full 1019[0x2070]", "explain 1019[0x2210]", "xref 1090")
    assert [r["rva"] for r in paths["lines"]] == [0x1013, 0x1090], paths
    assert "match at" in paths["lines"][0]["text"] and "match at" not in paths["lines"][1]["text"], paths
    assert "match at +0x1011" in arm.get("scope", "") and arm["lines"][0]["rva"] == 0x1013, arm
    assert method["lines"][0]["rva"] == 0x1090 and "match at" not in method.get("scope", ""), method
    assert all(r["text"] != "indirect-jump" for r in refs["lines"]), refs
    # The label is the equal successor, never an arbitrary fall-through
    # from a comparison whose condition flags have since changed.
    fall[0x20e:0x211] = raw("48 85 c0")
    rejected, = check("override-flags", fall, None, "takes +0x", "explain 1019[*]")
    assert not any("match at" in r["text"] for r in rejected.get("lines", [])), rejected
    data = object_image(raw("4c 8d 25 79 00 00 00 e8 84 00 00 00 48 8b 01 48 8b 40 08 4c 39 e0 74 02 ff e0 c3"))
    check("saved-override", data, "!= +0x1080", "Widget =>")
    data = object_image(raw("48 8b 05 49 11 00 00 ff e0"))
    check("import", data, " -> cpp.dll!", "initial")

    # A Windows indirect dispatch carries the function address in RAX.
    # Retain the actual slot reference and never trust its file initializer.
    for op in ("15", "25"):
        data = program(raw(f"48 8d 05 79 00 00 00 ff {op} a3 10 00 00 c3"))
        struct.pack_into("<II", data, 0x98 + 112 + 8*10, 0x2000, 148)
        struct.pack_into("<I", data, 0x400, 148)
        struct.pack_into("<QQ", data, 0x400 + 112, BASE+0x20a0, BASE+0x20b0)
        struct.pack_into("<Q", data, 0x4b0, BASE+0x1090)
        path = root / f"guarded-{op}.exe"
        path.write_bytes(data)
        queries = ["asm func:entry", "explain entry", "explain detail=full entry"]
        if op == "15":
            queries.append("calls entry")
        queries.extend(("xref 20b0", "xref 1090"))
        output = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"],
                        input=("\n".join(queries)+"\n").encode(), timeout=20)
        *views, slot, placeholder = map(json.loads, output.splitlines())
        for view in views:
            assert "CFG dispatch via rax -> +0x1080" in str(view["lines"]), view
            assert "unresolved indirect jump" not in view["scope"], view
        assert any(row["rva"]==0x1007 for row in slot["lines"]) and not placeholder["lines"], (slot, placeholder)

    # A receiver is spilled only along one side of the branch. The
    # unobserved caller stack above shadow space is conditional evidence.
    for offset, allow in ((0x28, True), (0x18, False)):
        code = raw("48 83 ec 38 48 89 cb 85 d2 74 10 48 89 5c 24") + bytes([offset])
        code += raw("ff 15 3a 11 00 00 48 8b 5c 24") + bytes([offset])
        code += raw("48 8b 03 48 83 c4 38 ff 60 08")
        data = object_image(code)
        data[0x592:0x597] = b"free\0"
        expected = "via [[entry.rcx]+0x8] (ABI) if saved stack slot unchanged"
        check("spill-" + str(offset), data, expected if allow else None, None if allow else expected)

    # Follow an out-of-line factory to a concrete conditional table.
    def factory(store, result, caller="e8 5b000000 48 8b 00 ff 60 08"):
        data = program(raw(caller))
        struct.pack_into("<II", data, 0x98 + 136, 0x20e0, 24)
        struct.pack_into("<III", data, 0x4ec, 0x1060, 0x107f, 0)
        struct.pack_into("<QQ", data, 0x440, BASE + 0x1090, BASE + 0x1080)
        code = raw("48 8d 05 d90f0000 48 89 05") + struct.pack("<i", store - 0x106e)
        code += raw("48 8d 05") + struct.pack("<i", result - 0x1075) + raw("c3")
        data[0x260:0x260 + len(code)] = code
        return data

    check("getter", factory(0x20d0, 0x20d0), "if [+0x20d0]=+0x2040 => +0x1080")
    check("other-object", factory(0x20d0, 0x20c0), None, "=> +0x1080")
    for name, move, obj in (("bp", "48 89 c5", "48 8b 45 00"), ("bx", "48 89 c3", "48 8b 03")):
        code = "48 89 c1 " + move + " e8 55000000 " + obj + " ff 60 08"
        data = factory(0x20d0, 0x20d0, code)
        data[0x260:0x26b] = raw("48 8d 05 d90f0000 48 89 01 c3")
        check("constructed-" + name, data, " -> +0x1080", "if vptr=")
        data[0x269] = 2  # write through RDX, not the receiver
        check("unrelated-" + name, data, None, "vptr=")

        # The allocation comes from an opaque function. A non-leaf
        # initializer later sets the table through a preserved copy.
        code = "e8 8b000000 48 89 c1 " + move + " e8 50000000 " + obj + " ff 60 08"
        data = factory(0x20d0, 0x20d0, code)
        init = raw("53 48 89 cb ff d2 48 8d 05 d30f0000 48 89 03 5b c3")
        data[0x260:0x260 + len(init)] = init
        data[0x290:0x293] = raw("ff e2 cc")
        check("allocated-" + name, data, "if vptr=+0x2040 => +0x1080", " -> +0x1080")
        data[0x26f] = 2
        check("allocated-other-" + name, data, None, "vptr=")

    # A getter may initialize one object through a register and return it.
    # A later write or a different result invalidates that evidence.
    via_reg = factory(0x20d0, 0x20d0)
    via_reg[0x260:0x272] = raw("48 8d 15 d90f0000 48 8d 05 62100000 48 89 10 c3")
    check("getter-address", via_reg, "if [+0x20d0]=+0x2040 => +0x1080")
    via_reg[0x271:0x274] = raw("89 08 c3")
    check("getter-overwrite", via_reg, None, "=> +0x1080")
    wrapped = factory(0x20d0, 0x20d0, "e8 4b000000 48 8b 00 ff 60 08")
    struct.pack_into("<I", wrapped, 0x98+240+40+8, 0x200)
    struct.pack_into("<I", wrapped, 0x98+140, 36)
    struct.pack_into("<6I", wrapped, 0x4ec, 0x1050, 0x1060, 0, 0x1060, 0x107f, 0)
    for name, code, reaches in (("forward", "e8 0b000000 c3", True), ("tail", "e9 0b000000", True),
                                ("new-result", "e8 0b000000 31 c0 c3", False),
                                ("new-input", "48 89 d1 e9 08000000", False),
                                ("cycle", "e9 fbffffff", False)):
        body = raw(code)
        wrapped[0x250:0x250+len(body)] = body
        conditional = "if [+0x20d0]=+0x2040 => +0x1080"
        check("getter-" + name, wrapped, conditional if reaches else None, None if reaches else "=>")
    # Both stop reasons survive even if an interrupt is seen first.
    data = program(raw("85 c9 74 01 cc ff e2"))
    check("two-exits", data, "via entry.rdx")
    # No proven upper bound. The selected slot may be inspected, but the
    # query must not promote it to a known predecessor in this session.
    data = program(raw("48 8d 15 39 10 00 00 48 63 04 8a 48 01 d0 ff e0"))
    struct.pack_into("<iii", data, 0x440, 0x1020 - 0x2040, 0x1030 - 0x2040, 0)
    data[0x220] = data[0x230] = 0xc3
    first, second, past, refs = check("conditional", data, "if rcx=0 => +0x1020", " -> +0x1020",
                                     "explain 100e[0]", "explain detail=full 100e[1]", "explain 100e[2]", "xref 1030")
    for page, start in ((first, 0x1020), (second, 0x1030)):
        assert "selector range unproven" in page.get("scope", ""), page
        assert page["lines"][0]["rva"] == start, page
    assert "error" in past and not refs["lines"], (past, refs)
    # A short first page can stop well before the dispatch. Offer one
    # queryable address without promoting a single conditional edge.
    short, table, assembly, body, refs = check(
        "conditional-page", data, "if rcx=0 => +0x1020", " -> +0x1020",
        "explain entry 1", "explain +0x100e[*] 4", "asm func:entry 1",
        "explain detail=full entry 1", "xref 1030")
    for page in (short, assembly, body):
        assert page["scope"].count("conditional slots +0x100e[*]") == 1, page
        assert "unresolved indirect jump" in page["scope"], page
    assert [r["rva"] for r in table["lines"]] == [0x1020, 0x1030], table
    assert "selector range unproven" in table["scope"] and not refs["lines"], (table, refs)
    struct.pack_into("<i", data, 0x440, 0)
    short, = check("conditional-empty", data, None, "if rcx=0", "explain entry 1")
    assert "conditional slots" not in short["scope"], short

    # Reverse arithmetic at the actual table load, naming the register
    # before normalization. These remain conditional rows in every view.
    # The display preview is bounded. A specific large index can be
    # evaluated without allocating or decoding a large list of targets.
    large = program(raw("48 8d 15 f9 10 00 00 48 63 04 8a 48 01 d0 ff e0"))
    large.extend(bytes(0x600))
    struct.pack_into("<III", large, 0x98 + 240 + 40 + 8, 0x800, 0x2000, 0x800)
    large[0x220] = large[0x230] = 0xc3
    for i in range(340):
        struct.pack_into("<i", large, 0x500 + 4*i, (0x1030 if i==339 else 0x1020) - 0x2100)
    arm, past, wrapped = check("large", large, "(preview)", None, "explain 100e[339]",
                               "explain 100e[340]", "explain 100e[4294967295]")
    assert "selector range unproven" in arm["scope"] and arm["lines"][0]["rva"] == 0x1030, arm
    assert "error" in past and "error" in wrapped, (past, wrapped)
    struct.pack_into("<II", large, 0x98 + 112 + 12*8, 0x2100 + 4*339, 8)
    blocked, = check("loader-row", large, "(preview)", None, "explain 100e[339]")
    assert "error" in blocked, blocked

    def detached(middle):
        code = raw("4c 8d 15 39 10 00 00 4c 89 d2 " + middle + " eb 02 cc cc 48 63 04 8a 48 01 d0 ff e0")
        fixture = program(code)
        fixture[0x230] = 0xc3
        struct.pack_into("<i", fixture, 0x440, 0x1030-0x2040)
        return fixture

    check("hoisted", detached("31 db 48 89 5c 24 10"), "if rcx=0 => +0x1030")
    for name, writes in (("clobber", "b2 00"), ("implicit-write", "48 f7 e3"), ("call", "ff d0")):
        check("hoisted-" + name, detached(writes), None, "=> +0x1030")

    def biased(prefix, index="88", first=0x1020):
        code = raw(prefix + " 4c 8d 05")
        code += struct.pack("<i", 0x2040 - (0x1004 + len(code)))
        code += raw("49 63 04 " + index + " 4c 01 c0 ff e0")
        data = program(code)
        struct.pack_into("<iii", data, 0x440, first - 0x2040, 0x1030 - 0x2040, 0)
        data[0x220] = data[0x230] = 0xc3
        return data

    second, refs = check("add", biased("81 c2 80 04 ff ff", "90"),
                         "[0..1] from edx=0xfb80..0xfb81 @+0x1000", " -> +0x1020",
                         "explain 1014[1]", "xref 1030")
    assert "selector range unproven" in second["scope"] and not refs["lines"], (second, refs)
    check("lea", biased("8d 48 ff"), "[0..1] from eax=0x1..0x2 @+0x1000", "from rax=")
    check("word", biased("0f b7 ca 81 e9 00 fb 00 00"), "from dx=0xfb00..0xfb01 @+0x1000")
    # Independent entries, clobbers, impossible extensions and a split
    # modular interval must not produce a source range.
    for name, data in (("bypass", biased("75 03 8d 48 ff")), ("reenter", biased("8d 48 ff", first=0x1003)),
                       ("partial", biased("8d 48 ff 88 d1")), ("implicit", biased("83 ea 01 f7 e1", "90")),
                       ("narrow", biased("0f b6 ca 81 e9 00 fb 00 00")), ("wrap", biased("83 c1 01"))):
        check(name, data, " => +0x1030", "[0..1] from")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        os.environ["DFA_CACHE"] = str(Path(work) / "cache")
        run(sys.argv[1], Path(work))
