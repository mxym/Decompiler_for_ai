"""Indexed loads, split addressing, ELF loader values and adjacent dispatches."""
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

from test_native_elf_split import framed
from test_native_query import program
from test_native_export_loop import exported
from test_native_switch_closure import fixture

raw = bytes.fromhex
labels = (0x1040, 0x1047, 0x104f)


def branch(buffer, opcode, target):
    buffer.extend(raw(opcode))
    buffer.extend(struct.pack("<i", target - (0x1000 + len(buffer) + 4)))


def cases(code, count=3):
    for i, target in enumerate((0x1038, *labels[:count])):
        assert len(code) <= target - 0x1000
        code.extend(b"\x90" * (target - 0x1000 - len(code)))
        code.extend(b"\xb8" + struct.pack("<I", i) + b"\xc3")
    return code


def shared_object(kind="rela", change=""):
    # The live selector is DIL. Reading AL without defining the upper
    # bits makes a byte comparison insufficient to prove a RAX bound.
    code = bytearray(raw("40 0f b6 c7") if change != "high" else raw("40 88 f8"))
    code.extend(raw("3c 02"))
    branch(code, "0f 87", 0x1038)
    relative = kind == "signed"
    table = 0x2100 if relative else 0x3080
    branch(code, "4c 8d 1d", table)
    code.extend(raw("49 8d 04 83" if relative else "49 8d 04 c3"))
    # The table register is dead. The computed address is not.
    code.extend(raw("89 d0" if change == "overwritten" else "41 89 f3"))
    if relative:
        code.extend(raw("48 63 00"))
        branch(code, "48 8d 0d", 0x104a)
        code.extend(raw("48 01 c8 ff e0"))
    else:
        code.extend(raw("ff 20"))
    jump = 0x1000 + len(code) - 2
    data = framed([(0x1000, cases(code), "")])
    data.extend(bytes(0x2000 - len(data)))
    struct.pack_into("<H", data, 56, 7)
    for i, (type_id, flags, pos, length) in enumerate((
        (1, 6, 0x1000, 0x1000),  # PT_LOAD read/write
        (2, 6, 0x1300, 0x40),    # PT_DYNAMIC
        (0x6474e552, 4, 0x1000, 0x1000 if change != "mutable" else 0x100),
    )):
        struct.pack_into("<IIQQQQQQ", data, 64 + (4+i)*56, type_id, flags,
                         pos, 0x2000+pos, 0, length, length, 8)
    if relative:
        struct.pack_into("<3i", data, 0x400, *(a-0x104a for a in labels))
        if change == "overwrite":
            struct.pack_into("<8Q", data, 0x1300, 7, 0x3400, 8, 24, 9, 24, 0, 0)
            struct.pack_into("<3Q", data, 0x1400, table+4, 8, 0x1040)
    elif kind == "rela":
        # Deliberately invalid raw pointers. The addend lives in DT_RELA.
        step = 16 if change == "stride" else 24
        struct.pack_into("<8Q", data, 0x1300, 7, 0x3400, 8, 72, 9, step, 0, 0)
        for i, label in enumerate(labels):
            slot = table + 8*i
            if i == 1:
                if change == "duplicate":
                    slot -= 8
                if change == "partial":
                    slot -= 4
                if change == "nonexec":
                    label = 0x3100
            struct.pack_into("<3Q", data, 0x1400+24*i, slot,
                             6 if i == 1 and change == "symbol" else 8, label)
    else:
        # A direct RELR address followed by two adjacent bitmap slots.
        struct.pack_into("<8Q", data, 0x1300, 36, 0x3400, 35, 16, 37, 8, 0, 0)
        struct.pack_into("<2Q", data, 0x1400, 1 if change == "orphan" else table,
                         3 if change == "hole" else 7)
        struct.pack_into("<3Q", data, 0x1080, *labels)
    return data, jump


def buckets(shift, *, wide=False, writable=False):
    # The product has no useful bound. The shift has one independent
    # of its source. A register shift cannot give the same proof.
    code = bytearray.fromhex("69 c1 15 7c 4a 7f")
    branch(code, "4c 8d 05", 0)
    code.extend(raw("48 c1 e8" if wide else "c1 e8") + bytes([shift]))
    code.extend(raw("41 8b 84 80 80 10 00 00 4c 01 c0 ff e0"))
    data = exported(code, writable=writable)
    for i in range(8):
        data[0x228+i*8:0x22e+i*8] = b"\xb8"+struct.pack("<I", i+1)+b"\xc3"
        struct.pack_into("<I", data, 0x280+4*i, 0x1028+i*8)
    return data


def collided(conflict):
    # A relative table is read only. Its targets join in an unrelated tail,
    # where the last branch can also enter an instruction's interior.
    data = fixture()
    code = bytearray(raw("83 f9 02 77 5b"))
    branch(code, "4c 8d 05", 0x2000)
    code += raw("89 c9 49 63 04 88 4c 01 c0 ff e0")
    data[0x200:0x200+len(code)] = code
    for off in (0x40, 0x48, 0x50, 0x60):
        data[0x200+off:0x207+off] = b"\xb8"+struct.pack("<I", off)+bytes((0xeb, 0x70-off-7))
    data[0x270:0x277] = raw("05 44 33 22 11 eb")+bytes([(conflict-0x77)&255])
    struct.pack_into("<iii", data, 0x400, 0x1040-0x2000, 0x1048-0x2000, 0x1050-0x2000)
    return data, 0x1000+len(code)-2


def carried_label(*, disagree=False, changed=False):
    data = fixture()
    # Two predecessors agree on the code-relative origin. Reload the
    # offsets table after the comparison. The offset clobbers that base.
    code = bytearray(raw("45 85 c0 75 0b"))
    branch(code, "48 8d 35", 0x1048)
    code += raw("eb 12 90 90")
    branch(code, "48 8d 35", 0x1049 if disagree else 0x1048)
    code += raw("eb 07") + 7*b"\x90"
    assert len(code) == 0x20
    code += raw("0f b6 11 80 fa 02 77 38")
    branch(code, "48 8d 05", 0x2000)
    code += raw("48 63 04 90 48 01 f0 ff e0")
    data[0x200:0x200+len(code)] = code
    data[0x240:0x245] = raw("48 ff c6 eb db" if changed else "48 ff c1 eb db")
    for off in (0x48, 0x50, 0x60):
        data[0x200+off:0x206+off] = b"\xb8"+struct.pack("<I", off)+b"\xc3"
    struct.pack_into("<iii", data, 0x400, -8, 0, 8)
    return data, 0x1000+len(code)-2


def conditional_select(kind="reg", *, base_changed=False, bypass=False, call=False):
    data = fixture()
    code = bytearray()
    branch(code, "4c 8d 25", 0x2000)  # r12
    code += raw("eb 07") + 7*b"\x90"
    if call:
        branch(code, "e8", 0x1090)
        data[0x290] = 0xc3
    code += raw("49 8b 06 48 c1 f8 2f 8d 48 f8 83 f9 f0")
    code += raw({"reg": "0f 42 c3", "mem": "41 0f 42 46 08", "copy": "0f 42 c0",
                 "word": "66 0f 42 c3", "wide": "48 0f 42 c3", "skip": "90"}[kind])
    compare = len(code)
    code += raw("83 f8 02")
    branch(code, "0f 87", 0x1070)
    code += raw("49 63 04 84 4c 01 e0 ff e0")
    data[0x200:0x200+len(code)] = code
    for off in (0x50, 0x58, 0x60, 0x70):
        data[0x200+off:0x206+off] = b"\xb8"+struct.pack("<I", off)+b"\xc3"
    repeat = compare if bypass else 0x10
    change = "49 ff c4" if base_changed else "49 8b 06" if bypass else "49 ff c6"
    data[0x250:0x255] = raw(change+" eb")+bytes([(repeat-0x55)&255])
    struct.pack_into("<iii", data, 0x400, -0xfb0, -0xfa8, -0xfa0)
    return data, 0x1000+len(code)-2


def local_shift(*, mask=True):
    data = fixture()
    code = bytearray(raw("45 85 c0 74 03 41 ff e2"))
    code += raw("c1 e9 04 83 e1 03" if mask else "c1 e9 1e")
    branch(code, "48 8d 15", 0x2000)
    code += raw("48 63 04 8a 48 01 d0 ff e0")
    jump = 0x1000 + len(code) - 2
    data[0x200:0x200+len(code)] = code
    labels = (0x1040, 0x1048, 0x1050, 0x1058)
    for off in labels:
        data[0x200 + off - 0x1000] = 0xc3
    struct.pack_into("<4i", data, 0x400, *(x-0x2000 for x in labels))
    return data, jump


def paired_extensions(changed=""):
    data = fixture()
    code = bytearray()
    branch(code, "4c 8d 1d", 0x2000)
    code += raw("44 0f b6 c1 44 0f b6 ca")
    if changed:
        code += raw({"src1": "ff c1", "src2": "ff c2", "dst1": "41 ff c0",
                     "dst2": "41 ff c1", "other": "ff c0"}[changed])
    code += raw("45 85 d2")
    branch(code, "0f 84", 0x1030)
    code += raw("80 f9 02")
    branch(code, "0f 87", 0x107f)
    code += raw("4b 63 04 83 4c 01 d8 ff e0")
    first = 0x1000 + len(code) - 2
    code += b"\x90"*(0x30-len(code))
    code += raw("80 fa 03")
    branch(code, "0f 87", 0x107f)
    code += raw("4b 63 44 8b 0c 4c 01 d8 ff e0")
    second = 0x1000 + len(code) - 2
    data[0x200:0x200+len(code)] = code
    targets = [0x1050+i*6 for i in range(7)]
    for i, ip in enumerate(targets):
        off = 0x200 + ip - 0x1000
        data[off:off+6] = b"\xb8"+struct.pack("<I", i)+b"\xc3"
    struct.pack_into("<7i", data, 0x400, *(ip-0x2000 for ip in targets))
    return data, first, second, targets


def wide_directory(count):
    # Each owner has two neighboring tables and two different guards.
    # The jump position is shared by several different predecessor paths.
    variants = []
    for change in ("", "other", "src1", "src2", "dst1", "dst2"):
        data, first, second, arms = paired_extensions(change)
        code = data[0x200:0x280] + bytearray(384)
        struct.pack_into("<i", code, 3, 256-7)
        struct.pack_into("<7i", code, 256, *(ip-0x1100 for ip in arms))
        refs = [None if change.endswith("1") else first-0x1000,
                None if change.endswith(("1", "2")) else second-0x1000]
        variants.append((code, refs))
    data, starts = program(variants[i%len(variants)][0] for i in range(count))
    oracle = {}
    for i, start in enumerate(starts):
        for off, pc in zip((0x50, 0x62), variants[i%len(variants)][1]):
            oracle[start+off] = [] if pc is None else [start+pc]
    return data, oracle


def table_owner(code, table, labels, writable=False):
    """ELF code in one exact FDE, with a read-only signed table after it."""
    start = table - 0x100
    data = framed([(0x1000, b"\xc3", "")], frame_address=start)
    meta = data[0x300:0x500]
    cie, = struct.unpack_from("<i", meta, 4)
    cie += 4
    length, = struct.unpack_from("<I", meta, cie)
    struct.pack_into("<I", meta, cie + 4 + length + 12, len(code))
    struct.pack_into(f"<{len(labels)}i", meta, 0x100, *(ip-table for ip in labels))
    offset = (0x200 + len(code) + 255) & -256
    data = data[:0x200] + bytearray(offset - 0x200) + meta
    data[0x200:0x200+len(code)] = code
    struct.pack_into("<QQ", data, 64+56+32, len(code), len(code))
    for i in (2, 3):
        struct.pack_into("<Q", data, 64+56*i+8, offset)
    if writable:
        struct.pack_into("<I", data, 64+56*2+4, 6)
    return data


def field_table(width=16, distance=0, issue=""):
    # A scalar store through RSP can alias the checked memory. The
    # guard suggests the size of an immutable table, not a bound.
    table = 0x14100
    code = bytearray(raw("48 83 ec 18"))
    code += raw("66 83 7f 06 03" if width == 16 else "83 7f 06 03")
    code += raw("89 44 24 10")
    if issue == "changed":
        code += raw("48 89 f7")
    last = 0x1090 + distance
    branch(code, "0f87", last)
    code += raw("0f b7 47 06" if width == 16 else "8b 47 06")
    if issue == "other":
        code[-1] += 1
    branch(code, "48 8d 35", table)
    code += raw("48 63 04 86 48 01 f0 3e ff e0")
    jump = 0x1000 + len(code) - 3
    code.extend(b"\x90" * (0x40-len(code)))
    code += raw("b8 01234567")
    if not distance:
        code += raw("c3")
    code.extend(b"\x90" * (0x50-len(code)))
    branch(code, "e8", 0x1080)
    code += raw("48 83 c4 18 c3")
    code.extend(b"\x90" * (0x80-len(code)))
    code += raw("b8 03000000 c3")
    code.extend(b"\x90" * (0x88+distance-len(code)))
    branch(code, "e9", 0x1055 if issue == "no-edge" else 0x1050)
    code += raw("90 90 90 48 83 c4 18 c3")
    labels = [last, 0x1088+distance, 0x1040, 0x1050]
    if issue == "interior":
        labels[-1] += 2
    if issue == "hole":
        labels[1] = 0x15000
    if issue == "extra":
        labels += [last]
    return table_owner(code, table, labels, issue == "writable"), jump


def retry_table(issue=""):
    # A valid arm returns to a callback between a hoisted table
    # address and the selector. Other arms can also re-enter it.
    table = 0x2100
    code = bytearray(raw("41 56 48 83 ec 10"))
    if issue == "alternate":
        code += raw("85 f6")
        branch(code, "0f84", 0x1020)
    branch(code, "4c 8d 35", table)
    code += raw("85 d2")
    branch(code, "0f84", 0x1024)
    code.extend(b"\x90" * (0x20-len(code)))
    code += raw("ff 57 08 90 8b 07 83 f8 03")
    branch(code, "0f87", 0x1090)
    code += raw("89 c2 49 63 14 96 4c 01 f2 3e ff e2")
    jump = 0x1000 + len(code) - 3
    code.extend(b"\x90" * (0x50-len(code)))
    code += raw("49 ff c6" if issue == "clobber" else "48 ff c7")
    branch(code, "e9", 0x1024)
    code += raw("b8 03000000")
    branch(code, "e9", 0x1090)
    code.extend(b"\x90" * (0x90-len(code)))
    code += raw("48 83 c4 10 41 5e c3")
    labels = [0x1050, 0x1058, 0x1021 if issue == "interior" else 0x1020, 0x1024]
    if issue == "unguarded":
        labels[3] = 0x102f
    return table_owner(code, table, labels, issue == "writable"), jump


def twin(width=32, bad=""):
    data = fixture()
    # Two arms with nonvolatile, hoisted bases. The first table loops,
    # the other uses a high-bit selector split from its LEA by a call.
    code = bytearray(raw("45 85 c0 74 3b"))
    branch(code, "4c 8d 25", 0x2000)
    code += raw("eb 02 90 90")
    assert len(code) == 0x10
    code += raw("0f b6 01 83 f8 02 77 5a 49 63 04 84 4c 01 e0 ff e0")
    first = 0x1000 + len(code) - 2
    data[0x200:0x200+len(code)] = code
    data[0x228:0x22d] = raw("48 ff c1 eb e3")
    data[0x230:0x235] = raw("48 ff c9 eb db")
    data[0x238:0x239] = raw("c3")
    code.extend(b"\x90" * (0x40-len(code)))
    branch(code, "48 8d 1d", 0x200c)
    code += raw("49 89 d6 eb 04 90 90 90 90")
    branch(code, "e8", 0x1090)
    code += raw("41 8b 06 c1 e8 1e" if width == 32 else "49 8b 06 48 c1 e8 3e")
    code += raw("48 63 04 83 48 01 d8 ff e0")
    second = 0x1000 + len(code) - 2
    data[0x240:0x200+len(code)] = code[0x40:]
    data[0x26c:0x271] = raw("48 ff c3 eb df" if bad == "base" else "49 ff c6 eb df")
    for off in (0x72, 0x74, 0x78, 0x90):
        data[0x200+off] = 0xc3
    struct.pack_into("<3i", data, 0x400, *(x-0x2000 for x in (0x1028, 0x1030, 0x1038)))
    struct.pack_into("<4i", data, 0x40c, *(x-0x200c for x in (0x106c, 0x1072, 0x1074, 0x1078)))
    return data, first, second


def adjacent():
    data = fixture()
    def header(at, table):
        code = bytearray.fromhex("0f b6 01 48 8d 15")
        code += struct.pack("<i", table - (0x1000 + at + len(code) + 4))
        code += raw("48 63 04 82 48 01 d0 ff e0")
        data[0x200+at:0x200+at+len(code)] = code
        return 0x1000+at+len(code)-2
    jump = header(0, 0x2000)
    header(0x30, 0x200c)
    # Old-base suffix addresses land in immediates. The true second
    # table has no target immediately after its own indirect jump.
    for ip in (0x1013, 0x1019, 0x101f, 0x1048, 0x1056, 0x1064, 0x1072):
        data[ip-0xe00:ip-0xe00+6] = raw("b8 90 90 90 90 c3")
    values = [ip-0x2000 for ip in (0x1013, 0x1019, 0x101f)]
    values += [ip-0x200c for ip in (0x1056, 0x1064, 0x1072)]
    struct.pack_into("<6i", data, 0x400, *values)
    return data, jump


def threaded(*, elf=False, change="", helper=True, mask=3):
    # One immutable map, reloaded by several independent handlers.
    # The accumulator and instruction pointer are arbitrary input.
    table = 0x3080 if elf else 0x2000
    targets = [0x1020, 0x1040, 0x1060, 0x1070]
    code = bytearray()
    branch(code, "4c 8d 15", table)
    sites = []

    def seek(n):
        assert len(code) <= n
        code.extend(b"\xcc" * (n-len(code)))

    def dispatch(memory, bound=mask):
        code.extend(raw("0f b6 10 48 ff c0 83 e2") + bytes([bound]))
        if not memory:
            code.extend(raw("49 8b 14 d2"))
        sites.append(0x1000+len(code))
        code.extend(raw("41 ff 24 d2" if memory else "ff e2"))

    dispatch(False)
    seek(0x20)
    if helper:
        branch(code, "e8", 0x10a0)
    if change == "replace":
        code.extend(raw("4d 89 ca"))  # unknown R10 from R9
    if change == "alternate":
        code.extend(raw("85 c9 75 09"))  # enters the slot read directly
    dispatch(False, 7 if change=="bound" else mask)
    seek(0x40)
    code.extend(raw("44 01 c1"))
    dispatch(True)
    seek(0x60)
    code.extend(raw("c3"))
    seek(0x70)
    code.extend(raw("eb ce"))
    leaf = raw("85 c9 74 03") + (raw("41 b2 01") if change=="low" else raw("44 01 c1")) + raw("c3")
    if not elf:
        data = fixture()
        data[0x200:0x200+len(code)] = code
        data[0x2a0:0x2a0+len(leaf)] = leaf
        base = struct.unpack_from("<Q", data, 0x98+24)[0]
        struct.pack_into("<4Q", data, 0x400, *(base+t for t in targets))
        struct.pack_into("<I", data, 0x98+140, 24)
        struct.pack_into("<III", data, 0x4ec, 0x10a0, 0x10a0+len(leaf), 0)
        if change == "mutable":
            struct.pack_into("<I", data, 0x98+240+40+36, 0xc0000040)
    else:
        data = framed([(0x1000, code, ""), (0x10a0, leaf, "")])
        struct.pack_into("<QQ", data, 64+56+32, 0x100, 0x100)
        data.extend(bytes(0x2000-len(data)))
        struct.pack_into("<H", data, 56, 7)
        for i, (type_id, flags, pos, length) in enumerate((
            (1, 6, 0x1000, 0x1000), (2, 6, 0x1300, 0x40),
            (0x6474e552, 4, 0x1000, 0x1000 if change!="mutable" else 0x40),
        )):
            struct.pack_into("<IIQQQQQQ", data,64+(4+i)*56,type_id,flags,pos,0x2000+pos,0,length,length,8)
        struct.pack_into("<8Q", data, 0x1300, 7, 0x3400, 8, len(targets)*24, 9, 24, 0, 0)
        for i, ip in enumerate(targets):
            struct.pack_into("<3Q", data, 0x1400+24*i, table+8*i, 8, ip)
    return data, sites, targets


def run(exe, root):
    path = root / "input"
    def query(data, *commands):
        path.write_bytes(data)
        raw_out = subprocess.check_output(
            [exe, path, "--json=v1", "--session=full", "--gpu=off"],
            input=("\n".join(commands)+"\n").encode(),
            timeout=20, env=dict(os.environ, DFA_CACHE=str(root / "cache")))
        answers = list(map(json.loads, raw_out.splitlines()))
        assert len(answers) == len(commands)
        return answers

    # A guard crossed by a possible alias provides only independent
    # decode roots. Never publish the indirect edge or close its CFG.
    for width in (16, 32):
        for distance in (0, 34000):
            changes = ("", "interior", "other", "changed", "hole", "writable", "extra")
            for issue in changes + (("no-edge",) if distance else ()):
                data, jump = field_table(width, distance, issue)
                a, b, c, d, again = query(
                    data, "asm func:0x1000 80", "xref 0x1040", "calls direct:0x1000",
                    "explain call:0x1050 1", "asm func:0x1000 80")
                assert a == again and "partial" in a["scope"], (width, distance, issue, a)
                assert all(x["rva"] != jump for x in b["lines"]), (issue, b)
                assert [x["rva"] for x in c["lines"]] == ([] if issue else [0x1050]), (issue, c)
                assert ("error" in d) == bool(issue), (issue, d)
                assert any(x["rva"] == 0x1050 for x in a["lines"]) == (not issue), (issue, a)
    for issue in ("", "clobber", "alternate", "interior", "unguarded", "writable"):
        data, jump = retry_table(issue)
        a, b, c = query(data, "asm func:0x1000 80", "xref 0x1058", "switches 0x1000")
        assert ("partial" in a["scope"]) == bool(issue), (issue, a)
        assert [x["rva"] for x in b["lines"]] == ([] if issue else [jump]), (issue, b)
        assert any("switch eax[0..3]" in x["text"] for x in c.get("lines", ())) == (not issue), (issue, c)

    # Cross both the worker threshold and the owner eviction boundary.
    # For each table, verify its first arm or the absence of an edge.
    data, oracle = wide_directory(12288)
    replies = query(data, *(f"xref {target:#x}" for target in oracle))
    for (target, expected), reply in zip(oracle.items(), replies):
        assert [x["rva"] for x in reply["lines"]] == expected, (target, expected, reply)
    assert ".pdata rows 12288/12288" in replies[-1]["scope"], replies[-1]

    # Reaching a load is not sufficient. Every handler back edge must
    # preserve the complete base and reach a valid selector definition.
    for elf in (False, True):
        for issue in ("", "no-call", "low", "replace", "alternate", "bound", "mutable"):
            data, sites, targets = threaded(elf=elf, change=issue, helper=issue!="no-call")
            physical, catalog, slots, expanded, edges, short, again = query(
                data, "asm func:0x1000 80", "switches 0x1000 8", "explain 0x1000[*] 8",
                "explain detail=full 0x1000 100", "xref 0x1060 16", "explain 0x1000 100", "asm func:0x1000 80")
            assert physical == again and "error" not in physical, (elf, issue, physical, again)
            confirmed = [line["rva"] for line in edges["lines"]]
            # Select an arm twice, interleaved with a raw --from at the
            # very same address. Only the former has the caller's proof.
            branch = f"explain {sites[0]:#x}[0] 20"
            plain = f"explain 0x1000 20 0 {targets[0]:#x}"
            arm, local, detailed, replay, raw_again, sibling = query(
                data, branch, plain, branch.replace("explain", "explain detail=full"), branch, plain,
                f"explain {sites[0]:#x}[1] 20")
            assert arm == replay and local == raw_again, (elf, issue, arm, replay, local, raw_again)
            assert "dispatch +" not in str(local), local
            if issue in ("", "no-call"):
                for subview, table in ((arm, sites[1]), (detailed, sites[1]), (sibling, sites[2])):
                    assert f"dispatch +{table:#x}[*] (4 slots)" in str(subview["lines"]), subview
                    assert "partial" not in subview["scope"], subview
                assert "partial" in local["scope"], local
            else:
                assert "dispatch +" not in str(arm), (elf, issue, arm)
            if issue not in ("", "no-call"):
                assert "partial" in physical["scope"], (elf, issue, physical)
                assert confirmed == ([] if issue=="mutable" else sites[:1]), (elf, issue, edges)
                continue
            assert "partial" not in physical["scope"] and confirmed == sites, (elf, issue, physical, edges)
            assert [line["rva"] for line in catalog["lines"]] == sites
            assert [line["rva"] for line in slots["lines"]] == targets, (elf, issue, slots)
            assert "3 sites" in slots["scope"], slots
            assert str(expanded["lines"]).count("0:+0x1020") == 3, expanded
            assert str(short["lines"]).count("0:+0x1020") == 1, short
            assert str(short["lines"]).count("[*]") == 2, short

    for kind in ("rela", "relr", "signed"):
        data, jump = shared_object(kind)
        mapping = f"explain 0x{jump:x}[*] 8"
        a, b, full, c = query(data, "switches 0x1000", mapping,
                              "asm func:0x1000 128", mapping)
        assert "partial" not in a["scope"] and "[0..2]" in str(a), (kind, a)
        assert b == c and len(b["lines"]) == len(labels), (kind, b, c)
        assert set(labels) <= {v["rva"] for v in full["lines"]}, (kind, full)
        special = dict(rela=["nonexec", "partial", "symbol", "duplicate", "stride", "mutable"],
                       relr=["orphan", "hole", "mutable"], signed=["overwrite"])
        for change in ["overwritten", "high", *special[kind]]:
            bad, _ = shared_object(kind, change)
            listing, = query(bad, "switches 0x1000")
            assert not any("switch " in s["text"] for s in listing["lines"]), (kind, change, listing)

    for bits in (32, 64):
        for n in (2, 3):
            data = buckets(bits-n, wide=bits == 64)
            table, = query(data, "switches 0x1000")
            assert f"[0..{(1<<n)-1}]" in str(table) and "partial" not in table["scope"], table
    for invalid in (buckets(0), buckets(29, writable=True), buckets(29, wide=True)):
        table, = query(invalid, "switches 0x1000")
        assert not table.get("lines"), table

    # A different arm is unresolved. A local shift, mask and table
    # address are sufficient without an assumption about that arm.
    for mask in (True, False):
        data, ip = local_shift(mask=mask)
        refs, cases = query(data, "xref 0x1050", f"explain 0x{ip:x}[*] 8")
        assert refs["scope"].endswith("unresolved jumps=1"), refs
        assert [row["rva"] for row in refs["lines"]] == [ip]
        assert cases["scope"].startswith("switch;") and len(cases["lines"]) == 4, cases

    # Legacy CMOV r32 clears the high half even when the old low dword
    # survives. Neither a word write nor a comparison proves that property.
    for call in (False, True):
        for kind in ("reg", "mem", "copy", "word", "wide", "skip"):
            for bad in ("", "base", "bypass"):
                data, ip = conditional_select(kind, call=call, base_changed=bad=="base", bypass=bad=="bypass")
                listing, cases = query(data, "asm func:0x1000 128", f"explain {ip:#x}[*] 8")
                closed = not bad and kind in ("reg", "mem", "copy")
                assert cases.get("scope", "").startswith("switch;") == closed, (kind, call, bad, cases)
                assert ("partial" in listing["scope"]) != closed, (kind, call, bad, listing)
                if closed:
                    assert [x["rva"] for x in cases["lines"]] == [0x1050, 0x1058, 0x1060], cases

    # Hoisted byte copies into different registers survive an unrelated
    # write. Clobbering either source or destination invalidates only its
    # own guard. A conditional prefix may not include the next table.
    for change in ("", "other", "src1", "src2", "dst1", "dst2"):
        data, a, b, targets = paired_extensions(change)
        for order in ((a, b), (b, a)):
            pages = [f"explain {ip:#x}[*] 10" for ip in order]
            view, x, y, ref, other, again = query(data, "calls 0x1000", *pages,
                                                   "xref 0x1050", "xref 0x1062", "calls 0x1000")
            assert view == again and ("partial" in view["scope"]) == change.endswith(("1","2")), view
            outer, inner = (x, y) if order[0]==a else (y, x)
            assert [l["rva"] for l in outer.get("lines",[])] == targets[:3], (change, outer)
            if change.endswith("1"):
                assert not outer["scope"].startswith("switch;") and not ref.get("lines"), (outer, ref)
            else:
                assert outer["scope"].startswith("switch;") and ref["lines"][0]["rva"] == a, ref
            if change.endswith("2"):
                assert not inner.get("scope", "").startswith("switch;") and not other.get("lines"), inner
            else:
                assert [l["rva"] for l in inner["lines"]] == targets[3:], (change, inner)
                if not change.endswith("1"):
                    assert inner["scope"].startswith("switch;") and other["lines"][0]["rva"] == b, other

    for width in (32, 64):
        for changed in ("", "base"):
            data, a, b = twin(width, changed)
            for order in ((a, b), (b, a)):
                view, x, y, again = query(data, "calls 0x1000", *(f"explain 0x{ip:x}[*] 8" for ip in order),
                                         "calls 0x1000")
                assert view == again, (view, again)
                outer, inner = (x, y) if order[0] == a else (y, x)
                if changed:
                    assert "partial" in view["scope"] and not inner.get("scope", "").startswith("switch;"), inner
                    continue
                assert "partial" not in view["scope"], view
                for table, targets in ((outer, [0x1028, 0x1030, 0x1038]),
                                       (inner, [0x106c, 0x1072, 0x1074, 0x1078])):
                    assert table["scope"].startswith("switch;"), table
                    assert [line["rva"] for line in table["lines"]] == targets, table

    data, jump = collided(0x71)
    mapping = f"explain 0x{jump:x}[*] 12"
    for before in (("calls 1000", "explain 1000"), ("explain detail=full 1000", "asm func:1000")):
        _, body, info, page, repeated = query(data, *before, "switches 1000", mapping, before[1])
        assert body == repeated and "overlapping instruction streams" in body["scope"], (body, repeated)
        assert "[0..2]" in str(info) and "partial" in info["scope"], info
        assert [line["rva"] for line in page["lines"]] == [0x1040, 0x1048, 0x1050], page
    for bad in (0x01, 0x41):
        data, jump = collided(bad)
        body, info = query(data, "explain 1000", "switches 1000")
        assert not info.get("lines") and "switch " not in str(body), (body, info)

    # All three arms update one register and rejoin. Retain slot aliases,
    # the instruction and the physical short branch in each source set.
    data, jump = collided(0x71)
    data[0x270:0x273] = raw("01 d0 c3")
    data[0x202] = 4
    struct.pack_into("<ii", data, 0x40c, -0xfb8, -0xfb8)
    path.write_bytes(data)
    raw_out = subprocess.check_output(
        [exe, path, "--json=v1", "--session", "--source-map", "--gpu=off"],
        input=(f"explain 1000 64\nexplain detail=full 1000 64\nexplain 1000 64\n"
               f"explain 0x{jump:x}[*] 14\n").encode(),
        timeout=20, env=dict(os.environ, DFA_CACHE=str(root / "cache")))
    view, physical, again, slots = map(json.loads, raw_out.splitlines())
    assert view == again and not view["limited"], view
    line, = view["lines"]
    statements = dict(zip((s.strip() for s in line["text"].splitlines()), line["src"], strict=True))
    for key, at in (("0", 0x1040), ("[1,3..4]", 0x1048), ("2", 0x1050)):
        assert statements[f"{key}:+0x{at:x} => eax={at-0x1000}"] == [at, at+5], statements
    assert "goto" not in line["text"] and "goto L1070" in str(physical)
    full, = physical["lines"]
    assert full["text"].count("goto L1070") == 1
    assignments = [address for statement, address in zip(
        full["text"].splitlines(), full["src"], strict=True) if " => " in statement]
    assert assignments == [[pc, pc+5] for pc in (0x1040, 0x1048, 0x1050)], full
    assert len(slots["lines"]) == 5, slots

    # A transfer from case zero into case two must NOT become independent.
    data[0x246] = 9
    view, = query(data, "explain 1000 64")
    assert "switch (" in str(view) and "=>" not in str(view) and "L1050" in str(view), view

    data, jump = carried_label()
    table, cases, again = query(data, "switches 1000", f"explain {jump:x}[*] 8", "switches 1000")
    assert table == again and "[0..2]" in str(table) and "partial" not in table["scope"], table
    assert [s["rva"] for s in cases["lines"]] == [0x1040, 0x1048, 0x1050], cases
    for data, _ in (carried_label(disagree=True), carried_label(changed=True)):
        table, body = query(data, "switches 1000", "explain 1000")
        assert "partial" in table["scope"] and "switch (" not in str(body), (table, body)

    data, jump = adjacent()
    page, = query(data, f"explain 0x{jump:x}[*] 16")
    assert len(page.get("lines", [])) == 3 and "conditional" in page["scope"], page


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        run(Path(sys.argv[1]).resolve(), Path(tmp))
