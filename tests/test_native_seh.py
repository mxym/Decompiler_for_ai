"""Win64 invoice settlement. Inspect the generated PE bytes without executing them."""
import os
import struct
import sys
import tempfile
from pathlib import Path

from test_native_callsite import run, text
from test_native_query import call_pages, image

INNER = (0x100d, 0x1018, 0x1080, 0x1018)
OUTER = (0x100d, 0x1032, 1, 0x1032)
FINALLY = (0x100d, 0x1018, 0x1050, 0)


def invoice(scopes=(INNER, OUTER), name=b"__C_specific_handler", flags=3):
    """A payment attempt with a filtered fallback, receipt and shared return."""
    data = image()
    data[0x200:] = bytes(0x400)
    struct.pack_into("<I", data, 0x98+240+40+8, 0x200)

    def code(ip, assembly):
        raw = bytes.fromhex(assembly)
        start = ip-0x1000+0x200
        data[start:start+len(raw)] = raw

    # MSVC /O2 layout. The normal path skips both fallbacks. Only the
    # inner handler calls receipt(), so an xref needs a separate root.
    code(0x1000, "48 89 4c 24 08 53 48 83 ec 30 48 8b d9 "
                 "e8 8e 00 00 00 89 44 24 20 eb 16 "
                 "48 8b 5c 24 40 48 8b cb e8 8b 00 00 00 "
                 "b8 fe ff ff ff 89 44 24 20 01 03 eb 09 "
                 "b8 ff ff ff ff 89 44 24 20 48 83 c4 30 5b c3")
    code(0x1050, "40 55 48 83 ec 20 48 8b ea 48 8b 4d 40 "
                 "e8 5e 00 00 00 90 48 83 c4 20 5d c3")
    # A leaf filter can legitimately have no .pdata entry.
    code(0x1080, "48 8b 01 81 38 94 00 00 c0 0f 94 c0 0f b6 c0 c3")
    code(0x10a0, "8b 41 04 44 8b c2 0f af 01 99 41 f7 f8 c3")
    code(0x10b0, "ff 41 10 c3")
    code(0x10c0, "ff 41 10 c3")
    code(0x10d0, "f3 0f 1e fa eb 0a")
    code(0x10e0, "ff 25 5a 10 00 00" if name else "c3")

    struct.pack_into("<II", data, 0x98+136, 0x2000, 24)
    struct.pack_into("<6I", data, 0x400, 0x1000, 0x1041, 0x2040, 0x1050, 0x1069, 0x20c0)
    struct.pack_into("<4B4BII", data, 0x440, 1+flags*8, 10, 2, 0,
                     10, 0x52, 6, 0x30, 0x10d0, len(scopes))
    for i, record in enumerate(scopes):
        struct.pack_into("<4I", data, 0x450+i*16, *record)
    data[0x4c0:0x4c8] = bytes.fromhex("01 06 02 00 06 32 02 50")
    if name:
        struct.pack_into("<II", data, 0x98+120, 0x2100, 40)
        struct.pack_into("<5I", data, 0x500, 0x2130, 0, 0, 0x2150, 0x2140)
        for pos in (0x530, 0x540):
            struct.pack_into("<Q", data, pos, 0x2170)
        data[0x550:0x560] = b"VCRUNTIME140.dll"
        data[0x572:0x572+len(name)] = name
    return data


def cpp_invoice(version):
    data = invoice((), f"__CxxFrameHandler{version}".encode())
    struct.pack_into("<I", data, 0x44c, 0x2050)
    # State 0 covers the two calls but not the code between them.
    changes = [(0x1000, -1), (0x100d, 0), (0x1013, -1), (0x1020, 0), (0x1026, -1)]
    if version == 3:
        struct.pack_into("<7I", data, 0x450, 0x19930522, 2, 0x2070, 1, 0x2080, len(changes), 0x20d0)
        struct.pack_into("<4I", data, 0x470, 0xffffffff, 0, 0xffffffff, 0)
        struct.pack_into("<5I", data, 0x480, 0, 0, 1, 1, 0x2098)
        struct.pack_into("<5I", data, 0x498, 0x40, 0, 0, 0x1050, 0)
        for i, (ip, state) in enumerate(changes):
            struct.pack_into("<Ii", data, 0x4d0+i*8, ip, state)
    else:
        struct.pack_into("<BII", data, 0x450, 0x10, 0x2080, 0x20d0)
        struct.pack_into("<4BI", data, 0x480, 2, 0, 0, 2, 0x2098)
        struct.pack_into("<BBIBB", data, 0x498, 2, 0x20, 0x1050, 2*0x2e, 2*0x3b)
        data[0x4d0] = len(changes)*2
        previous = 0x1000
        for i, (ip, state) in enumerate(changes):
            struct.pack_into("<BB", data, 0x4d1+i*2, 2*(ip-previous), 2*(state+1))
            previous = ip
    return data


def split_cpp():
    """Two parts of one business function with one common catch."""
    data = cpp_invoice(4)
    struct.pack_into("<I", data, 0x98+140, 36)
    struct.pack_into("<III", data, 0x418, 0x10e8, 0x10fe, 0x21a0)
    struct.pack_into("<IIII", data, 0x5a0, 0x21, 0x1000, 0x1041, 0x2040)
    # Normal cold path jumps to the hot epilogue. Only the resume at
    # 10f4 makes the receipt call, before returning to the same epilogue.
    data[0x2e8:0x2fe] = bytes.fromhex(
        "90 90 e8 b1 ff ff ff e9 47 ff ff ff e8 b7 ff ff ff e9 3d ff ff ff")
    struct.pack_into("<BII", data, 0x450, 0x12, 0x2080, 0x21b0)
    struct.pack_into("<BBII", data, 0x498, 2, 0x18, 0x1050, 0x10f4)
    # Leave the primary's last state open to its end. In the other row
    # state 0 begins at +2 from that row's start and ends after the call.
    struct.pack_into("<BIIII", data, 0x5b0, 4, 0x1000, 0x20d0, 0x10e8, 0x21d0)
    data[0x4d0:0x4d3] = bytes([2, 2*0x0d, 2])
    data[0x5d0:0x5d5] = bytes([4, 2*2, 2, 2*5, 0])
    return data


def nested_cpp(version):
    """Three live objects, sibling catches and a try nested in a catch."""
    data = cpp_invoice(version)
    data.extend(bytes(0x200))
    struct.pack_into("<III", data, 0x98+240+40+8, 0x400, 0x2000, 0x400)
    # The first catch either returns or rethrows. Move the lookup table to
    # leave room for a second IAT slot and its null terminator.
    struct.pack_into("<5I", data, 0x500, 0x21d0, 0, 0, 0x21b0, 0x2140)
    for pos in (0x540, 0x5d0):
        struct.pack_into("<3Q", data, pos, 0x2170, 0x2190, 0)
    data[0x5b0:0x5c0] = b"VCRUNTIME140.dll"
    struct.pack_into("19s", data, 0x592, b"_CxxThrowException")
    data[0x259:0x268] = bytes.fromhex("85 c0 74 0a 33 d2 33 c9 ff 15 e1 10 00 00 c3")
    data[0x2b8] = data[0x2c8] = 0xc3
    # State 3 has no action, but still unwinds via 2, 1 and 0.
    unwind = [(-1, 0x10b0), (0, 0), (1, 0x10c0), (2, 0), (3, 0x10a0),
              (2, 0), (5, 0), (5, 0), (0, 0)]
    changes = [(0x1000, -1), (0x100d, 4), (0x1013, 1), (0x1018, 6), (0x1020, 3), (0x1026, -1)]
    blocks = [(3, 4, 7, 0x22d0, (0x1050, 0x1080)), (6, 6, 7, 0x2300, (0x10b8,)),
              (1, 7, 8, 0x2320, (0x10c8,))]
    if version == 3:
        struct.pack_into("<7I", data, 0x450, 0x19930522, len(unwind), 0x2200, len(blocks),
                         0x2290, len(changes), 0x2250)
        for i, record in enumerate(unwind):
            struct.pack_into("<iI", data, 0x600+i*8, *record)
        for i, record in enumerate(changes):
            struct.pack_into("<Ii", data, 0x650+i*8, *record)
        for i, (lo, hi, last, addr, handlers) in enumerate(blocks):
            struct.pack_into("<5I", data, 0x690+i*20, lo, hi, last, len(handlers), addr)
            for j, dest in enumerate(handlers):
                struct.pack_into("<5I", data, addr-0x1c00+j*20, 0x40, 0, 0, dest, 0)
    else:
        def enc(n):
            return bytes([n*2]) if n < 128 else struct.pack("<H", n*4+1)

        struct.pack_into("<BIII", data, 0x450, 0x18, 0x2200, 0x2290, 0x2250)
        encoded = bytearray(enc(len(unwind)))
        starts = {-1: 0}
        for state, (previous, dest) in enumerate(unwind):
            starts[state] = len(encoded)
            encoded += enc(4*(len(encoded)-starts[previous]) + int(bool(dest)))
            if dest:
                encoded += struct.pack("<I", dest) + enc(0x128+state*4)
        data[0x600:0x600+len(encoded)] = encoded
        data[0x650] = 2*len(changes)
        previous = 0x1000
        for i, (ip, state) in enumerate(changes):
            struct.pack_into("<BB", data, 0x651+i*2, 2*(ip-previous), 2*(state+1))
            previous = ip
        data[0x690] = len(blocks)*2
        for i, (lo, hi, last, addr, handlers) in enumerate(blocks):
            struct.pack_into("<3BI", data, 0x691+i*7, lo*2, hi*2, last*2, addr)
            data[addr-0x1c00] = len(handlers)*2
            for j, dest in enumerate(handlers):
                struct.pack_into("<BI", data, addr-0x1c00+1+j*5, 0, dest)
    return data


def delegate(data, gate="b8 01 00 00 00 85 43 04"):
    """A local language wrapper forwards all four parameters to the CRT."""
    data = data.copy()
    struct.pack_into("<I", data, 0x98+240+8, 0x200)
    struct.pack_into("<I", data, 0x98+140, 36)
    # HandlerData contains the FuncInfo RVA *and* a separate gate word.
    data[0x5c0:0x5d0] = data[0x440:0x450]
    struct.pack_into("<I", data, 0x408, 0x21c0)
    struct.pack_into("<I", data, 0x5c8, 0x1100)
    struct.pack_into("<I", data, 0x5d0, 3)
    data[0x2c0] = 0xc3
    code = bytearray.fromhex(
        "53 55 56 57 41 56 48 83 ec 20 49 8b 59 38 48 89 d6 4d 89 c6 "
        "48 89 cd 4c 89 ca 48 89 f1 4c 89 cf 4c 8d 43 04 e8")
    code += struct.pack("<i", 0x10c0 - (0x1100 + len(code) + 4))
    code += bytes.fromhex(gate)
    code += bytes.fromhex("74 11 49 89 f9 4d 89 f0 48 89 f2 48 89 e9 e8")
    code += struct.pack("<i", 0x10e0 - (0x1100 + len(code) + 4))
    code += bytes.fromhex("48 83 c4 20 41 5e 5f 5e 5d 5b c3")
    data[0x300:0x300+len(code)] = code
    struct.pack_into("<III", data, 0x418, 0x1100, 0x1100 + len(code), 0x21e0)
    data[0x5e0:0x5f0] = bytes.fromhex("01 0a 06 00 0a 32 06 e0 04 70 03 60 02 50 01 30")
    return data


def gnu_invoice():
    data = invoice((), b"__gxx_personality_seh0")
    data.extend(bytes(0x200))
    struct.pack_into("<III", data, 0x98+240+40+8, 0x400, 0x2000, 0x400)
    struct.pack_into("<II", data, 0x98+120, 0x2200, 60)
    struct.pack_into("<5I", data, 0x600, 0x2250, 0, 0, 0x2290, 0x2140)
    struct.pack_into("<5I", data, 0x614, 0x2270, 0, 0, 0x22a0, 0x22c0)
    for pos in (0x540, 0x650):
        struct.pack_into("<4Q", data, pos, 0x2170, 0x22e0, 0x2300, 0)
    for pos in (0x670, 0x6c0):
        struct.pack_into("<2Q", data, pos, 0x2320, 0)
    struct.pack_into("16s20s", data, 0x690, b"libstdc++-6.dll", b"libgcc_s_seh-1.dll")
    for pos, symbol in ((0x6e2, b"__cxa_rethrow"), (0x702, b"_ZTIi"), (0x722, b"_Unwind_Resume")):
        data[pos:pos+len(symbol)] = symbol
    # PC-relative indirect type_info, followed through a MinGW import cell.
    struct.pack_into("<Q", data, 0x740, 0x140002150)
    data[0x44c:0x45c] = bytes.fromhex("ff 9b 11 01 08 0d 05 18 01 18 06 20 00 01 00 00")
    struct.pack_into("<i", data, 0x45c, 0x2340-0x205c)
    data[0x218:0x21e] = bytes.fromhex("ff 15 2a 11 00 00")
    data[0x220:0x226] = bytes.fromhex("ff 15 9a 12 00 00")
    return data


def wide_cleanup(padding, count=80, distinct=False):
    """Most protected ranges share a single pad in the third section."""
    data=gnu_invoice()
    data.extend(bytes(0x6c00))
    struct.pack_into("<H",data,0x86,3)
    struct.pack_into("<I",data,0x98+16,0x3000)
    struct.pack_into("<I",data,0x98+56,0x9000)
    struct.pack_into("<III",data,0x98+240+40+8,0x1000,0x2000,0x1000)
    struct.pack_into("<8s4I12xI",data,0x98+240+80,b".wide",0x6000,0x3000,0x6000,0x1400,0x60000020)
    struct.pack_into("16s20s",data,0x690,b"LIBC++.DLL",b"LibUnwind.dll")
    def leb(value):
        return bytes([(value & 127) | 128])+leb(value>>7) if value>=128 else bytes([value])
    def call(ip, target):
        return b"\xe8"+struct.pack("<i",target-ip-5)
    normal=bytearray.fromhex("53 48 83 ec 30")
    normal+=b"\x90"*padding
    start=len(normal)
    for _ in range(count):
        normal+=call(0x3000+len(normal),0x10a0)
    normal+=bytes.fromhex("48 83 c4 30 5b c3")
    pad=len(normal)
    if distinct:
        normal+=b"\x90"*count
    normal+=bytes.fromhex("48 89 d9")
    pc=0x3000+len(normal)
    body=normal+call(pc,0x10b0)+b"\xff\x15"+struct.pack("<i",0x22c0-pc-11)+b"\xcc"
    data[0x1400:0x1400+len(body)]=body
    struct.pack_into("<II",data,0x98+136,0x2000,12)
    struct.pack_into("<III",data,0x400,0x3000,0x3000+len(body),0x2360)
    data[0x760:0x76c]=bytes.fromhex("19 05 02 00 05 52 01 30 d0 10 00 00")
    rows=b"".join(leb(start+i*5)+b"\x05"+leb(pad+(i if distinct else 0))+b"\0" for i in range(count))
    lsda=b"\xff\xff\x01"+leb(len(rows))+rows
    assert len(lsda)<=0xc94
    data[0x76c:0x76c+len(lsda)]=lsda
    return data,pc


def gnu_dispatch():
    """Two MinGW selectors with shared normal and exceptional exits."""
    data = gnu_invoice()
    struct.pack_into("<I", data, 0x600, 0x23a0)
    for pos, symbol in ((0x762, b"__cxa_begin_catch"), (0x782, b"__cxa_end_catch"),
                        (0x7da, b"_ZTId"), (0x7e2, b"__gxx_personality_seh0")):
        data[pos:pos+len(symbol)] = symbol
    for pos in (0x540, 0x7a0):
        struct.pack_into("<7Q", data, pos, 0x23e0, 0x22e0, 0x2300, 0x2360, 0x2380, 0x23d8, 0)
    struct.pack_into("<Q", data, 0x748, 0x140002168)
    data[0x44c:0x459] = bytes.fromhex("ff 9b 15 01 04 0d 05 18 01 01 01 02 00")
    struct.pack_into("<ii", data, 0x45c, 0x2348-0x205c, 0x2340-0x2060)
    # Pass the exception object in RCX and the selector in RDX to a
    # separate cold row. Each protected callback maps to the same cleanup.
    data[0x218:0x220] = bytes.fromhex("48 89 c1 e9 30 00 00 00")
    struct.pack_into("<I", data, 0x410, 0x1090)
    data[0x4c0] = 0x19
    struct.pack_into("<I", data, 0x4c8, 0x10d0)
    data[0x4cc:0x4d8] = bytes.fromhex("ff ff 01 08 18 02 33 00 26 02 33 00")
    data[0x250:0x25c] = bytes.fromhex("48 83 fa 01 74 0c 48 83 fa 02 74 14")
    data[0x268:0x270] = bytes.fromhex("ff d6 eb 0c 90 90 90 90")
    data[0x276:0x278] = bytes.fromhex("ff d7")
    struct.pack_into("<Bi", data, 0x27e, 0xe9, 0x1012-0x1083)
    for ip, slot in ((0x105c, 0x22c0), (0x1062, 0x2158), (0x1070, 0x2158), (0x1078, 0x2160),
                     (0x1083, 0x2160), (0x1089, 0x22c0)):
        struct.pack_into("<BBi", data, ip-0x0e00, 0xff, 0x15, slot-ip-6)
    data[0x28f] = 0xcc
    return data


def protected_switch():
    data = invoice(((0x1010, 0x1017, 1, 0x1028), (0x1020, 0x1027, 1, 0x1030)))
    data[0x200:0x210] = bytes.fromhex("48 83 f9 02 77 33 48 8d 15 73 10 00 00 ff 24 ca")
    struct.pack_into("<3Q", data, 0x480, 0x140001010, 0x140001018, 0x140001020)
    for i, off in enumerate(range(0x210, 0x238, 8)):
        data[off:off+8] = bytes((0xb8, i+1, 0, 0, 0, 0xc3, 0xcc, 0xcc))
    data[0x239:0x23c] = bytes.fromhex("31 c0 c3")
    return data


def shared_pads(count):
    data = gnu_invoice()
    regions = bytes.fromhex("0d 05 18 00 12 04 18 00 18 06 20 00 20 06 32 00")[:4*count]
    data[0x44c:0x450] = bytes((0xff, 0xff, 1, len(regions)))
    data[0x450:0x450+len(regions)] = regions
    return data


def cleanup_fragments(exe, path):
    # Two independent pads enter the same branch, one from above it
    # in memory. A query inside the join must not inherit ECX=7 or 9.
    def pads(early, late):
        data = gnu_invoice()
        data[0x212:0x241] = bytes.fromhex("4883c430 5b c3").ljust(0x2f, b"\xcc")
        data[0x218:0x21f] = bytes.fromhex("b907000000 eb01")
        data[0x220:0x22d] = bytes.fromhex("85c9 7403 8b4104 4883c430 5b c3")
        data[0x230:0x237] = bytes.fromhex("b909000000 ebe9")
        data[0x44c:0x458] = bytes((255, 255, 1, 8, 13, 5, early, 0, 18, 4, late, 0))
        return data

    def addresses(row):
        return [x["rva"] for x in row["lines"]]

    for early, late, start, label in ((0x18, 0x30, 0x1020, "shared EH block"),
                                      (0, 0x30, 0x1020, "landing pad +0x1030"),
                                      (0x18, 0x18, 0x1018, "landing pad +0x1018")):
        path.write_bytes(pads(early, late))
        commands = ["function-asm 1022 16", "function-asm entry 16", "explain 1022 16",
                    "decompile 1022 16", "function-asm entry,1022 16", "function-asm 1022 16",
                    "function-asm 1023 16", "function-asm 1022 1", "next"]
        raw, normal, explained, body, batch, again, middle, first, more = run(exe, path, commands)
        assert raw == again and 0x1022 in addresses(raw) and addresses(raw)[0] == start, raw
        assert addresses(normal)[0] == 0x1000 and 0x1022 not in addresses(normal), normal
        assert addresses(middle)[0] == 0x1000, middle
        assert first["lines"] + more["lines"] == raw["lines"][:2], (first, more)
        assert batch["functions"][1]["answer"]["lines"] == raw["lines"], batch
        for row in (raw, explained, body, batch["functions"][1]["answer"]):
            assert row["lines"] and label in row["scope"] and "normal flow" not in row["scope"], row
            if start == 0x1020:
                assert 0x1018 not in addresses(row) and 0x1030 not in addresses(row), row

    # An ordinary incoming edge takes precedence over either handler.
    data = pads(0x18, 0x30)
    data[0x212:0x214] = bytes.fromhex("eb0c")
    path.write_bytes(data)
    normal, = run(exe, path, ["function-asm 1022 16"])
    assert addresses(normal)[0] == 0x1000 and 0x1022 in addresses(normal), normal

    # The second pad jumps into the middle of a distinct unwind
    # record. No reference query or cached index is needed.
    split = pads(0x18, 0x30)
    split[0x200:0x218] = bytes.fromhex(
        "53 4883ec30 e896000000 e891000000 4883c430 5b c3").ljust(24, b"\xcc")
    split[0x440:0x448] = bytes.fromhex("19050200 05520130")
    split[0x450:0x458] = bytes.fromhex("05 05 18 00 0a 05 30 00")
    split[0x218:0x21a] = bytes.fromhex("eb36")
    split[0x230:0x232] = bytes.fromhex("eb26")
    split[0x250:0x269] = bytes.fromhex(
        "4883c430 5b c3 cccc 85c9 7403 8b4104 4883c430 5b c3").ljust(25, b"\xcc")
    split[0x4c0:0x4d4] = bytes.fromhex("19000300 00340600 00620000 d0100000 ffff0100")
    path.write_bytes(split)
    raw, normal, branch, full, batch, refs, replay = run(exe, path, [
        "function-asm 105a", "function-asm 1050", "branch 105a", "explain 105a",
        "function-asm 105a,1050", "xref 1058", "function-asm 105a"])
    assert addresses(normal)[0] == 0x1050 and 0x105a not in addresses(normal), normal
    assert 0x1030 in addresses(refs) and replay == raw, (refs, raw, replay)
    assert 0x105a in addresses(raw) and 0x105a in addresses(branch), (raw, branch)
    for row in (raw, full, branch, batch["functions"][0]["answer"]):
        assert "via +0x1058" in row["scope"] and row["lines"], row
    # A hot conditional branch can use a different entry than the
    # landing pad that establishes the hot/cold relationship.
    guarded = split.copy()
    guarded[0x20f:0x217] = bytes.fromhex("7447 4883c430 5b c3")
    guarded[0x456] = 0
    path.write_bytes(guarded)
    selected, = run(exe, path, ["function-asm 105a"])
    assert addresses(selected)[0] == 0x1058, selected
    # A direct jump remains sufficient on its own. Replacing the
    # hot CALL with an early return leaves only unreachable bytes.
    guarded[0x452] = 0
    path.write_bytes(guarded)
    selected, = run(exe, path, ["function-asm 105a"])
    assert addresses(selected)[0] == 0x1058, selected
    guarded[0x205] = 0xc3
    path.write_bytes(guarded)
    untouched, = run(exe, path, ["function-asm 105a"])
    assert addresses(untouched)[0] == 0x1050, untouched

    # The end of SUB is not the end of a frame with XMM saves.
    # Both unwind records and the real stack displacement must match.
    vector = split.copy()
    vector[0x200:0x220] = bytes.fromhex(
        "53 4883ec30 0f29742420 e891000000 0f28742420 4883c430 5b c3").ljust(32, b"\xcc")
    vector[0x440:0x458] = bytes.fromhex(
        "190a0400 0a680200 05520130 d0100000 ffff0104 0a053000")
    vector[0x4c0:0x4d8] = bytes.fromhex(
        "19000500 00680200 00340600 00620000 d0100000 ffff0100")
    vector[0x25f:0x26a] = bytes.fromhex("0f28742420 4883c430 5b c3")
    struct.pack_into("<I", vector, 0x410, 0x106a)
    for offset in (None, 0x209, 0x445, 0x4c5, 0x4c6):
        trial = vector.copy()
        if offset:
            trial[offset] ^= 1
        path.write_bytes(trial)
        selected, = run(exe, path, ["function-asm 105a"])
        assert (0x105a in addresses(selected)) == (offset is None), (offset, selected)

    # Equivalent signed short allocation and its combined synthetic
    # frame. A wrong sign disagrees even if the unwind codes match.
    add = split.copy()
    add[0x201:0x205] = bytes.fromhex("4883c480")
    for start in (0x20f, 0x250, 0x25f):
        add[start:start+4] = bytes.fromhex("4883ec80")
    add[0x445] = 0xf2
    add[0x4c2] = 4
    add[0x4c6] = 0x10
    add[0x4c9:0x4cc] = bytes.fromhex("011100")
    for op in (0x80, 0x7f):
        add[0x204] = op
        path.write_bytes(add)
        selected, = run(exe, path, ["function-asm 105a"])
        assert (0x105a in addresses(selected)) == (op == 0x80), selected

    # A trap on another path cannot lend state or invalidate the
    # verified compare. Crossing the trap itself cannot certify it.
    trap = pads(0x18, 0x30)
    trap[0x212] = 0xcc
    path.write_bytes(trap)
    raw, branch = run(exe, path, ["function-asm 1022", "branch 1022"])
    assert 0x1022 in addresses(raw) and 0x1022 in addresses(branch), (raw, branch)

    # Matching frame alone, matching address alone, malformed metadata
    # and another personality cannot supply a landing-pad entry.
    for offset, value in ((0x231, 0x1e), (0x4c6, 5), (0x4c9, 0x52), (0x456, 0), (0x4cc, 0xb0)):
        broken = split.copy()
        broken[offset] = value
        path.write_bytes(broken)
        row, = run(exe, path, ["function-asm 105a"])
        assert addresses(row)[0] == 0x1050 and 0x105a not in addresses(row), (offset, row)


def check(exe, root):
    cleanup_fragments(exe, root/"fragments.dll")
    path = root/"invoice.dll"

    def query(data, *commands):
        path.write_bytes(data)
        return run(exe, path, commands or ["handlers entry"])

    def targets(answer):
        return [item["rva"] for item in answer["lines"]]

    # Keep the normal frame and the exception entry in different graphs.
    # The cleanup follows RET in the same PE extent for GNU and has a
    # separate funclet in the MSVC case. Both can describe the same RSP.
    def isolated_cleanup(msvc=False):
        data = cpp_invoice(3) if msvc else gnu_invoice()
        data[0x200:0x220] = bytes.fromhex(
            "53 48 83 ec 30 8b 49 04 89 4c 24 20 e8 8f 00 00 00 "
            "8b 44 24 20 48 83 c4 30 5b c3").ljust(32, b"\xcc")
        data[0x440:0x448] = bytes.fromhex("19 05 02 00 05 52 01 30")
        if msvc:
            struct.pack_into("<7I", data, 0x450, 0x19930522, 1, 0x2070, 0, 0, 3, 0x20d0)
            struct.pack_into("<II", data, 0x470, 0xffffffff, 0x1050)
            for i, (at, state) in enumerate([(0x1000, -1), (0x100c, 0), (0x1011, -1)]):
                struct.pack_into("<Ii", data, 0x4d0+i*8, at, state)
        else:
            data[0x44c:0x454] = bytes.fromhex("ff ff 01 04 0c 05 20 00")
        return data

    for msvc, cleanup in ((False, 0x1020), (True, 0x1050)):
        data = isolated_cleanup(msvc)
        expected, paths, raw, full = query(
            data, "explain entry", "handlers entry", "function-asm entry", "decompile entry")
        assert targets(paths) == [cleanup] and "cleanup" in text(paths)
        assert "normal flow" in expected["scope"] and "rsp=entry.rsp-56" in expected["scope"], expected
        assert "[rsp+32]" in text(expected) and "push" not in text(expected)
        assert all("push" in text(view) and "pop" in text(view) for view in (raw, full))
        for primer in ("explain entry 50 0 1000", "decompile entry 50 0 1000", "handlers entry", "fields entry"):
            _, again, first, follow, direct = query(
                data, primer, "explain entry", "explain entry 1", "next", "explain entry 1 1")
            assert again == expected and targets(first) == [0x1005] and follow == direct, (primer, again)
        wrong = data.copy()
        wrong[0x445] = 0x62
        assert "push" in text(query(wrong, "explain entry")[0])

    # Two landing pads share a tail between their entry addresses. The
    # higher pad jumps backwards. A PC-ordered search loses its definitions.
    def joined_cleanup(left="b9 01000000 85c0", right="b9 02000000 85d2",
                       tail="7401 c3 c3", second=0x30):
        data = gnu_invoice()
        data[0x200:0x241] = bytes.fromhex("4883ec28 e897000000 e892000000 4883c428 c3").ljust(65, b"\xcc")
        data[0x440:0x448] = bytes.fromhex("19 04 01 00 04 42 00 00")
        data[0x44c:0x458] = bytes.fromhex("ff ff 01 08 04 05 20 00 09 05 30 00")
        data[0x456] = second
        for at, ins in [(0x20, left), (0x30, right)]:
            raw = bytes.fromhex(ins)
            raw += bytes((0xeb, (0x2a - (at + len(raw) + 2)) % 256))
            data[0x200+at:0x200+at+len(raw)] = raw
        raw = bytes.fromhex(tail)
        data[0x22a:0x22a+len(raw)] = raw
        return data

    path.write_bytes(joined_cleanup())
    for mode in ("--session", "--session-compact"):
        normal, regs, flags, guards, first, rest, explicit, after, again = call_pages(exe, path, root, mode,
            "function-asm entry 100", "origin 102a,ecx", "branch 102a", "guards 102d",
            "origin 102a,ecx 1", "next", "origin 102a,ecx 12 0 1020", "function-asm entry 100", "origin 102a,ecx")
        assert regs == again and targets(regs) == [0x1020, 0x1030] and "EH" in regs["scope"], regs
        assert "unresolved" not in regs["scope"] and targets(flags) == [0x102a, 0x1025, 0x1035], flags
        assert targets(guards) == [0x102a] and all(t in text(guards) for t in ("+0x1025", "+0x1035")), guards
        assert first["limited"] and not rest["limited"] and first["lines"] + rest["lines"] == regs["lines"]
        assert targets(explicit) == [0x1020] and normal == after and max(targets(after)) < 0x1020, after
    regs, flags = query(joined_cleanup(second=0x2a), "origin 102a,ecx", "branch 102a")
    assert targets(regs) == [0x1020] and "additional sources unresolved" in regs["scope"], regs
    assert targets(flags) == [0x102a, 0x1025] and "additional flag sources unresolved" in flags["scope"], flags
    regs, = query(joined_cleanup(right="85d2"), "origin 102a,ecx")
    assert targets(regs) == [0x1020] and "additional sources unresolved" in regs["scope"], regs
    regs, = query(joined_cleanup(right="4885d2 7502 ffe2 b902000000"), "origin 102a,ecx")
    assert targets(regs) == [0x1020, 0x1037] and "unresolved indirect jump" in regs["scope"], regs
    overlap, = query(joined_cleanup(second=0x21), "origin 102a,ecx")
    assert not targets(overlap), overlap
    # Both ranges use one pad, which jumps back before returning to a
    # later tail. Starting a bounded walk at the pad would drop the tail.
    back = joined_cleanup(tail="eb 0e")
    back[0x452] = 0x30
    back[0x23a] = 0xc3
    before, after = query(back, "origin 102a,ecx", "origin 103a,ecx")
    assert targets(before) == targets(after) == [0x1030] and "exception entry" in after["scope"], after
    partial = joined_cleanup(tail="e8 81000000 c3")
    partial[0x212:0x214] = bytes.fromhex("ff e0")  # normal arm has an indirect exit
    path.write_bytes(partial)
    refs, selected, exact, sources = call_pages(exe, path, root, "--session-compact",
        "xref call:10b0", "explain @1", "explain call:102a", "origin 102a,ecx")
    assert targets(refs) == [0x102a] and selected == exact and targets(exact) == [0x102a], (refs, selected)
    assert targets(sources) == [0x1020, 0x1030] and "unresolved indirect jump" in sources["scope"], sources
    stack, = query(joined_cleanup("c7442420 01000000", "c7442420 02000000", "8b4c2420 c3"), "origin 102e,ecx")
    assert targets(stack) == [0x102a, 0x1020, 0x1030] and text(stack).count("stack store") == 2, stack
    fp, = query(joined_cleanup("f30f104b04", "f30f104a08"), "origin 102a,xmm1.f32")
    assert set(targets(fp)) == {0x1020, 0x1030} and text(fp).count("movss") == 2, fp

    # Two distinct protected calls can reach the same out-of-line cleanup.
    # The last explanation page lists its single physical call exactly
    # once. Neither the normal assembly nor a fragment acquires this edge.
    data = isolated_cleanup()
    data[0x211:0x220] = bytes.fromhex("e8 8a000000 8b 44 24 20 48 83 c4 30 5b c3")
    data[0x220:0x22b] = bytes.fromhex("e8 8b000000 ff 15 95120000")
    data[0x44c:0x458] = bytes.fromhex("ff ff 01 08 0c 05 20 00 11 05 20 00")
    whole, asm, fragment, again = query(data, "explain entry 100", "function-asm entry 100",
                                        "explain entry 100 0 1005", "explain entry 100")
    assert whole == again and text(whole).count("EH call +0x10b0") == 1, whole
    assert targets(whole)[-1] == 0x1020 and 0x1020 not in targets(asm), (whole, asm)
    assert "fragment" in fragment["scope"] and "EH " not in text(fragment), fragment
    offset = len(text(whole).splitlines()) - 1
    lead, tail, direct = query(data, f"explain entry {offset}", "next", f"explain entry 1 {offset}")
    assert lead["next_skip"] == offset and tail == direct and not tail["limited"], (lead, tail, direct)
    assert tail["lines"] == whole["lines"][-1:]
    compact, = run(exe, path, ["explain entry 100"], mode="--session-compact")
    assert "EH " not in text(compact)
    # Exact lookup includes a bare call without adding noise to the
    # compact supplement, or inventing an order between landing pads.
    for mode, expected in (("--session",whole),("--session-compact",compact)):
        exact,normal,again,interior=call_pages(exe,path,root,mode,
            "explain call:1020","explain entry 100","explain call:1020 1","explain call:1021")
        assert exact==again and exact["lines"]==whole["lines"][-1:] and not exact["limited"],exact
        assert "normal flow" not in exact["scope"] and "fragment" not in exact["scope"],exact
        assert normal==expected and "error" in interior,(normal,interior)
        refs,selected,raw,constrained,refs2,limited=call_pages(exe,path,root,mode,
            "xref call:10b0 1","explain @1","asm @1 1","explain 1020 12","xref call:10b0 1","explain @1 12")
        assert targets(refs)==[0x1020] and refs==refs2 and selected==exact,(refs,selected)
        assert targets(raw)==[0x1020] and "call " in text(raw),raw
        assert limited==constrained,(limited,constrained)
        # The two protected calls share a pad. The direct page skips
        # its IAT resume. Neither page enters the normal assembly graph.
        page,tail,chosen,all_sites,grouped,by_group,replay,regular=call_pages(exe,path,root,mode,
            "calls direct:entry 2","next","explain @1","calls direct:entry 8","calls entry 8",
            "explain @3","calls direct:entry 8","function-asm entry 32")
        assert page["limited"] and not tail["limited"] and chosen==exact,(page,tail,chosen)
        assert page["lines"]+tail["lines"]==all_sites["lines"] and replay==all_sites
        assert targets(all_sites)==[0x100c,0x1011,0x1020] and text(tail)=="+0x10b0 ; EH",all_sites
        assert targets(grouped)==[0x100c,0x1020,0x1025] and text(grouped).count(" ; EH")==2,grouped
        assert "_Unwind_Resume" in text(grouped) and "noreturn" in text(grouped)
        if mode=="--session-compact":
            assert targets(by_group)==[0x1025] and "EH call iat[" in text(by_group),by_group
        assert 0x1020 not in targets(regular) and 0x1025 not in targets(regular)
    # The pad is physically between two normal calls and jumps to
    # the latter one. Count the rejoined tail once. A mixed group
    # retains a normal representative and an explicit EH subtotal.
    interleaved=data.copy()
    interleaved[0x200:0x241]=bytes.fromhex("4883ec28 e8 97000000 eb25").ljust(65,b"\xcc")
    interleaved[0x220:0x227]=bytes.fromhex("e8 7b000000 eb09")
    interleaved[0x230:0x23a]=bytes.fromhex("e8 6b000000 4883c428 c3")
    interleaved[0x44c:0x454]=bytes.fromhex("ff ff 01 04 04 05 20 00")
    path.write_bytes(interleaved)
    for mode in ("--session","--session-compact"):
        grouped,first,middle,last,all_sites,selected,assembly,again=call_pages(exe,path,root,mode,
            "calls entry","calls direct:entry 1","next","next","calls direct:entry",
            "explain @2","function-asm entry","calls entry")
        assert targets(grouped)==[0x1004] and text(grouped)=="+0x10a0 x3 (1 EH)" and grouped==again,grouped
        assert targets(all_sites)==[0x1004,0x1020,0x1030] and text(all_sites).count("EH")==1,all_sites
        assert first["lines"]+middle["lines"]+last["lines"]==all_sites["lines"] and not last["limited"]
        assert targets(selected)==[0x1020] and text(selected)=="EH call +0x10a0",selected
        assert targets(assembly)==[0x1000,0x1004,0x1009,0x1030,0x1035,0x1039],assembly
    # A record intersecting only part of a CALL cannot activate a pad.
    interleaved[0x451]=4
    normal,grouped=query(interleaved,"calls direct:entry","calls entry")
    assert targets(normal)==[0x1004,0x1030] and text(grouped)=="+0x10a0 x2",normal
    # A shared root must survive a long range list, both transitions
    # to the wide body path and either population order of the caches.
    for padding in (0, 4200, 22000):
        wide,pc=wide_cleanup(padding)
        path.write_bytes(wide)
        before,refs,selected,same,interior=call_pages(exe,path,root,"--session-compact",
            f"explain call:{pc:x} 1","xref call:10b0 32","explain call:@1 1",
            f"explain call:{pc:x} 1",f"explain call:{pc+1:x} 1")
        assert targets(before)==targets(refs)==[pc] and "EH call +0x10b0" in text(before),(before,refs)
        assert selected==same==before and "error" in interior,(selected,same,interior)
        refs,selected,asm=call_pages(exe,path,root,"--session","xref call:10b0 32","explain @1",f"asm {pc:x} 1")
        assert targets(refs)==targets(selected)==targets(asm)==[pc] and "EH call " in text(selected),(refs,selected)
        # The following IAT call has no immediate target. It is addressable
        # from the same verified pad, but does not extend the normal pages.
        ask=f"explain call:{pc+5:x} 1"
        for mode in ("--session","--session-compact"):
            resume,page,direct,inside,repeat,again=call_pages(exe,path,root,mode,
                ask,"explain entry 512",f"explain call:{pc:x} 1",f"explain call:{pc+6:x} 1",ask,"explain entry 512")
            assert resume==repeat and not resume["limited"] and targets(resume)==[pc+5],resume
            assert text(resume)=="EH call iat[LibUnwind.dll!_Unwind_Resume] [noreturn]",resume
            assert direct==before and "error" in inside and page==again and pc+5 not in targets(page)
            assert call_pages(exe,path,root,mode,"explain entry 512",ask)==[page,resume]
        # A matching name in an unrelated DLL does not close the
        # cleanup at the call. INT3 on its own is resumable.
        wide[0x6a0]=ord("x")
        path.write_bytes(wide)
        rejected=call_pages(exe,path,root,"--session",f"explain call:{pc:x} 1",ask)
        assert all("error" in row for row in rejected),rejected
    # A direct call into a rethrow/resume thunk ends this pad. It
    # remains addressable, but never adds a fall-through or a second
    # row to the compact normal view. Exercise the wide lookup too.
    for padding,slot,name in ((0,0x2148,"__cxa_rethrow"), (4200,0x22c0,"_Unwind_Resume"),
                              (22000,0x2148,"__cxa_rethrow")):
        wide,pc=wide_cleanup(padding,count=3)
        wide[0x2b0:0x2b6]=b"\xff\x25"+struct.pack("<i",slot-0x10b6)
        path.write_bytes(wide)
        main,refs,chosen,exact,inside,again=call_pages(exe,path,root,"--session-compact",
            "explain entry 64","xref call:10b0 1","explain call:@1 1",f"explain call:{pc:x} 1",
            f"explain call:{pc+1:x} 1","explain entry 64")
        assert main==again and pc not in targets(main) and "error" in inside,(main,inside)
        assert targets(refs)==targets(chosen)==[pc] and chosen==exact,(refs,chosen,exact)
        assert name+" [noreturn]" in text(chosen) and not chosen["limited"],chosen
        if not padding:
            page,full,again=call_pages(exe,path,root,"--session",
                f"explain call:{pc:x} 1","explain entry 100",f"explain call:{pc:x} 1")
            assert page==again and targets(full).count(pc)==1 and name in text(page),(page,full)
    # The broad entry graph is shared by origin and guards. A reached
    # local setter is still valid after more than 512 incoming pads.
    wide,pc=wide_cleanup(4200,520,True)
    path.write_bytes(wide)
    source,exact,again=call_pages(exe,path,root,"--session-compact",
        f"origin {pc:x},rcx",f"explain call:{pc:x}",f"origin {pc:x},rcx")
    assert source==again and targets(source)==[pc-3] and "mov rcx, rbx" in text(source),source
    assert targets(exact)==[pc] and "EH call " in text(exact),exact
    tail,chosen,grouped=call_pages(exe,path,root,"--session-compact",
        "calls direct:entry 2 519","explain @2","calls entry")
    assert targets(tail)[-1]==pc and len(targets(tail))==2 and not tail["limited"] and chosen==exact,tail
    assert targets(grouped)==[0x3005+4200,pc,pc+5] and "x520" in text(grouped),grouped
    # GCC C emits cleanup-only LSDA records with its own personality.
    # Its landing pads are independent xref roots, never ordinary calls.
    def c_handler(blob):
        assert b"__gxx_personality_seh0" in blob
        return blob.replace(b"__gxx_personality_seh0",b"__gcc_personality_seh0")
    paths,normal,exact,refs=query(c_handler(data),"handlers entry","calls direct:entry",
                                  "explain call:1020","xref call:10b0")
    assert targets(paths)==[0x1020,0x1020] and "cleanup" in text(paths)
    assert targets(normal)==[0x100c,0x1011,0x1020] and targets(refs)==[0x1020],(normal,refs)
    assert text(normal).endswith("+0x10b0 ; EH"),normal
    assert exact["lines"]==whole["lines"][-1:]
    unsupported,=query(c_handler(gnu_invoice()),"handlers entry")
    assert not targets(unsupported) and "catch" not in text(unsupported)
    # A protected call inside one cleanup can activate another pad.
    # Closing the metadata cycle must neither duplicate the first pad
    # nor make an unreachable protected range seed the second by itself.
    nested=isolated_cleanup()
    nested[0x220:0x226]=bytes.fromhex("e8 8b000000 c3")
    nested[0x230:0x236]=bytes.fromhex("e8 8b000000 c3")
    nested[0x44c:0x45c]=bytes.fromhex("ff ff 01 0c 0c 05 20 00 20 05 30 00 30 05 20 00")
    inner,supplement,normal=query(nested,"explain call:1030","explain entry 100","calls direct:entry")
    assert targets(inner)==[0x1030] and "10c0" in text(inner)
    assert targets(supplement)[-2:]==[0x1020,0x1030] and text(supplement).count("EH ")==2
    assert targets(normal)==[0x100c,0x1020,0x1030] and text(normal).count(" ; EH")==2,normal
    nested[0x455]=4  # Ends before the protected CALL completes.
    path.write_bytes(nested)
    assert "error" in call_pages(exe,path,root,"--session","explain call:1030")[0]
    before,group,again=query(nested,"calls direct:entry","calls entry","calls direct:entry")
    assert targets(before)==[0x100c,0x1020] and before==again,(before,again)
    assert "partial: EH walk" in before["scope"] and "partial: EH walk" in group["scope"],(before,group)
    # A verified jump into another part of the same cold extent must
    # not make the unprotected nested pad a valid CALL path.
    nested[0x240]=0xc3
    nested[0x250:0x255]=bytes.fromhex("e9 ebffffff")
    path.write_bytes(nested)
    refs,invalid=call_pages(exe,path,root,"--session-compact","xref rva:1040","explain call:1030")
    assert 0x1050 in targets(refs) and "error" in invalid,(refs,invalid)
    # A small pad jumps back to a long, already verified normal suffix.
    # The normal instructions must not consume the pad's walk budget.
    shared=isolated_cleanup()
    section=0x98+240
    text_pos=len(shared)
    shared+=shared[0x200:0x400]+bytes(0x400)
    struct.pack_into("<IIII",shared,section+8,0x600,0x1000,0x600,text_pos)
    struct.pack_into("<III",shared,0x40c,0x1100,0x1391,0x2040)
    base=text_pos+0x100
    shared[base:base+12]=shared[text_pos:text_pos+12]
    shared[base+12:base+19]=bytes.fromhex("e8 8f ff ff ff eb 2d")
    shared[base+32:base+39]=bytes.fromhex("e8 8b ff ff ff eb 19")
    shared[base+64:base+657]=b"\x90"*592+b"\xc3"
    exact,normal=query(shared,"explain call:1120","calls direct:1100")
    assert targets(exact)==[0x1120] and targets(normal)==[0x110c,0x1120],(exact,normal)
    # A named, physically confirmed input carries useful evidence into
    # the compact view. A second entry at the call bypasses the LEA.
    known = data.copy()
    known[0x220:0x230] = bytes.fromhex("48 8d 4c 24 20 e8 86000000 ff 15 90120000")
    name = b"_Z6finishPi"
    struct.pack_into("<II", known, 0x8c, len(known), 1)
    known += struct.pack("<IIIhHBBI", 0, 4, 0xb0, 1, 0x20, 2, 0, 5+len(name)) + name + b"\0"
    for pad, argument in ((0x20, "rsp+32"), (0x25, "rcx")):
        known[0x456] = pad
        path.write_bytes(known)
        compact, = run(exe, path, ["explain entry 100"], mode="--session-compact")
        assert targets(compact)[-1] == 0x1025 and f"EH finish({argument})" in text(compact), compact
        exact,ordinary,exact_again=call_pages(exe,path,root,"--session-compact",
            "explain call:1025","explain entry 100","explain call:1025")
        assert exact==exact_again and exact["lines"]==compact["lines"][-1:] and ordinary==compact
        refs,selected,cached,selected_again=call_pages(exe,path,root,"--session-compact",
            "xref 10b0","explain @1","xref call:10b0","explain @1")
        assert targets(refs)==targets(cached)==[0x1025] and selected==selected_again==exact,(refs,selected)
    # An echoed pointer that was written through can be hidden result
    # storage. A proved input remains useful, without a guessed signature.
    known[0x2b0:0x2b7] = bytes.fromhex("ff 41 10 48 89 c8 c3")
    for move, value in (("90 90 48 89 d9", "rbx"), ("48 8b 4c 24 20", "[rsp+32]")):
        known[0x220:0x225] = bytes.fromhex(move)
        for pad in (0x20, 0x25):
            known[0x456] = pad
            path.write_bytes(known)
            compact, = run(exe, path, ["explain entry 100"], mode="--session-compact")
            assert "EH finish(" not in text(compact), compact
            if pad == 0x20:
                assert f"[in rcx={value}]" in text(compact), compact
            else:
                assert "EH " not in text(compact), compact

    # Two reads do not prove an ordered signature. In particular, the
    # callee can echo RCX after using it as hidden result storage.
    both="48 89 51 10 48 89 c8 c3"
    pair="48 8b 4b 08 48 8b 53 18"
    def input_evidence(setup,expected,callee="ff 41 10 48 89 c8 c3",second=0x20,other=""):
        probe=known.copy()
        raw=bytes.fromhex(setup)
        pc=0x1020+len(raw)
        raw+=b"\xe8"+struct.pack("<i",0x10b0-pc-5)+b"\xc3"
        probe[0x220:0x220+len(raw)]=raw
        if other:
            second=0x30
            branch=bytes.fromhex(other)
            branch+=bytes((0xeb,(pc-0x1030-len(branch)-2)%256))
            probe[0x230:0x230+len(branch)]=branch
        probe[0x456]=second
        target=bytes.fromhex(callee)
        probe[0x2b0:0x2b0+len(target)]=target
        path.write_bytes(probe)
        body,exact,listed,selected=call_pages(exe,path,root,"--session-compact",
            "explain entry 100",f"explain call:{pc:x} 1","calls direct:entry","explain @3")
        assert targets(listed)==[0x100c,0x1011,pc] and selected==exact,(listed,selected,exact)
        assert targets(exact)==[pc] and "EH call +0x10b0" in text(exact),exact
        if expected:
            assert text(exact).endswith(f"[in {expected}]") and body["lines"][-1:]==exact["lines"],(body,exact)
        else:
            assert "[in " not in text(exact) and "EH " not in text(body),(body,exact)

    input_evidence(pair,"rcx=[rbx+8],rdx=[rbx+24]",both)
    input_evidence(pair,"rdx=[rbx+24]","ff 42 10 48 89 d0 c3")
    input_evidence(pair,"rdx=[rbx+24]",both,second=0x24)  # Another landing bypasses the RCX load.
    # Both the fall-through and the taken path of a null check can
    # establish the same load, provided there is no alternative entry.
    for check in ("74 05","75 01 c3"):
        input_evidence("48 8b 4b 08 48 85 c9 "+check,"rcx=[rbx+8]")
    input_evidence("48 8d 4c 24 20 48 89 7c 24 20","rcx=rsp+32")
    input_evidence("48 89 e9 48 83 c5 08","rcx=rbp@+0x1020")
    input_evidence("48 89 f9","rcx=one of {rdi, rsp+32}",other="48 8d 4c 24 20")
    input_evidence("48 89 f9",None,other="90")  # One arm has no setter.
    input_evidence("48 89 f9 48 89 f2",None,both,other="48 89 d9 48 89 fa")  # Correlated alternatives.
    input_evidence("48 8b 4b 08 48 89 02",None)  # A store might alias the load.
    input_evidence("48 8b 4b 08 40 88 fb",None)  # Partial write to the address base.
    input_evidence("48 89 f9 b1 00",None)  # Partial write to the input.
    # A table entry entering the middle of another pad's CALL is invalid.
    data[0x456] = 0x21
    assert "EH " not in text(query(data, "explain entry 100")[0])
    assert "error" in call_pages(exe,path,root,"--session","explain call:1020")[0]
    direct,grouped=query(data,"calls direct:entry","calls entry")
    assert targets(direct)==[0x100c,0x1011] and targets(grouped)==[0x100c],(direct,grouped)
    assert all("partial: EH" in r["scope"] for r in (direct,grouped))

    # The same stack layout is insufficient if the landing pad overlaps
    # a normal instruction, inside or at its first byte, or a catch exists.
    for pos in (0x01, 0x05, 0x07, 0x0c, 0x0d, 0x11, 0x1a):
        data = isolated_cleanup()
        data[0x452] = pos
        assert "push" in text(query(data, "explain entry")[0]), pos
    data = isolated_cleanup()
    data[0x44c:0x45c] = bytes.fromhex("ff 9b 11 01 08 0c 05 20 01 20 06 28 00 01 00 00")
    data[0x228:0x22e] = bytes.fromhex("ff 15 92 12 00 00")
    paths, normal = query(data, "handlers entry", "explain entry")
    assert "catch" in text(paths) and "push" in text(normal), (paths, normal)

    # The query address can be the dispatch instruction, while the body
    # starts in a different protected interval (or outside every interval).
    data = protected_switch()
    for mode in ("explain", "decompile"):
        for i, (pc, pad) in enumerate(((0x1010, 0x1028), (0x1018, 0), (0x1020, 0x1030))):
            case, direct, rows = query(data, f"{mode} 100d[{i}]", f"{mode} 1000 12 0 {pc:x}", f"handlers {pc:x}")
            assert case == direct and targets(case)[0] == pc, (case, direct)
            assert targets(rows) == ([pad] if pad else [])
            for dest in (0x1028, 0x1030):
                assert (f"except +0x{dest:x}" in case["scope"]) == (pad == dest), case
            assert ("outside listed EH ranges" in case["scope"]) == (not pad), case
    for pc in (0x1005, 0x103b):
        plain, asm, batch, rows = query(invoice(), f"explain {pc:x}", f"function-asm {pc:x}",
                                         f"function-asm entry,{pc:x}", f"handlers {pc:x}")
        assert not rows["lines"]
        for answer in (plain, asm, batch["functions"][1]["answer"]):
            assert f"+0x{pc:x} outside listed EH ranges" in answer["scope"], answer
            assert "except +" not in answer["scope"]
        assert "filter +0x1080" in batch["functions"][0]["answer"]["scope"], batch

    # The exact call row already identifies the protected PC. The
    # ordinary view and larger pages keep both interval boundaries.
    path.write_bytes(shared_pads(2))
    one, caller, page, detail = run(exe, path, ["explain call:100d 1", "explain caller:10a0,1 1",
                                                "explain call:100d 2", "handlers 100d"], mode="--session-compact")
    full, = run(exe, path, ["explain call:100d 1"])
    assert targets(one) == targets(caller) == [0x100d] and targets(detail) == [0x1018], (one, caller, detail)
    assert one["scope"].endswith("normal flow; EH landing pad +0x1018"), one
    assert caller.get("scope_ref") == "prev" and caller["call"]["rva"] == 0x100d, caller
    assert page["scope"] == full["scope"] == one["scope"] + " for [+0x100d,+0x1012)", page
    assert one["lines"] == full["lines"] and one["next_skip"] == full["next_skip"], one
    outside = shared_pads(1)
    outside[0x450] = 0x12
    path.write_bytes(outside)
    off, = run(exe, path, ["explain call:100d 1"], mode="--session-compact")
    assert off["scope"].endswith("normal flow; outside listed EH ranges"), off
    path.write_bytes(invoice())
    filters, = run(exe, path, ["explain call:100d 1"], mode="--session-compact")
    assert "filter +0x1080 for [+0x100d," in filters["scope"], filters

    # A summary projected from the metadata cannot substitute for a
    # requested handler analysis. Switching views in either order must
    # keep every interval, including aliases of the same landing pad.
    for count, label in [
        (1, "landing pad +0x1018 for [+0x100d,+0x1012)"),
        (2, "2 ranges, landing pad +0x1018"),
        (3, "3 ranges, landing pads +0x1018, +0x1020"),
        (4, "4 ranges, landing pads +0x1018, +0x1020, ..."),
    ]:
        data = shared_pads(count)
        first, rows, again, detail = query(data, "explain entry", "handlers entry", "explain entry", "handlers 100d")
        early, second = query(data, "handlers entry", "explain entry")
        assert first == again == second and first["scope"].endswith(label), (first, again, second)
        assert rows == early and targets(rows) == [0x1018, 0x1018, 0x1020, 0x1032][:count], rows
        assert detail["lines"] == rows["lines"][:1] and "cleanup" in text(detail), detail
    for count in (0, 1):
        data = shared_pads(count)
        data[0x452] = 0
        start, rows, later = query(data, "explain entry", "handlers entry", "calls entry")
        assert not rows["lines"] and rows["scope"] == "GCC LSDA"
        assert all("LSDA lists no landing pads" in r["scope"] for r in (start, later))
    data[0x453] = 1  # A nonzero action needs a landing pad.
    start, rows = query(data, "explain entry", "handlers entry")
    assert "not traversed" in start["scope"] and "records unresolved" in rows["scope"]

    data = gnu_invoice()
    before, pad, detail, after, same = query(data, "explain entry", "explain 1018", "handlers entry",
                                            "explain entry", "explain 1018")
    assert before == after and pad == same and "exception entry landing pad" in pad["scope"]
    assert "catch type#1 (int)" in text(detail) and "rethrow at +0x1018" in text(detail), detail

    rows, first, second, raw, fragment, refs, outer, done = query(invoice(flags=1),
        "handlers entry", "handlers 100d 2", "next", "asm @1 1", "explain 1018", "xref 10b0",
        "handlers 1018", "handlers 1032")
    assert "__C_specific_handler" in rows["scope"], rows
    assert [item["rva"] for item in rows["lines"]] == [0x1080, 0x1018, 0x1032], rows
    assert "filter for [+0x100d, +0x1018); scope #1 in #2; except +0x1018" in text(rows), rows
    assert "except for [+0x100d, +0x1018); scope #1 in #2; filter +0x1080" in text(rows)
    assert "EXCEPTION_EXECUTE_HANDLER" in text(rows) and first["lines"]+second["lines"] == rows["lines"]
    assert raw["lines"][0]["rva"] == 0x1032 and fragment["lines"][0]["rva"] == 0x1018
    assert [line["rva"] for line in refs["lines"]] == [0x1020], refs
    assert outer["lines"] == rows["lines"][-1:] and not done["lines"], (outer, done)
    normal, fallback, asm, both, origin = query(invoice(flags=1),
        "calls entry", "calls 1020", "function-asm 1020 40", "function-asm entry,1020 40", "origin 1020,rcx")
    assert [item["rva"] for item in normal["lines"]] == [0x100d], normal
    assert [item["rva"] for item in fallback["lines"]] == [0x1020], fallback
    assert asm["lines"][0]["rva"] == 0x1018 and 0x1020 in [r["rva"] for r in asm["lines"]], asm
    entry, handler = (row["answer"]["lines"] for row in both["functions"])
    assert 0x1020 not in [item["rva"] for item in entry] and handler == asm["lines"], both
    assert [item["rva"] for item in origin["lines"][:2]] == [0x101d, 0x1018], origin
    assert "Win64 arg8" not in text(origin), origin

    # Clang emits equal-range nested records, a split outer scope and
    # one-past-return-PC endpoints inside the instruction after each call.
    split = [(0x100d, 0x1013, 0x1050, 0), (0x100d, 0x1013, 0x1080, 0x1032),
             (0x1018, 0x1026, 0x1080, 0x1032)]
    rows, = query(invoice(split))
    assert [r["rva"] for r in rows["lines"]] == [0x1050, 0x1080, 0x1032, 0x1080, 0x1032], rows
    assert "finally for [+0x100d, +0x1013); scope #1 in #2" in text(rows)
    assert "except for [+0x1018, +0x1026); scope #3" in text(rows)
    rows, = query(invoice([FINALLY], flags=2))
    assert text(rows) == "finally for [+0x100d, +0x1018)", rows
    rows, = query(invoice([OUTER], b"__GSHandlerCheck_SEH"))
    assert "__GSHandlerCheck_SEH" in rows["scope"] and len(rows["lines"]) == 1, rows
    private, refs = query(invoice(name=None), "handlers entry", "xref 10b0")
    assert "unverified" in private["scope"] and len(private["lines"]) == 3
    assert not refs["lines"], refs

    # Two owners use the same personality. Only its identity can be cached.
    shared = invoice()
    shared[0x2c8] = 0xc3
    shared[0x2e8:0x2f5] = bytes.fromhex("e8 b3 ff ff ff eb 05 e8 d4 ff ff ff c3")
    struct.pack_into("<I", shared, 0x98+140, 36)
    struct.pack_into("<III", shared, 0x418, 0x10e8, 0x10f5, 0x20d0)
    for jump in (0x10ef, 0x10f0):
        struct.pack_into("<7I", shared, 0x4d0, 9, 0x10d0, 1, 0x10e8, 0x10ef, 1, jump)
        one, two = query(shared, "xref 10b0", "xref 10c8")
        assert [r["rva"] for r in one["lines"]] == [0x1020], one
        assert [r["rva"] for r in two["lines"]] == ([0x10ef] if jump == 0x10ef else []), two

    # A cold handler is valid only when the chain names its exact owner.
    cold = invoice([(0x100d, 0x1018, 1, 0x10f0)])
    cold[0x2f0:0x2f6] = bytes.fromhex("b8 ff ff ff ff c3")
    struct.pack_into("<I", cold, 0x98+140, 36)
    struct.pack_into("<III", cold, 0x418, 0x10f0, 0x10f6, 0x20d0)
    struct.pack_into("<IIII", cold, 0x4d0, 0x21, 0x1000, 0x1041, 0x2040)
    rows, = query(cold)
    assert rows["lines"][0]["rva"] == 0x10f0, rows
    cold[0x4dc] = 0x44

    # No partial results when a later record is malformed.
    bad = [cold, invoice([INNER, INNER]), invoice([OUTER, INNER]), invoice([FINALLY], flags=1),
           invoice([INNER], flags=2), invoice([OUTER], None), invoice(name=b"unrelated")]
    for record in ((0x100e, 0x1032, 1, 0x1032), (0x1012, 0x1032, 1, 0x1032),
                   (0x100d, 0x100d, 1, 0x1032), (0x100d, 0x10ff, 1, 0x1032),
                   (0x100d, 0x1032, 0, 0x1032), (0x100d, 0x1032, 1, 0),
                   (0x100d, 0x1032, 0x1051, 0), (0x100d, 0x1032, 0x2100, 0x1032),
                   (0x100d, 0x1032, 1, 0x1018), (0x100d, 0x1032, 1, 0x1033),
                   (0x100d, 0x1032, 1, 0x1050), (0x100d, 0x1032, 1, 0xffffffff)):
        bad.append(invoice([INNER, record]))
    for position, value in ((0x44c, 0xffffffff), (0x44c, 40), (0x98+240+40+36, 0xc0000040)):
        sample = invoice()
        struct.pack_into("<I", sample, position, value)
        bad.append(sample)
    for index, sample in enumerate(bad):
        rows, = query(sample)
        assert not rows["lines"] and "unresolved" in rows["scope"], (index, rows)

    for version in (3, 4):
        sample = cpp_invoice(version)
        interior = bytearray(sample)
        rows, left, gap, right, end = query(sample, "handlers entry", "handlers 100d", "handlers 1018",
                                            "handlers 1020", "handlers 1026")
        assert "state PCs [+0x100d, +0x1013), [+0x1020, +0x1026)" in text(rows), rows
        assert left["lines"] == rows["lines"] == right["lines"], (left, gap, right)
        assert not gap["lines"] and not end["lines"], (gap, end)
        if version == 4:
            assert "continues +0x102e, +0x103b" in text(rows), rows
            interior[0x49e] = 2*0x19  # Continuation inside MOV.
            sample[0x4d9] = 0xfe  # Last delta extends beyond the current function.
        else:
            struct.pack_into("<I", interior, 0x474, 0x100e)  # Cleanup inside CALL.
            struct.pack_into("<I", sample, 0x4e0, 0x1001)  # Decreasing absolute IP.
        for invalid in (sample, interior):
            rows, = query(invalid)
            assert not rows["lines"] and "unresolved" in rows["scope"], rows

        sample = nested_cpp(version)
        rows, deep, shallow, nested, idle, gap = query(sample, "handlers entry", "handlers 100d",
            "handlers 1013", "handlers 1018", "handlers 1020", "handlers 1026")
        assert "try #1 in try #3 (try state 1..7); clause 1/2" in text(rows), rows
        assert "try #2 in catch of #1 (states 5..7)" in text(rows), rows
        assert "rethrow at +0x1061; enclosing try #3" in text(rows), rows
        assert "unwind state 4 -> 3; next cleanup state 2 at +0x10c0" in text(rows), rows
        assert "unwind state 2 -> 1; next cleanup state 0 at +0x10b0" in text(rows), rows
        assert targets(deep) == [0x1050, 0x1080, 0x10c8, 0x10b0, 0x10c0, 0x10a0], deep
        assert targets(shallow) == [0x10c8, 0x10b0], shallow
        assert targets(nested) == [0x10b8, 0x10c8, 0x10b0, 0x10c0], nested
        assert targets(idle) == targets(deep)[:-1] and not gap["lines"], (idle, gap)

        # Two predecessors reach the same call. Keep the null arguments
        # together only when a single path actually prepared both.
        joined = sample.copy()
        struct.pack_into("<I", joined, 0x410, 0x1072)
        joined[0x259:0x26f] = bytes.fromhex(
            "85 c0 74 05 48 89 d1 eb 06 33 d2 33 c9 eb 00 ff 15 da 10 00 00 c3")
        rows, = query(joined)
        assert "possible rethrow at +0x1068; enclosing try #3" in text(rows), rows
        joined[0x25d:0x260] = bytes.fromhex("33 d2 90")
        joined[0x262:0x264] = bytes.fromhex("90 90")
        rows, = query(joined)
        assert "rethrow" not in text(rows), rows
        joined[0x259:0x272] = bytes.fromhex(
            "85 c0 74 0a 33 d2 33 c9 ff 15 e1 10 00 00 33 d2 33 c9 ff 15 d7 10 00 00 c3")
        rows, = query(joined)
        for site in ("1061", "106b"):
            assert f"rethrow at +0x{site}; enclosing try #3" in text(rows), rows
        sample[0x25e] = 0xc0  # XOR EAX,EAX leaves RDX unknown.
        rows, = query(sample)
        assert "rethrow" not in text(rows) and targets(rows) == [0x1050, 0x1080, 0x10b8, 0x10c8,
                                                               0x10b0, 0x10c0, 0x10a0], rows
        if version == 3:
            struct.pack_into("<I", sample, 0x610, 2)  # State 2 points to itself.
        else:
            sample[0x608] = 8  # Backlink points inside the encoded object offset.
        rows, = query(sample)
        assert not rows["lines"] and "unresolved" in rows["scope"], rows

    # Each separated IP map starts from its own .pdata row. A cold query
    # first must yield the same ranges as one starting at the owner.
    split = split_cpp()
    cold, hot, gap, end, resume, refs = query(split, "handlers 10ea", "handlers 100d",
        "handlers 10e8", "handlers 10ef", "function-asm 10f4 8", "xref 10b0")
    assert cold["lines"] == hot["lines"] and "state PCs [+0x100d, +0x1041), [+0x10ea, +0x10ef)" in text(cold)
    assert not gap["lines"] and not end["lines"], (gap, end)
    assert targets(resume)[:2] == [0x10f4, 0x10f9] and targets(refs) == [0x10f4], (resume, refs)
    # No state changes in the cold epilogue. Its chain still verifies
    # the owner and both image-relative slots belong to the same function.
    two = split.copy()
    two[0x5b0], two[0x499] = 2, 0x28
    struct.pack_into("<I", two, 0x4a2, 0x1032)
    cold, hot, rows = query(two, "function-asm 10f4 4", "function-asm 1032 4", "handlers 10ea")
    assert targets(cold)[0] == 0x10f4 and targets(hot)[0] == 0x1032 and not rows["lines"], (cold, hot, rows)
    foreign, same_handler, relative = two.copy(), split.copy(), split.copy()
    struct.pack_into("<I", foreign, 0x4a2, 0x1080)  # A second, unrelated PC.
    struct.pack_into("<I", same_handler, 0x420, 0x2040)  # Same data, separate owner.
    struct.pack_into("<H", relative, 0x49e, (0xf4 << 2) | 1)
    relative[0x499] = 0x10  # Ambiguous continuation base.
    cases = [foreign, same_handler, relative]
    # Wrong chain, interior segment base, runaway state delta, interior
    # continuation and a valid map that never witnesses the try.
    for pos, val in ((0x5ac, 0x44), (0x5b9, 0xe9), (0x5d1, 0x60), (0x49e, 0xf5), (0x4d2, 0)):
        bad = split.copy()
        bad[pos] = val
        if pos == 0x4d2:
            bad[0x5d2] = 0
        cases.append(bad)
    for i, bad in enumerate(cases):
        rows, refs = query(bad, "handlers entry", "xref 10b0")
        assert ("unverified" in rows["scope"] or "unresolved" in rows["scope"]) and not refs["lines"], (i, rows, refs)

    # Some optimized funclets omit all IP ranges. The sole explicit
    # resume slot still needs an independently verified catch returning 0.
    empty = split.copy()
    empty[0x5b0] = 0
    empty[0x4c0] = 0x19
    struct.pack_into("<II", empty, 0x4c8, 0x10d0, 0x2060)
    struct.pack_into("<BIB", empty, 0x460, 1, 0, 0x70)
    empty[0x259:0x269] = bytes.fromhex("b8 00 00 00 00 48 83 c4 20 5d c3 cc cc cc cc cc")
    rows, resume, refs = query(empty, "handlers entry", "function-asm 10f4 4", "xref 10b0")
    assert "catch returns slot 0; protected PCs unknown" in rows["scope"] and "state PCs" not in text(rows), rows
    point, whole = query(empty, "handlers pc:0x100d", "handlers func:0x100d")
    assert not point["lines"] and "protected PCs unknown" in point["scope"], point
    assert whole["lines"] == rows["lines"], whole
    assert targets(resume)[0] == 0x10f4 and targets(refs) == [0x10f4], (resume, refs)
    # A leaf catch may have an ordinary unwind record with no FuncInfo.
    # Both PUSH and SUB must then match the actual unwind operations.
    leaf = empty.copy()
    leaf[0x4c0] = 1
    rows, refs = query(leaf, "handlers entry", "xref 10b0")
    assert "protected PCs unknown" in rows["scope"] and targets(refs) == [0x10f4], (rows, refs)

    # Two independent clauses each return their own slot zero. They
    # write the same parent-frame result, one from a constant and the
    # other from the exception object. Their two resume thunks converge
    # on a load and a receipt call in a separate chained fragment.
    siblings = leaf.copy()
    struct.pack_into("<I", siblings, 0x98+240+8, 0x120)
    struct.pack_into("<I", siblings, 0x98+140, 48)
    struct.pack_into("<6I", siblings, 0x418, 0x1080, 0x109b, 0x20c0, 0x10e8, 0x1102, 0x21a0)
    siblings[0x5f0:0x5f3] = b".H\0"
    struct.pack_into("<BBIIIBII", siblings, 0x498, 4, 0x1a, 0x21e0, 0x1050, 0x1018, 0x18, 0x1080, 0x1032)
    siblings[0x259:0x269] = bytes.fromhex("c7 45 48 ff ff ff ff 33 c0 48 83 c4 20 5d c3 cc")
    siblings[0x280:0x289] = siblings[0x250:0x259]
    siblings[0x289:0x29b] = bytes.fromhex("48 8b 45 20 8b 48 08 89 4d 48 33 c0 48 83 c4 20 5d c3")
    siblings[0x218:0x21d] = bytes.fromhex("e9 d7 00 00 00")
    siblings[0x232:0x237] = bytes.fromhex("e9 bd 00 00 00")
    siblings[0x2f4:0x302] = bytes.fromhex("8b 5c 24 48 e8 b3 ff ff ff e9 39 ff ff ff")
    rows, first, second, refs = query(siblings, "handlers entry", "function-asm 1018 8",
                                      "function-asm 1032 8", "xref 10b0")
    assert "each catch returns slot 0; protected PCs unknown" in rows["scope"], rows
    for start, route in ((0x1018, first), (0x1032, second)):
        assert targets(route)[0] == start and {0x10f4, 0x10f8, 0x103b} <= set(targets(route)), route
    assert targets(refs) == [0x10f8], refs
    # Neither clause may promote a shared exit with a damaged unwind
    # proof, an unrelated write/read, wrong width, call or foreign hop.
    for pos, val in ((0x4c4, 5), (0x4c5, 0x42), (0x4c7, 0x30), (0x291, 0x4b),
                     (0x292, 0x50), (0x294, 0xc9), (0x2f7, 0x50), (0x2f4, 0x8a), (0x218, 0xe8), (0x5ac, 0x44)):
        bad = siblings.copy()
        bad[pos] = val
        rows, refs = query(bad, "handlers entry", "xref 10b0")
        assert "unverified" in rows["scope"] and not refs["lines"], (pos, rows, refs)

    # Wrong slot, unbalanced restore, overwritten RAX, interrupt, absent
    # catch metadata, ambiguous slots, and an explicitly inactive map.
    for pos, val in ((0x25a, 1), (0x261, 0x28), (0x262, 0x58), (0x263, 0xcc),
                     (0x460, 0), (0x499, 0x28), (0x5b0, 4)):
        bad = empty.copy()
        struct.pack_into("<I", bad, 0x4a2, 0x1032)
        bad[pos] = val
        bad[0x4d2] = bad[0x5d2] = 0
        rows, refs = query(bad, "handlers entry", "xref 10b0")
        assert "unverified" in rows["scope"] and not refs["lines"], (pos, rows, refs)

    # A returning FH3 catch gives the runtime a continuation PC in RAX.
    # The normal entry skips the receipt call at 1020.
    returning = cpp_invoice(3)
    returning[0x4c0] = 0x19
    struct.pack_into("<II", returning, 0x4c8, 0x10d0, 0x2050)
    returning[0x259:0x266] = bytes.fromhex("48 8d 05 c0 ff ff ff 48 83 c4 20 5d c3")
    for version, data in ((3, returning), (4, cpp_invoice(4))):
        wrapped = delegate(data)
        rows, refs = query(wrapped, "handlers entry", "xref 10b0")
        assert f"MSVC FH{version}" in rows["scope"] and "continues" in text(rows), rows
        if version == 3:
            assert targets(refs) == [0x1020], refs
        # A direct IAT call delegates to the same CRT. Check the wrapper's
        # skip target after the extra byte in CALL [RIP+disp32].
        indirect = wrapped.copy()
        indirect[0x345:0x350] = indirect[0x344:0x34f]
        indirect[0x33f:0x345] = bytes.fromhex("ff 15 fb 0f 00 00")
        indirect[0x332] += 1
        indirect[0x41c] += 1
        rows, = query(indirect)
        assert f"MSVC FH{version}" in rows["scope"] and "continues" in text(rows), rows
        # A constant mask of one cannot delegate if only bit two is set.
        wrapped[0x5d0] = 2
        rows, refs = query(wrapped, "handlers entry", "xref 10b0")
        assert "unresolved" in rows["scope"] and not refs["lines"], (rows, refs)
        wrapped[0x5d0] = 3
        # Wrong dispatcher field, value instead of address, empty mask,
        # interior target, or the wrong fourth argument at the final call.
        for pos, byte in ((0x30d, 0x30), (0x321, 0x8b), (0x32a, 0), (0x332, 0x10), (0x335, 0xf1)):
            damaged = wrapped.copy()
            damaged[pos] = byte
            rows, refs = query(damaged, "handlers entry", "xref 10b0")
            assert not refs["lines"], (pos, rows, refs)
            if version == 3:
                assert "continues" not in text(rows), rows
            else:
                assert "unverified" in rows["scope"], rows
    # Identical wrapper and FuncInfo, different per-row gate words.
    shared_gate = delegate(returning)
    shared_gate[0x5a0:0x5b0] = shared_gate[0x4c0:0x4d0]
    struct.pack_into("<I", shared_gate, 0x414, 0x21a0)
    struct.pack_into("<I", shared_gate, 0x5a8, 0x1100)
    for mask in (1, 2):
        shared_gate[0x5b0] = mask
        rows, refs = query(shared_gate, "handlers entry", "xref 10b0")
        assert ("continues +0x1020" in text(rows)) == (mask == 1), rows
        assert targets(refs) == ([0x1020] if mask == 1 else []), refs

    # Two compiler spellings of the phase selection. Both read the
    # exception flags through RBP and the gate through HandlerData.
    for gate in ("8b 45 04 24 66 f6 d8 b8 01 00 00 00 45 1b c9 41 f7 d9 44 03 c8 44 85 4b 04",
                 ("44 8b 5b 04 41 b8 01 00 00 00 44 8b 55 04 41 8b c3 41 23 c0 41 83 e3 02 "
                  "41 80 e2 66 44 0f 44 d8 45 85 db")):
        guarded = delegate(returning, gate)
        guarded[0x5d0] = 2
        rows, refs = query(guarded, "handlers entry", "xref 10b0")
        assert "continues +0x1020" in text(rows) and targets(refs) == [0x1020], (gate, rows, refs)
        guarded[0x5d0] = 0
        for bad in (delegate(returning, gate.replace(" 66 ", " 00 ")), guarded):
            rows, refs = query(bad, "handlers entry", "xref 10b0")
            assert "continues" not in text(rows) and not refs["lines"], (gate, rows, refs)

    rows, refs = query(returning, "handlers entry", "xref 10b0")
    assert "continues +0x1020" in text(rows) and targets(refs) == [0x1020], (rows, refs)
    for pos, value in ((0x25c, 0xc1), (0x25b, 0x0d), (0x4c0, 1), (0x4cc, 0x60)):
        invalid = bytearray(returning)
        invalid[pos] = value  # Interior PC, wrong register, absent or unrelated FuncInfo.
        rows, refs = query(invalid, "handlers entry", "xref 10b0")
        assert "continues" not in text(rows) and targets(rows) == [0x1050] and not refs["lines"], (rows, refs)

    # Two FH3 return PCs share ADD RSP / POP / RET. The first path
    # explicitly jumps over breakpoint padding. A jump *into* that
    # padding must never be treated as a return through the other path.
    shared = returning.copy()
    struct.pack_into("<I", shared, 0x410, 0x1079)
    shared[0x259:0x279] = bytes.fromhex(
        "85 c0 74 0c 48 8d 05 bc ff ff ff eb 0d cc cc cc "
        "48 8d 05 c2 ff ff ff 90 90 90 48 83 c4 20 5d c3")
    rows, refs = query(shared, "handlers entry", "xref 10b0")
    assert "continues +0x1020, +0x1032" in text(rows) and targets(refs) == [0x1020], (rows, refs)
    for pos, valid_pc, calls in ((0x260, "1032", []), (0x26c, "1020", [0x1020])):
        interior = shared.copy()
        interior[pos] += 1
        rows, refs = query(interior, "handlers entry", "xref 10b0")
        assert text(rows).endswith(f"continues +0x{valid_pc}") and targets(refs) == calls, (rows, refs)
    for displacement in (0, 0x13, 0xfe):  # INT3, foreign RET, or a local cycle.
        blocked = shared.copy()
        blocked[0x265], blocked[0x279] = displacement, 0xc3
        rows, refs = query(blocked, "handlers entry", "xref 10b0")
        assert "continues +0x1032" in text(rows) and "continues +0x1020" not in text(rows) and not refs["lines"], (rows, refs)
    shared[0x271:0x273] = bytes.fromhex("31 c0")
    shared[0x265] = 0x0b
    rows, refs = query(shared, "handlers entry", "xref 10b0")
    assert "continues" not in text(rows) and not refs["lines"], (rows, refs)

    # Three FH3 exits share one epilogue. This count is independent of
    # the two continuation slots in an FH4 metadata record.
    triple = returning.copy()
    struct.pack_into("<I", triple, 0x410, 0x1080)
    triple[0x259:0x280] = bytes.fromhex(
        "85 c0 74 0d 78 14 48 8d 05 ba ff ff ff eb 12 cc cc "
        "48 8d 05 c1 ff ff ff eb 07 48 8d 05 9e ff ff ff 48 83 c4 20 5d c3")
    rows, last = query(triple, "handlers entry", "function-asm 1032 8")
    assert "continues +0x1020, +0x1018, +0x1032" in text(rows), rows
    assert "resume after catch" in last["scope"] and targets(last)[0] == 0x1032, last

    # FH4 catch funclets own a separate state space. Their inner catches
    # can be reached through the parent descriptor, but protect different PCs.
    child = cpp_invoice(4)
    child[0x4c0] = 0x19
    struct.pack_into("<II", child, 0x4c8, 0x10d0, 0x2060)
    struct.pack_into("<BIIB", child, 0x460, 0x11, 0x20a8, 0x20b0, 0x70)
    struct.pack_into("<4BI", child, 0x4a8, 2, 0, 0, 2, 0x20b5)
    child[0x4b0:0x4b5] = bytes([4, 0x1a, 2, 12, 0])
    struct.pack_into("<BBI", child, 0x4b5, 2, 0, 0x1080)
    parent, inner = query(child, "handlers 100d", "handlers 105d")
    assert "nested catch +0x1080" in text(parent) and targets(parent) == [0x1050], parent
    assert targets(inner) == [0x1080] and "state PCs [+0x105d, +0x1063)" in text(inner), inner
    # The handler returns directly on the normal path. A nested throw
    # resumes at +105b and reaches a call not visited from either parent.
    resumed = child.copy()
    resumed[0x259:0x25d] = bytes.fromhex("eb 08 90 90")
    struct.pack_into("<BBIB", resumed, 0x4b5, 2, 0x10, 0x1080, 2*0x0b)
    entry, inner, refs = query(resumed, "function-asm 1050 20", "function-asm 105b 8", "xref 10c0")
    assert 0x105d not in targets(entry) and targets(inner)[0] == 0x105b, (entry, inner)
    assert "resume after catch" in inner["scope"] and targets(refs) == [0x105d], (inner, refs)
    for pos, value in ((0x4b2, 4), (0x4bb, 2*0x0e), (0x4b6, 0x20)):
        # Absent protected state, interior PC, or a second, foreign PC.
        bad = resumed.copy()
        bad[pos] = value
        bad[0x4bc] = 2*0x60
        inner, refs = query(bad, "function-asm 105b 8", "xref 10c0")
        assert targets(inner)[0] == 0x1050 and not refs["lines"], (pos, inner, refs)

    # No explicit parent slots. Two LEA instructions feed the same RET,
    # one reachable only from the child catch's own verified continuation.
    combined = resumed.copy()
    combined[0x499] = 0
    combined[0x4b1] = combined[0x4b3] = 2*9
    combined[0x4bb] = 2*0x12
    struct.pack_into("<I", combined, 0x410, 0x106f)
    combined[0x259:0x26f] = bytes.fromhex(
        "48 8d 05 d2 ff ff ff eb 07 48 8d 05 b7 ff ff ff 48 83 c4 20 5d c3")
    rows, outer, inner, refs = query(combined, "handlers entry", "function-asm 1020 8",
                                      "function-asm 1062 8", "xref 10b0")
    assert "continues +0x1032, +0x1020" in text(rows) and "continues +0x1062" in text(rows), rows
    assert targets(outer)[0] == 0x1020 and targets(inner)[0] == 0x1062 and targets(refs) == [0x1020]
    for pos, value in ((0x265, 0xb8), (0x264, 0x0d), (0x4b2, 4), (0x460, 0x10), (0x499, 0x10)):
        # Interior return PC, wrong register, missing child evidence or an
        # explicit parent continuation array (RAX is then an index).
        bad = combined.copy()
        bad[pos] = value
        rows, refs = query(bad, "handlers entry", "xref 10b0")
        resumes = text(rows).partition("continues ")[2].partition(";")[0]
        assert "+0x1020" not in resumes and not refs["lines"], (pos, rows, refs)
        if pos in (0x264, 0x265):
            assert "continues +0x1032" in text(rows), rows
        if pos == 0x499:
            assert "continues +0x102e" in text(rows), rows
    combined[0x269:0x271] = bytes.fromhex("33 c0 48 83 c4 20 5d c3")
    struct.pack_into("<I", combined, 0x410, 0x1071)
    rows, refs = query(combined, "handlers entry", "xref 10b0")
    assert "continues" not in text(rows).partition("nested")[0] and not refs["lines"], (rows, refs)
    child[0x460] = 0x10
    parent, = query(child)
    assert "nested" not in text(parent) and targets(parent) == [0x1050], parent

    gnu = gnu_invoice()
    inner, outer = query(gnu, "handlers 100d", "handlers 1018")
    assert targets(inner) == [0x1018] and "catch type#1 (int)" in text(inner), inner
    assert "rethrow at +0x1018 -> landing pad +0x1020" in text(inner), inner
    assert targets(outer) == [0x1020] and "resumes unwind at +0x1020" in text(outer), outer
    assert "rethrow" not in text(outer), outer
    llvm = bytearray(gnu)
    struct.pack_into("16s20s",llvm,0x690,b"LIBC++ABI.DLL",b"Libunwind.dll")
    inside, outside = query(llvm, "handlers 100d", "handlers 1018")
    assert "rethrow at +0x1018 -> landing pad +0x1020" in text(inside), inside
    assert "resumes unwind at +0x1020" in text(outside), outside
    cold = bytearray(gnu)
    cold[0x218:0x21d] = bytes.fromhex("e9 33 00 00 00")
    cold[0x250:0x25e] = bytes.fromhex("ff 15 f2 10 00 00 cc cc ff 15 62 12 00 00")
    cold[0x4c0] = 0x19
    struct.pack_into("<I", cold, 0x4c8, 0x10d0)
    cold[0x4cc:0x4d4] = bytes.fromhex("ff ff 01 04 00 06 08 00")
    edge, = query(cold, "handlers 100d")
    assert "jumps +0x1050; rethrow at +0x1050 -> landing pad +0x1058" in text(edge), edge
    struct.pack_into("<I", cold, 0x4c8, 0x10b0)
    edge, = query(cold, "handlers 100d")
    assert "jumps +0x1050" in text(edge) and "rethrow" not in text(edge), edge
    gnu[0x740] += 1  # Not the start of the import slot.
    gnu[0x690] = ord("x")  # Same helper name in an unrelated DLL.
    rows, = query(gnu)
    assert "catch type#1;" in text(rows) and "rethrow" not in text(rows), rows

    dispatch = gnu_dispatch()
    hot, cold, shared = query(dispatch, "handlers entry", "handlers 1068", "function-asm 1012 8")
    assert "catch type#1 (int), catch type#2 (double)" in text(hot), hot
    for selector, begin, call in ((1, "1062", "1068"), (2, "1070", "1076")):
        assert (f"selector {selector} -> begin_catch +0x{begin}; if +0x{call} throws -> landing pad +0x1083; "
                "on return end_catch +0x1078 -> +0x1012") in text(hot), hot
    assert "end_catch at +0x1083; resumes unwind at +0x1089" in text(cold), cold
    assert targets(shared)[0] == 0x1000, shared  # A normal JMP does not become another EH root.
    # Computing the result after a protected call does not terminate
    # the catch. An unverified split or an altered SP still does.
    for body, normal in (("8d 58 02 eb 09 90", True), ("f2 0f 2c c0 eb 08", True),
                         ("83 e8 03 eb 09 90", True), ("48 83 c4 20 eb 08", False),
                         ("85 c0 74 04 eb 08", False), ("ff d7 01 d8 eb 08", False)):
        adjusted = dispatch.copy()
        adjusted[0x26a:0x270] = bytes.fromhex(body)
        rows, = query(adjusted)
        first, second = text(rows).split("selector 2")
        assert ("on return end_catch +0x1078 -> +0x1012" in first) == normal, rows
        assert "on return end_catch +0x1078 -> +0x1012" in second, rows
    repeated = dispatch.copy()
    repeated[0x26a:0x270] = bytes.fromhex("ff d7 01 d8 eb 08")
    repeated[0x4d1] = 4  # Both calls in the first LSDA interval.
    rows, = query(repeated)
    assert ("if +0x1068 or +0x106a throws -> landing pad +0x1083; "
            "on return end_catch +0x1078 -> +0x1012") in text(rows), rows

    # TEST ECX,ECX selects a rethrow on the taken side. The callback
    # on the other side and the rethrow share the cold cleanup pad.
    guarded = dispatch.copy()
    struct.pack_into("<I", guarded, 0x410, 0x1097)
    guarded[0x268:0x270] = bytes.fromhex("85 c9 78 24 ff d6 eb 08")
    guarded[0x290:0x297] = bytes.fromhex("ff 15 b2 10 00 00 cc")
    guarded[0x4cf:0x4dc] = bytes.fromhex("0c 1c 02 33 00 26 02 33 00 40 06 33 00")
    rows, = query(guarded)
    first, second = text(rows).split("selector 2")
    assert "js at +0x106a (ecx < 0) taken [rethrow +0x1090 -> landing pad +0x1083]" in first, rows
    assert "if +0x106c throws -> landing pad +0x1083; on return end_catch +0x1078 -> +0x1012" in first, rows
    assert "rethrow" not in second and "end_catch +0x1078 -> +0x1012" in second, rows
    # Inverted decision, with a short jump from the fallthrough to the
    # rethrow. Never infer the throwing arm from address order.
    inverted = guarded.copy()
    inverted[0x268:0x270] = bytes.fromhex("83 fb 25 75 09 eb 21 90")
    inverted[0x4cf:0x4d8] = bytes.fromhex("08 26 02 33 00 40 06 33 00")
    rows, = query(inverted)
    assert "jnz at +0x106b (ebx != 0x25) taken" in text(rows), rows
    branch = text(rows).split("jnz at +0x106b")[-1].partition("selector 2")[0]
    assert "end_catch +0x1078 -> +0x1012" in branch.partition("fallthrough")[0], rows
    assert "rethrow +0x1090 -> landing pad +0x1083" in branch.partition("fallthrough")[2], rows
    # Two protected operations may instead rejoin one end_catch.
    merged = guarded.copy()
    merged[0x290:0x297] = bytes.fromhex("f7 d9 ff d7 eb e2 cc")
    merged[0x4d8:0x4dc] = bytes.fromhex("42 02 33 00")
    rows, = query(merged)
    first = text(rows).partition("selector 2")[0]
    assert "if +0x1092 throws" in first and "if +0x106c throws" in first, rows
    assert "shared end_catch +0x1078 -> +0x1012" in first, rows
    # Unsupported flag dependency, loop, interior target, wrong helper,
    # clipped throw site, interrupt, or a resume inside another instruction.
    for pos, val in ((0x26a, 0x72), (0x26b, 0xfc), (0x26b, 0x25), (0x292, 0xba),
                     (0x4d9, 5), (0x290, 0xcc), (0x27f, guarded[0x27f]+1)):
        bad = guarded.copy()
        bad[pos] = val
        rows, = query(bad)
        first = text(rows).split("selector 1")[-1].partition("selector 2")[0]
        assert "begin_catch +0x1062" in first and "fallthrough" not in first and "end_catch" not in first, (pos, rows)
    # A negative value rethrows. Otherwise CMP selects one of two
    # callbacks that converge on the same end_catch. Validate every leaf.
    tree = guarded.copy()
    tree[0x20e] = 0xae
    struct.pack_into("<I", tree, 0x410, 0x10a8)
    tree[0x268:0x270] = bytes.fromhex("85 c9 79 2c eb 22 90 90")
    tree[0x297:0x2a8] = bytes.fromhex("90 83 f9 14 7f 07 ff d6 eb d7 90 90 90 ff d7 eb d0")
    tree[0x4cf:0x4e0] = bytes.fromhex("10 26 02 33 00 40 06 33 00 4d 02 33 00 54 02 33 00")
    rows, = query(tree)
    first = text(rows).partition("selector 1")[2].partition("selector 2")[0]
    assert "jns at +0x106a (ecx >= 0) taken [jnle at +0x109b (ecx > 0x14)" in first, rows
    assert "if +0x10a4 throws" in first and "if +0x109d throws" in first, rows
    assert "shared end_catch +0x1078 -> +0x1012" in first and "rethrow +0x1090" in first, rows
    for pos, val in ((0x29c, 0xfb), (0x29c, 8), (0x2a4, 0xcc), (0x4dd, 1)):
        bad = tree.copy()
        bad[pos] = val
        rows, = query(bad)
        first = text(rows).partition("selector 1")[2].partition("selector 2")[0]
        assert "begin_catch +0x1062" in first and "taken" not in first and "end_catch" not in first, (pos, rows)

    # Two nested catches release their state before an enclosing
    # handler runs. The cold fragment has its own empty, valid LSDA.
    linked = dispatch.copy()
    linked[0x218:0x220] = bytes.fromhex("e9 33 00 00 00 90 90 90")
    linked[0x455:0x459] = bytes.fromhex("00 01 01 00")  # cleanup followed by catch int
    linked[0x4cc:0x4d0] = bytes.fromhex("ff ff 01 00")
    step = bytes.fromhex("48 89 44 24 28 ff 15 05 11 00 00 48 8b 44 24 28")
    linked[0x250:0x270] = step * 2
    struct.pack_into("<i", linked, 0x267, 0x2160-0x106b)
    linked[0x270:0x284] = bytes.fromhex("48 89 c1 ff 15 df 10 00 00 ff 15 e1 10 00 00 e9 8e ff ff ff")
    rows, = query(linked)
    assert ("selector 1 -> end_catch +0x1055 -> end_catch +0x1065 -> begin_catch +0x1073; "
            "end_catch +0x1079 -> +0x1012") in text(rows), rows
    for pos, val in ((0x25f, 0x30), (0x254, 0x18), (0x257, 0x0d), (0x25b, 0x40),
                     (0x25d, 0x4c), (0x455, 1), (0x272, 0xc2)):
        bad = linked.copy()
        bad[pos] = val
        rows, = query(bad)
        assert "begin_catch +0x1073" not in text(rows), (pos, rows)

    # MinGW -O2 can invoke destructors before selecting the catch.
    # Both the exception and the selector cross an unknown callback.
    # Dispatch depends on the original values remaining in their slots.
    saved = linked.copy()
    saved[0x455:0x459] = dispatch[0x455:0x459]
    saved[0x250:0x290] = b"\x90"*64
    saved[0x250:0x271] = bytes.fromhex(
        "48 89 54 24 28 89 e9 48 89 44 24 20 ff d7 48 8b 54 24 28 "
        "4c 8b 44 24 20 48 83 fa 01 74 0c 4c 89 c1")
    saved[0x277:0x27d] = bytes.fromhex("eb 0a 90 4c 89 c1")
    for ip, slot in ((0x1071, 0x2158), (0x107d, 0x2158), (0x1083, 0x2160)):
        struct.pack_into("<BBi", saved, ip-0xe00, 0xff, 0x15, slot-ip-6)
    struct.pack_into("<Bi", saved, 0x289, 0xe9, 0x1012-0x108e)
    rows, normal = query(saved, "handlers entry", "function-asm 1012 8")
    assert ("if +0x105c returns preserving [rsp+0x20] and [rsp+0x28] "
            "[selector 1 -> begin_catch +0x107d; end_catch +0x1083 -> +0x1012; "
            "selector 2 -> begin_catch +0x1071; end_catch +0x1083 -> +0x1012]") in text(rows), rows
    assert targets(normal)[0] == 0x1000 and targets(rows) == [0x1018], rows
    # Off-frame, overlapping, home-area, misaligned or partial stores,
    # unknown stack base, swapped loads, wrong frame size or stale RDX.
    for pos, val in ((0x254, 0x30), (0x25b, 0x28), (0x25b, 0x18), (0x25b, 0x24),
                     (0x257, 0x40), (0x25a, 0x25), (0x262, 0x20), (0x267, 0x28),
                     (0x209, 0x28), (0x260, 0x4c), (0x25d, 0xd0), (0x4c8, 0xb0)):
        bad = saved.copy()
        bad[pos] = val
        rows, = query(bad)
        assert "returns preserving" not in text(rows) and "selector " not in text(rows), (pos, rows)
    bad = saved.copy()
    bad[0x279] = 0x66  # A prefix makes the first branch enter an instruction interior.
    rows, = query(bad)
    assert "selector 1" not in text(rows) and "selector 2 -> begin_catch +0x1071" in text(rows), rows

    # Two callbacks, with the object in a nonvolatile register and
    # the selector compared in its original slot. Only a typed handler
    # with an explicit cleanup has an unmatched-selector unwind route.
    pair = linked.copy()
    pair[0x218:0x220] = bytes.fromhex("48 89 c3 e9 30 00 00 00")
    pair[0x250:0x290] = b"\x90"*64
    pair[0x250:0x26e] = bytes.fromhex(
        "48 89 54 24 28 b9 0b 00 00 00 ff d7 b9 0a 00 00 00 ff d6 "
        "48 89 d9 48 83 7c 24 28 01 75 14")
    pair[0x274:0x276] = bytes.fromhex("8b 18")
    for ip, slot in ((0x106e, 0x2158), (0x1076, 0x2160), (0x1082, 0x22c0)):
        struct.pack_into("<BBi", pair, ip-0xe00, 0xff, 0x15, slot-ip-6)
    struct.pack_into("<Bi", pair, 0x27d, 0xe9, 0x1012-0x1082)
    rows, = query(pair)
    assert ("if +0x105a and +0x1061 return preserving rbx and [rsp+0x28] "
            "[selector 1 -> begin_catch +0x106e; end_catch +0x1076 -> +0x1012; "
            "cleanup path -> resume unwind +0x1082]") in text(rows), rows
    # Volatile save, partial copy, call via the exception register,
    # overwrite between calls, changed SP, or a different selector slot.
    for pos, val in ((0x21a, 0xc1), (0x218, 0x40), (0x25b, 0xd3),
                     (0x25c, 0xbb), (0x25c, 0xbc), (0x26a, 0x20)):
        bad = pair.copy()
        bad[pos] = val
        rows, = query(bad)
        assert "return preserving" not in text(rows) and "selector " not in text(rows), (pos, rows)
    catch_all = pair.copy()
    struct.pack_into("<I", catch_all, 0x460, 0)
    catch_all[0x250:0x255] = b"\x90"*5
    catch_all[0x266:0x26e] = bytes.fromhex("bb ff ff ff ff 90 90 90")  # EBX killed after copy to RCX.
    rows, = query(catch_all)
    assert "return preserving rbx [selector 1 -> begin_catch +0x106e" in text(rows), rows
    assert "cleanup path" not in text(rows), rows
    catch_all[0x266] = 0xb9
    rows, = query(catch_all)
    assert "return preserving" not in text(rows), rows
    pair[0x454] = 0
    rows, = query(pair)
    assert "return preserving rbx and [rsp+0x28] [cleanup path -> resume unwind +0x1082]" in text(rows), rows

    pure = linked.copy()
    pure[0x454] = 0
    struct.pack_into("<i", pure, 0x275, 0x22c0-0x1079)
    rows, = query(pure)
    assert "end_catch at +0x1055; next end_catch at +0x1065; resumes unwind at +0x1073" in text(rows), rows
    pure[0x260:0x265] = bytes.fromhex("74 0e 90 90 90")
    rows, = query(pure)
    assert "next end_catch" not in text(rows), rows

    # An explicit cleanup with no matching type unwinds instead. A
    # catch-all leaves no unmatched selector to which this could apply.
    mixed = linked.copy()
    mixed[0x250:0x270] = bytes.fromhex(
        "48 83 fa 01 74 1a 48 89 44 24 28 ff 15 ff 10 00 00 "
        "48 8b 4c 24 28 ff 15 54 12 00 00 90 90 90 90")
    rows, = query(mixed)
    assert "selector 1 -> begin_catch +0x1073" in text(rows), rows
    assert "cleanup path -> end_catch +0x105b -> resume unwind +0x1066" in text(rows), rows
    struct.pack_into("<I", mixed, 0x460, 0)
    rows, = query(mixed)
    assert "cleanup path" not in text(rows), rows
    for pos, value in ((0x21a, 0xc2), (0x252, 0xfb), (0x4c8, 0xb0), (0x690, ord("x"))):
        # Lost selector, different compare, unrelated cold frame or wrong CRT.
        bad = dispatch.copy()
        bad[pos] = value
        rows, = query(bad)
        assert "selector " not in text(rows), (pos, rows)
    for pos, delta in ((0x27f, 1), (0x27a, 8)):  # Interior resume or unrelated end helper.
        bad = dispatch.copy()
        bad[pos] += delta
        rows, = query(bad)
        assert "begin_catch +0x1062" in text(rows) and " -> +0x1012" not in text(rows), rows
    compact = dispatch.copy()
    compact[0x250:0x254] = bytes.fromhex("48 ff ca 90")  # DEC RDX defines ZF, but preserves CF.
    rows, = query(compact)
    assert "selector 1 -> begin_catch +0x1062" in text(rows) and "selector 2" not in text(rows), rows
    compact[0x254] = 0x72
    rows, = query(compact)
    assert "selector " not in text(rows), rows
    release = dispatch.copy()
    struct.pack_into("22s", release, 0x782, b"__cxa_free_exception")
    rows, = query(release, "handlers 1068")
    assert "free_exception at +0x1083; resumes unwind at +0x1089" in text(rows), rows
    dispatch[0x4d1] = 1  # An LSDA range covering only the first byte of CALL.
    rows, = query(dispatch)
    assert "if +0x1068 throws" not in text(rows) and "if +0x1076 throws" in text(rows), rows


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        os.environ['DFA_CACHE'] = str(Path(tmp) / 'cache')
        check(Path(sys.argv[1]).resolve(), Path(tmp))
    print("[PASS] Win64 SEH scopes and C++ state ranges")
