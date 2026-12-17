"""Static x86-64 ELF queries. The generated billing routines are never run."""
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile
import zipfile

from header_fixtures import minimal_elf
from test_search_ranges import sparse


def image(base=0x400000):
    data = bytearray(0x900)
    data[:16] = b"\x7fELF" + bytes([2, 1, 1]) + bytes(9)
    struct.pack_into("<HHIQQQIHHHHHH", data, 16, 2 if base else 3, 62, 1, base + 0x1000,
                     64, 0x700, 0, 64, 56, 3, 64, 6, 5)
    for i, (flags, offset, rva, size) in enumerate(((4, 0, 0, 0x200), (5, 0x200, 0x1000, 0x80),
                                                  (4, 0x300, 0x2000, 0x40))):
        struct.pack_into("<IIQQQQQQ", data, 64 + 56*i, 1, flags, offset, base + rva, base + rva,
                         size, size + 0x10, 0x100)
    # Invoice calls add_tax and obtains the currency label. A separate
    # function, refund, is reachable only through the static symbol table.
    data[0x200:0x20d] = bytes.fromhex("e8 1b000000 48 8d 35 f40f0000 c3")
    data[0x220:0x224] = bytes.fromhex("8d 47 07 c3")
    data[0x230:0x236] = bytes.fromhex("e8 ebffffff c3")
    data[0x240:0x24c] = bytes.fromhex("85 ff 7e 04 8d 47 ff c3 31 c0 c3 90")
    data[0x300:0x304] = b"USD\0"
    strings = (b"\0.text\0.rodata\0.symtab\0.dynsym\0.strtab\0invoice\0add_tax\0"
               b"refund\0currency\0discount\0")
    data[0x600:0x600+len(strings)] = strings
    for i, (name, kind, flags, rva, offset, size, link, stride) in enumerate((
            (b".text", 1, 6, base + 0x1000, 0x200, 0x4b, 0, 0),
            (b".rodata", 1, 2, base + 0x2000, 0x300, 4, 0, 0),
            (b".symtab", 2, 0, 0, 0x400, 6*24, 5, 24),
            (b".dynsym", 11, 0, 0, 0x500, 3*24, 5, 24),
            (b".strtab", 3, 0, 0, 0x600, len(strings), 0, 0)), 1):
        struct.pack_into("<IIQQQQIIQQ", data, 0x700 + 64*i, strings.index(name), kind, flags, rva,
                         offset, size, link, 1 if stride else 0, 1, stride)
    for i, (name, rva, size) in enumerate(((b"invoice", 0x1000, 13), (b"add_tax", 0x1020, 4),
                                          (b"refund", 0x1030, 6), (b"currency", 0x2000, 4),
                                          (b"discount", 0x1040, 11)), 1):
        data_object = rva == 0x2000
        struct.pack_into("<IBBHQQ", data, 0x400 + 24*i, strings.index(name),
                         0x11 if data_object else 0x12, 0, 2 if data_object else 1, base + rva, size)
    data[0x500:0x548] = data[0x400:0x448]
    return data


def framed():
    # No section table, no entry, only a GNU unwind index covering refund.
    data = image(0)
    struct.pack_into("<Q", data, 24, 0)
    struct.pack_into("<Q", data, 40, 0)
    struct.pack_into("<HHHH", data, 56, 4, 0, 0, 0)
    struct.pack_into("<IIQQQQQQ", data, 64 + 3*56, 0x6474e550, 4, 0x300, 0x2000, 0x2000, 20, 20, 4)
    struct.pack_into("<IiIii", data, 0x300, 0x3b031b01, 16, 1, 0x1030-0x2000, 40)
    struct.pack_into("<II12s", data, 0x314, 16, 0, bytes.fromhex("01 7a 52 00 01 78 10 01 1b"))
    struct.pack_into("<IIiiI", data, 0x328, 16, 24, 0x1030-0x2030, 6, 0)
    return data


def check_large_index(path, query):
    from array import array

    # Exceed the materialization budget. Only the requested refund FDE
    # has a usable offset. The adjacent RET belongs to a different routine.
    count = (1 << 20) + 1
    size = 12 + count*8
    data = image(0)
    struct.pack_into("<H", data, 56, 4)
    struct.pack_into("<I", data, 0x700+3*64+4, 0)  # hide static symbols
    desc = (4, 0x1000, 0x2000, 0x2000)
    struct.pack_into("<IIQQQQQQ", data, 64+2*56, 1, *desc, size+40, size+40, 4)
    struct.pack_into("<IIQQQQQQ", data, 64+3*56, 0x6474e550, *desc, size, size, 4)
    keys = array("i", (0, 0))*count
    keys[::2] = array("i", range(0x1030-0x2000, 0x1030-0x2000+count*4, 4))
    keys[1] = size+20
    keys[2] += 2
    if sys.byteorder != "little":
        keys.byteswap()
    with path.open("wb") as out:
        out.write(data)
        out.seek(0x1000)
        out.write(struct.pack("<IiI", 0x3b031b01, size-4, count))
        keys.tofile(out)
        out.write(struct.pack("<II12s", 16, 0, bytes.fromhex("01 7a 52 00 01 78 10 01 1b")))
        out.write(struct.pack("<IIiiI", 16, 24, 0x1030-(0x2000+size+28), 5, 0))

    def extent():
        answer = query("--function-asm=1030")
        assert "metadata budget" in answer["scope"], answer
        assert "inferred extent" not in answer["scope"], answer
        return [row["rva"] for row in answer["lines"]]

    def put(at, value):
        with path.open("r+b") as out:
            out.seek(at)
            out.write(struct.pack("<I", value))

    assert extent() == [0x1030]
    assert query("--function-asm=1032")["lines"][0]["rva"] == 0x1030
    put(0x700+3*64+4, 2)  # the static symbol says six bytes
    assert extent() == [0x1030, 0x1035]
    put(0x700+3*64+4, 0)
    put(0x1000+size-8, 0)  # remote out-of-order key
    assert extent() == [0x1030, 0x1035]


def cleanup_frame():
    # The five-byte cleanup ends in a CALL. The RET following it is
    # outside the indexed range, even with all symbol tables removed.
    data = framed()
    struct.pack_into("<QQ", data, 64+2*56+32, 0x60, 0x60)
    struct.pack_into("<i", data, 0x310, 0x2034-0x2000)
    cie = bytes.fromhex("01 7a 50 4c 52 00 01 78 10 07 9b")
    cie += struct.pack("<i", 0x2058-0x2027) + bytes.fromhex("1b 1b 0c 07 08 90 01 00 00")
    struct.pack_into("<II24s", data, 0x314, 28, 0, cie)
    struct.pack_into("<IIiiBi3x", data, 0x334, 20, 36, 0x1030-0x203c, 5, 4, 0x2050-0x2045)
    data[0x350:0x354] = bytes.fromhex("ff ff 01 00")
    return data


def check_cleanup(path, query):
    data = cleanup_frame()
    path.write_bytes(data)
    assert query("--xref=1020")["lines"] == [{"rva": 0x1030, "text": "call"}]
    body = query("--function-asm=1032")
    assert [row["rva"] for row in body["lines"]] == [0x1030], body
    # The CIE/FDE lengths, encodings, two references and the indexed
    # start are independent checks. No guessed boundary on disagreement.
    for offset, fmt, value in ((0x314, "I", 20), (0x325, "B", 6), (0x326, "B", 0x1b),
                               (0x327, "i", 0x2059-0x2027), (0x32b, "B", 0), (0x32c, "B", 0),
                               (0x334, "I", 16), (0x33c, "i", 0x1031-0x203c), (0x340, "i", -1),
                               (0x344, "B", 0), (0x345, "i", 0), (0x345, "i", -0x3000)):
        bad = bytearray(data)
        struct.pack_into("<"+fmt, bad, offset, value)
        path.write_bytes(bad)
        assert not query("--xref=1020")["lines"], (offset, value)


def check_cleanup_widths(path, query):
    def recognized(data):
        path.write_bytes(data)
        return bool(query("--xref=1020")["lines"])

    # Non-PIE executables use a direct fixed VA for the personality.
    # In the large code model the LSDA may be wider than the PC.
    for absolute, width, pc in ((True, 4, 4), (True, 8, 4), (True, 8, 8),
                                (False, 8, 4), (False, 8, 8)):
        data = framed()
        base = 0x400000 if absolute else 0
        if absolute:
            struct.pack_into("<H", data, 16, 2)
            for i in range(4):
                at = 64+56*i+16
                va = base+struct.unpack_from("<Q", data, at)[0]
                struct.pack_into("<QQ", data, at, va, va)
        struct.pack_into("<QQ", data, 64+2*56+32, 0x90, 0x90)
        ref = (3 if width == 4 else 0) if absolute else 0x1c
        cie = bytes.fromhex("01 7a 50 4c 52 00 01 78 10")
        cie += bytes([width+3, ref if absolute else ref | 0x80])
        cie += (base+0x1020 if absolute else 0x2088-0x2027).to_bytes(width, "little")
        cie += bytes([ref, 0x1b if pc == 4 else 0x1c])+bytes.fromhex("0c 07 08 90 01 00 00")
        data[0x314:0x31c+len(cie)] = struct.pack("<II", 4+len(cie), 0)+cie
        pos = 0x31c+len(cie)
        va = 0x2000+pos-0x300
        struct.pack_into("<i", data, 0x310, va-0x2000)
        fde = (0x1030-va-8).to_bytes(pc, "little", signed=True)+(5).to_bytes(pc, "little")
        addr = base+0x2080 if absolute else 0x2080-va-9-2*pc
        fde += bytes([width])+addr.to_bytes(width, "little")+bytes(3)
        data[pos:pos+8+len(fde)] = struct.pack("<II", 4+len(fde), pos+4-0x314)+fde
        data[0x380:0x384] = bytes.fromhex("ff ff 01 00")
        assert recognized(data), (absolute, width, pc)
        bad = bytearray(data)
        bad[pos+8+2*pc] = 1
        assert not recognized(bad)
        if absolute:
            bad = bytearray(data)
            struct.pack_into("<H", bad, 16, 3)
            assert not recognized(bad)
            data[0x327:0x327+width] = (base+0x2080).to_bytes(width, "little")
        else:
            struct.pack_into("<q", data, 0x327, (1 << 63)-1)
        assert not recognized(data)


def unindexed():
    # Only .text, .eh_frame and the section-name table remain.
    data = framed()
    struct.pack_into("<Q", data, 40, 0x700)
    struct.pack_into("<HHHH", data, 56, 3, 64, 6, 5)
    for i in (3, 4):
        struct.pack_into("<I", data, 0x700+64*i+4, 0)
    data[0x660:0x66a] = b".eh_frame\0"
    struct.pack_into("<Q", data, 0x700+5*64+32, 0x6a)
    struct.pack_into("<IIQQQQIIQQ", data, 0x780, 0x60, 1, 2, 0x2014, 0x314, 44, 0, 0, 4, 0)
    return data


def check_unindexed(path, query):
    data = unindexed()
    path.write_bytes(data)
    assert query("--xref=1020")["lines"] == [{"rva": 0x1030, "text": "call"}]
    assert [x["rva"] for x in query("--function-asm=1032")["lines"]] == [0x1030, 0x1035]
    # Verify the complete chain, the CIE back-reference, executable section
    # ownership and the section's actual file mapping. A defective header
    # cannot be ignored even if a readable .eh_frame remains.
    for at, fmt, value in ((0x33c, "I", 12), (0x32c, "I", 20), (0x328, "I", 0xffffffff),
                           (0x324, "B", 0), (0x334, "i", 0x20), (0x788, "Q", 3),
                           (0x798, "Q", 0x318), (0x748, "Q", 2), (0x784, "I", 8)):
        bad = bytearray(data)
        struct.pack_into("<"+fmt, bad, at, value)
        path.write_bytes(bad)
        assert not query("--xref=1020")["lines"], (hex(at), value)
    for kind in ("plt", "duplicate", "bad_index"):
        bad = bytearray(data)
        if kind == "plt":
            bad[0x601:0x607] = b".plt\0\0"
        elif kind == "duplicate":
            bad[0x7c0:0x800] = bad[0x780:0x7c0]
        else:
            struct.pack_into("<H", bad, 56, 4)
            bad[0x300] ^= 1
        path.write_bytes(bad)
        assert not query("--xref=1020")["lines"], kind


def linked():
    data = image(0)
    struct.pack_into("<H", data, 56, 4)
    struct.pack_into("<H", data, 60, 7)
    struct.pack_into("<IIQQQQQQ", data, 64 + 3*56, 1, 6, 0x400, 0x3000, 0x3000, 0x300, 0x300, 0x100)
    struct.pack_into("<QQ", data, 0x700 + 4*64 + 8, 2, 0x3100)
    struct.pack_into("<QQ", data, 0x700 + 5*64 + 8, 2, 0x3200)
    struct.pack_into("<IIQQQQIIQQ", data, 0x700 + 6*64, 0, 4, 2, 0x30a0, 0x4a0, 24, 4, 0, 8, 24)
    struct.pack_into("<QQQ", data, 0x4a0, 0x30e0, (2 << 32) | 7, 0)
    # One call through a PLT stub and one directly through the same GOT slot.
    struct.pack_into("<i", data, 0x201, 0x1050-0x1005)
    data[0x250:0x25b] = bytes.fromhex("f3 0f 1e fa f2 ff 25") + struct.pack("<i", 0x30e0-0x105b)
    data[0x230:0x237] = b"\xff\x15" + struct.pack("<i", 0x30e0-0x1036) + b"\xc3"
    struct.pack_into("<Q", data, 0x458, 7)
    return data


def sectionless(gnu):
    data = linked()
    struct.pack_into("<Q", data, 40, 0)
    struct.pack_into("<HHHH", data, 56, 5, 0, 0, 0)
    tags = ((5, 0x3200), (10, 0x70), (6, 0x3100), (11, 24), (0x6ffffef5 if gnu else 4, 0x3270),
            (23, 0x30a0), (2, 24), (20, 7), (0, 0))
    size = len(tags)*16
    struct.pack_into("<IIQQQQQQ", data, 64+4*56, 2, 6, 0x550, 0x3150, 0x3150, size, size, 8)
    for i, pair in enumerate(tags):
        struct.pack_into("<QQ", data, 0x550+16*i, *pair)
    if gnu:
        struct.pack_into("<IIIIQIII", data, 0x670, 1, 1, 1, 6, 0xffffffffffffffff, 1, 0x1234, 0x5679)
    else:
        struct.pack_into("<6I", data, 0x670, 1, 3, 1, 0, 2, 0)
    return data


def lazy_plt(ibt):
    # One unwind range covers both the resolver and the first import.
    data = sectionless(False)
    fde = framed()
    struct.pack_into("<H", data, 56, 6)
    data[64+5*56:64+6*56] = fde[64+3*56:64+4*56]
    data[0x300:0x340] = fde[0x300:0x340]
    struct.pack_into("<i", data, 0x30c, 0x1040-0x2000)
    struct.pack_into("<ii", data, 0x330, 0x1040-0x2030, 32)
    struct.pack_into("<QQ", data, 64+4*56+32, 160, 160)
    struct.pack_into("<QQQQ", data, 0x5d0, 3, 0x30c8, 0, 0)
    struct.pack_into("<Q", data, 0x4e0, 0x1050 if ibt else 0x1056)
    resolver = b"\xff\x35" + struct.pack("<i", 0x30d0-0x1046)
    resolver += (b"\xf2" if ibt else b"")+b"\xff\x25"+struct.pack("<i", 0x30d8-0x104c-int(ibt))
    data[0x240:0x250] = resolver+(bytes.fromhex("0f 1f 00") if ibt else bytes.fromhex("0f 1f 40 00"))
    if ibt:
        data[0x250:0x260] = bytes.fromhex("f3 0f 1e fa 68 00000000 f2 e9 e1ffffff 90")
    else:
        jmp = b"\xff\x25" + struct.pack("<i", 0x30e0-0x1056)
        data[0x250:0x260] = jmp+bytes.fromhex("68 00000000 e9 e0ffffff")
    return data


def check_lazy_plt(path, query):
    for ibt in (False, True):
        data = lazy_plt(ibt)
        path.write_bytes(data)
        stub = query("--function-asm=1050")["lines"]
        assert stub[0]["rva"] == 0x1050 and all(0x1050 <= x["rva"] < 0x1060 for x in stub), stub
        if not ibt:
            assert "got:add_tax" in stub[0]["text"], stub
        # Neither the bytes alone nor a relocation alone invalidates an
        # indexed function. Each link in the lazy binding must agree.
        for pos in (0x4a8, 0x4e0, 0x242, 0x248+int(ibt), 0x257-int(ibt)*2, 0x25b-int(ibt), 0x5d8):
            bad = bytearray(data)
            bad[pos] ^= 1
            path.write_bytes(bad)
            assert query("--function-asm=1050")["lines"][0]["rva"] == 0x1040, (ibt, hex(pos))
        struct.pack_into("<I", data, 0x334, 22)
        path.write_bytes(data)
        assert query("--function-asm=1050")["lines"][0]["rva"] == 0x1040


def check_origin(exe, root):
    path = root / "order.elf"
    data = image()

    def origins(*addresses):
        path.write_bytes(data)
        commands = "".join(f"origin {address}\n" for address in addresses)
        output = subprocess.check_output([exe, path, "--session"], input=commands.encode(),
                                         env=dict(os.environ, DFA_CACHE=str(root / "cache")), timeout=30)
        assert b"Win64" not in output
        return [json.loads(row) for row in output.splitlines()]

    # The process entry is not an ordinary call. Integer and vector register
    # positions are independent and stack addresses have no fixed ordinal.
    entry, tax, call = origins("entry,rdi", "1023,eax", "1035,eax")
    assert "arg1" not in str(entry)
    assert "entry rdi (SysV integer arg1)" in str(tax) and "SysV return register" in str(call)
    regs = ("rdi", "rsi", "rdx", "rcx", "r8", "r9")
    rows = origins(*(f"1040,{reg}" for reg in regs), "1040,xmm7.f64", "1040,xmm8.f64")
    for index, row in enumerate(rows[:6], 1):
        assert f"SysV integer arg{index}" in str(row), row
    assert "SysV vector arg8" in str(rows[6]) and "arg9" not in str(rows[7])
    data[0x240:0x246] = bytes.fromhex("48 8b 44 24 08 c3")
    stack, = origins("1045,rax")
    assert "entry [rsp+0x8]" in str(stack) and "arg" not in str(stack)

    # An unknown call may replace RSI, RDI and even XMM6. RBX survives by
    # convention only, and that assumption must be visible in the scope.
    data[0x240:0x246] = bytes.fromhex("48 89 fb ff d0 c3")
    rsi, rdi, xmm, rbx = origins("1045,rsi", "1045,rdi", "1045,xmm6.f64", "1045,rbx")
    assert all("volatile register" in row["scope"] for row in (rsi, rdi))
    assert "callee result unresolved" in xmm["scope"] and "callee-save" not in str(xmm)
    assert "assumes SysV callee-save" in rbx["scope"] and "entry rdi" in str(rbx)


def scalar_elf(bits=32, middle="90", compare=None):
    # File-only invoice threshold: header, code, constants and RW bindings
    # in four page-separated loads. All addresses are relative to base 0.
    data = image(0)
    data.extend(bytes(0x3200-len(data)))
    struct.pack_into("<Q", data, 24, 0)
    struct.pack_into("<H", data, 56, 5)
    for i, (flags, at, size) in enumerate(((4, 0, 0x900), (5, 0x1000, 0x80),
                                            (4, 0x2000, 0x100), (6, 0x3000, 0x200))):
        struct.pack_into("<IIQQQQQQ", data, 64+56*i, 1, flags, at, at, at, size, size, 0x1000)
    for i, src, n in ((1, 0x200, 0x80), (2, 0x300, 4)):
        at = i*0x1000
        data[at:at+n] = data[src:src+n]
        struct.pack_into("<Q", data, 0x700+64*i+24, at)
    tags = [(3, 0x3100), (7, 0x2040), (8, 24), (9, 24), (20, 7), (23, 0x2058), (2, 24),
            (4, 0x2080), (5, 0x600), (6, 0x500), (10, 0x80), (11, 24), (0, 0)]
    for i, pair in enumerate(tags):
        struct.pack_into("<QQ", data, 0x3000+16*i, *pair)
    struct.pack_into("<IIQQQQQQ", data, 64+56*4, 2, 6, 0x3000, 0x3000, 0x3000,
                     16*len(tags), 16*len(tags), 8)
    struct.pack_into("<QQQ", data, 0x2040, 0x3140, 8, 0x2000)
    struct.pack_into("<QQQ", data, 0x2058, 0x3118, (2 << 32) | 7, 0)
    struct.pack_into("<6I", data, 0x2080, 1, 3, 1, 0, 2, 0)
    struct.pack_into("<Q", data, 0x3100, 0x3000)
    struct.pack_into("<f" if bits == 32 else "<d", data, 0x2010, 0.125 if bits == 32 else -1.75)
    load = "f3 0f 10 0d" if bits == 32 else "f2 0f 10 2d"
    test = "0f 2f c8" if bits == 32 else "66 0f 2f e8"
    code = bytes.fromhex(" ".join((load, "08 10 00 00", middle, compare or test, "72 02 89 02 c3")))
    assert len(code) <= 32
    data[0x1000:0x1000+len(code)] = code
    for table in (0x400, 0x500):
        struct.pack_into("<Q", data, table+24+16, len(code))
    return data


def check_scalar_elf(exe, path, env, query):
    def answer(data):
        path.write_bytes(data)
        return query("--explain=1000")

    def session(commands, mode="--session"):
        out = subprocess.check_output([exe, path, mode], input=("\n".join(commands)+"\n").encode(),
                                      timeout=30, env=env)
        pages = list(map(json.loads, out.splitlines()))
        assert len(pages) == len(commands) and all("lines" in p for p in pages), pages
        return pages

    data = scalar_elf()
    page = answer(data)
    load = "xmm1={f32[image+0x2010]}"
    suffix = " /* file 0.125 */"
    assert load in str(page) and "xmm1.f32 >= xmm0.f32" in str(page), page
    assert load+suffix in str(page), page
    old_shape = json.loads(json.dumps(page).replace(suffix, ""))
    for early, late in (("decompile", "explain"), ("explain", "decompile")):
        a, b, one, raw, again = session([early+" 1000", late+" 1000", "explain 1000 1",
                                         "asm @1 1", "explain 1000"])
        full, brief = (a, b) if early == "decompile" else (b, a)
        assert "/* file" not in str(full) and brief == again == page
        assert one["limited"] and one["next_skip"] == 1 and one["lines"][0]["text"] == load+suffix, one
        assert raw["lines"][0]["rva"] == 0x1000 and raw["lines"][0]["text"].startswith("movss "), raw
    assert "/* file" not in str(session(["explain 1000"], "--session-compact"))

    # Independent intervening lanes, then the destination's old low64
    # is a real arithmetic input, not the later result being compared.
    other = answer(scalar_elf(64, "66 0f 28 d1 66 0f 54 d1 f2 0f 58 e8"))
    assert "xmm5={f64[image+0x2010]} /* file -1.75 */" in str(other), other
    assert "xmm5.f64+=xmm0.f64" in str(other), other
    # Replaced/copied lane, branch, call, width mismatch, or no scalar use.
    for middle in ("0f 28 c8", "f3 0f 10 c8", "0f 28 d1", "eb 00", "e8 13 00 00 00"):
        probe = answer(scalar_elf(middle=middle))
        assert "/* file" not in str(probe), (middle, probe)
    for compare in ("66 0f 2f c8", "66 0f 7e c8 85 c0"):
        probe = answer(scalar_elf(compare=compare))
        assert "/* file" not in str(probe), (compare, probe)
    # A dynamic base and a thread-relative load have no file address proof.
    for code in ("f3 0f 10 88 10 20 00 00", "64 f3 0f 10 0d 07 10 00 00"):
        moved = bytearray(data)
        moved[0x1000:0x1000+len(bytes.fromhex(code))] = bytes.fromhex(code)
        assert "/* file" not in str(answer(moved)), code
    # All fail closed with the original address, condition and page intact.
    for offset, fmt, value in (
            (0x2010, "I", 0x80000000), (0x2010, "I", 1), (0x2010, "I", 0x7f800000),
            (0x2010, "I", 0x7fc12345), (0x2040, "Q", 0x2010), (0x2040, "Q", 0x200d),
            (0x2058, "Q", 0x2010), (0x2048, "Q", 37), (0x2060, "Q", 36),
            (0x3070, "Q", 36), (0x3070, "Q", 22), (0x3070, "Q", 7),
            (0x3028, "Q", 65544), (0x3018, "Q", (1 << 64)-8), (0x3058, "Q", 0x2040),
            (0x3018, "Q", 0x20f8), (64+56*2+32, "Q", 0x12),
            (0x3008, "Q", 0x2010), (64+56*4+8, "Q", 0x3008), (64+56*2+4, "I", 6)):
        bad = bytearray(data)
        struct.pack_into("<"+fmt, bad, offset, value)
        observed = answer(bad)
        assert observed == old_shape, (offset, value, observed)
        if offset in (0x2048, 0x3028):  # unknown relocation / oversized table
            for early, late in (("decompile", "explain"), ("explain", "decompile")):
                a, b, again = session([early+" 1000", late+" 1000", "explain 1000"])
                full, brief = (a, b) if early == "decompile" else (b, a)
                assert "/* file" not in str(full) and brief == again == old_shape


def check_scalar_compare_elf(exe, path, env, query):
    def make(*, assign=True, wide=True, quiet=False, two_reads=False):
        # Relative addresses and synthetic markup are local to the test.
        # The ordinary numerical guard is never executed.
        data = scalar_elf(64 if wide else 32)
        typ = "<d" if wide else "<f"
        struct.pack_into(typ, data, 0x2010, 0.5)
        struct.pack_into(typ, data, 0x2018, 256.0)
        lower = bytes.fromhex("66 0f 2f c8" if wide else "0f 2f c8")
        threshold = bytes.fromhex("f2 0f 10 0d" if wide else "f3 0f 10 0d")
        compare = (b"\x66" if wide else b"") + bytes((15, 46 if quiet else 47, 5))
        code = bytearray()
        jumps = []

        def read(op, at):
            disp = at - (0x1000 + len(code) + len(op) + 4)
            code.extend(op + struct.pack("<i", disp))

        def branch(opcode):
            jumps.append(len(code) + 1)
            code.extend(bytes((opcode, 0)))

        if not two_reads:
            read(threshold, 0x2010)
        code.extend(bytes.fromhex("31 c0" if assign else "83 c8 ff"))
        if two_reads:
            read(compare, 0x2010)
            branch(0x72)
        else:
            code.extend(lower)
            branch(0x77)
        upper = 0x1000 + len(code)
        read(compare, 0x2018)
        if assign:
            code.extend(bytes.fromhex("0f 96 c0"))
        else:
            branch(0x77)
            code.extend(bytes.fromhex("89 0f 31 c0"))
        for j in jumps:
            code[j] = len(code) - j - 1
        code.append(0xc3)
        assert len(code) <= 32
        data[0x1000:0x1000+len(code)] = code
        for table in (0x400, 0x500):
            struct.pack_into("<Q", data, table+24+16, len(code))
        return data, upper

    suffix = " /* file 256 */"
    for assign, quiet in ((True, False), (False, True)):
        data, upper = make(assign=assign, quiet=quiet)
        path.write_bytes(data)
        ordinary = query("--explain=1000")
        body = "\n".join(row["text"] for row in ordinary["lines"]).splitlines()
        notes = [s for s in body if suffix in s]
        assert len(notes) == 1, ordinary
        annotated = notes[0]
        upper_term = "xmm0.f64 > f64[image+0x2018]"
        assert not ordinary["limited"] and "/* file 0.5 */" in str(ordinary), ordinary
        assert str(ordinary).count(suffix) == 1 and upper_term in annotated, ordinary
        if assign:
            assert annotated.strip() == "al=(!("+upper_term+"))"+suffix, ordinary
        else:
            lower_term = "xmm1.f64 > xmm0.f64"
            preamble = ["xmm1={f64[image+0x2010]} /* file 0.5 */", "eax|=-1"]
            # Both forms execute the upper read only if the lower comparison
            # did not reject. An unordered comparison is not an ordered <=.
            guarded = preamble + ["if (!("+lower_term+") && !("+upper_term+")) {"+suffix,
                                  " [rdi]=ecx", " eax=0", "}", "ret"]
            early = preamble + ["if ("+lower_term+" || "+upper_term+") ret"+suffix,
                                "[rdi]=ecx", "eax=0", "ret"]
            assert body == guarded or body == early, ordinary
        raw = query("--function-asm=1000")
        cmp, = [row for row in raw["lines"] if row["rva"] == upper]
        assert cmp["text"].startswith("ucomisd " if quiet else "comisd ") and "/* file" not in str(raw), raw
        one = query("--explain=1000", "--native-limit=1", f"--native-skip={body.index(annotated)}")
        assert one["lines"][0]["text"].strip() == annotated.strip(), one
        if assign:
            assert one["lines"][0]["rva"] == upper, one
        assert "/* file" not in str(query("--decompile=1000"))
        out = subprocess.check_output([exe, path, "--session-compact", "--gpu=off"],
                                      input=b"explain 1000\n", timeout=30, env=env)
        assert b"/* file" not in out and b"0x2018" in out, out

        # Exceptional payload and relocated bytes are rejected by the
        # same loader proof, without replacing the actual read operand.
        for at, val in ((0x2018, 0x7ff8000000000001), (0x2040, 0x2018)):
            unmapped = bytearray(data)
            struct.pack_into("<Q", unmapped, at, val)
            path.write_bytes(unmapped)
            escaped = query("--explain=1000")
            assert upper_term in str(escaped) and suffix not in str(escaped), escaped
            if at == 0x2018:
                assert "/* file 0.5 */" in str(escaped), escaped

    for data, term in ((make(wide=False)[0], "f32[image+0x2018]"),
                       (make(assign=False, two_reads=True)[0], "f64[image+0x2018]")):
        path.write_bytes(data)
        ordinary = query("--explain=1000")
        assert term in str(ordinary) and suffix not in str(ordinary), ordinary


    # The f32 case retains the single real unordered-capable CMP + Jcc,
    # not a folded SETcc/multiple read, before two independent writes.
    data = scalar_elf(32)
    code = bytes.fromhex("0f 2f 05 11100000 73 07 89 0f 89 4f 04 31 c0 c3")
    data[0x1000:0x1000+len(code)] = code
    for table in (0x400, 0x500):
        struct.pack_into("<Q", data, table+24+16, len(code))
    struct.pack_into("<f", data, 0x2018, 32767.0)
    path.write_bytes(data)
    predicate = "if (!(xmm0.f32 >= f32[image+0x2018])) {"
    plain = query("--explain=1000")
    assert not plain["limited"] and predicate+" /* file 32767 */" in str(plain), plain
    raw = query("--function-asm=1000")
    assert raw["lines"][0]["rva"] == 0x1000 and raw["lines"][0]["text"].startswith("comiss "), raw
    assert raw["lines"][1]["rva"] == 0x1007 and "/* file" not in str(raw), raw
    assert "/* file" not in str(query("--decompile=1000"))
    compact = subprocess.check_output([exe, path, "--session-compact", "--gpu=off"],
                                      input=b"explain 1000\n", timeout=30, env=env)
    assert b"/* file" not in compact and b"0x2018" in compact, compact
    for off, fmt, value in ((0x2018, "I", 0x7fc00001), (0x2040, "Q", 0x2018),
                            (64+56*2+4, "I", 6)):
        variant = bytearray(data)
        struct.pack_into("<"+fmt, variant, off, value)
        path.write_bytes(variant)
        seen = query("--explain=1000")
        assert predicate in str(seen) and "/* file" not in str(seen), seen


def check_file_bits_elf(exe, path, env, query):
    def make(bits, consume="sign", *, relocated=False):
        data = scalar_elf(bits)
        mask = 1 << (bits-1)
        struct.pack_into("<I" if bits == 32 else "<Q", data, 0x2010, mask)
        # Same physical read in each variant. Its use is what changes.
        code = bytes.fromhex("f3 0f 10 0d 08 10 00 00" if bits == 32 else
                             "f3 0f 7e 0d 08 10 00 00")
        scalar = bytes.fromhex("f3" if bits == 32 else "f2")
        code += scalar + bytes.fromhex("0f 10 1f")   # lhs low element
        code += scalar + bytes.fromhex("0f 10 16")   # rhs low element
        if consume == "jump":
            code += bytes.fromhex("eb 00")
        if consume == "upper_source":
            code += bytes.fromhex("0f 12 c1")       # xmm0.lo64 = xmm1.hi64, not the mask
        else:
            code += bytes.fromhex("0f 28 c1" if bits == 32 else "66 0f 28 c1")
        if consume == "overwrite":
            code += scalar + bytes.fromhex("0f 10 c2") # different low bits, old upper lanes not evidence
        if consume == "partial_overwrite":
            code += bytes.fromhex("f3 0f 10 c2")       # overwrite only low32 of an m64 source
        code += bytes.fromhex("0f 57 c0" if consume == "zero" else "0f 55 c3")
        if consume == "sign":
            code += bytes.fromhex("0f 54 ca 0f 56 c1")
        code += b"\xc3"
        assert len(code) <= 32
        data[0x1000:0x1000+len(code)] = code
        for table in (0x400, 0x500):
            struct.pack_into("<Q", data, table+24+16, len(code))
        if relocated:
            struct.pack_into("<Q", data, 0x2040, 0x2010)
        return data

    for bits in (32, 64):
        suffix = f" /* file bits 0x{1 << (bits-1):x} */"
        path.write_bytes(make(bits))
        ordinary = query("--explain=1000")
        body = "\n".join(row["text"] for row in ordinary["lines"]).splitlines()
        load = "xmm1={f32[image+0x2010]}" if bits == 32 else "xmm1={mem64[image+0x2010],0}"
        assert not ordinary["limited"] and body.count(load+suffix) == 1, ordinary
        assert [s for s in body if "file " in s] == [load+suffix], ordinary
        assert "xmm0=~xmm0&xmm3" in body and "xmm1&=xmm2" in body and "xmm0|=xmm1" in body, ordinary
        raw = query("--function-asm=1000")
        assert raw["lines"][0]["rva"] == 0x1000 and "file bits" not in str(raw), raw
        assert raw["lines"][0]["text"].startswith("movss " if bits == 32 else "movq "), raw
        input_commands = b"explain 1000 1\nasm @1 1\nexplain 1000\n"
        fresh = subprocess.check_output([exe, path, "--session", "--gpu=off"],
                                        input=input_commands, timeout=30, env=env)
        first, asm, warm = map(json.loads, fresh.splitlines())
        assert first["lines"] == [{"rva": 0x1000, "text": load+suffix}], first
        assert asm["lines"][0]["rva"] == 0x1000 and warm == ordinary, (asm, warm)
        compact = subprocess.check_output([exe, path, "--session-compact", "--gpu=off"],
                                          input=b"explain 1000\n", timeout=30, env=env)
        assert b"file bits" not in compact and b"0x2010" in compact, compact
        assert "file bits" not in str(query("--decompile=1000"))

        negatives = ("overwrite", "upper_source", "zero", "jump")
        if bits == 64:
            negatives += ("partial_overwrite",)
        for consume in negatives:
            path.write_bytes(make(bits, consume))
            probe = query("--explain=1000")
            assert "0x2010" in str(probe) and "file bits" not in str(probe), (consume, probe)
        path.write_bytes(make(bits, relocated=True))
        blocked = query("--explain=1000")
        assert blocked["lines"][0]["text"] == ordinary["lines"][0]["text"].replace(suffix, ""), blocked
        assert {k: v for k, v in blocked.items() if k != "lines"} == {
            k: v for k, v in ordinary.items() if k != "lines"}, blocked


def check_stored_file_bits_elf(exe, path, env, query):
    m64 = "f3 0f 7e 0d 08 10 00 00"  # +1000 MOVQ m64, not a read128
    m32 = "66 0f 6e 0d 08 10 00 00"  # +1000 MOVD m32, no inferred float type
    store = "0f 11 0f"               # +1008 MOVUPS m128

    def image_with_store(load, sink, width, mode=None):
        data = scalar_elf(width)
        at = 0x20fc if mode == "truncated" else 0x2010
        pattern = 0x89abcdef if width == 32 else 0x0123456789abcdef
        struct.pack_into("<I" if width == 32 else "<Q", data, at, pattern)
        code = bytes.fromhex(load+" "+sink+" c7 47 20 07 00 00 00 c3")
        if mode == "truncated":
            code = code[:4] + struct.pack("<i", at-0x1008) + code[8:]
        data[0x1000:0x1020] = code.ljust(32, b"\x90")
        for table in (0x400, 0x500):
            struct.pack_into("<Q", data, table+40, len(code))
        if mode == "relocated":
            struct.pack_into("<Q", data, 0x2040, at)
        if mode == "writable":
            struct.pack_into("<I", data, 64+56*2+4, 6)
        return data

    raw64 = "xmm1={mem64[image+0x2010],0}"
    ends = ["mem32[rdi+32]=7", "ret"]
    positives = (
        (m64, store, 64, raw64, ["[rdi]=xmm1"]),
        (m64, "0f 28 d9 0f 11 1f", 64, raw64, ["xmm3=xmm1", "[rdi]=xmm3"]),
        (m32, store, 32, "xmm1={mem32[image+0x2010]}", ["[rdi]=xmm1"]),
        ("f3 0f 10 0d 08 10 00 00", "f3 0f 11 0f", 32,
         "xmm1={f32[image+0x2010]}", ["[rdi]=xmm1.f32"]),
        ("f2 0f 10 0d 08 10 00 00", "f2 0f 11 0f", 64,
         "xmm1={f64[image+0x2010]}", ["[rdi]=xmm1.f64"]),
    )
    for load, sink, width, read, writes in positives:
        path.write_bytes(image_with_store(load, sink, width))
        suffix = " /* file bits 0x"+("89abcdef" if width == 32 else "123456789abcdef")+" */"
        ordinary = query("--explain=1000", "--gpu=off")
        assert not ordinary["limited"] and ordinary["lines"] == [
            {"rva": 0x1000, "text": "\n".join([read+suffix, *writes, *ends])}], ordinary
        raw = query("--function-asm=1000", "--gpu=off")
        assert raw["lines"][0]["rva"] == 0x1000 and raw["lines"][1]["rva"] == 0x1008, raw
        assert "/* file" not in str(raw), raw
        assert "/* file" not in str(query("--decompile=1000", "--gpu=off"))
        out = subprocess.check_output([exe, path, "--session-compact", "--gpu=off"],
                                      input=b"explain 1000\n", timeout=30, env=env)
        assert b"/* file" not in out and read.encode() in out, out

    path.write_bytes(image_with_store(m64, store, 64))
    commands = b"explain 1000 1\nasm @1 1\nexplain 1000\n"
    out = subprocess.check_output([exe, path, "--session", "--gpu=off"],
                                  input=commands, timeout=30, env=env)
    first, asm, warm = map(json.loads, out.splitlines())
    assert first["lines"] == [{"rva": 0x1000, "text": raw64+" /* file bits 0x123456789abcdef */"}], first
    assert asm["lines"][0]["rva"] == 0x1000 and "movq" in asm["lines"][0]["text"], asm
    assert warm == query("--explain=1000", "--gpu=off"), warm

    for sink in (
        "f3 0f 10 ca 0f 11 0f 31 c0 89 47 12 89 47 16",   # replace low 32 before a full write
        "f3 0f 11 0f",                                     # consume only 32 of the 64 bits
        "0f 17 0f",                                       # consume only high 64, not the file input
        "66 0f 70 c9 1b 0f 11 0f",                        # shuffle to different lane positions
        "e8 13 00 00 00 0f 11 0f",                        # crosses a call
        "85 f6 74 01 90 0f 11 0f",                        # not within one block
    ):
        path.write_bytes(image_with_store(m64, sink, 64))
        ordinary = query("--explain=1000", "--gpu=off")
        assert "0x2010" in str(ordinary) and "/* file" not in str(ordinary), (sink, ordinary)

    for mode in ("relocated", "writable", "truncated", "addr32", "segment"):
        load = {"addr32": "67 f3 0f 7e 0d 07 10 00 00",
                "segment": "64 f3 0f 7e 0d 07 10 00 00"}.get(mode, m64)
        path.write_bytes(image_with_store(load, store, 64, mode))
        ordinary = query("--explain=1000", "--gpu=off")
        address = "0x20fc" if mode == "truncated" else "0x2010"
        assert address in str(ordinary) and "/* file" not in str(ordinary), (mode, ordinary)

def check_scalar_arithmetic_elf(exe, path, env, query):
    def make(bits, form="scalar", rejected=None):
        data = scalar_elf(bits)
        prefix = "f3" if bits == 32 else "f2"
        inst = {
            "scalar": prefix+" 0f 5c 05 03 10 00 00",
            "vex": "c5 fb 5c 05 03 10 00 00",
            "packed": "66 0f 5c 05 03 10 00 00",
            "indexed": "f2 0f 5c 04 87",
        }[form]
        # The early return bypasses the arithmetic. Keep the exact access
        # in its guarded body, rather than promoting it above the branch.
        code = bytes.fromhex("85 ff 75 01 c3 "+inst+" c3")
        data[0x1000:0x1020] = code.ljust(32, b"\x90")
        for table in (0x400, 0x500):
            struct.pack_into("<Q", data, table+40, len(code))
        if rejected == "nan":
            struct.pack_into("<Q", data, 0x2010, 0x7ff8000000000001)
        if rejected == "relocated":
            struct.pack_into("<Q", data, 0x2040, 0x2010)
        if rejected == "writable":
            # The constant remains mapped and readable, but is writable.
            struct.pack_into("<I", data, 64+56*2+4, 6)
        if rejected == "segment_end":
            # Only the first four bytes are in the mapped read-only load.
            struct.pack_into("<i", data, 0x1009, 0x20fc-0x100d)
            struct.pack_into("<d", data, 0x20fc, -1.75)
        return data

    for bits, val in ((32, "0.125"), (64, "-1.75")):
        path.write_bytes(make(bits))
        term = f"xmm0.f{bits}-=f{bits}[image+0x2010]"
        suffix = " /* file "+val+" */"
        ordinary = query("--explain=1000", "--gpu=off")
        assert ordinary["lines"] == [{"rva": 0x1000, "text":
                                      "if (edi) {\n "+term+suffix+"\n ret\n}\nret"}], ordinary
        assert not ordinary["limited"], ordinary
        exact = query("--explain=1000", "--native-limit=1", "--native-skip=1", "--gpu=off")
        assert exact["lines"][0]["rva"] == 0x1005 and exact["lines"][0]["text"].strip() == term+suffix, exact
        raw = query("--function-asm=1000", "--gpu=off")
        raw_read, = [x for x in raw["lines"] if x["rva"] == 0x1005]
        assert raw_read["text"] == ("subss" if bits == 32 else "subsd")+" xmm0, [0x0000000000002010]", raw
        assert "/* file" not in str(raw) and "/* file" not in str(query("--decompile=1000", "--gpu=off"))
        compact = subprocess.check_output([exe, path, "--session-compact", "--gpu=off"],
                                          input=b"explain 1000\n", timeout=30, env=env)
        assert b"/* file" not in compact and term.encode() in compact, compact

    term = "xmm0.f64-=f64[image+0x2010]"
    for rejected in ("nan", "relocated", "writable", "segment_end"):
        path.write_bytes(make(64, rejected=rejected))
        ordinary = query("--explain=1000", "--gpu=off")
        operand = term.replace("0x2010", "0x20fc") if rejected == "segment_end" else term
        assert ordinary["lines"] == [{"rva": 0x1000, "text":
                                      "if (edi) {\n "+operand+"\n ret\n}\nret"}], (rejected, ordinary)
    for form, operand in (("packed", "subpd xmm0, [0x2010]"),
                          ("vex", "vsubsd xmm0, xmm0, qword ptr [0x2010]"),
                          ("indexed", "xmm0.f64-=f64[rdi+rax*4]")):
        path.write_bytes(make(64, form))
        ordinary = query("--explain=1000", "--gpu=off")
        assert operand in ordinary["lines"][0]["text"] and "/* file" not in str(ordinary), (form, ordinary)


def check(exe, root):
    path = root / "invoice.elf"
    env = dict(os.environ, DFA_CACHE=str(root / "cache"))

    def query(*args, source=path, error=False):
        result = subprocess.run([exe, source, *args, "--json", "--json-errors"], env=env,
                                capture_output=True, timeout=30)
        if error:
            assert result.returncode == 3, result
            return json.loads(result.stderr)["error"]["message"]
        assert not result.returncode, result
        return json.loads(result.stdout)

    check_scalar_elf(exe, path, env, query)
    check_scalar_compare_elf(exe, path, env, query)
    check_file_bits_elf(exe, path, env, query)
    check_stored_file_bits_elf(exe, path, env, query)
    check_scalar_arithmetic_elf(exe, path, env, query)
    for base in (0x400000, 0, 0x7ff700000000):
        path.write_bytes(image(base))
        assert query("--header")["entry_va"] == base + 0x1000
        entry = query("--asm=entry")
        assert entry == query("--asm=invoice") == query("--asm=off:200")
        assert [line["rva"] for line in entry["lines"]] == [0x1000, 0x1005, 0x100c], entry
        assert "add_tax" in entry["lines"][0]["text"]
        tax = query("--asm=add_tax")
        assert tax == query(f"--asm=va:{base+0x1020:x}") == query("--asm=off:220") == query("--asm=rva:1020")
        assert tax["lines"][-1] == {"rva": 0x1023, "text": "ret"}
        assert query("--function-asm=1022")["lines"] == tax["lines"]
        assert query("--linear-asm=sym:add_tax")["lines"] == tax["lines"]
        assert query("--linear-asm=.text", "--native-limit=2")["next_address"] == "0x100c..0x104b"
        assert query("--calls=invoice")["lines"] == [{"rva": 0x1000, "text": "add_tax"}]
        assert "Win64" not in str(query("--explain=invoice"))
        answer = query("--decompile=add_tax")
        assert "arg1 + 7" in answer["lines"][0]["text"] and "SysV" in answer["scope"], answer
        refs = query("--xref=add_tax")
        assert [row["rva"] for row in refs["lines"]] == [0x1000, 0x1030], refs
        assert refs["coverage"] == "partial" and ".pdata" not in refs["scope"], refs
        assert query("--xref=add_tax", "--native-skip=1")["lines"] == refs["lines"][1:]
        assert query("--xref=currency")["lines"] == [{"rva": 0x1005, "text": "address"}]
        assert query("--bytes=currency", "--native-limit=4")["bytes"] == "55 53 44 00"
        assert query("--guards=1044")["lines"][0]["rva"] == 0x1042
        assert "test edi" in str(query("--branch=1042")["lines"])

    commands = b"search-in .rodata USD\nxref @1\nfunction-asm @1 1\nnext\n"
    output = subprocess.check_output([exe, path, "--session"], env=env, input=commands, timeout=30)
    hits, refs, first, rest = map(json.loads, output.splitlines())
    assert hits["hits"][0]["at"] == "str:0x300" and refs["lines"][0]["rva"] == 0x1005
    assert first["lines"][0]["rva"] == 0x1000 and rest["lines"][0]["rva"] == 0x1005
    assert "non-executable" in query("--asm=currency", error=True)
    assert "unmapped" in query("--asm=off:280", error=True)
    assert "no file-backed" in query("--asm=1080", error=True)
    assert "PE" in query("--handlers=invoice", error=True)

    archive = root / "invoices.zip"
    for method in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED):
        with zipfile.ZipFile(archive, "w", compression=method) as out:
            out.writestr("invoice", image())
        answer = query("--zip-member=0", "--calls=refund", source=archive)
        assert "ZIP member 0" in answer["scope"] and answer["lines"][0]["text"] == "add_tax", answer

    # Executable bytes remain accessible without any section table.
    path.write_bytes(minimal_elf())
    assert query("--asm=entry")["lines"] == [{"rva": 0x80, "text": "ret"}]
    assert query() == query("--explain=entry")
    # A nonzero entry VA may be the very first byte of the lowest PT_LOAD.
    data = image()
    struct.pack_into("<I", data, 64, 0)
    path.write_bytes(data)
    assert query("--asm=entry")["lines"][0]["rva"] == 0
    assert [r["rva"] for r in query("--xref=add_tax")["lines"]] == [0, 0x30]

    data = image(0)
    struct.pack_into("<Q", data, 24, 0)
    struct.pack_into("<I", data, 0x700 + 3*64 + 4, 0)  # retain only dynamic symbols
    path.write_bytes(data)
    assert "no entry" in query("--asm=entry", error=True)
    assert query("--calls=invoice")["lines"][0]["text"] == "add_tax"
    assert "unmapped" in query("--asm=refund", error=True)

    data = framed()
    path.write_bytes(data)
    assert query("--xref=1020")["lines"] == [{"rva": 0x1030, "text": "call"}]
    assert query("--function-asm=1032")["lines"][0]["rva"] == 0x1030
    assert not query("--linear-asm=1030", "--native-limit=2")["limited"]
    data[0x330] ^= 1  # FDE and index disagree about the same start address.
    path.write_bytes(data)
    assert not query("--xref=1020")["lines"]
    check_cleanup(path, query)
    check_cleanup_widths(path, query)
    check_unindexed(path, query)
    check_lazy_plt(path, query)
    check_large_index(path, query)

    data = linked()
    path.write_bytes(data)
    assert query("--calls=invoice")["lines"][0]["text"] == "+0x1050 -> got:add_tax"
    assert "got:add_tax" in query("--asm=invoice")["lines"][0]["text"]
    assert query("--xref=got:add_tax")["lines"] == [
        {"rva": 0x1030, "text": "call got:add_tax"}, {"rva": 0x1054, "text": "jmp got:add_tax"}]
    assert not query("--xref=add_tax")["lines"]  # the loader chooses the bound implementation
    struct.pack_into("<I", data, 0x4ac, 10)
    path.write_bytes(data)
    assert query("--calls=invoice")["lines"][0]["text"] == "+0x1050"
    assert "invalid" in query("--xref=got:add_tax", error=True)

    for gnu in (False, True):
        data = sectionless(gnu)
        path.write_bytes(data)
        assert query("--calls=invoice")["lines"][0]["text"] == "+0x1050 -> got:add_tax"
        assert query("--asm=add_tax")["lines"][0]["rva"] == 0x1020
        # The independent refund function had only a static symbol.
        assert query("--xref=got:add_tax")["lines"] == [{"rva": 0x1054, "text": "jmp got:add_tax"}]
        # Neither an unterminated GNU chain nor a missing SysV chain count
        # provides an upper bound for indexing names in a mapped segment.
        struct.pack_into("<I", data, 0x690 if gnu else 0x674, 0)
        path.write_bytes(data)
        assert "unmapped" in query("--asm=invoice", error=True)
        assert query("--asm=entry")["lines"][0]["rva"] == 0x1000

    data = image()
    data[0x448:0x44c] = data[0x430:0x434]  # one spelling, two function addresses
    path.write_bytes(data)
    assert "unmapped" in query("--asm=add_tax", error=True)
    assert query("--calls=invoice")["lines"][0]["text"] == "+0x1020"
    expected = "ambiguous ELF symbol (rva:1020, rva:1030)"
    assert query("--function-asm=sym:add_tax", error=True) == expected
    assert query("--explain=export:add_tax", error=True) == expected
    assert "unmapped" in query("--asm=sym:add", error=True)  # no prefix matches
    # A failed explicit lookup keeps both the paging cursor and @N anchors.
    commands = (b"function-asm entry 1\nfunction-asm sym:add_tax 1\nnext\n"
                b"explain sym:add_tax[1]\nasm @1 1\n"
                b"function-asm rva:1020,sym:add_tax,rva:1030 1\n")
    for mode in ("--session", "--session-compact"):
        replies = subprocess.check_output([exe, path, mode], env=env, input=commands, timeout=30)
        first, error, following, selector, anchor, batch = map(json.loads, replies.splitlines())
        assert first["lines"][0]["rva"] == 0x1000
        assert error["error"] == selector["error"] == expected
        assert following["lines"][0]["rva"] == anchor["lines"][0]["rva"] == 0x1005
        left, middle, right = [item["answer"] for item in batch["functions"]]
        assert middle["error"] == expected
        assert [item["lines"][0]["rva"] for item in (left, right)] == [0x1020, 0x1030]

    # A data symbol and a zero-sized function without unwind evidence do
    # not count towards the three-entry display limit or its ellipsis.
    data[0x460:0x464] = data[0x478:0x47c] = data[0x430:0x434]
    struct.pack_into("<Q", data, 0x488, 0)
    path.write_bytes(data)
    assert query("--function-asm=sym:add_tax", error=True) == expected
    struct.pack_into("<Q", data, 0x488, 11)
    path.write_bytes(data)
    assert query("--fields=sym:add_tax", error=True) == "ambiguous ELF symbol (rva:1020, rva:1030, rva:1040)"
    data[0x418:0x41c] = data[0x430:0x434]
    path.write_bytes(data)
    assert query("--xref=sym:add_tax", error=True) == "ambiguous ELF symbol (rva:1000, rva:1020, rva:1030, ...)"

    # Skip an excessive optional section index, but retain mapped code.
    data = image()
    struct.pack_into("<H", data, 60, 0)
    struct.pack_into("<Q", data, 0x700 + 32, (1 << 18) + 1)
    path.write_bytes(data)
    answer = query("--asm=entry", "--native-limit=1")
    assert answer["lines"][0]["rva"] == 0x1000 and "metadata budget" in answer["scope"], answer
    for offset, fmt, value in ((4, "B", 1), (5, "B", 2), (16, "H", 1), (18, "H", 183),
                               (32, "Q", (1 << 64)-16), (64+56+8, "Q", 0x10000),
                               (64+56+40, "Q", 1), (64+56+16, "Q", 0x400000),
                               (64+56+16, "Q", 0x100401000)):
        data = image()
        struct.pack_into("<" + fmt, data, offset, value)
        path.write_bytes(data)
        assert "ELF" in query("--asm=entry", error=True)
        assert query("--bytes=off:0..4")["bytes"] == "7f 45 4c 46"

    # A tiny working set with a 64-bit physical offset and a small RVA.
    if sys.maxsize > 2**32:
        with path.open("wb") as out:
            if os.name == "nt" and not sparse(out):
                return
            data = image()
            distant = (1 << 32) + 0x200
            struct.pack_into("<Q", data, 64 + 56 + 8, distant)
            struct.pack_into("<Q", data, 0x700 + 64 + 24, distant)
            out.write(data)
            out.seek(distant)
            out.write(data[0x200:0x280])
        assert query("--asm=add_tax") == query("--asm=off:100000220")
        assert query("--calls=entry")["lines"][0]["text"] == "add_tax"
        assert "unmapped" in query("--asm=off:220", error=True)


def fallback_scalar_elf(bits, deny=None):
    data = scalar_elf(bits)
    prefix = bytes.fromhex("f3" if bits == 32 else "f2")
    code = bytearray(bytes.fromhex("f3 0f 1e fa"))
    def read(op, addr):
        code.extend(prefix + bytes.fromhex(op))
        code.extend(struct.pack("<i", addr - (0x1000 + len(code) + 4)))
    read("0f 10 1d", 0x2010)
    for op in ("0f 59 c3", "0f 58 c1", "0f 59 c3", "0f 58 c2"):
        code.extend(prefix + bytes.fromhex(op))
    read("0f 59 05", 0x2020)
    code.append(0xc3)
    data[0x1000:0x1040] = code.ljust(0x40, b"\x90")
    for table in (0x400, 0x500):
        struct.pack_into("<Q", data, table+40, len(code))
        struct.pack_into("<Q", data, table+56, 0x1040)
    struct.pack_into("<Q", data, 0x400+3*24+8, 0x1048)
    struct.pack_into("<f" if bits == 32 else "<d", data, 0x2020, 4.5)
    if deny == "nan":
        struct.pack_into("<I" if bits == 32 else "<Q", data, 0x2020,
                         0x7fc00001 if bits == 32 else 0x7ff8000000000001)
    elif deny == "writable":
        struct.pack_into("<I", data, 64+56*2+4, 6)
    elif deny == "relocated":
        struct.pack_into("<Q", data, 0x2040, 0x2020)
    return data


def check_fallback_file_scalar(exe, root):
    path = root / "scalar-fallback.elf"
    for bits in (32, 64):
        for deny in (None, "nan", "writable", "relocated"):
            path.write_bytes(fallback_scalar_elf(bits, deny))
            cmd = b"explain 1000\nfunction-asm 1000 32\ndecompile 1000 32\n"
            ordinary, compact = [
                list(map(json.loads, subprocess.check_output(
                    [exe,path,mode,"--gpu=off"],input=cmd,timeout=20).splitlines()))
                for mode in ("--session","--session-compact")
            ]
            assert [q['lines'] for q in ordinary[1:]] == [q['lines'] for q in compact[1:]], (bits,deny)
            assert "/* file " not in str(ordinary[1:]) and "/* file " not in str(compact)
            first = ordinary[0]
            assert first["scope"] == "assembly" and not first["limited"], first
            fmt = "ss" if bits == 32 else "sd"
            cast = "dword" if bits == 32 else "qword"
            original = compact[0]["lines"][0]["text"]
            target = original
            if deny not in ("writable","relocated"):
                literal = "0.125" if bits == 32 else "-1.75"
                anchor = f"mov{fmt} xmm3, {cast} ptr [0x2010]"
                assert target.count(anchor)==1
                target = target.replace(anchor,anchor+" /* file "+literal+" */")
            if deny is None:
                anchor = f"mul{fmt} xmm0, [0x2020]"
                assert target.count(anchor)==1
                target = target.replace(anchor,anchor+" /* file 4.5 */")
            assert first["lines"]==[{"rva":0x1000,"text":target}], (bits,deny,first,target)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(sys.argv[1]).resolve(), Path(tmp))
        check_origin(Path(sys.argv[1]).resolve(), Path(tmp))
        check_fallback_file_scalar(Path(sys.argv[1]).resolve(), Path(tmp))
    print("[PASS] native ELF mapping, symbols, calls, xrefs, SysV and sparse offsets")
