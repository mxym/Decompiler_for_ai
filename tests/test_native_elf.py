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


def check_entry_stack_reads(dfa, root):
    path=root/"stack-read-identities.so"
    def query(*args):
        return json.loads(subprocess.check_output([dfa,path,*args,"--json","--gpu=off"],text=True))
    def write(fn):
        data=image(0)
        data[0x240:0x240+len(fn)]=fn
        struct.pack_into("<Q",data,0x488,len(fn))
        struct.pack_into("<Q",data,0x700+64+32,0x40+len(fn))
        struct.pack_into("<QQ",data,64+56+32,0x40+len(fn),0x40+len(fn))
        path.write_bytes(data)

    def forwarding(adjustment,last,padding=b""):
        # Three distinct caller slots with the same dynamic displacement.
        # The direct helper call ends the certified entry prefix.
        fn=bytearray(bytes.fromhex(f"f3 0f 1e fa {adjustment}"))+padding
        fn+=bytes.fromhex(f"6a 01 8b 44 24 28 50 8b 44 24 28 50 {last} 50 e8")
        fn+=struct.pack("<i",0x1020-(0x1040+len(fn)+4))+bytes.fromhex("48 83 c4 28 c3")
        return fn

    for adjustment in ("48 83 ec 08","48 83 e4 f0"):
        for last in ("48 63 44 24 28","48 8b 44 24 28"):
            write(forwarding(adjustment,last))
            answer=query("--explain=1040")
            text="\n".join(row["text"] for row in answer["lines"])
            if adjustment=="48 83 ec 08":
                assert answer["scope"]=="pseudo-C; inline assembly" and not answer["limited"],answer
                assert "eax=mem32[entry_rsp+24]" in text and "eax=mem32[entry_rsp+16]" in text,answer
                end=("rax=i32(mem32[entry_rsp+8])" if last.startswith("48 63") else "rax=mem64[entry_rsp+8]")
                assert end in text,answer
            else:
                assert "entry_rsp" not in text and "eax=[rsp+40]" in text,answer
            decompiled=query("--decompile=1040")
            assert all("entry_rsp" not in row["text"] for row in decompiled["lines"]),decompiled
            raw=query("--function-asm=1040")
            assert all("entry_rsp" not in row["text"] for row in raw["lines"]),raw
            assert [row["rva"] for row in raw["lines"] if "[rsp+0x28]" in row["text"]]==[0x104a,0x104f,0x1054],raw
    # Use the positive SUB fixture. Beginning exactly at one of the
    # same real reads must not imply the original function-entry SP.
    write(forwarding("48 83 ec 08","48 63 44 24 28"))
    after=query("--explain=1040","--from=104a")
    assert after["lines"][0]["rva"]==0x104a and "rsp+40" in after["lines"][0]["text"],after
    assert all("entry_rsp" not in row["text"] for row in after["lines"]),after

    # Grouping consecutive NOPs in the UI does not make them a single
    # decoded step. Three stack reads beyond the prefix remain raw.
    write(forwarding("48 83 ec 08","48 63 44 24 28",b"\x90"*33))
    long_prefix=query("--explain=1040","--native-limit=80")
    text="\n".join(row["text"] for row in long_prefix["lines"])
    assert "entry_rsp" not in text and "rsp+40" in text,long_prefix

    # Two reachable predecessors differ by an 8-byte stack allocation.
    # The m32 read at their join cannot get either single-path identity.
    write(bytes.fromhex("f3 0f 1e fa 48 83 ec 08 85 ff 74 04 48 83 ec 08 "
                        "8b 44 24 18 85 ff 74 04 48 83 c4 08 48 83 c4 08 c3"))
    joined=query("--explain=1040","--native-limit=80")
    text="\n".join(row["text"] for row in joined["lines"])
    assert "entry_rsp" not in text and ("rsp+24" in text or "rsp+0x18" in text),joined

def check_grouped_entry_stack_reads(dfa, root):
    path = root / "grouped-entry-stack.so"
    cases = (
        # Grouped call: the actual setup move is at +1034.
        ("48 83 ec 08 8b 7c 24 10 e8 e3ffffff 48 83 c4 08 c3",
         "call +0x1020 [edi=[rsp+16]]", "call +0x1020 [edi=mem32[entry_rsp+8]]"),
        # Grouped load/store: only the actual RHS changes. Keep the
        # original working-slot store and its physical register version.
        ("48 83 ec 18 8b 44 24 20 89 44 24 04 48 83 c4 18 c3",
         "[rsp+4]=eax=[rsp+32]", "[rsp+4]=eax=mem32[entry_rsp+8]"),
        # Same original instruction RVA and displacement in a separate
        # ELF, but a different register and memory width.
        ("48 83 ec 18 48 8b 44 24 20 48 89 44 24 08 48 83 c4 18 c3",
         "[rsp+8]=rax=[rsp+32]", "[rsp+8]=rax=mem64[entry_rsp+8]"),
        ("48 83 ec 18 89 44 24 20 48 83 c4 18 c3",
         "[rsp+32]=eax", None),
        # An earlier call ends the already-paid prefix, even with the same
        # later setup shape and statically known local target.
        ("48 83 ec 08 e8 e7ffffff 8b 7c 24 10 e8 deffffff 48 83 c4 08 c3",
         "call +0x1020 [edi=[rsp+16]]", None),
    )
    for encoding, old, improved in cases:
        fn = bytes.fromhex(encoding)
        # Pin an exact anonymous FDE for the caller. A guessed extent
        # can leave its plain rows renderable but must not yield a proof.
        data = framed()
        data[0x220:0x224] = bytes.fromhex("31 c0 c3 90")
        data[0x230:0x230+len(fn)] = fn
        struct.pack_into("<i", data, 0x334, len(fn))
        path.write_bytes(data)

        def query(*args, commands=None):
            return json.loads(subprocess.check_output(
                [dfa, path, *args], input=commands, timeout=15, text=True))

        answer = query("--explain=1030", "--json", "--gpu=off")
        terse = query("--session-compact", commands="explain 1030\n")
        text = answer["lines"][0]["text"]
        compact = terse["lines"][0]["text"]
        assert not answer["limited"] and answer["lines"][0]["rva"] == 0x1030, answer
        assert old in compact and "entry_rsp" not in compact, terse
        if improved is None:
            assert old in text and "entry_rsp" not in text, answer
        else:
            assert text.count(improved) == 1 and old not in text, answer
            assert text.replace(improved, old) == compact, (answer, terse)
        for mode in ("--function-asm=1030", "--decompile=1030"):
            assert all("entry_rsp" not in row["text"] for row in
                       query(mode, "--json", "--gpu=off")["lines"])


def check_entry_vector_read_coordinates(exe, root):
    from test_native_large_fields import elf as fixture

    # Two 16-byte input windows overlap by four bytes, but remain two
    # physical accesses and two separate stores, before any call.
    before="48 83 ec 20 "
    after=" 48 83 c4 20 c3"
    cases=(
        ("f3 0f 6f 54 24 28 0f 11 17 f3 0f 6f 5c 24 34 0f 11 5f 0c",(8,20)),
        ("f3 0f 6f 64 24 28 0f 11 27",(8,)),
        ("64 f3 0f 6f 54 24 28 0f 11 17",()),
        ("67 f3 0f 6f 54 24 28 0f 11 17",()),
        ("f3 0f 7e 54 24 28 66 0f d6 17",()),
        ("f3 0f 6f 54 24 08 0f 11 17",()),
    )
    path=root/"entry-vector-reads.elf"
    for middle,expected in cases:
        path.write_bytes(fixture(bytes.fromhex(before+middle+after)))
        def query(mode,lines):
            return list(map(json.loads,subprocess.check_output([exe,path,mode,"--gpu=off"],
                            input=lines.encode(),timeout=20).splitlines()))
        ordinary, detailed, raw = query("--session","explain 3000\ndecompile 3000\nfunction-asm 3000\n")
        terse, = query("--session-compact","explain 3000\n")
        actual=ordinary["lines"][0]["text"]
        for n in expected:
            assert actual.count(f"mem128[entry_rsp+{n}]")==1,ordinary
            assert "movdqu" in " ".join(r["text"] for r in raw["lines"]),raw
        assert actual.count("entry_rsp")==len(expected),ordinary
        assert all("entry_rsp" not in row["text"] for a in (terse,detailed,raw) for row in a["lines"]),(terse,detailed,raw)


def check_entry_load_lists(exe, root):
    from test_native_elf_split import framed

    # The original sequence remains one MoveList row. A neighboring local,
    # unknown frame epoch, or distinct base must not partly rebase the list.
    qword_stores = "48 89 07 48 89 4f 08 48 89 57 10"
    dword_stores = "89 07 89 4f 04 89 57 08"
    standard = "48 8b 44 24 20 48 8b 4c 24 28 48 8b 54 24 30"
    layout = (
        ("incoming-qwords", "", standard, qword_stores, "rax,rcx,rdx", "32..48", "8..24"),
        ("descending-qwords", "", "48 8b 44 24 30 48 8b 4c 24 28 48 8b 54 24 20",
         qword_stores, "rax,rcx,rdx", "48..32", "24..8"),
        ("incoming-dwords", "", "8b 44 24 20 8b 4c 24 24 8b 54 24 28",
         dword_stores, "eax,ecx,edx", "32..40", "8..16"),
        ("mixed-local", "", "48 8b 44 24 10 48 8b 4c 24 18 48 8b 54 24 20",
         qword_stores, "rax,rcx,rdx", "16..32", ""),
        ("call-barrier", "e8 47 00 00 00", standard,
         qword_stores, "rax,rcx,rdx", "32..48", ""),
        ("frame-alias", "49 89 e3", "49 8b 43 20 49 8b 4b 28 49 8b 53 30",
         qword_stores, "rax,rcx,rdx", "32..48", ""),
    )
    for name, prefix, reads, stores, names, old, new in layout:
        path = root/(name+".elf")
        body = bytes.fromhex("48 83 ec 18 "+prefix+" "+reads+" "+stores+" 48 83 c4 18 c3")
        path.write_bytes(framed([(0x1000,b"\xc3",""), (0x1020,body,""), (0x1070,b"\xc3","")]))
        def session(mode, q):
            return list(map(json.loads,subprocess.check_output([exe,path,mode,"--gpu=off"],
                input=q.encode(),timeout=20).splitlines()))
        full, first, mid, tail, raw, detail, again = session("--session",
            "explain 1020 40\nexplain 1020 2\nnext\nnext\nfunction-asm 1020 40\ndecompile 1020 40\nexplain 1020 40\n")
        terse, = session("--session-compact", "explain 1020 40\n")
        def body_text(a):
            return "\n".join(r["text"] for r in a["lines"])
        assert full==again and not full["limited"], (name,full,again)
        ordinary=body_text(full)
        stack_reg="r11" if name=="frame-alias" else "rsp"
        expected=names+"=["+(f"entry_rsp+{new}" if new else f"{stack_reg}+{old}")+"]"
        assert expected in ordinary and ordinary.count("entry_rsp")==bool(new), (name,full)
        assert names+f"=[{stack_reg}+{old}]" in body_text(terse), (name,terse)
        assert "[rdi+0.." in ordinary and "entry_rsp" not in body_text(raw)+body_text(detail), (name,raw,detail)
        assert first["limited"] and first["next_skip"]==2 and mid["limited"] and mid["next_skip"]==4, (name,first,mid)
        assert not tail["limited"], (name,tail)
        assert "\n".join(map(body_text,(first,mid,tail)))==ordinary, (name,first,mid,tail)
        ip=0x1024+len(bytes.fromhex(prefix))
        raw_map={r["rva"]:r["text"] for r in raw["lines"]}
        stride=len(bytes.fromhex(reads))//3
        for n,dst in enumerate(names.split(",")):
            assert raw_map[ip+n*stride].startswith(f"mov {dst}, [{stack_reg}"), (name,raw)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(sys.argv[1]).resolve(), Path(tmp))
        check_origin(Path(sys.argv[1]).resolve(), Path(tmp))
        check_entry_stack_reads(Path(sys.argv[1]).resolve(), Path(tmp))
        check_grouped_entry_stack_reads(Path(sys.argv[1]).resolve(), Path(tmp))
        check_entry_vector_read_coordinates(Path(sys.argv[1]).resolve(), Path(tmp))
        check_entry_load_lists(Path(sys.argv[1]).resolve(), Path(tmp))
    print("[PASS] native ELF mapping, symbols, calls, xrefs, SysV and sparse offsets")
