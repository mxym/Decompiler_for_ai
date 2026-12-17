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


def check_signed_half_in_place(exe, root):
    from test_native_large_fields import elf

    # Test both the native 32-bit and 64-bit views of the same signed
    # divide-by-two identity. Independent full moves and live sign bits
    # remain observable, as do critical flags, stores and alternate edges.
    cases = (
        ("half64_live_move", "f3 0f 1e fa 48 89 f9 48 89 c8 48 c1 e8 3f 48 01 c1 48 89 f0 48 d1 f9 48 89 02 48 89 4a 08 c3"),
        ("half32_sign_live", "f3 0f 1e fa 89 f9 89 c8 c1 e8 1f 01 c1 d1 f9 89 02 89 4a 04 89 c8 c3"),
        ("mismatched", "f3 0f 1e fa 48 89 f9 89 c8 c1 e8 1f 48 01 c1 48 89 f0 48 d1 f9 48 89 02 48 89 4a 08 c3"),
        ("changed_version", "f3 0f 1e fa 48 89 f9 48 89 c8 48 c1 e8 3f 48 89 f1 48 01 c1 48 d1 f9 48 89 0a c3"),
        ("flag_use", "f3 0f 1e fa 48 89 f9 48 89 c8 48 c1 e8 3f 48 01 c1 41 0f 90 c0 48 d1 f9 44 88 02 48 89 4a 08 c3"),
        ("alternate_writer", "f3 0f 1e fa 48 89 f9 48 89 c8 48 c1 e8 3f 85 f6 74 03 48 89 d1 48 01 c1 48 d1 f9 49 89 08 c3"),
    )
    path = root / "signed-half.elf"
    for name, source in cases:
        path.write_bytes(elf(bytes.fromhex(source)))
        for mode in ("--session", "--session-compact"):
            first, raw = map(json.loads, subprocess.check_output(
                [exe, path, mode, "--gpu=off"], timeout=20,
                input=b"explain 3000\nfunction-asm 3000 48\n").splitlines())
            body = "\n".join(line["text"] for line in first["lines"]).splitlines()
            asm = [line["text"] for line in raw["lines"]]
            assert first["lines"][0]["rva"] == 0x3000 and not first["limited"], (name, mode, first)
            assert any(line.startswith("shr ") for line in asm), (name, asm)
            assert any(line.startswith("sar ") for line in asm), (name, asm)
            if name == "half64_live_move":
                assert body[2:] == ["rax=rsi", "rcx=i64(rcx)/2", "[rdx]=rax", "[rdx+8]=rcx", "ret"], body
                assert any(line["rva"] == 0x3011 and line["text"] == "mov rax, rsi"
                           for line in raw["lines"]), raw
            elif name == "half32_sign_live":
                assert body[2:] == ["eax=u32(ecx)>>31", "ecx=i32(ecx)/2",
                                    "[rdx]=eax", "[rdx+4]=ecx", "return ecx"], body
            else:
                assert all("/2" not in line for line in body), (name, mode, body)
                witness = {"mismatched": "eax=u32(ecx)>>31",
                           "changed_version": "rcx=i64(rsi+rax)>>1",
                           "flag_use": "seto r8b",
                           "alternate_writer": "rcx=i64(rcx+rax)>>1"}[name]
                assert witness in body, (name, mode, body)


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


def check_carry_scalar_tail(exe, root):
    from test_native_large_fields import elf

    # These routines are data for the static analyzer. The two positive
    # ALU shapes prove the same bits without asking for a source type.
    cases = (
        ("unsigned_memory", "f3 0f 1e fa 8b 0e 39 0f 74 09 19 c0 83 e0 02 83 e8 01 c3 f3 0f 58 c1 f3 0f 11 02 89 c8 c3"),
        ("inverted_not", "f3 0f 1e fa 39 f7 19 c0 f7 d0 83 c8 01 48 89 02 c3"),
        ("narrow_preserves", "f3 0f 1e fa 48 b8 00 00 00 00 00 00 00 80 66 39 f7 66 19 c0 66 83 e0 02 66 83 e8 01 c3"),
        ("zero_high", "f3 0f 1e fa 48 b8 00 00 00 00 00 00 00 80 66 39 f7 19 c0 83 c8 01 48 89 02 c3"),
        ("seen_flags", "f3 0f 1e fa 39 37 19 c0 83 e0 02 83 e8 01 0f 92 c2 41 88 10 c3"),
        ("incoming_mid", "f3 0f 1e fa 85 ff 74 04 39 d6 19 c0 83 e0 02 83 e8 01 c3"),
        ("overwritten_width", "f3 0f 1e fa 48 39 f7 19 c0 b0 02 83 e0 02 83 e8 01 c3"),
        ("source_not_same", "f3 0f 1e fa 48 39 f7 19 c8 83 e0 02 83 e8 01 c3"),
        ("signed_branch", "f3 0f 1e fa 66 39 f7 7c 09 19 c0 83 e0 02 83 e8 01 c3 89 f0 c3"),
    )
    positive = {"unsigned_memory", "inverted_not", "zero_high"}
    path = root / "carry-scalar.elf"
    for name, source in cases:
        path.write_bytes(elf(bytes.fromhex(source)))
        for mode in ("--session", "--session-compact"):
            page, raw = map(json.loads, subprocess.check_output(
                [exe, path, mode, "--gpu=off"], timeout=20,
                input=b"explain 3000\nfunction-asm 3000 48\n").splitlines())
            body = "\n".join(row["text"] for row in page["lines"]).splitlines()
            assert page["lines"][0]["rva"] == 0x3000 and not page["limited"], (name, mode, page)
            assert len([row for row in raw["lines"] if row["text"].startswith("sbb ")]) == 1, raw
            if name in positive:
                expr = ("eax=(CF ? u32(-1) : 1)" if name == "zero_high"
                        else "eax=(CF ? 1 : u32(-1))")
                assert [line.strip() for line in body].count(expr) == 1, (name, mode, body)
                if name == "unsigned_memory":
                    observed = [row for row in raw["lines"] if row["text"].startswith("cmp ")]
                    assert len(observed) == 1 and observed[0]["rva"] == 0x3006, raw
                    assert "[rdi]" in observed[0]["text"] and "ecx" in observed[0]["text"], raw
                    assert [line for line in body if "[rdi]" in line] == ["cmp [rdi], ecx"], body
                    assert "ZF" in body[3] and body[4] == " "+expr and body[5] == " ret", body
                else:
                    # A 32-bit EAX write is observed by a subsequent full RAX store.
                    assert body[-2:] == ["[rdx]=rax", "ret"], body
                    if name == "zero_high":
                        assert body[1] == "rax=-0x8000000000000000" and body[2] == "cmp di, si", body
                    else:
                        assert any(row["text"] == "not eax" for row in raw["lines"]), raw
            else:
                assert "CF ?" not in "\n".join(body), (name, mode, body)
                token = {"narrow_preserves": "sbb ax, ax", "overwritten_width": "mov al, 2",
                         "seen_flags": "setb dl", "incoming_mid": "eax=(eax&2)-1",
                         "source_not_same": "sbb eax, ecx", "signed_branch": "i16(arg1) < i16(arg2)"}[name]
                assert any(token in line for line in body), (name, mode, body)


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


def check_wide_arithmetic_seed(exe, root):
    from test_native_large_fields import elf

    path = root / "wide-bias.elf"
    store = "48 89 16 31 c0 c3"
    cases = [
        ("48 63 d7 48 83 c2 10 " + store, "rdx=u64(i32(edi)) + 16"),
        ("48 63 d7 48 83 ea 01 " + store, "rdx=u64(i32(edi)) - 1"),
        ("48 0f bf d7 48 83 c2 10 " + store, "rdx=u64(i16(di)) + 16"),
        ("48 0f b6 d7 48 83 c2 10 " + store, "rdx=u64(u8(dil)) + 16"),
        ("0f bf d7 83 c2 10 89 16 31 c0 c3", "edx=i16(di) + 16"),
        ("48 63 d7 48 83 c2 10 48 83 e2 f0 " + store, "rdx=(u64(i32(edi))+16)&-16"),
        # A live OF consumer keeps its actual ADD and cannot borrow a
        # condition or lose its physical write from expression grouping.
        ("48 63 d7 48 83 c2 10 70 06 48 89 16 31 c0 c3 b8 01 00 00 00 c3",
         "rdx=i32(edi)\nadd rdx, 16\nif (!OF)"),
    ]
    for encoded, expected in cases:
        path.write_bytes(elf(bytes.fromhex(encoded)))
        for mode in ("--session", "--session-compact"):
            commands = b"explain 3000\nfunction-asm 3000\nexplain 3000\n"
            result = subprocess.check_output([exe, path, mode, "--gpu=off"],
                                             input=commands, timeout=20)
            view, raw, repeated = map(json.loads, result.splitlines())
            head = view["lines"][0]
            if expected.endswith("if (!OF)"):
                expected_wire = expected.removesuffix("if (!OF)") + ("if !OF {" if mode.endswith("-compact") else "if (!OF) {")
            else:
                expected_wire = expected
            assert head["rva"] == 0x3000 and head["text"].startswith(expected_wire + "\n"), view
            assert view["lines"] == repeated["lines"] and not view["limited"], (view, repeated)
            assert raw["lines"][0]["text"].startswith(("movsx", "movzx")), raw
            assert raw["lines"][1]["text"].startswith(("add", "sub")), raw
            assert "u64(" not in str(raw), raw


def check_explicit_predicate_widening(exe, root):
    from test_native_large_fields import elf

    path = root / "predicate-widening.elf"
    cmp = "83 c7 31 81 ff 8c 00 00 00 "
    pred = "return (u32(arg1 + 49) <= 140)"
    for code, full in (
            (cmp + "0f 96 c0 0f b6 c0 c3", True),  # GCC -O1
            ("83 c7 31 31 c0 81 ff 8c 00 00 00 0f 96 c0 c3", True),  # -O2/-Os
            (cmp + "0f 96 c0 c3", False),  # only AL is defined
            (cmp + "0f 96 c3 0f b6 c0 c3", False),  # different byte
            (cmp + "0f 96 c0 b0 02 0f b6 c0 c3", False),  # clobber
            (cmp + "0f 96 c0 0f b6 c0 70 01 c3 c3", False),  # OF is still consumed
    ):
        path.write_bytes(elf(bytes.fromhex(code)))
        for mode in ("--session", "--session-compact"):
            commands = b"explain 3000\ndecompile 3000\nfunction-asm 3000\nexplain 3000\n"
            raw = subprocess.check_output([exe, path, mode, "--gpu=off"], input=commands, timeout=20)
            explain, detailed, asm, repeated = map(json.loads, raw.splitlines())
            assert explain["lines"] == repeated["lines"], (explain, repeated)
            assert (explain["lines"] == [{"rva": 0x3000, "text": pred}]) == full, explain
            assert "setbe" in str(asm) and "return " not in str(asm), asm
            if full:
                assert detailed["lines"][0]["text"] == "fn_3000 {\n  " + pred + ";\n}", detailed
    # The unsigned compare is equivalent over the full signed input range;
    # check both boundaries and sign extremes without executing the target.
    for x in (-2**31, -50, -49, 0, 91, 92, 2**31 - 1):
        assert (((x + 49) & 0xffffffff) <= 140) == (-49 <= x <= 91)


def check_bswap_register_leaf(exe, root):
    from test_native_large_fields import elf

    path = root / "swap-register.elf"
    for code, must, must_not in (
            ("89 f8 0f c8 c3", "return bswap32(arg1)", "bswap64("),
            ("48 89 f8 48 0f c8 c3", "return bswap64(arg1)", "bswap32("),
            ("b8 01 02 03 80 0f c8 48 c1 e8 20 c3", "return 0", "bswap32("),
            ("b8 01 02 03 80 0f c8 c3", "return 0x1020380", "bswap64("),
            ("39 f7 89 f8 0f c8 0f 42 c6 c3", "bswap32(arg1)", "bswap64("),
            ("89 f8 66 0f c8 c3", "bswap", "bswap16("),
            ("89 f8 f3 0f c8 c3", "bswap", "bswap32("),
            ("0f c8 c3", "bswap", "bswap32(")):
        path.write_bytes(elf(bytes.fromhex(code)))
        for session in ("--session", "--session-compact"):
            commands = b"decompile 3000\nfunction-asm 3000\ndecompile 3000\n"
            result = subprocess.check_output([exe, path, session, "--gpu=off"], input=commands, timeout=20)
            detailed, assembly, repeat = map(json.loads, result.splitlines())
            body = "\n".join(x["text"] for x in detailed["lines"])
            assert detailed == repeat and must in body and must_not not in body, (code, detailed, repeat)
            if code.startswith("39 f7"):
                assert "?" in body and "arg2" in body, detailed
            assert any("bswap" in row["text"] for row in assembly["lines"]), assembly


def check_full_predicate_head(exe, root):
    path = root / "predicate.elf"
    cases = [
        ("f3 0f 1e fa 31 c0 48 83 ff 88 0f 97 c0 c3", True),
        ("f3 0f 1e fa b8 00 01 00 00 48 83 ff 88 0f 97 c0 c3", False),
        ("f3 0f 1e fa 48 83 ff 88 0f 97 c0 c3", False),
        ("f3 0f 1e fa 31 c0 48 83 ff 88 0f 97 c4 c3", False),
        ("f3 0f 1e fa 31 c0 48 83 ff 88 f9 0f 97 c0 c3", False),
    ]
    for encoded, full in cases:
        body = bytes.fromhex(encoded)
        data = image()
        data[0x200:0x200 + len(body)] = body
        struct.pack_into("<Q", data, 24, 0)
        for base in (0x400, 0x500):
            struct.pack_into("<Q", data, base + 40, len(body))
        path.write_bytes(data)
        pred = "(u64(arg1) > u64(0xffffffffffffff88))"
        raw = subprocess.check_output([exe, path, "--function-asm=1000", "--json", "--gpu=off"])
        assert "setnbe" in str(json.loads(raw)), raw
        for mode in ("--session", "--session-compact"):
            results = subprocess.check_output(
                [exe, path, mode, "--gpu=off"], input=b"explain 1000\ndecompile 1000\nexplain 1000\n",
                timeout=20)
            head, detailed, repeated = map(json.loads, results.splitlines())
            assert head["lines"] == repeated["lines"], (head, repeated)
            assert (head["lines"] == [{"rva": 0x1000, "text": "return " + pred}]) == full, head
            if full:
                assert detailed["lines"][0]["text"] == "fn_1000 {\n  return " + pred + ";\n}", detailed


def check_counter_branches(exe, root):
    from test_native_query import program

    path = root / "counter.bin"
    # RCX is nonzero with ECX zero. TEST sets flags but is not read
    # by either counter branch. Both paths end in an ordinary RET.
    prefix = bytes.fromhex("48 b9 00 00 00 00 01 00 00 00 85 ff")
    tail = bytes.fromhex("b8 01 00 00 00 c3 b8 02 00 00 00 c3")
    for encoded, condition in (("e3 06", "rcx == 0"), ("67 e3 06", "ecx == 0"),
                               ("74 06", "ZF = 1")):
        code = prefix + bytes.fromhex(encoded) + tail
        old = image()
        old[0x200:0x200 + len(code)] = code
        for base in (0x400, 0x500):
            struct.pack_into("<Q", old, base + 40, len(code))
        pe, starts = program([code])
        for binary, entry in ((old, 0x1000), (pe, starts[0])):
            path.write_bytes(binary)
            site = entry + len(prefix)
            for mode in ("--session", "--session-compact"):
                commands = f"branch {site:x}\nfunction-asm {entry:x}\nbranch {site:x}\n"
                data = subprocess.check_output([exe, path, mode, "--gpu=off"],
                                               input=commands.encode(), timeout=20)
                cold, raw, warm = map(json.loads, data.splitlines())
                assert cold["lines"] == warm["lines"] and not cold["limited"], (cold, warm)
                assert cold["lines"][0]["rva"] == site and "taken when " + condition in cold["lines"][0]["text"], cold
                original = [r for r in raw["lines"] if r["rva"] == site]
                assert len(original) == 1 and "taken when" not in original[0]["text"], raw
                if condition.startswith("ZF"):
                    assert cold["lines"][1]["rva"] == site - 2 and "test edi, edi" in cold["lines"][1]["text"], cold
                else:
                    assert len(cold["lines"]) == 1 and not cold.get("scope"), cold


def check_zeroed_byte_shift_update(exe, root):
    from test_native_large_fields import elf

    path = root / "byte-shift-update.elf"
    for encoded, positive in (
            ("0f b6 07 c0 e8 02 83 e0 01 39 f0 75 03 88 47 01 c3", True),
            ("0f b6 07 c0 ec 02 83 e0 01 39 f0 75 03 88 47 01 c3", False),
            ("8a 07 c0 e8 02 83 e0 01 39 f0 75 03 88 47 01 c3", False),
            ("0f b6 07 d2 e8 83 e0 01 39 f0 75 03 88 47 01 c3", False),
            ("0f b6 07 c0 e8 02 83 e0 01 75 03 88 47 01 c3", False),
            ("85 f6 75 03 0f b6 07 c0 e8 02 83 e0 01 39 f0 75 03 88 47 01 c3", False)):
        path.write_bytes(elf(bytes.fromhex(encoded)))
        for mode in ("--session", "--session-compact"):
            result = subprocess.check_output([exe, path, mode, "--gpu=off"],
                input=b"explain 3000\nfunction-asm 3000\nexplain 3000\n", timeout=20)
            ordinary, raw, repeat = map(json.loads, result.splitlines())
            assert ordinary["lines"]==repeat["lines"] and not ordinary["limited"], (ordinary,repeat)
            body = "\n".join(x["text"] for x in ordinary["lines"]).replace(" ", "")
            assert ("eax=(u8([rdi])>>2)&1" in body)==positive, (encoded,ordinary)
            assert any("shr " in x["text"] for x in raw["lines"]), raw
            if positive:
                assert body.count("[rdi]")==1 and "eax==esi" in body and "[rdi+1]=al" in body, ordinary
                assert ordinary["lines"][0]["rva"]==0x3000, ordinary




def check_ordered_fp_guard(exe, root):
    from test_native_large_fields import elf

    path = root / "ordered-fp-guard.elf"
    # Keep a second flags reader following the guard so the original compare
    # must still be rendered. Include a memory compare and a branch which can
    # enter the Jcc without having executed the preceding compare.
    for head, tail, cmp, wanted, retained in (
        ("66 0f 2e c1 77 05", "7a 05", "ucomisd xmm0, xmm1", "!(xmm0.f64>xmm1.f64)", "!PF"),
        ("66 0f 2f c1 76 05", "74 05", "comisd xmm0, xmm1", "xmm0.f64>xmm1.f64", "!ZF"),
        ("66 0f 2e 07 77 05", "", "ucomisd xmm0, [rdi]", "!(xmm0.f64>f64[rdi])", ""),
        ("85 ff 75 04 66 0f 2e c1 77 05", "", "ucomisd xmm0, xmm1", "CF||ZF", ""),
    ):
        suffix = " f2 0f 5c c2 c3" + (" f2 0f 59 c2 c3" if tail else "")
        path.write_bytes(elf(bytes.fromhex(head + " f2 0f 58 c2 c3 " + tail + suffix)))
        for mode in ("--session", "--session-compact"):
            data = subprocess.check_output([exe, path, mode, "--gpu=off"],
                input=b"explain 3000\nfunction-asm 3000\nexplain 3000\n", timeout=20)
            cold, raw, warm = map(json.loads, data.splitlines())
            assert cold == warm and not cold["limited"], (head, cold, warm)
            text = "\n".join(r["text"] for r in cold["lines"])
            guards = [r.split("{", 1)[0].replace(" ", "") for r in text.splitlines()
                      if r.lstrip().startswith("if") and "{" in r]
            assert guards, (head, cold)
            if wanted.startswith("!("):
                assert wanted in guards[0] and "<=" not in guards[0], (head, cold)
            elif retained:
                assert wanted in guards[0] and "!(" not in guards[0], (head, cold)
            else:
                assert wanted in guards[0] and ".f64>" not in guards[0], (head, cold)
            if retained:
                assert text.count(cmp) == 1 and retained in guards[1], (head, cold)
            if "[rdi]" in cmp:
                assert text.count("[rdi]") == 1, (head, cold)
            rva = 0x3004 if head.startswith("85 ff") else 0x3000
            compare = [r for r in raw["lines"] if r["rva"] == rva]
            assert len(compare) == 1 and cmp in compare[0]["text"], (head, raw)



def check_physical_borrow_mask(exe, root):
    from test_native_large_fields import elf

    path = root / "physical-borrow-mask.elf"
    # These are ordered, observable m32 loads and stores surrounding the
    # same-register SBB. None of the fixtures is executed.
    prefix = "8b 4f 08 8b 57 0c 89 57 04 "
    tail = " 89 47 10 b8 04 00 00 00 c3"
    wide_tail = " 48 89 47 10 b8 04 00 00 00 c3"
    for body, suffix, expected, opcode in (
        ("f7 d9 89 57 14 19 c0", tail, "eax=(ecx!=0?0xffffffff:0)", "sbb eax, eax"),
        ("39 d1 89 57 14 48 19 c0", wide_tail,
         "rax=(u32(ecx)<u32(edx)?0xffffffffffffffff:0)", "sbb rax, rax"),
        ("f7 d9 b1 00 19 c0", tail, None, "sbb eax, eax"),
        ("85 c9 74 02 f7 d9 19 c0", tail, None, "sbb eax, eax"),
        ("3b 4f 08 19 c0", tail, None, "sbb eax, eax"),
        ("f7 d9 19 c0", " 0f 92 c2" + tail, None, "sbb eax, eax"),
        ("f7 d9 19 c8", tail, None, "sbb eax, ecx"),
    ):
        code = bytes.fromhex(prefix + body + suffix)
        path.write_bytes(elf(code))
        for mode in ("--session", "--session-compact"):
            data = subprocess.check_output([exe, path, mode, "--gpu=off"],
                input=b"explain 3000\nfunction-asm 3000 64\nexplain 3000\n", timeout=20)
            cold, raw, warm = map(json.loads, data.splitlines())
            assert cold == warm and not cold["limited"], (body, cold, warm)
            ordinary = "\n".join(r["text"] for r in cold["lines"])
            assert any(opcode in r["text"] for r in raw["lines"]), raw
            if expected is None:
                assert opcode in ordinary, (body, cold)
                if "0f 92 c2" in suffix:
                    assert "setb dl" in ordinary, cold
                continue
            clean = "".join(ordinary.split())
            sink = "[rdi+16]=rax" if suffix == wide_tail else "[rdi+16]=eax"
            assert expected in clean and opcode not in ordinary, (body, cold)
            assert clean.index("ecx=[rdi+8]") < clean.index("[rdi+4]=edx=[rdi+12]")
            assert clean.index("[rdi+20]=edx") < clean.index(expected) < clean.index(sink), cold


def check_stable_sign_guard(exe, root):
    from test_native_large_fields import elf

    path = root / "stable-sign-guard.elf"
    # Same sign result, but independent and possibly faulting memory
    # operations in between; keep their relative order and physical width.
    copy = "48 8b 02 48 89 01"
    tls = "64 4c 8b 14 25 28 00 00 00 4c 89 11"
    both = " 89 11 8d 41 04 c3 89 49 04 8d 42 05 c3"
    for head, branch, expected in (
        ("09 f7 " + copy, "78 06", "i32(edi)>=0"),
        ("09 f7 " + tls, "79 06", "i32(edi)<0"),
        ("09 f7 " + copy + " 40 b7 00", "78 06", "!SF"),
        ("85 f6 74 02 09 f7 " + copy, "78 06", "!SF"),
        ("09 f7 d3 ef " + copy, "78 06", "!SF"),
    ):
        code = bytes.fromhex(head + " " + branch + both)
        path.write_bytes(elf(code))
        for mode in ("--session", "--session-compact"):
            data = subprocess.check_output([exe, path, mode, "--gpu=off"],
                input=b"explain 3000\nfunction-asm 3000 64\nexplain 3000\n", timeout=20)
            cold, raw, warm = map(json.loads, data.splitlines())
            assert cold == warm and not cold["limited"], (head, cold, warm)
            text = "\n".join(r["text"] for r in cold["lines"])
            cond = next(line for line in text.splitlines() if "{" in line and line.startswith("if "))
            assert expected in "".join(cond.split()), (head, cold)
            if expected == "!SF":
                assert "i32(edi)" not in cond, (head, cold)
            else:
                writer = "or edi, esi"
                access = "mem64[rcx]=[fs.base+(40)]" if tls in head else "mem64[rcx]=[rdx]"
                assert text.index(writer) < text.index(access) < text.index(cond), (head, cold)
                assert text.count(access) == 1 and text.count(writer) == 1, (head, cold)
            rva = 0x3000 + len(bytes.fromhex(head))
            jump = [r for r in raw["lines"] if r["rva"] == rva]
            assert len(jump) == 1 and jump[0]["text"].startswith("jns " if branch.startswith("79") else "js "), (head, raw)


def check_signed_scalar_memory_update(exe, root):
    from test_native_large_fields import elf, pe

    d = "f2 0f 2a 47 f8"
    q = "f2 48 0f 2a 47 f8"
    s = "f3 0f 2a 47 f8"
    cases = (
        (elf, d+" f2 0f 59 c1", "xmm0.f64=cvtsi2sd(i32(mem32[rdi-8]))*xmm1.f64"),
        (elf, q+" f2 0f 5c c1", "xmm0.f64=cvtsi2sd(i64(mem64[rdi-8]))-xmm1.f64"),
        (elf, s+" f3 0f 58 c1", "xmm0.f32=cvtsi2ss(i32(mem32[rdi-8]))+xmm1.f32"),
        (elf, "f3 48 0f 2a 47 f8 f3 0f 58 c1", "xmm0.f32=cvtsi2ss(i64(mem64[rdi-8]))+xmm1.f32"),
        (elf, d+" f2 0f 59 c0", ""),
        (elf, d+" f2 0f 59 02", ""),
        (elf, "85 d2 74 05 "+d+" f2 0f 59 c1", ""),
        (elf, d+" f3 0f 59 c1", ""),
        (elf, d+" 66 0f 28 c2 f2 0f 59 c1", ""),
        (elf, "66 0f ef c0 f2 0f 2a c7 f2 0f 59 c1", ""),
        (pe, "f2 0f 2a 01 f2 0f 59 c1", ""),
    )
    for wrap, source, wanted in cases:
        entry = "3000" if wrap is elf else "1000"
        path = root / "signed-cvt-update"
        if wrap is pe:
            code=bytes.fromhex("f3 0f 1e fa "+source+" c3")
        else:
            # The second read is a scalar register operand in the positive
            # cases. The later store consumes the whole vector, so changing
            # the untouched high lane(s) is observable.
            loop=bytes.fromhex("48 83 c7 08 48 83 c6 10 "+source+" 0f 11 46 f0 48 39 c7")
            prefix=bytes.fromhex("f3 0f 1e fa f2 0f 10 0a 48 8d 47 18")
            code=prefix+loop+bytes((0x75,(-len(loop)-2)&255,0xc3))
        path.write_bytes(wrap(code))
        for mode in ("--session","--session-compact"):
            cmds = [f"explain {entry}", f"fields {entry}", f"explain {entry}",
                    f"function-asm {entry} 32", f"explain {entry}"]
            result=subprocess.check_output([exe,path,mode,"--gpu=off"],
                input=("\n".join(cmds)+"\n").encode(),timeout=20)
            first,_,after_fields,raw,after_raw=map(json.loads,result.splitlines())
            assert first["lines"]==after_fields["lines"]==after_raw["lines"], (source,first,after_fields,after_raw)
            text="\n".join(r["text"] for r in first["lines"])
            if wanted:
                cvt=int(entry,16)+len(prefix)+8
                assert first["lines"][0]["rva"]==int(entry,16) and not first["limited"], first
                assert any(r["rva"]==cvt and r["text"].startswith("cvtsi2s") and "[rdi-0x08]" in r["text"]
                           for r in raw["lines"]), raw
                assert wanted in text and text.count("mem32[rdi-8]" if "mem32" in wanted else "mem64[rdi-8]")==1, text
                assert text.index(wanted)<text.index("[rsi-16]=xmm0"), text
            else:
                assert "=cvtsi2sd(i" not in text and "=cvtsi2ss(i" not in text, text
                if wrap is elf and source.startswith(d):
                    assert "cvtsi2sd xmm0" in text, (source,text)



def check_dead_zero_between_saves(exe, root):
    from test_native_large_fields import elf

    # Same native push/pop chain with an intervening register-only write.
    # The controls keep live FLAGS, a stack read, a changed saved register
    # or a distinct incoming path, respectively. No target is executed.
    cases = (
        ("dead_zero", "f3 0f 1e fa 41 57 31 c0 49 89 f7 41 56 49 89 fe 41 55 8b 0a 85 c9 74 0b 48 8b 44 24 20 49 89 06 41 89 0f 41 5d 41 5e 41 5f c3"),
        ("flags_live", "f3 0f 1e fa 41 57 31 c0 49 89 f7 41 56 49 89 fe 41 55 41 0f 94 c5 8b 0a 85 c9 74 0b 48 8b 44 24 20 49 89 06 41 89 0f 41 5d 41 5e 41 5f c3"),
        ("stack_hazard", "f3 0f 1e fa 41 57 31 c0 49 89 f7 4c 8b 54 24 10 41 56 49 89 fe 41 55 4d 89 16 8b 0a 85 c9 74 0b 48 8b 44 24 20 49 89 06 41 89 0f 41 5d 41 5e 41 5f c3"),
        ("saved_after_write", "f3 0f 1e fa 41 57 4d 89 f3 45 31 f6 49 89 f7 41 56 41 55 4d 89 37 48 8b 44 24 20 41 5d 41 5e 4d 89 de 41 5f c3"),
        ("alternate", "f3 0f 1e fa 41 57 85 c9 74 02 31 c0 49 89 f7 41 56 49 89 fe 41 55 8b 0a 85 c9 74 0b 48 8b 44 24 20 49 89 06 41 89 0f 41 5d 41 5e 41 5f c3"),
    )
    path = root / "save-summary.elf"
    for name, source in cases:
        path.write_bytes(elf(bytes.fromhex(source)))
        for mode in ("--session", "--session-compact"):
            first, full, raw = map(json.loads, subprocess.check_output(
                [exe, path, mode, "--gpu=off"],
                input=b"explain 3000\nexplain 3000 40\nfunction-asm 3000 48\n",
                timeout=20).splitlines())
            page = "\n".join(line["text"] for line in first["lines"]).splitlines()
            body = "\n".join(line["text"] for line in full["lines"]).splitlines()
            pushes = [line for line in body if line.startswith("push ")]
            raw_pushes = [(line["rva"], line["text"]) for line in raw["lines"]
                          if line["text"].startswith("push ")]
            assert [text for _, text in raw_pushes] == ["push r15", "push r14", "push r13"], raw
            if name == "dead_zero":
                assert not first["limited"] and page == body, (name, mode, first, full)
                assert pushes == ["push r15..r13"], (name, mode, body)
                assert body[2:5] == ["eax=0", "r15=rsi", "r14=rdi"], body
                assert [ip for ip, _ in raw_pushes] == [0x3004, 0x300b, 0x3010], raw
                assert any(line["rva"] == 0x3006 and line["text"] == "xor eax, eax"
                           for line in raw["lines"]), raw
                assert any("[rsp+32]" in line for line in body), body
            else:
                assert len(pushes) >= 2 and pushes[0] == "push r15", (name, mode, body)
                witness = {"flags_live": "setz r13b", "stack_hazard": "r10=[rsp+16]",
                           "saved_after_write": "r14d=0", "alternate": "if"}[name]
                assert any(line.startswith(witness) for line in body), (name, mode, body)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check_counter_branches(Path(sys.argv[1]).resolve(), Path(tmp))
        check_signed_half_in_place(Path(sys.argv[1]).resolve(), Path(tmp))
        check(Path(sys.argv[1]).resolve(), Path(tmp))
        check_origin(Path(sys.argv[1]).resolve(), Path(tmp))
        check_carry_scalar_tail(Path(sys.argv[1]).resolve(), Path(tmp))
        check_wide_arithmetic_seed(Path(sys.argv[1]).resolve(), Path(tmp))
        check_explicit_predicate_widening(Path(sys.argv[1]).resolve(), Path(tmp))
        check_bswap_register_leaf(Path(sys.argv[1]).resolve(), Path(tmp))
        check_full_predicate_head(Path(sys.argv[1]).resolve(), Path(tmp))
        check_zeroed_byte_shift_update(Path(sys.argv[1]).resolve(), Path(tmp))
        check_ordered_fp_guard(Path(sys.argv[1]).resolve(), Path(tmp))
        check_signed_scalar_memory_update(Path(sys.argv[1]).resolve(), Path(tmp))
        check_dead_zero_between_saves(Path(sys.argv[1]).resolve(), Path(tmp))
        check_physical_borrow_mask(Path(sys.argv[1]).resolve(), Path(tmp))
        check_stable_sign_guard(Path(sys.argv[1]).resolve(), Path(tmp))
    print("[PASS] native ELF mapping, symbols, calls, xrefs, SysV and sparse offsets")
