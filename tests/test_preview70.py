"""Pointer slots with printable low bytes keep byte previews on PE and ELF."""
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

from test_native_elf import image as elf_image
from test_native_query import image as pe_image


def body(start, data_rva):
    code = bytearray()
    for offset, dst, load in ((0, 0, False), (8, 8, True), (0x18, 16, False), (0x28, 24, False)):
        code += b"\x48\x8b\x15" if load else b"\x48\x8d\x15"
        code += struct.pack("<i", data_rva + offset - (start + len(code) + 4))
        code += bytes((0x89, 0x48, dst + 0x20))  # keep a separate statement for the data preview
        code += bytes((0x48, 0x89, 0x50, dst))  # mov [rax+dst],rdx
    code += b"\x31\xc0\xc3"
    return code


def fixture(elf, relocations):
    preferred_base = 0x3000 if elf else 0x140000000
    code_rva, data_rva = (0x1000, 0x2000) if elf else (0x4000, 0x5000)
    code = body(code_rva, data_rva)
    if elf:
        data = elf_image(preferred_base)
        # Limit symbols to the entry and reserve the rest of the executable
        # segment for the targets used by the table.
        data[0x430:0x490] = bytes(0x60)
        data[0x530:0x548] = bytes(0x18)
        for row in (0x418, 0x518):
            struct.pack_into("<Q", data, row + 16, len(code))
        struct.pack_into("<Q", data, 0x700 + 64 + 32, 0x80)
        struct.pack_into("<Q", data, 0x700 + 2 * 64 + 32, 0x40)
        data_offset = 0x300
    else:
        data = pe_image()
        opt = 0x98
        struct.pack_into("<I", data, opt + 16, code_rva)
        struct.pack_into("<I", data, opt + 56, data_rva + 0x1000)
        for i, rva in enumerate((code_rva, data_rva)):
            struct.pack_into("<I", data, opt + 240 + 40 * i + 12, rva)
        data_offset = 0x400

    data[0x200:0x280] = b"\xcc" * 0x80
    data[0x200:0x200 + len(code)] = code
    data[0x270:0x273] = b"\xc3\xc3\xc3"
    address = preferred_base + code_rva + 0x70
    data[data_offset:data_offset + 0x40] = bytes(0x40)
    struct.pack_into("<QQ", data, data_offset, address, address + 1)
    data[data_offset + 0x18:data_offset + 0x1b] = b"p@\0"
    struct.pack_into("<Q", data, data_offset + 0x28, address + 2)
    # This next word uses printable bytes but points outside the image.
    struct.pack_into("<Q", data, data_offset + 0x30, preferred_base + 0x7073)
    if relocations:
        # A single R_X86_64_RELATIVE identifies the isolated slot. Duplicate
        # writes to the same word supply no validated relocation evidence.
        dyn, rela = 0x120, 0x180
        struct.pack_into("<H", data, 56, 4)
        va = preferred_base + dyn
        struct.pack_into("<IIQQQQQQ", data, 64 + 3 * 56, 2, 4, dyn, va, va, 64, 64, 8)
        struct.pack_into("<8Q", data, dyn, 7, preferred_base + rela, 8, 24 * relocations, 9, 24, 0, 0)
        for i in range(relocations):
            struct.pack_into("<QIIQ", data, rela + 24 * i, preferred_base + data_rva + 0x28, 8, 0, address + 2)
    return data, data_rva, address


def check(exe, root):
    for elf, relocations in ((False, 0), (True, 0), (True, 1), (True, 2)):
        data, rva, address = fixture(elf, relocations)
        section = ".rodata" if elf else ".rdata"
        path = root / ("preview.elf" if elf else "preview.exe")
        path.write_bytes(data)
        result = subprocess.check_output(
            [exe, path, "--explain=entry", "--detail=full", "--native-limit=30", "--json"], timeout=30,
        )
        rendered = "\n".join(line["text"] for line in json.loads(result)["lines"])
        for offset, expected in (
            (0, f"{section} file:{struct.pack('<Q', address).hex()}"),
            (8, f"{section} file:{struct.pack('<Q', address + 1).hex()}"),
            (0x18, '"p@"'),
            (0x28, f"{section} file:{struct.pack('<Q', address + 2).hex()}" if relocations == 1 else '"r@"'),
        ):
            rows = [line for line in rendered.splitlines() if f"image+0x{rva+offset:x}" in line]
            assert any(f"/* {expected} */" in line for line in rows), (elf, relocations, offset, expected, rendered)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        check(Path(sys.argv[1]).resolve(), Path(directory))
