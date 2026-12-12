"""Known Go runtime metadata for an invoice caller, method and helper."""
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

from test_native_elf import image


def fixture(modern):
    base = 0x400000
    data = image(base)
    data.extend(bytes(0x1500-len(data)))
    data[0x200:0x206] = bytes.fromhex("e8 1b000000 c3")
    data[0x220:0x225] = bytes.fromhex("48 8b 40 08 c3")
    struct.pack_into("<HH", data, 60, 6, 4)
    struct.pack_into("<IIQQQQQQ", data, 64+112, 1, 4, 0x1000, base+0x2000, base+0x2000,
                     0x500, 0x500, 0x100)
    sections = b"\0.text\0.gopclntab\0.go.module\0.noptrdata\0.shstrtab\0.symtab\0c_discount\0"
    data[0x600:0x600+len(sections)] = sections
    for i, (label, offset, rva, size) in enumerate((
            (b".gopclntab", 0x1000, 0x2000, 0x300),
            (b".go.module" if modern else b".noptrdata", 0x1400, 0x2400, 0x100),
            (b".shstrtab", 0x600, 0, len(sections))), 2):
        struct.pack_into("<IIQQQQIIQQ", data, 0x700+i*64, sections.index(label), 1 if rva else 3,
                         2 if rva else 0, base+rva if rva else 0, offset, size, 0, 0, 8, 0)
    # One independently bounded C helper shares the executable segment.
    struct.pack_into("<IIQQQQIIQQ", data, 0x700+5*64, sections.index(b".symtab"),
                     2, 0, 0, 0x400, 48, 4, 1, 8, 24)
    struct.pack_into("<IBBHQQ", data, 0x418, sections.index(b"c_discount"), 0x12, 0, 1, base+0x1040, 4)
    # Modern builds locate the Go text through moduledata even when the
    # optional PC header address is zero. Go 1.18 carries both addresses.
    text = base+0x1000
    magic = 0xfffffff1 if modern else 0xfffffff0
    offsets = (0x60, 0xe0, 0xe8, 0x100, 0x140)
    struct.pack_into("<II8Q", data, 0x1000, magic, 0x08010000, 3, 1, 0 if modern else text, *offsets)
    names = b"main.invoice\0main.(*Order).Tax\0billing/order.Subtotal\0"
    data[0x1060:0x1060+len(names)] = names
    for i, (start, length, name) in enumerate(((0, 6, b"main.invoice"), (32, 5, b"main.(*Order).Tax"),
                                               (48, 6, b"billing/order.Subtotal"))):
        pos = 0x20+i*0x30
        struct.pack_into("<II", data, 0x1140+8*i, start, pos)
        pc = 1+9*i
        struct.pack_into("<7I", data, 0x1140+pos, start, names.index(name), 0, 0, pc, pc+3, pc+6)
        data[0x1100+pc:0x1100+pc+9] = bytes([2, length, 0, 4, length, 0, 6, length, 0])
    struct.pack_into("<I", data, 0x1158, 54)
    table = base+0x2000
    module = [table]
    for i, at in enumerate(offsets):
        length = (offsets+(0x300,))[i+1]-at
        module.extend((table+at, length, length))
    module.extend((table+offsets[-1], 4, 4, 0, text, text+54, text, text+54))
    struct.pack_into("<24Q", data, 0x1400 if modern else 0x1420, *module)
    return data


def check(exe, root):
    path = root/"orders"

    def run(data, *commands):
        path.write_bytes(data)
        out = subprocess.check_output([exe, path, "--session"], timeout=15,
                                      input=("\n".join(commands)+"\n").encode())
        return list(map(json.loads, out.splitlines()))

    target = "main.(*Order).Tax"
    for modern in (True, False):
        site, calls, body, inside, other = run(fixture(modern), "asm sym:"+target+" 1",
            "calls main.invoice", "explain main.invoice", "function-asm 1021", "asm billing/order.Subtotal 1")
        assert site["lines"][0]["rva"] == 0x1020 and other["lines"][0]["rva"] == 0x1030
        assert calls["lines"][0]["text"] == target and "+0x1020 -> "+target in str(body), body
        assert [r["rva"] for r in inside["lines"]] == [0x1020, 0x1024]
        assert "inferred extent" not in inside["scope"]

        # Only the Go ranges have register-based field origins. The two
        # consecutive results must not be replaced by a single C return.
        data = fixture(modern)
        data[0x220:0x225] = bytes.fromhex("48 8b 48 08 c3")
        data[0x230:0x236] = bytes.fromhex("48 89 c8 89 d3 c3")
        data[0x240:0x244] = bytes.fromhex("8d 47 07 c3")
        fields, method, pair, first, fourth, c = run(data, "fields 1020", "decompile 1020",
            "decompile 1030", "origin 1024,rcx", "origin 1030,rdi", "origin 1040,rdi")
        assert "entry.rax+0x8 read64" in str(fields) and "Go registers" in fields["scope"], fields
        assert "entry rax" in str(first) and "entry rdi" in str(fourth), (first,fourth)
        assert "SysV integer arg1" in str(c), c
        assert "rax = rcx;" in str(pair) and "ebx = edx;" in str(pair) and "ret();" in str(pair), pair
        for item in (fields, method, pair, first, fourth):
            assert all(word not in str(item) for word in ("SysV", "Win64", "arg1", "result?", "return ")), item

        data[0x230:0x236] = bytes.fromhex("48 8b 7f 18 90 c3")
        method, fields = run(data, "explain 1030", "fields 1030")
        assert "arg1" not in str(method) and "entry.rdi+0x18 read64" in str(fields), (method,fields)

    # Independently corrupt the module, function directory, record,
    # stack/line agreement, program encoding and name terminator boundary.
    for at, fmt, value in ((0x1408, "Q", 0), (0x14b0, "Q", 0x401001), (0x1148, "I", 0),
                           (0x1190, "I", 33), (0x1194, "I", 14), (0x1111, "B", 4),
                           (0x110b, "B", 17), (0x110a, "I", 0xffffffff), (0x11c4, "I", 13)):
        data = fixture(True)
        struct.pack_into("<"+fmt, data, at, value)
        rejected, raw = run(data, "asm sym:"+target+" 1", "asm 1020 1")
        assert "error" in rejected and raw["lines"][0]["rva"] == 0x1020, (at, rejected)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(sys.argv[1]).resolve(), Path(tmp))
    print("[PASS] Go ELF module identity, method names and precise PC ranges")
