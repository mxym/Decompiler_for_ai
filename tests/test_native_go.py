"""Known Go runtime metadata for an invoice caller, method and helper."""
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

from test_native_elf import image
from test_native_query import image as pe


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


def windows(modern, unwind=0):
    # PE has no named .gopclntab. The Go module itself points at the
    # relevant span in .rdata. The Windows entry is optional for a leaf.
    src = fixture(modern)
    data = pe()
    data.extend(bytes(0xa00-len(data)))
    struct.pack_into("<H", data, 0x86, 3)
    struct.pack_into("<Q", data, 0x98+24, 0x400000)
    struct.pack_into("<I", data, 0x98+56, 0x4000)
    sh = 0x98+240
    struct.pack_into("<IIII", data, sh+48, 0x400, 0x2000, 0x400, 0x400)
    struct.pack_into("<8s4I", data, sh+80, b".data", 0x200, 0x3000, 0x200, 0x800)
    struct.pack_into("<I", data, sh+116, 0xc0000040)
    data[0x200:0x280] = src[0x200:0x280]
    data[0x400:0x700] = src[0x1000:0x1300]
    data[0x800:0x810] = b"\xff Go buildinf:\x08\x02"
    module = 0x1400 if modern else 0x1420
    data[0x880:0x940] = src[module:module+192]
    if unwind:
        struct.pack_into("<II", data, 0x98+136, 0x2300, 12)
        struct.pack_into("<III", data, 0x700, 0x1020, unwind, 0)
    return data


def retry_body(pe_file, save="48 89 44 24 08", restore="48 8b 44 24 08",
               hot="48 8b 40 08 c3", helper=b"runtime.morestack_noctxt"):
    data = windows(True) if pe_file else fixture(True)
    table = 0x400 if pe_file else 0x1000
    hot = bytes.fromhex(hot)
    code = bytes.fromhex("49 3b 66 10 76")+bytes([len(hot)])+hot+bytes.fromhex(save)
    code += b"\xe8"+struct.pack("<i", 32-len(code)-5)+bytes.fromhex(restore)
    code += b"\xeb"+struct.pack("b", -len(code)-2)
    assert len(code) <= 32
    data[0x200:0x200+len(code)] = code
    for at in (0x102, 0x105, 0x108):
        data[table+at] = len(code)
    names = b"main.invoice\0"+helper+b"\0billing/order.Subtotal\0"
    data[table+0x60:table+0x60+len(names)] = names
    struct.pack_into("<I", data, table+0x1c4, names.index(b"billing/"))
    return data


def check(exe, root):
    path = root/"orders"

    def run(data, *commands):
        path.write_bytes(data)
        out = subprocess.check_output([exe, path, "--json=v1", "--session=full"], timeout=15,
                                      input=("\n".join(commands)+"\n").encode())
        return list(map(json.loads, out.splitlines()))

    target = "main.(*Order).Tax"
    for modern in (True, False):
        site, calls, body, inside, other = run(fixture(modern), "asm sym:"+target+" 1",
            "calls main.invoice", "explain main.invoice", "asm func:1021", "asm billing/order.Subtotal 1")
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
        fields, method, pair, first, fourth, c = run(data, "fields 1020", "explain detail=full 1020",
            "explain detail=full 1030", "origin 1024,rcx", "origin 1030,rdi", "origin 1040,rdi")
        assert "entry.rax+0x8 read64" in str(fields) and "Go registers" in fields["scope"], fields
        assert "entry rax" in str(first) and "entry rdi" in str(fourth), (first,fourth)
        assert "SysV integer arg1" in str(c), c
        assert "rax = rcx;" in str(pair) and "ebx = edx;" in str(pair) and "ret();" in str(pair), pair
        for item in (fields, method, pair, first, fourth):
            assert all(word not in str(item) for word in ("SysV", "Win64", "arg1", "result?", "return ")), item

        data[0x230:0x236] = bytes.fromhex("48 8b 7f 18 90 c3")
        method, fields = run(data, "explain 1030", "fields 1030")
        assert "arg1" not in str(method) and "entry.rdi+0x18 read64" in str(fields), (method,fields)

    for pe_file in (False, True):
        data = retry_body(pe_file)
        raw, fields, short, page, site, full, again = run(data, "explain detail=full 1000", "fields 1000",
            "explain 1000", "explain 1000 1 1", "asm @1 1", "asm func:1000", "explain detail=full 1000")
        assert "entry.rax+0x8 read64" in str(fields), fields
        assert "save rax @rsp+8" in str(short) and "goto L1000" in str(short), short
        assert "runtime.morestack_noctxt" in str(short) and "restore" in str(short), short
        assert "goto L100b" in str(short) and "L100b: save rax" in str(short), short
        assert page["lines"][0]["rva"] == site["lines"][0]["rva"] == 0x1006, page
        assert raw == again and "save rax" not in str(raw), (raw, again)
        assert [r["rva"] for r in full["lines"]] == [0x1000, 0x1004, 0x1006, 0x100a,
                                                       0x100b, 0x1010, 0x1015, 0x101a], full
        second, result, cold, save = run(data, "explain 1000", "fields 1000", "explain 1000 1 3", "asm @1 1")
        assert second == short and result == fields, (second, result)
        assert cold["lines"][0]["rva"] == save["lines"][0]["rva"] == 0x100b, cold

    # Do not assume a whole pointer survived a narrow spill, mismatched
    # source, different slot, other callee, extra entry or fall-through.
    for options in (dict(save="89 44 24 08", restore="8b 44 24 08"),
                    dict(restore="48 8b 44 24 10"), dict(restore="48 8b 5c 24 08"),
                    dict(save="48 89 5c 24 08", restore="48 8b 5c 24 08"),
                    dict(hot="48 8b 40 08 75 01 c3"), dict(hot="48 8b 40 08 90"),
                    dict(helper=b"main.custom")):
        short, fields = run(retry_body(False, **options), "explain 1000", "fields 1000")
        assert "save rax" not in str(short) and "entry.rax" not in str(fields), (options, short, fields)

    # Independently corrupt the module, function directory, record,
    # stack/line agreement, program encoding and name terminator boundary.
    for at, fmt, value in ((0x1408, "Q", 0), (0x14b0, "Q", 0x401001), (0x1148, "I", 0),
                           (0x1190, "I", 33), (0x1194, "I", 14), (0x1111, "B", 4),
                           (0x110b, "B", 17), (0x110a, "I", 0xffffffff), (0x11c4, "I", 13)):
        data = fixture(True)
        struct.pack_into("<"+fmt, data, at, value)
        rejected, raw = run(data, "asm sym:"+target+" 1", "asm 1020 1")
        assert "error" in rejected and raw["lines"][0]["rva"] == 0x1020, (at, rejected)

    for modern, end in ((False, 0), (True, 0x1025)):
        site, inside, refs, body = run(windows(modern, end), "asm sym:"+target+" 1",
            "asm func:1021", "xref 1020", "explain main.invoice")
        assert site["lines"][0]["rva"] == 0x1020 and inside["lines"][0]["rva"] == 0x1020
        assert {r["rva"] for r in refs["lines"]} == {0x1000, 0x1030}, refs
        assert "+0x1020 -> "+target in str(body) and "Win64 arg" not in str(body), body

    # A mismatched Windows extent, an absent marker or a pointer outside
    # the declared read-only section cannot authorize a Go name.
    for at, value in ((0x704, 0x1024), (0x800, 0), (0x880, 0x401000), (0x8f0, 0x2000)):
        data = windows(True, 0x1025)
        struct.pack_into("<I", data, at, value)
        rejected, raw = run(data, "asm sym:"+target+" 1", "asm 1020 1")
        assert "error" in rejected and raw["lines"][0]["rva"] == 0x1020, (at, rejected)

    # Independent, interleaved Windows records still have exact ownership.
    # Reject an overlap even when the Go record by itself looks consistent.
    data = windows(True, 0x1025)
    struct.pack_into("<I", data, 0x98+140, 24)
    struct.pack_into("<III", data, 0x70c, 0x1000, 0x1006, 0)
    site, = run(data, "asm sym:"+target+" 1")
    assert site["lines"][0]["rva"] == 0x1020
    struct.pack_into("<I", data, 0x710, 0x1021)
    rejected, = run(data, "asm sym:"+target+" 1")
    assert "error" in rejected, rejected


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(sys.argv[1]).resolve(), Path(tmp))
    print("[PASS] Go ELF and PE module identity, method names and precise PC ranges")
