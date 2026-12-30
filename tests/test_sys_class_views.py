"""Conditional RTTI hypotheses must not become unconditional transfers."""
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile


def elf_fixture(*, reg=7, call=False, variant="", relative=False):
    data = bytearray(0x4000)
    data[:7] = b"\x7fELF\x02\x01\x01"
    segments = [(1, 4, 0, 0x1000), (1, 5, 0x1000, 0x200), (1, 4, 0x2000, 0x1000),
                (1, 6, 0x3000, 0x1000), (2, 6, 0x3800, 128)]
    if variant != "writable":
        segments.append((0x6474E552, 4, 0x3000, 0x1000 if variant != "short" else 0xf00))
    struct.pack_into("<HHIQQQIHHHHHH", data, 16, 3, 62, 1, 0x1000, 64, 0, 0, 64, 56, len(segments), 64, 0, 0)
    for i, (kind, flags, start, size) in enumerate(segments):
        struct.pack_into("<IIQQQQQQ", data, 64+i*56, kind, flags, start, start,
                         start, size, size, 4096 if kind == 1 else 8)
    data[0x1000:0x1007] = bytes([0x48, 0x8b, reg, 0xff, 0x50 if call else 0x60, 8, 0xc3])
    data[0x1070:0x1071] = b"\xc3"
    data[0x1080:0x1084] = bytes.fromhex("8d 46 09 c3")
    # Every word in the file-backed vtable starts as zero.
    names = bytearray(b"\0")
    def symbol(n, text, target, kind=1):
        struct.pack_into("<IBBHQQ", data, 0x2200+24*n, len(names), 0x10+kind, 0,
                         1 if target else 0, target, 8)
        names.extend(text + b"\0")
    symbol(1, b"_ZTVN10__cxxabiv117__class_type_infoE", 0)
    symbol(2, b"_ZTS5Shape", 0x20a0)
    symbol(3, b"_ZTI5Shape", 0x3100)
    symbol(4, b"_ZN5Shape3armEi", 0 if variant == "external" else 0x1080,
           10 if variant == "ifunc" else 2)
    data[0x20a0:0x20a7] = b"5Shape\0"
    writes = [(0x3100, 1, 1, 8 if variant == "vptr" else 16),
              (0x3108, 1, 2, 0), (0x3118, 1, 3, 0), (0x3120, 8, 0, 0x1070),
              (0x3128, 6 if variant == "got" else 1, 4, 0)]
    if relative:
        writes[1:3] = [(0x3108, 8, 0, 0x20a0), (0x3118, 8, 0, 0x3100)]
        writes[-1] = (0x3128, 8, 0, 0x1080)
    if variant == "overlap":
        writes.append((0x312c, 8, 0, 0x1070))
    if variant == "top":
        writes.append((0x3110, 8, 0, 0x1070))
    if variant == "alias":
        # Same unqualified spelling, different type identity and address point.
        writes.extend([(0x3140, 1, 1, 16), (0x3148, 1, 2, 0), (0x3158, 8, 0, 0x3140),
                       (0x3160, 8, 0, 0x1070), (0x3168, 8, 0, 0x1070)])
    data[0x2300:0x2300+len(names)] = names
    for i, row in enumerate(writes):
        struct.pack_into("<QIIQ", data, 0x2400+24*i, *row)
    struct.pack_into("<16Q", data, 0x3800, 5, 0x2300, 6, 0x2200, 10, len(names), 11, 24,
                     7, 0x2400, 8, 24*len(writes), 9, 24, 0, 0)
    return data


def virtual_elf(variant=""):
    data = elf_fixture()
    table = bytearray(b"\0")
    for i, (name, value) in enumerate([
            (b"_ZTVN10__cxxabiv121__vmi_class_type_infoE", 0),
            (b"_ZTS5Shape", 0x20a0), (b"_ZTI5Shape", 0x3100),
            (b"_ZN5Shape3armEi", 0x1080),
            (b"_ZTVN10__cxxabiv117__class_type_infoE", 0)], 1):
        struct.pack_into("<IBBHQQ", data, 0x2200+24*i, len(table), 0x12 if i == 4 else 0x11, 0,
                         1 if value else 0, value, 8)
        table.extend(name+b"\0")
    data[0x2300:0x2300+len(table)] = table
    struct.pack_into("<Q", data, 0x3828, len(table))
    data[0x20c0:0x20c6] = b"4Base\0"
    records = [(0x3060, 1, 5, 16), (0x3068, 8, 0, 0x20c0),
               (0x3100, 1, 1, 16), (0x3108, 1, 2, 0), (0x3118, 8, 0, 0x3060),
               (0x3208, 1, 3, 0), (0x3210, 8, 0, 0x1070), (0x3218, 8, 0, 0x1090),
               (0x3248, 1, 3, 0), (0x3250, 8, 0, 0x1070), (0x3258, 1, 4, 0)]
    data[0x1090] = 0xc3
    if variant == "relocated":
        records.append((0x31f8, 8, 0, 40))
    for i, row in enumerate(records):
        struct.pack_into("<QIIQ", data, 0x2400+24*i, *row)
    struct.pack_into("<Q", data, 0x3858, 24*len(records))
    struct.pack_into("<II", data, 0x3110, 0, 1)
    struct.pack_into("<q", data, 0x3120, -24*256+(1 if variant == "private" else 3))
    struct.pack_into("<q", data, 0x31f8, 32 if variant == "delta" else 40)
    struct.pack_into("<q", data, 0x3240, -40)
    code = bytes.fromhex({
        "index": "53 4889fb 488b07 488b40e8 4801c7 488b0403 ff5008 5b c3",
        "mix": "488b07 488b40e8 4801c6 488b06 ff6008",
        "slot": "488b07 488b40e0 4801c7 488b07 ff6008",
    }.get(variant, "488b07 488b40e8 4801c7 488b07 ff6008"))
    data[0x1000:0x1000+len(code)] = code
    return data


def virtual_pe(variant=""):
    from test_native_transfer_paths import BASE, program
    from test_native_dispatch_targets import relocations
    data = program(bytes.fromhex("488b01 48634004 4801c1 488b01 ff6008"))
    data.extend(bytes(0x200))
    struct.pack_into("<III", data, 0x98+240+40+8, 0x400, 0x2000, 0x400)
    struct.pack_into("<3Q", data, 0x468, BASE+0x2100, BASE+0x1070, BASE+0x1080)
    struct.pack_into("<6I", data, 0x500, 1, 40, 0, 0x2180, 0x2120, 0x2100)
    struct.pack_into("<4I", data, 0x520, 0, 2, 2, 0x2130)
    struct.pack_into("<2I", data, 0x530, 0x2140, 0x2160)
    struct.pack_into("<7I", data, 0x540, 0x2180, 1, 0, 0xffffffff, 0, 0x40, 0x2120)
    struct.pack_into("<6I", data, 0x560, 0x21b0, 0, 0, 0, 8 if variant == "slot" else 4,
                     0x11 if variant == "private" else 0x10)
    struct.pack_into("<QQ24s", data, 0x580, BASE+0x2220, 0, b".?AUShape@@")
    struct.pack_into("<QQ24s", data, 0x5b0, BASE+0x2220, 0, b".?AUBase@@")
    cells = [0x68, 0x70, 0x78, 0x180, 0x1b0]
    if variant == "sibling":
        struct.pack_into("<6I", data, 0x600, 1, 56, 0, 0x2180, 0x2120, 0x2200)
        struct.pack_into("<3Q", data, 0x638, BASE+0x2200, BASE+0x1090, BASE+0x10a0)
        cells += [0x238, 0x240, 0x248]
    relocations(data, *cells)
    return data


def class_layout(*, split=False, virtual=False, variant=""):
    # Both bases use the same field name. The two physical subobjects
    # must not collapse, even if they share a dynamic virtual base.
    from test_native_debug import with_elf, named_function, u32
    table = bytearray()

    def tag(code, kind, children, *attrs):
        table.extend((code, kind, children, *attrs, 0, 0))

    tag(1, 0x11, 1, 0x11, 1, 0x12, 6)
    tag(2, 0x24, 0, 0x0b, 11, 0x3e, 11)
    tag(3, 0x13, 1, 3, 8, 0x0b, 11)
    tag(4, 0x0d, 0, 3, 8, 0x49, 19, 0x38, 11)
    tag(5, 0x0f, 0, 0x49, 19)
    tag(6, 0x2e, 1, 3, 8, 0x49, 19, *([0x55, 23] if split else [0x11, 1, 0x12, 6]))
    tag(7, 5, 0, 3, 8, 0x49, 19)
    tag(8, 0x1c, 0, 0x49, 19, 0x38, 11)
    tag(9, 0x0d, 0, 3, 8, 0x49, 19, 0x38, 11, 0x34, 25)
    tag(10, 0x15, 0)
    tag(11, 0x1c, 0, 0x49, 19, 0x38, 24, 0x4c, 11)
    table.append(0)
    raw = bytearray(struct.pack("<IHBBIBQI", 0, 5, 1, 8, 0, 1, 0x401000, 0x80))
    scalar = len(raw)
    raw.extend([2, 4, 7])
    fn = len(raw)
    raw += b"\x0a\x05" + u32(fn)
    vt = len(raw)
    raw += b"\x05" + u32(fn+1)
    common = len(raw)
    raw += b"\x03Shared\0\x08\x04other\0" + u32(scalar) + b"\0\0"
    parents = []
    for i, name in enumerate([b"Red", b"Blue"]):
        parents.append(len(raw))
        raw += b"\x03" + name + b"\0" + bytes([24 if virtual else 16])
        if virtual:
            slot = bytes.fromhex("12 06 10 18 1c 06 22" if i else "12 06 48 1c 06 22")
            if variant == "expr":
                slot = slot[:-1] + b"\x23"
            raw += b"\x0b" + u32(common) + bytes([len(slot)]) + slot + bytes([variant != "static"])
        raw += b"\x09_vptr." + name + b"\0" + u32(vt) + b"\0"
        raw += b"\x04value\0" + u32(scalar) + b"\x08\0"
    record = len(raw)
    raw += b"\x03Blend\0" + bytes([48 if virtual else 40])
    raw += b"\x08" + u32(parents[0]) + b"\0"
    raw += b"\x08" + u32(parents[variant != "dup"]) + bytes([8 if variant == "overlap" else 16])
    raw += b"\x04counter\0" + u32(scalar) + b"\x20\0"
    pointer = len(raw)
    raw += b"\x05" + u32(record)
    code = bytes.fromhex("8b4708 034718 034720 c3")
    raw += b"\x06score\0" + u32(scalar)
    raw += u32(12) if split else struct.pack("<QI", 0x401020, len(code))
    raw += b"\x07p\0" + u32(pointer) + b"\0\0"
    raw[:4] = u32(len(raw)-4)
    sections = {".debug_info": raw, ".debug_abbrev": table}
    if split:
        # A cold range comes first physically. The signature belongs
        # only to the address identified by the matching function symbol.
        spans = [(0x401010, 2), (0x401020, len(code))]
        if variant == "ranges":
            spans[0] = (0x40101f, 2)
        body = b"".join(struct.pack("<BQB", 7, start, n) for start, n in spans) + b"\0"
        sections[".debug_rnglists"] = struct.pack("<IHBBI", len(body)+8, 5, 8, 0, 0) + body
    data = with_elf(sections)
    data[0x220:0x220+len(code)] = code
    return named_function(data, b"other\0" if variant == "symbol" else b"score\0", len(code))


def check_layout(exe, path):
    from test_native_callsite import run, text
    for split in (False, True):
        for virtual in (False, True):
            path.write_bytes(class_layout(split=split, virtual=virtual))
            fields, view, cold, again = run(exe, path, [
                "fields 0x1020", "explain 0x1020", "explain 0x1010", "fields 0x1020"])
            assert fields == again and "DWARF" in fields["scope"] and "DWARF" in view["scope"], (fields, view)
            assert "Red.value" in text(fields) and "Blue.value" in text(fields), fields
            assert "p->counter" in text(fields) and "other" not in text(fields), fields
            assert "score" not in str(cold), cold
    for variant in ("dup", "overlap", "ranges", "expr", "static", "symbol"):
        path.write_bytes(class_layout(virtual=True, split=True, variant=variant))
        view, = run(exe, path, ["fields 0x1020"])
        assert "DWARF" not in view.get("scope", ""), (variant, view)


def check(exe, root):
    check_layout(exe, root / "layout.so")
    path, project = root / "sample.bin", root / "sample.types"

    def ask(data, prototype=None):
        path.write_bytes(data)
        cmd = [exe, path, "--json=v1", "--session=full", "--gpu=off", "--source-map"]
        if prototype:
            project.write_text("1000 i32 draw(" + prototype + ")\n", encoding="utf-8")
            cmd.append("--project=" + str(project))
        proc = subprocess.run(cmd, env=dict(os.environ, DFA_CACHE=str(root / "cache")), timeout=30,
                              input=b"explain 1000[*]\nexplain 1003[*]\nexplain 1000\n"
                                    b"explain 1003[0x3120]\nxref 1080\nexplain 1000[*]\n", capture_output=True)
        assert proc.returncode == 0, (proc.stdout[:300], proc.stderr)
        rows = list(map(json.loads, proc.stdout.splitlines()))
        assert len(rows) == 6 and rows[0] == rows[-1], rows
        assert not any(r["rva"] == 0x1003 and r["text"].startswith("indirect")
                       for r in rows[4].get("lines", [])), rows[4]
        return rows[:4]

    for reg, decl in ((7, "Shape* x"), (6, "i32 a, Shape& x"), (2, "u32 a, i32 b, Shape* x")):
        for call in (False, True):
            for relative in (False, True):
                data = elf_fixture(reg=reg, call=call, relative=relative)
                page, site, view, target = ask(data, decl)
                for item in (page, site):
                    assert [v["rva"] for v in item.get("lines", [])] == [0x1080], item
                    assert "Shape" in item["lines"][0]["text"], item
                assert "locally bound" in page["lines"][0]["text"], page
                assert "local ELF" in site["scope"] and "local ELF" in target.get("scope", ""), (site, target)
                assert "locally bound" in str(view), view
    for variant in ("external", "ifunc", "got", "overlap", "top", "alias", "vptr", "writable", "short"):
        page, site, _, _ = ask(elf_fixture(variant=variant), "Shape* x")
        assert "error" in page and "error" in site, (variant, page, site)
    for decl in (None, "Texture* x", "i32 a, Shape* x"):
        page, site, _, _ = ask(elf_fixture(), decl)
        assert "error" in page and "error" in site, (decl, page, site)

    for data in (virtual_pe(), virtual_elf(), virtual_elf("index")):
        page, _, _, _ = ask(data, "Shape* x")
        assert [r["rva"] for r in page.get("lines", [])] == [0x1080], page
        assert "Shape@+0x28" in page["lines"][0]["text"], page
    for builder, issues in [(virtual_elf, ("delta", "private", "relocated", "mix", "slot")),
                            (virtual_pe, ("private", "slot", "sibling"))]:
        for issue in issues:
            page, _, _, _ = ask(builder(issue), "Shape* x")
            assert "error" in page, (issue, page)

    # The optimized hot branch is the implementation, not the address
    # of the local method. GLOB_DAT is evidence for a comparison only.
    code = (bytes.fromhex("48 8b 07 48 8b 40 08 48 3b 05") +
            struct.pack("<i", 0x3130-0x100e) + bytes.fromhex("75 04 8d 46 09 c3 ff e0"))
    for unknown in (False, True):
        guarded = elf_fixture()
        guarded[0x1000:0x1000+len(code)] = code
        if not unknown:
            struct.pack_into("<QIIQ", guarded, 0x2400+24*5, 0x3130, 6, 4, 0)
            struct.pack_into("<Q", guarded, 0x3800+11*8, 24*6)
        page, _, view, _ = ask(guarded, "Shape* x, i32 v")
        if unknown:
            assert "error" in page and "if Shape" not in str(view), (page, view)
        else:
            assert [r["rva"] for r in page["lines"]] == [0x1010], page
            assert "inline at +0x100e" in str(page) and "locally bound" in str(page), page


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as temp:
        check(Path(sys.argv[1]).resolve(), Path(temp))
