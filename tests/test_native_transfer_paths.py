"""Function pointer and callback table proofs. PE fixtures are never executed."""
import json
from itertools import permutations
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

from test_native_query import image, program as pe_functions

BASE = 0x140000000


def program(code, base=BASE):
    data = image()
    data[0x200:] = bytes(0x400)
    struct.pack_into("<Q", data, 0x98 + 24, base)
    struct.pack_into("<II", data, 0x98 + 136, 0x20e0, 12)
    struct.pack_into("<III", data, 0x4e0, 0x1000, 0x1050, 0)
    data[0x200:0x200 + len(code)] = code
    for target in (0x1080, 0x1090, 0x10a0):
        data[target - 0xe00] = 0xc3
    # const Printer -> operations -> callback at offset 24.
    struct.pack_into("<Q", data, 0x408, base + 0x2020)
    struct.pack_into("<Q", data, 0x420, base + 0x2040)
    struct.pack_into("<Q", data, 0x458, base + 0x1080)
    return data


def run(exe, root):
    # Equal-length copies of the same two-path callback selector used to
    # change their origin order when two distinct RVAs shared a hash bucket.
    def selector(width, gap):
        left = bytes.fromhex("48 89 c8") + b"\x90" * width
        right = bytes.fromhex("48 89 d0") + b"\x90" * (width + 1)
        return (bytes.fromhex("45 85 c0 0f 84") + struct.pack("<i", len(left) + 5 + gap) +
                left + b"\xe9" + struct.pack("<i", gap + len(right)) + b"\xcc" * gap + right + b"\xff\xe0")

    code = selector(6, 487)
    data, starts = pe_functions([code] * 8)
    path = root / "relocated-callback.exe"
    path.write_bytes(data)
    queries = "".join(f"asm func:rva:{ip:x} 40\n" for ip in starts)
    out = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"], input=queries.encode(), timeout=20)
    answers = list(map(json.loads, out.splitlines()))
    assert len(answers) == len(starts)
    assert all("unresolved indirect jump" in item["scope"] for item in answers)
    origins = {item["lines"][-1]["text"] for item in answers}
    choices = {"jmp rax ; via entry.rcx or entry.rdx", "jmp rax ; via entry.rdx or entry.rcx"}
    assert len(origins) == 1 and origins <= choices, origins

    # Two distinct arms exceed the state budget if transparent runs
    # consume a slot for every instruction. Preserve both sources.
    path.write_bytes(pe_functions([selector(1216, 0)])[0])
    out = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"],
                                  input=b"asm func:entry 4096\n", timeout=20)
    answer = json.loads(out)
    assert "unresolved indirect jump" in answer["scope"]
    assert answer["lines"][-1]["text"] in choices, answer["lines"][-1]

    # A three-way selector has one bare incoming register, a field and an
    # offset. Keep both informative expressions whichever arm arrives first.
    variants = []
    for a, b, c in permutations(map(bytes.fromhex, ("48 8d 41 30", "48 89 e8", "48 8b 42 18"))):
        variants.append(bytes.fromhex("45 85 c0 74") + bytes([len(a)+2]) + a +
                        b"\xeb" + bytes([7+len(b)+len(c)]) +
                        bytes.fromhex("45 85 c9 74") + bytes([len(b)+2]) + b +
                        b"\xeb" + bytes([len(c)]) + c + b"\xff\xe0")
    data, starts = pe_functions(variants)
    path.write_bytes(data)
    queries = "".join(f"asm func:rva:{ip:x} 32\n" for ip in starts)
    out = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"], input=queries.encode(), timeout=20)
    assert len(out.splitlines()) == len(variants)
    for answer in map(json.loads, out.splitlines()):
        last = answer["lines"][-1]["text"]
        assert "unresolved indirect jump" in answer["scope"]
        assert "entry.rcx+0x30" in last and "[entry.rdx+0x18]" in last and last.endswith(", ..."), last

    def check(name, data, site, expected, *, call=False, via=None, partial=False, condition=None):
        path = root / f"{name}.exe"
        path.write_bytes(data)
        commands = ["explain entry 128", "explain detail=full entry 128", "asm func:entry 128"]
        if call:
            commands.append("calls entry")
        targets = (0x1080, 0x1090, 0x10a0)
        commands.extend(f"xref {addr:x}" for addr in targets)
        result = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"],
                                         input=("\n".join(commands) + "\n").encode(), timeout=20)
        pages = list(map(json.loads, result.splitlines()))
        edge = "indirect-call" if call else "indirect-jump"
        for addr, page in zip(targets, pages[-3:]):
            found = [v["rva"] for v in page["lines"] if v["text"] == edge]
            assert found == ([site] if addr in expected else []), (name, hex(addr), page)
        for page in pages[:-3]:
            text = "\n".join(line["text"] for line in page["lines"])
            for addr in targets:
                shown = text
                if name.startswith("forward") or name == "compared":
                    # The producer's own literal does not prove a transfer.
                    shown = "\n".join(s.partition(" -> ")[2].partition(" ; ")[0] for s in text.splitlines())
                assert (f"+0x{addr:x}" in shown) == (addr in expected), (name, page)
            if condition:
                assert condition in text, (name, page)
            elif condition is False:
                assert " ; rax=entry." not in text and " ; rax loaded @" not in text, (name, page)
            if via is False:
                assert " @+0x" not in text, (name, page)
            elif via:
                assert f"via {via}" in text, (name, page)
            if not call:
                assert ("unresolved indirect jump" in page.get("scope", "")) == partial, (name, page)

    raw = bytes.fromhex
    # mov rcx,[rip+printer]; mov rax,[rcx]; jmp [rax+24]
    chain = raw("48 8b 0d 01 10 00 00 48 8b 01 ff 60 18")
    check("object", program(chain), 0x100a, {0x1080})
    # A dynamic array load has a verifiable source but no proven targets.
    # Both address registers can have new meanings by the time we jump.
    indexed = raw("48 8b 44 d1 18")
    for name, code, via in (
        ("scaled", indexed+raw("31 d2 48 89 f1"), "[rcx+rdx*8+0x18] @+0x1000"),
        ("copy", raw("90 49 8b 4c 01 f0 48 89 c8"), "[r9+rax-0x10] @+0x1001"),
        ("shared", indexed+raw("45 85 c0 74 03 45 89 c8 90"), "[rcx+rdx*8+0x18] @+0x1000"),
        ("partial-arm", indexed+raw("45 85 c0 74 02 b0 02 90"), False),
        ("other-arm", indexed+raw("45 85 c0 74 03 48 89 c8 90"), False),
        ("gs", b"\x65"+indexed, False),
        ("addr32", b"\x67"+indexed, False),
        ("partial", indexed+raw("b0 03"), False),
        ("truncated", indexed+raw("89 c0"), False),
        ("offset", indexed+raw("48 83 c0 08"), False),
        ("join", raw("45 85 c0 74 07")+indexed+raw("eb 05 48 8b 44 ca 08"), False),
    ):
        check("indexed-"+name, program(code+raw("ff e0")), 0x1000+len(code), set(), via=via, partial=True)
    check("indexed-call", program(indexed+raw("ff d0 c3")), 0x1005, set(), call=True, via=False)
    # An indexed memory jump exposes the address itself. Its base may
    # survive in an entry register or come from one shared earlier load.
    for name, prefix, condition in (
        ("copy", "48 89 c8 48 89 d1", "rax=entry.rcx"),
        ("join", "48 89 c8 45 85 c0 74 03 48 89 c8", "rax=entry.rcx"),
        ("saved", "48 89 cb ff d2 48 89 d8", "rax=entry.rcx (ABI)"),
        ("load", "48 8b 44 d1 18 45 85 c0 74 02 31 d2", "rax loaded @+0x1000"),
        ("different", "48 89 c8 45 85 c0 74 03 48 89 d0", False),
        ("two-loads", "48 8b 44 d1 18 45 85 c0 74 05 48 8b 44 d1 18", False),
        ("partial", "48 89 c8 b4 00", False),
        ("dword", "89 c8", False),
        ("volatile", "48 89 c8 ff d2", False),
        ("loop", "48 89 c8 85 d2 75 fc", False),
    ):
        code = raw(prefix)
        check("array-"+name, program(code+raw("ff 64 d0 18")), 0x1000+len(code), set(),
              condition=condition, partial=True)
    # Compilers often combine two pointer writes into a single vector
    # store. The selected lane, including its last full-width definition,
    # must agree in the function graph and the independent xref pass.
    pair = raw("48 8d 05 79 00 00 00 66 48 0f 6e c0 48 8d 05 7d 00 00 00 66 48 0f 6e c8")
    packed = pair + raw("66 0f 6c c1")
    stack_pair = raw("0f 11 44 24 20")
    for name, code, branch, dest in (
        ("low", packed+stack_pair, "ff 64 24 20", 0x1080),
        ("high", packed+stack_pair, "ff 64 24 28", 0x1090),
        ("call", packed+stack_pair, "ff 54 24 28 c3", 0x1090),
        ("copy", packed+raw("66 0f 6f d0 f3 0f 7f 54 24 20"), "ff 64 24 28", 0x1090),
        ("member", packed+raw("0f 11 41 10"), "ff 61 18", 0x1090),
        ("member-low", packed+raw("0f 11 41 10"), "ff 61 10", 0x1080),
        ("other-object", packed+raw("0f 11 41 10"), "ff 62 18", None),
        ("high-copy", packed+raw("66 0f 6d c0 66 48 0f 7e c0"), "ff e0", 0x1090),
        ("high-source", packed+raw("66 0f 6d c8 f3 0f 7f 4c 24 20"), "ff 64 24 28", 0x1090),
        ("high-memory", raw("66 0f 6d 05 58 10 00 00")+stack_pair, "ff 64 24 28", 0x1090),
        ("file-low", raw("0f 10 05 59 10 00 00")+stack_pair, "ff 64 24 20", 0x1080),
        ("file-high", raw("0f 10 05 59 10 00 00")+stack_pair, "ff 64 24 28", 0x1090),
        ("overlap", packed+stack_pair+raw("66 89 44 24 27"), "ff 64 24 28", None),
        ("sibling", packed+stack_pair+raw("c6 44 24 20 00"), "ff 64 24 28", 0x1090),
        ("unaligned", packed+stack_pair, "ff 64 24 24", None),
        ("overwritten", packed+raw("66 0f ef c0")+stack_pair, "ff 64 24 20", None),
        ("call-clobber", packed+raw("ff d2")+stack_pair, "ff 64 24 28", None),
        ("zero-upper", packed+raw("66 48 0f 6e c0")+stack_pair, "ff 64 24 28", None),
        ("unknown-op", packed+raw("66 0f d4 c1")+stack_pair, "ff 64 24 20", None),
    ):
        data = program(code+raw(branch))
        struct.pack_into("<QQ", data, 0x460, BASE+0x1080, BASE+0x1090)
        check("forward-packed-"+name, data, 0x1000+len(code), {dest} if dest else set(),
              partial=not dest, call=name=="call")
    # RBP may be an ordinary object pointer. Follow its defining value
    # through static loads, fields and LEAs while retaining stack aliases.
    for name, setup, expected in (
        ("from-object", "48 8b 0d 01 10 00 00 48 8b 29", {0x1080}),
        ("from-global", "48 8b 2d 19 10 00 00", {0x1080}),
        ("address", "48 8d 2d 39 10 00 00", {0x1080}),
        ("field", "48 8d 05 29 10 00 00 48 8d 68 10", {0x1080}),
        ("saved", "48 8b 0d 01 10 00 00 48 8b 29 48 89 6c 24 20 48 8b 6c 24 20", {0x1080}),
        ("unknown", "48 89 e5", set()),
        ("alias", "48 8b 2d 19 10 00 00 48 89 11", set()),
        ("partial", "48 8b 2d 19 10 00 00 66 31 ed", set()),
        ("overwrite", "48 8b 2d 19 10 00 00 89 45 1a", set()),
    ):
        code = raw(setup)
        check("forward-rbp-" + name, program(code + raw("ff 65 18")), 0x1000+len(code),
              expected, partial=not expected)
    # A long field trace needs more than the
    # inline reverse graph. Do not claim closure after running out of work.
    for length, expected in ((340, True), (2200, False)):
        data = program(b"")
        data[0x400:0x400] = bytes(0xe00)
        struct.pack_into("<I", data, 0x98+240+8, 0x1000)
        struct.pack_into("<I", data, 0x98+240+16, 0x1000)
        struct.pack_into("<I", data, 0x98+240+40+20, 0x1200)
        code = raw("48 8b 0d 01 10 00 00 48 8b 29") + b"\x90"*length + raw("ff 65 18")
        site = 0x1000+len(code)-3
        data[0x200:0x200+len(code)] = code
        data[0x1080] = 0xc3
        struct.pack_into("<Q", data, 0x1258, BASE+0x1e80)
        struct.pack_into("<I", data, 0x12e4, 0x1e81)
        path = root / f"long-field-{length}.exe"
        path.write_bytes(data)
        out = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"],
            input=b"asm func:entry 4096\nxref 1e80\n", timeout=20)
        view, refs = map(json.loads, out.splitlines())
        found = [v["rva"] for v in refs["lines"] if v["text"]=="indirect-jump"]
        assert found == ([site] if expected else []), (length, refs)
        assert ("unresolved indirect jump" in view["scope"]) != expected, (length, view["scope"])
        assert any(v["rva"]==0x1e80 for v in view["lines"]) == expected, (length, view["lines"][-2:])
    # The array base is behind a long prologue on one path and a loop
    # walks over null entries on the other. Grouping offsets while looking
    # for the base must not lose a real target far down the array.
    for padding in (0, 148):
        data = program(b"")
        code = raw("48 8d 1d f9100000") + b"\x90"*padding
        code += raw("48 8b 03 48 83 c3 08 48 85 c0 74 f4 ff e0")
        data[0x200:0x200+len(code)] = code
        data[0x3c0] = 0xc3
        struct.pack_into("<I", data, 0x98+240+8, 0x200)
        struct.pack_into("<I", data, 0x98+240+40+8, 0x200)
        struct.pack_into("<I", data, 0x4e4, 0x1000+len(code))
        struct.pack_into("<Q", data, 0x5e0, BASE+0x11c0)
        path = root / f"walk-array-{padding}.exe"
        path.write_bytes(data)
        out = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"],
            input=b"asm func:entry 512\nxref 11c0\n", timeout=20)
        view, refs = map(json.loads, out.splitlines())
        site = 0x1000+len(code)-2
        row = next(v for v in view["lines"] if v["rva"]==site)
        assert " -> +0x11c0, ?" in row["text"], (padding, row)
        assert any(v["rva"]==site and v["text"]=="indirect-jump" for v in refs["lines"]), (padding, refs)

    # A long visitor repeatedly invokes one argument. A guard at an
    # individual site or a new assignment must still override that fact.
    for change in ("argument", "overwrite", "guard", "earlier"):
        code = raw("48 89 cb") + raw("ff d3")*12 + b"\x90"*200
        if change == "earlier":
            code = raw("48 8d 0d") + struct.pack("<i", 0x11c0-0x1007) + code
        if change in ("overwrite", "guard"):
            code += raw("48 8d 1d" if change == "overwrite" else "48 8d 05") + struct.pack(
                "<i", 0x11c0-(0x1007+len(code)))
            if change == "guard":
                code += raw("48 39 c3 75 02")
        site = 0x1000+len(code)
        data = program(b"")
        dispatch = code + raw("ff d3 c3")
        data[0x200:0x200+len(dispatch)] = dispatch
        data[0x3c0] = 0xc3
        struct.pack_into("<I", data, 0x98+240+8, 0x200)
        struct.pack_into("<I", data, 0x4e4, site+3)
        path = root / f"visitor-{change}.exe"
        path.write_bytes(data)
        out = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"],
            input=b"asm func:entry 512\ncalls entry 64\nxref 11c0\n", timeout=20)
        asm, calls, refs = map(json.loads, out.splitlines())
        for page in (asm, calls):
            if change=="earlier":
                first = next(line for line in page["lines"] if line["rva"]==0x100a)
                assert " -> +0x11c0" in first["text"], first
            last = next(line for line in page["lines"] if line["rva"]==site)
            assert (" -> +0x11c0" in last["text"]) == (change in ("overwrite", "guard")), (change,last)
        assert any(line["rva"]==site and line["text"]=="indirect-call"
                   for line in refs["lines"]) == (change in ("overwrite", "guard")), (change,refs)
    check("call", program(chain[:-3] + raw("ff 50 18 c3")), 0x100a, {0x1080}, call=True)
    check("spill", program(chain[:-3] + raw("48 89 44 24 08 4c 8b 54 24 08 41 ff 62 18")),
          0x1014, {0x1080})
    check("field", program(raw("48 8d 05 39 10 00 00 48 83 c0 20 48 8d 50 f8 ff 22")),
          0x100f, {0x1080})
    check("runtime", program(raw("48 8b 01 48 8b 40 18 ff e0")), 0x1007, set(),
          via="[[entry.rcx]+0x18]", partial=True)
    # A dynamic receiver can have a known last store, including a vptr.
    store = raw("48 8d 05 79 00 00 00 48 89 41 20")
    check("forward", program(store + raw("ff 61 20")), 0x100b, {0x1080})
    check("forward-vptr", program(raw("48 8d 05 39 10 00 00 48 89 01 48 8b 11 ff 62 18")),
          0x100d, {0x1080})
    check("forward-alias", program(store + raw("48 89 32 ff 61 20")), 0x100e, set(), partial=True)
    check("forward-overlap", program(store + raw("89 41 24 ff 61 20")), 0x100e, set(), partial=True)
    write = raw("48 8d 05 79 00 00 00 48 89 05 4a 10 00 00")
    direct = write + raw("ff 25 44 10 00 00")
    loaded = write + raw("48 8b 15 43 10 00 00 ff e2")
    for label, code, site, expected in (
            ("direct", direct, 0x100e, {0x1080}),
            ("load", loaded, 0x1015, {0x1080}),
            ("blocked", write + raw("48 89 11 ff 25 41 10 00 00"), 0x1011, set()),
            ("partial", write + raw("89 0d 44 10 00 00 ff 25 3e 10 00 00"), 0x1014, set()),
            ("bypass", raw("85 c9 74 0e") + write[:3] + raw("75 00 00 00") +
             raw("48 89 05 46 10 00 00 ff 25 40 10 00 00"), 0x1012, set())):
        data = program(code)
        struct.pack_into("<I", data, 0x98 + 240 + 40 + 36, 0xc0000040)
        struct.pack_into("<Q", data, 0x458, BASE + 0x1090)
        check("forward-global-" + label, data, site, expected, partial=not expected)
    # Mutating one slot must not invalidate the entire writable section.
    def rip_ref(op, start, target):
        prefix = raw(op)
        return prefix + struct.pack("<i", target - start - len(prefix) - 4)

    # One selected RVA is a concrete transition. Adjacent dwords, even
    # valid in-function labels, do not become additional switch cases.
    for name in ("cdqe", "movsxd", "data", "unknown", "negative", "overwritten",
                 "wrong-base", "high-bit", "writable", "loader", "outside", "inside-jump", "slot", "gs"):
        table = 0x2040 if name in ("data", "writable", "loader") else 0x10c0
        code = rip_ref("4c 8d 2d", 0x1000, 4 if name=="wrong-base" else 0)
        if name!="unknown":
            code += raw("b8 ff ff ff ff" if name=="negative" else "b8 01 00 00 00")
        code += raw("89 45 18")
        code += raw("48 63 c0" if name=="movsxd" else "48 98")
        if name=="gs":
            code += b"\x65"
        code += raw("41 8b 8c 85") + struct.pack("<I", table)
        if name=="overwritten":
            code += raw("b1 02")
        code += raw("4c 01 e9")
        site = 0x1000+len(code)
        data = program(code+raw("ff e1"))
        struct.pack_into("<I", data, 0x4e4, 0x10cc)
        target = {"high-bit": 0x80001090, "outside": 0x10f0,
                  "inside-jump": site+1, "slot": table+4}.get(name, 0x1090)
        struct.pack_into("<III", data, 0x440 if table==0x2040 else 0x2c0, 0x1080, target, 0x10a0)
        if name=="writable":
            struct.pack_into("<I", data, 0x98+240+40+36, 0xc0000040)
        if name=="loader":
            struct.pack_into("<II", data, 0x98+112+12*8, table+4, 8)
        valid = name in ("cdqe", "movsxd", "data")
        expected = {0x1090} if valid else set()
        check("rva-row-"+name, data, site, expected, partial=not valid,
              via="r13+u32[r13+rax*4+0x10c0]" if name=="unknown" else None)
        path = root / f"rva-row-{name}.exe"
        commands = "".join(f"explain {site:x}[{i}] 1\n" for i in range(3))
        out = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"], input=commands.encode(), timeout=20)
        assert len(out.splitlines())==3
        for i, row in enumerate(map(json.loads, out.splitlines())):
            if valid and i==1:
                assert row["lines"][0]["rva"]==0x1090, (name, row)
            else:
                assert "error" in row, (name, row)

    # A symbolic external destination is neither a code RVA nor an unknown
    # transfer. Check the actual use separately from loading the IAT slot.
    def import_case(name, code, expected, *, unresolved=False, writable=False, delay=False, helper=b""):
        data = program(code)
        struct.pack_into("<I", data, 0x98+240+40+8, 0x200)
        if writable:
            struct.pack_into("<I", data, 0x98+240+40+36, 0xc0000040)
        if delay:
            struct.pack_into("<II", data, 0x98+216, 0x2100, 64)
            struct.pack_into("<8I", data, 0x500, 1, 0x2180, 0, 0x2160, 0x2140, 0, 0, 0)
        else:
            struct.pack_into("<II", data, 0x98+120, 0x2100, 40)
            struct.pack_into("<5I", data, 0x500, 0x2140, 0, 0, 0x2180, 0x2160)
        for offset in (0x540, 0x560):
            struct.pack_into("<3Q", data, offset, 0x2190, 0x21b0, 0)
        for offset, text in ((0x580, b"io.dll"), (0x592, b"Print"), (0x5b2, b"Flush")):
            struct.pack_into("<16s", data, offset, text)
        data[0x260:0x260+len(helper)] = helper
        path = root / f"import-{name}.exe"
        path.write_bytes(data)
        raw_pages = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"],
            input=b"asm func:entry 128\ncalls entry\nxref 2160\nxref 2168\nxref 1080\n", timeout=20)
        body, calls, first, second, local = map(json.loads, raw_pages.splitlines())
        for page, symbol in ((first, "io.dll!Print"), (second, "io.dll!Flush"), (local, "+0x1080")):
            uses = [(row["rva"], row["text"]) for row in page["lines"]
                    if row["text"].startswith(("call ", "jmp ", "indirect-"))]
            assert uses == expected.get(symbol, []), (name, symbol, page)
            for at, transfer in uses:
                for view in (body, calls) if transfer.startswith("call ") else (body,):
                    assert any(row["rva"] == at and symbol in row["text"] for row in view["lines"]), (name, view)
        assert ("unresolved indirect jump" in body.get("scope", "")) == unresolved, (name, body)
        assert ("unresolved jumps" in first["scope"]) == unresolved, (name, first)
        assert ("unresolved calls" in first["scope"]) == (name == "saved"), (name, first)
        return body, calls

    load = rip_ref("48 8b 05", 0x1000, 0x2160)
    lea = rip_ref("48 8d 05", 0x1000, 0x2160)
    printed = {"io.dll!Print": [(0x1007, "jmp io.dll!Print")]}
    import_case("tail", load + raw("ff e0"), printed)
    import_case("through-base", lea + raw("ff 20"), printed)
    import_case("copy", load + raw("49 89 c3 41 ff d3 c3"), {"io.dll!Print": [(0x100a, "call io.dll!Print")]})
    import_case("getter", rip_ref("e8", 0x1000, 0x1060) + raw("ff e0"),
                {"io.dll!Print": [(0x1005, "jmp io.dll!Print")]},
                helper=rip_ref("48 8b 05", 0x1060, 0x2160) + b"\xc3")
    select = raw("85 c9 48 0f 45 c2 ff e0")
    import_case("either", load + rip_ref("48 8b 15", 0x1007, 0x2168) + select,
                {"io.dll!Print": [(0x1014, "jmp io.dll!Print")], "io.dll!Flush": [(0x1014, "jmp io.dll!Flush")]})
    import_case("mixed", load + rip_ref("48 8d 15", 0x1007, 0x1080) + select,
                {"io.dll!Print": [(0x1014, "jmp io.dll!Print")], "+0x1080": [(0x1014, "indirect-jump")]})
    import_case("partial", load + select, {"io.dll!Print": [(0x100d, "jmp io.dll!Print")]}, unresolved=True)
    import_case("address-only", lea + raw("ff e0"), {}, unresolved=True)
    import_case("partial-write", load + raw("b0 00 ff e0"), {}, unresolved=True)
    import_case("truncated", load + raw("89 c0 ff e0"), {}, unresolved=True)
    import_case("extra-load", load + raw("ff 20"), {}, unresolved=True)
    import_case("plus-one", load + raw("48 ff c0 ff e0"), {}, unresolved=True)
    import_case("mutable", load + raw("ff e0"), {}, unresolved=True, writable=True)
    import_case("delay", load + raw("ff e0"), {}, unresolved=True, delay=True)
    # A second call can reuse the import only under the calling convention.
    saved = rip_ref("48 8b 3d", 0x1000, 0x2160)
    body, calls = import_case("saved", saved + raw("ff d7 ff d7 ff e7"),
                              {"io.dll!Print": [(0x1007, "call io.dll!Print")]}, unresolved=True)
    assert any(row["rva"] == 0x1009 and "io.dll!Print (ABI)" in row["text"] for row in calls["lines"]), calls

    def mutable(name, body, expected, *, getter=False, helper=b"", nested=b"", loaded=False,
                call=False, condition=None):
        at = 0x1000 + len(body)
        if loaded:
            body += rip_ref("48 8b 05", at, 0x2058)
        if getter:
            body += rip_ref("e8", at, 0x10b0)
            nested = rip_ref("48 8b 05", 0x10b0, 0x2058) + b"\xc3"
        site = 0x1000 + len(body)
        tail = raw("ff d0" if call else "ff e0") if loaded or getter else rip_ref(
            "ff 15" if call else "ff 25", site, 0x2058)
        data = program(body + tail + b"\xc3")
        struct.pack_into("<I", data, 0x98 + 240 + 40 + 36, 0xc0000040)
        struct.pack_into("<Q", data, 0x458, BASE + 0x10a0)
        data[0x260:0x260+len(helper)] = helper
        data[0x2b0:0x2b0+len(nested)] = nested
        check("forward-mutable-" + name, data, site, expected, partial=not expected,
              call=call, condition=condition)

    def assign(at, target):
        return rip_ref("48 8d 05", at, target) + rip_ref("48 89 05", at + 7, 0x2058)

    bss = rip_ref("48 8d 05", 0x1000, 0x1080) + rip_ref("48 89 05", 0x1007, 0x2280)
    data = program(bss + rip_ref("ff 25", 0x100e, 0x2280))
    struct.pack_into("<I", data, 0x98 + 240 + 40 + 8, 0x300)
    struct.pack_into("<I", data, 0x98 + 240 + 40 + 36, 0xc0000040)
    check("forward-bss", data, 0x100e, {0x1080})
    struct.pack_into("<II", data, 0x98 + 112 + 12*8, 0x2280, 8)
    check("forward-bss-iat", data, 0x100e, set(), partial=True)
    both = {0x1080, 0x1090}
    choose = raw("85 c9 74 10") + assign(0x1004, 0x1080) + b"\xeb\x0e" + assign(0x1014, 0x1090)
    for label, kwargs in (("join", {}), ("staged", {"loaded": True}), ("retrieve", {"getter": True}),
                          ("invoke", {"call": True})):
        mutable(label, choose, both, condition="first if ecx != 0 @+0x1000", **kwargs)
    # The same flag fact must reject the second store through a direct
    # slot, an explicit reload, and a getter. Its initializer is not live.
    forced = raw("83 c9 01 74 10") + assign(0x1005, 0x1080) + raw("eb 0e") + assign(0x1015, 0x1090)
    for how in ({}, {"loaded": True}, {"getter": True}):
        mutable("common-flags", forced, {0x1080}, **how)
    def split(prepare):
        start = 0x1000 + len(prepare)
        return prepare + raw("85 c9 74 09") + rip_ref("48 8d 05", start+4, 0x1080) + raw("eb 07") + \
            rip_ref("48 8d 05", start+13, 0x1090) + raw("ff e0")
    check("forward-if", program(split(b"")), 0x1014, both, condition="first if ecx != 0 @+0x1000")
    check("forward-if-zero", program(split(raw("31 c9"))), 0x1016, {0x1090})
    check("forward-if-one", program(split(raw("b9 01 00 00 00"))), 0x1019, {0x1080})
    cmov = rip_ref("48 8d 05", 0x1000, 0x1080) + rip_ref("48 8d 15", 0x1007, 0x1090)
    check("forward-cmov", program(cmov + raw("83 f9 05 48 0f 45 c2 ff e0")), 0x1015, both,
          condition="first if ecx == 5 @+0x100e")
    mutable("constant", raw("31 c9 85 c9 74 10") + assign(0x1006, 0x1080) +
            b"\xeb\x0e" + assign(0x1016, 0x1090), {0x1090})
    mutable("unrelated", write + rip_ref("48 89 0d", 0x100e, 0x2060) + raw("48 89 54 24 10"),
            {0x1080})
    mutable("overwrite", write + assign(0x100e, 0x1090), {0x1090})
    mutable("overlap", write + rip_ref("89 15", 0x100e, 0x2056), set())
    mutable("computed", rip_ref("48 8d 15", 0x1000, 0x1080) + rip_ref("48 8d 0d", 0x1007, 0x2050)
            + raw("48 89 51 08"), {0x1080}, loaded=True)
    setup = rip_ref("48 8d 15", 0x1000, 0x1080) + rip_ref("e8", 0x1007, 0x1060)
    setter = rip_ref("48 89 15", 0x1060, 0x2058) + b"\xc3"
    mutable("registered", setup, {0x1080}, helper=setter)
    mutable("get-registered", setup, {0x1080}, getter=True, helper=setter)
    mutable("nested", setup, {0x1080}, helper=rip_ref("e8", 0x1060, 0x10b0) + b"\xc3",
            nested=rip_ref("48 89 15", 0x10b0, 0x2058) + b"\xc3")
    optional = raw("85 c9 74 07") + rip_ref("48 89 15", 0x1064, 0x2058) + b"\xc3"
    mutable("skip", setup, set(), helper=optional)
    replace = assign(0x1000, 0x1090) + rip_ref("48 8d 15", 0x100e, 0x1080) + rip_ref("e8", 0x1015, 0x1060)
    mutable("replace", replace, both, helper=optional, condition="first if ecx != 0 @+0x1060")
    mutable("untouched", write + rip_ref("e8", 0x100e, 0x1060), {0x1080},
            helper=rip_ref("48 89 15", 0x1060, 0x2060) + b"\xc3")
    # The value is staged through another global inside the setter.
    staged = rip_ref("48 89 15", 0x1060, 0x2068) + rip_ref("48 8b 05", 0x1067, 0x2068)
    staged += rip_ref("48 89 05", 0x106e, 0x2058) + b"\xc3"
    mutable("staged-set", setup, {0x1080}, helper=staged)
    mutable("call-alias", setup, set(), helper=setter[:-1] + raw("48 89 11 c3"))
    mutable("call-overlap", setup, set(), helper=setter[:-1] + rip_ref("89 15", 0x1067, 0x205c) + b"\xc3")

    # RCX and RDX are packed in separate lanes inside the callee.
    pack_args = "66 48 0f 6e c1 66 48 0f 6e ca 66 0f 6c c1 "
    for label, handler, tail, expected in (
            ("packed", pack_args+"0f 11 41 18 c3", "ff 61 20", {0x1080}),
            ("packed-low", pack_args+"0f 11 41 18 c3", "ff 61 18", set()),
            ("packed-partial", pack_args+"0f 11 41 18 c6 41 23 00 c3", "ff 61 20", set()),
            ("packed-alias", pack_args+"0f 11 41 18 49 89 10 c3", "ff 61 20", set()),
            ("read-back", "48 89 51 08 48 8b 41 08 48 89 41 20 c3", "ff 61 20", {0x1080}),
            ("mixed-read", "48 89 51 08 44 89 41 0c 48 8b 41 08 48 89 41 20 c3", "ff 61 20", set()),
            ("adjacent", "48 89 51 20 4c 89 41 28 c3", "ff 61 20", {0x1080}),
            ("returned", "48 89 51 20 48 89 c8 c3", "ff 60 20", {0x1080}),
            ("clobbered", "48 89 51 20 48 89 d1 c3", "ff 61 20", set()),
            ("alias", "48 89 51 20 49 89 10 c3", "ff 61 20", set()),
            ("overlap", "48 89 51 20 44 89 41 24 c3", "ff 61 20", set())):
        data = program(setup + raw(tail))
        body = raw(handler)
        data[0x260:0x260+len(body)] = body
        check("forward-object-" + label, data, 0x100c, expected, partial=not expected)
    # Loading an unrelated argument between the receiver copy and the
    # call preserves identity. A partial edit of the saved register does not.
    for saved, code, expected in (
            ("copy", "48 89 cb 45 31 c0", {0x1080}),
            ("lea", "48 8d 19", {0x1080}),
            ("partial", "48 89 cb 30 db", set()),
            ("argument-changed", "48 89 cb 48 89 f1", set())):
        prefix = raw(code)
        prefix += rip_ref("48 8d 15", 0x1000+len(prefix), 0x1080)
        prefix += rip_ref("e8", 0x1000+len(prefix), 0x1060)
        data = program(prefix + raw("ff 63 20"))
        data[0x260:0x265] = raw("48 89 51 20 c3")
        check("forward-saved-" + saved, data, 0x1000+len(prefix), expected, partial=not expected)

    # A caller may hand a stack object to a helper which installs its
    # callback or vptr. Callee RSP differs by the pushed return address.
    def stack_object(label, helper, expected, *, arg="48 8d 4c 24 20",
                     tail="ff 64 24 28", target=0x1080, nested=b"", before=""):
        setup = rip_ref("48 8d 15", 0x1000, target) + raw(before) + raw(arg)
        setup += rip_ref("e8", 0x1000+len(setup), 0x1060)
        data = program(setup + raw(tail))
        body = raw(helper)
        data[0x260:0x260+len(body)] = body
        data[0x2b0:0x2b0+len(nested)] = nested
        site = 0x1000+len(setup)+len(raw(tail))-(4 if tail.endswith("ff 64 24 28") else 3)
        check("forward-frame-" + label, data, site, expected, partial=not expected)

    stack_object("packed", pack_args+"0f 11 01 c3", {0x1080})
    stack_object("packed-alias", pack_args+"0f 11 01 49 89 10 c3", set())
    stack_object("packed-unknown", pack_args+"0f 11 01 c6 41 09 00 c3", set())
    stack_object("output", "48 89 51 08 c3", {0x1080})
    stack_object("copied", "48 89 51 08 c3", {0x1080},
                 arg="4c 8d 44 24 18 4c 89 c1 48 83 c1 08")
    stack_object("nested", "48 83 ec 28 e8 47 00 00 00 48 83 c4 28 c3", {0x1080},
                 nested=raw("48 89 51 08 c3"))
    stack_object("table", "48 89 51 08 c3", {0x1080}, target=0x2040, tail="48 8b 44 24 28 ff 60 18")
    stack_object("preexisting", "48 89 11 c3", {0x1080}, before="48 89 54 24 28")
    stack_object("direct", "48 89 54 24 30 c3", {0x1080}, arg="")
    stack_object("shadow", "48 89 4c 24 08 48 8b 44 24 08 48 89 50 08 c3", {0x1080})
    stack_object("alias", "48 89 51 08 49 89 10 c3", set())
    stack_object("mixed-width", "48 89 51 08 44 89 41 0c c3", set())
    stack_object("other-field", "48 89 11 c3", set())
    stack_object("dead-copy", "48 89 51 08 c3", set(), arg="48 8d 4c 24 20 48 89 c1")
    stack_object("return-address", "48 89 14 24 48 89 51 08 c3", set())
    check("forward-copy", program(store + raw("48 89 ca ff 62 20")), 0x100e, {0x1080})
    check("compared", program(raw("48 8d 15 79 00 00 00 48 39 d0 75 02 ff e0 c3")),
          0x100c, {0x1080})
    # Two different incoming objects keep a shared read at the join.
    check("join", program(raw("48 85 c9 74 03 48 89 d1 48 8b 01 ff 60 18")),
          0x100b, set(), via="[[rcx@+0x1008]+0x18]", partial=True)
    # A known relative-table base alone proves neither index nor targets.
    check("relative", program(raw("48 8d 15 39 10 00 00 48 63 04 8a 48 01 d0 ff e0")),
          0x100e, set(), via="rdx+i32[rdx+rcx*4] @+0x1007 (rdx=+0x2040)", partial=True)
    check("overwrite", program(chain[:-3] + raw("b0 40 ff 60 18")), 0x100c, set(), partial=True)
    for slot in (0x2008, 0x2020, 0x2058):
        data = program(chain)
        struct.pack_into("<II", data, 0x98 + 112 + 12 * 8, slot, 8)
        check(f"loader-{slot}", data, 0x100a, set(), partial=True)
    data = program(chain)
    struct.pack_into("<I", data, 0x98 + 240 + 40 + 36, 0xc0000040)
    check("mutable", data, 0x100a, set(), via="[[[image+0x2008]]+0x18]", partial=True)

    # A direct getter can materialize a table or return an argument field.
    for name, getter, valid in (
        ("get-table", "f3 0f 1e fa 48 8d 05 d5 0f 00 00 c3", True),
        ("get-field", "48 8b 01 c3", True),
        ("get-then-write", "48 8b 01 31 c0 c3", False),
        ("get-stack", "48 8b 04 24 c3", False),
        ("get-no-return", "48 8b 01 cc", False),
    ):
        data = program(raw("48 8d 0d 19 10 00 00 e8 54 00 00 00 ff 60 18"))
        body = raw(getter)
        data[0x260:0x260+len(body)] = body
        check(name, data, 0x100c, {0x1080} if valid else set(), partial=not valid)
    # A factory may branch, return a field through a wrapper, or save a
    # pointer in its own frame. Exercise the same proof in xref and all views.
    def returned(name, helper, expected, prepare=b"", tail=raw("ff e0"), child=b"", **options):
        site = 0x1005 + len(prepare)
        data = program(prepare + b"\xe8" + struct.pack("<i", 0x1060 - site) + tail)
        body = raw(helper)
        assert len(body) <= 32 and len(child) <= 0x40
        data[0x260:0x260+len(body)] = body
        data[0x2b0:0x2b0+len(child)] = child
        check("forward-return-" + name, data, site, expected, **options)

    either = "85 c9 74 08 48 8d 05 15 00 00 00 c3 48 8d 05 1d 00 00 00 c3"
    unpack_arg = pack_args+"66 0f 6d c0 66 48 0f 7e c0 "
    returned("packed", unpack_arg+"c3", {0x1080}, raw("48 8d 15 79 00 00 00"))
    returned("packed-spill", pack_args+"48 83 ec 18 0f 11 04 24 48 8b 44 24 08 48 83 c4 18 c3",
             {0x1080}, raw("48 8d 15 79 00 00 00"))
    returned("packed-zero", unpack_arg+"31 c0 c3", set(), raw("48 8d 15 79 00 00 00"), partial=True)
    returned("both", either, {0x1080, 0x1090}, condition="first if ecx != 0 @+0x1060")
    returned("zero", either, {0x1090}, raw("31 c9"))
    returned("nonzero", either, {0x1080}, raw("b9 01 00 00 00"))
    returned("via-call", either, {0x1080, 0x1090}, tail=raw("ff d0 c3"), call=True)
    select = "48 8d 05 19 00 00 00 48 8d 15 22 00 00 00 85 c9 48 0f 45 c2 c3"
    returned("cmov", select, {0x1080, 0x1090}, condition="first if ecx == 0 @+0x106e")
    returned("cmov-zero", select, {0x1080}, raw("31 c9"))
    # A partially known value may still fix every consumed flag.
    # Overwriting the relevant flags must reopen the alternatives.
    for key, ins, targets in (
        ("forced-nz", "83 c9 01", {0x1090}),
        ("forced-z", "83 e1 00", {0x1080}),
        ("wrap-add", "b9 ff ff ff ff 83 c1 01", {0x1080}),
        ("wrap-sub", "b9 01 00 00 00 83 e9 01", {0x1080}),
        ("add-register", "31 c9 31 ff 01 f9", {0x1080}),
        ("new-flags", "83 c9 01 85 ff", {0x1080, 0x1090}),
    ):
        returned("cmov-" + key, select.replace("85 c9", ins), targets)
    returned("forwarded", "48 89 ca 48 8b 02 48 8b 40 18 c3", {0x1080},
             raw("48 8d 0d 19 10 00 00"))
    returned("spill", "48 83 ec 28 48 89 0c 24 48 8b 14 24 48 8b 02 48 83 c4 28 c3",
             {0x1080}, raw("48 8d 0d 19 10 00 00"), raw("ff 60 18"))
    returned("argument", "48 8b 44 24 28 c3", {0x1080},
             raw("48 8d 05 79 00 00 00 48 89 44 24 20"))
    returned("nested", "53 48 89 cb e8 47 00 00 00 5b c3", {0x1080},
             raw("48 8d 0d 19 10 00 00"), child=raw("48 8b 03 48 8b 40 18 c3"))
    # The second child path resumes with its own flags, return PC and
    # saved RBX. A bad frame on either feasible path must veto the result.
    nested = "53 e8 4a 00 00 00 5b c3"
    child = (rip_ref("48 8d 05", 0x10b0, 0x1080) + rip_ref("48 8d 15", 0x10b7, 0x1090) +
             raw("85 c9 48 0f 45 c2 75 01 c3 c3"))
    returned("nested-forks", nested, both, child=child)
    bad_fall = child[:-4] + raw("75 01 53 c3")
    returned("nested-bad-frame", nested, set(), child=bad_fall, partial=True)
    returned("nested-unreachable", nested, {0x1090}, raw("b9 01 00 00 00"), child=bad_fall)
    returned("tail", "e9 4b 00 00 00", {0x1080}, child=raw("48 8d 05 c9 ff ff ff c3"))
    for name, helper in (
        ("cycle", "eb fe"),
        ("recursive", "e8 fb ff ff ff c3"),
        ("arbitrary-store", "48 89 11 48 8d 05 16 00 00 00 c3"),
        ("broken-stack", "53 48 8d 05 18 00 00 00 c3"),
        ("unknown-exit", "85 c9 74 08 48 8d 05 15 00 00 00 c3 ff e2"),
        ("narrow-write", "48 8d 05 19 00 00 00 b0 90 c3"),
    ):
        returned(name, helper, set(), partial=True)

    # Complementary conditional moves always initialize RAX, even with
    # unknown ECX. There is no third path that keeps its entry value.
    returned("complementary", "85 c9 48 0f 45 c2 49 0f 44 c0 c3", {0x1080, 0x1090},
             raw("48 8d 15 79 00 00 00 4c 8d 05 82 00 00 00"))

    def callback(name, setup, wrapper, expected, child=b"", *, offsets=False, iat=0, writable=False):
        code = raw(setup)
        data = program(code + b"\xe8" + struct.pack("<i", 0x5b - len(code)) + b"\xc3")
        body = raw(wrapper)
        data[0x260:0x260+len(body)] = body
        data[0x2b0:0x2b0+len(child)] = child
        if writable:
            struct.pack_into("<I", data, 0x98 + 240 + 40 + 36, 0xc0000040)
        if offsets:
            struct.pack_into("<ii", data, 0x440, 0x1080-0x2040, 0x1090-0x2040)
        if iat:
            struct.pack_into("<II", data, 0x98 + 112 + 12 * 8, iat, 8)
        path = root / f"callback-{name}.exe"
        path.write_bytes(data)
        result = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"],
                                         input=b"calls entry\nxref 1080\nxref 1090\n", timeout=20)
        page, *refs = map(json.loads, result.splitlines())
        assert len(page["lines"]) == 1, (name, page)
        assert page["lines"][0]["text"] == "+0x1060" + expected, (name, page)
        for ref in refs:
            assert not any(v["text"].startswith("indirect-") for v in ref["lines"]), (name, ref)

    argument = "48 8d 15 79 00 00 00"
    callback("packed", argument, unpack_arg+"ff e0", " ; +0x1077 -> +0x1080")
    callback("packed-replaced", argument, unpack_arg+"31 c0 ff e0", "")
    callback("stored", write.hex(), "ff 25 f2 0f 00 00", " ; +0x1060 -> +0x1080", writable=True)
    callback("initial-only", "", "ff 25 f2 0f 00 00", "", writable=True)
    callback("tail", argument, "48 89 d0 ff e0", " ; +0x1063 -> +0x1080")
    callback("object", "48 8d 0d 19 10 00 00", "48 8b 01 ff 50 18 c3", " ; +0x1063 -> +0x1080")
    callback("stack", argument + " 48 89 54 24 20", "ff 64 24 28", " ; +0x1060 -> +0x1080")
    callback("via-wrapper", argument, "48 89 d1 e9 48 00 00 00", " ; +0x10b0 -> +0x1080", raw("ff e1"))
    guarded = "85 c9 74 02 ff e2 c3"
    callback("guard", argument, guarded, " ; if reached +0x1064 -> +0x1080")
    callback("skip", argument + " 31 c9", guarded, "")
    callback("two", argument + " e8 54 00 00 00 48 8d 15 7d 00 00 00", "ff e2",
             " x2 ; at +0x1007 +0x1060 -> +0x1080 ; at +0x1013 +0x1060 -> +0x1090")
    callback("same", argument + " e8 54 00 00 00 48 8d 15 6d 00 00 00", "ff e2",
             " x2 ; at +0x1007, +0x1013 +0x1060 -> +0x1080")
    callback("missing-arm", argument, "85 c9 74 03 48 89 ca ff e2", "")
    callback("clobber", argument + " 31 d2", "ff e2", "")

    # Two calls to the very same wrapper bind two different callbacks.
    # Their destination is a separate function, not a fragment of the wrapper.
    def bindings(name, *cmds):
        path = root / f"callback-{name}.exe"
        result = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"],
            input=("\n".join(cmds)+"\n").encode(), timeout=20)
        return list(map(json.loads, result.splitlines()))

    # Visit the last group first and cross an indirect call with next.
    # A branch bypasses the second setup. Its caller must stay unresolved
    # even after resolving the other two wrappers via the same register.
    code = bytearray()
    for i, (wrapper, target) in enumerate(((0x1060, 0x1080), (0x1064, 0x1090),
                                           (0x1068, 0x10a0), (0x1060, 0x1090))):
        if i == 1:
            code += raw("ff d3 85 c9 74 07")
        code += rip_ref("48 8d 15", 0x1000+len(code), target)
        code += rip_ref("e8", 0x1000+len(code), wrapper)
    data = program(code+b"\xc3")
    for offset in (0x260, 0x264, 0x268):
        data[offset:offset+2] = raw("ff e2")
    (root / "callback-pages.exe").write_bytes(data)
    whole, = bindings("pages", "calls entry")
    assert [r["text"] for r in whole["lines"]] == [
        "+0x1060 x2 ; at +0x1007 +0x1060 -> +0x1080 ; at +0x1031 +0x1060 -> +0x1090",
        "call rbx", "+0x1064", "+0x1068 ; +0x1068 -> +0x10a0",
    ], whole
    for prefix in ([], ["explain entry"]):
        *_, last, first, indirect, skipped, again, missing, known = bindings("pages", *prefix,
            "calls entry 1 3", "calls entry 1", "next", "next", "calls entry",
            "explain 1019[*]", "explain 1025[*]")
        assert whole == again and not last["limited"]
        assert [p["lines"][0] for p in (first, indirect, skipped, last)] == whole["lines"]
        assert missing.get("error") and known["lines"] == [{"rva": 0x10a0, "text": "callback"}]

    first, one, second, two, wrong1, wrong2, bare = bindings("two",
        "explain 1007[*]", "explain 1007[0x1080]", "explain 1013[*]", "explain detail=full 1013[0x1090]",
        "explain 1007[0x1090]", "explain 1013[0x1080]", "explain 1060[*]")
    for page, opened, call, target in ((first, one, 0x1007, 0x1080), (second, two, 0x1013, 0x1090)):
        assert [r["rva"] for r in page["lines"]] == [target], page
        assert opened["lines"][0]["rva"] == target, opened
        assert f"call +0x{call:x} via +0x1060" in opened["scope"] and "fragment" not in opened["scope"], opened
    assert all("error" in page for page in (wrong1, wrong2))
    assert [r["rva"] for r in bare["lines"]] == [0x1080, 0x1090], bare
    assert [r["text"] for r in bare["lines"]] == ["call +0x1007", "call +0x1013"], bare
    opened, wrong, page, more, again = bindings("two", "explain 1060[0x1090]", "explain 1060[0x10a0]",
                                              "explain 1060[*] 1", "next", "explain 1060")
    assert opened["lines"][0]["rva"] == 0x1090 and "call +0x1013" in opened["scope"], opened
    assert "error" in wrong and page["lines"]+more["lines"] == bare["lines"], (wrong, page, more)
    assert "unresolved indirect jump" in again["scope"], again
    for name, call, jump in (("guard", 0x1007, 0x1064), ("object", 0x1007, 0x1063),
                             ("stack", 0x100c, 0x1060), ("via-wrapper", 0x1007, 0x10b0)):
        page, opened = bindings(name, f"explain {call:x}[*]", f"explain {call:x}[0x1080]")
        assert [r["rva"] for r in page["lines"]] == [0x1080], (name, page)
        assert f"via +0x{jump:x}" in opened["scope"] and ("if reached" in opened["scope"]) == (name == "guard"), opened
    for name, call in (("skip", 0x1009), ("clobber", 0x1009), ("missing-arm", 0x1007)):
        assert "error" in bindings(name, f"explain {call:x}[*]")[0], name

    # A small callable record is passed by address. Its consumer must read
    # both control slots and the data word before we associate the adapter.
    def recorded(name, *, consumer=None, alter=b"", wrapper=None, scalar=False, saved=None):
        code = bytearray(raw("48 83 ec 48"))
        def address(rva):
            code.extend(rip_ref("48 8d 05", 0x1000+len(code), rva))
        if saved is None:
            code.extend(raw("4c 8d 44 24 20"))
            address(0x1080)
            code.extend(raw("48 89 44 24 20"))
        else:
            code.extend(raw("48 8d 5c 24 20"))
            code.extend(rip_ref("4c 8d 35", 0x1000+len(code), 0x1080))
            code.extend(rip_ref("e8", 0x1000+len(code), 0x10a0))
            code.extend(saved)
            code.extend(raw("49 89 d8 4c 89 74 24 20"))
        address(0x1090)
        code.extend(raw("48 89 44 24 30" if scalar else "66 48 0f 6e c0"))
        address(0x1100)
        code.extend(raw("48 89 44 24 38" if scalar else
                        "66 48 0f 6e c8 66 0f 6c c1 0f 29 44 24 30"))
        code.extend(alter)
        site = 0x1000 + len(code)
        code.extend(rip_ref("e8", site, 0x1140) + raw("48 83 c4 48 c3"))
        if wrapper is None:
            wrapper = raw("48 89 c8 48 03 51 08 48 8b 00 ff e0")
        data = program(code)
        data[0x300:0x300+len(wrapper)] = wrapper
        if consumer is None:
            consumer = raw("4d 89 c2 49 8b 42 10 49 8b 52 18 49 8b 0a c3")
        data[0x340:0x340+len(consumer)] = consumer
        struct.pack_into("<I", data, 0x98+240+8, 0x200)
        struct.pack_into("<I", data, 0x98+240+40+8, 0x200)
        struct.pack_into("<II", data, 0x98+136, 0x20e0, 36)
        struct.pack_into("<9I", data, 0x4e0, 0x1000, 0x1080, 0, 0x1100, 0x1120, 0, 0x1140, 0x1160, 0)
        (root / f"callback-{name}.exe").write_bytes(data)
        jump = 0x1100 + len(wrapper) - 2
        return site, bindings(name, f"explain {jump:x}[*]", f"explain {jump:x}[0x1080]",
                              f"explain {jump:x}[0x1090]", "xref 1080", "asm func:1100")

    for label, opts in (("vector", {}), ("scalar", dict(scalar=True)), ("saved", dict(saved=b""))):
        site, (rows, chosen, manager, refs, original) = recorded(f"owner-{label}", **opts)
        assert [r["rva"] for r in rows.get("lines", [])] == [0x1080], rows
        assert f"passed at +0x{site:x}" in rows["lines"][0]["text"] and "retained" in str(rows), rows
        assert chosen["lines"][0]["rva"] == 0x1080 and "Win64 ABI" in chosen["scope"], chosen
        assert "error" in manager and not any(r["text"] == "indirect-jump" for r in refs["lines"])
        assert "unresolved indirect jump" in original["scope"] and " -> +0x1080" not in str(original), original
    for label, opts in (
        ("partial", dict(alter=raw("c6 44 24 23 00"))),
        ("saved-clobber", dict(saved=raw("b3 01"))),
        ("saved-truncated", dict(saved=raw("45 89 f6"))),
        ("saved-join", dict(saved=raw("85 c9 74 05 48 8d 5c 24 28"))),
        ("saved-frame", dict(saved=raw("48 83 ec 10"))),
        ("replaced", dict(alter=raw("48 89 4c 24 38"))),
        ("alias", dict(alter=raw("48 89 01"))),
        ("arg-clobber", dict(alter=raw("45 31 c0"))),
        ("other-receiver", dict(consumer=raw("48 8b 41 10 48 8b 51 18 48 8b 09 c3"))),
        ("adjacent", dict(consumer=raw("49 8b 40 10 49 8b 50 18 c3"))),
        ("clobber", dict(consumer=raw("49 8b 40 10 4c 89 41 18 4d 31 c0 49 8b 50 18 49 8b 08 c3"))),
        ("changed-field", dict(wrapper=raw("48 8b 01 48 03 41 08 ff e0"))),
    ):
        _, (rows, chosen, *_) = recorded("reject-"+label, **opts)
        assert "error" in rows and "error" in chosen, (label, rows, chosen)

    # The callable now contains a pointer to another stack aggregate.
    # Its selected member is a getter result, not a literal function.
    def virtual_image(code, table):
        data = program(code) + bytearray(0x200)
        struct.pack_into("<H", data, 0x86, 3)
        struct.pack_into("<I", data, 0x98+56, 0x4000)
        sections = 0x98 + 240
        for i in range(2):
            struct.pack_into("<I", data, sections+40*i+8, 0x200)
        struct.pack_into("<8sIIII12xI", data, sections+80, b".data", 0x200, 0x3000, 0x200, 0x600, 0xc0000040)
        struct.pack_into("<QQ", data, 0x620, BASE+0x3040, BASE+0x3040)
        struct.pack_into("<Q", data, 0x640, BASE+(0x2080 if table == 0x2020 else 0x2020))
        # Different tables and offsets must not share a destination just
        # because their entries are all valid pointers into executable code.
        for rva, targets in ((0x2020, (0x10d0, 0x10d0, 0x10d0, 0x1080, 0x10d0, 0x10a0)),
                             (0x2080, (0x10d0, 0x1080, 0x10d0, 0x10a0, 0x10d0, 0x10d0))):
            struct.pack_into("<6Q", data, rva-0x1c00, *(BASE+x for x in targets))
        return data

    def put_functions(data, bodies):
        struct.pack_into("<II", data, 0x98+136, 0x20e0, len(bodies)*12)
        for i, (ip, body, unwind) in enumerate(bodies):
            data[ip-0xe00:ip-0xe00+len(body)] = body
            struct.pack_into("<III", data, 0x4e0+12*i, ip, ip+len(body), unwind)

    def virtual_record(label, *, arg="r8", field=0, member=0x10, table=0x2020, slot=0x18,
                       spill=False, fault=""):
        code = bytearray(raw("48 83 ec 78"))
        code += rip_ref("e8", 0x1000+len(code), 0x1180)
        code += raw("48 89 44 24") + bytes([0x40+member])  # aggregate.member = getter()
        if fault in ("changed", "adjacent"):
            # A partial vptr write through another alias invalidates the
            # factory evidence, but a write to the next field does not.
            code += raw("48 89 c2 c6 42") + bytes([7 if fault == "changed" else 8, 0])
        code += raw("48 8d 44 24 40 48 89 44 24") + bytes([0x20+field])
        for target, offset in ((0x1090, 0x30), (0x1100, 0x38)):
            code += rip_ref("48 8d 05", 0x1000+len(code), target)
            code += raw("48 89 44 24") + bytes([offset])
        if fault == "record":
            code += raw("48 c7 44 24 20 00 00 00 00")
        if fault == "member":
            code += raw("c6 44 24") + bytes([0x40+member+3, 0])
        code += raw("4c 8d 44 24 20" if arg == "r8" else "48 8d 54 24 20")
        site = 0x1000 + len(code)
        code += rip_ref("e8", site, 0x1140) + raw("48 83 c4 78 c3")
        consumer = raw("4d 89 c2" if arg == "r8" else "49 89 d2")
        consumer += raw("49 8b 42 10 49 8b 52 18 49 8b 4a") + bytes([field]) + b"\xc3"
        wrapper = raw("48 8b 41") + bytes([field ^ (8 if fault == "field" else 0)])
        wrapper += raw("48 8b 48") + bytes([member + (8 if fault == "offset" else 0)])
        wrapper += raw("48 8b 01 ff 60") + bytes([slot])
        jump = 0x1100 + len(wrapper) - 3

        # Initialize an object in a fixed pool. The slots at 3020 and
        # 3028 initially name a different receiver with a valid vtable.
        getter = bytearray(raw("48 83 ec 38"))
        getter += rip_ref("e8", 0x1180+len(getter), 0x10c0)
        getter += rip_ref("48 8d 15", 0x1180+len(getter), 0x30c0 if fault == "writable" else table)
        getter += raw("48 89 50 08" if fault == "receiver" else "48 89 10")
        if fault == "vptr":
            getter += raw("c6 40 01 00")
        if spill:
            getter += raw("48 89 44 24 20")
            getter += rip_ref("e8", 0x1180+len(getter), 0x10b0)
            getter += raw("48 8b 44 24") + bytes([0x28 if fault == "spill" else 0x20])
        if fault != "initial":
            getter += rip_ref("48 89 05", 0x1180+len(getter), 0x3020)
        if fault == "publish":
            getter += rip_ref("89 0d", 0x1180+len(getter), 0x3024)
        getter += rip_ref("48 8b 05", 0x1180+len(getter), 0x3028 if fault == "slot" else 0x3020)
        getter += raw("48 83 c4 38 c3")

        data = virtual_image(code, table)
        if fault == "writable":
            data[0x6c0:0x6f0] = data[0x420:0x450]
        if fault in ("hole", "target"):
            struct.pack_into("<Q", data, table-0x1c00+(8 if fault == "hole" else slot), BASE+0x2000)
        allocation = rip_ref("48 8d 05", 0x10c0, 0x3080) + b"\xc3"
        bodies = ((0x1000, code, 0x2160), (0x1080, raw("8b 41 08 c3"), 0), (0x1090, b"\xc3", 0),
                  (0x10a0, raw("8b 41 10 c3"), 0), (0x10b0, raw("31 c0 c3"), 0), (0x10c0, allocation, 0),
                  (0x10d0, b"\xc3", 0), (0x1100, wrapper, 0), (0x1140, consumer, 0), (0x1180, getter, 0x2168))
        put_functions(data, bodies)
        data[0x560:0x570] = raw("01 04 01 00 04 e2 00 00 01 04 01 00 04 62 00 00")
        (root / f"callback-{label}.exe").write_bytes(data)
        return site, bindings(label, f"explain {jump:x}[*]", f"explain {jump:x}[0x1080]",
                              f"explain {jump:x}[0x10a0]", "xref 1080", "xref 10a0", "asm func:1100")

    for label, target, opts in (("virtual-first", 0x1080, {}),
                                ("virtual-adjacent", 0x1080, dict(fault="adjacent")),
                                ("virtual-second", 0x10a0, dict(arg="rdx", field=8, member=0x20, slot=0x28)),
                                ("virtual-spill", 0x10a0, dict(table=0x2080, member=8, spill=True))):
        site, (rows, first, second, *refs, original) = virtual_record(label, **opts)
        assert [r["rva"] for r in rows.get("lines", [])] == [target], (label, rows)
        detail = rows["lines"][0]["text"]
        assert "if " in detail and "vptr" in detail and f"+0x{site:x}" in detail, (label, rows)
        chosen, other = (first, second) if target == 0x1080 else (second, first)
        assert chosen["lines"][0]["rva"] == target and "error" in other, (label, chosen, other)
        assert not any(r["text"].startswith("indirect-") for page in refs for r in page["lines"]), (label, refs)
        assert "unresolved indirect jump" in original["scope"], (label, original)
    for fault in ("field", "offset", "record", "member", "vptr", "receiver", "spill", "initial",
                  "slot", "publish", "hole", "target", "writable", "changed"):
        _, (rows, first, second, *_) = virtual_record("virtual-reject-"+fault, fault=fault, spill=fault == "spill")
        assert all("error" in page for page in (rows, first, second)), (fault, rows, first, second)

    # Two small forwarding getters return different subobjects of one
    # singleton. A third element reuses the first. Change both the stride
    # and the loop bound independently of the number of initialized cells.
    def record_loop(label, stride=16, count=3, fault=""):
        code = bytearray(raw("57 48 81 ec b0 00 00 00"))
        for n, getter in enumerate((0x10e0, 0x1100, 0x10e0)):
            code += rip_ref("e8", 0x1000+len(code), getter)
            code += raw("48 89 44 24") + bytes([0x48+n*stride])
        code += raw("48 8d 7c 24 40")
        code += rip_ref("f3 0f 7e 35", 0x1000+len(code), 0x2000)
        code += rip_ref("48 8d 05", 0x1000+len(code), 0x10d0)
        code += raw("66 48 0f 6e c8 66 0f 6c f1")
        header = 0x1000+len(code)
        code += raw("48 89 7c 24 20 0f 29 74 24 30 4c 8d 44 24 20")
        if fault == "control":
            code += raw("c6 44 24 3c 00")
        code += raw("41 ff d3 48 8b 44 24 30 48 85 c0")
        cleanup = raw("48 8d 54 24 20 48 89 d1 41 b8 03 00 00 00 ff d0")
        if fault == "cleanup":
            cleanup = cleanup.replace(raw("24 20"), raw("24 28"))
        code += bytes([0x74, len(cleanup)]) + cleanup
        code += raw("48 83 c7") + bytes([stride])
        code += raw("48 8d 94 24") + struct.pack("<I", 0x40+count*stride)
        code += raw("48 39 d7")
        code += rip_ref("0f 85", 0x1000+len(code), header)
        code += raw("48 81 c4 b0 00 00 00 5f c3")
        assert len(code) <= 0xa0
        data = virtual_image(code, 0x2020)
        struct.pack_into("<QQQ", data, 0x400, BASE+0x10c0, BASE+0x2020, BASE+0x2080)
        init = bytearray(rip_ref("48 8d 05", 0x1120, 0x3040))
        for n, offset in enumerate((0x10, 0x38)):
            init += rip_ref("f3 0f 7e 05", 0x1120+len(init), 0x2008+n*8)
            init += raw("0f 11 40") + bytes([offset])
        if fault == "replace":
            init += raw("c6 40 3c 00")
        init += b"\xc3"

        def subobject(ip, offset):
            return (raw("48 83 ec 28") + rip_ref("e8", ip+4, 0x1120)
                    + raw("48 83 c0") + bytes([offset]) + raw("48 83 c4 28 c3"))

        wrapper = raw("48 8b 01 48 8b 48 08 48 8b 01 ff 60 18")
        put_functions(data, ((0x1000, code, 0x2160), (0x10a0, raw("8b 41 10 c3"), 0),
                             (0x10b0, raw("8b 41 08 c3"), 0), (0x10c0, b"\xc3", 0),
                             (0x10d0, wrapper, 0), (0x10e0, subobject(0x10e0, 0x10), 0x2170),
                             (0x1100, subobject(0x1100, 0x38), 0x2170), (0x1120, init, 0)))
        struct.pack_into("<Q", data, 0x438, BASE+0x10b0)
        data[0x560:0x56c] = raw("01 08 03 00 08 01 16 00 01 70 00 00")
        data[0x570:0x578] = raw("01 04 01 00 04 42 00 00")
        (root / f"callback-{label}.exe").write_bytes(data)
        return bindings(label, "explain 10da[*]", "explain 10da[*] 2", "next", "explain 10da[0x10b0]")

    all_rows, page1, page2, selected = record_loop("subobjects")
    rows = all_rows.get("lines", [])
    assert [r["rva"] for r in rows] == [0x10b0, 0x10a0, 0x10b0], all_rows
    assert page1["limited"] and rows == page1["lines"] + page2["lines"], (page1, page2)
    assert "item 1" in rows[0]["text"] and "item 3" in rows[2]["text"]
    assert "items 1,3" in selected["scope"], selected
    short = record_loop("shorter", stride=24, count=2)[0]
    assert [r["rva"] for r in short["lines"]] == [0x10b0, 0x10a0], short
    missing = record_loop("overwritten", fault="replace")[0]
    assert [r["rva"] for r in missing["lines"]] == [0x10b0, 0x10b0], missing
    assert "item 3" in missing["lines"][1]["text"], missing
    for fault in ("control", "cleanup"):
        rejected = record_loop("broken-"+fault, fault=fault)[0]
        assert "error" in rejected, rejected

    # The wrapper does not bound its input. Each direct caller can still
    # select a concrete switch arm, without inventing a whole table.
    relative = "48 8d 15 d9 0f 00 00 48 63 04 8a 48 01 d0 ff e0"
    callback("relative", "b9 01 00 00 00", relative, " ; +0x106e -> +0x1090", offsets=True)
    callback("unknown-slot", "", relative, "", offsets=True)
    callback("loader-slot", "31 c9", relative, "", offsets=True, iat=0x2040)
    callback("negative-slot", "b9 ff ff ff ff", relative, "", offsets=True)
    callback("pointers", "b9 03 00 00 00", "48 8d 15 d9 0f 00 00 ff 24 ca", " ; +0x1067 -> +0x1080")
    normalized = "81 c1 80 04 ff ff 48 8d 15 d3 0f 00 00 48 63 04 8a 48 01 d0 ff e0"
    callback("normalized", "b9 81 fb 00 00", normalized, " ; +0x1074 -> +0x1090", offsets=True)
    stack_index = "8b 4c 24 28 48 8d 15 d5 0f 00 00 48 63 04 8a 48 01 d0 ff e0"
    stack_store = "c7 44 24 20 01 00 00 00"
    callback("stack-index", stack_store, stack_index, " ; +0x1072 -> +0x1090", offsets=True)
    callback("overlap-index", stack_store + " c6 44 24 21 00", stack_index, "", offsets=True)
    callback("alias-index", stack_store + " 89 10", stack_index, "", offsets=True)

    # Conditional rows are local to a call site. The callee has no
    # independent bound. The branch skips exactly the setup and the call.
    def guarded_call(name, predicate, setup, load, expected, *, stop="c3", tail="48 01 d0 ff e0", loader=False):
        transfer = raw(setup)
        branch = raw(predicate) + bytes([len(transfer)+5]) if predicate else b""
        head = branch + transfer
        data = program(head + rip_ref("e8", 0x1000+len(head), 0x1060) + raw(stop))
        body = raw(load)
        body += rip_ref("48 8d 15", 0x1060+len(body), 0x2040) + raw("48 63 04 8a") + raw(tail)
        struct.pack_into("<II", data, 0x98+136, 0x20e0, 24)
        struct.pack_into("<III", data, 0x4ec, 0x1060, 0x10c0, 0)
        data[0x260:0x260+len(body)] = body
        data[0x2b0] = 0xc3
        struct.pack_into("<4i", data, 0x440, *(addr-0x2040 for addr in (0x1080,0x1090,0x10a0,0x10b0)))
        if loader:
            struct.pack_into("<II", data, 0x98+112+12*8, 0x2040, 8)
        if name in ("reserved", "hole"):
            struct.pack_into("<i", data, 0x440 if name=="reserved" else 0x444, 0)
        path = root / f"domain-{name}.exe"
        path.write_bytes(data)
        pages = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"],
            input=b"calls entry\ncalls entry\nxref 1080\nxref 1090\nxref 10a0\nxref 10b0\n", timeout=20)
        first, again, *refs = map(json.loads, pages.splitlines())
        assert first["lines"] == again["lines"], (name, first, again)
        assert [x["text"] for x in first["lines"]] == ["+0x1060"+expected], (name, first)
        assert not any(x["text"].startswith("indirect-") for ref in refs for x in ref["lines"]), (name, refs)

        # Ask for mappings before and after the compact calls view. A
        # callee's other unguarded callers do not inherit these facts.
        call = 0x1000+len(head)
        def ask(*queries):
            answer = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"],
                input=("\n".join(queries)+"\n").encode(), timeout=20)
            return list(map(json.loads, answer.splitlines()))
        if not expected:
            page, = ask(f"explain {call:x}[*]")
            assert page.get("error"), (name, page)
        if name in ("upper", "mask", "unrelated-interrupt", "and-wide", "zero-extend"):
            first, second, choice, past, raw_slots, ref = ask(
                f"explain {call:x}[*] 1", "next", f"explain detail=full {call:x}[0x1]",
                f"explain {call:x}[0x2]", f"explain {0x1060+len(body)-2:x}[*]", "xref 1090")
            assert first["limited"] and first["lines"][0]["rva"] == 0x1080, (name, first)
            assert second["lines"][0]["rva"] == 0x1090, (name, second)
            assert choice["lines"][0]["rva"] == 0x1090 and f"at call +0x{call:x}" in choice["scope"], choice
            assert past.get("error") and len(raw_slots["lines"]) == 4, (name, past, raw_slots)
            assert not any(row["text"].startswith("indirect-") for row in ref["lines"]), ref
        if name in ("bits", "inverse-bits"):
            listing, even, odd = ask(f"explain {call:x}[*]", f"explain {call:x}[0x2]", f"explain {call:x}[0x3]")
            assert len(listing["lines"]) == 2 and "partial input domain" in listing["scope"], listing
            assert bool(even.get("error")) == (name=="inverse-bits"), even
            assert bool(odd.get("error")) == (name=="bits"), odd
        if name.startswith("object-"):
            listing, one, wrong, refs = ask(f"explain {call:x}[*]", f"explain {call:x}[0x2]",
                                          f"explain {call:x}[0x0]", "xref 1090")
            assert one["lines"][0]["rva"] == 0x1090 and wrong.get("error"), (name, one, wrong)
            assert "u32[rcx+0x38]=0x2" in one["scope"], one
            assert not any(row["text"].startswith("indirect-") for row in refs["lines"]), refs
            if name in ("object-known", "object-copy", "object-lea", "object-reg"):
                assert listing["lines"] == [{"text":"u32[rcx+0x38]=0x2 [1]", "rva":0x1090}], listing
            elif name in ("object-range", "object-sub", "object-sub-lea"):
                if name!="object-range":
                    past, = ask(f"explain {call:x}[0x3]")
                    assert past.get("error") and "partial input domain" not in listing["scope"], (past, listing)
                assert [r["rva"] for r in listing["lines"]] == [0x1080, 0x1090], listing
            else:
                assert len(listing["lines"]) == 4 and "partial input domain" in listing["scope"], (name, listing)
        if name in ("reserved", "hole"):
            listing, ok, rejected = ask(f"explain {call:x}[*]", f"explain {call:x}[0x2]",
                                        f"explain {call:x}[0x{0 if name=='reserved' else 1}]")
            assert listing["lines"][-1]["rva"] == 0x10a0 and rejected.get("error"), (listing,rejected)
            assert ok["lines"][0]["rva"]==0x10a0 and "if ecx=0x2" in ok["scope"], ok
        if name in ("interval", "signed-interval"):
            listing, low, high = ask(f"explain {call:x}[*]", f"explain {call:x}[0xfaff]", f"explain {call:x}[0xfb03]")
            assert [row["rva"] for row in listing["lines"]] == [0x1080, 0x1090, 0x10a0], listing
            assert "partial input domain" not in listing["scope"] and low.get("error") and high.get("error"), (listing, low, high)
        if name=="truncated":
            listing, ok, alias, other, slots = ask(f"explain {call:x}[*]", f"explain {call:x}[0xfb01]",
                f"explain {call:x}[0x1fb01]", f"explain {call:x}[0xfb02]", "explain 1077[*]")
            assert [row["text"] for row in listing["lines"]] == ["ecx=0xfb00 [0]", "ecx=0xfb01 [1]"], listing
            assert ok["lines"][0]["rva"]==0x1090 and alias.get("error") and other.get("error"), (ok,alias,other)
            assert "0xfb01" in slots["lines"][1]["text"], slots

    pair = " ; +0x1070 if ecx=0 => +0x1080, 1 => +0x1090"
    guarded_call("upper", "83 f9 01 77", "", "89 c9", pair)
    guarded_call("mask", "", "83 e1 01", "89 c9", pair)
    guarded_call("reserved", "83 f9 02 72 0a 83 f9 02 77", "", "89 c9",
                 " ; +0x1070 if ecx=2 => +0x10a0")
    guarded_call("hole", "83 f9 02 77", "", "89 c9",
                 " ; +0x1070 if ecx=0 => +0x1080, 2 => +0x10a0, ...")
    guarded_call("zero-extend", "80 f9 01 77", "0f b6 c9", "89 c9", pair)
    guarded_call("unrelated-interrupt", "83 f9 01 77", "", "89 c9", pair, stop="cc")
    guarded_call("bound-overwritten", "83 f9 01 77", "89 d1", "89 c9", "")
    guarded_call("partial-write", "83 f9 01 77", "b5 01", "89 c9", "")
    guarded_call("wrong-base", "83 f9 01 77", "", "89 c9", "", tail="48 01 f0 ff e0")
    guarded_call("wrong-target", "83 f9 01 77", "", "89 c9", "", tail="48 01 d0 48 89 f8 ff e0")
    guarded_call("loader", "83 f9 01 77", "", "89 c9", "", loader=True)
    guarded_call("shifted", "83 f9 02 77", "", "83 e9 01",
                 " ; +0x1071 if ecx=1 => +0x1080, 2 => +0x1090, ...")
    guarded_call("truncated", "81 f9 02 fb 00 00 7d", "", "0f b7 c9 81 c1 00 05 ff ff",
                 " ; +0x1077 if ecx=0xfb00 => +0x1080, 0xfb01 => +0x1090, ...")
    for name, lower, upper in (("interval", "72", "77"), ("signed-interval", "7c", "7f")):
        guarded_call(name, f"81 f9 00 fb 00 00 {lower} 0d 81 f9 02 fb 00 00 {upper}", "", "81 e9 00 fb 00 00",
                     " ; +0x1074 if ecx=0xfb00 => +0x1080, 0xfb01 => +0x1090, 0xfb02 => +0x10a0")
    guarded_call("and-wide", "", "83 e1 01", "", " ; +0x106e if rcx=0 => +0x1080, 1 => +0x1090")
    # The selector lives in a caller-owned field. Distinguish the
    # address of the object from the integer copied out of the field.
    field_load = "8b 41 38 8d 48 ff"
    known = " ; +0x1074 if u32[rcx+0x38]=2 => +0x1090"
    unknown = (" ; +0x1074 if u32[rcx+0x38]=1 => +0x1080, 2 => +0x1090, "
               "3 => +0x10a0, 4 => +0x10b0, ...")
    put = "c7 41 38 02 00 00 00"
    guarded_call("object-known", "", put, field_load, known)
    guarded_call("object-copy", "", "c7 47 38 02 00 00 00 48 89 f9", field_load, known)
    guarded_call("object-lea", "", "c7 42 40 02 00 00 00 48 8d 4a 08", field_load, known)
    guarded_call("object-reg", "", "ba 02 00 00 00 89 51 38", field_load, known)
    guarded_call("object-range", "83 79 38 02 77", "", field_load,
                 " ; +0x1074 if u32[rcx+0x38]=1 => +0x1080, 2 => +0x1090, ...")
    for name, expr in (("object-sub", "8b 41 38 83 e8 01"), ("object-sub-lea", "8b 51 38 8d 42 ff")):
        guarded_call(name, expr+" 83 f8 01 77", "", field_load,
                     " ; +0x1074 if u32[rcx+0x38]=1 => +0x1080, 2 => +0x1090")
    guarded_call("object-temp-aliased", "8b 41 38 89 02 83 e8 01 83 f8 01 77", "", field_load, unknown)
    guarded_call("object-temp-partial", "8b 41 38 30 c0 83 e8 01 83 f8 01 77", "", field_load, unknown)
    guarded_call("object-temp-wrong", "8b 41 3c 83 e8 01 83 f8 01 77", "", field_load, unknown)
    guarded_call("object-temp-new", "8b 41 38 48 89 d1 83 e8 01 83 f8 01 77", "", field_load, unknown)
    guarded_call("object-other", "83 79 18 02 77", "", field_load, unknown)
    guarded_call("object-pointer", "83 f9 02 77", "", field_load, unknown)
    guarded_call("object-overwrite", "", put+" c6 41 39 00", field_load, unknown)
    guarded_call("object-alias", "", put+" 89 02", field_load, unknown)
    guarded_call("object-replaced", "", put+" 48 89 d1", field_load, unknown)
    guarded_call("object-join", "", "85 d2 74 07 "+put, field_load, unknown)
    guarded_call("field-indexed", "", put, "8b 44 91 38 8d 48 ff", "")
    guarded_call("field-fs", "", put, "64 8b 41 38 8d 48 ff", "")
    mask_guard = "bf 05 00 00 00 44 0f a3 cf 73"
    save_arg = "44 89 4c 24 20 41 89 c1"
    load_arg = "8b 4c 24 28"
    guarded_call("bits", mask_guard, save_arg, load_arg,
                 " ; +0x1072 if u32[rsp+0x20]=0 => +0x1080, 2 => +0x10a0, ...")
    guarded_call("inverse-bits", mask_guard[:-2]+"72", save_arg, load_arg,
                 " ; +0x1072 if u32[rsp+0x20]=1 => +0x1090, 3 => +0x10b0, ...")
    guarded_call("bits-replaced", mask_guard, "45 89 c1 "+save_arg, load_arg, "")
    guarded_call("overlap", mask_guard, save_arg+" c6 44 24 21 00", load_arg, "")
    guarded_call("flags-changed", mask_guard[:-2]+"85 d2 73", save_arg, load_arg, "")

    # A loop with a constant first dispatch and an unknown next state:
    # keep the reachable first body, but reopen the selector proof.
    one = raw("b9 01 00 00 00 48 8d 15 34 10 00 00 48 63 04 8a 48 01 d0 ff e0")
    data = program(one)
    struct.pack_into("<ii", data, 0x440, 0x1080-0x2040, 0x1090-0x2040)
    check("known-index", data, 0x1013, {0x1090})
    struct.pack_into("<II", data, 0x98 + 112 + 12*8, 0x2044, 8)
    check("known-loader-index", data, 0x1013, set(), partial=True)
    data = program(one)
    struct.pack_into("<ii", data, 0x440, 0x1030-0x2040, 0x1020-0x2040)
    data[0x220:0x224] = raw("89 f9 eb e1")
    data[0x230] = 0xc3
    path = root / "first-state.exe"
    path.write_bytes(data)
    out = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"],
                                  input=b"asm func:entry 128\nexplain entry 128\nexplain detail=full entry 128\n", timeout=20)
    for page in map(json.loads, out.splitlines()):
        assert "unresolved indirect jump" in page["scope"], page
        assert " -> +0x1020, ?" in str(page["lines"]), page
        assert any(v["rva"]==0x1020 or "edi" in v["text"] for v in page["lines"]), page
        assert all(v["rva"]!=0x1030 for v in page["lines"]), page

    # Only 0 and 2 have definitions. Slot 1 looks executable but cannot
    # be selected, even though it is below the maximum possible value.
    sparse = raw("85 ff 74 07 b9 02 00 00 00 eb 02 31 c9 48 8d 15 2c 10 00 00 48 63 04 8a 48 01 d0 ff e0")
    data = program(sparse)
    struct.pack_into("<iii", data, 0x440, 0x1080-0x2040, 0x1090-0x2040, 0x10a0-0x2040)
    check("sparse-relative", data, 0x101b, {0x1080,0x10a0})
    # State updates may use a low byte, a scaled address or CMOV. Keep
    # correlations, the upper register bits and the exact set of slots.
    for name, prefix, targets in (
        ("set", "31 c9 85 ff 0f 95 c1 8d 0c 4d 00 00 00 00", {0x1080,0x10a0}),
        ("known-set", "31 c9 31 ff 85 ff 0f 95 c1 8d 0c 4d 00 00 00 00", {0x1080}),
        ("cmov", "31 c9 b8 02 00 00 00 85 ff 0f 45 c8", {0x1080,0x10a0}),
        ("offset", "b9 81 fb 00 00 81 e9 80 fb 00 00", {0x1090}),
        ("high", "b9 00 01 00 00 85 ff 0f 95 c1", set()),
    ):
        setup = raw(prefix)
        base = 0x1000 + len(setup) + 7
        fixture = program(setup + raw("48 8d 15") + struct.pack("<i", 0x2040-base) +
                          raw("48 63 04 8a 48 01 d0 ff e0"))
        struct.pack_into("<iii", fixture, 0x440, 0x1080-0x2040, 0x1090-0x2040, 0x10a0-0x2040)
        check("state-" + name, fixture, base + 7, targets, partial=not targets)

    # Track selector bytes separately from the table base. Use the state
    # actually written on each arm and keep untrusted writes as barriers.
    for name, prefix, expected in (
        ("slot", "c7 44 24 20 01 00 00 00 8b 4c 24 20", {0x1090}),
        ("through-sp", "c7 44 24 20 02 00 00 00 48 83 ec 08 8b 4c 24 28 48 83 c4 08", {0x10a0}),
        ("push", "6a 01 8b 0c 24 48 83 c4 08", {0x1090}),
        ("low", "b8 01 01 00 00 89 44 24 20 0f b6 4c 24 20", {0x1090}),
        ("neighbor", "c7 44 24 20 00 00 00 00 48 89 54 24 24 8b 4c 24 20", {0x1080}),
        ("mixed", "c7 44 24 20 02 00 00 00 66 89 54 24 22 8b 4c 24 20", set()),
        ("alias", "c7 44 24 20 01 00 00 00 89 16 8b 4c 24 20", set()),
        ("unknown-sp", "c7 44 24 20 01 00 00 00 48 89 fc 8b 4c 24 20", set()),
        ("partial", "89 44 24 20 48 8b 4c 24 20", set()),
        ("joined", "85 ff 74 07 b8 02 00 00 00 eb 02 31 c0 89 44 24 20 8b 4c 24 20", {0x1080,0x10a0}),
    ):
        setup = raw(prefix)
        table = rip_ref("48 8d 15", 0x1000 + len(setup), 0x2040)
        fixture = program(setup + table + raw("48 63 04 8a 48 01 d0 ff e0"))
        struct.pack_into("<iii", fixture, 0x440, 0x1080-0x2040, 0x1090-0x2040, 0x10a0-0x2040)
        check("forward-spill-index-" + name, fixture, 0x100e + len(setup), expected, partial=not expected)

    # A leaf can prove preservation directly. Join only when every return
    # keeps a full copy, including pushed, spilled and register-held values.
    for name, helper, expected in (
        ("shared", "53 85 c9 74 03 48 89 cb 5b c3", True),
        ("split", "53 85 c9 74 05 48 89 cb 5b c3 5b c3", True),
        ("alias", "48 89 da 85 c9 74 02 31 db 48 89 d3 c3", True),
        ("frame", "48 83 ec 08 48 89 1c 24 85 c9 74 02 31 db 48 8b 1c 24 48 83 c4 08 c3", True),
        ("bad-path", "53 85 c9 74 05 48 89 cb 5b c3 5b 30 db c3", False),
        ("slot-overwrite", "53 85 c9 74 04 48 89 0c 24 5b c3", False),
        ("unbalanced", "53 85 c9 74 01 5b c3", False),
        ("overlap", "53 85 c9 74 01 48 89 cb 5b c3", False),
    ):
        setup = rip_ref("48 8d 1d", 0x1000, 0x2040) + rip_ref("e8", 0x1007, 0x1060)
        fixture = program(setup + raw("b9 01 00 00 00 48 63 04 8b 48 01 d8 ff e0"))
        struct.pack_into("<II", fixture, 0x98 + 136, 0x20e0, 24)
        struct.pack_into("<III", fixture, 0x4ec, 0x1060, 0x1080, 0)
        fixture[0x260:0x260+len(raw(helper))] = raw(helper)
        struct.pack_into("<ii", fixture, 0x440, 0x1080-0x2040, 0x1090-0x2040)
        check("forward-return-" + name, fixture, 0x1018, {0x1090} if expected else set(), partial=not expected)

    # A nonvolatile table register across a non-leaf helper can support a
    # conditional lookup. No unconditional xref is justified by that fact.
    for name, helper, assumed in (
        ("saved", "53 48 89 cb e8 17 00 00 00 5b c3", True),
        ("clobbered", "48 89 cb c3", False),
    ):
        setup = rip_ref("48 8d 1d", 0x1000, 0x2040) + rip_ref("e8", 0x1007, 0x1060)
        fixture = program(setup + raw("b9 01 00 00 00 48 63 04 8b 48 01 d8 ff e0"))
        struct.pack_into("<II", fixture, 0x98 + 136, 0x20e0, 24)
        struct.pack_into("<III", fixture, 0x4ec, 0x1060, 0x1070, 0)
        fixture[0x260:0x260+len(raw(helper))] = raw(helper)
        fixture[0x230] = fixture[0x238] = 0xc3
        struct.pack_into("<ii", fixture, 0x440, 0x1030-0x2040, 0x1038-0x2040)
        path = root / ("abi-table-" + name + ".exe")
        path.write_bytes(fixture)
        out = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"],
                                      input=b"explain 1018[0] 4\nexplain 1018[1] 4\nxref 1038\n", timeout=20)
        first, selected, refs = map(json.loads, out.splitlines())
        assert "assuming ABI" not in first.get("scope", ""), first
        assert ("assuming ABI" in selected.get("scope", "")) == assumed, (name, selected)
        assert not any(x["text"]=="indirect-jump" for x in refs["lines"]), refs

        if not assumed:
            continue
        # Carry the same assumption across two iterations, without adding
        # either edge to the complete function view or the whole-file index.
        for label, prefix, possible in (
            ("loop", "", True),
            ("move", "90 90", True),
            ("overwrite", "31 db", False),
            ("trap", "cc", False),
            ("dead", "31 ff 75 01 c3", False),
            ("inside", "eb 01", False),
        ):
            case = fixture.copy()
            case[0x22f] = 0xc3
            struct.pack_into("<iiii", case, 0x440, 0x1030-0x2040, 0x1038-0x2040, 0x1044-0x2040, 0x102f-0x2040)
            body = raw(prefix) + raw("b9 02 00 00 00")
            case[0x238:0x238+len(body)+2] = body + bytes((0xeb, (0x1011-0x103a-len(body)) & 255))
            case[0x244:0x24b] = raw("b9 03 00 00 00 eb c6")
            path = root / ("abi-loop-" + label + ".exe")
            path.write_bytes(case)
            out = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"], input=(
                b"explain 1018[3] 2\nexplain 1018[2] 2\nexplain 1018[0] 2\n"
                b"asm func:entry 128\nxref 1044\nxref 102f\n"), timeout=20)
            third, second, unused, listing, *refs = map(json.loads, out.splitlines())
            for page, previous in ((second, 1), (third, 2)):
                scope = page.get("scope", "")
                assert (f"possible after index {previous}, assuming ABI" in scope) == possible, (label, page)
            assert "assuming ABI" not in unused.get("scope", ""), unused
            assert "assuming ABI [1] => +0x1038" in str(listing["lines"]), listing
            assert all(v["rva"] not in (0x1044,0x102f) for v in listing["lines"]), listing
            assert not any(x["text"]=="indirect-jump" for ref in refs for x in ref["lines"]), refs

    # Many states share one long base definition. Re-walking the prefix
    # per selector used to exhaust the search before reaching the LEA.
    states = [i for i in range(12) if i != 5]
    body = bytearray(rip_ref("48 8d 15", 0x1000, 0x2040) + b"\x90"*224)
    for n, value in enumerate(states[:-1]):
        body += bytes((0x83, 0xff, value, 0x75, 7, 0xb9, value, 0, 0, 0, 0xeb, 12*(len(states)-2-n)+5))
    body += raw("b9 0b 00 00 00 48 63 04 8a 48 01 d0 ff e0")
    site = 0x1000 + len(body) - 2
    many = program(b"")
    struct.pack_into("<I", many, 0x98+240+8, 0x200)
    struct.pack_into("<I", many, 0x4e4, 0x11d0)
    many[0x200:0x200+len(body)] = body
    many[0x3c0:0x3cc] = b"\xc3"*12
    for n in range(12):
        struct.pack_into("<i", many, 0x440+4*n, 0x11c0+n-0x2040)
    path = root / "shared-state-path.exe"
    path.write_bytes(many)
    commands = ["asm func:entry 512"] + [f"xref {0x11c0+i:x}" for i in range(12)]
    out = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"],
                                  input=("\n".join(commands)+"\n").encode(), timeout=20)
    listing, *refs = map(json.loads, out.splitlines())
    assert "unresolved" not in listing.get("scope", ""), listing.get("scope")
    assert {v["rva"]-0x11c0 for v in listing["lines"] if v["rva"]>=0x11c0} == set(states), listing["lines"][-14:]
    for n, page in enumerate(refs):
        jumps = [v["rva"] for v in page["lines"] if v["text"]=="indirect-jump"]
        assert jumps == ([site] if n in states else []), (n, page)

    # One predecessor checks its selector, another supplies an unknown
    # input. Keep only the first arm's proved rows, never the adjacent word.
    for name, prefix, expected in (
        ("unsigned", "48 83 f9 01 76 03 48 89 f9", {0x1080,0x1090}),
        ("strict", "48 83 f9 01 72 03 48 89 f9", {0x1080}),
        ("equal", "48 83 f9 01 74 03 48 89 f9", {0x1090}),
        ("test", "48 85 c9 74 03 48 89 f9", {0x1080}),
        ("wide-unknown", "83 f9 01 76 03 48 89 f9", set()),
        ("narrowed", "89 c9 83 f9 01 76 03 48 89 f9", {0x1080,0x1090}),
        ("signed", "48 83 f9 01 7e 03 48 89 f9", set()),
        ("low-byte", "80 f9 01 76 03 48 89 f9", set()),
        ("masked", "85 ff 74 05 83 e1 02 eb 03 48 89 f9", {0x1080,0x10a0}),
    ):
        setup = raw(prefix)
        table = rip_ref("48 8d 15", 0x1000 + len(setup), 0x2040)
        fixture = program(setup + table + raw("48 63 04 8a 48 01 d0 ff e0"))
        struct.pack_into("<iii", fixture, 0x440, 0x1080-0x2040, 0x1090-0x2040, 0x10a0-0x2040)
        struct.pack_into("<I", fixture, 0x4e4, 0x10b0)
        jump = 0x100e + len(setup)
        # A guard is a range constraint. Only a concrete selected value or
        # a fully validated switch may add an unconditional global edge.
        check("forward-bounded-" + name, fixture, jump, set(), partial=True)
        path = root / ("forward-bounded-" + name + ".exe")
        commands = "".join(f"explain {jump:x}[{i}] 4\n" for i in range(3))
        result = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"], input=commands.encode(), timeout=20)
        for row, addr in zip(result.splitlines(), (0x1080, 0x1090, 0x10a0), strict=True):
            page = json.loads(row)
            assert page["lines"][0]["rva"] == addr, (name, page)
            assert ("index within a guarded range" in page["scope"]) == (addr in expected), (name, page)
            assert ("selector range unproven" in page["scope"]) == (addr not in expected), (name, page)

    # With every incoming arm bounded, enumerate just the surviving rows.
    # Slot 1 is a valid-looking destination even when a predicate excludes it.
    for name, prefix, targets, partial in (
        ("impossible-mask", "83 e1 01 83 f9 06 b8 02 00 00 00 0f 44 c8", {0x1080, 0x1090}, False),
        ("single-bit-hole", "83 e1 02 83 f9 01 b8 01 00 00 00 0f 44 c8", {0x1080, 0x10a0}, False),
        ("guarded-impossible", "83 e1 01 83 f9 02 b8 02 00 00 00 0f 43 c8", {0x1080, 0x1090}, False),
        ("bits", "83 e1 02", {0x1080, 0x10a0}, False),
        ("known-mask", "b9 05 00 00 00 83 e1 03", {0x1090}, False),
        ("cmovne", "83 f9 00 b8 02 00 00 00 0f 45 c8", {0x1080, 0x10a0}, False),
        ("invert", "83 e1 03 83 f9 01 b8 02 00 00 00 0f 44 c8", {0x1080, 0x10a0}, False),
        ("low", "83 e1 03 80 f9 01 b8 02 00 00 00 0f 44 c8", {0x1080, 0x10a0}, False),
        ("bit-test", "83 e1 03 f7 c1 01 00 00 00 b8 02 00 00 00 0f 45 c8", {0x1080, 0x10a0}, False),
        ("unknown-high", "80 f9 01 b8 02 00 00 00 0f 45 c8", {0x10a0}, True),
        ("invalid-slot", "83 e1 03", set(), True),
        ("loader-overlap", "83 e1 03", set(), True),
    ):
        setup = raw(prefix)
        table = rip_ref("48 8d 15", 0x1000 + len(setup), 0x2040)
        fixture = program(setup + table + raw("48 63 04 8a 48 01 d0 ff e0"))
        struct.pack_into("<iiii", fixture, 0x440, 0x1080-0x2040, 0x1090-0x2040, 0x10a0-0x2040,
                         (0 if name=="invalid-slot" else 0x10a0)-0x2040)
        struct.pack_into("<I", fixture, 0x4e4, 0x10b0)
        if name=="loader-overlap":
            struct.pack_into("<II", fixture, 0x98 + 112 + 12*8, 0x2048, 8)
        check("forward-finite-" + name, fixture, 0x100e + len(setup), targets, partial=partial)

    # A request for [1] still opens the raw slot. Show how input 1 is
    # translated on the decoded path without certifying the raw target.
    for name, prefix, remap in (
        ("byte", "80 f9 01 b8 02 00 00 00 0f 44 c8 0f b6 c9", True),
        ("word", "b8 02 00 00 00 83 f9 01 0f 44 c8", True),
        ("wide-test", "83 f9 01 b8 02 00 00 00 0f 44 c8 0f b6 c9", False),
        ("flags", "80 f9 01 b8 02 00 00 00 85 ff 0f 44 c8 0f b6 c9", False),
        ("clobber", "80 f9 01 b8 02 00 00 00 88 d9 0f 44 c8 0f b6 c9", False),
        ("join", "85 ff 74 0b 80 f9 01 b8 02 00 00 00 0f 44 c8 0f b6 c9", False),
        ("bypass", "80 f9 01 b8 02 00 00 00 0f 44 c8 0f b6 c9", False),
    ):
        setup = raw(prefix)
        table = rip_ref("48 8d 15", 0x1000 + len(setup), 0x2040)
        fixture = program(setup + table + raw("48 63 04 8a 48 01 d0 ff e0"))
        struct.pack_into("<iii", fixture, 0x440, (0x1003 if name=="bypass" else 0x1080)-0x2040,
                         0x1090-0x2040, 0x10a0-0x2040)
        struct.pack_into("<I", fixture, 0x4e4, 0x10b0)
        path = root / ("rewrite-" + name + ".exe")
        path.write_bytes(fixture)
        site = 0x100e + len(setup)
        commands = f"asm func:entry 128\nexplain {site:x}[1] 4\nxref 1090\n"
        out = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"], input=commands.encode(), timeout=20)
        asm, page, refs = map(json.loads, out.splitlines())
        assert ("=> [2] +0x10a0" in str(asm["lines"])) == remap, (name, asm)
        assert page["lines"][0]["rva"] == 0x1090, (name, page)
        assert ("raw slot 1, input remapped to index 2" in page["scope"]) == remap, (name, page)
        assert not any(v["text"]=="indirect-jump" for v in refs["lines"]), (name, refs)

    # Match a table and selector along the same path. Both cross-products
    # point to a third, executable function and must remain absent.
    for name, code in (
        ("branches", "85 ff 74 0b 48 8d 15 35 10 00 00 31 c9 eb 0c 48 8d 15 4a 10 00 00 b9 01 00 00 00"),
        ("flags", "48 8d 15 39 10 00 00 4c 8d 05 52 10 00 00 31 c9 85 ff 49 0f 45 d0 0f 95 c1"),
    ):
        # The join and the definitions may occupy different queue pages.
        for gap in (0, 15, 16, 31):
            setup = raw(code) + b"\x90"*gap
            data = program(setup + raw("48 63 04 8a 48 01 d0 ff e0"))
            struct.pack_into("<ii", data, 0x440, 0x1080-0x2040, 0x10a0-0x2040)
            struct.pack_into("<ii", data, 0x460, 0x10a0-0x2060, 0x1090-0x2060)
            check("paired-" + name + (f"-{gap}" if gap else ""), data, 0x1007 + len(setup), {0x1080,0x1090})

    # State 1 reaches state 2, then an exit. State 0 is not a predecessor.
    data = program(one)
    struct.pack_into("<iii", data, 0x440, 0x1030-0x2040, 0x1020-0x2040, 0x1040-0x2040)
    data[0x220:0x227] = raw("b9 02 00 00 00 eb de")
    data[0x230] = data[0x240] = 0xc3
    path = root / "finite-states.exe"
    path.write_bytes(data)
    out = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"],
                                  input=b"asm func:entry 128\nexplain entry 128\nexplain detail=full entry 128\n", timeout=20)
    for page in map(json.loads, out.splitlines()):
        assert "partial:" not in page["scope"] and " -> +0x1020, +0x1040" in str(page["lines"]), page
        assert all(v["rva"]!=0x1030 for v in page["lines"]), page

    selected = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"],
                    input=b"explain 1013[1] 2\nexplain 1013[2] 2\nexplain 1013[0] 2\n", timeout=20)
    first, second, hole = map(json.loads, selected.splitlines())
    assert first["lines"][0]["rva"] == 0x1020 and second["lines"][0]["rva"] == 0x1040, (first, second)
    assert "selector range unproven" not in first["scope"] and "error" in hole, (first, hole)

    # A saved register across an opaque callback is useful as an origin,
    # but cannot turn an ABI convention into an unconditional code edge.
    check("abi", program(raw("48 89 cb ff d2 48 8b 03 ff 60 18")), 0x1008, set(),
          via="[[entry.rcx]+0x18] (ABI)", partial=True)
    check("abi-constant", program(raw("48 8d 1d 39 10 00 00 ff d2 ff 63 18")), 0x1009, set(),
          via="[image+0x2040+0x18] (ABI)", partial=True)

    # Mask 5 can only select 0,1,4,5. The other slots contain real functions.
    def table(data, base=BASE):
        for i, addr in enumerate((0x1080, 0x1090, 0x10a0, 0x10a0, 0x1090, 0x1080)):
            struct.pack_into("<Q", data, 0x440 + 8*i, base + addr)
        return data

    prefix = raw("48 8d 15 39 10 00 00")
    transfer = raw("ff 24 ca")
    check("mask", table(program(prefix + raw("83 e1 05") + transfer)), 0x100a, {0x1080, 0x1090})
    check("early-mask", table(program(raw("83 e1 05 48 8d 15 36 10 00 00") + transfer)),
          0x100a, {0x1080, 0x1090})
    check("literal", table(program(prefix + raw("b9 04 00 00 00") + transfer)), 0x100c, {0x1090})
    check("selected", table(program(prefix + raw("b9 07 00 00 00 83 e1 05") + transfer)),
          0x100f, {0x1080})
    check("partial-register", table(program(prefix + raw("80 e1 05") + transfer)), 0x100a,
          set(), partial=True)
    data = table(program(prefix + raw("83 e1 05") + transfer))
    struct.pack_into("<Q", data, 0x460, 0)
    check("bad-field", data, 0x100a, {0x1080, 0x1090}, partial=True)
    base = 0x400000
    data = table(program(raw("83 e1 05 ff 24 cd 40 20 40 00"), base), base)
    check("absolute", data, 0x1003, {0x1080, 0x1090})

    # Threaded byte dispatch. Alias many byte values to the same local
    # return, and make the last byte select a different destination.
    data = program(raw("0f b6 c1 48 8d 15 f6 11 00 00 ff 24 c2"))
    data.extend(bytes(0x800))
    section = 0x98 + 240 + 40
    struct.pack_into("<I", data, section+8, 0xa00)
    struct.pack_into("<I", data, section+16, 0xa00)
    for i in range(10):
        data[0x210+i*6:0x216+i*6] = b"\xb8" + struct.pack("<I", i) + b"\xc3"
    for i in range(256):
        target = 0x1010 + (9 if i == 255 else i % 9)*6
        struct.pack_into("<Q", data, 0x600+i*8, BASE + target)
    path = root / "byte-code.exe"

    def inspect(buf):
        path.write_bytes(buf)
        cmd = b"asm func:entry 64\nexplain 100a[0] 3\nexplain 100a[255] 3\nexplain 100a[256] 3\nxref 1046\n"
        result = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off"], input=cmd, timeout=20)
        return list(map(json.loads, result.splitlines()))

    page, first, last, beyond, refs = inspect(data)
    assert "table +0x2200[0..255], 10 targets" in str(page["lines"]), page
    assert "unresolved" not in page["scope"] and "error" in beyond, (page, beyond)
    assert first["lines"][0]["rva"] == 0x1010 and last["lines"][0]["rva"] == 0x1046, (first, last)
    assert [(r["rva"], r["text"]) for r in refs["lines"]] == [(0x100a, "indirect-jump")], refs
    # Same table through a register, with an unrelated bytecode PC
    # increment and store scheduled between the table's LEA and MOVZX.
    scheduled = data.copy()
    code = raw("48 8d 15 f9 11 00 00 48 83 c5 02 0f b6 c1 89 06 48 8b 04 c2 ff e0")
    scheduled[0x200:0x200+len(code)] = code
    for i in range(256):
        struct.pack_into("<Q", scheduled, 0x600+i*8, BASE+0x1016+(i % 9)*6)
    path.write_bytes(scheduled)
    form, target = map(json.loads, subprocess.check_output(
        [exe, path, "--json=v1", "--session=full"], input=b"asm func:entry 48\nexplain 1014[255] 4\n", timeout=20
    ).splitlines())
    assert "9 targets" in str(form) and target["lines"][0]["rva"] == 0x1028, (form, target)

    # A bytecode cursor can move after MOVZX without changing the
    # selector or table. The same holds when -Oz materializes a small
    # constant via PUSH / POP. Updating either input invalidates the proof.
    for step, valid in (("48 ff c6", True), ("48 ff ce", True),
                        ("6a 43 5b", True), ("6a 43 58", False), ("6a 43 5a", False),
                        ("48 ff c0", False), ("48 ff ca", False)):
        code = raw("0f b6 16 48 8d 05 f6 11 00 00 " + step + " 48 8b 04 d0 49 89 d5 ff e0")
        scheduled[0x200:0x216] = code
        path.write_bytes(scheduled)
        cmd = b"asm func:entry 48\nexplain 1014[255] 4\nxref 1028\n"
        form, target, refs = map(json.loads, subprocess.check_output(
            [exe, path, "--json=v1", "--session=full", "--gpu=off"], input=cmd, timeout=20
        ).splitlines())
        if valid:
            assert "9 targets" in str(form) and target["lines"][0]["rva"] == 0x1028, (step, form, target)
            assert [(v["rva"], v["text"]) for v in refs["lines"]] == [(0x1014, "indirect-jump")], refs
        elif step == "6a 43 5a":
            # POP replaces the byte index with the literal 67. No
            # other slot (including 255) is a reachable successor.
            assert any(v["text"].endswith(" -> +0x102e") for v in form["lines"]), form
            assert "error" in target and not refs["lines"], (target, refs)
        else:
            assert "unresolved" in form["scope"] and "error" in target and not refs["lines"], (step, form, target, refs)

    # More returning dispatch arms than fit in the ordinary predecessor
    # walk. Each loads a fresh byte, then shares one physical JMP.
    def shared_dispatch(count, corrupt):
        body = bytearray()
        starts = []
        for i in range(count + 1):
            starts.append(0x1000 + len(body))
            body += raw("48 8d 05") + struct.pack("<i", 0x2010 - (starts[-1] + 7))
            body += raw("48 63 d2 0f b6 16 48 ff c6 48 8b 04 d0 49 89 d5")
            if i == 0:
                jump = 0x1000 + len(body)
                body += raw("ff e0")
            else:
                if i == count and corrupt:
                    body += raw("48 89 c8")
                body += b"\xe9" + struct.pack("<i", jump - (0x1000 + len(body) + 5))
        buf, _ = pe_functions([body])
        size = 16 + 8 * 256
        struct.pack_into("<I", buf, section + 8, size)
        struct.pack_into("<I", buf, section + 16, size)
        buf.extend(bytes(4))
        for i in range(256):
            buf.extend(struct.pack("<Q", BASE + starts[1 + i % count]))
        path.write_bytes(buf)
        cmd = f"asm func:entry 12\nexplain {jump:x}[255] 1\n"
        return list(map(json.loads, subprocess.check_output(
            [exe, path, "--json=v1", "--session=full", "--gpu=off"], input=cmd.encode(), timeout=20
        ).splitlines())), starts[1 + 255 % count]

    # Below the join limit the addresses can already be known, but a
    # merged register definition can still lose the mapping by selector.
    for count in (4, 72):
        (page, target), expected = shared_dispatch(count, False)
        destinations = ("+0x1019, +0x1035, +0x1051, +0x106d" if count == 4
                        else f"table +0x2010[0..255], {count} targets")
        assert page["lines"][6]["text"] == "jmp rax -> " + destinations, page
        assert "unresolved" not in page["scope"] and target["lines"][0]["rva"] == expected, target
        (page, target), _ = shared_dispatch(count, True)
        assert "unresolved" in page["scope"] and "error" in target, (page, target)

    # Exclude adjacent real callbacks when an earlier byte comparison
    # allows only selectors 0 and 1.
    guarded = data.copy()
    guarded[0x200:0x210] = raw("80 f9 01 77 0a 0f b6 c1 ff 24 c5 00 22 40 00 c3")
    struct.pack_into("<Q", guarded, 0x98+24, 0x400000)
    for i in range(256):
        struct.pack_into("<Q", guarded, 0x600+i*8, 0x401010+min(i,2)*6)
    path.write_bytes(guarded)
    guarded_page, excluded = map(json.loads, subprocess.check_output(
        [exe, path, "--json=v1", "--session=full"], input=b"asm func:entry 48\nxref 101c\n", timeout=20
    ).splitlines())
    assert " -> +0x1010, +0x1016" in str(guarded_page) and not excluded["lines"], (guarded_page, excluded)

    for i in (0, 128, 255):
        broken = data.copy()
        struct.pack_into("<Q", broken, 0x600 + 8*i, 0)
        page, first, last, _, refs = inspect(broken)
        assert "unresolved" in page["scope"] and "error" in first and "error" in last, page
        assert not refs["lines"], refs


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        os.environ['DFA_CACHE'] = str(Path(work) / 'cache')
        run(sys.argv[1], Path(work))
