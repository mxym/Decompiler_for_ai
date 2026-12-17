"""Static PE64 fixtures: opening each outline row must reach its actual code."""
import json
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

from test_native_query import program


def query(exe, path, *commands, compact=False):
    mode = "--session-compact" if compact else "--session"
    data = subprocess.check_output([exe, path, mode, "--gpu=off"],
                                   input=("\n".join(commands) + "\n").encode(), timeout=30)
    replies = [json.loads(line) for line in data.splitlines()]
    assert len(replies) == len(commands)
    return replies


# Keep the top of the function visible: a non-collapsing stream of arithmetic.
PREFIX = bytes.fromhex("83 c0 01 c1 c8 03") * 2110 + b"\x90" * 32
LOOP = bytes.fromhex("85 c9 74 06 01 d0 ff c9 75 fa")


def check(exe, path, suffix, offsets, move=0):
    prefix = PREFIX + b"\x90" * move
    data, starts = program([b"\xc3" * 33, prefix + suffix] if move else [prefix + suffix])
    path.write_bytes(data)
    entry = starts[-1]
    base = entry + len(prefix)
    ask = f"explain 0x{entry:x}"
    page, following = query(exe, path, ask, "next")
    n = page["outline_rows"]
    rows = page["lines"][:n]
    assert [r["rva"] - base for r in rows] == offsets, page
    used = page["next_skip"]
    assert n <= 4 and used == 12 - n and page["lines"][n]["rva"] == entry
    first, second, explicit = query(exe, path, f"{ask} {used}", f"{ask} 12 {used}", f"{ask} 12")
    assert first["lines"] == page["lines"][n:] and second == following
    assert "outline_rows" not in explicit and "outline_rows" not in following
    for number, delta in enumerate(offsets, 1):
        rva = base + delta
        _, raw, literal, _, body, fragment = query(exe, path,
            ask, f"asm @{number} 1", f"asm 0x{rva:x} 1",
            ask, f"explain @{number}", f"{ask} 12 0 0x{rva:x}")
        assert raw == literal and raw["lines"][0]["rva"] == rva, raw
        assert body == fragment and body["lines"][0]["rva"] == rva, body
    return base, [r["text"] for r in rows], page["scope"]


def dispatch(n):
    # Two/three guarded cases and a default. The target offsets are relative
    # to the table, not to the indirect jump or the function entry.
    code = bytearray.fromhex("0f b7 c8 81 f9 00000000 0f 87 00000000 49 89 d4 "
                             "0f b7 c8 48 8d 15 00000000 48 63 0c 8a 48 01 d1 "
                             "4c 89 64 24 40 ff e1")
    struct.pack_into("<I", code, 5, n - 1)
    struct.pack_into("<i", code, 11, 0x80 - 15)
    struct.pack_into("<i", code, 24, 0x100 - 28)
    code.extend(b"\xcc" * (0x100 - len(code)))
    code[0x80] = 0xc3
    for i in range(n):
        dest = 0x40 + 8 * i
        code[dest:dest+6] = b"\xb8" + struct.pack("<I", 20 + i) + b"\xc3"
        code.extend(struct.pack("<i", dest - 0x100))
    return code


def supplement(exe, path):
    # The existing five rows are the table, cases 0/2/4 and default.
    # Put a loop in an unlisted arm. Up to three long entry-branch
    # destinations compete for the remaining three slots.
    block = bytes.fromhex("83 c0 01 c1 c8 03") * 710
    edge = b"\x0f\x84" + struct.pack("<i", 420)
    pad = b"\x90" * 24
    gap = pad + b"\xeb\x01\xcc"

    def make(extra, start=gap, end=b"\xc3", arm=1):
        prefix = b"".join(block[:600] + (edge if i < extra else b"") + block[600:]
                          for i in range(3)) + b"\x90" * 32
        switch = dispatch(5)
        struct.pack_into("<i", switch, 0x100 + 4 * arm, 0x80)
        switch.extend(b"\xcc" * (0x180 - len(switch)))
        path.write_bytes(program([prefix + switch + start + LOOP + end])[0])
        return 0x1000 + len(prefix)

    for extra in (0, 2, 3):
        ip = make(extra)
        anchors = [ip + x for x in (0, 0x40, 0x50, 0x60, 0x80)]
        anchors.extend(0x1000 + 600 + i * (len(block) + len(edge)) + 426 for i in range(extra))
        if len(anchors) < 8:
            anchors.append(ip + 0x180 + len(gap) + 4)
        page, following, _, case = query(exe, path, "explain entry", "next", "explain entry", "explain @1[1]")
        assert case["lines"][0]["rva"] == ip + 0x180
        n = page["outline_rows"]
        assert [r["rva"] for r in page["lines"][:n]] == anchors
        assert page["next_skip"] == 12 - n >= 4 and page["lines"][n]["rva"] == 0x1000
        first, second = query(exe, path, f"explain entry {12-n}", f"explain entry 12 {12-n}")
        assert first["lines"] == page["lines"][n:] and following == second
        for i, address in enumerate(anchors, 1):
            _, raw, _, part = query(exe, path, "explain entry", f"asm @{i} 1", "explain entry", f"explain @{i}")
            assert raw["lines"][0]["rva"] == part["lines"][0]["rva"] == address

    make(0, end=b"\xff\xe0")
    partial, = query(exe, path, "explain entry")
    assert partial["outline_rows"] == 6 and "partial: unresolved indirect jump" in partial["scope"]
    make(0, end=b"\xcd\x80\xc3")
    interrupted, = query(exe, path, "explain entry")
    assert interrupted["outline_rows"] == 5 and "interrupt transfer" in interrupted["scope"]
    for start, arm in ((pad, 0), (b"", 1)):  # same trace, or right beside an existing entry
        make(0, start=start, arm=arm)
        same, = query(exe, path, "explain entry")
        assert same["outline_rows"] == 5


def edge_return(exe, path):
    # A far edge with a short, independently decodable fall-through path.
    block = bytes.fromhex("83 c0 01 c1 c8 03") * 2110
    prefix = b"\x0f\x84" + struct.pack("<I", len(block)) + block
    head = 0x1000 + len(prefix)
    label = "taken from +0x1000 (jz)"
    for suffix, length in ((bytes.fromhex("85 d2 74 02 ff c0 c3"), 6), (b"\x90" * 23 + b"\xc3", 23)):
        path.write_bytes(program([prefix + suffix])[0])
        for compact in (False, True):
            page, after, second, prior, _, jump, direct = query(exe, path,
                "explain entry", "next", "explain entry 12 11", "explain entry 11",
                "explain entry", "explain @1", f"explain entry 12 0 0x{head:x}", compact=compact)
            assert page["outline_rows"] == 1 and page["next_skip"] == 11
            assert page["lines"][0] == {"rva": head, "text": f"{label}; CFG fall-through to ret +0x{head+length:x}"}
            assert page["lines"][1:] == prior["lines"] and after["lines"] == second["lines"]
            assert jump["lines"] == direct["lines"] and jump["lines"][0]["rva"] == head
    for suffix in (
        b"\xc3", b"\x90" * 24 + b"\xc3",              # bare RET, 25 instructions
        bytes.fromhex("e8 01 00 00 00 c3 c3"),         # direct call
        bytes.fromhex("ff d0 c3"), bytes.fromhex("eb 01 cc c3"),
        bytes.fromhex("ff e0"), bytes.fromhex("90 cb"),  # unknown jump, far return
        bytes.fromhex("0f 0b c3"), bytes.fromhex("cd 80 c3"),
        bytes.fromhex("0f 05 c3"), bytes.fromhex("85 d2 74 01 c3 90"),
    ):
        path.write_bytes(program([prefix + suffix])[0])
        page, = query(exe, path, "explain entry")
        assert page["lines"][0] == {"rva": head, "text": label}, page

    # The same return edge is present with either seven or eight rows.
    # A separate late cycle fills the last slot; the full preview is immutable.
    header = b"".join(b"\x0f\x84" + struct.pack("<i", target - 6*(i+1))
                      for i, target in enumerate((140, 203, 263)))
    header += block[:120] + bytes.fromhex("eb 03 31 c0 c3")
    arm = block[:600] + b"\x0f\x84" + struct.pack("<i", 420) + block[600:4260]
    before = header + arm * 3 + b"\x0f\x85" + struct.pack("<i", -len(arm)-6)
    for tail, n in ((b"", 7), (b"\xeb\x01\xcc" + b"\x90" * 32 + LOOP, 8)):
        path.write_bytes(program([before + tail + b"\xc3"])[0])
        page, = query(exe, path, "explain entry")
        assert page["outline_rows"] == n and page["next_skip"] == 12 - n
        suffix = "; CFG fall-through to ret +0x108e" if n == 7 else ""
        assert page["lines"][0] == {"rva": 0x108c, "text": label + suffix}


def rich_cycle_with_late_small_switch(exe, path):
    prefix = bytes.fromhex("83 c0 01 c1 c8 03") * 64
    (image, (entry,)) = program([prefix + LOOP + dispatch(5)])
    path.write_bytes(image)
    head = entry + len(prefix) + 4
    for compact in (False, True):
        full, page, following, explicit, _, asm, _, part, direct = query(
            exe, path, "explain entry 4096", "explain entry", "next", "explain entry 12 11",
            "explain entry", "asm @1 1", "explain entry", "explain @1",
            f"explain entry 12 0 0x{head:x}", compact=compact)
        assert any("switch (ecx " in row["text"] and "4:" in row["text"] for row in full["lines"]), full
        assert page["lines"][0] == {"rva": head, "text": f"CFG cycle: back from +0x{head+4:x}"}, page
        assert page["outline_rows"] == 1 and page["next_skip"] == 11
        assert following["lines"] == explicit["lines"] and following["next_skip"] == 23
        assert asm["lines"][0]["rva"] == part["lines"][0]["rva"] == head
        assert part["lines"] == direct["lines"]

    # The table owns the first reading window in this variant.
    switch = dispatch(5)
    struct.pack_into("<i", switch, 0x104, len(switch) - 0x100)
    path.write_bytes(program([switch + prefix + LOOP + b"\xc3"])[0])
    for compact in (False, True):
        first, = query(exe, path, "explain entry", compact=compact)
        assert "outline_rows" not in first and first["next_skip"] == 12
        assert any("switch (ecx " in row["text"] for row in first["lines"]), first


def rotated_loop_entry(exe, path):
    # Rotate the layout, not the program: the ordinary entry is after the
    # physical target of the backward branch.
    prefix = bytes.fromhex("83 c0 01 c1 c8 03") * 64
    for shape in ("single", "double", "nested", "acyclic"):
        code = bytearray(prefix)
        labels, fixes = {}, []

        def label(name):
            labels[name] = len(code)

        def emit(raw):
            code.extend(bytes.fromhex(raw))

        def jump(opcode, name):
            emit(opcode)
            fixes.append((len(code), name))
            code.append(0)

        if shape == "acyclic":
            jump("eb", "work")
            label("store")
            emit("b8 03 00 00 00 c3")
            label("work")
            emit("85 c9")
            label("latch")
            jump("75", "store")
            emit("b8 07 00 00 00 c3")
        else:
            if shape == "double":
                emit("45 85 c0")
                jump("74", "store")
            jump("eb", "work")
            label("store")
            emit("01 d0 ff c9")
            jump("74", "exit")
            label("work")
            if shape == "nested":
                emit("85 f6")
                jump("74", "apply")
                label("inner")
                emit("ff ce")
                jump("75", "inner")
            label("apply")
            emit("6b d2 03 31 d0")
            label("latch")
            jump("eb", "store")
            label("exit")
            emit("c3")
        for i, name in fixes:
            code[i] = (labels[name] - i - 1) & 0xff
        path.write_bytes(program([bytes(code)])[0])
        for compact in (False, True):
            if shape == "acyclic":
                page, = query(exe, path, "explain entry", compact=compact)
                assert "outline_rows" not in page, page
                continue
            head, work, latch = (0x1000 + labels[n] for n in ("store", "work", "latch"))
            anchor = work if shape == "single" else head
            description = (f"CFG cycle: entry +0x{work:x}; back from +0x{latch:x} to +0x{head:x}"
                           if shape == "single" else f"CFG cycle: back from +0x{latch:x}")
            page, continuation, again, fragment, by_address, second = query(
                exe, path, "explain entry", "next", "explain entry", "explain @1",
                f"explain entry 12 0 0x{anchor:x}", "explain entry 12 11", compact=compact)
            pages = (page, continuation, again, fragment, by_address, second)
            if compact:
                assert [p.get("scope_ref") for p in pages] == [None, "prev", "prev", None, "prev", None]
                scope = None
                for p in pages:
                    if p.pop("scope_ref", None) == "prev":
                        assert "scope" not in p and scope is not None
                        p["scope"] = scope
                    else:
                        scope = p["scope"]
            else:
                assert all("scope" in p and "scope_ref" not in p for p in pages)
            assert page == again and page["outline_rows"] == 1 and page["next_skip"] == 11
            assert page["lines"][0] == {"rva": anchor, "text": description}, page
            assert fragment == by_address and fragment["lines"][0]["rva"] == anchor
            assert "outline_rows" not in fragment and "outline_rows" not in by_address
            assert continuation == second, continuation


def rich_cycle(exe, path):
    prefix = bytes.fromhex("83 c0 01 c1 c8 03") * 64
    head = 0x1000 + len(prefix) + 4
    path.write_bytes(program([prefix + LOOP + b"\x89\x02\xc3"])[0])
    ask = "explain entry"
    # Even when a different view warmed the layout, the first two
    # unmodified pages are the basis of the shortcut.
    for compact in (False, True):
        warm, page, after, second, body, _, asm, _, part, direct, explicit = query(
            exe, path, ask + " 12", ask, "next", ask + " 12 11", ask + " 11",
            ask, "asm @1 1", ask, "explain @1", f"{ask} 12 0 0x{head:x}",
            ask + " 12 0 0x1000", compact=compact)
        assert page["outline_rows"] == 1 and page["next_skip"] == 11
        assert page["lines"][0] == {"rva": head, "text": f"CFG cycle: back from +0x{head+4:x}"}
        assert page["lines"][1:] == body["lines"] and after["lines"] == second["lines"]
        assert after["next_skip"] == second["next_skip"] == 23
        assert asm["lines"][0]["rva"] == part["lines"][0]["rva"] == head
        assert part["lines"] == direct["lines"] and warm["lines"] == explicit["lines"]
        assert not any("outline_rows" in r for r in (warm, after, second, body, part, direct, explicit))
    for opt in ("--native-limit=12", "--native-skip=0", "--from=0x1000"):
        direct = json.loads(subprocess.check_output(
            [exe, path, "--explain=entry", "--gpu=off", "--json", opt], timeout=30))
        assert "outline_rows" not in direct and direct["lines"] == warm["lines"]
    # A cycle anchor uses one row of its own. The body then charges
    # independent entry copies against the same budget as a plain page.
    copies = bytes.fromhex("48 89 cb 48 89 d6 44 89 c7")
    path.write_bytes(program([copies + prefix + LOOP + b"\x89\x02\xc3"])[0])
    for compact in (False, True):
        page, after, body, second, _, anchor = query(
            exe, path, ask, "next", ask + " 9", ask + " 12 9", ask, "asm @1 1", compact=compact)
        assert page["outline_rows"] == 1 and page["next_skip"] == 9, page
        assert page["lines"][1:] == body["lines"] and after["lines"] == second["lines"]
        assert anchor["lines"][0]["rva"] == head + len(copies)
    for code, scope in (
        (prefix + LOOP + b"\xff\xe0", "partial: unresolved indirect jump"),
        (prefix + LOOP, "partial: extent ends at fall-through"),
        (bytes.fromhex("d1 f8") * 64 + LOOP + b"\x89\x02\xc3", "assembly"),
        (LOOP + prefix + b"\xc3", "pseudo-C"),  # visible on the first page
        (b"\x90" * 200 + LOOP + b"\xc3", "pseudo-C"),  # short after folding
    ):
        path.write_bytes(program([code])[0])
        page, again = query(exe, path, ask, ask)
        assert "outline_rows" not in page and page == again and scope in page["scope"], page
        if scope == "assembly":
            assert page["scope"].startswith("assembly")

    # Same-sized bodies, some without a qualifying cycle. Exercise both
    # signs of the memo, more functions than fit in the interactive LRU,
    # then reuse the same path and RVAs in a fresh session.
    yes = prefix + LOOP + b"\xc3"
    no = prefix + b"\x90" * len(LOOP) + b"\xc3"
    data, starts = program([yes, no] * 6)
    path.write_bytes(data)
    commands = [f"explain 0x{x:x}" for x in starts]
    pages = query(exe, path, *commands, *commands)
    assert pages[:len(starts)] == pages[len(starts):]
    for i, page in enumerate(pages[:len(starts)]):
        if i % 2:
            assert "outline_rows" not in page
        else:
            assert page["lines"][0]["rva"] == starts[i] + len(prefix) + 4
    path.write_bytes(program([no])[0])
    page, = query(exe, path, ask)
    assert "outline_rows" not in page


def table_preview(exe, path):
    # More than one row of mappings, but well below a full page of them.
    # A summary must not consume any mapping or change explicit pages.
    code = dispatch(8)
    struct.pack_into("<I", code, 5, 24)
    code[0x100:] = b"".join(struct.pack("<i", 0x40+8*(i%8)-0x100) for i in range(25))
    path.write_bytes(program([code])[0])
    for compact in (False, True):
        head, following, again, arm, _, table, _, body = query(
            exe, path, "explain entry", "next", "explain entry", "explain @1[23]",
            "explain entry", "explain @1[*] 128", "explain entry", "decompile entry 128", compact=compact)
        expected = head.copy()
        if compact:
            del expected["scope"]
            expected["scope_ref"] = "prev"
        assert again == expected, (head, again)
        assert head["outline_rows"] == 1 and head["limited"], head
        top = head["lines"][0]
        assert top["rva"] == 0x1028 and "ecx[0..24]" in top["text"], top
        assert "8 targets" in top["text"] and "default +0x1080" in top["text"], top
        assert ":+0x1040" not in str(head) and "[0,8,16,24]:+0x1040" in str(following), following
        used = head["next_skip"]
        assert 0 < used < 12
        first, explicit, full = query(exe, path, f"explain entry {used}", f"explain entry 12 {used}",
                                      "explain entry 128", compact=compact)
        assert head["lines"][1:] == first["lines"] and explicit == following, (head, explicit)
        assert "outline_rows" not in full and "outline_rows" not in body
        assert "[0,8,16,24]:+0x1040" in str(full) and "24:+0x1040" in str(body), (full, body)
        assert str(full).count(":+0x1040") == 1 and str(body).count(":+0x1040") == 4
        assert arm["lines"][0]["rva"] == 0x1078, arm
        assert [x["rva"] for x in table["lines"]] == [0x1040+8*(i%8) for i in range(25)], table

    # Two full masks, including bit 31, and a final partial row. A page
    # may start on any one of them. Switching views must not reuse text.
    struct.pack_into("<I", code, 5, 66)
    code[0x100:] = b"".join(struct.pack("<i", 0x40+8*(i%8)-0x100) for i in range(67))
    path.write_bytes(program([code])[0])
    head, full, detail, again = query(exe, path, "explain entry", "explain entry 128",
                                      "decompile entry 128", "explain entry 128")
    assert full == again
    assert "31:+0x1078" in str(detail) and "63:+0x1078" in str(detail)
    pages = query(exe, path, f"explain entry 1 {head['next_skip']}", "next", "next")
    rows = [p["lines"][0] for p in pages]
    assert [r["rva"] for r in rows] == [0x1028]*3
    assert "[7,15,23,31]:+0x1078" in rows[0]["text"]
    assert "[39,47,55,63]:+0x1078" in rows[1]["text"]
    assert "66:+0x1050, default:+0x1080 }" in rows[2]["text"]
    assert "\n".join(r["text"] for r in rows) in full["lines"][0]["text"]


def run(exe, path):
    table_preview(exe, path)
    edge_return(exe, path)
    rich_cycle(exe, path)
    rotated_loop_entry(exe, path)
    supplement(exe, path)
    rich_cycle_with_late_small_switch(exe, path)
    for n in (4096, 4097):
        code = b"\x90" * (n - 7) + LOOP + b"\x89\x02\xc3"
        path.write_bytes(program([code])[0])
        page, = query(exe, path, "explain entry")
        assert page.get("outline_rows", 0) == (0 if n == 4096 else 2)
    for move in (0, 91):
        ip, labels, _ = check(exe, path, LOOP + b"\x89\x02\xc3", [4, 10], move)
        assert labels == [f"CFG cycle: back from +0x{ip+8:x}",
                          f"join from +0x{ip+2:x} and +0x{ip+8:x} (fall-through); return path: ret +0x{ip+12:x}"]
    diamond = bytes.fromhex("85 c9 74 07 b8 01000000 eb 05 b8 02000000 89 02 c3")
    ip, labels, _ = check(exe, path, diamond, [16])
    assert labels[0].startswith(f"join from +0x{ip+9:x} and +0x{ip+11:x} ")
    returns = bytes.fromhex("85 c9 74 06 b8 01000000 c3 b8 02000000 c3")
    ip, labels, _ = check(exe, path, returns, [4, 10])
    assert labels == [f"return path: ret +0x{ip+d:x}" for d in (9, 15)]
    _, labels, scope = check(exe, path, LOOP + b"\xff\xe0", [4, 10])
    assert "partial: unresolved indirect jump" in scope and "ret" not in " ".join(labels)
    for n in (2, 3):
        ip, labels, _ = check(exe, path, dispatch(n), [0, 0x40, 0x80])
        assert labels[0] == f"switch ecx[0..{n-1}] at +0x{ip+40:x}"
        for i in range(n):
            _, case = query(exe, path, "explain entry", f"explain @1[{i}]", compact=True)
            assert case["lines"][0]["rva"] == ip + 0x40 + 8 * i, case
    alias = dispatch(2)
    alias[-4:] = alias[-8:-4]
    _, labels, _ = check(exe, path, alias, [0x40, 0x80])
    assert not any(label.startswith("switch ") for label in labels)
    for tail in (
        "c3",                         # size alone
        "85 c9 74 00 c3",             # both successors are the same
        "85 c9 74 01 c3 eb fd",       # backward jump to RET, no path back
        "85 c9 74 02 0f 0b c3",       # UD2 isn't a second return
        "85 c9 74 01 b8 00000000 c3", # overlap
        "cd 80 ff c9 75 fa c3",       # an interrupt cannot prove a cycle
        "eb 04 ff c9 75 fc c3 c3",    # unreachable loop and return
    ):
        path.write_bytes(program([PREFIX + bytes.fromhex(tail)])[0])
        page, = query(exe, path, "explain entry")
        assert "outline_rows" not in page, (tail, page)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        run(sys.argv[1], Path(folder) / "outline.exe")
