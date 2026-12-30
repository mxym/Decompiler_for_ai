"""Independent dispatchers, returning state writes, and false witnesses."""
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

from test_native_switch_closure import emit, fixture


def inspect(exe, root, data, *queries, compact=False):
    path = root / "dispatch.exe"
    path.write_bytes(data)
    raw = subprocess.check_output(
        [exe, path, "--json=v1", "--session" if compact else "--session=full", "--gpu=off"],
        input=("\n".join(queries) + "\n").encode(),
        env=dict(os.environ, DFA_CACHE=str(root / "cache")), timeout=15)
    answers = list(map(json.loads, raw.splitlines()))
    assert len(answers) == len(queries), (queries, answers)
    return answers


def neighbor(guard=False, adjacent=True):
    data = fixture()
    struct.pack_into("<II", data, 0x98 + 136, 0x20e0, 24)
    struct.pack_into("<III", data, 0x4ec, 0x1080, 0x10c0, 0)

    def header(at, table, rows, compare="", branch="ff e0"):
        prefix = bytes.fromhex("0f b6 41 04 " + compare + " 48 8d 15")
        delta = table - (0x1000 + at + len(prefix) + 4)
        emit(data, at, prefix.hex() + struct.pack("<i", delta).hex() + " 48 63 04 82 48 01 d0 " + branch)
        for i, target in enumerate(rows):
            struct.pack_into("<i", data, table - 0x1c00 + 4*i, target - table)
            emit(data, target - 0x1000, "c3")

    header(0, 0x2000, ((0x1019 if guard else 0x1014), 0x1020, 0x1028, 0x1030,
                       0x1038, 0x1040, 0x1048, 0x1050), "83 f8 08 77 76" if guard else "")
    header(0x80, 0x2020, (0x1094, 0x10a8, 0x10b0), branch="ff e0" if adjacent else "c3 90")
    # The same physical word at 0x2020 decodes into the wrong function
    # from the first base, and can even coincide with a real instruction.
    emit(data, 0x74, "c3")
    emit(data, 0xd0, "48 83 ec 28 e8 27 ff ff ff 48 83 c4 28 c3")
    return data


def resume(write="c6 46 04 03", scheduled="", prefix="56 48 83 ec 20 48 89 ce", source="0f b6 41 04"):
    data = fixture()
    head = bytes.fromhex(prefix + " " + source + " 48 8d 0d")
    code = head + struct.pack("<i", 0x1000 - len(head) - 4)
    code += bytes.fromhex("48 63 04 81 48 01 c8 " + scheduled + " ff e0")
    emit(data, 0, code.hex())
    init = len(code)
    # Only the initialization before arm 3 distinguishes the two entries.
    emit(data, init, "8b 06 89 46 08 8b 4e 08")
    call = init + 8
    emit(data, call, "e8" + struct.pack("<i", 0xd0 - call - 5).hex() + " " + write + " 48 83 c4 20 5e c3")
    emit(data, 0x58, "0f 0b")
    emit(data, 0x60, "0f 0b")
    emit(data, 0xd0, "8d 41 07 c3")
    for i, offset in enumerate((init, 0x58, 0x60, init + 5)):
        struct.pack_into("<i", data, 0x400 + 4*i, offset - 0x1000)
    return data, 0x1000 + init - 2, 0x1000 + call


def paired(reverse=False, gap=0x40, change=""):
    # Two separately selected dispatches, in either physical table order.
    # With the wrong base the neighbor's entries still point into .text.
    data = fixture()
    raw = 0x3200
    table = 0x4000
    opt = 0x98
    data[0x200:] = b"\xcc" * (raw - 0x200) + bytearray(512)
    struct.pack_into("<I", data, opt+56, 0x5000)
    struct.pack_into("<III", data, opt+240+8, 0x3000, 0x1000, 0x3000)
    struct.pack_into("<IIII", data, opt+280+8, 0x100, table, 512, raw)
    struct.pack_into("<II", data, opt+136, table+0xe0, 12)
    struct.pack_into("<III", data, raw+0xe0, 0x1000, 0x1000+gap+0x40, 0)
    emit(data, 0, "45 85 c0 0f 85 " + struct.pack("<i", gap-9).hex())
    sites = []
    for n, off in enumerate((gap, 9) if reverse else (9, gap)):
        start = 0x1000 + off
        base = table + n*16
        load = bytes.fromhex("0f b6 41 04 48 8d 15") + struct.pack("<i", base-start-11)
        load += bytes.fromhex("48 63 04 82")
        if n and change == "before":
            load += bytes.fromhex("4c 89 c2 90 90 90 90")
        load += bytes.fromhex("48 01 c2" if n and change == "sum" else "48 01 d0")
        if n and change == "after":
            load += bytes.fromhex("4c 89 c2 90 90 90 90")
        sites.append(start+len(load))
        load += bytes.fromhex("ff e2" if n and change == "sum" else "ff e0")
        emit(data, off, load.hex())
        for i in range(4):
            target = start+len(load)+4*i
            emit(data, target-0x1000, "c3")
            struct.pack_into("<i", data, raw+16*n+4*i, target-base)
    return data, sites


def check_pair_order(exe, root):
    for reverse, gap, change in ((True, 0x40, ""), (False, 0x2200, ""),
                                 (False, 0x40, "after"), (False, 0x40, "sum"),
                                 (False, 0x40, "before")):
        data, sites = paired(reverse, gap, change)
        first, second = inspect(exe, root, data, *(f"explain {s:x}[*] 16" for s in sites))
        if change == "before":
            # Overwriting the base before ADD invalidates the second use.
            # No justification for trimming the first conditional prefix.
            assert len(first["lines"]) > 4 and not second.get("lines"), (first, second)
            continue
        for answer, site in zip((first, second), sites):
            assert [line["rva"] for line in answer["lines"]] == [
                site + 2 + 4*i for i in range(4)], answer


def check_tables(exe, root):
    for guard, adjacent, size in ((False, True, 8), (False, False, 9), (True, True, 9)):
        site = 0x1017 if guard else 0x1012
        main, caller, other, raw = inspect(exe, root, neighbor(guard, adjacent),
            f"explain {site:x}[*] 16", "explain 10d4[*] 16", "explain 1092[*] 16",
            f"explain {site:x}[8] 1")
        assert len(main["lines"]) == size, main
        assert bool(raw.get("lines")) == (size == 9), raw
        if not guard:
            assert [l["rva"] for l in main["lines"]] == [l["rva"] for l in caller["lines"]], caller
        if adjacent:
            assert [l["rva"] for l in other["lines"]] == [0x1094, 0x10a8, 0x10b0], other
        if size == 9:
            assert main["lines"][-1]["rva"] == 0x1074, main


def check_roots(exe, root):
    def check(accept, write="c6 46 04 03", *, scheduled="", source="0f b6 41 04", change=None):
        data, jump, call = resume(write, scheduled, source=source)
        if change:
            change(data, jump, call)
        xref, calls, edge = inspect(exe, root, data,
            "xref call:10d0 32", "calls entry 32", f"xref {jump+7:x} 8")
        for result in (xref, calls):
            assert [l["rva"] for l in result.get("lines", [])] == ([call] if accept else []), (
                write, scheduled, source, result)
        # Evidence for decoding a block is not proof of an edge.
        assert not edge["lines"], edge

    for code in ("c6 46 04 03", "c7 46 03 00 03 00 00",  # exact and containing stores
                 "48 8d 56 01 c6 42 03 03",  # rebased object alias
                 "31 c9 85 c9 75 04 c6 46 04 03",  # always falls through
                 "0f 98 c1 00 c9 fe c1 88 4e 04",  # SETS, double, increment
                 "c1 e8 1f 00 c0 fe c0 88 46 04"):  # sign extraction, 1 or 3
        check(True, code)
    check(True, "c7 46 04 03 00 00 00", source="8b 41 04")
    for code in ("c6 46 05 03", "c6 46 04 02",            # different field or index
                 "c6 46 04 03 c6 46 04 01",             # overwritten before return
                 "c6 46 04 03 e8 9e 00 00 00",          # call may clobber
                 "c6 46 04 03 89 56 03",                # overlapping unknown write
                 "c6 46 04 03 89 57 03",                # unknown alias
                 "c6 41 04 03", "48 89 d6 c6 46 04 03", # volatile/clobbered object
                 "8d 56 01 c6 42 03 03",                # 32-bit LEA loses pointer
                 "31 c9 85 c9 74 04 c6 46 04 03",       # unreachable
                 "c6 46 04 03 0f 0b"):                  # no normal return
        check(False, code)
    check(False, source="8b 41 04")  # byte write does not establish a dword
    for pair in ("6a 01 5f", "68 01 00 00 00 41 58"):
        check(True, scheduled=pair)
    for pair in ("6a 01 58", "6a 01 5e", "6a 01 5c", "50 5f", "58", "66 6a 01 5f"):
        check(False, scheduled=pair)

    # An instruction-interior address is not made valid by an index write.
    def interior(data, jump, call):
        struct.pack_into("<i", data, 0x40c, jump + 8 - 0x2000)
    check(False, change=interior)

    # A comparison with the entry value still holds after a disjoint
    # object write. The call in state 1 is not part of the proof path.
    for condition in ("74", "75"):
        data, jump, call = resume("80 7e 04 00 " + condition + " 04 c6 46 04 03")
        emit(data, call - 0x1000, "90 " * 5)
        emit(data, 0x58, "e8 73 00 00 00 c3")
        refs, = inspect(exe, root, data, "xref call:10d0")
        assert [l["rva"] for l in refs["lines"]] == ([0x1058] if condition == "75" else []), refs


def secondary(data, end):
    struct.pack_into("<II", data, 0x98 + 136, 0x20e0, 24)
    struct.pack_into("<III", data, 0x4ec, 0x1080, 0x1000 + end, 0)


def compared(at=0, selector="83 f8 07"):
    data = fixture()
    emit(data, at, "56 48 83 ec 20 48 89 ce 0f b6 41 04 85 c0 74 10 " + selector +
         " 75 3b 8b 4e 08 eb 16")
    emit(data, at+0x20, "8b 06 89 46 08 8b 4e 08 eb 06")
    emit(data, at+0x30, "e8" + struct.pack("<i", 0xf0 - at - 0x35).hex() +
         " c6 46 04 07 48 83 c4 20 5e c3")
    emit(data, at+0x50, "0f 0b")
    emit(data, 0xf0, "c3")
    return data


def check_views(exe, root):
    data, jump, call = resume("48 c1 e8 3f 8d 14 00 fe c2 88 56 04")
    for compact in (True, False):
        first, following, explicit, half, tail, picked, same, raw, direct, asm, old = inspect(
            exe, root, data, "explain entry", "next", "explain entry 12",
            "explain entry[*] 2", "next", "explain detail=full @2 6", "explain detail=full entry[3] 6",
            f"explain detail=full {jump:x}[3] 6", "explain entry[*]", "asm @4 1",
            f"explain {jump:x}[*] 8", compact=compact)
        assert "u8[rcx+0x4]" in first["scope"] and "selector range unproven" in first["scope"], first
        assert first["outline_rows"] == 4 and first["next_skip"] == 0, first
        assert following["lines"] == explicit["lines"] and "outline_rows" not in following
        assert first["lines"] == direct["lines"] == half["lines"] + tail["lines"]
        assert half["next_skip"] == 2 and not tail["limited"] and not direct["limited"]
        assert [line["text"] for line in direct["lines"]] == [
            "[0] +0x10d0 -> 1,3", "[1] stop", "[2] stop", "[3] +0x10d0 -> 1,3"], direct
        assert raw["lines"] == same["lines"] == picked["lines"], (raw, same, picked)
        assert "selector range unproven" in picked["scope"]
        assert asm["lines"][0]["rva"] == jump+7, asm
        assert [l["text"] for l in old["lines"]] == [f"[{i}]" for i in range(4)]
    secondary(data, 0x8e)
    emit(data, 0x80, "48 83 ec 28 e8 77 ff ff ff 48 83 c4 28 c3")
    wrapper, arm, inner = inspect(exe, root, data, "explain 1080[*]", "explain 1080[0] 3",
                                  "explain entry[0] 3")
    assert wrapper["lines"] == direct["lines"] and "callee of +0x1084" in wrapper["scope"], wrapper
    assert arm["lines"] == inner["lines"], arm
    secondary(data, 0x93)
    emit(data, 0x89, "e8 72 ff ff ff 48 83 c4 28 c3")
    multiple, = inspect(exe, root, data, "explain 1080[*]")
    assert not multiple.get("lines"), multiple

    # Explicitly checked switches keep their guard and default on the
    # ordinary first page, even if an arm modifies the discriminant.
    data = neighbor(True)
    emit(data, 0x19, "c6 41 04 01 c3")
    head, = inspect(exe, root, data, "explain entry")
    assert "switch" in str(head["lines"]) and "writes on return" not in head["scope"], head

    # Both arms reach the very same code. The selector, not the RVA,
    # distinguishes their last writes.
    data, jump, _ = resume()
    struct.pack_into("<i", data, 0x408, jump+7-0x2000)
    emit(data, jump+7-0x1000, "80 7e 04 02 74 06 c6 46 04 03 eb 04 c6 46 04 01 48 83 c4 20 5e c3")
    alias, = inspect(exe, root, data, "explain entry[*]")
    a, b = alias["lines"][2:4]
    assert a["rva"] == b["rva"] and a["text"] == "[2] -> 1" and b["text"] == "[3] -> 3", alias


def check_nested(exe, root):
    # Nested dispatches reuse a scalar written on the same path as the
    # outer state. A different member or an intervening call invalidates it.
    data, jump, _ = resume()
    emit(data, jump+2-0x1000, "c6 46 0c 02 c6 46 04 03 48 83 c4 20 5e c3")
    emit(data, 0x30, "0f b6 46 0c 48 8d 0d 05 10 00 00 48 63 04 81 48 01 c8 ff e0")
    emit(data, 0x44, "0f 0b")
    emit(data, 0x48, "0f 0b")
    emit(data, 0x4c, "e8 7f 00 00 00 c6 46 04 01 48 83 c4 20 5e c3")
    emit(data, 0x60, "0f 0b")
    emit(data, 0x68, "0f 0b")
    struct.pack_into("<iii", data, 0x404, 0x1060-0x2000, 0x1068-0x2000, 0x1030-0x2000)
    struct.pack_into("<iii", data, 0x440, 0x1044-0x2040, 0x1048-0x2040, 0x104c-0x2040)
    for field in (0x0c, 0x0d):
        data[0x21e] = field
        table, = inspect(exe, root, data, "explain entry[*]")
        row = table["lines"][3]["text"]
        if field == 0x0c:
            assert "if u8[rcx+0xc]=2" in row and "+0x10d0 -> 1" in row, row
        else:
            assert "via?@+0x1042" in row and "+0x10d0 -> 1" in row and " if u8" not in row, row
    # Reading an assumed inner table adds no verified parent CALL. An
    # interior byte in the same table invalidates the conditional walk.
    table, refs = inspect(exe, root, data, "explain entry[*]", "xref call:10d0")
    assert not refs.get("lines"), refs
    struct.pack_into("<i", data, 0x448, 0x104d-0x2040)
    broken, = inspect(exe, root, data, "explain entry[*]")
    assert "jmp@+0x1042" in broken["lines"][3]["text"] and "+0x10d0" not in str(broken), broken

    # A child poll keeps its own writes. Expose its calls once, without
    # replacing the direct parent destination or mixing the state numbers.
    data, jump, call = resume()
    secondary(data, 0xd2)
    data[0x280:0x300] = compared(0x80)[0x280:0x300]
    emit(data, call-0x1000, "e8" + struct.pack("<i", 0x1080-call-5).hex())
    parent, child = inspect(exe, root, data, "explain entry[*]", "explain 1080[*]")
    assert "+0x1080{+0x10f0} -> 3" in parent["lines"][0]["text"], parent
    assert "+0x10f0 -> 7" in child["lines"][0]["text"], child

    # An additional level shares the definitions across the page.
    struct.pack_into("<I", data, 0x98+240+8, 0x200)
    struct.pack_into("<I", data, 0x98+280+8, 0x200)
    struct.pack_into("<II", data, 0x98+136, 0x20e0, 36)
    struct.pack_into("<III", data, 0x4f8, 0x1100, 0x1152, 0)
    data[0x300:0x400] = compared()[0x200:0x300]
    emit(data, 0xb0, "e8 4b 00 00 00")
    page, inner, leaf, repeat = inspect(exe, root, data, "explain entry[*]", "explain 1080[*]",
                                        "explain 1100[*]", "explain entry[*]")
    assert page == repeat, (page, repeat)
    assert "+0x1100{+0x11f0}" in inner["lines"][0]["text"] and "-> 7" in inner["lines"][0]["text"], inner
    assert "+0x11f0 -> 7" in leaf["lines"][0]["text"], leaf
    assert "+0x1080{+0x1100}" in page["scope"] and "+0x1100{+0x11f0}" in page["scope"], page
    assert page["lines"][0]["text"] == "[0] +0x1080 -> 3", page


def saved_object(store="48 89 10", reload="48 8b 4c 24 20", suffix="", disp=0x20):
    data, jump, _ = resume(prefix="56 48 83 ec 30 48 89 ce")
    emit(data, jump+2-0x1000, "c6 46 04 03 48 83 c4 30 5e c3")
    emit(data, 0x30, f"48 89 74 24 {disp:02x} 48 8b 46 10 " + store + " " + reload +
         " c6 41 04 01 " + suffix + " 48 83 c4 30 5e c3")
    struct.pack_into("<iii", data, 0x404, 0x1060-0x2000, 0x1068-0x2000, 0x1030-0x2000)
    emit(data, 0x60, "0f 0b")
    emit(data, 0x68, "0f 0b")
    return data


def check_spills(exe, root):
    def text(**changes):
        page, = inspect(exe, root, saved_object(**changes), "explain entry[*]")
        return page["lines"][3]["text"]

    assert "-> 1 if spill intact" in text()
    assert "-> 1 if spill intact" in text(reload="48 8b 54 24 20 48 89 d1")
    assert text(store="90") == "[3] -> 1"
    assert text(suffix="c6 46 04 02") == "[3] -> 2"
    for change in (dict(store="48 89 10 c6 44 24 22 00"),  # one byte inside the slot
                   dict(store="48 89 14 04"),              # unknown stack index
                   dict(reload="48 8b 4c 24 10", disp=0x10),  # home space
                   dict(reload="8b 4c 24 20"),             # partial pointer
                   dict(store="48 89 10 48 8d 4c 24 20 e8 8a 00 00 00"),
                   dict(store="48 8d 4c 24 23 e8 8d 00 00 00")):  # address passed to a call
        assert "->" not in text(**change), change


def aggregate(copy, result="48 89 f8"):
    data, jump, _ = resume(prefix="56 57 48 83 ec 70 48 89 d6 48 89 cf", source="0f b6 42 04")
    code = "c6 46 04 03 " + copy + " " + result + " 48 83 c4 70 5f 5e c3"
    emit(data, jump+2-0x1000, code)
    emit(data, 0x68, "c6 46 04 03 48 83 c4 70 5f 5e c3")
    emit(data, 0x72, "0f 0b")
    emit(data, 0x76, "0f 0b")
    struct.pack_into("<iii", data, 0x404, 0x1072-0x2000, 0x1076-0x2000, 0x1068-0x2000)
    return data


def check_results(exe, root):
    # A result buffer is distinct only as an explicit assumption. The
    # pointer receiving the result must be the actual RAX at RET.
    writes = "48 89 0f 48 89 4f 08"
    copies = "48 89 07 48 89 fb 48 83 c7 08 48 8d 74 24 20 b9 0a 00 00 00 f3 48 a5"
    bottom = "31 d2 48 89 44 d4 20 48 ff c2 48 83 fa 0a 75 f2 "
    top = "31 d2 48 83 fa 0a 74 0a 48 89 44 d4 20 48 ff c2 eb f0 "
    for code, result in ((writes, "48 89 f8"), (bottom + copies, "48 89 d8"),
                         (top + copies, "48 89 d8")):
        data = aggregate(code, result)
        page, = inspect(exe, root, data, "explain entry[*]")
        assert page["lines"][0]["text"] == "[0] -> 3", page
        assert "assumes separate result buffer" in page["scope"], page
    for code, result in ((writes, "48 89 f0"), ("48 89 07", "48 89 f8"),
                         (writes + " 48 89 04 02", "48 89 f8"),
                         (writes + " c6 46 04 00", "48 89 f8")):
        page, = inspect(exe, root, aggregate(code, result), "explain entry[*]")
        assert not page.get("lines") or "-> 3" not in page["lines"][0]["text"], page


    # A post-call loop is not another use of the callee. Do not follow
    # it when the back edge can reach the call or the prefix instead.
    data, _, _ = resume()
    secondary(data, 0x98)
    emit(data, 0x80, "48 83 ec 28 e8 77 ff ff ff 31 c9 ff c1 83 f9 08 75 f9 48 83 c4 28 c3 cc")
    wrapper, direct, default = inspect(exe, root, data, "explain 1080[*]", "explain entry[*]", "explain 1080")
    assert wrapper["lines"] == direct["lines"] and "callee of +0x1084" in wrapper["scope"], wrapper
    assert "writes on return" not in default["scope"], default
    emit(data, 0x91, "f2")
    back, = inspect(exe, root, data, "explain 1080[*]")
    assert not back.get("lines"), back


def check_sparse(exe, root):
    tested, second, selected, first, unknown, default = inspect(
        exe, root, compared(), "explain entry[*] 1", "next", "explain @1 2",
        "explain entry[7] 2", "explain entry[3]", "explain entry")
    assert "tested values only" in tested["scope"], tested
    assert tested["lines"] == [{"rva": 0x1020, "text": "[0] +0x10f0 -> 7"}], tested
    assert second["lines"] == [{"rva": 0x1015, "text": "[7] +0x10f0 -> 7"}], second
    assert selected["lines"] == first["lines"] and "if u8[rcx+0x4]=7" in selected["scope"], selected
    assert unknown.get("error") == "state not among tested values", unknown
    assert "writes on return" not in default["scope"], default
    wrong, = inspect(exe, root, compared(selector="83 fa 07"), "explain entry[*]")
    assert not wrong.get("lines"), wrong

    # Long chains reuse only a later row's exact set of calls. The link
    # says nothing about the order of the calls or the branch predicates.
    data, jump, _ = resume()
    for i in range(7):
        offset, target = jump+2-0x1000+5*i, 0xd0+2*i
        emit(data, offset, "e8" + struct.pack("<i", target-offset-5).hex())
        emit(data, target, "c3")
        struct.pack_into("<i", data, 0x400+4*i, offset-0x1000)
    emit(data, offset+5, "c6 46 04 01 48 83 c4 20 5e c3")
    front, last, direct, page = inspect(
        exe, root, data, "explain entry", "explain @4 2", "explain entry[6] 2", "explain entry[*] 16")
    assert "preview" in front["scope"] and front["next_skip"] == 0, front
    assert last["lines"] == direct["lines"] and last["lines"], (last, direct)
    assert len(page["lines"]) == 7, page
    assert page["lines"][0]["text"] == "[0] +0x10d0 +calls[1] -> 1", page
    assert page["lines"][6]["text"] == "[6] +0x10dc -> 1", page

    def standalone(i):
        calls = ",".join(f"+0x{0x10d0 + 2*j:x}" for j in range(i, 7))
        return dict(page["lines"][i], text=f"[{i}] {calls} -> 1")

    # The omitted middle row cannot be the target of a preview link.
    assert front["lines"] == page["lines"][:2] + [standalone(2), page["lines"][-1]], front
    for compact in (False, True):
        one, two, pair, more, shifted, full = inspect(
            exe, root, data, "explain entry[*] 1", "next", "explain entry[*] 2", "next",
            "explain detail=full entry[*] 2 1", "explain entry[*] 16", compact=compact)
        assert one["lines"] == [standalone(0)] and two["lines"] == [standalone(1)], (one, two)
        assert pair["lines"] == [page["lines"][0], standalone(1)], pair
        assert more["lines"] == [page["lines"][2], standalone(3)], more
        assert shifted["lines"] == [page["lines"][1], standalone(2)], shifted
        assert full["lines"] == page["lines"], full

    # A page cutting through repeated slots can use another visible
    # subset or an equivalent row, in either direction, without a cycle.
    slots = struct.unpack_from("<7i", data, 0x400)
    struct.pack_into("<7i", data, 0x400, *(slots[i] for i in (0, 1, 2, 3, 0, 1, 2)))
    all_slots, forward, backward = inspect(
        exe, root, data, "explain entry[*] 7", "explain entry[*] 2", "explain entry[*] 3 2")
    assert all_slots["lines"][0]["text"] == "[0] +calls[4] -> 1", all_slots
    assert forward["lines"] == [page["lines"][0], standalone(1)], forward
    assert backward["lines"][:2] == [page["lines"][2], standalone(3)], backward
    assert backward["lines"][2]["text"] == "[4] +0x10d0,+0x10d2 +calls[2] -> 1", backward
    struct.pack_into("<7i", data, 0x400, *(slots[i] for i in (0, 0, 0, 1, 2, 3, 4)))
    twins, = inspect(exe, root, data, "explain entry[*] 2")
    assert twins["lines"][0]["text"] == "[0] +calls[1] -> 1", twins
    assert twins["lines"][1]["text"] == "[1]" + standalone(0)["text"][3:], twins


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exe = Path(sys.argv[1]).resolve()
        root = Path(directory)
        check_tables(exe, root)
        check_pair_order(exe, root)
        check_roots(exe, root)
        check_views(exe, root)
        check_nested(exe, root)
        check_spills(exe, root)
        check_results(exe, root)
        check_sparse(exe, root)
