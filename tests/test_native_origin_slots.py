"""Static stack provenance across joins and loops. The fixtures never execute."""
import struct
import sys
import tempfile
from pathlib import Path

from test_native_elf import image as elf_image
from test_native_elf_split import framed
from test_native_origin_joins import session, text
from test_native_query import program


def check_split_word_stack_value(exe, path):
    from test_native_large_fields import elf

    setup = "48 83 ec 18 "
    low = "66 c7 44 24 0e 34 12 "
    over = "c6 44 24 0f 80 "
    tail = "48 83 c4 18 c3"
    for prefix, load, want, gap in (
            (setup+low+over, "48 0f bf 44 24 0e", "rax=0xffffffffffff8034", False),
            (setup+low+over, "0f bf 44 24 0e", "rax=0xffff8034", False),
            (setup+low+over, "0f b7 44 24 0e", "rax=0x8034", False),
            (setup+over+"c6 44 24 0e 34 ", "0f b7 44 24 0e", "rax=0x8034", False),
            (setup+low+"88 4c 24 0f ", "0f b7 44 24 0e", "", False),
            (setup+low+"85 ff 74 05 "+over, "0f b7 44 24 0e", "", False),
            (setup+low+over+"48 83 c4 08 48 83 ec 08 ", "0f b7 44 24 0e", "", False),
            (setup+low+over, "0f b7 44 24 0e", "", True)):
        body = bytes.fromhex(prefix+load+tail)
        for data, entry in ((elf(body), 0x3000), (program([body])[0], 0x1000)):
            path.write_bytes(data)
            reload = entry+len(bytes.fromhex(prefix))
            stop = reload+len(bytes.fromhex(load))
            q = f"origin {stop:x},rax"+(f" 12 0 {reload:x}" if gap else "")
            cold, asm, warm = session(exe, path, q, f"function-asm {entry:x}", q)
            assert cold==warm, (cold,warm)
            assert any(row["rva"]==reload and "mov" in row["text"] for row in asm["lines"]), asm
            assert any("; m16=0x8034" in row for row in text(cold))==bool(want), (entry,prefix,cold)
            if want:
                assert cold["lines"][0]["rva"]==reload and want in cold["lines"][0]["text"], cold
                assert len(cold["lines"])==3 and all("stack store:" in row["text"] for row in cold["lines"][1:]), cold
                # Origin collects the full proof and slices afterward.
                # A short first page keeps the value and the absolute cursor;
                # the second write is recoverable from the continuation.
                small, rest = session(exe, path, q+" 2", "next")
                assert small["limited"] and small["next_skip"] == 2 and not rest["limited"], (small,rest)
                assert small["lines"] + rest["lines"] == cold["lines"], (cold,small,rest)


def check_joins(exe, path):
    save = "48 89 4c 24 08 "
    load = "48 8b 44 24 08 "
    gate = "45 85 c0 74 01 90 "
    both = gate + "45 85 c9 74 01 90 "
    frame = "55 48 89 e5 48 83 ec 30 "
    finish = "48 83 c4 30 5d "
    cases = {
        "home": save+both+load,
        "untouched": both+load,
        "argument": both+"48 8b 44 24 28",
        "mixed": gate+"85 d2 74 05 48 89 4c 24 28 48 8b 44 24 28",
        # A save through RSP and a reload through RBP designate the same home.
        "frame": save+frame+both+"48 8b 45 10 "+finish,
        "nested": frame+"48 89 4d 10 "+both+"48 8b 45 10 48 89 45 f8 "+both+"48 8b 45 f8 "+finish,
        "reused": frame+"48 89 4d f8 "+both+"48 89 55 f8 "+both+"48 8b 45 f8 "+finish,
        "after_call": frame+"ff d0 48 89 45 f8 "+both+"48 8b 45 f8 "+finish,
        "unknown_call": save+frame+gate+"85 d2 74 02 ff d0 48 8b 45 10 "+finish,
        "frame_changed": save+frame+gate+"45 85 c9 74 03 48 89 d5 48 8b 45 10 "+finish,
        "sp_changed": save+gate+"45 85 c9 74 04 48 83 ec 08 "+load,
        # The optional second store uses a different RSP displacement.
        "two": save+gate+"85 d2 74 0d 48 83 ec 08 4c 89 44 24 10 48 83 c4 08 "+load,
        "partial": save+gate+"85 d2 74 04 88 54 24 09 "+load,
        "other": save+gate+"85 d2 74 04 88 54 24 10 "+load,
        "unknown": save+gate+"85 d2 74 02 89 02 "+load,
        "unknown_index": save+both+"89 54 c4 10 "+load,
        "bounded_index": save+both+"83 e0 03 89 54 c4 10 "+load,
        "possible_index": save+both+"83 e0 03 89 54 c4 08 "+load,
        "byte": save+both+"0f b6 44 24 08",
        "signed": save+both+"0f be 44 24 08",
        # Both loads share one save. The reads precede the join.
        "shared": save+"85 d2 74 07 "+load+"eb 05 "+load,
        "pointer": save+load+"48 8b 40 20 "+gate,
        "shared_pointer": save+"4c 8b 54 24 08 85 d2 74 06 49 8b 42 08 eb 04 49 8b 42 18",
        "earlier_unknown": save+"85 d2 74 04 b0 01 eb 05 "+load,
        # The load runs before the next store, even in the block containing
        # the loop latch. A missing initial save must not become a proof.
        "loop": save+load+"48 89 54 24 08 41 ff c8 75 f1",
        "uninitialized": load+"48 89 54 24 08 41 ff c8 75 f1",
        "invariant": save+load+"41 ff c8 75 f6",
        "late_byte": save+load+"88 54 24 09 41 ff c8 75 f2",
        "loop_copy": frame+"48 89 4d f8 48 8b 45 f8 48 8d 50 04 48 89 55 f8 41 ff c8 75 ef "+finish,
        # R10 starts disjoint, then aliases the read slot on a later lap.
        "late_alias": "4c 8d 54 24 10 "+save+load+"49 89 12 4c 8d 54 24 08 41 ff c8 75 ee",
        "stable_alias": "4c 8d 54 24 10 "+save+load+"49 89 12 4c 8d 54 24 10 41 ff c8 75 ee",
        "too_many": save+gate*35+load,
        "too_many_stores": save+"85 c9 74 05 48 89 54 24 08 "*4+load,
    }
    bodies = [bytes.fromhex(code+" c3") for code in cases.values()]
    data, starts = program(bodies)
    path.write_bytes(data)
    start = dict(zip(cases, starts))
    end = {name: start[name]+len(body)-1 for name, body in zip(cases, bodies)}

    def command(name, reg="rax"):
        return f"origin {end[name]:x},{reg}"

    results = dict(zip(cases, session(exe, path, *(command(k) for k in cases))))
    for name in ("home", "frame", "nested", "other", "bounded_index", "shared", "pointer", "shared_pointer",
                 "earlier_unknown", "invariant", "stable_alias"):
        answer = results[name]
        assert str(answer).count("entry rcx (Win64 arg1)") == 1, (name, answer)
    for name in ("untouched", "mixed", "frame_changed", "sp_changed", "partial", "unknown",
                 "unknown_index", "unknown_call", "possible_index", "uninitialized", "late_byte", "late_alias",
                 "too_many", "too_many_stores"):
        answer = results[name]
        assert "stack store:" not in str(answer) and "entry rcx" not in str(answer), (name, answer)
    assert "Win64 arg5 slot" in str(results["argument"])
    assert "arg5 slot" not in str(results["mixed"])
    assert "additional sources unresolved" in results["earlier_unknown"]["scope"]
    assert "stack value unresolved" not in results["home"]["scope"]
    assert "entry rcx" not in str(results["reused"]) and "entry rdx" in str(results["reused"])
    assert str(results["nested"]).count("stack store:") == 2
    after_call = results["after_call"]
    assert " ; after +0x" in str(after_call) and "unresolved" in after_call["scope"], after_call
    assert "entry " not in str(after_call) and "assumes Win64 call frame" in after_call["scope"]
    for name, other in (("two", "r8"), ("loop", "rdx")):
        answer = results[name]
        assert "possible stores " in str(answer) and str(answer).count("stack store:") == 2, answer
        assert "entry rcx" in str(answer) and f"entry {other} " in str(answer), answer
    for name in ("shared", "shared_pointer"):
        assert str(results[name]).count("stack store:") == 1 and len(results[name]["lines"]) >= 3
    assert str(results["shared_pointer"]).count("base from ") == 2
    assert str(results["shared_pointer"]).count("input: mov r10, [rsp") == 1
    high, low, overwritten, zero, signed = session(exe, path, command("home", "ah"), command("partial", "al"),
                                                    command("partial", "ah"), command("byte", "ah"), command("signed", "ah"))
    assert "entry ch" in str(high) and "entry cl" in str(low)
    # A byte store can fully define AH on one arm while being too narrow
    # for RAX. Both reaching bytes are known, and AL only sees the first.
    assert "possible stores " in str(overwritten) and "entry ch" in str(overwritten) and "entry dl" in str(overwritten)
    assert "zero-extended bits" in str(zero) and "entry cl" not in str(zero) and "entry cl" in str(signed)

    loop, interior = session(exe, path, command("loop_copy", "rdx"), command("home")+f" 64 0 {start['home']+5:x}")
    assert "possible stores " in str(loop) and "entry rcx" in str(loop)
    assert len({line["rva"] for line in loop["lines"]}) == len(loop["lines"]), loop
    assert "stack store:" not in str(interior) and "entry rcx" not in str(interior)

    # A later page should open the real store even if two loads share it.
    for compact in (False, True):
        first, second, last, raw, again = session(exe, path, command("shared")+" 1", "next", "next",
                                                  "asm @1 1", command("shared"), compact=compact)
        assert first["lines"]+second["lines"]+last["lines"] == again["lines"] == results["shared"]["lines"]
        assert raw["lines"][0]["rva"] == start["shared"] and text(raw) == ["mov [rsp+0x08], rcx"]


def check_helpers(exe, path):
    frame = "55 48 89 e5 "
    end = " 5d c3"
    helpers = {
        "home": frame+"48 89 55 10"+end,
        "local": frame+"48 83 ec 10 48 89 55 f8 48 83 c4 10"+end,
        "alias": frame+"4c 8d 55 10 49 89 12"+end,
        "caller": frame+"48 89 55 30"+end,
        "alias_caller": frame+"4c 8d 55 30 49 89 12"+end,
        "unknown": frame+"48 89 02"+end,
        "bad_restore": frame+"88 55 00"+end,
        "pop_bytes": frame+"5d c2 08 00",
        "shadow": frame+"48 89 55 10"+end,
    }
    for name, code in helpers.items():
        # A home in the helper begins at the caller's current RSP.
        off = "00" if name == "shadow" else "20"
        caller = bytes.fromhex(f"48 83 ec 38 48 89 4c 24 {off} e8 00 00 00 00 "
                               f"48 8b 44 24 {off} 48 83 c4 38 c3")
        data, starts = program([caller, bytes.fromhex(code)])
        struct.pack_into("<i", data, 0x20a, starts[1]-0x100e)
        path.write_bytes(data)
        answer, = session(exe, path, "origin 1017,rax")
        known = name in ("home", "local", "alias")
        assert ("entry rcx (Win64 arg1)" in str(answer)) == known, (name, answer)
        assert ("stack store:" in str(answer)) == known, (name, answer)

    # A SysV leaf may use bytes below RSP. Its write and the pushed return
    # address both overlap the caller's red zone, but not its allocated spill.
    for off, known in (("08", True), ("e8", False), ("f8", False)):
        data = elf_image()
        caller = bytes.fromhex(f"48 83 ec 18 48 89 7c 24 {off} e8 12 00 00 00 "
                               f"48 8b 44 24 {off} 48 83 c4 18 c3")
        helper = bytes.fromhex(frame+"48 89 7d f8"+end)
        data[0x200:0x200+len(caller)] = caller
        data[0x220:0x220+len(helper)] = helper
        struct.pack_into("<Q", data, 24, 0)
        for table in (0x400, 0x500):
            struct.pack_into("<Q", data, table+24+16, len(caller))
            struct.pack_into("<Q", data, table+48+16, len(helper))
        path.write_bytes(data)
        answer, = session(exe, path, "origin 1017,rax")
        assert ("entry rdi (SysV integer arg1)" in str(answer)) == known, (off, answer)


def check_reuse(exe, path):
    # The first helper writes at caller RSP+8. Reusing its footprint after
    # changing FROM must rebase it, including when the prologue is skipped.
    def caller(save):
        return bytes.fromhex(f"48 83 ec 38 {save} 48 89 54 24 08 e8 00 00 00 00 "
                             "48 8b 44 24 20 4c 8b 44 24 08 48 83 c4 38 c3")

    first = caller("48 89 4c 24 20")
    second = caller("4c 89 4c 24 20")
    # These sites currently share both direct-mapped cache indices. They
    # have different save instructions and different call effects.
    data, starts = program([first.ljust(0x1430, b"\xcc"), second, bytes.fromhex("48 89 4c 24 10 c3"), b"\xc3"])
    for start, helper in zip(starts[:2], starts[2:]):
        struct.pack_into("<i", data, 0x200+start-0x1000+0x0f, helper-start-0x13)
    path.write_bytes(data)
    a, b = (addr+len(first)-1 for addr in starts[:2])
    queries = [f"origin {a:x},rax", f"origin {a:x},r8 64 0 1004", f"origin {b:x},r8", f"origin {b:x},rax",
               f"origin {a:x},rax 64 0 1004", f"origin {a:x},r8"]
    answers = session(exe, path, *queries)
    assert answers == session(exe, path, *reversed(queries))[::-1], answers
    saved, shadow, retained, other, interior, again = answers
    assert "entry rcx (Win64 arg1)" in str(saved) and "entry r9 (Win64 arg4)" in str(other)
    assert "entry rdx (Win64 arg2)" in str(retained)
    for unknown in (shadow, again):
        assert "stack value unresolved" in unknown["scope"] and "stack store:" not in str(unknown), unknown
    assert "stack store:" in str(interior) and "entry rcx" not in str(interior), interior


def check_operand_rows(exe, path):
    cases = {
        "shared": "53 48 89 cb 48 8b 43 08 48 8b 53 18 48 29 d0 5b",
        "distinct": "53 48 89 cb 48 8b 43 08 48 89 cb 48 8b 53 18 48 29 d0 5b",
        "index": "48 89 d3 48 89 d9 48 c1 e9 03 48 8d 04 0b",
        "unknown": "90 4b 8b 04 da",
        "cmov": "90 85 c9 49 0f 45 c2",
        "cmp": "90 4d 39 da 0f 94 c0",
        # Both ADD operands use the same load. Only one predecessor
        # wrote the slot. The other must retain its own via address.
        "join": "85 c9 74 07 48 89 54 24 08 eb 01 90 48 8b 54 24 08 48 89 d0 48 c1 e0 02 48 01 d0",
    }
    bodies = [bytes.fromhex(code+" c3") for code in cases.values()]
    data, starts = program(bodies)
    path.write_bytes(data)
    commands = []
    for name, entry, body in zip(cases, starts, bodies):
        reg = "al" if name == "cmp" else "rax"
        suffix = f" 64 0 {entry+1:x}" if name in ("unknown", "cmov", "cmp") else ""
        commands.append(f"origin {entry+len(body)-1:x},{reg}"+suffix)
    shared, distinct, index, unknown, cmov, cmp, join = session(exe, path, *commands)
    assert len(shared["lines"]) == 4 and "lhs/rhs: base: mov rbx, rcx" in text(shared)[2], shared
    assert text(distinct)[2].startswith("lhs: base:") and text(distinct)[4].startswith("rhs: base:"), distinct
    assert distinct["lines"][2]["rva"] != distinct["lines"][4]["rva"]
    assert "base/index: mov rbx, rdx" in text(index)[1], index
    assert len(unknown["lines"]) == 1 and "base: r10 (source unresolved)" in text(unknown)[0]
    assert "index: r11 (source unresolved)" in text(unknown)[0] and "unresolved" in unknown["scope"]
    assert "if true: r10 (source unresolved)" in text(cmov)[0] and "if false: rax (source unresolved)" in text(cmov)[0]
    assert "flags: test" in text(cmov)[1] and "unresolved" in cmov["scope"]
    assert "flags: cmp" in text(cmp)[1] and text(cmp)[1].count("(source unresolved)") == 2
    assert "comparison inputs partial" in cmp["scope"]
    assert "unresolved" in join["scope"] and "lhs/rhs:" not in str(join)
    for edge in (starts[-1]+4, starts[-1]+11):
        assert f"via +0x{edge:x}: rhs: mov rdx" in str(join), join
    for compact in (False, True):
        page, last, raw = session(exe, path, commands[0]+" 2", "next", "asm @1 1", compact=compact)
        assert page["lines"]+last["lines"] == shared["lines"] and not last["limited"]
        assert raw["lines"][0]["rva"] == starts[0]+1 and text(raw) == ["mov rbx, rcx"]


def check_local_rsp(exe, path):
    # Deliberately unknown entry-relative SP after AND; query only the
    # reaching bytes in the stable current RSP coordinate system.
    prefix = "55 48 89 e5 48 83 e4 e0 48 83 ec 20 "
    save = "48 89 7c 24 08 "
    load = "48 8b 44 24 08 "
    cases = {
        "qword": (save+"44 0f bf 1e 45 31 c0 "+load, "rax", True),
        "dword": ("89 7c 24 08 8b 44 24 08 ", "eax", True),
        # A 32-bit hardware load did not read all 64 bits requested.
        "zero_extend": ("89 7c 24 08 8b 44 24 08 ", "rax", False),
        "masked_alias": (save+"48 89 e2 48 89 72 08 "+load, "rax", False),
        "possible_alias": (save+"48 89 31 "+load, "rax", False),
        "partial": (save+"66 89 74 24 08 "+load, "rax", False),
        "adjusted_sp": (save+"48 83 ec 20 48 8b 44 24 28 ", "rax", False),
        "split": (save+"85 d2 74 05 48 89 74 24 08 "+load, "rax", False),
    }
    for name, (body, reg, known) in cases.items():
        code=bytes.fromhex(prefix+body+"c9 c3")
        data=elf_image()
        # Use the second sized function, not the ELF loader entry.
        data[0x220:0x220+len(code)]=code
        for table in (0x400, 0x500):
            struct.pack_into("<Q", data, table+2*24+16, len(code))
        # No neighboring static code symbols at offsets this fixture uses.
        struct.pack_into("<H", data, 0x400+3*24+6, 0)  # refund
        struct.pack_into("<H", data, 0x400+5*24+6, 0)  # discount
        path.write_bytes(data)
        result, = session(exe, path, f"origin {0x1020+len(code)-2:x},{reg}")
        writes = [row for row in result["lines"] if row["text"].startswith("stack store:")]
        assert len(writes) == int(known), (name, result)
        if known:
            assert writes[0]["rva"] == 0x1020+len(bytes.fromhex(prefix)), (name, result)
            assert "same local rsp, entry offset unresolved" in result["scope"], (name, result)
            assert ("entry rdi" if reg == "rax" else "entry edi") in str(result), (name, result)
        else:
            assert "same local rsp" not in result["scope"], (name, result)


def check_local_rbp(exe, path):
    # Save RSP before alignment, then use RBP in the new frame. The
    # parent RSP is not replaced by this local coordinate.
    prefix = "49 89 e3 55 48 83 e4 e0 48 89 e5 48 83 ec 20 "
    finish = "49 8d 63 f8 5d c3 "
    produce = "44 8b 17 "       # MOV R10D,m32[RDI]
    save = "44 89 55 f8 "       # MOV m32[RBP-8],R10D
    load = "8b 45 f8 "          # MOV EAX,m32[RBP-8]
    cases = {
        "same": (produce+save+"41 89 f2 "+load, "eax", True),
        "changed_rbp": (produce+save+"48 83 ed 08 "+load, "eax", False),
        "changed_rsp": (produce+save+"48 83 ec 08 "+load, "eax", False),
        "alias": (produce+save+"89 74 24 18 "+load, "eax", False),
        "torn": (produce+save+"66 89 75 f8 "+load, "eax", False),
        "join": (produce+save+"85 d2 74 03 89 75 f8 "+load, "eax", False),
        "zero_extend": (produce+save+load, "rax", False),
    }
    prefix_bytes = bytes.fromhex(prefix)
    suffix = bytes.fromhex(finish)
    for name, (body, reg, known) in cases.items():
        code = prefix_bytes+bytes.fromhex(body)+suffix
        data = elf_image()
        data[0x220:0x220+len(code)] = code
        for table in (0x400, 0x500):
            struct.pack_into("<Q", data, table+2*24+16, len(code))
        for slot in (3, 5):
            struct.pack_into("<H", data, 0x400+slot*24+6, 0)
        path.write_bytes(data)
        use = 0x1020+len(code)-len(suffix)
        result, = session(exe, path, f"origin {use:x},{reg}")
        store = [row for row in result["lines"] if row["text"].startswith("stack store:")]
        source = [row for row in result["lines"] if row["text"].startswith("store source:")]
        assert len(store) == len(source) == int(known), (name, result)
        if known:
            assert result["lines"][0]["rva"] == use-3, result
            assert result["lines"][1]["text"] == "base: mov rbp, rsp", result
            assert result["lines"][2]["text"] == "and rsp, 0xFFFFFFFFFFFFFFE0", result
            assert store[0]["rva"] == 0x1020+len(prefix_bytes)+len(bytes.fromhex(produce)), result
            assert source[0]["rva"] == 0x1020+len(prefix_bytes), result
            assert "same local rbp, entry offset unresolved" in result["scope"], result


def check_leave_stack_source(exe, path):
    # RBP is invariant over the loop; RSP's post-AND coordinate is unknown.
    setup = bytes.fromhex("55 48 89 e5 48 83 e4 e0 85 ff 74 05 83 ef 01 eb f7")
    for leave in (bytes.fromhex("c9"), bytes.fromhex("66 c9")):
        code = setup + leave + b"\xc3"
        data = elf_image()
        data[0x220:0x220+len(code)] = code
        for table in (0x400, 0x500):
            struct.pack_into("<Q", data, table+2*24+16, len(code))
        for slot in (3, 5):
            struct.pack_into("<H", data, 0x400+slot*24+6, 0)
        path.write_bytes(data)
        use = 0x1020+len(code)-1
        command = f"origin {use:x},rsp"
        cold, = session(exe, path, command)
        _, warm = session(exe, path, "explain 1020", command)
        assert warm == cold, (warm,cold)
        assert cold["lines"][0]["rva"] == 0x1020+len(setup), cold
        if len(leave) == 1:
            assert cold["lines"][0]["text"] == "leave ; rsp = old rbp + 8", cold
            assert any(r["rva"]==0x1021 and "mov rbp, rsp" in r["text"] for r in cold["lines"]), cold
        else:
            assert "old rbp" not in str(cold), cold


def check_leave_stack_edges(exe, path):
    frame = bytes.fromhex("55 48 89 e5 48 83 e4 e0")
    # Two real ways into the same RET. The alternate restores RSP/RBP
    # explicitly and jumps over the adjacent LEAVE.
    bypass = bytes.fromhex("85 ff 74 06 48 89 ec 5d eb 01 c9 c3")
    # The taken edge reaches a truncated/invalid instruction stream,
    # so the fall-through RET must not acquire a complete-graph proof.
    partial = bytes.fromhex("85 ff 74 02 c9 c3") + b"\x66"*15
    overwritten = bytes.fromhex("48 89 f5 c9 c3")
    for name, tail, ret_offset in (
        ("bypass", bypass, len(bypass)-1),
        ("partial", partial, 5),
        ("overwritten", overwritten, len(overwritten)-1),
        ("unowned", overwritten, len(overwritten)-1),
    ):
        code = frame + tail
        data = elf_image()
        data[0x220:0x220+len(code)] = code
        for table in (0x400, 0x500):
            struct.pack_into("<Q", data, table+2*24+16, len(code))
        if name == "unowned":
            # The preceding zero-size export can seed a listing, not prove RET ownership.
            for table in (0x400, 0x500):
                struct.pack_into("<Q", data, table+2*24+16, 0)
        for slot in (3,5):
            struct.pack_into("<H", data, 0x400+slot*24+6, 0)
        path.write_bytes(data)
        ret = 0x1020 + len(frame) + ret_offset
        command = f"origin {ret:x},rsp"
        cold, = session(exe, path, command)
        _, warm = session(exe, path, "explain 1020", command)
        assert warm == cold, (name,warm,cold)
        rows = cold["lines"]
        if name == "overwritten":
            assert rows[0]["rva"] == ret-1 and "old rbp + 8" in rows[0]["text"], cold
            assert any(r["rva"]==0x1028 and "mov rbp, rsi" in r["text"] for r in rows), cold
            assert all(r["rva"] not in (0x1020,0x1021) for r in rows), cold
        else:
            assert "old rbp" not in str(cold), (name,cold)
            if name == "partial":
                assert "partial:" in cold["scope"], cold


def check_ymm_stack_witness(exe, path):
    store = bytes.fromhex("c5 fd 7f 24 24")
    load = bytes.fromhex("48 8b 54 24 08")
    for name, prefix, between, expected in (
        ("adjacent", "", "48 89 04 24", True),
        ("changed_register", "", "c5 dd ef e4", True),
        ("overlap", "", "88 44 24 0f", False),
        ("unknown_alias", "", "88 07", False),
        ("changed_rsp", "", "48 83 c4 08", False),
        ("aligned_rsp", "", "48 83 e4 c0", False),
        ("conditional", "85 ff 74 05", "", False),
        ("unowned", "", "", False),
        # This side exits into an invalid decode; V1 still had a local cover.
        ("partial", "85 ff 74 0b", "", False),
    ):
        code = bytes.fromhex("48 83 ec 28 "+prefix) + store + bytes.fromhex(between) + load + b"\xc3"
        use=0x1020+len(code)-1
        if name == "partial":
            code += b"\x66"*15
        data = elf_image()
        data[0x220:0x220+len(code)] = code
        for table in (0x400,0x500):
            size=0 if name=="unowned" else len(code)
            struct.pack_into("<Q", data, table+2*24+16, size)
        for slot in (3,5):
            struct.pack_into("<H", data, 0x400+slot*24+6, 0)
        path.write_bytes(data)
        reply, = session(exe,path,f"origin {use:x},rdx")
        assert reply["lines"][0]["rva"]==use-len(load), (name,reply)
        if name=="partial":
            assert "partial:" in reply["scope"], reply
        if name=="unowned":
            assert "symbol entry" in reply["scope"], reply
        witnesses=[row for row in reply["lines"] if "ymm4[" in row["text"]]
        if expected:
            assert len(witnesses)==1 and witnesses[0]["rva"]==0x1024, (name,reply)
            assert "value: ymm4[64..127]" in witnesses[0]["text"], (name,reply)
        else:
            assert not witnesses, (name,reply)


def check_eax_return_paths(exe, path):
    # Two distinct SETcc arms first define EAX, then replace just AL.
    helper = bytes.fromhex("85 c9 74 09 31 c0 83 fa 25 0f 94 c0 c3 "
                           "31 c0 83 fa 17 0f 95 c0 c3")
    # First arm unchanged; second arm has nonzero AH and cannot certify EAX.
    other = helper[:13] + bytes.fromhex("31 c0 b4 01 83 fa 17 0f 95 c0 c3")
    callers = [bytes.fromhex(f"ba {value:02x} 00 00 00 e8 00 00 00 00 85 c0 c3")
               for value in (17, 53, 17)]
    data, starts = program([*callers, helper, other])
    for caller, target in zip(starts[:3], (starts[3], starts[3], starts[4])):
        struct.pack_into("<i", data, 0x200+caller-0x1000+6, target-caller-10)
    path.write_bytes(data)
    regs = ("eax", "al", "ax", "rax", "ah")
    commands = [f"origin {caller+10:x},{reg}" for caller in starts[:3] for reg in regs]
    answers = session(exe, path, *commands)
    marker = " (EAX = zero_extend(AL))"
    for ordinal, caller in enumerate(starts[:3]):
        eax, al, ax, rax, ah = answers[ordinal*len(regs):(ordinal+1)*len(regs)]
        assert eax["lines"][0]["rva"] == al["lines"][0]["rva"] == caller+5
        assert "conditional return candidates" in al["scope"], al
        assert all(marker not in str(row) for row in (al, ax, rax, ah))
        if ordinal == 2:
            assert "callee result unresolved" in eax["scope"] and marker not in str(eax), eax
            continue
        assert "conditional return candidates" in eax["scope"] and not eax["limited"], eax
        assert sum(line.count(marker) for line in text(eax)) == 2, eax
        assert [line.replace(marker, "") for line in text(eax)] == text(al), (eax, al)
        assert [line["rva"] for line in eax["lines"]] == [line["rva"] for line in al["lines"]]
        assert f"mov edx, 0x{(17,53)[ordinal]:02X}" in str(al), al
    assert answers == session(exe, path, *reversed(commands))[::-1]


def check_linear_eax_return(exe, path):
    # A normal direct leaf has one actual byte test and no return choice.
    # The callers use distinct incoming registers for the same callee base.
    predicate = bytes.fromhex("f6 41 18 07 0f 94 c0 c3")
    helper = bytes.fromhex("31 c0") + predicate
    high = bytes.fromhex("b8 00 01 00 00") + predicate
    callers = [bytes.fromhex(f"48 83 ec 28 {move} e8 00 00 00 00 "
                             "85 c0 48 83 c4 28 c3")
               for move in ("48 89 d1", "4c 89 c1", "48 89 d1")]
    image, starts = program([*callers, helper, high])
    for at, target in zip(starts[:3], (starts[3], starts[3], starts[4])):
        struct.pack_into("<i", image, 0x200+at-0x1000+8, target-at-12)
    path.write_bytes(image)

    commands = [f"origin {at+12:x},{reg}" for at in starts[:3] for reg in ("al","eax")]
    original = session(exe, path, *commands)
    suffix = " (EAX = zero_extend(AL))"
    for i, (al,eax) in enumerate(zip(original[::2],original[1::2])):
        assert al["lines"][0]["rva"] == eax["lines"][0]["rva"] == starts[i]+7
        assert f"entry {('r8' if i==1 else 'rdx')}" in str(al), al
        assert any("flags: test byte ptr [rcx+0x18]" in line for line in text(al)), al
        assert suffix not in str(al), al
        if i==2:
            assert suffix not in str(eax) and "partial callee inputs" in eax["scope"], eax
        else:
            assert text(eax)[1].endswith(suffix) and not eax["limited"], eax
            assert [line.replace(suffix,"") for line in text(eax)] == text(al), (eax,al)
            assert [row["rva"] for row in eax["lines"]] == [row["rva"] for row in al["lines"]]
            assert eax["scope"] == al["scope"], (eax,al)
    assert session(exe, path, *reversed(commands))[::-1] == original


def check_partial_rotate_source(exe, path):
    for pre, rotate, expect in (
        ("0f b7 07", "66 c1 c0 08", "movzx eax, word ptr [rdi]"),
        ("48 b8 34 12 00 00 00 00 34 12", "66 c1 c8 04", "mov rax, 0x1234000000001234"),
        ("0f b7 07", "66 d3 c0", None),                   # CL is not the fixed count
        ("0f b7 07 b4 03", "66 c1 c0 08", None),          # intervening high byte
        ("0f b7 07", "66 c1 d0 01", None),                # RCL also reads CF
        ("", "66 c1 c0 08", None),                        # no old full definition
    ):
        prefix=bytes.fromhex(pre)
        body=prefix+bytes.fromhex(rotate+" c3")
        data=elf_image()
        data[0x220:0x220+len(body)]=body
        for table in (0x400,0x500):
            struct.pack_into("<Q",data,table+2*24+16,len(body))
        for slot in (3,5):
            struct.pack_into("<H",data,0x400+slot*24+6,0)
        path.write_bytes(data)
        use=0x1020+len(body)-1
        full,narrow=session(exe,path,f"origin {use:x},rax",f"origin {use:x},ax")
        assert full["lines"][0]["rva"]==0x1020+len(prefix), full
        assert "partial register write" in full["lines"][0]["text"], full
        if expect:
            assert len(full["lines"])==2 and full["lines"][1]["rva"]==0x1020, full
            assert full["lines"][1]["text"].startswith(expect), full
            assert "unresolved" not in full["scope"], full
            assert narrow["lines"][1]["text"].startswith(expect), narrow
        else:
            assert len(full["lines"])==1 and "unresolved" in full["scope"], full


def check_bmi2_shift_sources(exe, path):
    # x86-64 ELF, static inspection only. The result query is immediately
    # after the shift and must preserve the original writer row.
    cases = (
        ("b8070000000fb60f", "c4e271f7c0", "rax",
         [(0, "value: mov eax"), (5, "count: movzx ecx, byte ptr [rdi]")]),  # SHLX
        ("b807000000b901000000", "c4e2f3f7c0", "rax",
         [(0, "value: mov eax"), (5, "count: mov ecx")]),  # SHRX, zero-extending source defs
        ("b807000000", "c4e27af7c0", "eax",
         [(0, "value/count: mov eax")]),  # SARX, same old EAX for both
        ("b807000000b901000000b102", "c4e271f7c0", "rax",
         [(0, "value: mov eax")]),  # partial CL is not a full old ECX witness
        ("b807000000b90100000085ff7402b101", "c4e271f7c0", "rax",
         []),  # alternate predecessor bypasses the latest write to CL
        ("b807000000b901000000", "d3e0", "rax",
         None),  # legacy SHL CL follows the original treatment
        ("b901000000", "c4e271f707", "rax",
         []),  # BMI2 memory source is outside this proof
        ("b807000000b901000000" + "90"*9, "c4e271f7c0", "rax",
         []),  # bounded 8-actual-instruction suffix
    )
    for prefix, shift, reg, wanted in cases:
        preceding=bytes.fromhex(prefix)
        inst=bytes.fromhex(shift)
        body=preceding+inst+b"\xc3"
        data=elf_image()
        data[0x220:0x220+len(body)]=body
        for table in (0x400,0x500):
            struct.pack_into("<Q",data,table+2*24+16,len(body))
        for s in (3,5):
            struct.pack_into("<H",data,0x400+s*24+6,0)
        path.write_bytes(data)
        use=0x1020+len(body)-1
        request=f"origin {use:x},{reg}"
        first,ordinary,again=session(exe,path,request,"explain 1020",request)
        assert first==again, (first,again)
        assert first["lines"][0]["rva"]==use-len(inst), first
        if wanted is not None:
            added=first["lines"][1:]
            assert len(added)==len(wanted), first
            for row,(offset,prefix) in zip(added,wanted):
                assert row["rva"]==0x1020+offset and row["text"].startswith(prefix), first
            if preceding.endswith(b"\xb1\x02"):
                assert "additional shift inputs unresolved" in first["scope"], first
        assert all(not row["text"].startswith(("value/count: ","value: mov","count: mov"))
                   for row in ordinary["lines"]), ordinary


def check_bmi2_direct_entries(exe, path):
    # The identical SHLX has a normal fall-through path. The second E8
    # either enters the shift with different old inputs or calls a RET
    # outside the discovered instruction span. The physical CALL targets
    # must distinguish them; a plain branch label is not an extra entry.
    for raw,anchored in (
        ("85f6750eb8070000000fb60fc4e271f7c0c3b864000000b903000000e8ebffffffc390c3",False),
        ("85f6750eb8070000000fb60fc4e271f7c0c3b864000000b903000000e802000000c390c3",True),
        # A real CALL to the canonical entry/first writer is different
        # from the synthetic entry label on an otherwise linear function.
        ("b80700000085f6750a0fb60fc4e271f7c0c39031f6488d7f01e8e2ffffffc3",False),
    ):
        body=bytes.fromhex(raw)
        data=elf_image()
        data[0x220:0x220+len(body)]=body
        for table in (0x400,0x500):
            struct.pack_into("<Q",data,table+2*24+16,len(body))
        for s in (3,5):
            struct.pack_into("<H",data,0x400+s*24+6,0)
        path.write_bytes(data)
        q="origin 1031,rax"
        cold=session(exe,path,q)[0]
        _,warm=session(exe,path,"explain 1020",q)
        assert cold==warm, (cold,warm)
        want=[0x102c,0x1024,0x1029] if anchored else [0x102c]
        assert [row["rva"] for row in cold["lines"]]==want, cold


def check_dividend_versions(exe, path):
    # Distinct reaching EDX versions at ADD/LEA and DIV. The source
    # definitions are raw machine evidence, not a C division expression.
    cases=(
        ("908b47188b4f0889cad1ea01d031d2f7f1c3", 0x102b, 0x102d, 0x1024,
         (("dividend lhs:",0x1021),("dividend rhs:",0x1024))),
        ("908b47188b4f0889cad1ea01d08b4f0c31d2f7f1c3", 0x102b, 0x1030, 0x102d,
         (("dividend lhs:",0x1021),("dividend rhs:",0x1024))),
        ("90488b4f08488b5718488d4411ff31d248f7f1c3", 0x1029, 0x102e, 0x1021,
         (("dividend base:",0x1021),("dividend index:",0x1025))),
        ("8b47188b4f0889cad1ea01d099f7f9c3", 0x102a, 0x102c, 0x1023, ()),
        ("8b47188b4f0889cad1ea01d031d2f737c3", 0x102a, 0x102c, None, ()),
        ("8b47188b4f0889cad1ea29c031d2f7f1c3", 0x102a, 0x102c, 0x1023, ()),
    )
    for raw,lo,hi,divisor,added in cases:
        body=bytes.fromhex(raw)
        data=elf_image()
        data[0x220:0x220+len(body)]=body
        for table in (0x400,0x500):
            struct.pack_into("<Q",data,table+2*24+16,len(body))
        for s in (3,5):
            struct.pack_into("<H",data,0x400+s*24+6,0)
        path.write_bytes(data)
        use=0x1020+len(body)-1
        kind="rax" if raw.startswith("9048") else "eax"
        q=f"origin {use:x},{kind}"
        after,small,again,rem=session(exe,path,q,q+" 4",q,f"origin {use:x},edx")
        assert after==again, (after,again)
        assert "quotient" in after["lines"][0]["text"] and "remainder" in rem["lines"][0]["text"], (after,rem)
        for result in (after,rem):
            for role,ip in (("dividend low:",lo),("dividend high:",hi)):
                assert any(row["rva"]==ip and row["text"].startswith(role) for row in result["lines"]), result
            if divisor is not None:
                assert any(row["rva"]==divisor and row["text"].startswith("divisor:") for row in result["lines"]), result
            for role,ip in added:
                assert any(row["rva"]==ip and (row["text"].startswith(role) or
                    ("also feeds "+role[:-1]) in row["text"]) for row in result["lines"]), result
                assert sum(row["rva"]==ip for row in result["lines"])==1, result
            if not added:
                assert not any(row["text"].startswith(("dividend lhs:","dividend rhs:","dividend base:","dividend index:"))
                               for row in result["lines"]), result
        assert [row["rva"] for row in small["lines"]]==[row["rva"] for row in after["lines"][:len(small["lines"])]]
        assert all(full["text"]==short["text"] or full["text"].startswith(short["text"]+" ; also feeds ")
                   for short,full in zip(small["lines"],after["lines"])), (small,after)
        assert not any(row["text"].startswith(("dividend lhs:","dividend rhs:","dividend base:","dividend index:"))
                       for row in small["lines"]), small


def check_dividend_direct_entries(exe, path):
    # Enter either the ADD or the later RET via a real direct CALL with
    # a different old EAX/EDX/ECX. Neither admits extra provenance.
    for disp in ("e5ffffff","ebffffff"):
        body=bytes.fromhex("85f675118b47188b4f0889cad1ea01d031d2f7f1c3"
                           "b864000000ba07000000b903000000e8"+disp+"c3")
        data=elf_image()
        data[0x220:0x220+len(body)]=body
        for table in (0x400,0x500):
            struct.pack_into("<Q",data,table+2*24+16,len(body))
        for s in (3,5):
            struct.pack_into("<H",data,0x400+s*24+6,0)
        path.write_bytes(data)
        q="origin 1034,eax"
        cold=session(exe,path,q)[0]
        _,warm=session(exe,path,"explain 1020",q)
        assert cold==warm, (cold,warm)
        assert [row["rva"] for row in cold["lines"]]==[0x1032,0x102e,0x1030,0x1027], cold


def check_ret_setcc_known_upper(exe, path):
    from test_native_large_fields import elf

    # AL's value depends on the SETcc input flags. Only the old high
    # bits are known, and the original zeroing write is a real witness.
    proof = "rax bits 63:1 known zero; rax is 0 or 1"
    cases = (
        ("31 c0 48 31 f2 48 31 f9 48 09 ca 0f 94 c0 c3", True),
        ("b8 00 01 00 00 48 09 ca 0f 94 c0 c3", False),
        ("31 c0 b4 01 48 09 ca 0f 94 c0 c3", False),
        ("31 c0 66 89 f8 48 09 ca 0f 94 c0 c3", False),
        ("85 ff 74 02 31 c0 0f 94 c0 c3", False),
        ("48 09 ca 0f 94 c0 c3", False),
        ("31 c0 " + "90 " * 8 + "0f 94 c0 c3", False),
    )
    for encoded, positive in cases:
        data = bytes.fromhex(encoded)
        path.write_bytes(elf(data))
        stop = 0x3000 + len(data) - 1
        for compact in (False,True):
            query = f"origin {stop:x},rax"
            wide, low, asm = session(exe,path,query,f"origin {stop:x},al","function-asm 3000",compact=compact)
            assert any(proof in row for row in text(wide)) == positive, wide
            assert not any(proof in row for row in text(low)+text(asm)), (low,asm)
            assert [(r["rva"],r["text"].split()[0]) for r in asm["lines"]][-2:] == [(stop-3,"setz"),(stop,"ret")], asm
            if positive:
                assert wide["lines"][0]["rva"]==stop-3 and wide["lines"][1]["rva"]==0x3000,wide
                first, tail = session(exe,path,query+" 1","next",compact=compact)
                assert first["limited"] and not tail["limited"] and first["lines"]+tail["lines"]==wide["lines"], (first,tail,wide)


def check_accumulator_extension_lanes(exe, path):
    import json, subprocess
    from test_native_large_fields import elf

    for prefix, ext, expected in (
        ("89 f8 b4 80", "48 98", {"al":[4,0], "ah":[4,2], "eax":[4,2], "rax":[4,2]}),
        ("89 f8 b0 80", "48 98", {"al":[4,2], "ah":[4,0], "rax":[4,2]}),
        ("89 f8 b4 80", "98", {"al":[4,0], "ah":[4,2], "rax":[4,0,2]}),
        ("89 f8 b4 80", "66 98", {"al":[4,0], "ah":[4,0], "rax":[4]}),
        ("89 f8 b4 80", "99", {"al":[0], "ah":[2], "edx":[4,2]}),
    ):
        code=bytes.fromhex(prefix+" "+ext+" c3")
        path.write_bytes(elf(code))
        ret=0x3000+len(code)-1
        q=[f"origin {ret:x},{reg}" for reg in expected]
        for mode in ("--session", "--session-compact"):
            rows=subprocess.check_output([exe,path,mode,"--gpu=off"],timeout=20,
                                         input=("\n".join(q)+"\nfunction-asm 3000\n").encode())
            *proofs,raw=map(json.loads,rows.splitlines())
            assert [row["rva"] for row in raw["lines"]]==[0x3000,0x3002,0x3004,ret], raw
            for (reg, offsets), proof in zip(expected.items(),proofs):
                assert [row["rva"]-0x3000 for row in proof["lines"]]==offsets, (prefix,ext,reg,proof)
                if len(offsets)==2 and offsets[-1]==0 and (reg=="al" or ext=="66 98"):
                    assert "entry dil" in proof["lines"][-1]["text"], proof
                    assert "unresolved" not in proof.get("scope",""), proof



def check_bswap_load_bytes(exe, path):
    from test_native_large_fields import elf

    cases = (
        ("8b 07 48 83 c7 04 0f c8 c3", 32, True),
        ("48 8b 07 48 83 c7 08 48 0f c8 c3", 64, True),
        ("8b 07 b4 44 0f c8 c3", 32, False),
        ("8b 07 89 f0 0f c8 c3", 32, False),
        ("85 f6 74 02 8b 07 0f c8 c3", 32, False),
        ("64 8b 07 0f c8 c3", 32, False),
        ("48 8b 07 0f c8 c3", 32, False),
        ("8b 07 90 90 90 90 0f c8 c3", 32, False),
    )
    for encoded,width,positive in cases:
        code=bytes.fromhex(encoded)
        path.write_bytes(elf(code))
        end=0x3000+len(code)-1
        for compact in (False,True):
            lo,hi,full,raw=session(exe,path,f"origin {end:x},al",f"origin {end:x},ah",
                                   f"origin {end:x},rax","function-asm 3000",compact=compact)
            for offset,answer in enumerate((lo,hi)):
                hits=[r for r in answer["lines"] if "source bits " in r["text"]]
                assert len(hits)==int(positive), (encoded,offset,answer)
                if positive:
                    left=width-8-8*offset
                    assert hits[0]["rva"]==0x3000 and f"source bits {left}..{left+7} of this m{width} load" in hits[0]["text"],hits
            assert not any("source bits " in row for row in text(full)+text(raw)), (full,raw)
            assert raw["lines"][-2]["text"].startswith("bswap "),raw


def check_preserved_dword(exe, path):
    from test_native_large_fields import elf

    cases = (
        # MOV AX,SI preserves 16..31. The intervening TEST writes flags
        # only; the old value comes from a distinct earlier MOV.
        ("89 f8 85 c9 66 89 f0 c3", 4, 0, "0xffff0000", "mov ax"),
        # ADD AH,CL is a read/modify/write of a different physical
        # slice; LEA's non-copy definition stays anchored.
        ("8d 47 01 90 00 cc c3", 4, 0, "0xffff00ff", "add ah"),
        ("89 fa 85 c9 66 89 f0 c3", 4, None, "", "mov ax"),
        ("89 f8 b0 03 66 89 f0 c3", 4, None, "", "mov ax"),
        ("89 f8 85 d2 0f 45 c6 66 89 f0 c3", 7, None, "", "mov ax"),
        ("85 d2 74 02 89 f8 66 89 f0 c3", 6, None, "", "mov ax"),
        ("89 f8 e8 00 00 00 00 66 89 f0 c3", 7, None, "", "mov ax"),
        # A direct CALL can enter at the partial writer with another EAX.
        ("85 d2 74 06 e8 03 00 00 00 c3 89 f8 66 89 f0 c3", 12, None, "", "mov ax"),
    )
    for encoded,offset,source,mask,opcode in cases:
        data=bytes.fromhex(encoded)
        path.write_bytes(elf(data))
        addr=0x3000+offset
        use=0x3000+len(data)-1
        for compact in (False, True):
            query=f"origin {use:x},eax"
            answer,raw,_,warm,full=session(exe,path,query,"function-asm 3000","explain 3000",
                                            query,f"origin {use:x},rax",compact=compact)
            assert answer==warm and "unresolved" in answer["scope"], (encoded,answer,warm)
            assert answer["lines"][0]["rva"]==addr and opcode in text(answer)[0], (encoded,answer)
            assert any(r["rva"]==addr and opcode in r["text"] for r in raw["lines"]), raw
            found=[r for r in answer["lines"] if "preserved dword bits " in r["text"]]
            assert not any("preserved dword bits " in row for row in text(full)+text(raw)), (full,raw)
            assert len(found)==int(source is not None), (encoded,answer)
            if source is not None:
                assert found[0]["rva"]==0x3000+source and mask in found[0]["text"], found
                small,rest=session(exe,path,query+" 1","next",compact=compact)
                assert small["limited"] and not rest["limited"], (small,rest)
                assert small["lines"]+rest["lines"]==answer["lines"], (small,rest,answer)


def check_joined_literal_gap(exe, path):
    # Both incoming edges establish the same caller-owned slot. The
    # callee writes exactly one m64 value; it is not a return value.
    caller, leaf = 0x1020, 0x1060
    setup = bytes.fromhex("48 83 ec 28 85 f6 74 07 48 8d 7c 24 08 eb 05 48 8d 7c 24 08")
    call = caller+len(setup)
    invoke = b"\xe8"+struct.pack("<i", leaf-(call+5))
    load = bytes.fromhex("48 8b 44 24 08")
    tail = bytes.fromhex("48 85 c0 48 83 c4 28 c3")
    for name, gap, known in (
        ("adjacent", "", True),
        ("nop", "90", True),
        ("other_register", "b9 07 00 00 00", True),
        ("disjoint_store", "48 c7 44 24 18 77 00 00 00", True),
        ("overlapping_byte", "c6 44 24 0b 77", False),
        ("unknown_alias", "c6 02 77", False),
        ("frame_changed", "48 83 ec 10 48 83 c4 10", False),
        ("conditional_overlap", "45 85 c0 74 05 c6 44 24 0b 77", False),
    ):
        before_load = setup+invoke+bytes.fromhex(gap)
        code = before_load+load+tail
        path.write_bytes(framed([
            (caller, code, "44 0e30"),
            (leaf, bytes.fromhex("48 c7 07 3a 00 00 00 c3"), ""),
        ]))
        query = f"origin {caller+len(before_load)+len(load):x},rax"
        for compact in (False, True):
            cold, = session(exe, path, query, compact=compact)
            _, warm, again = session(exe, path, f"explain {caller:x}", query, query, compact=compact)
            if again.get("scope_ref") == "prev":
                assert "scope" in warm and "scope" not in again, (name, warm, again)
                again = {key: value for key, value in again.items() if key != "scope_ref"}
                again["scope"] = warm["scope"]
            assert cold == warm == again, (name, cold, warm, again)
            assert cold["lines"][0]["rva"] == caller+len(before_load), (name, cold)
            value = f"loaded value=0x3a from callee store +0x{leaf:x} (call +0x{call:x})"
            if known:
                assert len(cold["lines"]) == 1 and value in text(cold)[0], (name, cold)
            else:
                assert all("loaded value=" not in row for row in text(cold)), (name, cold)
                assert "stack value unresolved" in cold["scope"], (name, cold)


def check_rsp_copy_coordinates(exe, path):
    from test_native_elf_split import framed

    caller, direct_leaf = 0x1020, 0x1070
    stack40 = "53 48 83 ec 20"
    rsp_move = "48 89 e7"
    later32 = "50 52 48 83 ec 10"
    leave72 = "48 83 c4 40 5b c3"
    cases = (
        ("captured_before_stack_move", stack40, rsp_move, later32, "call", leave72, ("rdi", "-40"), [5, 1, 0]),
        ("lea_twin", stack40, "48 8d 3c 24", later32, "call", leave72, ("rdi", "-40"), [5]),
        ("aligned_unknown", "55 48 89 e5 48 83 e4 e0 48 83 ec 20", rsp_move,
         "", "call", "c9 c3", ("rdi", None), None),
        ("narrow_not_pointer", stack40, "89 e7", "", "call", "48 83 c4 20 5b c3", ("rdi", None), None),
        ("not_at_call", stack40, rsp_move, later32, "test", leave72, ("rdi", None), None),
        ("call_to_next", stack40, rsp_move, "", "push_ip", "58 48 83 c4 20 5b c3", ("rdi", None), None),
    )
    for name, prefix, capture, gap, use_kind, tail, (reg, expected), offsets in cases:
        pre, grab, later = map(bytes.fromhex, (prefix, capture, gap))
        use = caller+len(pre)+len(grab)+len(later)
        op = (
            b"\xe8"+struct.pack("<i", direct_leaf-use-5) if use_kind=="call" else
            bytes.fromhex("48 85 ff") if use_kind=="test" else
            bytes.fromhex("e8 00 00 00 00")
        )
        code = pre+grab+later+op+bytes.fromhex(tail)
        path.write_bytes(framed([(caller, code, ""), (direct_leaf, b"\xc3", "")]))
        for compact in (False, True):
            query = f"origin {use:x},{reg}"
            cold, = session(exe, path, query, compact=compact)
            _, warm = session(exe, path, f"function-asm {caller:x} 20", query, compact=compact)
            assert cold == warm and cold["lines"][0]["rva"] == caller+len(pre), (name, cold, warm)
            if offsets is not None:
                assert [line["rva"] for line in cold["lines"]] == [caller+i for i in offsets], (name, cold)
            if expected is not None:
                assert cold["lines"][0]["text"].endswith(f" ; entry rsp{expected}"), (name, cold)
            else:
                assert all("entry rsp" not in line["text"] for line in cold["lines"]), (name, cold)


def check_pextrw_load_witness(exe, path):
    from test_native_large_fields import elf

    qword = "f3 0f 7e 4f 50"
    dword = "66 0f 6e 4f 58"
    full = "f3 0f 6f 4f 60"
    # (prefix, selected word, queried register, read sites, reaching read)
    cases = (
        (qword, 0, "dx", ((0, "movq", 64),), 0),
        (qword+" 90", 3, "dx", ((0, "movq", 64),), 0),
        (dword, 1, "dx", ((0, "movd", 32),), 0),
        (qword+" f3 0f 7e 4f 58", 2, "dx", ((0, "movq", 64), (5, "movq", 64)), 1),
        # A real 128-bit transfer supplies all eight words. The optional
        # witness currently accepts only m32/m64 moves, not this transfer.
        (full, 0, "dx", ((0, "movdqu", 128),), None),
        (full, 7, "dx", ((0, "movdqu", 128),), None),
        # A narrower overwrite clears the upper words, which are not
        # supplied by either the m32 read or the old overwritten m64.
        (qword+" "+dword, 3, "dx", ((0, "movq", 64), (5, "movd", 32)), None),
        (qword+" 66 0f c4 c8 02", 2, "dx", ((0, "movq", 64),), None),
        (qword+" c5 fc 77", 2, "dx", ((0, "movq", 64),), None),
        ("85 f6 74 05 "+qword, 2, "dx", ((4, "movq", 64),), None),
        (qword, 2, "edx", ((0, "movq", 64),), None),
    )
    for prefix, word, reg, loads, witness in cases:
        body = bytes.fromhex(prefix)
        extract = 0x3000+len(body)
        use = extract+5
        path.write_bytes(elf(body+bytes.fromhex(f"66 0f c5 d1 {word:02x} 66 39 d1 c3")))
        origin = f"origin {use:x},{reg}"
        for compact in (False, True):
            cold, raw, ordinary, vector, warm = session(
                exe, path, origin, "function-asm 3000 32", "explain 3000",
                f"origin {extract:x},xmm1.u128", origin, compact=compact)
            assert cold["lines"] == warm["lines"] and not cold["limited"], (cold, warm)
            decoded = {line["rva"]:line["text"] for line in raw["lines"]}
            assert not raw["limited"] and decoded[extract].startswith("pextrw edx, xmm1,"), raw
            assert [(r["rva"], r["text"].split()[0]) for r in raw["lines"]
                    if r["text"].startswith(("movq xmm1,","movd xmm1,","movdqu xmm1,"))] == [
                        (0x3000+offset,mnemonic) for offset,mnemonic,_ in loads], raw
            assert sum("pextrw" in row for row in text(ordinary)) == 1, ordinary
            assert cold["lines"][0]["rva"] == extract and "pextrw" in text(cold)[0], cold
            if witness is None:
                assert len(cold["lines"]) == 1 and all("source xmm" not in row for row in text(cold)), cold
                if loads[0][2] == 128:
                    assert sum(r["rva"] == 0x3000 and "movdqu" in r["text"]
                               for r in vector["lines"]) == 1, vector
                continue
            offset, _, bits = loads[witness]
            load, bit = 0x3000+offset, word*16
            assert len(cold["lines"]) == 2, cold
            assert cold["lines"][1]["rva"] == load, (cold, raw)
            assert text(cold)[1] == f"source xmm1[{bit}..{bit+15}] from m{bits}: "+decoded[load], (cold, raw)
            assert sum(r["rva"] == load and r["text"].startswith(decoded[load])
                       for r in vector["lines"]) == 1, vector
            first, tail = session(exe, path, origin+" 1", "next", compact=compact)
            assert first["limited"] and first["next_skip"] == 1 and not tail["limited"], (first, tail)
            assert first["lines"]+tail["lines"] == cold["lines"], (first, tail, cold)


def check_interleaved_scalar_reads(exe, path):
    # Three independent m64 reads; broadcast one, then select the
    # appropriate distinct old qword of the packed sum at each result.
    body = bytes.fromhex("66 0f 12 17 66 0f 16 16 f2 0f 10 02 66 0f 14 c0 "
                         "66 0f 58 c2 66 0f 28 c8 66 0f 15 c9 c3")
    path.write_bytes(framed([(0x1000,b"\xc3",""), (0x1020,body,"")]))
    qs = ("origin 103c,xmm0.f64", "origin 103c,xmm1.f64", "origin 103c,xmm0.u128")
    for compact in (False, True):
        low, high, both, raw, _, warm_low, warm_high, warm_both = session(
            exe, path, *qs, "function-asm 1020 30", "explain 1020", *qs, compact=compact)
        assert [low["lines"], high["lines"], both["lines"]] == [
            warm_low["lines"], warm_high["lines"], warm_both["lines"]], (low, high, both)
        machine = {row["rva"]: row["text"] for row in raw["lines"]}
        assert list(machine) == list(range(0x1020, 0x1040, 4)), raw
        assert machine[0x1020].startswith("movlpd xmm2, [rdi]"), raw
        assert machine[0x1024].startswith("movhpd xmm2, [rsi]"), raw
        assert machine[0x1028].startswith("movsd xmm0, qword ptr [rdx]"), raw
        for result, selected in ((low, [0x1020,0x1028]), (high,[0x1024,0x1028]),
                                 (both,[0x1020,0x1024,0x1028])):
            actual = [row["rva"] for row in result["lines"]
                      if row["text"].startswith(("movlpd ", "movhpd ", "movsd "))]
            assert sorted(actual)==selected and not result["limited"], result
            assert "unresolved" not in result.get("scope",""), result
        assert high["lines"][0]["rva"]==0x1038 and low["lines"][0]["rva"]==0x1030, (low,high)


def check_legacy_shuffle_sources(exe, path):
    base = 0x1020
    setup = "66 0f 12 07 66 0f 16 06 66 0f 12 0a 66 0f 16 09 "

    def install(asm):
        body = bytes.fromhex(asm+" c3")
        path.write_bytes(framed([(0x1000,b"\xc3",""), (base,body,"")]))
        return base+len(body)-1

    def loads(result):
        return sorted(r["rva"] for r in result["lines"]
                      if r["text"].startswith(("movlpd ", "movhpd ")))

    for compact in (False, True):
        end = install("0f c6 c0 55")
        for size in ("f32", "f64", "u128"):
            q = f"origin {end:x},xmm0.{size}"
            cold, raw, warm = session(exe, path, q, "function-asm 1020 8", q, compact=compact)
            assert cold["lines"] == warm["lines"] and len(cold["lines"]) == 2, (cold,warm)
            assert cold["lines"][0]["rva"] == base and cold["lines"][1]["rva"] == base, cold
            assert "entry xmm0[32..63]" in text(cold)[1], cold
            assert raw["lines"][0]["text"].startswith("shufps xmm0, xmm0, 0x55"), raw

        # x := old destination.y, y := old destination.z,
        # z := old source.x, w := old source.w.
        end = install(setup+"0f c6 c1 c9")
        qs = tuple(f"origin {end:x},xmm0.{s}" for s in ("f32","f64","u128"))
        low, half, full = session(exe, path, *qs, compact=compact)
        for result, want in ((low,[0x1020]), (half,[0x1020,0x1024]), (full,[0x1020,0x1024,0x1028,0x102c])):
            assert result["lines"][0]["rva"] == 0x1030 and loads(result) == want, result
            assert not result["limited"], result

        # A later legacy scalar replacement kills exactly the result's
        # low lane. The other old destination lane and both source lanes
        # remain live, without reviving the killed read.
        end = install(setup+"0f c6 c1 c9 f3 0f 10 c2")
        q = f"origin {end:x},xmm0"
        low, full = session(exe, path, q+".f32", q+".u128", compact=compact)
        assert loads(low)==[] and len(low["lines"])==2 and "entry xmm2.f32" in text(low)[1], low
        assert loads(full)==[0x1024,0x1028,0x102c], full
        assert full["lines"][0]["rva"]==0x1034 and "entry xmm2.f32" in text(full)[-1], full

        # A real REX register choice is not a physical full-lane input.
        end = install("41 0f c6 c0 c9")
        high, = session(exe, path, f"origin {end:x},xmm0.u128", compact=compact)
        assert "xmm0[32..95]" in text(high)[-1] and "xmm8[0..31,96..127]" in text(high)[-1], high

        # One incoming version is an actual m128 load; the other has a
        # VEX shuffle outside this proof. The known lane cannot close both.
        end = install("85 ff 74 05 0f 10 06 eb 05 c5 f8 c6 c0 1b 0f c6 c0 55")
        query = f"origin {end:x},xmm0.f32"
        mixed, raw, warm = session(exe, path, query, "function-asm 1020 12", query, compact=compact)
        assert mixed["lines"] == warm["lines"], (mixed,warm)
        assert "additional sources unresolved" in mixed.get("scope", ""), mixed
        assert [r["rva"] for r in mixed["lines"] if "movups xmm0, [rsi]" in r["text"]]==[0x1024], mixed
        assert not any("entry xmm0" in r["text"] for r in mixed["lines"]), mixed
        assert any(r["rva"]==0x1029 and "vshufps" in r["text"] for r in raw["lines"]), raw

        # With two actual loads, preserve both distinct incoming sites, not
        # a single unqualified source or a reconstructed narrower memory read.
        end = install("85 ff 74 05 0f 10 06 eb 05 0f 10 02 90 90 0f c6 c0 55")
        both, = session(exe, path, f"origin {end:x},xmm0.f32", compact=compact)
        assert sorted(r["rva"] for r in both["lines"] if "movups " in r["text"])==[0x1024,0x1029], both
        assert "definitions at control-flow join" in both["scope"] and "unresolved" not in both["scope"], both

        for asm in ("0f c6 07 c9", "c5 f8 c6 c1 c9", "62 f1 7c 08 c6 c1 c9"):
            end = install(asm)
            unknown, = session(exe, path, f"origin {end:x},xmm0.u128", compact=compact)
            assert len(unknown["lines"])==1 and unknown["lines"][0]["rva"]==base, unknown
            assert "vector inputs unresolved" in unknown.get("scope", ""), unknown


def check_rsp_copy_after_balanced_tail(exe, path):
    caller, wrapper, leaf, consumer = 0x1020, 0x1050, 0x1060, 0x1074
    def transfer(pc, target, opcode=0xe8):
        return bytes([opcode])+struct.pack("<i",target-pc-5)

    stores = "0f 11 07 0f 11 47 10 0f 11 47 20"
    cases = (
        ("same", "48 89 e7", "", "90", stores+" c3", None, True),
        ("return_address", "48 89 e7", "", "", stores+" 0f 11 04 24 c3", None, False),
        ("caller_return_address", "48 89 e7", "", "", stores+" 0f 11 47 48 c3", None, False),
        ("cycle", "48 89 e7", "", "", stores+" eb fe", None, False),
        ("opaque_earlier", "48 89 e7", "opaque", "", stores+" c3", None, False),
        ("computed_exit", "48 89 e7", "", "", stores+" ff e0", None, False),
        ("unbalanced", "48 89 e7", "", "", stores+" 48 83 ec 08 c3", None, False),
        ("caller_new_slot", "48 89 e7", "", "48 83 ec 10", stores+" c3", None, False),
        ("first_neighbor", "48 8d 7c 24 10", "", "", stores+" c3", None, False),
        ("only_other_slot_written", "48 89 e7", "", "", "0f 11 47 10 c3", None, False),
        ("inside_owner", "48 89 e7", "", "", stores+" c3", leaf+1, False),
    )
    for name, setup, earlier, gap, leaf_bytes, target, want in cases:
        code = bytes.fromhex("48 83 ec 48 "+setup)
        if earlier:
            code += transfer(caller+len(code),0x107c)
            code += bytes.fromhex(setup)
        first = caller+len(code)
        code += transfer(first,wrapper)+bytes.fromhex(gap)
        copy = caller+len(code)
        code += bytes.fromhex("48 89 e6")
        second = caller+len(code)
        code += transfer(second,consumer)
        code += bytes.fromhex("48 83 c4 "+("58" if name=="caller_new_slot" else "48")+" c3")
        path.write_bytes(framed([
            (0x1000,b"\xc3",""), (caller,code,""),
            (wrapper,b"\x90"+transfer(wrapper+1,target if target is not None else leaf,0xe9),""),
            (leaf,bytes.fromhex(leaf_bytes),""),
            (consumer,bytes.fromhex("0f 10 06 c3"),""),
            (0x107c,bytes.fromhex("c2 08 00"),""),
        ]))
        for compact in (False, True):
            pre, response, raw, normal, raw_wrapper, raw_leaf, warm = session(
                exe,path,f"origin {first:x},rdi",f"origin {second:x},rsi",
                "function-asm 1020 20","explain 1020",
                "function-asm 1050 12","function-asm 1060 12",f"origin {second:x},rsi",compact=compact)
            assert raw_wrapper["lines"][0]["rva"]==wrapper and raw_leaf["lines"][0]["rva"]==leaf, (name,raw_wrapper,raw_leaf)
            assert any(r["rva"]==wrapper+1 and r["text"].startswith("jmp") for r in raw_wrapper["lines"]), raw_wrapper
            assert response["lines"]==warm["lines"] and not response["limited"], (name,response,warm)
            assert response["lines"][0]["rva"]==copy, (name,response)
            assert any(r["rva"]==first and "call" in r["text"] for r in raw["lines"]), raw
            assert all("verified return from call@" not in r["text"] for r in normal["lines"]), normal
            if want:
                assert "entry rsp-72" in pre["lines"][0]["text"], pre
                assert "entry rsp-72" in response["lines"][0]["text"], response
                assert f"verified return from call@+0x{first:x}" in response["lines"][0]["text"], response
                assert "unresolved" not in response.get("scope",""), response
                assert any(r["rva"]==caller and r["text"].startswith("sub rsp") for r in response["lines"]), response
            else:
                assert not any("entry rsp" in r["text"] or "verified return" in r["text"]
                               for r in response["lines"]), (name,response)
                assert [r["rva"] for r in response["lines"]]==(
                    [copy, copy-4] if name=="caller_new_slot" else [copy]), (name,response)
                scope=response.get("scope") or (pre.get("scope","") if response.get("scope_ref")=="prev" else "")
                assert "unresolved" in scope, (name,response,pre)


def check_legacy_xmm_qword_origin(exe, path):
    from test_native_large_fields import elf

    # Query an original m64 transfer; the prior m128 store supplies only
    # one half and never claims the vector's current or entry value.
    for name, pre, read, rest, reg, site, lane in (
            ("high_disjoint", "0f 29 54 24 e8 c7 44 24 f8 00 00 00 00", "4c 8b 54 24 f0", "c3",
             "r10", 0, "xmm2[64..127]"),
            ("low_allocated", "48 83 ec 28 0f 29 6c 24 10 4d 8d 4b 01", "4c 8b 44 24 10", "48 83 c4 28 c3",
             "r8", 4, "xmm5[0..63]"),
            ("latest_before_xmm_write", "0f 29 54 24 e8 0f 29 5c 24 e8 66 0f ef db", "4c 8b 54 24 f0", "c3",
             "r10", 5, "xmm3[64..127]"),
            ("partial_overlap", "0f 29 54 24 e8 c6 44 24 f7 51", "4c 8b 54 24 f0", "c3", "r10", None, None),
            ("scalar_overwrite", "0f 29 54 24 e8 48 89 74 24 f0", "4c 8b 54 24 f0", "c3", "r10", None, None),
            ("unknown_alias", "0f 29 54 24 e8 89 0f", "4c 8b 54 24 f0", "c3", "r10", None, None),
            ("mxcsr_barrier", "0f 29 54 24 e8 0f ae 5c 24 f8", "4c 8b 54 24 f0", "c3", "r10", None, None),
            ("bypass", "85 ff 74 05 0f 29 54 24 e8", "4c 8b 54 24 f0", "c3", "r10", None, None),
            ("changed_sp", "48 83 ec 28 0f 29 64 24 10 48 83 c4 08", "4c 8b 54 24 10", "48 83 c4 20 c3",
             "r10", None, None),
            ("dword_read", "0f 29 54 24 e8", "44 8b 54 24 f0", "c3", "r10d", None, None),
            ("movups", "0f 11 54 24 e8", "4c 8b 54 24 f0", "c3", "r10", None, None)):
        prefix, load, tail=map(bytes.fromhex,(pre,read,rest))
        at=0x3000+len(prefix)
        q=f"origin {at+len(load):x},{reg}"
        path.write_bytes(elf(prefix+load+tail))
        for compact in (False, True):
            answer, raw, normal, detailed, warm=session(exe,path,q,"function-asm 3000 32",
                "explain 3000","decompile 3000 32",q,compact=compact)
            anchors={row["rva"]:row["text"] for row in raw["lines"]}
            assert answer["lines"]==warm["lines"] and not answer["limited"], (name,answer,warm)
            assert answer["lines"][0]=={"rva":at,"text":anchors[at]}, (name,answer)
            assert not any("stack store:" in r["text"] for result in (raw,normal,detailed)
                           for r in result["lines"]), (name,raw,normal,detailed)
            if site is not None:
                writer=0x3000+site
                expected="stack store: "+anchors[writer]+" ; value: "+lane
                assert answer["lines"][1:]==[{"rva":writer,"text":expected}], (name,answer)
            else:
                assert not any(" ; value: xmm" in r["text"] for r in answer["lines"]), (name,answer)
                if name=="scalar_overwrite":
                    assert answer["scope"]=="known predecessor path",answer
                    assert answer["lines"][1:]==[{
                        "rva":0x3005,
                        "text":"stack store: "+anchors[0x3005]+" ; entry rsi (SysV integer arg2)",
                    }],answer


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(sys.argv[1]).resolve()
        check_legacy_xmm_qword_origin(exe, Path(tmp)/"legacy-xmm-qword.elf")
        check_pextrw_load_witness(exe, Path(tmp)/"pextrw-load-witness.elf")
        check_interleaved_scalar_reads(exe, Path(tmp)/"interleaved-qwords.elf")
        check_legacy_shuffle_sources(exe, Path(tmp)/"shuffle-sources.elf")
        check_rsp_copy_coordinates(exe, Path(tmp)/"rsp-copy-coordinates.elf")
        check_rsp_copy_after_balanced_tail(exe, Path(tmp)/"rsp-balanced-tail.elf")
        check_split_word_stack_value(exe, Path(tmp)/"split-word.elf")
        check_preserved_dword(exe, Path(tmp)/"preserved-dword.elf")
        check_ret_setcc_known_upper(exe, Path(tmp)/"setcc-upper.elf")
        check_accumulator_extension_lanes(exe, Path(tmp)/"acc-extension.elf")
        check_bswap_load_bytes(exe, Path(tmp)/"swap-load-byte.elf")
        check_joins(exe, Path(tmp)/"joins.dll")
        check_helpers(exe, Path(tmp)/"helper.bin")
        check_reuse(exe, Path(tmp)/"reuse.dll")
        check_operand_rows(exe, Path(tmp)/"operands.dll")
        check_local_rsp(exe, Path(tmp)/"local-rsp.bin")
        check_local_rbp(exe, Path(tmp)/"local-rbp.bin")
        check_leave_stack_source(exe, Path(tmp)/"leave-stack.elf")
        check_leave_stack_edges(exe, Path(tmp)/"leave-edges.elf")
        check_ymm_stack_witness(exe, Path(tmp)/"ymm-stack.elf")
        check_eax_return_paths(exe, Path(tmp)/"eax-return.dll")
        check_linear_eax_return(exe, Path(tmp)/"linear-eax-return.dll")
        check_partial_rotate_source(exe, Path(tmp)/"partial-rotate.elf")
        check_bmi2_shift_sources(exe, Path(tmp)/"bmi2-shift.elf")
        check_bmi2_direct_entries(exe, Path(tmp)/"bmi2-direct-entries.elf")
        check_dividend_versions(exe, Path(tmp)/"dividend-versions.elf")
        check_dividend_direct_entries(exe, Path(tmp)/"dividend-direct-entries.elf")
        check_joined_literal_gap(exe, Path(tmp)/"joined-literal-gap.elf")
    print("[PASS] cross-block stack origins, loop stores and helper frame effects")
