"""Static stack provenance across joins and loops. The fixtures never execute."""
import struct
import sys
import tempfile
from pathlib import Path

from test_native_elf import image as elf_image
from test_native_origin_joins import session, text
from test_native_query import program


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


def check_vector_across_leaf(exe, path):
    caller = bytes.fromhex("48 83 ec 28 66 0f ef c0 e8 00000000 0f 11 03 48 83 c4 28 c3")
    # Only one of the two returns executes the arm. A single possible
    # clobber, including an alias of a wider register, blocks the proof.
    for change, kept in (("89 d0", True), ("66 0f ef c9", True), ("c5 f8 77", True),
                         ("0f 11 01", True), ("f3 48 ab", True),
                         ("c5 fc 77", False), ("f3 0f 10 c1", False),
                         ("0f ae 09", False), ("48 0f ae 09", False),
                         ("0f ae 29", False), ("48 0f ae 29", False),
                         ("66 0f ef c0", False), ("c5 f4 57 c2", False), ("ff d2", False)):
        arm = bytes.fromhex(change)
        helper = bytes.fromhex("85 c9 74") + bytes([len(arm)]) + arm + bytes.fromhex("89 c8 c3")
        data, (target, start) = program([helper, caller])
        struct.pack_into("<i", data, 0x200+start-0x1000+9, target-start-13)
        path.write_bytes(data)
        queries = [f"origin {start+13:x},xmm0{suffix}" for suffix in ("", ".f32", ".f64")]
        for compact in (True, False):
            answers = session(exe, path, *queries, *queries[::-1], compact=compact)
            for i, reply in enumerate(answers):
                if reply.pop("scope_ref", None) == "prev":
                    assert compact and i
                    reply["scope"] = answers[i-1]["scope"]
            assert answers[:3] == answers[3:][::-1], (change, answers)
            for answer in answers[:3]:
                assert answer["lines"][0]["rva"] == start+(4 if kept else 8), (change, answer)
                assert ("callee result unresolved" in answer["scope"]) != kept, (change, answer)
                if kept:
                    assert ("assuming normal return" in answer["scope"]) == (change in ("0f 11 01", "f3 48 ab"))

    # Replay both reaching definitions at a join. The helper itself
    # branches and never touches XMM4. A third arm ends at a breakpoint.
    helper = bytes.fromhex("85 c9 74 02 31 c0 89 c8 c3")
    prefix = bytes.fromhex("48 83 ec 28 85 d2 74 01 cc 66 0f ef e4 85 c9 74 03 0f 28 e2")
    data, (target, start) = program([helper, prefix+bytes.fromhex("e8 00000000 0f 11 23 48 83 c4 28 c3")])
    call = start+len(prefix)
    struct.pack_into("<i", data, 0x200+call-0x1000+1, target-call-5)
    path.write_bytes(data)
    answer, = session(exe, path, f"origin {call+5:x},xmm4")
    assert [line["rva"] for line in answer["lines"]] == [start+9, start+17], answer
    assert "known incoming edges" in answer["scope"] and "partial: interrupt transfer" in answer["scope"]

    # The same restore also kills a value on a straight-line path.
    data, (target, start) = program([bytes.fromhex("0f ae 09 c3"), caller])
    struct.pack_into("<i", data, 0x200+start-0x1000+9, target-start-13)
    path.write_bytes(data)
    answer, = session(exe, path, f"origin {start+13:x},xmm0")
    assert answer["lines"][0]["rva"] == start+8 and "callee result unresolved" in answer["scope"], answer


def check_immediate_store_lanes(exe, path):
    # The whole m128 read falls back to lane-sized sources. Cover both
    # distinct addresses with equal literal bits, and different dword values.
    cases=(
        ("c7 04 24 01 00 00 00 c7 44 24 04 02 00 00 00 48 c7 44 24 08 03 00 00 00",
         [(0x1014, "[rsp], 0x01"), (0x101b, "[rsp+0x04], 0x02"), (0x1023, "[rsp+0x08], 0x03")]),
        ("48 c7 04 24 03 00 00 00 48 c7 44 24 08 03 00 00 00",
         [(0x1014, "[rsp], 0x03"), (0x101c, "[rsp+0x08], 0x03")]),
    )
    for stores, expected in cases:
        body=bytes.fromhex("48 83 ec 18 "+stores+" 66 0f 6f 04 24 48 83 c4 18 c3")
        path.write_bytes(program([b"\xc3",body])[0])
        for compact in (False,True):
            (origin,)=session(exe,path,f"origin {0x1010+len(body)-1:x},xmm0",compact=compact)
            assert not origin["limited"] and len(origin["lines"])==1+len(expected), origin
            assert origin["lines"][0]["text"]=="movdqa xmm0, [rsp]", origin
            for row,(ip,tail) in zip(origin["lines"][1:],expected):
                assert row["rva"]==ip and row["text"].startswith("stack store: "), origin
                assert row["text"].endswith(tail), origin


def check_lane_selection(exe, path):
    # A whole-vector request needs both loads. The low scalar or pair
    # can depend on just one input, including one of the upper lanes.
    for opcode, second, pair, high in (
        ("0f c6 c1 00", False, False, False),   # shufps
        ("c5 f8 c6 c1 e4", False, False, False),
        ("0f 14 c1", False, True, False),       # unpcklps
        ("0f 15 c1", False, True, True),        # unpckhps
        ("66 0f c6 c1 02", False, False, False),
        ("f3 0f c2 c1 06", True, True, False),  # scalar mask comparison
    ):
        body = bytes.fromhex("0f 10 01 0f 10 0a " + opcode + " c3")
        path.write_bytes(program([b"\xc3", body])[0])
        end = 0x1010 + len(body) - 1
        replies = session(exe, path, *(f"origin {end:x},xmm0{suffix}"
                                      for suffix in (".f32", ".f64", "")), compact=True)
        for answer, want_second in zip(replies, (second, pair, True)):
            loads = {row["rva"] for row in answer["lines"] if row["text"].startswith("movups ")}
            assert answer["lines"][0]["rva"] == 0x1016 and not answer["limited"], answer
            assert loads == ({0x1010, 0x1013} if want_second else {0x1010}), answer
        if high:
            assert "xmm0[64..95]" in str(replies[0]), replies[0]


def check_vector_spill_gpr_slices(exe, path):
    # Whole fixed MOVAPS, then one scalar reload. The source is a physical
    # bit slice at the store, not the current XMM value or its type.
    for mid,load,bits in (
        ("66 0f ef c0", "48 8b 04 24", "0..63"),
        ("", "48 8b 44 24 08", "64..127"),
        ("", "8b 44 24 08", None),
        ("89 4c 24 0c", "48 8b 44 24 08", None),  # partial overwrite
        ("89 01", "48 8b 44 24 08", None),        # unknown alias
        ("85 c9 74 04 89 4c 24 0c", "48 8b 44 24 08", None),  # two paths
    ):
        body=bytes.fromhex("48 83 ec 18 0f 29 04 24 "+mid+" "+load+" 48 83 c4 18 c3")
        path.write_bytes(program([b"\xc3",body])[0])
        load_ip=0x1018+len(bytes.fromhex(mid))
        at=0x1010+len(body)-5
        for compact in (False,True):
            origin, raw = session(exe,path,f"origin {at:x},rax",f"asm {load_ip:x} 1",compact=compact)
            assert not origin["limited"] and origin["lines"][0]==raw["lines"][0], origin
            notes=[row for row in origin["lines"] if " at store" in row["text"]]
            if bits:
                assert len(origin["lines"])==2 and len(notes)==1, origin
                assert notes[0]["rva"]==0x1014 and notes[0]["text"].endswith(
                    f"source: xmm0[{bits}] at store"), origin
            else:
                assert not notes, origin


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(sys.argv[1]).resolve()
        check_joins(exe, Path(tmp)/"joins.dll")
        check_helpers(exe, Path(tmp)/"helper.bin")
        check_reuse(exe, Path(tmp)/"reuse.dll")
        check_operand_rows(exe, Path(tmp)/"operands.dll")
        check_eax_return_paths(exe, Path(tmp)/"eax-return.dll")
        check_vector_across_leaf(exe, Path(tmp)/"vector-through-leaf.dll")
        check_immediate_store_lanes(exe, Path(tmp)/"immediate-lanes.dll")
        check_vector_spill_gpr_slices(exe, Path(tmp)/"vector-spill.dll")
        check_lane_selection(exe, Path(tmp)/"lanes.dll")
    print("[PASS] cross-block stack origins, loop stores and helper frame effects")
