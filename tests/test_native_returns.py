"""Check value widths, joins and return-site evidence in functions with effects."""
from pathlib import Path
import struct
import sys
import tempfile

from test_native_callsite import run, text
from test_native_query import program


def check(exe, root):
    path = root/"receipt.dll"
    # A complete register write can supply a narrower result. Keep the
    # original load width, and don't switch register classes on failure.
    for code, ty, expr in [
            ("48 89 c8", "u32", "u32(entry)"),
            ("48 89 c8", "u64", "entry"),
            ("48 8b 41 08", "u32", "u32(entry->total)"),
            ("48 89 c8", "void", ""),
            ("f2 0f 58 c1", "u32", "")]:
        path.write_bytes(program([bytes.fromhex(code+" c3")])[0])
        brief, full = run(exe, path, ["explain 1000", "decompile 1000"],
                          "1000 "+ty+" show(Item* entry)\nItem+8 u64 total\n")
        if expr:
            assert text(brief) == "return "+expr and "return "+expr+";" in text(full), (brief, full)
            assert ("EAX result" if ty == "u32" else "RAX result") in brief["scope"], brief
        else:
            assert all("return " not in text(q) and "XMM0.f" not in q["scope"]
                       for q in (brief, full)), (brief, full)

    prefix = "89 51 04 "  # entry->paid = cost
    declarations = " mark(Item* entry, u32 cost)\nItem+4 u32 paid\nItem+8 u32 total\n"

    def query(tail, ty="u32", note="", commands=None):
        path.write_bytes(program([bytes.fromhex(prefix+tail+" c3")])[0])
        return run(exe, path, commands or ["explain 1000 40", "decompile 1000 40"],
                   "1000 "+ty+declarations+note)

    for code, ty, expr in [
            ("b8 07000000", "u32", "7"),
            ("8b 41 08", "u32", "entry->total"),
            ("8b 41 08", "u8", "u8(entry->total)"),
            ("66 b8 0800", "u16", "8"),
            ("8d 42 08", "u32", "u32(rdx+8)"),
            ("0f be 41 04", "u64", "u32(i8(mem8[rcx+4]))"),
            ("b8 ffffffff", "u64", "u32(-1)"),
            ("31 c0", "u8", "0"),
            ("89 d0", "u32", "cost")]:
        compact, full = query(code, ty)
        assert text(compact) == "entry->paid=cost\nreturn "+expr, compact
        assert text(full) == "entry->paid = cost;\nreturn "+expr+";", full
    # RET is still independently accessible after folding a result.
    page, last, asm, full, fields, again = query("8b 41 08", commands=[
        "explain 1000 1", "next", "asm @1 2", "function-asm 1000 40",
        "fields 1000 10", "explain 1000 1 1"])
    assert text(page) == "entry->paid=cost" and text(last) == text(again) == "return entry->total"
    assert last["lines"][0]["rva"] == again["lines"][0]["rva"] == 0x1003
    assert [row["rva"] for row in asm["lines"]] == [0x1003, 0x1006]
    assert "mov eax" in text(asm) and "ret" in text(asm) and len(full["lines"]) == 3
    assert "entry->paid" in text(fields) and "entry->total" in text(fields)
    for ty, tail in [
            ("u8", "b4 08"),                    # AH alone
            ("u16", "b0 01"),                   # only AL written
            ("u32", "66 89 d0"),                # only AX written
            ("u16", "85 d2 0f 95 c0"),          # only a SETcc
            ("u32", "85 d2 74 05 b8 08000000"), # branch directly to RET
            ("u16", "b0 01 85 d2 74 02 31 c0"),
            ("u32", "89 d0 ff d1"),             # unknown call clobbers input
            ("void", "89 d0")]:
        full = text(query(tail, ty)[1])
        assert "return " not in full and "ret();" in full, (ty, tail, full)

    # A proven prior write can supply all other bits. A jump directly
    # to RET always bypasses the last write.
    full = text(query("89 d0 85 d2 74 05 b8 08000000")[1])
    assert "eax = 8;" in full and "return eax;" in full and "return 8" not in full, full
    full = text(query("31 c0 85 d2 74 02 b0 03", "u16")[1])
    assert "al = 3" in full and "return ax;" in full, full

    # A register comparison can be scheduled on either side of an
    # independent default. Keep the physical source of a memory CMOV.
    choose = "41 0f 45 c0"  # cmovnz eax,r8d
    for prepare in ("85 d2 b8 07000000 ", "b8 07000000 85 d2 "):
        compact, full, page, raw = query(prepare+choose, commands=[
            "explain 1000", "decompile 1000", "explain 1000 1 1", "asm @1 3"])
        assert text(compact) == "entry->paid=cost\nreturn (cost ? r8d : 7)", compact
        assert text(full).endswith("return (cost != 0 ? r8d : 7);"), full
        assert text(page) == text(compact).splitlines()[-1]
        assert raw["lines"][0]["rva"] == page["lines"][0]["rva"]
        assert "cmovnz eax, r8d" in text(raw), raw
    for tail in ("85 d2 b2 01 "+choose,             # low byte of comparison changed
                 "85 d2 b6 01 "+choose,             # high byte of comparison changed
                 "39 51 08 b8 07000000 "+choose,    # comparison reads memory
                 "85 d2 b8 07000000 0f 45 41 08",   # unconditional memory read
                 "85 d2 b8 07000000 "+choose+" 11 d0",  # ADC observes carry
                 "45 85 c0 74 02 85 d2 b8 07000000 "+choose):  # second entry
        full = text(query(tail)[1])
        assert "cmovnz" in full and " ? " not in full, (tail, full)
    full = text(query("85 d2 41 b8 07000000 0f 95 c0", "u8")[1])
    assert "r8d = 7;" in full and "return (cost != 0);" in full, full
    full = text(query("85 d2 b8 07000000 "+choose, note="1003 ; still here\n")[1])
    assert "still here" in full and "cmovnz" in full, full

    # SETcc only changes AL. It may stand for a wider 0/1 result after
    # a dominating zero, unless the comparison itself depends on that zero.
    for ty in ("u8", "u16", "u32", "u64"):
        compact, full = query("31 c0 85 d2 0f 95 c0", ty)
        assert text(compact) == "entry->paid=cost\nreturn (cost != 0)", compact
        assert text(full).endswith("return (cost != 0);"), full
    raw, = run(exe, path, ["decompile 1000"])
    assert "EAX result?" in raw["scope"] and "return (edx != 0)" in text(raw), raw
    for tail in ("b8 00010000 85 d2 0f 95 c0", "31 c0 85 c0 0f 94 c0",
                 "85 d2 74 02 31 c0 85 d2 0f 95 c0", "31 c0 39 10 0f 95 c0"):
        typed = text(query(tail)[1])
        assert "return (" not in typed and "al = " in typed, typed
        untyped, = run(exe, path, ["decompile 1000"])
        assert "return " not in text(untyped) and "result?" not in untyped["scope"], untyped
    # Truncation of a wider load must remain explicit and every alternate
    # entry into an exit must also supply the entire return register.
    for tail in ("8a 41 08", "66 8b 41 08", "85 d2 74 05 b8 01000000",
                 "85 d2 74 06 b8 01000000 c3 b0 01",
                 "48 89 ca b8 07000000",        # possible RDX:RAX pair
                 "0f 28 c1 b8 07000000"):       # independent XMM0 result
        query(tail)
        untyped, = run(exe, path, ["decompile 1000"])
        assert "return " not in text(untyped), untyped

    # The return-site annotation must not migrate to the earlier load.
    for note in ("1006 ; finish line\n", "1006 done\n"):
        compact, full = query("8b 41 08", note=note,
                              commands=["explain 1000 1 2", "decompile 1000 1 2"])
        for answer in (compact, full):
            last = answer["lines"][-1]
            assert last["rva"] == 0x1006 and "return eax" in last["text"], answer
            if ";" in note:
                assert "finish line" in last["text"], answer
        if ";" not in note:
            raw, = query("8b 41 08", note=note, commands=["asm done 1"])
            assert text(raw) == "ret" and raw["lines"][0]["rva"] == 0x1006, raw

    # High-byte sources are slices of an existing word. A low-byte write
    # cannot supply the missing bits. Preserve the original memory width.
    for tail, expr in [
            ("0f b6 c5", "(u16(arg1) >> 8)"),
            ("0f be c5", "u32(i8((u16(arg1) >> 8)))"),
            ("89 d0 0f b6 c4", "(u16(arg2) >> 8)"),
            ("8b 01 0f b6 c4", "(u16(mem32[arg1]) >> 8)"),
            ("66 b8 1234 0f b6 c4", "52"),
            ("89 c8 38 c4 0f 94 c0 0f b6 c0", "((u16(arg1) >> 8) == u8(arg1))"),
            ("88 c8 0f b6 c4", ""),
            ("b0 42 0f b6 c4", "")]:
        path.write_bytes(program([bytes.fromhex(tail+" c3")])[0])
        full = text(run(exe, path, ["decompile 1000"])[0])
        if expr:
            assert "return "+expr+";" in full, (tail, full)
        else:
            assert "return " not in full and "u8(ah)" in full, (tail, full)


def check_restored_results(exe, root):
    path = root/"balance.dll"
    setup = "53 56 48 83 ec 28 89 11 "
    end = "48 83 c4 28 5e 5b c3"
    programs = (
        setup+"8b 41 08 "+end,
        setup+"48 89 c8 "+end,
        setup+"8b 41 08 48 83 c4 28 5e 58 c3",    # POP RAX
        setup+"85 d2 74 03 8b 41 08 "+end,        # branch to ADD
        setup+"85 d2 74 08 8b 41 08 "+end,        # branch to second POP
        setup+"b0 01 "+end,                        # partial write
        setup+"89 d0 48 83 c4 28 89 01 5e 5b c3", # useful work after result
        setup+"85 d2 74 0a 8b 41 08 "+end+" 48 89 c8 "+end,
        setup+"85 d2 74 0a 8b 41 08 "+end+" 31 c0 "+end,
        setup+"0f 28 c1 89 d0 "+end,
        setup+"89 54 24 20 8b 41 08 "+end,        # frame stays visible
    )
    image, ips = program([bytes.fromhex(s) for s in programs])
    path.write_bytes(image)
    cases = run(exe,path,[f"decompile {p:x} 32" for p in ips])
    for i in (0,1,8,10):
        reg = "rax" if i==1 else "eax"
        assert (reg.upper()+" result?") in cases[i]["scope"], cases[i]
        assert text(cases[i]).count("return "+reg+";") == (2 if i==8 else 1), cases[i]
    for i in (2,3,4,5,6,7,9):
        assert "result?" not in cases[i]["scope"] and "return " not in text(cases[i]), cases[i]
    compact, full, raw = run(exe,path,["explain 1000 32","decompile 1000 32","function-asm 1000 32"])
    assert "return mem32[rcx+8]" in text(compact) and "pop " not in text(compact), compact
    assert full == cases[0] and "pop rsi" in text(raw) and "pop rbx" in text(raw), (full,raw)
    declared, = run(exe,path,["explain 1000 32"],"1000 void post(u64 ptr, u32 amount)\n")
    assert "return " not in text(declared) and "result?" not in declared["scope"], declared
    marked, = run(exe,path,["decompile 1000 32"],"100f ; restore\n")
    assert "result?" not in marked["scope"] and text(marked).count("// restore")==1, marked


def check_shared_values(exe, root):
    path = root/"shared-values.dll"

    def views(value="31 c0", result="u32", note="", frame=True, pop="5b"):
        # Two checks branch back to the same failure result. Both physical
        # exits restore the frame, and only the successful path stores data.
        opening = bytes.fromhex("53 48 83 ec 20") if frame else b""
        closing = bytes.fromhex("48 83 c4 20 "+pop+" c3") if frame else b"\xc3"
        failure = bytes.fromhex(value)+closing
        target = len(opening)+2
        code = opening+bytes((0xeb, len(failure)))+failure
        for check in ("48 85 c9", "89 11 85 d2"):
            code += bytes.fromhex(check)
            code += bytes((0x74, (target-len(code)-2) % 256))
        path.write_bytes(program([code+bytes.fromhex("89 d0")+closing])[0])
        signature = "1000 "+result+" post(Item* item, u32 count, u32 fallback)\n"
        full, short, raw, again = run(exe, path, ["decompile 1000 64", "explain 1000 64",
                                                "function-asm 1000 64", "decompile 1000 64"], signature+note)
        assert full == again and text(raw).count("jz ") == 2, (full, raw, again)
        return text(short), text(full)

    brief, full = views()
    assert brief.count(") return 0")==2 and "goto " not in brief, brief
    assert full.count("goto L1007")==2 and full.count("pop(rbx);")==2, full
    reg, _ = views("44 89 c0")
    assert reg.count(") return fallback")==2, reg
    narrow, _ = views("44 89 c0", result="u8", frame=False)
    assert narrow.count(") return u8(fallback)")==2 and "goto " not in narrow, narrow
    entry, _ = views(note="1000 ; entry save\n")
    assert "push rbx" in entry and entry.count("// entry save")==1, entry
    for options in (dict(value="8b 41 04"), dict(value="b0 01"), dict(result="void"),
                    dict(pop="5e"), dict(note="1007 ; failure result\n")):
        kept, _ = views(**options)
        assert ") return " not in kept and "L1007" in kept, (options, kept)


def check_untyped_cleanup(exe, root):
    path = root/"cleanup.dll"

    def views(value="31 c0", ending="48 83 c4 20 5b c3", note="", mixed=False):
        # The normal exit ends with a memory write. The detached failure
        # path clears a register but does not prove an integer signature.
        failure = bytes.fromhex(value+" "+ending)
        code = bytes.fromhex("53 48 83 ec 20")+bytes((0xeb, len(failure)))+failure
        for check in ("48 85 c9", "89 11 85 d2"):
            code += bytes.fromhex(check)
            code += bytes((0x74, (7-len(code)-2) % 256))
        if mixed:
            code += bytes((0x45, 0x85, 0xc0, 0x75, 2, 0xeb, (7-len(code)-7) % 256))
        code += bytes.fromhex("89 51 04 48 83 c4 20 5b c3")
        path.write_bytes(program([code])[0])
        first, brief, raw, again = run(exe, path, ["decompile 1000 64", "explain 1000 64",
                                                 "function-asm 1000 64", "decompile 1000 64"], note)
        assert first==again and "result?" not in brief["scope"] and "return " not in text(brief), brief
        assert "L1007" in text(first) and "push rbx" in text(raw), (first, raw)
        return text(brief)

    for op, reg in (("31 c0", "eax"), ("48 29 c0", "rax"), ("b8 00000000", "eax")):
        brief = views(op)
        assert brief.count(") ret ["+reg+"=0]")==2 and "goto " not in brief, brief
        assert brief.count("[rcx]=edx")==1 and brief.count("[rcx+4]=edx")==1, brief
    mixed = views(mixed=True)
    assert mixed.count(") ret [eax=0]")==2 and mixed.endswith(
        "if (r8d) {\n [rcx+4]=edx\n ret\n}\nret [eax=0]"), mixed
    for options in (dict(value="30 c0"), dict(value="31 d0"), dict(value="8b 01"),
                    dict(value="31 c0 89 41 08"), dict(ending="48 83 c4 20 5e c3"),
                    dict(ending="48 83 c4 20 5b c2 0800"), dict(note="1007 ; check failure\n")):
        kept = views(**options)
        assert "ret [" not in kept, (options, kept)

    # The entry jumps over the link update. The common failure exit
    # must not execute the successful store after the loop.
    walk = bytes.fromhex(
        "53 48 83 ec 20 48 89 cb eb 11 48 8b 43 20 48 85 c0 74 1a 48 39 d8 74 15 48 89 c3 "
        "48 89 d9 80 7b 08 06 75 e6 48 89 0a 48 83 c4 20 5b c3 31 c0 48 83 c4 20 5b c3")
    path.write_bytes(program([walk])[0])
    before, brief, after = run(exe, path, ["decompile 1000 64", "explain 1000 64", "decompile 1000 64"])
    assert before == after and "goto L101b" in text(before), before
    assert text(brief) == ("rbx=rcx\nwhile (true) {\n rcx=rbx\n if (mem8[rbx+8] == 6) break\n"
                           " rax=[rbx+32]\n if (!rax || rax == rbx) ret [eax=0]\n"
                           " rbx=rax\n}\n[rdx]=rcx\nret"), brief


def check_split_cleanup(exe, root):
    path = root/"split.dll"

    def views(value="31 c0", leaf=False, bridge=False, bypass=0, note="", normal=""):
        # The two failed checks enter the assignment. Success bypasses it
        # and enters the first restore (or the plain RET in a leaf).
        saved = b"" if leaf else bytes.fromhex("53 48 83 ec 20")
        end = b"\xc3" if leaf else bytes.fromhex("48 83 c4 20 5b c3")
        fallback = bytes.fromhex(value)
        failed = len(saved)+2
        common = failed+len(fallback)
        checks = common+(2 if bridge else len(end))
        code = saved+bytes((0xeb, checks-failed))+fallback
        code += b"\xeb\x00" if bridge else end
        for check in ("48 85 c9", "89 11 85 d2"):
            code += bytes.fromhex(check)
            code += bytes((0x74, (failed-len(code)-2) % 256))
        code += bytes.fromhex("89 51 04 "+normal)
        if bridge:
            code = code[:common+1]+bytes((len(code)-checks,))+code[checks:]+end
        else:
            code += bytes((0xeb, (common+bypass-len(code)-2) % 256))
        path.write_bytes(program([code])[0])
        full, brief, raw, again = run(exe, path, ["decompile 1000 48", "explain 1000 48",
                                                 "function-asm 1000 48", "decompile 1000 48"], note)
        assert full == again and text(raw).count("ret")==1, (full, raw, again)
        return brief

    for leaf, bridge in ((False, False), (True, False), (False, True)):
        for op, write in (("31 c0", "eax=0"), ("b8 02000000", "eax=2"), ("4c 89 c0", "rax=r8")):
            q = views(op, leaf, bridge)
            brief = text(q)
            assert "result?" not in q["scope"] and "return " not in brief, q
            assert brief.count(") ret ["+write+"]")==2 and "goto " not in brief, q
            assert brief.count("[rcx]=edx")==1 and brief.endswith("[rcx+4]=edx\nret"), q

    typed = views("44 89 c0", note="1000 u8 post(Item* item, u32 count, u32 fallback)\n",
                  normal="89 d0")
    assert text(typed).count(") return u8(fallback)")==2 and "goto " not in text(typed), typed
    assert text(typed).endswith("return u8(count)"), typed

    for issue in (dict(bypass=4), dict(bypass=5), dict(value="89 e0"), dict(value="8b 01"),
                  dict(value="31 c0 11 41 08"), dict(value="b0 01"), dict(value="31 c0 89 41 08"),
                  dict(note="1007 ; failure path\n"), dict(note="1009 ; shared restore\n")):
        result = views(**issue)
        assert "ret [" not in text(result), (issue, result)
        if "note" in issue:
            assert text(result).count(issue["note"].split("; ")[1].strip())==1, result

    # The outer condition already skips the whole body. Keep its fallback
    # even though the immediately preceding instruction is an unconditional
    # jump to RET. Only the nested check gets a new conditional exit.
    guarded = bytes.fromhex("48 85 c9 74 10 85 d2 75 07 89 11 45 85 c0 74 05 89 51 04 eb 02 31 c0 c3")
    path.write_bytes(program([guarded])[0])
    first, brief, again, page, raw = run(exe, path, ["decompile 1000", "explain 1000", "decompile 1000",
                                                   "explain 1000 1 3", "asm @1 2"])
    assert first==again and text(first).count("goto L1015")==1, first
    assert text(brief)==("if (rcx) {\n if (!edx) {\n  [rcx]=edx\n  if (!r8d) ret [eax=0]\n"
                         " }\n [rcx+4]=edx\n ret\n}\neax=0\nret"), brief
    assert page["lines"]==[{"rva":0x100b,"text":"  if (!r8d) ret [eax=0]"}], page
    assert [row["rva"] for row in raw["lines"]]==[0x100b, 0x100e], raw


def check_shared_jumps(exe, root):
    path = root/"jumps.dll"

    def views(value="44 89 c0", note="", prefix=b""):
        # A short and a near jump reach the same register assignment.
        # The write of 42 is not the value returned on either path.
        action = bytes.fromhex(value+" 48 83 c4 20 5b c3")
        code = bytes.fromhex("53 48 83 ec 20 eb")+bytes([len(action)])+action
        code += bytes.fromhex("85 d2 74 07 b8 2a000000 eb")
        code += (7-len(code)-1).to_bytes(1, "little", signed=True)
        code += bytes.fromhex("89 11")+prefix+b"\xe9"
        code += (7-len(code)-4).to_bytes(4, "little", signed=True)
        path.write_bytes(program([code])[0])
        first, brief, again, raw = run(exe, path, ["decompile 1000", "explain 1000", "decompile 1000",
                                                 "function-asm 1000"], note)
        assert first==again and text(raw).count("ret")==1, raw
        return text(brief)

    # A single post-dominating return is shorter if both arm bodies fit
    # an if/else. The original write is visible in either layout.
    untyped = views()
    assert "goto " not in untyped and "eax=42" in untyped and untyped.endswith("return r8d"), untyped
    signature = "1000 u8 post(Item* item, u32 n, u32 fallback)\n"
    typed = views(note=signature)
    assert typed.count("return u8(fallback)")==2 and "eax=42" in typed, typed
    for row, ip in ((2, 0x1019), (5, 0x101d)):
        page, raw = run(exe, path, [f"explain 1000 1 {row}", "asm @1 1"], signature)
        assert page["lines"][0]["rva"]==raw["lines"][0]["rva"]==ip, (page, raw)
        assert text(raw).startswith("jmp ") and text(raw).endswith("1007"), raw

    assert views("48 8d 04 11", note="1000 u64 post()\n").count("return rcx+rdx")==2
    assert views("48 8b 04 11").count("mem64[rcx+rdx]")==1
    marked = views(note="1019 ; original jump\n")
    assert marked.count("original jump")==1 and marked.count("goto L1007")==2, marked
    prefixed = views(prefix=b"\xf2")
    assert "bnd jmp" in prefixed and prefixed.count("return r8d")==1, prefixed


def check_switch_exits(exe, root):
    path = root/"choices.dll"

    def views(start="", end="c3", cases=(0x18, 0x20, 0x18, 0x30), default=0x30,
              first="b8 0b000000", work="", note="", callee=""):
        # Repeated selectors can enter the same arm. Its final JMP crosses
        # unreachable padding to the next decoded instruction at +0x40.
        code = bytearray(b"\xcc"*0x70)
        code[:0x0e] = bytes.fromhex("4c 8d 05 59 00 00 00 0f b6 02 83 f8 03 77")
        code[0x0e] = default-15
        code[0x0f:0x18] = bytes.fromhex("49 63 04 80 4c 01 c0 ff e0")
        for ip, action in ((0x18, first), (0x20, "b8 16000000"), (0x30, "b8 21000000")):
            arm = bytes.fromhex(action+" eb")
            code[ip:ip+len(arm)+1] = arm+bytes([0x40-ip-len(arm)-1])
        tail = bytes.fromhex(work+" "+end)
        code[0x40:0x40+len(tail)] = tail
        struct.pack_into("<4i", code, 0x60, *(ip-0x60 for ip in cases))
        if callee:
            # This case restores RBX and jumps to the next function.
            code[0x18:0x20] = bytes.fromhex("89 11 5b e9 5f000000")
        functions = [bytes.fromhex(start)+code]
        if callee:
            functions.append(bytes.fromhex(callee))
        path.write_bytes(program(functions)[0])
        full, brief, raw, again = run(exe, path, ["decompile 1000 64", "explain 1000 64",
                                                 "function-asm 1000 64", "decompile 1000 64"], note)
        assert full==again and "jmp rax" in text(raw) and text(raw).count("ret")==1, (full, raw)
        t = text(brief)
        entry = 0x1000+len(bytes.fromhex(start))
        assert "switch (" in t and f"default:+0x{entry+default:x}" in t, t
        for ip in set(cases+(default,)):
            assert f":+0x{entry+ip:x}" in t and t.count(f"L{entry+ip:x}:")==1, t
        return t

    for start, end in (("", "c3"), ("53", "5b c3"), ("53 48 83 ec 20", "48 83 c4 20 5b c3")):
        t = views(start, end)
        assert "push" not in t and "pop" not in t and "goto " not in t and t.count("ret")==3, t
        assert all(t.count("eax="+n)==1 for n in ("11", "22", "33")), t

    # The default and two selectors reach the assignment itself. It must
    # remain there, even when other arms can spell out the same short exit.
    direct = (0x18, 0x20, 0x40, 0x40)
    t = views(cases=direct, default=0x40, work="31 c0")
    assert "L1040: eax=0" in t and "return " not in t and "eax=11" in t and "eax=22" in t, t
    for start, end, address, op in (("53", "5b c3", 0x1041, "pop rbx"),
                                    ("53 48 83 ec 20", "48 83 c4 20 5b c3", 0x1045, "add rsp")):
        t = views(start, end, cases=direct, default=0x40)
        marker = f"L{address:x}: ret"
        assert marker in t and "pop" not in t, t
        row = next(i for i, line in enumerate(t.splitlines()) if marker in line)
        page, raw = run(exe, path, [f"explain 1000 1 {row}", "asm @1 1"])
        assert page["lines"][0]["rva"]==raw["lines"][0]["rva"]==address, (page, raw)
        assert text(raw).startswith(op), raw
    load = views(work="48 8b 00")
    assert load.count("rax=[rax]")==1 and "L1040:" in load, load
    fifth = views(first="48 8b 44 24 28")
    assert fifth.count("rax=[rsp+40]")==1 and "goto " not in fifth, fifth
    assert "goto L1040" in views(first="48 8b 44 24 20")
    marked = views(note="101d ; marked branch\n")
    assert marked.count("marked branch")==1 and "goto L1040" in marked, marked
    for callee, saved in (("03 c1 c3", False), ("11 c1 c3", True)):
        tail = views("53", "5b c3", callee=callee)
        assert tail.count("jmp +0x1080")==1 and ("push rbx" in tail)==saved, tail
    for bad in (views("53", "5e c3"), views("53", "5b c3", first="48 8b 44 24 28"),
                views("53", "5b 83 c0 01 c3", cases=direct, default=0x40),
                views("53 48 83 ec 20 11 c9", "48 83 c4 20 5b c3"),  # ADC needs SUB flags
                views("53 48 83 ec 20", "48 83 c4 20 5b c3", cases=(0x18, 0x20, 0x44, 0x44), default=0x40)):
        assert "push rbx" in bad and "pop" in bad, bad


def check_vector_temporaries(exe, root):
    path = root/"buffers.dll"
    clear = "66 0f ef c0 "
    write = "0f 11 01 "
    code = (
        clear+write,
        "0f 10 02 89 51 18 "+write,
        clear+write+"0f 11 41 10 ",
        clear,                              # could itself be a result
        clear+"f2 0f 11 01 ",               # a scalar store only
        clear+"85 d2 74 03 "+write,         # store not on every path
        clear+write+"f2 0f 58 c1 ",         # independent floating arithmetic
        clear+"66 0f 38 10 ca "+write,      # PBLENDVB reads XMM0
        clear+"0f 11 09 ",                  # store of XMM1
        "f2 0f 10 02 "+write,               # scalar load
        clear+write+"66 0f ef c0 ",         # second definition not stored
    )
    data, sites=program([bytes.fromhex(s+"8b 41 20 c3") for s in code])
    path.write_bytes(data)
    answers=run(exe,path,[f"decompile {ip:x} 36" for ip in sites])
    for r in answers[:3]:
        assert "EAX result?" in r["scope"] and "return " in text(r), r
        assert "mem128[rcx] = xmm0;" in text(r), r
    for r in answers[3:]:
        assert "result?" not in r["scope"] and "return " not in text(r), r
    declared,=run(exe,path,["decompile 1000"],"1000 void clear(u64 p)\n")
    assert "result?" not in declared["scope"] and "return " not in text(declared), declared


def check_common_exits(exe, root):
    path = root/"selection.dll"
    store = "89 11 "
    alternatives = "85 d2 74 05 8b 41 04 eb 03 "
    rows = (
        store+alternatives+"8b 41 08 c3",
        "53 48 83 ec 20 "+store+alternatives+"8b 41 08 48 83 c4 20 5b c3",
        store+"85 d2 74 06 48 8b 41 08 eb 02 31 c0 c3",
        store+"85 d2 0f 95 c0 c3",
        store+"85 d2 74 07 85 c9 0f 95 c0 eb 02 31 c0 c3",
        store+alternatives+"8b 59 08 c3",           # no EAX on one arm
        store+alternatives+"48 89 c8 c3",           # incompatible widths
        store+"85 d2 74 08 48 89 ca 8b 41 04 eb 03 8b 41 08 c3",  # possible pair
        store+"89 c8 85 d2 0f 95 c0 c3",            # precomputed high bits
        store+"85 d2 74 07 85 c9 0f 95 c0 eb 02 b0 03 c3",
        store+"85 d2 74 05 8b 41 04 eb 03 8b 41 08 58 c3",  # restored RAX
        store+"85 d2 74 07 8b 41 04 eb 05 eb 03 8b 41 08 75 f9 c3",
    )
    data, sites = program([bytes.fromhex(s) for s in rows])
    path.write_bytes(data)
    answers = run(exe, path, [f"decompile {ip:x} 40" for ip in sites])
    for answer, reg in zip(answers, ("eax", "eax", "rax")):
        assert reg.upper()+" result?" in answer["scope"] and "return "+reg+";" in text(answer), answer
    for answer in answers[3:5]:
        assert "AL result?" in answer["scope"] and "return " in text(answer), answer
    for answer in answers[5:]:
        assert "result?" not in answer["scope"] and "return " not in text(answer), answer
    skip, = run(exe, path, ["decompile 1000"], "1000 void store(u64 p, u32 count)\n")
    assert "return " not in text(skip) and "result?" not in skip["scope"], skip
    kept, = run(exe, path, ["decompile 1000"], "1009 ; share cleanup\n")
    assert "result?" not in kept["scope"] and text(kept).count("// share cleanup")==1, kept


def check_guarded_results(exe, root):
    path = root/"guarded.dll"
    store = "89 11 "
    rows = (
        "31 c0 85 d2 74 03 8b 41 04",            # zero or one load
        "b8 07000000 85 d2 74 03 8b 41 04",     # literal default
        "85 d2 74 05 8b 41 04 eb 03 8b 41 08",  # two lazy loads
        "31 c0 85 d2 74 04 48 8b 41 08",         # zero-extended default
        "8b 41 08 85 d2 74 03 8b 41 04",        # unconditional read
        "31 c0 85 c0 74 03 8b 41 04",            # reads the default
        "31 c0 85 d2 74 03 8b 40 04",            # default as load base
        "31 c0 85 d2 74 03 8a 41 04",            # partial overwrite
        "85 d2 74 03 8b 41 04",                  # no prior value
        "89 ca 31 c0 85 c9 74 03 8b 41 04",      # possible RDX:RAX
        "31 c0 85 d2 74 03 89 41 04",            # store on one arm
    )
    data, sites = program([bytes.fromhex(store+s+" c3") for s in rows])
    path.write_bytes(data)
    answers = run(exe, path, [f"explain {ip:x} 32" for ip in sites])
    for r, other in zip(answers, ("0", "7", "mem32[rcx+8]")):
        assert "EAX result?" in r["scope"], r
        assert "return (edx ? mem32[rcx+4] : "+other+")" in text(r), r
    assert "RAX result?" in answers[3]["scope"] and "return rax" in text(answers[3]), answers[3]
    for r in answers[4:9]+answers[10:]:
        assert " ? " not in text(r), r
    assert "edx=ecx" in text(answers[9]) and "return " not in text(answers[9]), answers[9]
    for i in (5, 7, 8, 9, 10):
        assert "result?" not in answers[i]["scope"], answers[i]
    for ip, r in zip(sites[:3], answers):
        a, b, full, raw, again = run(exe, path, [
            f"explain {ip:x} 1", f"explain {ip:x} 1 1", f"decompile {ip:x}",
            f"function-asm {ip:x}", f"explain {ip:x} 32"])
        assert text(a)+"\n"+text(b) == text(r) and again == r, (a, b, r)
        assert "return eax;" in text(full) and "ret" in text(raw), (full, raw)
    kept, = run(exe, path, ["explain 1000"], "1004 ; compare units\n")
    assert "compare units" in text(kept) and " ? " not in text(kept), kept


def check_computed_results(exe, root):
    path = root/"grouped.dll"
    rows = (
        "48 8b 01 8b 40 08",             # both loads have their own width
        "8b 41 04 83 c0 03",             # full write followed by arithmetic
        "89 d0 85 d2 41 0f 45 c0",       # register default then conditional copy
        "83 c0 02 83 e0 01",             # no full write
        "85 d2 41 0f 45 c0",             # only a conditional write
        "48 8b 01 8b 40 08 89 41 0c",    # final store
        "48 8b 01 66 8b 40 08",          # incomplete high bits
        "8b 41 04 85 d2 74 03 83 c0 03", # update can be bypassed
    )
    data, sites = program([bytes.fromhex("89 11 "+s+" c3") for s in rows])
    path.write_bytes(data)
    answers = run(exe, path, [f"decompile {ip:x}" for ip in sites])
    for r, expr in zip(answers, ("mem32[mem64[rcx]+8]", "u32(mem32[rcx+4] + 3)", "(edx != 0 ? r8d : edx)")):
        assert "EAX result?" in r["scope"] and "return "+expr+";" in text(r), r
    for r in answers[3:]:
        assert "result?" not in r["scope"] and "return " not in text(r), r
    short, raw = run(exe, path, ["explain entry 1 1", "asm @1 2"])
    assert text(short) == "return mem32[mem64[rcx]+8]" and raw["lines"][0]["rva"] == 0x1002
    for note in ("1000 void work(u64 p, u32 units)\n", "1005 ; final load\n"):
        kept, = run(exe, path, ["decompile entry"], note)
        assert "return " not in text(kept), kept


def check_live_copies(exe, root):
    path = root/"copy.dll"
    rows = (
        "48 8b 42 08 48 89 01 48 89 41 08",
        "0f b6 42 04 89 41 10 89 41 14",
        "48 8b 42 08 49 89 c0 48 89 41 08",
        "48 8b 42 08 48 89 00 48 89 41 08",        # address consumes RAX
        "48 8b 42 08 48 89 04 41 48 89 41 08",     # scaled index
        "48 8b 42 08 89 01 48 89 41 08",           # narrow second read
        "85 d2 74 04 48 8b 42 08 48 89 01 48 89 41 08",  # alternate entry
    )
    data, sites = program([bytes.fromhex(s+" c3") for s in rows])
    path.write_bytes(data)
    answers = run(exe, path, [f"explain {ip:x}" for ip in sites])
    for r, expected in zip(answers, ("[rcx]=rax=[rdx+8]", "[rcx+16]=eax=u8([rdx+4])", "r8=rax=[rdx+8]")):
        assert text(r).splitlines()[0] == expected, r
    for r in answers[3:]:
        assert "=rax=" not in text(r) and "=eax=" not in text(r), r
    full, page, raw, again = run(exe, path, ["decompile entry", "explain entry 1", "asm @1 2", "decompile entry"])
    assert full == again and "rax = mem64[rdx+8];" in text(full), full
    assert text(page) == "[rcx]=rax=[rdx+8]" and len(raw["lines"]) == 2, (page, raw)
    noted, = run(exe, path, ["explain entry"], "1004 ; copy result\n")
    assert "=rax=" not in text(noted) and "copy result" in text(noted), noted


def check_literal_returns(exe, root):
    path = root/"literal.dll"
    # The same result in either arm, with a visible store before the split.
    start = "89 0a 85 c9 "
    other = "48 89 d0 c3"
    values = ["45 31 c0", "41 b8 07 00 00 00", "41 b8 ff ff ff ff",
              "66 41 b8 07 00", "45 31 c9"]
    rows = [start+"74 04 "+other+" "+write+" 4c 89 c0 c3" for write in values]
    rows += [start+"75 0a "+values[1]+" 4c 89 c0 c3 "+other,  # other order
             start+"74 03 45 31 c0 4c 89 c0 c3",             # edge to the copy
             start+"74 04 "+other+" 31 db 48 89 d8 c3"]       # callee-saved
    data, sites = program([bytes.fromhex(code) for code in rows])
    path.write_bytes(data)
    answers = run(exe, path, [f"explain {ip:x}" for ip in sites])
    bodies = [text(reply) for reply in answers]
    for i, value in enumerate(("0", "7")):
        assert bodies[i] == "[rdx]=ecx\nif (ecx) return rdx\nreturn "+value, bodies[i]
    assert bodies[5] == "[rdx]=ecx\nif (!ecx) return 7\nreturn rdx", bodies[5]
    for i, expected in ((2, "r8d=-1"), (3, "r8w=7"), (4, "r9d=0"), (6, "if (ecx) r8d=0")):
        assert expected in bodies[i] and bodies[i].endswith("return r8"), bodies[i]
    assert bodies[7].endswith("ebx=0\nreturn rbx"), bodies[7]
    site = sites[1]
    full, page, raw, again = run(exe, path, [
        f"decompile {site:x}", f"explain {site:x} 1 2", "asm @1 3", f"decompile {site:x}"])
    assert full == again and "r8d = 7;" in text(full) and "return r8;" in text(full), full
    assert text(page) == "return 7" and [r["rva"] for r in raw["lines"]] == [
        site+10, site+16, site+19], (page, raw)
    noted, = run(exe, path, [f"explain {site:x}"], f"{site+16:x} ; copy result\n")
    assert "r8d=7" in text(noted) and "return r8 // copy result" in text(noted), noted



def check_guarded_bit_index(exe, root):
    import json
    import subprocess

    from test_native_large_fields import elf

    path = root / "guarded-bit-index.elf"
    cases = (
        # A physical TEST/self can survive independent register writes
        # before the branch and on its nonzero arm.
        ("89 f8 85 ff 8d 4e 07 74 08 89 f1 0f bd c7 83 c0 01 c3", True, False),
        ("8b 0f 31 c0 85 c9 74 06 0f bd c1 83 c0 01 c3", True, True),
        ("0f bd c7 83 c0 01 c3", False, False),
        ("89 f8 85 f6 74 06 0f bd c7 83 c0 01 c3", False, False),
        ("89 f8 48 85 ff 74 06 0f bd c7 83 c0 01 c3", False, False),
        ("89 f8 85 ff 74 09 40 b7 00 0f bd c7 83 c0 01 c3", False, False),
        ("31 c0 85 f6 74 04 85 ff 74 06 0f bd c7 83 c0 01 c3", False, False),
        ("31 c0 f7 07 ff ff ff ff 74 06 0f bd 07 83 c0 01 c3", False, False),
        ("89 f8 85 ff 74 06 0f bd c7 0f 95 c0 c3", False, False),
    )
    for code, positive, one_read in cases:
        path.write_bytes(elf(bytes.fromhex(code)))
        for mode in ("--session", "--session-compact"):
            data = subprocess.check_output([exe, path, mode, "--gpu=off"],
                input=b"explain 3000\nfunction-asm 3000 64\nexplain 3000\n", timeout=20)
            cold, raw, warm = map(json.loads, data.splitlines())
            assert cold == warm and not cold["limited"], (code, mode, cold)
            assert any(row["text"].startswith("bsr ") for row in raw["lines"]), raw
            ordinary = "\n".join(row["text"] for row in cold["lines"])
            if positive:
                assert "msb_index32(" in ordinary and "return" in ordinary and "bsr " not in ordinary, cold
                if one_read:
                    assert ordinary.count("mem32[") == 1, cold
            else:
                assert "msb_index" not in ordinary and "bsr " in ordinary, cold


def check_local_high_quotient(exe, root):
    """An ordinary sizing expression can retain the high word without its dead low product."""
    import json
    import subprocess

    from test_native_large_fields import elf

    def guarded(arm):
        # The bypass still returns input+5 under the original unsigned bound.
        head = bytes.fromhex("48 8d 96 87 13 00 00 b8 05 00 00 00 48 81 fa 87 13 00 00 76")
        return head + bytes([len(arm)]) + arm + bytes.fromhex("48 01 f0 c3")

    seed = "48 b8 4b 59 86 38 d6 c5 6d 34 "
    mul = "48 f7 e2 "
    shr = "48 c1 ea 0a "
    kill = "48 8d 04 92 "
    cases = (
        (seed + mul + shr + kill, "rdx=u64(rdx)/0x1388"),
        # Another physical dividend, single- and multi-byte NOPs, two shifts.
        ("49 89 d2 " + seed + "90 49 f7 e2 48 c1 ea 04 0f 1f 00 48 c1 ea 06 " + kill,
         "rdx=u64(r10)/0x1388"),
        # EAX is an independent full-register replacement despite its dword width.
        (seed + mul + shr + "b8 2a 00 00 00 48 01 d0 ", "rdx=u64(rdx)/0x1388"),
        # Low product read, including use by the alleged overwrite's address.
        (seed + mul + shr + "49 89 c0 " + kill + "4c 01 c0 ", None),
        (seed + mul + shr + "48 8d 04 90 ", None),
        # A different reciprocal, exact multiplier/shift, same proof.
        ("48 b8 cd cc cc cc cc cc cc cc " + mul + "48 c1 ea 03 " + kill, "rdx=u64(rdx)/10"),
        # A memory load cannot be treated as a no-fault replacement.
        (seed + mul + shr + "48 8b 07 ", None),
        (seed + mul + shr + "66 b8 2a 00 ", None),
        # A later carry consumer stays physical.
        (seed + mul + shr + kill + "48 83 d0 00 ", None),
        # Test the original overflow flag before the high-word shift.
        (seed + mul + "0f 90 c1 " + shr + kill + "0f b6 c9 48 01 c8 ", None),
        (seed + mul + "c1 ea 0a " + kill, None),  # a dword shift clears high RDX
        (seed + mul + "48 c1 ea 40 " + kill, None),  # no shift after masking
        ("48 b8 f0 de bc 9a 78 56 34 12 " + mul + shr + kill, None), # no full-domain quotient
        (seed + "48 f7 ea " + shr + kill, None),  # signed product
        # Alternate path enters the shift without executing the multiply.
        ("85 ff 74 0d " + seed + mul + shr + kill, None),
    )
    path = root / "compression-bound.elf"
    for arm, wanted in cases:
        path.write_bytes(elf(guarded(bytes.fromhex(arm))))
        for mode in ("--session", "--session-compact"):
            data = subprocess.check_output([exe, path, mode, "--gpu=off"],
                input=b"explain 3000\nfunction-asm 3000 64\ndecompile 3000 64\nexplain 3000\n", timeout=20)
            cold, raw, full, warm = map(json.loads, data.splitlines())
            lines = [row["text"] for row in raw["lines"]]
            assert any(s.startswith(("mul ", "imul ")) for s in lines), (arm, raw)
            assert any(s.startswith("shr ") for s in lines), (arm, raw)
            assert "ret" in lines[-1], (arm, raw)
            # Compact scope IDs are newly or repeatedly emitted as appropriate.
            assert {k: v for k, v in cold.items() if k != "scope"} == {
                k: v for k, v in warm.items() if k not in ("scope", "scope_ref")}, (arm, mode, cold, warm)
            assert cold["scope"] == warm.get("scope", cold["scope"]), (arm, mode, cold, warm)
            brief = "\n".join(row["text"] for row in cold["lines"])
            detailed = "\n".join(row["text"] for row in full["lines"])
            assert "rdx = u64(" not in detailed and "/0x1388" not in detailed, (arm, mode, full)
            if wanted:
                assert wanted in brief and brief.count("rdx=u64(")==1 and not cold["limited"], (arm, mode, cold)
                assert "u64(rdx)>0x1387" in brief.replace(" ", "") and "rax+=rsi" in brief, (arm, mode, cold)
                assert "umulwide" not in brief and "346dc5d63886594b" not in brief, (arm, mode, cold)
            else:
                assert "rdx=u64(" not in brief, (arm, mode, cold)


def check_wrapped_magnitude(exe, root):
    import json
    import subprocess

    from test_native_large_fields import elf

    cases=[
        ("32", "89 f8 f7 d8 0f 48 c7 c3"),
        ("64", "48 89 f8 48 f7 d8 48 0f 48 c7 c3"),
        ("32", "89 f8 89 f9 f7 d9 0f 49 c1 c3"), # safe opposite CMOVNS
        ("32", "89 fe 89 f8 f7 d8 90 0f 48 c6 c3"), # equal old version through another register
        ("32", "31 c0 29 f8 0f 48 c7 c3"), # exact SUB(0,x)
        ("", "89 f8 81 e7 ff ff ff ff f7 d8 0f 48 c7 c3"), # same bits/register spelling, new writer
        ("", "89 f8 ff c7 f7 d8 0f 48 c7 c3"), # changed source
        ("", "89 f8 f7 d8 85 f6 0f 48 c7 c3"), # TEST clobbers SF proof
        ("", "89 f8 f7 d8 b0 00 0f 48 c7 c3"), # partial AL after NEG
        ("", "89 f8 f7 d8 48 0f 48 c7 c3"), # dword SF, qword select
        ("", "89 f8 f7 d8 0f 49 c7 c3"), # wrong sense for these arms
        ("", "8b 07 f7 d8 0f 48 07 c3"), # the second read is an eager CMOV input
        ("", "8b 07 8b 0f f7 d8 0f 48 c1 c3"), # same address, separate original read
        ("", "89 f8 83 e8 01 0f 48 c7 c3"), # x-1, not 0-x
        ("", "89 f8 85 f6 74 02 f7 d8 0f 48 c7 c3"), # selected sign at a join
    ]
    # This real dependency on the original NEG SF must not become a test
    # of the selected magnitude in the following SETS.
    flag_case = "89 f8 f7 d8 0f 48 c7 0f 98 c1 0f b6 c9 01 c8 c3"
    cases.append(("sf", flag_case))
    path = root / "wrapped-magnitude.elf"
    for i, (wanted, body) in enumerate(cases):
        path.write_bytes(elf(bytes.fromhex(body)))
        for mode in ("--session", "--session-compact"):
            data = subprocess.check_output([exe,path,mode,"--gpu=off"],
                input=b"explain 3000\nfunction-asm 3000 20\ndecompile 3000 20\nexplain 3000\n", timeout=20)
            brief, raw, detailed, again = map(json.loads,data.splitlines())
            assert brief["lines"]==again["lines"] and brief["limited"]==again["limited"], (body, mode, brief, again)
            assert any(r["text"].startswith(("cmovs ", "cmovns ")) for r in raw["lines"]), raw
            if i in (11,12):
                assert sum("[rdi]" in r["text"] for r in raw["lines"])==2, raw
            if wanted=="sf":
                assert dict(rva=0x3007,text="sets cl") in raw["lines"], raw
                expr="u32(abs_wrap32(arg1) + (i32(u32(-u32(arg1))) < 0))"
            elif wanted:
                expr="abs_wrap"+wanted+"(arg1)"
            else:
                assert "abs_wrap" not in text(brief) and "abs_wrap" not in text(detailed), (body,mode,brief,detailed)
                continue
            assert not brief["limited"] and text(brief)=="return "+expr, (body,mode,brief)
            assert detailed["lines"]==[dict(rva=0x3000,text="fn_3000 {\n  return "+expr+";\n}")], (body,mode,detailed)


def check_float_boolean_select(exe, root):
    import json
    import subprocess
    from test_native_large_fields import elf

    # Two physical f64 reads, original UCOMISD flags, full EAX seed, and
    # a same-generation SETcc + CMOV. Invalid shapes remain uncombined.
    lead = "f3 0f 1e fa f2 0f 10 07 "
    cmp = "66 0f 2e 06 "
    end = "0f 45 c2 c3"
    vectors = {
        "ordered": lead+"31 c0 "+cmp+"ba 00 00 00 00 0f 9b c0 "+end,
        "unordered_or_unequal": lead+"31 c0 "+cmp+"ba 01 00 00 00 0f 9a c0 "+end,
        "partial_upper_eax": lead+"66 b8 00 00 "+cmp+"ba 00 00 00 00 0f 9b c0 "+end,
        "clobber_between": lead+"31 c0 "+cmp+"ba 00 00 00 00 0f 9b c0 85 c9 "+end,
        "clobber_before_set": lead+"31 c0 "+cmp+"ba 00 00 00 00 85 c9 0f 9b c0 "+end,
        "seed_overwritten": lead+"31 c0 "+cmp+"ba 00 00 00 00 b2 01 0f 9b c0 "+end,
        "memory_select": lead+"31 c0 "+cmp+"0f 9b c0 0f 45 02 c3",
        "alternate_entry": lead+"31 c0 "+cmp+"ba 00 00 00 00 75 03 0f 9b c0 "+end,
    }
    ordinary = {
        "ordered": "endbr64\nxmm0={f64[rdi]}\neax=0\nucomisd xmm0, [rsi]\nedx=0\neax=(ZF && !PF)\nret",
        "unordered_or_unequal": "endbr64\nxmm0={f64[rdi]}\neax=0\nucomisd xmm0, [rsi]\nedx=1\neax=(!ZF || PF)\nret",
        "partial_upper_eax": "endbr64\nxmm0={f64[rdi]}\nax=0\nucomisd xmm0, [rsi]\nedx=0\nsetnp al\ncmovnz eax, edx\nret",
        "clobber_between": "endbr64\nxmm0={f64[rdi]}\neax=0\nedx=0\nal=(!isunordered(xmm0.f64, f64[rsi]))\neax=(ecx ? edx : eax)\nret",
        "clobber_before_set": "endbr64\nxmm0={f64[rdi]}\neax=0\nucomisd xmm0, [rsi]\nedx=0\ntest ecx, ecx\nsetnp al\ncmovnz eax, edx\nret",
        "seed_overwritten": "endbr64\nxmm0={f64[rdi]}\neax=0\nucomisd xmm0, [rsi]\nedx=0\ndl=1\nsetnp al\ncmovnz eax, edx\nret",
        "memory_select": "endbr64\nxmm0={f64[rdi]}\neax=0\nucomisd xmm0, [rsi]\nsetnp al\ncmovnz eax, [rdx]\nret",
        "alternate_entry": "endbr64\nxmm0={f64[rdi]}\neax=0\nucomisd xmm0, [rsi]\nedx=0\nif (ZF) setnp al\ncmovnz eax, edx\nret",
    }
    raw_evidence = {
        "ordered": ((0x3004, "movsd xmm0, qword ptr [rdi]"), (0x300a, "ucomisd xmm0, [rsi]"), (0x3013, "setnp al"), (0x3016, "cmovnz eax, edx"),),
        "unordered_or_unequal": ((0x3004, "movsd xmm0, qword ptr [rdi]"), (0x300a, "ucomisd xmm0, [rsi]"), (0x3013, "setp al"), (0x3016, "cmovnz eax, edx"),),
        "partial_upper_eax": ((0x3004, "movsd xmm0, qword ptr [rdi]"), (0x3008, "mov ax, 0x00"), (0x300c, "ucomisd xmm0, [rsi]"), (0x3015, "setnp al"), (0x3018, "cmovnz eax, edx"),),
        "clobber_between": ((0x3004, "movsd xmm0, qword ptr [rdi]"), (0x300a, "ucomisd xmm0, [rsi]"), (0x3013, "setnp al"), (0x3016, "test ecx, ecx"), (0x3018, "cmovnz eax, edx"),),
        "clobber_before_set": ((0x3004, "movsd xmm0, qword ptr [rdi]"), (0x300a, "ucomisd xmm0, [rsi]"), (0x3013, "test ecx, ecx"), (0x3015, "setnp al"), (0x3018, "cmovnz eax, edx"),),
        "seed_overwritten": ((0x3004, "movsd xmm0, qword ptr [rdi]"), (0x300a, "ucomisd xmm0, [rsi]"), (0x3013, "mov dl, 0x01"), (0x3015, "setnp al"), (0x3018, "cmovnz eax, edx"),),
        "memory_select": ((0x3004, "movsd xmm0, qword ptr [rdi]"), (0x300a, "ucomisd xmm0, [rsi]"), (0x300e, "setnp al"), (0x3011, "cmovnz eax, [rdx]"),),
        "alternate_entry": ((0x3004, "movsd xmm0, qword ptr [rdi]"), (0x300a, "ucomisd xmm0, [rsi]"), (0x3013, "jnz +0x3018"), (0x3015, "setnp al"), (0x3018, "cmovnz eax, edx"),),
    }

    path = root / "fp-boolean.elf"
    for name, body in vectors.items():
        path.write_bytes(elf(bytes.fromhex(body)))
        for mode in ("--session", "--session-compact"):
            data = subprocess.check_output([exe, path, mode, "--gpu=off"],
                input=b"explain 3000\nfunction-asm 3000 32\ndecompile 3000\n", timeout=20)
            brief, raw, detailed = map(json.loads, data.splitlines())
            assert text(brief) == ordinary[name], (name, mode, brief)
            assert all(dict(rva=ip,text=ins) in raw["lines"] for ip, ins in raw_evidence[name]), (name, raw)
            assert "eax=(ZF" not in text(detailed) and "eax=(!ZF" not in text(detailed), detailed


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(sys.argv[1]).resolve(), Path(tmp))
        check_restored_results(Path(sys.argv[1]).resolve(), Path(tmp))
        check_shared_values(Path(sys.argv[1]).resolve(), Path(tmp))
        check_untyped_cleanup(Path(sys.argv[1]).resolve(), Path(tmp))
        check_split_cleanup(Path(sys.argv[1]).resolve(), Path(tmp))
        check_shared_jumps(Path(sys.argv[1]).resolve(), Path(tmp))
        check_switch_exits(Path(sys.argv[1]).resolve(), Path(tmp))
        check_common_exits(Path(sys.argv[1]).resolve(), Path(tmp))
        check_guarded_results(Path(sys.argv[1]).resolve(), Path(tmp))
        check_computed_results(Path(sys.argv[1]).resolve(), Path(tmp))
        check_live_copies(Path(sys.argv[1]).resolve(), Path(tmp))
        check_literal_returns(Path(sys.argv[1]).resolve(), Path(tmp))
        check_vector_temporaries(Path(sys.argv[1]).resolve(), Path(tmp))
        check_guarded_bit_index(Path(sys.argv[1]).resolve(), Path(tmp))
        check_local_high_quotient(Path(sys.argv[1]).resolve(), Path(tmp))
        check_wrapped_magnitude(Path(sys.argv[1]).resolve(), Path(tmp))
        check_float_boolean_select(Path(sys.argv[1]).resolve(), Path(tmp))
    print("[PASS] typed terminal results and preserved return addresses")
