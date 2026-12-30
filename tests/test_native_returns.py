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
        brief, full = run(exe, path, ["explain 1000", "explain detail=full 1000"],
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
        return run(exe, path, commands or ["explain 1000 40", "explain detail=full 1000 40"],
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
        "explain 1000 1", "next", "asm @1 2", "asm func:1000 40",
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
            "explain 1000", "explain detail=full 1000", "explain 1000 1 1", "asm @1 3"])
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
    raw, = run(exe, path, ["explain detail=full 1000"])
    assert "EAX result?" in raw["scope"] and "return (edx != 0)" in text(raw), raw
    for tail in ("b8 00010000 85 d2 0f 95 c0", "31 c0 85 c0 0f 94 c0",
                 "85 d2 74 02 31 c0 85 d2 0f 95 c0", "31 c0 39 10 0f 95 c0"):
        typed = text(query(tail)[1])
        assert "return (" not in typed and "al = " in typed, typed
        untyped, = run(exe, path, ["explain detail=full 1000"])
        assert "return " not in text(untyped) and "result?" not in untyped["scope"], untyped
    # Truncation of a wider load must remain explicit and every alternate
    # entry into an exit must also supply the entire return register.
    for tail in ("8a 41 08", "66 8b 41 08", "85 d2 74 05 b8 01000000",
                 "85 d2 74 06 b8 01000000 c3 b0 01",
                 "48 89 ca b8 07000000",        # possible RDX:RAX pair
                 "0f 28 c1 b8 07000000"):       # independent XMM0 result
        query(tail)
        untyped, = run(exe, path, ["explain detail=full 1000"])
        assert "return " not in text(untyped), untyped

    # The return-site annotation must not migrate to the earlier load.
    for note in ("1006 ; finish line\n", "1006 done\n"):
        compact, full = query("8b 41 08", note=note,
                              commands=["explain 1000 1 2", "explain detail=full 1000 1 2"])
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
        full = text(run(exe, path, ["explain detail=full 1000"])[0])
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
    cases = run(exe,path,[f"explain detail=full {p:x} 32" for p in ips])
    for i in (0,1,8,10):
        reg = "rax" if i==1 else "eax"
        assert (reg.upper()+" result?") in cases[i]["scope"], cases[i]
        assert text(cases[i]).count("return "+reg+";") == (2 if i==8 else 1), cases[i]
    for i in (2,3,4,5,6,7,9):
        assert "result?" not in cases[i]["scope"] and "return " not in text(cases[i]), cases[i]
    compact, full, raw = run(exe,path,["explain 1000 32","explain detail=full 1000 32","asm func:1000 32"])
    assert "return mem32[rcx+8]" in text(compact) and "pop " not in text(compact), compact
    assert full == cases[0] and "pop rsi" in text(raw) and "pop rbx" in text(raw), (full,raw)
    declared, = run(exe,path,["explain 1000 32"],"1000 void post(u64 ptr, u32 amount)\n")
    assert "return " not in text(declared) and "result?" not in declared["scope"], declared
    marked, = run(exe,path,["explain detail=full 1000 32"],"100f ; restore\n")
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
        full, short, raw, again = run(exe, path, ["explain detail=full 1000 64", "explain 1000 64",
                                                "asm func:1000 64", "explain detail=full 1000 64"], signature+note)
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
        first, brief, raw, again = run(exe, path, ["explain detail=full 1000 64", "explain 1000 64",
                                                 "asm func:1000 64", "explain detail=full 1000 64"], note)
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
    before, brief, after = run(exe, path, ["explain detail=full 1000 64", "explain 1000 64", "explain detail=full 1000 64"])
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
        full, brief, raw, again = run(exe, path, ["explain detail=full 1000 48", "explain 1000 48",
                                                 "asm func:1000 48", "explain detail=full 1000 48"], note)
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
    first, brief, again, page, raw = run(exe, path, ["explain detail=full 1000", "explain 1000", "explain detail=full 1000",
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
        first, brief, again, raw = run(exe, path, ["explain detail=full 1000", "explain 1000", "explain detail=full 1000",
                                                 "asm func:1000"], note)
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
        full, brief, raw, again = run(exe, path, ["explain detail=full 1000 64", "explain 1000 64",
                                                 "asm func:1000 64", "explain detail=full 1000 64"], note)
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
    answers=run(exe,path,[f"explain detail=full {ip:x} 36" for ip in sites])
    for r in answers[:3]:
        assert "EAX result?" in r["scope"] and "return " in text(r), r
        assert "mem128[rcx] = xmm0;" in text(r), r
    for r in answers[3:]:
        assert "result?" not in r["scope"] and "return " not in text(r), r
    declared,=run(exe,path,["explain detail=full 1000"],"1000 void clear(u64 p)\n")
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
    answers = run(exe, path, [f"explain detail=full {ip:x} 40" for ip in sites])
    for answer, reg in zip(answers, ("eax", "eax", "rax")):
        assert reg.upper()+" result?" in answer["scope"] and "return "+reg+";" in text(answer), answer
    for answer in answers[3:5]:
        assert "AL result?" in answer["scope"] and "return " in text(answer), answer
    for answer in answers[5:]:
        assert "result?" not in answer["scope"] and "return " not in text(answer), answer
    skip, = run(exe, path, ["explain detail=full 1000"], "1000 void store(u64 p, u32 count)\n")
    assert "return " not in text(skip) and "result?" not in skip["scope"], skip
    kept, = run(exe, path, ["explain detail=full 1000"], "1009 ; share cleanup\n")
    assert "result?" not in kept["scope"] and text(kept).count("// share cleanup")==1, kept


def check_return_sources(exe, root):
    path = root/"joined-results.dll"
    # The comparison has two predecessors. A reaching high byte on
    # either arm vetoes an isolated AL result, including an implicit write.
    def arms(left, right, tail):
        a, b = bytes.fromhex(left), bytes.fromhex(right)
        return (bytes.fromhex("89 11 85 d2 74") + bytes([len(a)+2]) + a +
                bytes([0xeb, len(b)]) + b + bytes.fromhex(tail))

    setcc = "85 c9 0f 95 c0 c3"
    cases = [arms("ff c1", x, setcc) for x in ("41 ff c0", "b4 07", "41 f7 e0", "0f c1 c8")]
    cases += [arms("b4 03", "41 ff c0", setcc)]
    data, sites = program(cases)
    path.write_bytes(data)
    queries = [f"explain detail=full {ip:x} 48" for ip in sites]
    answers = run(exe, path, queries + queries[::-1])
    assert answers[:len(sites)] == answers[:len(sites)-1:-1], answers
    for i, answer in enumerate(answers[:len(sites)]):
        assert ("AL result?" in answer["scope"]) == (i == 0), answer

    # A declaration gives a width. Its value is still needed on every
    # path. A low-byte write alone is insufficient for a dword result.
    cases = [arms("b8 03000000", x, "c3") for x in ("31 c0", "ff c1", "b0 01")]
    data, sites = program(cases)
    path.write_bytes(data)
    notes = "".join(f"{ip:x} u32 choose{i}(u64 p, u32 k)\n" for i, ip in enumerate(sites))
    answers = run(exe, path, [f"explain detail=full {ip:x} 48" for ip in sites], notes)
    for i, answer in enumerate(answers):
        assert ("return " in text(answer)) == (i == 0), answer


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
            f"explain {ip:x} 1", f"explain {ip:x} 1 1", f"explain detail=full {ip:x}",
            f"asm func:{ip:x}", f"explain {ip:x} 32"])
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
    answers = run(exe, path, [f"explain detail=full {ip:x}" for ip in sites])
    for r, expr in zip(answers, ("mem32[mem64[rcx]+8]", "u32(mem32[rcx+4] + 3)", "(edx != 0 ? r8d : edx)")):
        assert "EAX result?" in r["scope"] and "return "+expr+";" in text(r), r
    for r in answers[3:]:
        assert "result?" not in r["scope"] and "return " not in text(r), r
    short, raw = run(exe, path, ["explain entry 1 1", "asm @1 2"])
    assert text(short) == "return mem32[mem64[rcx]+8]" and raw["lines"][0]["rva"] == 0x1002
    for note in ("1000 void work(u64 p, u32 units)\n", "1005 ; final load\n"):
        kept, = run(exe, path, ["explain detail=full entry"], note)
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
    full, page, raw, again = run(exe, path, ["explain detail=full entry", "explain entry 1", "asm @1 2", "explain detail=full entry"])
    assert full == again and "rax = mem64[rdx+8];" in text(full), full
    assert text(page) == "[rcx]=rax=[rdx+8]" and len(raw["lines"]) == 2, (page, raw)
    noted, = run(exe, path, ["explain entry"], "1004 ; copy result\n")
    assert "=rax=" not in text(noted) and "copy result" in text(noted), noted


def check_partial_zero_masks(exe, root):
    path = root/"partial-zero.dll"
    # Retain the true high bits of the argument. Different narrow writes
    # supply the low word/byte; one instruction does not write flags.
    words = [
        "c3",                              # PE entry is not an ordinary call
        "48 89 c8 66 31 c0 c3",            # XOR AX,AX, a partial flag writer
        "48 89 c8 b0 00 c3",               # MOV AL,0 preserves flags
        "48 89 c8 66 89 d0 c3",            # genuinely unknown new low word
        "48 89 c8 66 b8 34 12 c3",         # known but nonzero new low word
        "66 31 c0 c3",                     # no independently known upper bits
        "48 89 c8 66 31 c0 48 83 d2 00 48 89 d0 c3",  # ADC reads flags from XOR AX,AX
    ]
    data, sites = program([bytes.fromhex(code) for code in words])
    path.write_bytes(data)
    a, b, dynamic, nonzero, upper, flags = run(
        exe, path, [f"explain detail=full {ip:x}" for ip in sites[1:]])
    assert "return (arg1 & 0xffffffffffff0000);" in text(a), a
    assert "return (arg1 & 0xffffffffffffff00);" in text(b), b
    assert "return (arg1 & 0xffffffffffff0000 | u16(arg2));" in text(dynamic), dynamic
    assert "return (arg1 & 0xffffffffffff0000 | 0x1234);" in text(nonzero), nonzero
    high = text(upper)
    assert "return 0" not in high and ("xor ax, ax" in high or "ax = 0;" in high), upper
    assert "xor ax, ax" in text(flags) and "adc rdx," in text(flags), flags
    aw, ab = run(exe, path, [f"asm func:{ip:x}" for ip in sites[1:3]])
    assert aw["lines"][1]["rva"] == sites[1]+3 and "xor ax, ax" in text(aw), aw
    assert ab["lines"][1]["rva"] == sites[2]+3 and "mov al, 0" in text(ab), ab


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
        f"explain detail=full {site:x}", f"explain {site:x} 1 2", "asm @1 3", f"explain detail=full {site:x}"])
    assert full == again and "r8d = 7;" in text(full) and "return r8;" in text(full), full
    assert text(page) == "return 7" and [r["rva"] for r in raw["lines"]] == [
        site+10, site+16, site+19], (page, raw)
    noted, = run(exe, path, [f"explain {site:x}"], f"{site+16:x} ; copy result\n")
    assert "r8d=7" in text(noted) and "return r8 // copy result" in text(noted), noted


def check_register_bit_updates(exe, root):
    path = root/"bit-updates.dll"
    # Exact Win64 function extents, no Project or debug info. The dummy
    # loader entry is separate from every leaf under test.
    cases = (
        "48 89 c8 48 0f ba e8 05 c3",           # Set bit 5, wide.
        "48 89 c8 48 83 c8 20 c3",              # Same result via OR.
        "49 89 ca 49 0f ba ea 45 4c 89 d0 c3", # Same value via R10 and modulo 64.
        "89 c8 0f ba f0 25 c3",                 # Clear bit 5 in EAX, modulo 32.
        "89 c8 83 e0 df c3",                    # Same result via AND.
        "48 89 c8 48 0f ba e8 05 0f 92 c1 0f b6 c1 c3",
        "48 89 c8 48 0f ba e8 05 eb 03 31 c0 c3 0f 92 c1 0f b6 c1 c3",
        "48 89 c8 48 0f ab d0 c3",              # Register-selected bit.
        "48 0f ba 29 05 48 8b 01 c3",           # Destination is memory.
        "48 89 c8 66 0f ba e8 05 c3",           # Partial destination.
    )
    data, (_, *sites) = program([b"\xc3", *(bytes.fromhex(case) for case in cases)])
    path.write_bytes(data)
    for i, site in enumerate(sites):
        # A three-instruction ordinary reply may legitimately prefer
        # assembly to its longer ABI-qualified expression. Verify the
        # value through the existing decompile mode, not a cost override.
        reply, raw = run(exe, path, [f"explain detail=full {site:x}", f"asm func:{site:x}"])
        body = text(reply)
        if i < 5:
            expected = "return u64(arg1 | 32);" if i < 3 else "return u32(arg1 & 0xffffffdf);"
            returns = [line.strip() for line in body.splitlines() if line.lstrip().startswith("return ")]
            assert returns == [expected] and not reply["limited"], (i, reply)
        elif i in (5, 6):
            # SETB observes the old bit in CF, including across JMP.
            assert "bts " in body and "setb " in body, (i, reply)
            read = site+(8 if i==5 else 13)
            assert next(row["text"] for row in raw["lines"] if row["rva"]==read).startswith("setb "), raw
        else:
            assert "bts " in body, (i, reply)
        if i not in (1, 4):
            edit_ip = site + (0 if i==8 else 2 if i==3 else 3)
            op = "btr " if i==3 else "bts "
            assert next(row["text"] for row in raw["lines"] if row["rva"]==edit_ip).startswith(op), raw


def check_secondary_xmm_write(exe, root):
    from test_native_elf import framed

    path = root/"secondary_xmm.elf"
    for instructions, lost in (
            ("f2 48 0f 2a c7 66 0f ef c9", True),
            ("f2 48 0f 2a c7 66 0f 28 c9", False),
            ("66 0f ef c9 f3 0f 10 ca f3 0f 10 c1", True)):
        code = bytes.fromhex("f3 0f 1e fa "+instructions+" c3")
        data = framed()
        struct.pack_into("<i", data, 0x334, len(code))
        data[0x230:0x230+len(code)] = code
        path.write_bytes(data)
        ordinary, full, raw = run(exe, path, ["explain 1030", "explain detail=full 1030", "asm func:1030"])
        assert not ordinary["limited"] and not full["limited"], (ordinary, full)
        if lost:
            for row in (ordinary, full):
                assert "XMM0.f" not in row["scope"] and "xmm1" in text(row).lower(), row
            assert any(x["text"].startswith("pxor xmm1") for x in raw["lines"]), raw
        else:
            assert "XMM0.f64" in full["scope"], full


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(sys.argv[1]).resolve(), Path(tmp))
        check_restored_results(Path(sys.argv[1]).resolve(), Path(tmp))
        check_shared_values(Path(sys.argv[1]).resolve(), Path(tmp))
        check_partial_zero_masks(Path(sys.argv[1]).resolve(), Path(tmp))
        check_untyped_cleanup(Path(sys.argv[1]).resolve(), Path(tmp))
        check_split_cleanup(Path(sys.argv[1]).resolve(), Path(tmp))
        check_shared_jumps(Path(sys.argv[1]).resolve(), Path(tmp))
        check_switch_exits(Path(sys.argv[1]).resolve(), Path(tmp))
        check_common_exits(Path(sys.argv[1]).resolve(), Path(tmp))
        check_return_sources(Path(sys.argv[1]).resolve(), Path(tmp))
        check_guarded_results(Path(sys.argv[1]).resolve(), Path(tmp))
        check_computed_results(Path(sys.argv[1]).resolve(), Path(tmp))
        check_live_copies(Path(sys.argv[1]).resolve(), Path(tmp))
        check_literal_returns(Path(sys.argv[1]).resolve(), Path(tmp))
        check_vector_temporaries(Path(sys.argv[1]).resolve(), Path(tmp))
        check_register_bit_updates(Path(sys.argv[1]).resolve(), Path(tmp))
        check_secondary_xmm_write(Path(sys.argv[1]).resolve(), Path(tmp))
    print("[PASS] typed terminal results and preserved return addresses")
