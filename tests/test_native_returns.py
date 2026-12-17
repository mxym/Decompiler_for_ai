"""Check value widths, joins and return-site evidence in functions with effects."""
from pathlib import Path
import struct
import sys
import tempfile

from test_native_callsite import run, text
from test_native_elf import framed
from test_native_query import program


def check_register_bit_carry(exe, root):
    # This treats only the two source registers at BT as values. It does
    # not assume the old ZF, read another word, or clear upper bytes of AL.
    codes = [
        "31 c0 48 0f a3 d1 0f 92 c0 c3",                # 64-bit register index
        "31 c0 0f a3 d1 0f 93 c0 c3",                   # 32-bit complement
        "31 c0 66 0f a3 d1 0f 92 c0 c3",                # 16-bit mask
        "31 c0 48 0f ba e1 7f 0f 92 c0 c3",             # immediate 127 -> bit 63
        "31 c0 41 89 d2 44 0f a3 d1 90 45 8d 52 01 0f 92 c0 c3", # old R10D before LEA
        "b8 3e 73 00 00 48 0f a3 d1 0f 92 c0 c3",       # AL isn't full RAX
        "31 c0 48 0f a3 11 0f 92 c0 c3",                # memory bit string
        "31 c0 85 c9 0f a3 d1 0f 96 c0 c3",             # SETBE also consumes ZF
    ]
    data, ips = program([b"\xc3"]+[bytes.fromhex(code) for code in codes])
    path = root/"register_bit_carry.dll"
    path.write_bytes(data)
    queries = [f"explain {ip:x}" for ip in ips[1:]]
    rows = run(exe,path,queries+[f"function-asm {ip:x} 40" for ip in ips[1:]]+
               [f"decompile {ip:x}" for ip in ips[1:]]+queries[:1])
    for i, (mask, relation) in enumerate(((63, "!="), (31, "=="), (15, "!="), (63, "!="), (31, "!="))):
        # Short cases can legitimately retain the lower-cost assembly view.
        # Require the recovered semantics in Decompile, and exercise an
        # actually selected ordinary formula with a longer body below.
        detail = rows[16+i]
        body=text(detail)
        assert "return " in body and "asm { bt " not in body and not detail["limited"], (i,detail)
        if i==4:
            assert text(rows[i]).startswith("return ") and body.split("return ", 1)[1].split(";", 1)[0]==text(rows[i])[7:], (i,rows[i],detail)
        else:
            assert "bt " in text(rows[i]) and not rows[i]["limited"], (i,rows[i])
        assert f">> {mask})" in body if i==3 else f" & {mask})" in body, (i,body)
        assert f"& 1) {relation} 0" in body and ("arg2" in body)==(i!=3), (i,body)
        if i==4:
            assert " + 1" not in body and "+" not in body, body
    for i in range(5,8):
        assert ">>" not in text(rows[i]) and "bt " in text(rows[i]), (i,rows[i])
        assert ">>" not in text(rows[16+i]) and "bt " in text(rows[16+i]), (i,rows[16+i])
    for i, row in enumerate(rows[8:16]):
        raw=[(line["rva"]-ips[i+1],line["text"].split()[0]) for line in row["lines"]]
        site=(5 if i in (4,5) else 4 if i==7 else 2)
        assert (site,"bt") in raw and raw[-1][1]=="ret" and not row["limited"], (i,row)
    assert rows[-1]==rows[0], rows[-1]


def check(exe, root):
    check_register_bit_carry(exe, root)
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


def check_secondary_float_result(exe, root):
    path = root/"coordinates.elf"
    # No symbols or declaration. The existing unwind fixture supplies the
    # exact extent; the bytes implement ordinary floating calculations.
    entry = "f3 0f 1e fa "
    convert = "f2 48 0f 2a c7 "
    zero = "66 0f ef c9 "
    copy = "66 0f 28 cb "

    def views(body):
        code = bytes.fromhex(entry+body+"c3")
        data = framed()
        struct.pack_into("<i", data, 0x334, len(code))
        data[0x230:0x230+len(code)] = code
        path.write_bytes(data)
        return run(exe, path, ["explain 1030", "decompile 1030", "function-asm 1030"])

    # An unaccounted final low-lane write is physical evidence, not
    # enough to declare a complex result or an ABI prototype.
    for body, opcode, at in (
            ("66 0f ef d2 "+zero+"f2 48 0f 2a d7 66 0f 28 c2 ", "pxor", 8),
            (convert+zero, "pxor", 9),
            (copy+convert, "movapd", 4),
            (zero+convert+"f2 0f 58 c1 "+copy, "movapd", 17),
            (zero+"f3 0f 10 c1 ", "pxor", 4),
            (zero+"f3 0f 10 ca f3 0f 10 c1 ", "pxor", 4)):
        brief, full, raw = views(body)
        for shown in (brief, full):
            assert not shown["limited"] and "XMM0.f" not in shown["scope"], shown
            assert "xmm1" in text(shown).lower() and "ret" in text(shown).lower(), shown
        sites = {row["rva"]: row["text"] for row in raw["lines"]}
        assert sites[0x1030+at].startswith(opcode+" xmm1"), raw

    # Read-only use of the second bank does not imply a second result.
    # A same-register copy does not define new low bits. A full observed
    # use of a prepared value remains eligible as before.
    for body, expected in (
            (convert, "f64(i64(arg1))"),
            ("66 0f 28 c9 "+convert, "f64(i64(arg1))"),
            (zero+convert+"f2 0f 58 c1 ", "f64(i64(arg1)) + 0.0")):
        brief, full, _ = views(body)
        # Detailed mode tests the exact analysis independently of the
        # ordinary page's existing cost choice on these tiny functions.
        returned = [line.strip() for line in text(full).splitlines() if line.lstrip().startswith("return ")]
        assert returned==["return "+expected+";"] and "XMM0.f64" in full["scope"], full
        assert not brief["limited"], brief
        if "XMM0.f64" in brief["scope"]:
            assert text(brief)=="return "+expected, brief
        else:
            assert brief["scope"]=="assembly", brief
            assert "cvtsi2sd xmm0, rdi" in text(brief) and text(brief).endswith("ret"), brief

    # A verified scalar return declaration makes an independent XMM1
    # clear ordinary scratch, even though these physical bytes are real.
    from test_native_debug import mixed_record
    path.write_bytes(mixed_record("scalar_ok", sysv_body=zero+"f2 0f 58 47 08 c3"))
    typed, = run(exe, path, ["explain 1020"])
    assert "DWARF f64 total(" in typed["scope"] and text(typed)=="return tax + order->price", typed



def check_shared_float_rounding(exe, root):
    path = root/"shared-rounding.elf"
    entry = bytes.fromhex("f3 0f 1e fa")
    muls = "f2 0f 59 c0 "

    def write(body, loader_entry=False):
        code = entry+bytes.fromhex(body+"c3")
        data = framed()
        if loader_entry:
            struct.pack_into("<Q", data, 24, 0x1030)
        struct.pack_into("<i", data, 0x334, len(code))
        data[0x230:0x230+len(code)] = code
        path.write_bytes(data)
        return code

    # The same low-lane producer may feed both inputs, with or without
    # a register copy. Each arithmetic step is still evaluated once.
    for body, source, final, name in (
            (muls+muls, "xmm0.f64", 0x1038, "mulsd"),
            (muls+"66 0f 28 d0 90 f2 0f 59 c2 ", "xmm0.f64", 0x103d, "mulsd"),
            ("f3 0f 59 c0 f3 0f 59 c0 ", "xmm0.f32", 0x1038, "mulss")):
        code = write(body)
        brief, head, tail, at, raw = run(exe, path, [
            "explain 1030", "explain 1030 1", "next", "asm @1 1", "function-asm 1030"])
        expected = "v1 = "+source+" * "+source
        assert text(brief)==expected+"\nreturn v1 * v1" and not brief["limited"], brief
        assert head["limited"] and text(head)==expected and head["lines"][0]["rva"]==0x1034, head
        assert not tail["limited"] and text(tail)=="return v1 * v1" and tail["lines"][0]["rva"]==final, tail
        assert at["lines"][0]["rva"]==final and text(at).startswith(name+" "), at
        physical = {row["rva"]: row["text"] for row in raw["lines"]}
        assert physical[0x1034].startswith(name+" ") and physical[final].startswith(name+" "), raw
        assert physical[0x1030+len(code)-1]=="ret", raw

    for body, keep in (
            # An independent FP operation is not represented by the shared value.
            ("f2 0f 58 da "+muls+muls, ("addsd xmm3, xmm2", "mulsd xmm0, xmm0")),
            # Same ancestry, but the other value was rounded to f32
            # and widened; it is not the original low-f64 version.
            (muls+"66 0f 28 d0 f2 0f 5a d2 f3 0f 5a d2 f2 0f 58 c2 ",
             ("cvtsd2ss", "cvtss2sd", "addsd")),
            # Do not move a physical read, hang a producer across a
            # branch, or drop a separate possible second result.
            ("f2 0f 10 07 "+muls+muls, ("movsd xmm0", "mulsd xmm0, xmm0")),
            ("85 ff 74 04 "+muls+muls, ("if (edi)", "xmm0.f64*=xmm0.f64")),
            (muls+muls+"66 0f ef c9 ", ("mulsd xmm0, xmm0", "pxor xmm1, xmm1"))):
        write(body)
        brief, = run(exe, path, ["explain 1030"])
        assert "return v1 * v1" not in text(brief), brief
        assert all(term in text(brief) for term in keep), brief

    # The same physical body named as ELF e_entry is not a normal
    # function entry whose incoming SysV lanes this proof can assume.
    write(muls+muls, loader_entry=True)
    brief, raw = run(exe, path, ["explain 1030", "function-asm 1030"])
    assert brief["scope"]=="assembly" and not brief["limited"], brief
    assert text(brief).splitlines()==["endbr64", "mulsd xmm0, xmm0", "mulsd xmm0, xmm0", "ret"], brief
    assert [row["rva"] for row in raw["lines"]]==[0x1030, 0x1034, 0x1038, 0x103c], raw



def check_signed_memory_conversion(exe, root):
    path = root/"meter-signed.elf"
    zero = "f3 0f 1e fa 66 0f ef c0 "
    dword = "f2 0f 2a 47 04 "
    qword = "f2 48 0f 2a 47 08 "

    def write(body, loader=False):
        code = bytes.fromhex(zero+body+"c3")
        data = framed()
        if loader:
            struct.pack_into("<Q", data, 24, 0x1030)
        struct.pack_into("<i", data, 0x334, len(code))
        data[0x230:0x230+len(code)] = code
        path.write_bytes(data)

    for body, width, offset, ptr in ((dword, 32, 4, "dword"), (qword, 64, 8, "qword")):
        write(body)
        brief, at, full = run(exe, path, ["explain 1030", "asm @1 1", "decompile 1030"])
        expr = f"return f64(i{width}(mem{width}[arg1 + {offset}]))"
        assert not brief["limited"] and text(brief)==expr, brief
        assert brief["lines"][0]["rva"]==0x1038 and full["lines"][0]["rva"]==0x1038, (brief, full)
        assert text(full)==expr+";" and "XMM0.f64" in brief["scope"], (brief, full)
        assert at["lines"][0]["rva"]==0x1038 and text(at).startswith(f"cvtsi2sd xmm0, {ptr} ptr "), at

    # A zero-extending GPR load is not a signed m32 conversion. Keep
    # the 4-byte read and original r64 FP operation at distinct sites.
    write("8b 47 04 f2 48 0f 2a c0 ")
    brief, raw, full = run(exe, path, ["explain 1030", "function-asm 1030", "decompile 1030"])
    assert not brief["limited"] and text(brief).splitlines() == [
        "endbr64", "xmm0=0", "eax=[rdi+4]", "xmm0.f64=cvtsi2sd(u32(rax))", "ret"], brief
    assert [(row["rva"], row["text"]) for row in raw["lines"]] == [
        (0x1030, "endbr64"), (0x1034, "pxor xmm0, xmm0"), (0x1038, "mov eax, [rdi+0x04]"),
        (0x103b, "cvtsi2sd xmm0, rax"), (0x1040, "ret")], raw
    assert not full["limited"] and text(full).splitlines() == [
        "asm { endbr64 }", "xmm0 = 0;", "eax = mem32[rdi+4];", "asm { cvtsi2sd xmm0, rax }", "ret();"], full

    # Preserve unsupported width, extra effect and loader controls.
    for body, loader, keep in (
            ("f3 48 0f 2a 47 08 ", False, "cvtsi2ss"),
            (qword+"f2 0f 58 c1 ", False, "cvtsi2sd"),
            (qword+"66 0f ef c9 ", False, "xmm1=0"),
            (qword, True, "cvtsi2sd")):
        write(body, loader)
        brief, raw = run(exe, path, ["explain 1030", "function-asm 1030"])
        assert "return f64(i" not in text(brief) and keep in text(brief), brief
        if keep=="xmm1=0":
            assert next(row["text"] for row in raw["lines"] if row["rva"]==0x103e)=="pxor xmm1, xmm1", raw

def check_ordered_float_reuse(exe, root):
    path = root/"ordered-float.elf"
    entry = "f3 0f 1e fa "
    load_x = "f2 0f 10 07 "
    load_y = "f2 0f 10 4f 08 "
    square_x = "f2 0f 59 c0 "
    square_y = "f2 0f 59 c9 "
    addition = "f2 0f 58 c1 "
    sqrt = "f2 0f 51 c0 "

    def write(body, loader=False):
        code = bytes.fromhex(entry+body+"c3")
        data = framed()
        if loader:
            struct.pack_into("<Q", data, 24, 0x1030)
        struct.pack_into("<i", data, 0x334, len(code))
        data[0x230:0x230+len(code)] = code
        path.write_bytes(data)

    # The second shape uses a low-scalar-preserving copy and keeps two
    # distinct reads at the same address, with distinct source identities.
    for body, y, y_at, root_at in (
            (load_x+load_y+square_x+square_y+addition+sqrt, "arg1 + 8", 0x1038, 0x1049),
            (load_x+"f2 0f 10 0f 66 0f 28 d0 90 f2 0f 59 c2 "+square_y+addition+sqrt,
             "arg1", 0x1038, 0x104d)):
        write(body)
        brief, first, at, root_row, raw = run(exe, path, [
            "explain 1030", "explain 1030 1", "asm @1 1", "explain 1030 1 5", "function-asm 1030"])
        expected = ["v1 = f64[arg1]", f"v2 = f64[{y}]", "v3 = v1 * v1",
                    "v4 = v2 * v2", "v5 = v3 + v4", "return sqrtsd(v5)"]
        assert not brief["limited"] and text(brief).splitlines()==expected, brief
        assert brief["lines"][0]["rva"]==0x1034 and "XMM0.f64" in brief["scope"], brief
        assert first["limited"] and text(first)==expected[0], first
        assert at["lines"][0]["rva"]==0x1034 and text(at)=="movsd xmm0, qword ptr [rdi]", at
        assert not root_row["limited"] and root_row["lines"][0]["rva"]==root_at, root_row
        assert text(root_row)==expected[-1], root_row
        physical = {row["rva"]: row["text"] for row in raw["lines"]}
        assert physical[y_at]==f"movsd xmm1, qword ptr [rdi{'+0x08' if y!='arg1' else ''}]", raw
        assert physical[root_at]=="sqrtsd xmm0, xmm0" and physical[root_at+4]=="ret", raw

    # An intervening store may alias both reads; an f32 partial overwrite
    # is not the old f64 definition. An extra live XMM1 write and ELF
    # loader entry are also outside this proof.
    normal = load_x+load_y+square_x+square_y+addition+sqrt
    for body, loader, site, instruction in (
            ("66 0f 28 c8 "+load_x+"f2 0f 11 0e f2 0f 10 0f "+square_x+square_y+addition,
             False, 0x103c, "movsd [rsi], xmm1"),
            (load_x+load_y+"f3 0f 10 c2 "+square_x+square_y+addition+sqrt,
             False, 0x103d, "movss xmm0, xmm2"),
            (normal+"66 0f ef c9 ", False, 0x104d, "pxor xmm1, xmm1"),
            (normal, True, 0x1034, "movsd xmm0, qword ptr [rdi]")):
        write(body, loader)
        brief, raw = run(exe, path, ["explain 1030", "function-asm 1030"])
        assert "XMM0.f64" not in brief["scope"] and "return sqrtsd(" not in text(brief), brief
        physical = {row["rva"]: row["text"] for row in raw["lines"]}
        assert physical[site]==instruction, raw


def check_extended_word_to_double(exe, root):
    path = root/"sample-counter.elf"
    entry = "f3 0f 1e fa "
    zero = "66 0f ef c0 "
    cvt_edx = "f2 0f 2a c2 "

    def write(body, loader=False):
        code = bytes.fromhex(entry+body+"c3")
        data = framed()
        if loader:
            struct.pack_into("<Q", data, 24, 0x1030)
        struct.pack_into("<i", data, 0x334, len(code))
        data[0x230:0x230+len(code)] = code
        path.write_bytes(data)

    # Read widths, not source names, determine the numeric operand.
    # An ordinary dword copy and NOP retain that reaching value.
    for body, expected, instruction in (
            ("0f bf 57 02 "+zero+cvt_edx,
             "return f64(i16(mem16[arg1 + 2]))", "movsx edx, word ptr [rdi+0x02]"),
            ("0f b7 0f 89 ca 90 "+zero+cvt_edx,
             "return f64(u16(mem16[arg1]))", "movzx ecx, word ptr [rdi]")):
        write(body)
        brief, at = run(exe, path, ["explain 1030", "asm @1 1"])
        assert text(brief)==expected and not brief["limited"], brief
        assert brief["lines"][0]["rva"]==0x1034 and "XMM0.f64" in brief["scope"], brief
        assert at["lines"][0]["rva"]==0x1034 and text(at)==instruction, at

    # Two pointer observations and a distinct indexed m16 load precede
    # conversion. They must remain at their individual original sites.
    prefix = "48 8b 47 08 48 8b 40 10 "
    write(prefix+"0f bf 14 70 "+zero+cvt_edx)
    brief, last, at = run(exe, path, ["explain 1030", "explain 1030 1 2", "asm @1 1"])
    assert text(brief).splitlines()==["v1 = mem64[arg1 + 8]", "v2 = mem64[v1 + 16]",
                                    "v3 = mem16[v2 + arg2 * 2]", "return f64(i16(v3))"], brief
    assert not brief["limited"] and last["lines"][0]["rva"]==0x103c, (brief, last)
    assert text(at)=="movsx edx, word ptr [rax+rsi*2]", at

    # EAX sign-extension does not sign-extend through RAX's cleared high
    # half: 0xffff produces +4294967295.0 in this qword conversion.
    # Unknown extra writes, escape to a store, and loader entry stay raw.
    # An indexed read can depend on a prior word without reusing its value.
    for body, loader, site, instruction in (
            ("0f bf 07 "+zero+"f2 48 0f 2a c0 ", False, 0x103b, "cvtsi2sd xmm0, rax"),
            ("0f bf 17 88 ca "+zero+cvt_edx, False, 0x1037, "mov dl, cl"),
            ("0f bf 17 89 16 "+zero+cvt_edx, False, 0x1037, "mov [rsi], edx"),
            ("0f b7 07 48 8b 14 c6 0f bf ca "+zero+"f2 0f 2a c1 ",
             False, 0x1037, "mov rdx, [rsi+rax*8]"),
            ("0f bf 17 "+zero+cvt_edx, True, 0x1034, "movsx edx, word ptr [rdi]")):
        write(body, loader)
        brief, raw = run(exe, path, ["explain 1030", "function-asm 1030"])
        assert "XMM0.f64" not in brief["scope"] and "return f64(" not in text(brief), brief
        physical = {row["rva"]: row["text"] for row in raw["lines"]}
        assert physical[site]==instruction, raw


def check_entry_vector_bit_copies(exe, root):
    path = root/"sample-bits.elf"

    def write(body, loader=False):
        code = bytes.fromhex("f3 0f 1e fa "+body+" c3")
        data = framed()
        if loader:
            struct.pack_into("<Q", data, 24, 0x1030)
        struct.pack_into("<i", data, 0x334, len(code))
        data[0x230:0x230+len(code)] = code
        path.write_bytes(data)

    # Same bit-copy semantics with different widths, physical source
    # registers, and independent copy scheduling after MOVQ.
    for body, site, instruction, returned in (
            ("66 0f 7e d0 c1 e8 08", 0x1034, "movd eax, xmm2",
             {"return (xmm2.lo32 >> 8);"}),
            ("90 66 49 0f 7e db 4c 89 d8 48 c1 e8 20", 0x1035, "movq r11, xmm3",
             {"return (xmm3.lo64 >> 32);"}),
            ("c5 f9 7e d0 c1 e8 08", 0x1034, "vmovd eax, xmm2",
             {"return (xmm2.lo32 >> 8);"}),
            ("66 0f 7e d0 48 c1 e8 20", 0x1034, "movd eax, xmm2",
             {"return (u64(xmm2.lo32) >> 32);", "return 0;"})):
        write(body)
        full, raw = run(exe, path, ["decompile 1030", "function-asm 1030"])
        rows = {row["rva"]: row["text"] for row in raw["lines"]}
        assert not full["limited"] and "XMM0.f" not in full["scope"], full
        assert any(line.strip() in returned for line in text(full).splitlines()), full
        assert rows[site]==instruction and rows[max(rows)]=="ret", raw

    # A local vector definition and a non-function loader entry must
    # not become reads of an original function input. MMX is a different
    # register class, and a real following load stays in the ordinary body.
    for body, loader, site, instruction in (
            ("66 0f ef db 66 0f 7e d8 c1 e8 08", False, 0x1038, "movd eax, xmm3"),
            ("66 0f 7e d0 c1 e8 08", True, 0x1034, "movd eax, xmm2"),
            ("0f 7e c0 c1 e8 08", False, 0x1034, "movd eax, mm0"),
            ("66 0f 7e d0 03 07", False, 0x1038, "add eax, [rdi]")):
        write(body, loader)
        brief, raw = run(exe, path, ["explain 1030", "function-asm 1030"])
        assert "return (xmm" not in text(brief), brief
        physical = {row["rva"]: row["text"] for row in raw["lines"]}
        assert physical[site]==instruction, raw


def check_unsigned_conversion_source(exe, root):
    # The second conversion is not paired with its original XMM0 clear.
    # A physical dword write nevertheless proves the high half of RDX.
    body=bytes.fromhex("f3 0f 1e fa 66 0f ef c0 48 85 c9 74 12 48 85 d2 74 0d "
                       "f6 42 08 80 74 07 8b 42 18 85 c0 75 05 c3 0f 1f 40 00 "
                       "8b 52 1c 66 0f ef c0 66 0f ef c9 f3 48 0f 2a c8 f3 48 0f 2a c2 f3 0f 5e c1 c3")
    cvt=bytes.fromhex("f3 48 0f 2a c2")
    signed=bytes.fromhex("f3 0f 2a c2")
    load=bytes.fromhex("8b 52 1c")
    cases=[
        body,
        body.replace(load,bytes.fromhex("8d 52 1c 90")),  # equivalent width through dword LEA and NOP
        body.replace(load,bytes.fromhex("48 8b 52 1c")), # full-width value can have a sign bit
        body.replace(load,bytes.fromhex("66 8b 52 1c")), # high bits survive a partial DX write
        body.replace(cvt,signed),                       # actual signed dword conversion
        body.replace(cvt,bytes.fromhex("48 89 ca")+cvt), # overwrite the proof with full RCX
    ]
    data, ips=program([b"\xc3",*cases])
    path=root/"unsigned-conversion.dll"
    path.write_bytes(data)
    for i,(ip,code) in enumerate(zip(ips[1:],cases)):
        expect="cvtsi2ss xmm0, "+("edx" if i==4 else "rdx")
        brief, raw, full, again=run(exe,path,[f"explain {ip:x}",f"function-asm {ip:x} 40",
                                            f"decompile {ip:x} 40",f"explain {ip:x}"])
        projected="xmm0.f32=cvtsi2ss(u32(rdx))"
        assert text(brief)==text(again) and not brief["limited"],brief
        if i<2:
            assert projected in text(brief) and "xmm1={cvtsi2ss(rax)}" in text(brief),brief
            assert text(brief).index("edx=")<text(brief).index(projected)<text(brief).index("xmm0.f32/="),brief
        else:
            assert projected not in text(brief) and expect in text(brief),brief
        assert projected not in text(full) and expect in text(full),full
        site=ip+code.index(signed if i==4 else cvt)
        assert {r["rva"]:r["text"] for r in raw["lines"]}[site]==expect,raw



def check_residue_consumer(exe, root):
    # An ordinary unsigned predicate in a body with a real memory
    # effect, not a short leaf that already simplifies the arithmetic.
    head="89 c8 41 89 00 "
    product="69 d1 cd cc cc cc "
    tail="31 c0 d1 ca 81 fa 99 99 99 19 0f 96 c0 c3"
    copied="44 69 d1 cd cc cc cc 44 89 d2 90 31 c0 c1 c2 1f 81 fa 9a 99 99 19 0f 92 c0 c3"
    cases=[
        (head+product+tail,"al=(u32(ecx) % 10 == 0)","ror edx, 0x01"),
        (head+copied,"al=(u32(ecx) % 10 == 0)","rol edx, 0x1F"),
        (head+product+tail.replace("0f 96","0f 97"),"al=(u32(ecx) % 10 != 0)","ror edx, 0x01"),
        (head+product+tail.replace("0f 96 c0 c3","0f 96 c1 0f b6 c1 c3"),"cl=(u32(ecx) % 10 == 0)","ror edx, 0x01"),
        (head+product+tail.replace("0f 96","0f 9e"),"al=(i32(edx) <= 0x19999999)","ror edx, 0x01"),
        (head+product+"66 b9 11 00 "+tail,"al=(u32(edx) <= 0x19999999)","ror edx, 0x01"),
        (head+product+tail.replace("81 fa","b2 01 81 fa"),"al=(u32(edx) <= 0x19999999)","ror edx, 0x01"),
        (head+product+tail.replace("0f 96","66 b9 11 00 0f 96"),"al=(u32(edx) <= 0x19999999)","ror edx, 0x01"),
        (head+"45 85 c9 74 06 "+product+tail,"al=(u32(edx) <= 0x19999999)","ror edx, 0x01"),
        (head+product+tail.replace("99 99 99 19","98 99 99 19"),"al=(u32(edx) <= 0x19999998)","ror edx, 0x01"),
        (head+product+tail.replace("0f 96 c0 c3","0f 96 c0 76 05 b8 02 00 00 00 c3"),"setbe al","ror edx, 0x01"),
    ]
    code=[bytes.fromhex(c) for c,_,_ in cases]
    data,ips=program([b"\xc3",*code])
    path=root/"residue-consumer.dll"
    path.write_bytes(data)
    for i,(ip,body,(_,expect,rotate)) in enumerate(zip(ips[1:],code,cases)):
        ordinary,raw,full,again=run(exe,path,[
            f"explain {ip:x}",f"function-asm {ip:x} 32",f"decompile {ip:x} 32",f"explain {ip:x}"])
        assert text(ordinary)==text(again) and not ordinary["limited"],ordinary
        assert expect in text(ordinary).splitlines(),ordinary
        assert (" % " in text(ordinary))==(i<4) and " % " not in text(full),(ordinary,full)
        ops=[row["text"] for row in raw["lines"]]
        assert rotate in ops and any(op.startswith("imul ") for op in ops) and ops[-1]=="ret",raw
        assert "mov [r8], eax" in ops and not raw["limited"],raw
        physical={row["rva"]:row["text"] for row in raw["lines"]}
        off=body.index(bytes.fromhex("81 fa"))
        assert physical[ip+off].startswith("cmp edx,"),raw
        if i==len(cases)-1:
            assert "cmp edx, 0x19999999" in text(ordinary) and "if (u32(edx) > 0x19999999) eax=2" in text(ordinary),ordinary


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
        check_secondary_float_result(Path(sys.argv[1]).resolve(), Path(tmp))
        check_shared_float_rounding(Path(sys.argv[1]).resolve(), Path(tmp))
        check_signed_memory_conversion(Path(sys.argv[1]).resolve(), Path(tmp))
        check_ordered_float_reuse(Path(sys.argv[1]).resolve(), Path(tmp))
        check_extended_word_to_double(Path(sys.argv[1]).resolve(), Path(tmp))
        check_entry_vector_bit_copies(Path(sys.argv[1]).resolve(), Path(tmp))
        check_unsigned_conversion_source(Path(sys.argv[1]).resolve(), Path(tmp))
        check_residue_consumer(Path(sys.argv[1]).resolve(), Path(tmp))
    print("[PASS] typed terminal results and preserved return addresses")
