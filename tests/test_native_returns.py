"""Check value widths, joins and return-site evidence in functions with effects."""
from pathlib import Path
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
        assert brief.count(") { "+reg+"=0; ret }")==2 and "goto " not in brief, brief
        assert brief.count("[rcx]=edx")==1 and brief.count("[rcx+4]=edx")==1, brief
    mixed = views(mixed=True)
    assert mixed.count(") { eax=0; ret }")==2 and mixed.endswith(
        "if (r8d) {\n [rcx+4]=edx\n ret\n}\neax=0\nret"), mixed
    for options in (dict(value="30 c0"), dict(value="31 d0"), dict(value="8b 01"),
                    dict(value="31 c0 89 41 08"), dict(ending="48 83 c4 20 5e c3"),
                    dict(ending="48 83 c4 20 5b c2 0800"), dict(note="1007 ; check failure\n")):
        kept = views(**options)
        assert "=0; ret }" not in kept, (options, kept)

    # The entry jumps over the link update. The common failure exit
    # must not execute the successful store after the loop.
    walk = bytes.fromhex(
        "53 48 83 ec 20 48 89 cb eb 11 48 8b 43 20 48 85 c0 74 1a 48 39 d8 74 15 48 89 c3 "
        "48 89 d9 80 7b 08 06 75 e6 48 89 0a 48 83 c4 20 5b c3 31 c0 48 83 c4 20 5b c3")
    path.write_bytes(program([walk])[0])
    before, brief, after = run(exe, path, ["decompile 1000 64", "explain 1000 64", "decompile 1000 64"])
    assert before == after and "goto L101b" in text(before), before
    assert text(brief) == ("rbx=rcx\nwhile (true) {\n rcx=rbx\n if (mem8[rbx+8] == 6) break\n"
                           " rax=[rbx+32]\n if (!rax || rax == rbx) { eax=0; ret }\n"
                           " rbx=rax\n}\n[rdx]=rcx\nret"), brief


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


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(sys.argv[1]).resolve(), Path(tmp))
        check_restored_results(Path(sys.argv[1]).resolve(), Path(tmp))
        check_shared_values(Path(sys.argv[1]).resolve(), Path(tmp))
        check_untyped_cleanup(Path(sys.argv[1]).resolve(), Path(tmp))
        check_common_exits(Path(sys.argv[1]).resolve(), Path(tmp))
        check_guarded_results(Path(sys.argv[1]).resolve(), Path(tmp))
        check_computed_results(Path(sys.argv[1]).resolve(), Path(tmp))
        check_live_copies(Path(sys.argv[1]).resolve(), Path(tmp))
        check_vector_temporaries(Path(sys.argv[1]).resolve(), Path(tmp))
    print("[PASS] typed terminal results and preserved return addresses")
