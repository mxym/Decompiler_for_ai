"""Call setup snapshots and exact-width register arguments on x86-64.
The fixtures contain simple invoice arithmetic and are inspected only.
"""
import json
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

from test_native_elf import image as elf
from test_native_elf import linked
from test_native_query import image as pe_image
from test_native_query import program


def run(exe, path, commands, project="", *, mode="--session=full"):
    args = [exe, path, "--json=v1", mode]
    if project:
        file = path.with_suffix(".dfa")
        file.write_text(project, encoding="utf8")
        args.append("--project="+str(file))
    replies = subprocess.check_output(args, input=("\n".join(commands)+"\n").encode(),
                                      creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0))
    answers = list(map(json.loads, replies.splitlines()))
    assert len(answers) == len(commands) and all("error" not in row for row in answers), answers
    return answers


def text(row):
    return "\n".join(line["text"] for line in row["lines"])


def check(exe, root):
    target = "8d 04 11 c3"  # lea eax,[rcx+rdx]
    order = "ba 07000000 b9 09000000"
    signature = "1000 u32 subtotal(u32 amount, u32 count)\n"
    path = root/"bill.dll"

    def pe(setup=order, end="31 d2", callee=target, note=signature, direct=""):
        head = bytes.fromhex("48 83 ec 28 "+setup)
        call = bytes.fromhex(direct) if direct else b"\xe8"+struct.pack("<i", -16-len(head)-5)
        code = head+call+bytes.fromhex(end+" 48 83 c4 28 c3")
        data, ips = program([bytes.fromhex(callee), code])
        assert ips == [0x1000, 0x1010]
        path.write_bytes(data)
        a, b = run(exe, path, ["explain detail=full 1010 40", "explain 1010 40"], note)
        return text(a), text(b)

    # Keep the scratch write as well as the first argument. The setup
    # and a following independent input share the load's evidence address.
    prefix="48 8b 43 18 48 89 c1 "
    full, brief=pe(prefix+"ba 07000000",note="")
    call="call +0x1000 [rcx=rax=[rbx+24],edx=7]"
    assert call in brief and "rcx=rax=" not in full, (full,brief)
    at=brief.splitlines().index(call)
    page, raw, expanded, again=run(exe,path,[f"explain 1010 1 {at}", "asm @1 4",
                                            "explain detail=full 1010 40","explain 1010 40"])
    assert text(page)==call and [x["rva"] for x in raw["lines"]]==[0x1014,0x1018,0x101b,0x1020], raw
    assert text(expanded)==full and text(again)==brief
    for setup in (prefix+"48 89 c2",       # second input also reads RAX
                  prefix+"48 8b 53 20",    # separate memory observation
                  "8b 43 18 48 89 c1",     # EAX -> RAX changes width
                  "48 8b 40 18 48 89 c1"): # address uses the old RAX
        small=pe(setup,note="")[1]
        assert "rcx=rax=" not in small,small

    # Only contiguous, independent transfers of the same width form a
    # list. It lists offsets in execution order, even for descending runs.
    for setup, want in (("48 89 7b 10 48 89 73 18 4c 89 63 20", "[rbx+16..32]=rdi,rsi,r12"),
                        ("8b 73 14 8b 7b 10 44 8b 63 0c", "esi,edi,r12d=[rbx+20..12]"),
                        ("89 73 14 89 7b 10 89 73 0c", "[rbx+20..12]=esi,edi,esi"),
                        ("c7 43 10 00 00 00 00 89 73 14 c7 43 18 ff ff ff ff", "mem32[rbx+16..24]=0,esi,-1"),
                        ("48 c7 03 ff ff ff ff 48 c7 43 08 00 00 00 00 48 89 73 10",
                         "mem64[rbx+0..16]=-1,0,rsi")):
        full,brief=pe(setup, note="")
        assert want in brief and ".." not in full,(full,brief)
        at=brief.splitlines().index(want)
        one,raw,again=run(exe,path,[f"explain 1010 1 {at}", "asm @1 2", "explain 1010 40"])
        assert text(one)==want and raw["lines"][0]["rva"]==0x1014 and text(again)==brief
    for setup in ("48 89 7b 10 48 89 73 18", "48 89 7b 10 48 89 73 20 4c 89 63 28",
                  "48 89 7b 10 89 73 18 4c 89 63 20", "8b 5b 14 8b 7b 10 44 8b 63 0c",
                  "8b 73 14 8b 73 10 44 8b 63 0c", "48 89 7b 10 48 89 71 18 4c 89 63 20",
                  "48 89 7b 10 48 89 74 43 18 4c 89 63 20",
                  "c7 43 10 00 00 00 00 89 73 14 c7 43 1c ff ff ff ff",
                  "48 c7 03 ff ff ff ff c7 43 08 00 00 00 00 48 89 73 10"):
        small=pe(setup,note="")[1]
        assert ".." not in small,small

    # A callee can overwrite the incoming flags after some ordinary data
    # operations. TEST defines CF even when the caller uses ADC afterwards.
    for prefix in ("41 f7 d1", "66 0f ef c0", "f2 0f 10 c1", "66 0f 6e c3 66 0f 70 c0 00"):
        full, brief = pe("31 d2", end="11 d0", callee=prefix+" 85 c9 8d 04 11 c3", note="")
        assert "call(sub_1000, edx = 0);" in full and "call +0x1000 [edx=0]" in brief, (full, brief)
    # Keep the XOR for an observed or preserved flag. The implicit string
    # instruction MOVSD stays outside the register/memory move subset.
    for body, tail in (("66 0f ef c0 11 d0 c3", "31 d2"),   # ADC in callee
                       ("41 f7 d1 75 02 31 c0 c3", "31 d2"),  # JNZ reads ZF
                       ("66 0f ef c0 ff c0 c3", "11 d0"),   # INC preserves CF
                       ("f2 0f 10 c1 85 c9 c3", "9f"),      # LAHF observes undefined AF
                       ("a5 85 c9 c3", "31 d2")):
        full, brief = pe("31 d2", end=tail, callee=body, note="")
        assert "asm { xor edx, edx }" in full and "xor edx, edx" in brief, (full, brief)

    # The projection names the physical register read after a direct
    # call, even when its signature and other possible results are unknown.
    for test, reg in (("84 c0", "al"), ("66 85 c0", "ax"), ("85 c0", "eax"), ("48 85 c0", "rax")):
        tail = test+" 74 05 b8 01000000 31 d2"
        full, brief = pe(end=tail, note="")
        line = "if (call(+0x1000,edx=7,ecx=9)."+reg+") eax=1"
        assert line in brief and brief.count("call(") == 1, brief
        assert "call(sub_1000, edx = 7, ecx = 9);" in full and ")."+reg not in full, full
        at = brief.splitlines().index(line)
        page, raw, again = run(exe, path, [f"explain 1010 1 {at}", "asm @1 5", "explain 1010 40"])
        assert page["lines"][0]["rva"] == 0x1014 and text(page) == line and text(again) == brief
        assert [v["text"].split()[0] for v in raw["lines"]][:4] == ["mov", "mov", "call", "test"]
    # Cold lookup of the second call, then alternating full and brief views.
    full, brief = pe("", end="48 89 c3 e8 dfffffff 89 c1 31 d2", note="")
    assert brief.splitlines()[:2] == ["rbx=call(+0x1000).rax", "ecx=call(+0x1000).eax"], brief
    page, raw, wide, again = run(exe, path, [
        "explain 1010 1 1", "asm @1 2", "explain detail=full 1010 40", "explain 1010 40"])
    assert text(page) == brief.splitlines()[1] and text(wide) == full and text(again) == brief
    assert [v["rva"] for v in raw["lines"]] == [0x101c, 0x1021]
    tail = "74 05 b8 01000000 31 d2"
    for test in ("84 e4", "39 d0"):  # high byte or another register
        assert "call +0x1000\nif (" in pe("", end=test+" "+tail, note="")[1]
    test = "85 c0 "+tail
    assert "call rbx\nif (eax)" in pe("", end=test, note="", direct="ff d3")[1]
    assert "call +0x1000\nif (eax)" in pe("85 c0 74 05", end=test, note="")[1]
    assert "call +0x1000\nif (eax) eax=1 // tax" in pe("", end=test, note="1019 ; tax\n")[1]

    # A direct call needs no adjacent assignments when both declarations
    # and the unchanged physical inputs agree. Keep the call as its own row.
    caller = signature+"1010 u32 total(u32 price, u32 qty)\n"
    full, brief = pe("", note=caller)
    assert "subtotal(price, qty);" in full and "subtotal(price,qty)" in brief, (full, brief)
    at = brief.splitlines().index("subtotal(price,qty)")
    page, raw = run(exe, path, [f"explain 1010 1 {at}", "asm @1 1"], caller)
    assert page["lines"][0]["rva"] == 0x1014 and text(raw).startswith("call "), (page, raw)
    # A clobbered or mismatched slot must use its register. When neither
    # input is intact, keep the plain call and all preceding instructions.
    full, _ = pe("b2 05", note=caller)
    assert "dl = 5;" in full and "subtotal(price, edx);" in full, full
    assert "subtotal(ecx, qty);" in pe("", note=caller.replace("u32 price", "u64 price"))[0]
    assert "call(subtotal);" in pe("b1 02 b2 05", note=caller)[0]
    assert "call(subtotal);" in pe("", callee="89 c8 c3", note=caller)[0]
    assert "call(subtotal);" in pe("", note=caller+"1014 ; review call\n")[0]
    assert "call(subtotal);" in pe("", note=signature)[0]

    a, b = pe(note="")
    assert "call(sub_1000, edx = 7, ecx = 9);" in a and "call +0x1000 [edx=7,ecx=9]" in b, (a, b)
    a, b = pe()
    assert "subtotal(9, 7);" in a and "subtotal(9,7)" in b, (a, b)
    index = a.splitlines().index("subtotal(9, 7);")
    first, asm, full, page, rest = run(exe, path, [
        f"explain detail=full 1010 1 {index}", "asm @1 3", "asm func:1010 20",
        "explain detail=full 1010 2", "next"], signature)
    assert first["lines"][0]["rva"] == 0x1014 and text(first) == "subtotal(9, 7);"
    assert [x["rva"] for x in asm["lines"]] == [0x1014, 0x1019, 0x101e]
    assert [x["text"].split()[0] for x in asm["lines"]] == ["mov", "mov", "call"]
    assert "mov edx" in text(full) and "mov ecx" in text(full)
    assert (text(page)+"\n"+text(rest)).splitlines() == a.splitlines()[:4]

    # A lifted integer update may supply one argument. A snapshot or
    # live destination preserves the assignment. Only a dead write can
    # become a value, with the original register width.
    full, brief = pe("01 d1", note="")
    assert "call(sub_1000, ecx += edx);" in full and "call +0x1000 [ecx+=edx]" in brief
    full, _ = pe("01 d1")
    assert "subtotal(u32(ecx + edx), edx);" in full and "ecx +=" not in full, full
    full, _ = pe("01 d1", end="01 c8 31 d2")
    assert "subtotal(ecx += edx, edx);" in full and full.count("ecx +=") == 1, full
    setup = "8b 4b 08 c1 e1 10 09 c1 ba 05000000"
    full, _ = pe(setup)
    line = "subtotal(u32((u32(mem32[rbx+8]) << 16) | eax), 5);"
    assert line in full and full.count("mem32[rbx+8]") == 1, full
    first, raw = run(exe, path, [f"explain detail=full 1010 1 {full.splitlines().index(line)}", "asm @1 5"], signature)
    assert text(first) == line and first["lines"][0]["rva"] == 0x1014
    assert [v["text"].split()[0] for v in raw["lines"]] == ["mov", "shl", "or", "mov", "call"]
    full, _ = pe(setup, note=signature+"1017 ; scale\n")
    assert "scale" in full and line not in full
    assert "ecx <<= 16;\nsubtotal(ecx, ecx);" in pe("c1 e1 10 89 ca")[0]
    assert "ecx += edx;\nsubtotal(ecx, 7);" in pe("01 d1 ba 07000000")[0]
    assert "r8d += eax;\nsubtotal(ecx, 7);" in pe("41 01 c0 ba 07000000")[0]
    assert "cx += dx;\ncall(subtotal);" in pe("66 01 d1")[0]
    assert "add ecx, edx" in pe("01 d1", end="11 d0")[0]  # callee preserves CF
    full, _ = pe("8b 4b 08 c1 e1 10 8b 53 0c")
    assert "ecx = u32(mem32[rbx+8]) << 16;\nsubtotal(ecx, mem32[rbx+12]);" in full, full
    full, _ = pe("48 89 cb 89 c2 c1 e2 04 89 d9", note="")
    assert "edx = u32(eax) << 4, ecx = entry.ecx" in full, full

    # An unbound snapshot can span a single independent arithmetic
    # instruction. Keep its write, address inputs and exact ordering.
    setup = "89 da c1 e1 03 41 b8 09000000"
    full, brief = pe(setup, note="")
    line = "call(sub_1000, edx = ebx, ecx <<= 3, r8d = 9);"
    assert line in full and "call +0x1000 [edx=ebx,ecx<<=3,r8d=9]" in brief, (full, brief)
    page, raw = run(exe, path, [f"explain detail=full 1010 1 {full.splitlines().index(line)}", "asm @1 4"])
    assert text(page) == line and [v["rva"] for v in raw["lines"]] == [0x1014, 0x1016, 0x1019, 0x101f]
    assert "edx = ebx;\ncall(sub_1000, ecx += edx);" in pe("89 da 01 d1", note="")[0]
    assert "edx = ecx;\ncall(sub_1000, ecx <<= 3);" in pe("89 ca c1 e1 03", note="")[0]
    assert "edx = mem32[rbx+4];\ncall(" in pe("8b 53 04 03 4f 08", note="")[0]
    assert "if (eax) edx=ebx\ncall " in pe("85 c0 74 02 "+setup, note="")[1]
    assert line not in pe(setup, note="1016 ; scale\n")[0]

    # A later setup overwrites the copy's source. Fuse the copy only
    # if the old value still has a precise, independent name.
    swap = "48 89 ca 4c 89 c9"
    full, brief = pe(swap, note="")
    line = "call(sub_1000, rdx = entry.rcx, rcx = r9);"
    assert line in full and "call +0x1000 [rdx=entry.rcx,rcx=r9]" in brief, (full, brief)
    page, raw = run(exe, path, [f"explain detail=full 1010 1 {full.splitlines().index(line)}", "asm @1 3"])
    assert text(page) == line and page["lines"][0]["rva"] == 0x1014
    assert [v["text"].split()[0] for v in raw["lines"]] == ["mov", "mov", "call"]
    assert "subtotal(r8d, price);" in pe("89 ca 44 89 c1", note=caller)[0]
    assert "edx = entry.ecx, ecx = r8d" in pe("89 ca 44 89 c1", note="")[0]
    assert "rdx = rcx;" in pe("85 c0 74 02 b1 03 "+swap, note="")[0]  # conflicting join
    assert "rdx = rcx;" in pe("44 89 c1 "+swap, note="")[0]  # missing high half
    assert "rdx = rcx;" in pe("48 89 ca 48 8b 0a", note="")[0]  # read through RDX
    assert "rdx = rcx;" in pe(swap, direct="ff d2", note="")[0]  # indirect target

    # A declaration provided by the user does not exclude an RDX result.
    assert "subtotal(9, edx = 7);" in pe(end="")[0]
    assert "subtotal(ecx = 9, 7);" in pe(end="01 c8 31 d2")[0]
    assert "subtotal(ecx = 9, 7);" in pe(end="d3 e0 31 d2")[0]  # CL used implicitly
    assert "subtotal(" not in pe(note="1000 u64 subtotal(u64 a, u32 b)\n")[0]
    assert "subtotal(" not in pe(note="1000 u32 subtotal(u32 a)\n")[0]
    assert "subtotal(" not in pe(note="1000 u32 subtotal(u16 a, u32 b)\n")[0]
    assert "subtotal(" not in pe(callee="89 c8 c3")[0]  # never reads EDX
    # Two live writes with reversed slot order retain the snapshot.
    a, _ = pe(end="01 c8 01 d0")
    assert "call(subtotal, edx = 7, ecx = 9);" in a, a
    # An interior target must keep its own label. A project comment must
    # remain at the instruction the user annotated.
    a, _ = pe(setup="85 c0 74 0a "+order)
    assert "subtotal(" not in a and "call(subtotal);" in a, a
    for at in ("1014", "1019", "101e"):
        note = signature+at+" ; saved invoice step\n"
        a, _ = pe(note=note)
        assert "saved invoice step" in a and "subtotal(9, 7)" not in a, a
    a, _ = pe(note=signature+"101e apply_line\n")
    assert "call(subtotal);" in a, a
    assert "call(sub_1000, dl = 7);" in pe("b2 07", note="")[0]
    assert "dh = 7;\ncall(sub_1000);" in pe("b6 07", note="")[0]
    assert "dl = 7;\ncall(sub_1000, ecx = edx);" in pe("b2 07 89 d1", note="")[0]
    # A narrow write is not a definition of the whole register.
    a, _ = pe("b2 07 b9 09000000")
    assert "dl = 7;" in a and "subtotal(9, edx);" in a, a
    # EDX is an input to the R8D definition. Keep it in front of the call.
    a, _ = pe("b9 09000000 ba 07000000 41 89 d0", callee="41 8d 04 10 01 c8 c3",
              note="1000 u32 charge(u32 a, u32 b, u32 c)\n")
    assert "edx = 7;" in a and "charge(ecx, edx, edx);" in a, a
    # Distinct reads remain distinct even when the addresses match.
    a, _ = pe("8b 0b 8b 13")
    assert a.count("mem32[rbx]") == 2 and "ecx = mem32[rbx];" in a, a
    a, _ = pe("48 89 da 8b 0a")
    assert "rdx = rbx;" in a and "subtotal(mem32[rdx], edx);" in a, a
    a, _ = pe("31 c9", callee="11 d0 c3")
    assert "xor ecx, ecx" in a and "call(subtotal);" in a, a
    a, _ = pe(direct="ff d0", note="")
    assert "call(rax, edx = 7, ecx = 9);" in a, a
    a, _ = pe("48 89 d9", direct="ff d1", note="")
    assert "rcx = rbx;" in a and "call(rcx);" in a, a

    # Same business operation, SysV register order. Retain the raw target.
    path = root/"bill.so"
    data = elf()
    h = bytes.fromhex("50 be 07000000 bf 09000000")
    f = h + b"\xe8" + struct.pack("<i", 0x20-len(h)-5) + bytes.fromhex("48 83 c4 08 c3")
    data[0x200:0x200+len(f)] = f
    data[0x220:0x224] = bytes.fromhex("8d 04 37 c3")
    for off in (0x428, 0x528):
        struct.pack_into("<Q", data, off, len(f))
    path.write_bytes(data)
    a, b = run(exe, path, ["explain detail=full 1000 30", "asm func:1000 30"],
               "1020 u32 add_tax(u32 amount, u32 rate)\n")
    assert "add_tax(9, 7);" in text(a) and "mov esi" in text(b) and "mov edi" in text(b), (a, b)

    data = elf()
    code = bytes.fromhex("48 83 ec 08 e8 17000000 31 d2 48 83 c4 08 c3")
    data[0x200:0x200+len(code)] = code
    data[0x220:0x224] = bytes.fromhex("8d 04 37 c3")
    for off in (0x428, 0x528):
        struct.pack_into("<Q", data, off, len(code))
    path.write_bytes(data)
    a, = run(exe, path, ["explain detail=full 1000 30"],
             "1000 u32 invoice(u32 cents, u32 tax)\n1020 u32 add_tax(u32 amount, u32 rate)\n")
    assert "add_tax(cents, tax);" in text(a), a


def check_entry_copies(exe, root):
    path = root/"forward.dll"
    # An order pointer in RDX is saved before preparing a second call.
    def bill(setup, prior="31 c0", src="48 89 d9"):
        begin = bytes.fromhex("53 48 83 ec 20 "+setup+" "+src)
        body = begin+b"\xe8"+struct.pack("<i", -0x20-len(begin)-5)+bytes.fromhex("48 83 c4 20 5b c3")
        data, starts = program([bytes.fromhex("8b 01 c3"), bytes.fromhex(prior+" c3"), body])
        assert starts == [0x1000, 0x1010, 0x1020]
        path.write_bytes(data)
        return run(exe, path, ["explain detail=full 1020", "explain 1020", "asm func:1020"])

    # A register callback denotes a saved entry value. A pointer in
    # memory must still be read at the call, not at the earlier copy.
    def callback(setup, target="ff d3"):
        code = bytes.fromhex("53 48 83 ec 20 "+setup+" "+target+" 48 83 c4 20 5b c3")
        path.write_bytes(program([code])[0])
        return run(exe, path, ["explain detail=full entry", "explain entry", "asm func:entry"])

    prefix = "4c 89 c3 45 31 c0 "
    full, brief, raw = callback(prefix+"48 89 d1")
    assert "call(entry.r8, rcx = rdx);" in text(full) and "call entry.r8" in text(brief), (full, brief)
    assert "call rbx" in text(raw) and "entry.r8" not in text(raw)
    for edit in ("b7 01", "85 c0 74 02 b3 01", "48 8b 5b 08", "ff d0"):
        assert "entry.r8" not in text(callback(prefix+edit)[0]), edit
    assert "entry." not in text(callback("44 89 c3")[0])
    saved = "48 89 d3 31 d2 "
    full, brief, raw = callback(saved+"8b 43 04", "ff 53 10")
    assert "call(mem64[arg2+16]);" in text(full) and "mem64[arg2+16]" in text(brief), (full, brief)
    assert "arg2" not in text(callback(saved, "ff 53 10")[0])

    # Only the saved alias is dereferenced. A grouped transfer of the
    # same object, its address or a field can link the uses consistently.
    one = "48 89 d3 31 d2 8b 43 04 "
    two = one+"03 43 08 "
    full, brief, raw = bill(two)
    assert "rbx = arg2;" in text(full) and "mem32[arg2+8]" in text(full)
    assert "call +0x1000 [rcx=arg2]" in text(brief) and "arg2" not in text(raw)
    full, brief, raw = bill(two, src="48 8d 4b 10")
    line = "call +0x1000 [rcx=arg2+16]"
    at = text(brief).splitlines().index(line)
    page, evidence = run(exe, path, [f"explain 1020 1 {at}", "asm @1 2"])
    assert text(page) == line and "Win64 inputs" in page["scope"]
    assert [r["text"].split()[0] for r in evidence["lines"]] == ["lea", "call"]
    assert "mem32[arg2+12]" in text(bill(one, src="8b 4b 0c")[0])
    # LEA alone is not another access. A partial write, a conflicting
    # predecessor or a truncated address cannot supply the full alias.
    assert "arg2" not in text(bill(one, src="48 8d 4b 10")[0])
    assert "arg2" not in text(bill(two, src="8d 4b 10")[0])
    for edit in ("b3 01", "85 c0 74 02 b3 01", "48 8b 5b 10"):
        assert "arg2" not in text(bill(two+edit)[0])

    saved = "48 89 d3 e8 e3ffffff"  # RBX=RDX, call 1010
    full, brief, raw = bill(saved)
    assert "call(sub_1000, rcx = entry.rdx);" in text(full), full
    assert "call +0x1000 [rcx=entry.rdx]" in text(brief), brief
    assert "assumes Win64 callee-save" in brief["scope"]
    assert "mov rcx, rbx" in text(raw) and "entry." not in text(raw)
    ip = text(full).splitlines().index("call(sub_1000, rcx = entry.rdx);")
    page, evidence, again = run(exe, path, [f"explain detail=full 1020 1 {ip}", "asm @1 2", "explain detail=full 1020"])
    assert text(page) == "call(sub_1000, rcx = entry.rdx);" and again == full
    assert [line["rva"] for line in evidence["lines"]] == [0x102d, 0x1030]
    assert "entry." not in text(bill(saved, prior="48 89 cb")[0])  # callee writes RBX
    assert "entry." not in text(bill("48 89 d3 ff d0")[0])  # unknown call
    assert "entry." not in text(bill("48 89 d3 b3 04")[0])  # BL changed
    assert "entry." not in text(bill("89 d3")[0])          # only low 32 bits
    assert "ecx = entry.edx" in text(bill("89 d3", src="89 d9")[0])
    assert "entry." not in text(bill("48 89 ca 49 f7 e0", src="48 89 d1")[0])  # MUL writes RDX
    assert "entry." not in text(bill("90", src="48 89 d1")[0])  # unchanged source
    assert "rcx = entry.rdx" in text(bill("48 89 d3 85 c9 74 03 48 89 d3")[0])
    assert "entry." not in text(bill("48 89 d3 85 c9 74 03 4c 89 c3")[0])
    assert "entry." not in text(bill("48 89 d3 85 c9 74 05 4c 89 c3 eb f7")[0])  # loop back edge

    # In compact mode one guarded call includes the setup and the guard.
    # Preserve the callee-save qualification even on a one-line page.
    full, brief, _ = bill(saved+" 85 c0 74 08")
    guard = "if (eax) call +0x1000 [rcx=entry.rdx]"
    index = text(brief).splitlines().index(guard)
    before, page, evidence, last, whole, after = run(exe, path, [
        "explain detail=full 1020", f"explain 1020 1 {index}", "asm @1 1",
        f"explain 1020 1 {index+1}", "explain 1020", "explain detail=full 1020"])
    assert before == full == after and whole == brief
    assert "if (eax != 0) {\n  call(sub_1000, rcx = entry.rdx);\n}" in text(full)
    assert text(page) == guard and "assumes Win64 callee-save" in page["scope"], page
    assert evidence["lines"][0]["rva"] == 0x102d and text(evidence).startswith("test eax"), evidence
    assert text(last) == "ret" and "callee-save" not in last["scope"], last

    # A later use of the saved object qualifies the whole function, but
    # the first call has no entry-based operand. The following call does.
    bill(saved+" 8b 43 04 03 43 08", src="48 8d 4b 10")
    early, late = "explain call:rva:1028 1", "explain call:rva:1037 1"
    whole, first, second, repeat, after = run(exe, path, ["explain 1020", early, late, early, "explain 1020"],
                                              mode="--session")
    assert whole == after and first == repeat and "assumes Win64 callee-save" in whole["scope"]
    assert text(first) == "call +0x1010" and "callee-save" not in first["scope"], first
    assert "rcx=arg2+16" in text(second) and "assumes Win64 callee-save" in second["scope"], second
    assert run(exe, path, [early])[0]["scope"] == whole["scope"]

    path = root/"forward.so"
    data = elf()
    start = bytes.fromhex("53 48 89 f3 31 f6 89 df")
    body = start+b"\xe8"+struct.pack("<i", 0x20-len(start)-5)+bytes.fromhex("5b c3")
    data[0x200:0x200+len(body)] = body
    for off in (0x428, 0x528):
        struct.pack_into("<Q", data, off, len(body))
    path.write_bytes(data)
    view, = run(exe, path, ["explain detail=full 1000"])
    assert "edi = entry.esi" in text(view) and "callee-save" not in view["scope"], view


def check_local_retry(exe, root):
    # A local retry calls the setup again after replacing RBX. The local
    # CALL follows the last setup snapshot and is not a loop back edge.
    path = root/"retry.dll"
    retry = bytes.fromhex("48 89 d3 48 89 d9 e8 e5ffffff 85 c0 75 08 4c 89 c3 e8 ecffffff c3")
    data, starts = program([bytes.fromhex("8b 01 c3"), retry])
    assert starts == [0x1000, 0x1010]
    path.write_bytes(data)
    view, = run(exe, path, ["explain detail=full 1010"])
    assert "entry." not in text(view) and "rcx = rbx" in text(view), view


def check_call_bytes(exe, root):
    path = root/"memo.dll"
    def install(label, writable=False, move="48 8d 15"):
        data = pe_image()
        body = bytearray()
        for _ in range(2):
            body += bytes.fromhex(move)
            body += struct.pack("<i", 0x1000-len(body)-4)
            body += b"\xe8"+struct.pack("<i", 0x40-len(body)-5)
        body += b"\xc3"
        data[0x200:0x200+len(body)] = body
        data[0x400:0x400+len(label)+1] = label+b"\0"
        if writable:
            struct.pack_into("<I", data, 0x98+240+40+36, 0xc0000040)
        path.write_bytes(data)
        return run(exe, path, ["explain detail=full 1000 1 1", "explain detail=full 1000", "asm func:1000"])

    second, full, raw = install(b"total %u")
    assert text(full).count('/* "total %u" */') == 1 and text(full).count("image+0x2000") == 2, full
    assert text(second) == text(full).splitlines()[1] and "total %u" not in text(raw), (second, raw)
    for label in (b"long output label", b"complete " + b"q"*39):
        second, full, raw = install(label)
        preview = '/* "' + label.decode() + '" */'
        assert text(full).count(preview) == 1 and preview not in text(second) and preview not in text(raw)
    for args in ((b"total %u", True), (b"total %u", False, "48 8b 15"),
                 (b"cost */ today",), (b"complete " + b"q"*40,), (b"@@@",),
                 (b"paths with spaces/src/accounts.c",), (b"lib\\billing docs\\entry.c",),
                 (b"long_internal_build_tag",)):
        assert '/* "' not in text(install(*args)[1])

    # A caller can have a complete PDB signature even when the callee
    # has none. The preview belongs to the address-bearing input only.
    from test_native_pdb import image, pdb

    path = root/"format.dll"
    symbols = path.with_suffix(".pdb")
    symbols.write_bytes(pdb())
    data = image(symbols)
    section = 0x98+240+40
    length, rva, _, raw = struct.unpack_from("<IIII", data, section+8)
    label = rva+length
    assert len(data) == raw+length
    data += b"currency %u\0"
    struct.pack_into("<III", data, section+8, len(data)-raw, rva, len(data)-raw)

    def typed(setup, tail, project=""):
        head = bytes.fromhex(setup)
        after = 0x11b0+len(head)+4
        code = head+struct.pack("<i", label-after)+b"\xe8"+struct.pack("<i", 0x1040-after-5)
        data[0x3b0:0x3bf] = code+bytes.fromhex(tail)
        path.write_bytes(data)
        return run(exe, path, ["explain 11b0", "explain detail=full 11b0", "asm func:11b0"], project)

    address = f'image+0x{label:x} /* "currency %u" */'
    setup = "89 d1 4c 8d 05"
    brief, full, raw = typed(setup, "c3")
    assert "r8="+address in text(brief) and "r8 = "+address in text(full), (brief, full)
    assert "currency" not in text(raw)+text(typed(setup, "c3", "1040 ; note\n")[1])
    # A post-call EAX projection remains a single expression.
    brief, full, _ = typed("48 8d 15", "89 c3 c3")
    assert "ebx=call(" in text(brief) and ").eax" in text(brief) and address in text(full), (brief, full)


def check_scheduled_labels(exe, root):
    path = root/"scheduled.dll"

    # A non-argument instruction separates the LEA from its use. When the
    # dead RDX write is folded into a call, keep its selected preview once.
    for encoding, prefix in (("ascii", ""), ("utf-16-le", "u")):
        caller = bytes.fromhex("48 83 ec 28 48 8d 15 55100000 ff c3 e8 deffffff 31 d2 48 83 c4 28 c3")
        data, entries = program([b"\xc3", bytes.fromhex("8b 01 03 02 c3"), caller])
        assert entries == [0x1000, 0x1010, 0x1020]
        section = 0x98 + 240 + 40
        _, rva, _, offset = struct.unpack_from("<IIII", data, section + 8)
        assert rva == 0x2000
        data.extend(bytes(offset + 512 - len(data)))
        struct.pack_into("<IIII", data, section + 8, 512, rva, 512, offset)
        label = "invoice total\0".encode(encoding)
        data[offset+128:offset+128+len(label)] = label
        path.write_bytes(data)
        for mode in ("--session=full", "--session"):
            page, raw, whole, again = run(exe, path, ["explain 1020 1 1", "asm @1 1",
                                                     "explain 1020", "explain 1020 1 1"], mode=mode)
            assert text(page) == f'sub_1010(rcx,image+0x2080 /* {prefix}"invoice total" */)', page
            assert text(whole).count("invoice total") == 1 and text(page) == text(again), whole
            assert raw["lines"][0]["rva"] == 0x102d and text(raw).startswith("call "), raw

    def inspect(gap="ff c3", lea="48 8d 15", prefix="", call="", label=b"subtotal\0",
                offset=0, writable=False, project=""):
        data = pe_image()
        code = bytes.fromhex(prefix + " " + lea)
        code += struct.pack("<i", 0x1000 + offset - len(code) - 4) + bytes.fromhex(gap)
        code += bytes.fromhex(call) if call else b"\xe8" + struct.pack("<i", 0x40 - len(code) - 5)
        code += b"\xc3"
        data[0x200:0x200+len(code)] = code
        start = 0x400+offset
        data[start:start+len(label)] = label
        if writable:
            struct.pack_into("<I", data, 0x98+240+40+36, 0xc0000040)
        path.write_bytes(data)
        a, b, c, page, again = run(exe, path, ["explain 1000", "explain detail=full 1000",
                                               "asm func:1000", "explain detail=full 1000 1", "explain 1000"], project)
        assert a == again and text(page) == text(b).splitlines()[0], (a, b, page)
        assert "/* " not in text(c), c
        return text(a), text(b)

    address = 'image+0x2000 /* "subtotal" */'
    inspect()
    brief, full, again = run(exe, path, ["explain 1000", "explain detail=full 1000", "explain 1000"],
                             mode="--session")
    assert text(brief).count(address) == 1, brief
    assert '/* "subtotal" */' in text(full) and text(brief) == text(again), (brief, full, again)
    for gap in ("ff c3", "48 89 5c 24 08", "48 89 cb 48 8d 49 10"):
        brief, full = inspect(gap)
        assert address in brief and full.count('"subtotal"') == 1, (gap, brief, full)
        assert full.index('"subtotal"') < full.index("call"), full
    # A copy can outlive the original register. Truncating the transfer
    # or replacing even one byte of the last copy loses the pointer.
    for gap, expected in (("48 89 c2 31 c0 ff c3", True), ("89 c2 31 c0 ff c3", False),
                          ("48 89 c2 31 c0 b6 00 ff c3", False),
                          ("e8 34 00 00 00 48 89 c2 ff c3", False)):
        brief, full = inspect(gap, "48 8d 05")
        assert ('"subtotal"' in full) == expected, (gap, brief, full)
    for gap in ("b2 00", "b6 00", "66 31 d2", "31 d2", "99", "f7 e1", "48 0f 44 d1",
                "85 c0 74 02 31 d2"):
        assert '"subtotal"' not in "".join(inspect("ff c3 "+gap)), gap
    for args in (dict(prefix="85 c0 74 07"), dict(call="ff d2"), dict(lea="48 8b 15"),
                 dict(lea="8d 15"), dict(lea="48 8d 35"), dict(writable=True),
                 dict(project="1040 ; note\n")):
        assert '"subtotal"' not in "".join(inspect(**args)), args

    def wide(s):
        return (s + "\0").encode("utf-16-le")

    for gap in ("", "ff c3"):
        for label in ("Invoice", "sum %u", "change\t%s", 'pay "A"'):
            preview = '/* u' + json.dumps(label, ensure_ascii=False) + ' */'
            brief, full = inspect(gap, label=wide(label))
            assert preview in brief and preview in full, (label, brief, full)
    # A narrow array and an adjacent float are not one string.
    packed = "abcd".encode("utf-16-le") + struct.pack("<f", 0.8) + b"\0\0"
    for label in (packed, wide("AB"), wide("!!!"), wide("abc */"), wide("abc\u202ex"),
                  b"a\0b\0c\0\0\xd8\0\0", b"a\0b\0c\0\0\xdc\0\0", b"a\0"*49+b"\0\0"):
        assert "/* u" not in "".join(inspect(label=label)), label
    for args in (dict(offset=1), dict(writable=True), dict(offset=0xf8)):
        assert "/* u" not in "".join(inspect(label=wide("Invoice"), **args)), args

    brief, full = inspect("48 89 c2", "48 8d 05")
    assert 'rdx=rax='+address in brief and full.count('"subtotal"') == 1, (brief, full)
    # Projecting a return into its consumer takes precedence over decorating
    # the standalone call. A wide preview must not split a compound test.
    for tail in ("89 c3", "85 c0 74 03 31 db c3"):
        call = "e8 34000000 "+tail
        plain, _ = inspect("", call=call, label=b"\0")
        brief, full = inspect("", call=call, label=wide("Invoice"))
        assert "call(" in plain and plain == brief and 'u"Invoice"' in full, (plain, brief, full)
    # A prior scheduled copy must not displace an existing adjacent label.
    brief, full = inspect("ff c3 e8 32000000 48 8d 15 eb0f0000")
    assert brief.count('"subtotal"') == full.count('"subtotal"') == 1, (brief, full)
    assert full.index("call") < full.index('"subtotal"'), full
    brief, _ = inspect("", "48 8d 05", call="c3", label=wide("Invoice"))
    assert 'return image+0x2000 /* bytes u"Invoice" */' in brief, brief

    # RSI is an input position under SysV, unlike the Win64 example above.
    data = elf(0)
    data[0x200:0x210] = bytes.fromhex("48 8d 35 f90f0000 ff c3 e8 12000000 c3 90")
    for table in (0x400, 0x500):
        struct.pack_into("<Q", data, table+24+16, 15)
    path = root/"scheduled.so"
    path.write_bytes(data)
    brief, full = run(exe, path, ["explain 1000", "explain detail=full 1000"])
    assert '"USD"' in text(brief) and '"USD"' in text(full), (brief, full)


def check_member_addresses(exe, root):
    from test_native_pdb import image, pdb

    path = root/"addresses.dll"
    symbols = path.with_suffix(".pdb")
    symbols.write_bytes(pdb())

    def caller(setup):
        data = image(symbols)
        prefix = bytes.fromhex(setup)
        code = prefix+b"\xe8"+struct.pack("<i", 0x40-len(prefix)-5)
        data[512:523] = code.ljust(10, b"\x90")+b"\xc3"
        data[576:580] = bytes.fromhex("31 c0 90 c3")
        path.write_bytes(data)
        return run(exe, path, ["explain entry 1", "asm @1 2", "explain detail=full entry", "fields entry"])

    # Both header and header.id start at +32, both header.totals and
    # header.totals.amount at +36. LEA does not read the scalar field.
    for offset, name in ((8, "quantity"), (32, "header"), (36, "header.totals")):
        a, raw, b, fields = caller(f"48 8d 49 {offset:02x}")
        assert f"[rcx=&bill->{name}]" in text(a), a
        assert f"rcx = &bill->{name});" in text(b), b
        assert not fields["lines"], fields
        assert text(raw).startswith("lea rcx, [rcx+") and raw["lines"][1]["rva"] == 0x1004, raw

    for setup in ("8d 49 08",        # truncates the address
                  "48 8d 4c 11 08",  # also depends on RDX
                  "48 8d 49 09",     # interior byte
                  "48 8d 49 1c",     # bit fields share this offset
                  "48 8d 49 28",     # nested fee does not begin an embedded object
                  "48 8d 49 2e"):    # interior of an array
        a, _, b, _ = caller(setup)
        assert "&bill" not in text(a)+text(b), (setup, a, b)


def check_pointer_bases(exe, root):
    from test_native_debug import metadata, with_elf
    from test_native_pdb import image, pdb

    path = root/"receiver.dll"
    symbols = path.with_suffix(".pdb")
    symbols.write_bytes(pdb())

    def pe(body):
        data = image(symbols)
        data[512:523] = bytes.fromhex(body).ljust(10, b"\x90")+b"\xc3"
        path.write_bytes(data)
        return run(exe, path, ["explain entry 1 1", "asm @1 2", "explain detail=full entry", "fields entry"])

    # This read spans two bit fields and the next member. Keep its full
    # width, its original byte address and the following call's own load.
    dispatch = "48 89 cb 48 8b 43 1c ff 50 08"
    page, raw, full, fields = pe(dispatch)
    assert text(page) == "rax=[bill+28]" and page["lines"][0]["rva"] == 0x1003
    assert "rax = mem64[bill+28];\ncall(mem64[rax+8]);" in text(full), full
    assert [r["rva"] for r in raw["lines"]] == [0x1003, 0x1007] and "[rbx+" in text(raw)
    assert "bill+0x1c read64" in text(fields) and "->" not in text(fields)
    # A newly loaded pointer, a partial write on one arm and a name
    # that could denote a register must keep their physical operands.
    assert "rcx = mem64[rax+28]" in text(pe("48 8b 41 1c 48 8b 48 1c ff d3")[2])
    assert "eax = mem32[rcx];" in text(pe("85 d2 74 02 b1 01 8b 01 ff d3")[2])
    assert text(pe("48 89 cb 8b 53 1c 89 53 1c")[0]) == "[bill+28]=edx=[bill+28]"
    # The machine index keeps its scale and is read before EDX changes.
    assert "edx = u16(mem16[bill+rdx*2+28])" in text(pe("0f b7 54 51 1c ff d7")[2])
    assert "edx = u16(mem16[rcx+rcx*2+28])" in text(pe("0f b7 54 49 1c ff d7")[2])
    indexed, raw, full, _ = pe("48 89 cb 0f b7 54 73 1c ff d7")
    assert text(indexed) == "call rdi [edx=u16([bill+rsi*2+28])]"
    assert text(raw).startswith("movzx edx") and "mem16[bill+rsi*2+28]" in text(full)
    update = text(pe("66 01 54 71 1c 31 c0 ff d3")[2])
    assert "mem16[bill+rsi*2+28] += dx;" in update and update.count("[bill") == 1, update
    symbols.write_bytes(pdb().replace(b"bill\0", b"r10d\0"))
    assert "rax = mem64[rbx+28];" in text(pe(dispatch)[2])

    path = root/"order.so"
    data = with_elf(metadata(0x401020, issue="range"))
    for off in (0x440, 0x540):
        struct.pack_into("<Q", data, off, 10)
    # The copied pointer is read before the write to its own low half.
    data[0x220:0x22a] = bytes.fromhex("48 89 f9 0f b7 49 02 ff d3 c3")
    path.write_bytes(data)
    view, = run(exe, path, ["explain detail=full 1020"])
    assert "call(rbx, ecx = u16(mem16[order+2]));" in text(view), view


def check_untyped_wrapper(exe, root):
    from test_native_pdb import image, pdb

    path = root/"wrapper.dll"
    symbols = path.with_suffix(".pdb")
    symbols.write_bytes(pdb())

    def caller(setup, tail="31 d2 c3"):
        # 1040 has runtime bounds but no PDB procedure. Its direct
        # target at 1020 has a complete post(Invoice*, u32) declaration.
        data = image(symbols)
        prefix = bytes.fromhex(setup)
        call = b"\xe8"+struct.pack("<i", 0x1020-0x1040-len(prefix)-5)
        code = prefix+call+bytes.fromhex(tail)
        table = struct.unpack_from("<I", data, 0x98+240+40+20)[0]
        assert len(code) <= 16 and struct.unpack_from("<I", data, table+4*12)[0] == 0x1040
        struct.pack_into("<I", data, table+4*12+4, 0x1040+len(code))
        data[576:576+len(code)] = code
        path.write_bytes(data)
        return run(exe, path, ["explain 1040", "explain detail=full 1040"])

    setup = "89 da 48 89 e9"
    a, b = caller(setup)
    assert "+0x1020 -> post(rbp,ebx)" in text(a) and "post(rbp, ebx);" in text(b), (a, b)
    first, raw = run(exe, path, ["explain detail=full 1040 1", "asm @1 3"])
    assert first["lines"][0]["rva"] == 0x1040
    assert [v["rva"] for v in raw["lines"]] == [0x1040, 0x1042, 0x1045]
    assert "post(rbp, entry.ecx);" in text(caller("89 cb "+setup)[1])
    # A separate store leaves both register writes visible. The caller
    # still has no signature, so every typed argument needs its own write.
    _, bound = caller(setup+" 89 07")
    assert "mem32[rdi] = eax;\npost(rcx, edx);" in text(bound), bound
    for prefix in ("48 89 e9", "89 da 89 e9"):
        assert "call(sub_1020);" in text(caller(prefix+" 89 07")[1])
    # The untyped caller can still expose RDX as a secondary result.
    assert "post(rbp, edx = ebx);" in text(caller(setup, "c3")[1])
    for code in ("48 89 d9", "89 da 89 e9", setup+" 45 31 c0"):
        # Missing amount, truncated pointer, or an extra register.
        assert "call(sub_1020," in text(caller(code)[1]), code
    symbols.write_bytes(pdb(age=4))
    assert "call(sub_1020," in text(caller(setup)[1])


def check_jump_setup(exe, root):
    path = root/"jump.dll"

    def pe(prefix="", target=0x1000, note=""):
        setup = bytes.fromhex(prefix+" ba 07000000 b9 09000000")
        body = setup+b"\xe9"+struct.pack("<i", target-0x1010-len(setup)-5)
        path.write_bytes(program([bytes.fromhex("8d 04 11 c3"), body])[0])
        return run(exe, path, ["explain 1010", "explain detail=full 1010"], note)

    brief, full = pe()
    assert text(brief) == "jmp +0x1000 [edx=7,ecx=9]", brief
    assert text(full) == "jump_to(image+0x1000, edx = 7, ecx = 9);", full
    page, raw, refs, calls = run(exe, path, ["explain detail=full 1010 1", "asm @1 3", "xref 1000", "calls 1010"])
    assert page["lines"][0]["rva"] == 0x1010
    assert [v["rva"] for v in raw["lines"]] == [0x1010, 0x1015, 0x101a]
    assert text(refs) == "jump" and refs["lines"][0]["rva"] == 0x101a
    assert calls["lines"] == [{"rva": 0x101a, "at": "0x101a", "text": "tail +0x1000"}], calls
    physical, = run(exe, path, ["calls direct:1010"])
    assert not physical["lines"], physical

    # The outgoing stack slot stays separate. A detached branch still
    # owns the grouped assignments, even if they fill the entire arm.
    assert text(pe("c7 44 24 28 03000000")[1]) == "mem32[rsp+40] = 3;\n"+text(full)
    guarded = text(pe("85 c0 75 01 c3")[0])
    assert "if (eax)" in guarded and text(brief) in guarded and guarded.endswith("ret"), guarded
    # Never hide an incoming branch, an interior destination or a note.
    assert "jump_to(image+0x1000);" in text(pe("85 c0 75 05")[1])
    assert "jump_to(image+0x1001);" in text(pe(target=0x1001)[1])
    marked = text(pe(note="1015 ; discount\n")[1])
    assert "ecx = 9; // discount" in marked and "jump_to(image+0x1000);" in marked, marked

    path = root/"jump.so"
    data = elf()
    setup = bytes.fromhex("be 07000000 bf 09000000")
    body = setup+b"\xe9"+struct.pack("<i", 0x20-len(setup)-5)
    data[0x200:0x200+len(body)] = body
    data[0x220:0x224] = bytes.fromhex("8d 04 37 c3")
    for off in (0x428, 0x528):
        struct.pack_into("<Q", data, off, len(body))
    path.write_bytes(data)
    brief, full = run(exe, path, ["explain 1000", "explain detail=full 1000"])
    assert text(brief) == "jmp add_tax [esi=7,edi=9]", brief
    assert text(full) == "jump_to(add_tax, esi = 7, edi = 9);", full


def check_prepared_inputs(exe, root):
    from test_native_pdb import image, pdb

    path = root/"prepared.dll"
    symbols = path.with_suffix(".pdb")
    symbols.write_bytes(pdb())

    def call(setup, tail="", note=""):
        data = image(symbols)
        head = bytes.fromhex(setup)
        direct = b"\xe8"+struct.pack("<i", 0x1020-0x11b0-len(head)-5)
        body = head+direct+bytes.fromhex(tail)
        data[0x3b0:0x3bf] = body.ljust(14, b"\x90")+b"\xc3"
        path.write_bytes(data)
        return run(exe, path, ["explain 11b0", "explain detail=full 11b0"], note)

    # The store stays between setting the two arguments and calling post.
    setup = "48 89 d9 89 fa 89 07"
    brief, full = call("89 d0 "+setup)
    assert "[rdi]=cents\n+0x1020 -> post(rcx,edx)" in text(brief), brief
    assert "rcx = rbx;\nedx = edi;\nmem32[rdi] = cents;\npost(rcx, edx);" in text(full)
    at = text(brief).splitlines().index("+0x1020 -> post(rcx,edx)")
    page, raw = run(exe, path, [f"explain 11b0 1 {at}", "asm @1 1"])
    assert page["lines"][0]["rva"] == 0x11b9 and text(raw).startswith("call ")
    for bad in ("89 d9 89 fa 89 07", "48 89 d9 48 89 fa 89 07",  # wrong widths
                "48 89 d9 89 fa b1 01 89 07",                    # CL overwritten
                "48 89 d9 75 02 89 fa 89 07"):                   # second entry
        assert "call(sub_1020);" in text(call(bad)[1]), bad
    brief, full = call(setup, "89 c3")
    assert "ebx=sub_1020(rcx,edx).eax" in text(brief), brief
    assert "call(sub_1020);\nebx = eax;" in text(full), full
    assert "keep amount\ncall(sub_1020);" in text(call(setup, note="11b5 ; keep amount\n")[1])


def check_observed_inputs(exe, root):
    path = root/"observed-inputs.dll"

    def inspect(setup, body="89 c8 c3", name="_Z3feeii", result="", before="", after=""):
        # 1000 is the image entry. The ordinary callee at 1010 has a
        # distinct routine extent and an optional exact COFF symbol.
        prefix = bytearray.fromhex("48 83 ec 28 " + before)
        if before:
            prefix += b"\xe8" + struct.pack("<i", 0x1060-0x1020-len(prefix)-5)
        prefix += bytes.fromhex(setup)
        prefix += b"\xe8" + struct.pack("<i", 0x1010-0x1020-len(prefix)-5)
        if after:
            prefix += bytes.fromhex(after)
            prefix += b"\xe8" + struct.pack("<i", 0x1010-0x1020-len(prefix)-5)
        caller = prefix + bytes.fromhex(result + " 31 d2 48 83 c4 28 c3")
        assert len(caller) <= 64
        data, locations = program([b"\xc3", bytes.fromhex(body), caller.ljust(64, b"\xcc"),
                                   bytes.fromhex("ba 29000000 b8 03000000 c3")])
        assert locations == [0x1000, 0x1010, 0x1020, 0x1060]
        if name:
            struct.pack_into("<II", data, 0x8c, len(data), 1)
            encoded = name.encode()
            spelling = b""
            if len(encoded) > 8:
                spelling = encoded + b"\0"
                encoded = struct.pack("<II", 0, 4)
            data += struct.pack("<8sIhHBBI", encoded, 16, 1, 0x20, 2, 0, 4 + len(spelling)) + spelling
        path.write_bytes(data)
        return tuple(map(text, run(exe, path, ["explain 1020 40", "explain detail=full 1020 40"])))

    # The second encoded slot is unused in the callee. Both arms must
    # explicitly prepare it, even if only one arm is rendered as a row.
    test = "85 c0 74 07 ba 07000000 eb 05 "
    good, full = inspect(test + "ba 08000000 b9 09000000")
    assert "fee(9,edx) /* +0x1010 */" in good and "edx=(eax ? 7 : 8)" in good, good
    assert "edx = 7;" in full and "edx = 8;" in full and "call(_Z3feeii, ecx = 9);" in full, full
    bad, _ = inspect(test + "0f 1f 44 00 00 b9 09000000")
    assert "call +0x1010 -> fee [ecx=9]" in bad and "fee(" not in bad, bad
    same, _ = inspect(test + "ba 07000000 b9 09000000")
    assert "fee(9,7)" in same, same

    narrow, _ = inspect("b2 07 b9 09000000", name="_Z3feeia")
    assert "fee(9,dl=7)" in narrow, narrow
    high, _ = inspect("b6 07 b9 09000000", name="_Z3feeia")
    assert "dh=7" in high and "fee(" not in high, high

    # RDX set before the other call or implicitly overwritten by CDQ
    # cannot establish preparation. MOV from its result is new evidence.
    for args in (dict(setup="b9 09000000", before="ba 07000000"),
                 dict(setup="ba 07000000 99 b9 09000000")):
        brief, _ = inspect(**args)
        assert "call +0x1010 -> fee" in brief and "fee(" not in brief, brief
    fresh, _ = inspect("89 c2 b9 09000000", before="90")
    assert "fee(9,eax)" in fresh, fresh
    tested, _ = inspect("ba 07000000 85 d2 b9 09000000")
    assert "fee(9,7)" in tested, tested
    repeat, _ = inspect("ba 07000000 b9 09000000", after="b9 0a000000")
    assert repeat.count("fee(") == 1 and "call +0x1010 -> fee" in repeat, repeat

    # A nested name can describe a static function or an instance method.
    # RDX may be an unread argument even when it supplied RCX's address.
    receiver = "_ZN4Bill8subtotalEPi"
    deref = "8b 01 c3"
    joined_pointers = "48 8d 54 24 10 48 8d 4a 08"
    ambiguous, _ = inspect(joined_pointers, body=deref, name=receiver)
    assert "rdx=rsp+16" in ambiguous and "rcx=rdx+8" in ambiguous and "subtotal(" not in ambiguous, ambiguous
    independent, _ = inspect(joined_pointers, body=deref, name="_Z8subtotalPi")
    assert "subtotal(" in independent, independent
    for earlier in ("", joined_pointers):
        one_slot, _ = inspect("48 8d 4c 24 18", body=deref, name=receiver, before=earlier)
        assert "Bill::subtotal(" in one_slot, one_slot

    # The three physical reads match only one layout. A subsequent
    # indirect tail transfer does not create an alternative receiver.
    indirect_tail = "8b 01 03 02 44 01 c0 48 8b 41 08 ff e0"
    scratch = "4d 89 d9 49 8d 49 08 48 89 da 45 89 d0"
    for name in ("?subtotal@Bill@@QEAAHPEAHH@Z", "_ZN4Bill8subtotalEPii"):
        encoded, _ = inspect(scratch, body=indirect_tail, name=name)
        assert "r9=r11" in encoded and "Bill::subtotal(r9+8," in encoded, encoded

    # Gaps in positive target observations do not create prefix slots.
    gap, _ = inspect("b9 09000000", body="89 d0 c3", name="")
    assert "call +0x1010 [ecx=9]" in gap and "[in edx]" not in gap and "sub_1010(" not in gap, gap
    narrow_gap, _ = inspect("b9 09000000", body="0f b6 c2 c3", name="")
    assert "[in dl]" in narrow_gap and "sub_1010(" not in narrow_gap, narrow_gap
    # A shared setup can be reached without executing the first call
    # to this callee. Keep its distinct low-width read at the join.
    for load, reg in (("0f b6 c2", "dl"), ("0f b7 c2", "dx"), ("89 d0", "")):
        for prefix in ("", "45 85 c0 74 0a "):
            body, _ = inspect(prefix+"b9 07000000", body=load+" c3", name="", after="b9 09000000")
            suffix = f" [in {reg}]" if prefix and reg else ""
            assert any(line.endswith("call +0x1010 [ecx=9]"+suffix) for line in body.splitlines()), body
            assert "sub_1010(" not in body, body
    wider_read, _ = inspect("41 b0 01", body="44 89 c0 c3", name="")
    assert "[r8b=1] [in r8d]" in wider_read, wider_read
    # Dword assignments already establish the enclosing register, even
    # when the target reads its full width. A partial word does not.
    for setup, value in (("31 d2", 0), ("ba 07000000", 7)):
        wide, _ = inspect(setup + " b9 09000000", body="48 89 d0 c3", name="")
        assert f"call +0x1010 [edx={value},ecx=9]" in wide and "[in rdx" not in wide, wide
    word_only, _ = inspect("66 ba 0700 b9 09000000", body="48 89 d0 c3", name="")
    assert "dx=7" in word_only and "[in rdx" in word_only, word_only
    for extra in ("f3 0f 10 4b 08", "c7 44 24 20 07000000", "41 b8 07000000",
                  "85 c0 74 05 f3 0f 10 4b 08"):
        unmatched, _ = inspect(extra + " b9 09000000", name="")
        assert "call +0x1010" in unmatched and "sub_1010(" not in unmatched, unmatched
    for disp in ("20", "28"):
        stack = f"48 8d 4c 24 {disp} 48 89 44 24 {disp} ba 03000000"
        local, full = inspect(stack, body="8b 01 01 d0 c3", name="")
        assert "sub_1010(" in local and "rax" in local and "mem64[rsp+" in full, (local, full)

    # A constant can span a store or pass through a copy. Keep unrelated
    # stores, live physical writes, low-half truncation and other reads.
    late, full = inspect("ba 07000000 89 43 08 b9 09000000", body="8d 04 11 c3")
    assert "[rbx+8]=eax" in late and "fee(9,7)" in late and "edx = 7;" in full, (late, full)
    live, _ = inspect("41 ba 07000000 44 89 d2 b9 09000000", body="8d 04 11 c3", result="89 d6")
    assert "fee(9,edx=7)" in live and "esi=edx" in live, live
    truncated, _ = inspect("49 ba 1122334455667788 44 89 d2 b9 09000000", body="8d 04 11 c3")
    assert "fee(9,0x44332211)" in truncated, truncated
    unknown, _ = inspect("8b 53 08 83 e2 00 b9 09000000", body="8d 04 11 c3")
    assert "[rbx+8]" in unknown, unknown
    clobbered, _ = inspect("b9 09000000", before="ba 07000000", body="8d 04 11 c3")
    assert "fee(9,edx)" in clobbered, clobbered

    word = "0f b7 c2 01 c8 c3"
    for name in ("_Z3feeii", ""):
        # Reading only DX is compatible with a complete EDX argument.
        # Its high bits are still part of the original submitted value.
        for source, value in (("ffffffff", "-1"), ("00000080", "0x80000000")):
            early, _ = inspect(f"ba {source} b9 09000000", body=word, name=name)
            late, full = inspect(f"ba {source} b9 09000000 89 43 08", body=word, name=name)
            title = "fee" if name else "sub_1010"
            early_bits = set((value, "0xffffffff")) if value=="-1" else {value, "-0x80000000"}
            assert any(f"{title}(9,{n})" in early for n in early_bits), early
            assert f"{title}(9,0x{'ffffffff' if value=='-1' else '80000000'})" in late, late
            assert "mem32[rbx+8] = eax;" in full, full
    partial, _ = inspect("66 ba ffff b9 09000000", body=word)
    assert "call +0x1010 -> fee [dx=-1,ecx=9]" in partial and "fee(" not in partial, partial
    for extension, value in (("be", "i8(r10b)"), ("b6", "u8(r10b)")):
        converted, _ = inspect(f"41 b2 80 41 0f {extension} d2 b9 09000000", body=word)
        assert "r10b=-128" in converted and f"fee(9,{value})" in converted, converted
    for name in ("_Z3feeis", "_Z3feeit"):
        # The encoding declares a word input. Display the same low bits
        # without borrowing signedness from the way the body reads it.
        retained, _ = inspect("ba ffffffff b9 09000000", body=word, name=name, result="89 d6")
        assert "edx=-1" in retained and "fee(9,0xffff)" in retained, retained

    # Both memory observations stay in execution order even though the
    # target reads them in the opposite ABI position order.
    brief, full = inspect("8b 53 08 8b 4b 04", body="8d 04 11 c3", name="")
    assert "edx=[rbx+8]; ecx=[rbx+4]; sub_1010(ecx,edx)" in brief, brief
    assert full.index("mem32[rbx+8]") < full.index("mem32[rbx+4]"), full

    # Independent live writes can appear in ABI order inside the call.
    # A source overwritten by the next setter needs the original order.
    for moves, expected in (("89 fa 89 d9", "sub_1010(ecx=ebx,edx=edi)"),
                            ("89 ca b9 09000000", "edx=entry.ecx; ecx=9; sub_1010(9,edx)")):
        brief, _ = inspect(moves, body="8d 04 11 c3", name="", result="01 c8 01 d0")
        assert expected in brief and "eax+=ecx" in brief and "eax+=edx" in brief, brief

    # An integer result test uses the exact post-call register width.
    # Page the compact row in a cold lookup and reopen the physical data.
    prog = "89 fa 6b d2 03 83 c2 05 b9 09000000"
    named, _ = inspect(prog, body="8d 04 11 c3", result="89 c6")
    short, full = inspect(prog, body="8d 04 11 c3", name="", result="89 c6")
    assert "esi=fee(9,u32((edi * 3) + 5)).eax /* +0x1010 */" in named, named
    line = "esi=sub_1010(9,u32((edi * 3) + 5)).eax"
    assert line in short and "esi = eax;" in full, (short, full)
    at = short.splitlines().index(line)
    page, assembly, again, wide = run(exe, path, [f"explain 1020 1 {at}", "asm @1 5",
                                                  "explain 1020 40", "explain detail=full 1020 40"])
    assert text(page) == line and text(again) == short and text(wide) == full
    assert [a["text"].split()[0] for a in assembly["lines"]] == ["mov", "imul", "add", "mov", "call"], assembly

    # Pure transfers can supply a call across an independent store. The
    # original statements are still present in the expanded view.
    pair = "48 8d 04 11 c3"
    moves = "48 89 fa 48 8d 4b 18"
    short, full = inspect(moves+" 89 43 08", body=pair, name="")
    invocation = "sub_1010(rbx+24,rdi)"
    assert "[rbx+8]=eax\n" + invocation in short and "rdx=rdi" not in short, short
    assert "rdx = rdi;\nrcx = rbx+24;\nmem32[rbx+8] = eax;" in full, full
    at = short.splitlines().index(invocation)
    page, assembly, again = run(exe, path, [f"explain 1020 1 {at}", "asm @1 1", "explain 1020 40"])
    assert text(page) == invocation and text(again) == short
    assert page["lines"][0]["rva"] == assembly["lines"][0]["rva"] == 0x102e and text(assembly).startswith("call ")
    for sequence, result in ((moves+" 48 89 53 08", ""), (moves+" bf 07000000 89 43 08", ""),
                             (moves+" 8b 43 08 89 43 10", ""), (moves+" 89 43 08", "48 89 d6"),
                             ("85 c0 74 03 " + moves+" 89 43 08", "")):
        blocked, _ = inspect(sequence, body=pair, name="", result=result)
        assert "rdx=rdi" in blocked and invocation not in blocked, blocked

    def unfinished(name=True, distance=10, inner="8d 04 11 c3", other="ff e0", before_test=""):
        prefix = bytes.fromhex("48 83 ec 28 " + before_test + " 85 c0 75") + bytes([distance])
        caller = prefix+b"\xe8"+struct.pack("<i", 0x1010-0x1020-len(prefix)-5)
        caller += bytes.fromhex("48 83 c4 28 c3 48 83 c4 28 " + other)
        data, _ = program([b"\xc3", bytes.fromhex(inner), caller])
        if name:
            struct.pack_into("<II", data, 0x8c, len(data), 1)
            if name is True:
                data += struct.pack("<8sIhHBBI", b"_Z3feeii", 16, 1, 0x20, 2, 0, 4)
            else:
                data += struct.pack("<IIIhHBBI", 0, 4, 16, 1, 0x20, 2, 0, 5+len(name)) + name + b"\0"
        path.write_bytes(data)
        return run(exe, path, ["explain 1020 40", "explain detail=full 1020 40", "asm func:1020 40"])

    # An opaque exit on the other arm leaves the caller incomplete, but
    # this direct CALL still has the callee's exact observed layout.
    brief, full, raw = unfinished()
    line = "fee(ecx,edx) /* +0x1010 */"
    assert line in text(brief) and "partial" in brief["scope"], brief
    assert "call(_Z3feeii);" in text(full) and any(item["rva"]==0x1028 for item in raw["lines"]), (full, raw)
    offset = next(i for i, row in enumerate(text(brief).splitlines()) if line in row)
    page, again = run(exe, path, [f"explain 1020 1 {offset}", "explain 1020 40"])
    assert line in text(page) and text(again)==text(brief), (page, again)
    anonymous, full, raw = unfinished(False)
    assert "sub_1010(ecx,edx)" in text(anonymous) and "partial" in anonymous["scope"], anonymous
    assert "call(sub_1010);" in text(full) and any(row["rva"]==0x1028 for row in raw["lines"]), (full, raw)
    # Both declared slots are read. A possible receiver would shift a
    # parameter to R8, which is killed at entry. Never invent a value for
    # the caller's registers across its unknown branch.
    nested = b"_ZN4Bill3feeEii"
    killed = "45 31 c0 8d 04 11 c3"
    partial, _, _ = unfinished(nested, inner=killed)
    assert "Bill::fee(ecx,edx)" in text(partial) and "partial" in partial["scope"], partial
    for first, _, _ in (unfinished(nested), unfinished(nested, inner=killed, before_test="41 b8 07000000")):
        assert "Bill::fee(" not in text(first), first
    # Four consumed slots with a fixed receiver can still be displayed
    # across an unrelated open exit. A fifth stack input or an optional
    # receiver would make that interpretation ambiguous.
    fixed = b"_ZNK4Bill3feeEiii"
    four = "8b 01 01 d0 44 01 c0 44 01 c8 ff e0"
    complete, _, _ = unfinished(fixed, inner=four)
    assert "Bill::fee(rcx,edx,r8d,r9d)" in text(complete), complete
    for first, _, _ in (unfinished(fixed, inner=four, before_test="89 44 24 20"),
                         unfinished(b"_ZN4Bill3feeEPiiii", inner=four)):
        assert "Bill::fee(" not in text(first), first
    for first, _, _ in (unfinished(False, distance=1), unfinished(distance=1),
                         unfinished(inner="89 c8 c3"), unfinished(False, inner="8d 04 11 ff e0"),
                         unfinished(False, before_test="41 b8 07000000")):
        assert "fee(" not in text(first) and "sub_1010(" not in text(first), first

    # A final breakpoint leaves the function partial but has no unseen
    # path back into the call. The physical inputs can still be checked.
    terminal, full, raw = unfinished(False, other="cc")
    assert "sub_1010(ecx,edx)" in text(terminal) and "interrupt transfer" in terminal["scope"], terminal
    assert "call(sub_1010);" in text(full) and "int3" in text(raw), (full, raw)
    # A breakpoint whose continuation was not decoded, and an extra
    # prepared slot before a known breakpoint, both keep physical evidence.
    for first, _, _ in (unfinished(False, other="cc c3"), unfinished(False, other="cc", before_test="41 b8 07000000")):
        assert "call +0x1010" in text(first) and "sub_1010(" not in text(first), first


def check_padded_call_extent(exe, root):
    path = root/"padded-call-extent.dll"
    name = b"_ZN4Bill8subtotalEiiii"
    caller, target = 0x1020, 0x1010

    def fixture(gap="", neighbor="89 d0 c3", extra="", entry=False, cut=False, last="66 90", intervening=False):
        body = bytearray.fromhex("48 83 ec 38 85 c0 75 00 " + extra)
        if intervening:
            body += b"\xe8"+struct.pack("<i",0x1000-caller-len(body)-5)
        if entry:
            body += bytes.fromhex("85 db 74 03")
        body += bytes.fromhex("89 43 08")
        call = caller+len(body)
        body += b"\xe8"+struct.pack("<i",target-call-5)
        body += bytes.fromhex("48 83 c4 38 c3")
        body[7] = len(body)-8
        body += b"\xe8"+struct.pack("<i",0x1000-caller-len(body)-5)
        body += bytes.fromhex(last)
        data, entries = program([b"\xc3",bytes.fromhex("8d 04 11 44 01 c0 44 01 c8 c3"),
                                 body,bytes.fromhex(neighbor)])
        assert entries[:3] == [0x1000,target,caller]
        end = caller+len(body)
        room = entries[3]-end
        fill = bytes.fromhex(gap)
        assert len(fill) <= room
        start = 0x200+end-0x1000
        data[start:start+room] = fill.ljust(room,b"\x90")
        if cut:
            struct.pack_into("<I",data,0x98+240+8,end-0x1000)
        struct.pack_into("<II",data,0x8c,len(data),1)
        data += struct.pack("<IIIhHBBI",0,4,target-0x1000,1,0x20,2,0,5+len(name))+name+b"\0"
        path.write_bytes(data)
        return call,end

    line = "Bill::subtotal(ecx,edx,r8d,r9d) /* +0x1010 */"
    for gap,last in (("","66 90"),("0f 1f 00","90")):
        call,end = fixture(gap=gap,last=last)
        brief,full = run(exe,path,["explain 1020 40","explain detail=full 1020 40"])
        assert "extent ends at fall-through" in brief["scope"] and line in text(brief), brief
        assert f"falls through to +0x{end:x}" in text(brief) and "eax=edx" not in text(brief), brief
        assert "mem32[rbx+8] = eax;" in text(full) and "call(_ZN4Bill8subtotalEiiii);" in text(full), full
        offset = text(brief).splitlines().index(line)
        cold,raw,again = run(exe,path,[f"explain 1020 1 {offset}","asm @1 1","explain 1020 40"])
        assert text(cold)==line and text(again)==text(brief), (cold,again)
        assert raw["lines"][0]["rva"]==cold["lines"][0]["rva"]==call and text(raw).startswith("call "), raw

    for options in (dict(gap="eb e5"),dict(gap="ff e0"),dict(neighbor="eb f0"),dict(entry=True),dict(cut=True),
                    dict(extra="48 83 c4 20"),dict(extra="c6 44 24 21 07")):
        call,_ = fixture(**options)
        brief,raw = run(exe,path,["explain 1020 40","asm func:1020 40"])
        assert "partial" in brief["scope"] and line not in text(brief), (options,brief)
        assert any(row["rva"]==call and row["text"].startswith("call ") for row in raw["lines"]), (options,raw)

    memory = "48 8b 43 18 48 8b 7b 20 4c 8b 63 28 48 89 73 10 48 89 7b 18 4c 89 63 20 "
    fixture(extra=memory+"ba 27000000 45 31 c0 41 b9 ffffffff")
    brief,full = run(exe,path,["explain 1020 40","explain detail=full 1020 40"])
    assert all(value in text(brief) for value in ("edx=39","r8d=0","r9d=-1")), brief
    assert "Bill::subtotal(ecx,39,0,0xffffffff)" in text(brief), brief
    assert "edx = 39;" in text(full) and "r9d = -1;" in text(full), full

    for extra,intervening in (("85 db 74 03 89 4b 04",False),  # two entries into the local sequence
                              ("b2 28",False),                # narrower replacement
                              ("99",False),                   # implicit EDX replacement
                              ("",True)):                     # intervening call
        fixture(extra=memory+"ba 27000000 "+extra,intervening=intervening)
        brief, = run(exe,path,["explain 1020 40"])
        assert "edx=39" in text(brief) and line in text(brief), (extra,brief)


def check_predecessor_preparation_budget(exe, root):
    path = root/"branch-preparation.dll"
    target,caller = 0x1010,0x1020

    def fixture(extra="", stack=False, following=0, encoded=True):
        label = b"_ZN4Bill8subtotalEiiii" if stack else b"_ZN4Bill8subtotalEPi"
        if not encoded:
            label = b"subtotal"
        callee = bytes.fromhex("8d 04 11 44 01 c0 44 01 c8 c3" if stack else "31 d2 8b 01 c3")
        body = bytearray.fromhex("48 83 ec 38")
        for i,condition in enumerate(bytes.fromhex("c0 db f6")):
            first = bytes.fromhex("41 bb 13000000")
            second = bytes.fromhex("41 bb 29000000" + (" "+extra if i==2 else ""))
            body += bytes([0x85,condition,0x74,len(first)+2])+first+bytes([0xeb,len(second)])+second
        body += bytes.fromhex("48 8b 4b 08 89 43 0c")
        call = caller+len(body)
        body += b"\xe8"+struct.pack("<i",target-call-5)
        for _ in range(following):
            body += bytes.fromhex("48 89 d9")
            body += b"\xe8"+struct.pack("<i",target-caller-len(body)-5)
        body += bytes.fromhex("48 83 c4 38 c3")
        data,entries = program([b"\xc3",callee,body,b"\xc3"])
        assert entries[:3]==[0x1000,target,caller]
        struct.pack_into("<II",data,0x8c,len(data),1)
        data += struct.pack("<IIIhHBBI",0,4,0x10,1,0x20,2,0,5+len(label))+label+b"\0"
        path.write_bytes(data)
        return call

    line = "Bill::subtotal(rcx) /* +0x1010 */"
    for extra in ("","49 89 f8"):  # R8 is outside the alternative two-slot layout
        call = fixture(extra)
        brief,expanded,transfers = run(exe,path,["explain 1020 40","explain detail=full 1020 40","calls 1020"])
        assert line in text(brief) and "mem32[rbx+12] = eax;" in text(expanded), (brief,expanded)
        assert "call(_ZN4Bill8subtotalEPi);" in text(expanded) and transfers["lines"][0]["rva"]==call, transfers
        offset = text(brief).splitlines().index(line)
        cold,raw,again = run(exe,path,[f"explain 1020 1 {offset}","asm @1 1","explain 1020 40"])
        assert text(cold)==line and text(again)==text(brief), (cold,again)
        assert cold["lines"][0]["rva"]==raw["lines"][0]["rva"]==call and text(raw).startswith("call "), raw

    # Keeping the width of an extra write and the true outgoing stack
    # store prevents independent predecessor paths from closing the call.
    for extra,stack in (("48 89 fa",False),("ba 37000000",False),("b2 37",False),("c7 44 24 20 37000000",True)):
        fixture(extra,stack)
        brief, = run(exe,path,["explain 1020 40"])
        assert "call +0x1010 -> Bill::subtotal" in text(brief) and "subtotal(" not in text(brief), brief

    # Formerly 42 later candidates reserved the entire remaining budget.
    # The first call keeps its proof or its conflict independently of them.
    for extra in ("", "ba 37000000"):
        call = fixture(extra, following=42)
        brief, focus = run(exe,path,["explain 1020 256", f"explain call:rva:{call:x}"])
        for answer in (brief, focus):
            assert (line in text(answer)) == (not extra), answer
            assert ("call +0x1010 -> Bill::subtotal" in text(answer)) == bool(extra), answer
        assert text(brief).count("subtotal(rbx) /* +0x1010 */")==42, brief

    # An unencoded callee can use the same work, but all incoming
    # paths must exclude both a spare GPR and an outgoing stack slot.
    for extra in ("", "48 89 fa", "c7 44 24 20 37000000"):
        for following in (0, 50):
            fixture(extra, following=following, encoded=False)
            brief, = run(exe, path, ["explain 1020 80"])
            assert ("subtotal(rcx)" in text(brief)) == (not extra), brief


def check_indexed_call_evidence(exe, root):
    from test_native_debug import metadata, with_pe

    path = root/"indexed-call.dll"
    base, caller, target, startup = 0x140000000, 0x1000, 0x1020, 0x1040
    original = metadata(base + startup, coverage="pc")
    original[".debug_abbrev"] = original[".debug_abbrev"][:-1] + bytes.fromhex(
        "1f 11 01 00 00 20 11 00 11 01 12 06 00 00 00")
    startup_unit = original[".debug_info"]
    assembly_unit = struct.pack("<HIBBQI",4,0,8,32,base+startup,9)
    assembly_unit = struct.pack("<I",len(assembly_unit)) + assembly_unit
    type_unit = struct.pack("<HIB", 4, 0, 8) + bytes.fromhex("1f 02 04 07 00")
    type_unit = struct.pack("<I", len(type_unit)) + type_unit
    target_unit = metadata(base + target, coverage="pc")[".debug_info"]
    partial_unit = bytearray(target_unit)
    struct.pack_into("<I",partial_unit,20,16)  # root range [target,target+16)

    def coverage(offset, entry):
        return struct.pack("<IHIBB4xQQQQ", 44, 2, offset, 8, 0, base + entry, 9, 0, 0)

    indexed_startup = coverage(0, startup)
    indexed_target = coverage(len(startup_unit), target)
    empty = struct.pack("<IHIBB4xQQ", 28, 2, len(startup_unit), 8, 0, 0, 0)
    before = bytes.fromhex("48 83 ec 28 ba 27000000")
    ip = caller + len(before)
    code = before + b"\xe8" + struct.pack("<i", target - ip - 5) + bytes.fromhex("83 c0 13 48 83 c4 28 c3")
    leaf = bytes.fromhex("8d 41 07 c3")

    def explain(info, ranges, typed=False):
        sections = {**original, ".debug_info": info}
        if ranges is not None:
            sections[".debug_aranges"] = ranges
        data = with_pe(sections)
        callee = bytes.fromhex("48 8b 41 08 0f b7 40 06 c3") if typed else leaf
        data[0x400:0x400+len(code)] = code
        data[0x420:0x420+len(callee)] = callee
        data[0x440:0x449] = b"\x90"*8 + b"\xc3"
        struct.pack_into("<II", data, 0x98 + 136, 0x2040, 36)
        for i, (start, size) in enumerate(((caller, len(code)), (target, len(callee)), (startup, 9))):
            struct.pack_into("<III", data, 0x640 + i*12, start, start + size, 0)
        table, = struct.unpack_from("<I", data, 0x8c)
        data[table:table] = struct.pack("<8sIhHBB", b"_Z3feeii", 0x20, 1, 0x20, 2, 0)
        struct.pack_into("<I", data, 0x90, 1)
        path.write_bytes(data)
        brief, raw, warm = run(exe, path, ["explain entry", "asm func:entry 30", "explain entry"])
        assert brief == warm and any(line["rva"] == ip and line["text"].startswith("call ") for line in raw["lines"])
        if typed:
            callee_view, = run(exe,path,[f"explain {target:x}"])
            assert "order->line->tax" in text(callee_view) and "DWARF" in callee_view["scope"], callee_view
        return text(brief)

    startup_only = explain(startup_unit, indexed_startup)
    assert "fee(ecx,edx=39) /* +0x1020 */" in startup_only, startup_only
    assert explain(assembly_unit,indexed_startup) == startup_only
    with_empty = explain(startup_unit + type_unit, indexed_startup + empty)
    assert with_empty == startup_only, with_empty
    assert explain(startup_unit + type_unit, None) == startup_only
    partial_index = indexed_startup + coverage(len(startup_unit), target+4)
    explain(startup_unit + partial_unit,partial_index,typed=True)
    for info, index in (
        (startup_unit + type_unit, indexed_startup),                   # missing coverage
        (startup_unit + type_unit, (indexed_startup + empty)[:-1]),    # truncated index
        (startup_unit + type_unit[:-1], indexed_startup + empty),      # truncated unit
        (startup_unit + target_unit, indexed_startup + indexed_target),  # actual conflicting declaration
        (startup_unit + partial_unit, partial_index),                 # incomplete CU index
        (startup_unit + target_unit, indexed_startup + coverage(len(startup_unit), startup+0x10)),  # mismatched CU index
        (startup_unit + target_unit, indexed_startup + empty),       # explicit empty set with real root coverage
        (startup_unit, indexed_startup + struct.pack("<IHIBB4xQQ", 28, 2, 0, 8, 0, 0, 0)),  # contradictory records
        (startup_unit + target_unit*2, indexed_startup + indexed_target +
         coverage(len(startup_unit) + len(target_unit), target)),      # overlapping indexed units
    ):
        blocked = explain(info, index)
        assert "fee(" not in blocked and "call" in blocked, blocked


def check_guarded_signature(exe, root):
    from test_native_pdb import image, pdb

    path = root / "guarded.dll"
    symbols = path.with_suffix(".pdb")
    symbols.write_bytes(pdb())

    def caller(target, setup="ba 07000000", entry=0x1020):
        data = image(symbols)
        code = bytes.fromhex(setup+" e8")+struct.pack("<i", entry-0x100a)+b"\xc3"
        data[512:523] = code
        at = 512+entry-0x1000
        body = bytes.fromhex(target)
        data[at:at+len(body)] = body
        path.write_bytes(data)
        return text(run(exe, path, ["explain detail=full entry"])[0])

    # post(Invoice*, u32) can test its pointer before using the amount.
    # Either successor may be the one with all declared inputs.
    for target in ("48 85 c9 74 03 89 51 08 c3", "48 85 c9 75 01 c3 89 51 08 c3"):
        full = caller(target)
        assert "post(bill, 7);" in full, full
        index = next(i for i, line in enumerate(full.splitlines()) if "post(" in line)
        first, raw = run(exe, path, [f"explain detail=full entry 1 {index}", "asm @1 2"])
        assert first["lines"][0]["rva"] == 0x1000
        assert [v["rva"] for v in raw["lines"]] == [0x1000, 0x1005]

    for target in ("85 c0 74 03 89 c8 c3 89 d0 c3",    # slots on separate arms
                   "85 c9 74 04 31 d2 89 d0 c3",       # overwritten before use
                   "85 c9 74 04 b2 01 89 d0 c3",       # partial write
                   "85 c9 74 03 89 51 08 44 89 c0 c3", # unexpected R8D read
                   "85 c9 74 03 89 51 08 41 ff e0",    # unexpected jump operand
                   "85 c9 74 01 8b 42 08 c3",          # target inside a load
                   "85 c9 74 07 89 51 08 c3",          # outside the function
                   "85 c9 74 fa 89 51 08 c3"):         # back edge
        full = caller(target)
        assert "post(" not in full and "edx = 7" in full, (target, full)

    # Under a matching automatic prototype, a positive ECX literal
    # determines the whole RCX. Never sign-extend a high bit by accident.
    assert "tier(16);" in caller("8b 41 04 c3", "b9 10000000", 0x1010)
    assert "tier(" not in caller("8b 41 04 c3", "b9 ffffffff", 0x1010)


def check_bound_results(exe, root):
    from test_native_pdb import image, pdb

    path = root/"rates.dll"
    symbols = path.with_suffix(".pdb")
    symbols.write_bytes(pdb())

    def caller(target, tail, setup="48 89 d9", target_body=None):
        data = image(symbols)
        if target_body is not None:
            body = bytes.fromhex(target_body)
            start = 512+target-0x1000
            data[start:start+len(body)] = body
        head = bytes.fromhex(setup)
        code = head+b"\xe8"+struct.pack("<i", target-0x11b0-len(head)-5)+bytes.fromhex(tail)
        at = 512+0x1b0
        data[at:at+len(code)] = code
        path.write_bytes(data)
        full, short = run(exe, path, ["explain detail=full 11b0", "explain 11b0"])
        return text(full), text(short)

    # A definite overwrite makes the physical copy unnecessary. Keep
    # a live RAX and never invent upper-half zeroing for a live EAX.
    full, short = caller(0x1010, "89 c2 31 c0 90 90 c3")
    assert "edx=tier(rbx)" in short and "tier(rbx);\nedx = eax;" in full, (short, full)
    assert "tier(rbx)\nedx=eax" in caller(0x1010, "89 c2 48 89 c1 90 c3")[1]
    assert "rdx=rax=code(rbx)" in caller(0x10e0, "48 89 c2 48 89 c1 c3")[1]
    assert "rdx=code(rbx)" in caller(0x10e0, "48 89 c2 31 c0 90 c3")[1]
    # A bool in AL cannot supply a test or copy of EAX. The AL test
    # must keep the call separate if either branch can still read RAX.
    tail = " 74 02 89 ca 31 c0 90 c3"
    assert "if (ready(bill) /* +0x1100 */)" in caller(0x1100, "84 c0"+tail, "")[1]
    assert "ready(bill)\nif (eax)" in caller(0x1100, "85 c0"+tail, "")[1]
    assert "ready(rbx)\nedx=eax" in caller(0x1100, "89 c2 31 c0 90 90 c3")[1]
    assert "ready(bill)\nif (al)" in caller(0x1100, "84 c0 74 02 89 ca 89 c2 90 c3", "")[1]
    # The target reads RCX and can forward the caller's name for that
    # value. The output still refers to EAX, without a declared result.
    full, short = caller(0x1040, "85 c0"+tail, "")
    assert "if (sub_1040(bill).eax)" in short and "call(sub_1040);" in full, (short, full)
    page, assembly, again = run(exe, path, ["explain 11b0 1 0", "asm @1 2", "explain 11b0"])
    assert page["lines"][0]["rva"] == 0x11b0 and text(page) == short.splitlines()[0]
    assert text(assembly).splitlines()[0].startswith("call ") and text(again) == short, (assembly, again)
    _, narrow = caller(0x1040, "85 c0"+tail, "", target_body="89 c8 c3")
    assert "if (sub_1040(ecx).eax)" in narrow and "bill" not in narrow, narrow
    codeview = pdb()
    old = struct.pack("<IIHB", 0x2009, 0x30, 1, 0)+b"narrow\0"
    assert codeview.count(old) == 1
    for type_id in (0x200b, 0xfffffff0):
        # The target remains unnamed. Its conflicting two-input
        # procedure or damaged type must block heuristic rebinding.
        new = struct.pack("<IIHB", type_id, 0x40, 1, 0)+b"narrow\0"
        symbols.write_bytes(codeview.replace(old,new))
        _, blocked = caller(0x1040, "85 c0"+tail, "", target_body="89 c8 c3")
        assert "call(+0x1040).eax" in blocked and "sub_1040(" not in blocked, blocked


def check_narrow_arguments(exe, root):
    from test_native_pdb import image, pdb, record

    path = root / "amount.dll"
    symbols = path.with_suffix(".pdb")

    def caller(setup, callee, width=0x20):
        # Change the CodeView argument list and the matching cents local.
        arguments = lambda tid: record(0x1201, struct.pack("<III", 2, 0x2007, tid))
        cents = lambda tid: record(0x113e, struct.pack("<IH", tid, 1)+b"cents\0")
        symbols.write_bytes(pdb().replace(arguments(0x75), arguments(width)).replace(cents(0x75), cents(width)))
        data = image(symbols)
        head = bytes.fromhex(setup)
        code = head+b"\xe8"+struct.pack("<i", 0x20-len(head)-5)+b"\xc3"
        data[512:512+len(code)] = code
        body = bytes.fromhex(callee)
        data[544:544+len(body)] = body
        path.write_bytes(data)
        full, short, raw = run(exe, path, ["explain detail=full entry", "explain entry", "asm func:entry"])
        return text(full), text(short), text(raw)

    # Even when the target is known, a low write does not define a
    # wider argument or clear any other bits. Preserve the assignment.
    byte = "88 51 14 c3"
    full, short, raw = caller("b2 07", byte)
    assert "post(bill, dl = 7);" in full and "post(bill,dl=7)" in short, (full, short)
    assert "mov dl" in raw and "mov edx" not in raw
    assert "post(bill, dx = 7);" in caller("66 ba 0700", "66 89 51 14 c3", 0x21)[0]
    assert "post(bill, edx = i8(al));" in caller("0f be d0", "0f be d2 89 51 14 c3", 0x10)[0]
    assert "post(bill, edx = u8(al));" in caller("0f b6 d0", byte)[0]
    for setup, callee in (("b6 07", byte),               # DH is not DL
                          ("b2 07", "88 71 14 c3"),     # high byte read
                          ("b2 07", "89 51 14 c3"),     # wider read
                          ("b2 07", "88 51 14 89 51 18 c3"),
                          ("b2 07", "88 51 14 8b 02 c3"),
                          ("66 ba 0700", byte),
                          ("ba ffffffff", byte)):
        full, _, _ = caller(setup, callee)
        assert "post(" not in full, (setup, callee, full)


def check_project_inputs(exe, root):
    from test_native_pdb import image, pdb

    path = root/"unit.dll"
    project = "1000 u32 unit(u8 cents)\n"
    byte = "0f b6 c1 c3"  # movzx eax,cl; ret

    def pe(setup="b1 07", target=byte, note=project, at=0x1000, call="", subsystem=3):
        head = bytes.fromhex("48 83 ec 28 "+setup)
        dest = bytes.fromhex(target)
        begin = 0x1000 + (len(dest)+15)//16*16
        transfer = bytes.fromhex(call) if call else b"\xe8"+struct.pack("<i", at-begin-len(head)-5)
        data, ips = program([dest, head+transfer+bytes.fromhex("48 83 c4 28 c3")])
        assert ips == [0x1000, begin]
        struct.pack_into("<H", data, 0x98+68, subsystem)
        path.write_bytes(data)
        return run(exe, path, [f"explain {begin:x} 1", "asm @1 2",
                               f"explain detail=full {begin:x} 50", f"calls {begin:x}"], note)

    brief, raw, full, calls = pe()
    assert text(brief) == "unit(cl=7)" and "unit(cl = 7);" in text(full), (brief, full)
    assert brief["lines"][0]["rva"] == 0x1014
    assert [line["rva"] for line in raw["lines"]] == [0x1014, 0x1016]
    assert "mov cl" in text(raw) and "call " in text(raw) and "1000 ; unit" in text(raw)
    assert calls["lines"][0]["rva"] == 0x1016
    assert text(pe("66 b9 2c01", "0f b7 c1 c3", project.replace("u8", "u16"))[0]) == "unit(cx=300)"
    assert text(pe("0f be c8", "0f be c1 c3", project.replace("u8", "i8"))[0]) == "unit(ecx=i8(al))"
    assert text(pe("b9 07000000")[0]) == "unit(ecx=7)"
    two = "1000 u32 unit(u32 price, u8 cents)\n"
    total = "1010 u32 invoice(u32 total)\n"
    body = "0f b6 c2 01 c8 c3"
    assert text(pe("b2 03", body, two+total)[0]) == "unit(total,dl=3)"
    assert "unit(" not in text(pe("b2 03", body, two)[2])  # no evidence for slot 1
    assert "unit(" not in text(pe("b2 03", body, two+total.replace("u32 total", "u64 total"))[2])
    for setup, target in (("", byte),                          # no setter
                          ("b5 07", byte),                     # CH, not CL
                          ("66 b9 0700", byte),                # wrong width
                          ("0f b6 cc", byte),                  # high-byte source
                          ("b9 ff000000", byte),               # outside common signed range
                          ("b1 07", "0f b6 c5 c3"),            # high-byte read
                          ("b1 07", "31 c9 "+byte),            # overwritten before use
                          ("b1 07", "0f b6 c1 01 c8 c3"),     # later reads ECX
                          ("b1 07", "0f b6 c1 8b 09 c3"),     # also used as address
                          ("b1 07", "0f b6 c1 01 d0 c3"),     # undeclared input
                          ("b1 07", "0f b6 c1 75 01 90 c3"),  # unproved successor
                          ("b1 07", "0f b6 c1 "+"90 "*16+"c3"),
                          ("b1 07", "81 e1 ff000000 89 c8 c3")):  # masked wide read
        answer = pe(setup, target)[2]
        assert "unit(" not in text(answer), (setup, target, answer)
    assert "unit(" not in text(pe(note=project+"1016 ; order\n")[2])
    assert "unit(" not in text(pe(subsystem=10)[2])
    assert "unit(" not in text(pe(target="90 "+byte, at=0x1001, note=project.replace("1000", "1001"))[2])
    assert "cl = 7;" in text(pe(call="ff d0")[2])

    # The same bytes have a conflicting PDB signature. A declaration
    # with the right low register alone cannot override that conflict.
    symbols = root/"price.pdb"
    data = image(symbols)
    data[512:520] = bytes.fromhex("b1 07 e8 19000000 c3")
    data[544:548] = bytes.fromhex(byte)
    path = symbols.with_suffix(".dll")
    path.write_bytes(data)
    note = "1020 u32 post(u8 cents)\n"
    assert "post(cl = 7);" in text(run(exe, path, ["explain detail=full 1000"], note)[0])
    symbols.write_bytes(pdb())
    assert "post(" not in text(run(exe, path, ["explain detail=full 1000"], note)[0])

    # SysV uses DIL, not CL. Preserve the caller's actual extension.
    path = root/"unit.so"
    data = elf()
    data[0x220:0x224] = bytes.fromhex("40 0f b6 c7")  # adjusted to five bytes below
    data[0x224] = 0xc3
    for off in (0x440, 0x540):
        struct.pack_into("<Q", data, off, 5)
    for reg, good in (("40 0f b6 ff", True), ("0f b6 c9", False)):
        head = bytes.fromhex(reg)
        body = head+b"\xe8"+struct.pack("<i", 0x20-len(head)-5)+b"\xc3"
        data[0x200:0x200+len(body)] = body
        path.write_bytes(data)
        answer = run(exe, path, ["explain detail=full 1000"], "1020 u32 add_tax(u8 cents)\n")[0]
        assert ("add_tax(edi = u8(dil));" in text(answer)) == good, answer

    # A declaration on the caller's first instruction is not an
    # interior label. Anchor the group at that same instruction.
    def invoice(note="1000 u32 invoice()\n", prefix="", alias=0, setup="bf 1b000000",
                target="40 0f b6 c7 c3", arg="u8", tail="c3"):
        data = elf()
        head = bytes.fromhex(prefix+setup)
        body = head+b"\xe8"+struct.pack("<i", 0x20-len(head)-5)+bytes.fromhex(tail)
        data[0x200:0x200+len(body)] = body
        callee = bytes.fromhex(target)
        data[0x220:0x220+len(callee)] = callee
        for table in (0x400, 0x500):
            struct.pack_into("<Q", data, table+40, len(body))
            struct.pack_into("<Q", data, table+64, len(callee))
        if alias:
            struct.pack_into("<QQ", data, 0x450, 0x400000+alias, len(body)-(alias-0x1000))
        path.write_bytes(data)
        return run(exe, path, ["explain 1000 1", "asm @1 2", "explain detail=full 1000"],
                   f"1020 u32 add_tax({arg} cents)\n"+note)

    brief, raw, full = invoice()
    assert text(brief) == "add_tax(edi=27)" and "add_tax(edi = 27);" in text(full), (brief, full)
    assert [line["rva"] for line in raw["lines"]] == [0x1000, 0x1005]
    for labels in ("1000 u32 invoice() ; origin\n", "1000 u32 quote()\n", "1000 invoice\n",
                   "1000 u32 invoice()\n1005 ; keep call\n", "1000 u32 invoice()\n1005 discount_call\n"):
        assert "add_tax(" not in text(invoice(labels)[2]), labels
    assert "add_tax(" not in text(invoice("1001 rate\n", prefix="90 ")[2])
    assert "add_tax(" not in text(invoice(alias=0x1000)[2])
    assert "add_tax(" not in text(invoice(alias=0x1005)[2])
    assert "add_tax(" not in text(invoice(tail="85 c0 75 f2 c3")[2])  # back edge to entry
    assert "add_tax(" not in text(invoice(target="89 f8 c3", arg="u32")[2])


def check_call_setup_extras(exe, root):
    # A stack store keeps its address and width. It might be a local.
    path = root/"totals.dll"
    def pe(setup, indirect=False, note=""):
        head = bytes.fromhex("48 83 ec 38 "+setup)
        call = b"\xff\x10" if indirect else b"\xe8"+struct.pack("<i", -16-len(head)-5)
        code = head+call+bytes.fromhex("48 83 c4 38 c3")
        data, _ = program([bytes.fromhex("8b 01 c3"), code])
        path.write_bytes(data)
        a, b = run(exe, path, ["explain detail=full 1010", "explain 1010"], note)
        return text(a), text(b)

    regs, store = "ba 07000000 b9 09000000 ", "c7442420 01000000"
    a, b = pe(regs+store)
    line = "call(sub_1000, edx = 7, ecx = 9, mem32[rsp+32] = 1);"
    assert line in a and "call +0x1000 [edx=7,ecx=9,mem32[rsp+32]=1]" in b, (a, b)
    page, raw = run(exe, path, [f"explain detail=full 1010 1 {a.splitlines().index(line)}", "asm @1 4"])
    assert text(page) == line and page["lines"][0]["rva"] == 0x1014
    assert [x["text"].split()[0] for x in raw["lines"]] == ["mov", "mov", "mov", "call"]
    assert "mem64[rsp+32]=rbx]" in pe(regs+"48 895c24 20")[1]
    # A bare store, a dependency, a second access, an indirect memory
    # call, a non-standard offset or a narrow store remains separate.
    for bad in (store, "ba 07000000 89542420", "8b 0b "+store, regs+"c7442418 01000000",
                regs+"c7442428 01000000", regs+"c6442420 01"):
        body, _ = pe(bad)
        assert "call(sub_1000);" in body, body
    assert "call(mem64[rax]);" in pe(regs+store, indirect=True)[0]
    assert "call(sub_1000);" in pe(regs+store, note="101e ; next invoice\n")[0]

    path = root/"totals.so"
    def elf_call(setup, indirect=False):
        data = elf()
        head = bytes.fromhex("50 "+setup)
        call = b"\xff\xd0" if indirect else b"\xe8"+struct.pack("<i", 0x20-len(head)-5)
        code = head+call+b"\x59\xc3"
        assert len(code) <= 32
        data[0x200:0x200+len(code)] = code
        for off in (0x428, 0x528):
            struct.pack_into("<Q", data, off, len(code))
        path.write_bytes(data)
        return text(run(exe, path, ["explain detail=full invoice"])[0])

    regs = "be 07000000 bf 09000000 "
    assert "call(add_tax, esi = 7, edi = 9, eax = 0);" in elf_call(regs+"31 c0")
    assert "edi = 9, eax = 8);" in elf_call(regs+"b8 08000000")
    assert "edi = 9, mem32[rsp] = 1);" in elf_call(regs+"c70424 01000000")
    assert "call(add_tax);" in elf_call(regs+"b8 09000000")
    assert "call(rax);" in elf_call(regs+"31 c0", indirect=True)
    assert "call(add_tax, sil = 1);" in elf_call("40 b6 01")
    # Six SysV slots, EAX and an initial three-instruction computation.
    maximum = "89 df d1 e7 09 ef 89 ee 89 ea 89 e9 41 89 e8 41 89 e9 31 c0"
    full = elf_call(maximum)
    assert "call(add_tax, edi = (u32(ebx) << 1) | ebp, esi = ebp, edx = ebp, " in full, full
    assert "ecx = ebp, r8d = ebp, r9d = ebp, eax = 0);" in full, full
    assert "call(add_tax);" in elf_call("31 c0")
    wide = elf_call("31 ff 31 f6 31 d2 31 c9 45 31 c0 45 31 c9 31 c0")
    assert "edi = 0, esi = 0, edx = 0, ecx = 0, r8d = 0, r9d = 0, eax = 0);" in wide, wide


def check_ordered_arguments(exe, root):
    # Six inputs and two observable loads are independent of function names.
    path = root/"totals.dll"
    leaf = bytes.fromhex("488b442428 480301 4803c2 4c01c0 4c01c8 4803442430 c3")
    stores = "48897c2428 4c896c2420 "
    addresses = "4889f1 488d5620 4c8d4640 4c8d4e60"

    def inspect(setup):
        head = bytes.fromhex("4883ec38 " + setup)
        pc = 0x1020 + len(head)
        tail = b"\xe8" + struct.pack("<i", 0x1000-pc-5) + bytes.fromhex("4883c438 c3")
        data, entries = program([leaf, head + tail])
        assert entries == [0x1000, 0x1020]
        struct.pack_into("<I", data, 0x98 + 16, entries[1])
        path.write_bytes(data)
        query = f"explain call:rva:{pc:x} 1"
        row, view, asm, repeat = run(exe, path, [query, "explain 1020 64", "asm func:1020 64",
                                                query], mode="--session")
        assert row == repeat and "1000" in text(view), (row, view)
        assert "rsp+40" in text(view) and "rsp+32" in text(view), view
        assert any(line["rva"] == pc and line["text"].startswith("call") for line in asm["lines"]), asm
        return text(row)

    row = inspect(stores + addresses)
    assert "[rsp+40]=rdi; sub_1000(rcx=rsi,rdx=rsi+32,r8=rsi+64,r9=rsi+96,mem64[rsp+32]=r13@+0x1029,rdi)" in row, row
    row = inspect(stores + "488b4d00 488b5508 4c8b4510 4c8b4d18")
    assert "sub_1000(rcx=[rbp],rdx=[rbp+8],r8=[rbp+16],r9=[rbp+24],r13,rdi)" in row, row
    reverse = inspect(stores + "488b5508 488b4d00 4c8b4510 4c8b4d18")
    assert reverse.index("[rbp+8]") < reverse.index("[rbp]") < reverse.index("sub_1000("), reverse
    narrow = inspect("48897c2428 44896c2420 " + addresses)
    assert "sub_1000(" not in narrow and "[rsp+32]=r13d" in narrow, narrow


def check_selected_setters(exe, root):
    # Both RDX and R8 are read again after the call, so their writes
    # must survive even when they supply exact positional values.
    path = root/"selected-setters.dll"
    leaf = bytes.fromhex("488b01 4801d0 4c01c0 c3")

    def inspect(setup, after="89c3 4c01c0 4801d0"):
        head = bytes.fromhex("4883ec48 " + setup)
        pc = 0x1010 + len(head)
        caller = head + relative_call(pc, 0x1000) + bytes.fromhex(after + " 4883c448 c3")
        data, entries = program([leaf, caller])
        assert entries == [0x1000, 0x1010]
        struct.pack_into("<I", data, 0x98 + 16, entries[1])
        path.write_bytes(data)
        query = f"explain call:rva:{pc:x} 1"
        commands = [query, "asm @1 1", f"asm rva:{pc:x} 1", "explain 1010 40", "explain detail=full 1010", query]
        one, raw, call, whole, _, repeat = run(exe, path, commands, mode="--session")
        assert one["lines"] == repeat["lines"] and raw["lines"][0]["rva"] == one["lines"][0]["rva"]
        assert call["lines"][0]["rva"] == pc and text(call).startswith("call "), call
        return text(one), text(whole)

    setup = "41b800200000 488d542430 4889f1"
    row, body = inspect(setup)
    assert row == "ebx=sub_1000(rcx=rsi,rdx=rsp+48,r8d=0x2000).eax", row
    assert "r8d=0x2000; ebx=sub_1000(rcx=rsi,rdx=rsp+48,0x2000).eax" in body, body
    guarded, _ = inspect("85db 7413 " + setup, after="4c01c0 4801d0")
    assert guarded == "if (ebx) sub_1000(rcx=rsi,rdx=rsp+48,r8d=0x2000)", guarded
    # No surviving entry copy or frame is available after this indirect call.
    row, _ = inspect("ffd3 41b800200000 4889fa 4889f1")
    assert row == "ebx=sub_1000(rcx=rsi,rdx=rdi,r8d=0x2000).eax", row
    # Keep the two equal values distinct, and retain their physical widths.
    row, _ = inspect("41b8ffffffff baffffffff 4889f1")
    assert row == "ebx=sub_1000(rcx=rsi,edx=-1,r8d=-1).eax", row
    for op, reg in (("41b001", "r8b"), ("6641b80100", "r8w")):
        row, _ = inspect(op+" 488d542430 4889f1")
        assert row == f"{reg}=1; ebx=sub_1000(rcx=rsi,rdx=rsp+48,r8).eax", row
    row, _ = inspect("488b13 41b800200000 488b4b08", after="4c01c0 4801d0")
    assert row == "rdx=[rbx]; rcx=[rbx+8]; sub_1000(rcx,rdx,r8d=0x2000)", row


def check_ordered_inputs(exe, root):
    path = root/"ledger.dll"
    # Read the unit price and quantity in instruction order. Reading the
    # same address twice must also retain both observations.
    pair = "8b 0b 8b 53 04"
    cases = {
        "fields": "48 8b 13 4c 8b 43 08 48 89 e9",
        "repeat": "8b 0b 8b 13",
        "extend": "48 8b 4b 08 0f b6 53 10",
        "slots": "4c 8d 44 24 20 48 8d 53 08 48 89 74 24 20 48 89 c1 48 89 7c 24 28",
        "seven": "41 b9 02000000 41 b8 03000000 ba 04000000 b9 05000000 "
                 "c7 44 24 30 07000000 48 89 5c 24 28 89 74 24 20",
        "address": "48 8b 4b 08 48 8b 51 10",
        "reused": "8b 0a 8b 53 04",
        "mixed": "8b 0b 89 54 24 20",
        "gap": "48 89 5c 24 20 48 89 74 24 30 48 89 c1",
        "overlap": "48 89 5c 24 20 89 74 24 24 48 89 c1",
        "spill": "48 89 c1 48 89 74 24 28 48 89 5c 24 20",
        "fill": "48 c7 44 24 38 01000000 48 c7 44 24 30 01000000 "
                "48 c7 44 24 28 01000000 48 c7 44 24 20 01000000 89 f9",
        "bypass": "85 c0 74 02 "+pair,
        "guard": "85 c0 74 0a "+pair,
        "target": pair,
        "indirect": pair,
        "register": pair,
        "result": pair,
    }
    calls = {"target": "ff d1", "indirect": "ff 10", "register": "ff d3"}
    tails = {"result": "89 c3 ", "spill": "48 8b 5c 24 20 48 8b 74 24 28 "}
    bodies = [bytes.fromhex("8d 04 11 c3")]
    for name, setup in cases.items():
        end = tails.get(name, "")
        bodies.append(bytes.fromhex("48 83 ec 58 "+setup+" "+calls.get(name, "e8 00000000")+" "+end+"48 83 c4 58 c3"))
    data, starts = program(bodies)
    entries = dict(zip(cases, starts[1:]))
    commands = []
    for name, entry in entries.items():
        if name not in calls:
            call = entry+4+len(bytes.fromhex(cases[name]))
            struct.pack_into("<i", data, 0x200+call-0x1000+1, starts[0]-call-5)
        commands.extend((f"explain detail=full {entry:x} 40", f"explain {entry:x} 40"))
    path.write_bytes(data)
    results = iter(run(exe, path, commands))
    full, brief = {}, {}
    for name in cases:
        full[name], brief[name] = text(next(results)), text(next(results))
    assert "call +0x1000 [rdx=[rbx],r8=[rbx+8],rcx=rbp]" in brief["fields"]
    assert "(rdx = mem64[rbx], call(sub_1000, r8 = mem64[rbx+8], rcx = rbp));" in full["fields"]
    assert "call +0x1000 [ecx=[rbx],edx=[rbx]]" in brief["repeat"]
    assert full["repeat"].count("mem32[rbx]") == 2
    assert "call +0x1000 [rcx=[rbx+8],edx=u8([rbx+16])]" in brief["extend"]
    assert "call +0x1000 [r8=rsp+32,rdx=rbx+8,[rsp+32]=rsi,rcx=rax,[rsp+40]=rdi]" in brief["slots"]
    assert "call +0x1000 [r9d=2,r8d=3,edx=4,ecx=5,mem32[rsp+48]=7,[rsp+40]=rbx,[rsp+32]=esi]" in brief["seven"]
    assert "mem32[rsp+48] = 7, mem64[rsp+40] = rbx, mem32[rsp+32] = esi, call(sub_1000)" in full["seven"]
    assert "rcx=[rbx+8]\ncall +0x1000 [rdx=[rcx+16]]" in brief["address"]
    assert "ecx=[rdx]\ncall +0x1000 [edx=[rbx+4]]" in brief["reused"]
    assert "call(sub_1000);" in full["mixed"]
    for name in ("gap", "overlap"):
        assert "call +0x1000 [rcx=rax]" in brief[name], brief[name]
    assert "call(sub_1000);" in full["spill"], full["spill"]
    assert "call +0x1000 [mem64[rsp+32]=1,ecx=edi]" in brief["fill"], brief["fill"]
    assert "if (eax) ecx=[rbx]\ncall +0x1000 [edx=[rbx+4]]" in brief["bypass"]
    assert "call +0x1000 [ecx=[rbx],edx=[rbx+4]]" in brief["guard"] and "if (eax) call" not in brief["guard"]
    assert "call rcx [edx=[rbx+4]]" in brief["target"]
    assert "edx=[rbx+4]\ncall mem64[rax]" in brief["indirect"]
    assert "call rbx [ecx=[rbx],edx=[rbx+4]]" in brief["register"]
    assert "ebx=call(+0x1000,edx=[rbx+4]).eax" in brief["result"]

    for name, count in (("fields", 3), ("seven", 7), ("guard", 2)):
        entry = entries[name]
        row = next(i for i, line in enumerate(brief[name].splitlines()) if "call " in line)
        page, raw = run(exe, path, [f"explain {entry:x} 1 {row}", f"asm @1 {count+1}"])
        assert page["lines"][0]["rva"] == raw["lines"][0]["rva"]
        assert raw["lines"][-1]["rva"] == entry+4+len(bytes.fromhex(cases[name])), raw
        assert text(raw).splitlines()[-1].startswith("call ")

    # A snapshot can contain more than one stack write. The second
    # store has its own source and must keep its place in the sequence.
    for lead, rhs in (("31c0", "mem32[rsp+40]=0"), ("b82a000000", "mem32[rsp+40]=42"),
                      ("85db 7402 31c0", "[rsp+40]=eax"), ("31c0 b430", "[rsp+40]=eax")):
        caller = bytes.fromhex("4883ec38 " + lead + " 48897c2420 4989d9 4989f0 89442428 4c89e2 4c89e9")
        pc = 0x1010 + len(caller)
        caller += b"\xe8" + struct.pack("<i", 0x1000 - pc - 5) + bytes.fromhex("4883c438 c3")
        data, _ = program([bytes.fromhex("ff25 80000000"), caller])
        struct.pack_into("<I", data, 0x98 + 16, 0x1010)
        path.write_bytes(data)
        ask = f"explain call:rva:{pc:x} 1"
        row, full_view, body, repeat = run(exe, path, [ask, "explain detail=full entry", "explain entry", ask])
        expected = f"call +0x1000 [[rsp+32]=rdi,r9=rbx,r8=rsi,{rhs},rdx=r12,rcx=r13]"
        assert expected in text(body), body
        if rhs == "[rsp+40]=eax":
            expected = expected.replace(rhs, f"mem32[rsp+40]=eax@+0x{pc - 10:x}")
        assert text(row) == text(repeat) == expected, row
        assert "mem32[rsp+40] = eax" in text(full_view)

    # Full SysV output uses the same evaluation order with different ABI slots.
    path = root/"ledger.so"
    data = elf()
    head = bytes.fromhex("50 8b 3b 8b 73 04")
    code = head+b"\xe8"+struct.pack("<i", 0x20-len(head)-5)+b"\x59\xc3"
    data[0x200:0x200+len(code)] = code
    for off in (0x428, 0x528):
        struct.pack_into("<Q", data, off, len(code))
    path.write_bytes(data)
    full, brief = run(exe, path, ["explain detail=full invoice", "explain invoice"])
    assert "(edi = mem32[rbx], call(add_tax, esi = mem32[rbx+4]));" in text(full)
    assert "call add_tax [edi=[rbx],esi=[rbx+4]]" in text(brief)


def check_automatic_call_extras(exe, root):
    from test_native_debug import metadata, with_elf
    from test_native_pdb import image, pdb

    path = root/"automatic.dll"
    symbols = path.with_suffix(".pdb")
    symbols.write_bytes(pdb())

    def pe(setup, note=""):
        data = image(symbols)
        code = bytes.fromhex(setup+" 41 ff d3")
        data[0x3b0:0x3bf] = code.ljust(14, b"\x90")+b"\xc3"
        path.write_bytes(data)
        view, = run(exe, path, ["explain detail=full 11b0"], note)
        assert "PDB void local_post(" in view["scope"]
        return text(view)

    store = "c7 44 24 20 01000000"
    assert "call(r11, edx = esi, mem32[rsp+32] = 1);" in pe("89 f2 "+store)
    assert "call(r11, mem32[rsp+32] = 1, edx = esi);" in pe(store+" 89 f2")
    # A register spill, another memory read, or a project note stays separate.
    assert "call(r11);" in pe("89 f2 89 74 24 20")
    assert "call(r11);" in pe("8b 13 "+store)
    assert "call(r11);" in pe("89 f2 "+store, "11b2 ; save amount\n")

    path = root/"automatic.so"
    # This DWARF fixture's range and both ELF symbols span ten bytes.
    data = with_elf(metadata(0x401020, issue="range"))
    for off in (0x440, 0x540):
        struct.pack_into("<Q", data, off, 10)
    data[0x200:0x204] = bytes.fromhex("8d 04 37 c3")
    data[0x220:0x22a] = bytes.fromhex("89 df 31 c0 e8 d7ffffff c3")
    path.write_bytes(data)
    view, raw = run(exe, path, ["explain detail=full 1020 1", "asm @1 3"])
    assert "DWARF u16 add_tax(" in view["scope"] and text(view) == "call(invoice, edi = ebx, eax = 0);", view
    assert [v["rva"] for v in raw["lines"]] == [0x1020, 0x1022, 0x1024]


def check_repeated_imports(exe, root):
    path = root/"pricing.dll"
    def imported(module, ordinal=False):
        data = pe_image()
        struct.pack_into("<II", data, 0x98+120, 0x2020, 40)
        struct.pack_into("<IIIII", data, 0x420, 0x2070, 0, 0, 0x20b0, 0x2080)
        data[0x4b0:0x4b0+len(module)+1] = module.encode()+b"\0"
        for pos in (0x470, 0x480):
            struct.pack_into("<Q", data, pos, (1 << 63) + 9 if ordinal else 0x2090)
        data[0x492:0x49d] = b"ReportCost\0"
        body = bytearray()
        for arg in (1, 2):
            body += b"\xb9"+struct.pack("<I", arg)
            body += b"\xff\x15"+struct.pack("<i", 0x1080-len(body)-6)
        data[0x200:0x201+len(body)] = body+b"\xc3"
        path.write_bytes(data)
        return run(exe, path, ["explain entry 1 1", "explain entry", "explain detail=full entry", "asm func:entry"])

    module = "invoice-and-cost-reporting-library-v03.dll"
    second, both, full, raw = imported(module)
    assert text(both).splitlines()[:2] == [f"call iat[{module}!ReportCost] [ecx=1]",
                                          "call iat[+0x2080 -> ReportCost] [ecx=2]"], both
    assert text(second) == text(both).splitlines()[1] and second["lines"][0]["rva"] == 0x100b
    assert all(text(r).count(module+"!ReportCost") == 2 for r in (full, raw)), (full, raw)
    assert "iat[a.dll!ReportCost]" in text(imported("a.dll")[0])
    assert module+"!#9" in text(imported(module, ordinal=True)[0])

    # The comparison can be the condition itself in the compact view.
    # Its flags must remain explicit if a later local instruction observes
    # them or the callee is not a known import.
    imported("prices.dll")
    data = bytearray(path.read_bytes())
    def guard(test="85 d2", tail="c3", callee=None, note=""):
        before = bytes.fromhex("89 11 "+test)
        direct = b"\xff\x15"+struct.pack("<i", 0x1080-len(before)-8)
        call = direct if callee is None else bytes.fromhex(callee)
        body = before+bytes([0x74,len(call)])+call+bytes.fromhex(tail)
        data[0x200:0x200+len(body)] = body
        path.write_bytes(data)
        return run(exe,path,["explain entry", "explain detail=full entry", "asm func:entry"],note)
    brief, full, raw = guard()
    assert "if (edx)" in text(brief) and "test edx" not in text(brief), brief
    assert "flags = test32" in text(full) and "test edx, edx" in text(raw), (full,raw)
    memory = text(guard("83 79 04 00")[0])
    assert memory.count("[rcx+4]")==1 and "cmp " not in memory and "if (" in memory, memory
    for answer in (guard(tail="11 c0 c3")[0], guard(callee="ff d0")[0],
                   guard(note="1004 ; compare cost\n")[0]):
        assert "test edx" in text(answer) or "test32" in text(answer), answer

    # Only a named import is eligible. A live flag consumer on either
    # side of the call must still see the original allocation.
    def pricing(before="",after="",tail=False,slot=0x2080):
        head = bytes.fromhex("53 48 83 ec 20 89 cb "+before)
        end = bytes.fromhex("48 83 c4 20 5b")
        if tail:
            head += end
        transfer = bytes.fromhex("ff 25" if tail else "ff 15")
        body = head+transfer+struct.pack("<i",slot-0x1000-len(head)-6)
        if not tail:
            body += bytes.fromhex(after+" 89 d8")+end+b"\xc3"
        struct.pack_into("<II",data,0x98+136,0x20d0,12)
        struct.pack_into("<III",data,0x4d0,0x1000,0x1000+len(body),0)
        data[0x200:0x200+len(body)] = body
        path.write_bytes(data)
        return tuple(map(text,run(exe,path,["explain entry","explain detail=full entry","asm func:entry"])))
    for short, full, raw in (pricing(),pricing(before="85 db",tail=True)):
        assert "push" not in short and "rsp" not in short and "ReportCost" in short, short
        assert all("push" in s and "rsp" in s and "pop" in s for s in (full,raw)), (full,raw)
    for short, _, _ in (pricing(before="11 d3"),pricing(after="11 d3"),pricing(slot=0x20a0),
                        pricing(before="85 db",tail=True,slot=0x20a0)):
        assert "push" in short and "rsp" in short, short
    # Both discovery paths should agree. A missing slot and a delay
    # import may still lead to local code, so neither proves an exit.
    def unresolved(expected):
        commands = ["asm func:entry","explain entry","explain detail=full entry"]
        answers = run(exe,path,commands)
        assert all(("unresolved indirect jump" in x["scope"]) == expected for x in answers), answers
    unresolved(True)
    pricing(before="85 db",tail=True)
    unresolved(False)
    struct.pack_into("<II",data,0x98+120,0,0)
    struct.pack_into("<II",data,0x98+112+13*8,0x2020,64)
    struct.pack_into("<8I",data,0x420,1,0x20b0,0,0x2080,0x2070,0,0,0)
    delayed = pricing(before="85 db",tail=True)[0]
    assert "ReportCost" in delayed and "push" in delayed, delayed
    unresolved(True)


def check_imported_conditions(exe, root):
    # Two distinct import thunks may expose the same symbol name. Only
    # a repeated call to the same thunk may shorten the DLL qualifier.
    modules = ("api-ms-win-crt-string-l1-1-0.dll", "ucrtbase.dll")
    targets, slots, caller = (0x1000, 0x1010), (0x2160, 0x2170), 0x1020
    code = bytearray.fromhex("48 83 ec 28")
    for target in (targets[0], targets[0], targets[1]):
        code += bytes.fromhex("4d 85 c0 74 09")
        code += b"\xe8" + struct.pack("<i", target - caller - len(code) - 5)
        code += bytes.fromhex("85 c0 75 03 83 03 01")
    code += bytes.fromhex("48 83 c4 28 31 c0 c3")
    thunks = [b"\xff\x25" + struct.pack("<i", slot - at - 6)
              for at, slot in zip(targets, slots, strict=True)]
    data, entries = program([*thunks, code])
    assert entries == [*targets, caller]
    section = 0x98 + 240 + 40
    _, rva, _, file = struct.unpack_from("<IIII", data, section + 8)
    data.extend(bytes(file + 512 - len(data)))
    struct.pack_into("<IIII", data, section + 8, 512, rva, 512, file)
    struct.pack_into("<I", data, 0x98 + 16, caller)
    struct.pack_into("<II", data, 0x98 + 120, 0x2100, 60)
    for i, (module, slot) in enumerate(zip(modules, slots, strict=True)):
        lookup, name, symbol = 0x2140 + 16*i, 0x2180 + 40*i, 0x21e0 + 16*i
        struct.pack_into("<5I", data, file + 0x100 + 20*i, lookup, 0, 0, name, slot)
        for address in (lookup, slot):
            struct.pack_into("<Q", data, file + address - rva, symbol)
        struct.pack_into("<40s", data, file + name - rva, module.encode())
        struct.pack_into("<12s", data, file + symbol - rva + 2, b"memcmp")
    path = root/"conditions-import.dll"
    path.write_bytes(data)

    page, evidence, brief, calls, raw = run(exe, path, ["explain entry 1 1", "asm @1 2",
        "explain entry", "calls entry", "asm func:entry 40"])
    first, again, other, *_ = text(brief).splitlines()
    assert f"!({modules[0]}!memcmp(rcx,rdx,r8).eax /* +0x1000 */)" in first, first
    assert "!memcmp(rcx,rdx,r8).eax /* +0x1000 */" in again, again
    assert f"!({modules[1]}!memcmp(rcx,rdx,r8).eax /* +0x1010 */)" in other, other
    assert text(page) == again and page["lines"][0]["rva"] == evidence["lines"][0]["rva"] == 0x1035
    for module, at in zip(modules, targets, strict=True):
        assert f"+0x{at:x} -> {module}!memcmp" in text(calls), calls
        assert f"call +0x{at:x} -> {module}!memcmp" in text(raw), raw


def check_cpp_imports(exe, root):
    path = root/"shop.dll"
    def install(symbols, sequence):
        data = pe_image()
        data.extend(bytes(0x1400-len(data)))
        section = 0x98+240+40
        for at in (section+8, section+16):
            struct.pack_into("<I", data, at, 0x1000)
        struct.pack_into("<II", data, 0x98+120, 0x2020, 40)
        struct.pack_into("<IIIII", data, 0x420, 0x2070, 0, 0, 0x2050, 0x20b0)
        data[0x450:0x45a] = b"rates.dll\0"
        pos = 0x500
        for i, name in enumerate(symbols):
            for table in (0x470, 0x4b0):
                struct.pack_into("<Q", data, table+8*i, 0x2000+pos-0x400)
            data[pos+2:pos+3+len(name)] = name.encode()+b"\0"
            pos += len(name)+4
        body = bytearray()
        for i in sequence:
            body += b"\xb9"+struct.pack("<I", i+1)
            body += b"\xff\x15"+struct.pack("<i", 0x10b0+8*i-len(body)-6)
        data[0x200:0x201+len(body)] = body+b"\xc3"
        path.write_bytes(data)

    names = ("?tax@Sale@cart@@QEBAHH@Z", "?tax@Sale@cart@@QEBAHN@Z", "ReportCost")
    install(names, (0, 1, 2, 0, 1))
    page, evidence, small, full, raw = run(exe, path, ["explain entry 1 3", "asm @1 2",
                                                       "explain entry", "explain detail=full entry", "asm func:entry"])
    assert text(small).splitlines()[:5] == [
        "call iat[+0x20b0 -> rates.dll!cart::Sale::tax] [ecx=1]",
        "call iat[+0x20b8 -> rates.dll!cart::Sale::tax] [ecx=2]",
        "call iat[rates.dll!ReportCost] [ecx=3]",
        "call iat[+0x20b0 -> tax] [ecx=1]",
        "call iat[+0x20b8 -> tax] [ecx=2]"], small
    assert text(page) == text(small).splitlines()[3] and names[0] in text(evidence), (page, evidence)
    assert all(text(r).count(x)==2 for r in (full, raw) for x in names[:2]), (full, raw)

    # Eliding template arguments must not conflate the two specializations.
    names = ("?tax@?$Sale@I@@QEBAHH@Z", "?tax@?$Sale@D@@QEBAHH@Z")
    install(names, (0, 1, 0))
    small, raw = run(exe, path, ["explain entry", "asm func:entry"])
    assert text(small).splitlines()[:3] == [
        "call iat[+0x20b0 -> rates.dll!Sale<...>::tax] [ecx=1]",
        "call iat[+0x20b8 -> rates.dll!Sale<...>::tax] [ecx=2]",
        "call iat[+0x20b0 -> tax] [ecx=1]"], small
    assert all(n in text(raw) for n in names), raw

    # Long signatures can expose a short path. Never paste them verbatim,
    # accept an incomplete symbol, or raise the ordinary name limit.
    long_name = "?post@Bill@@QEAAXPEBU"+"Line"*80+"@@@Z"
    install([long_name], [0])
    small, full = run(exe, path, ["explain entry", "explain detail=full entry"])
    assert "iat[+0x20b0 -> rates.dll!Bill::post]" in text(small) and "LineLine" not in str(full)
    for bad in (long_name[:-1], long_name.replace("Line", "Line!"), long_name.replace("Line", "Line"*4),
                long_name.replace("Line", "L\0"), "Bill"*80):
        install([bad], [0])
        small, = run(exe, path, ["explain entry"])
        assert "Bill::post" not in text(small) and "BillBill" not in text(small), small

    path = root/"shop.so"
    data = linked()
    label = b"_ZN4Sale3taxE"+b"i"*96+b"\0"
    data[0x660:0x660+len(label)] = label
    struct.pack_into("<IBBHQQ", data, 0x530, 0x60, 0x12, 0, 0, 0, 0)
    struct.pack_into("<Q", data, 0x700+5*64+32, 0x60+len(label))
    data[0x230:0x23c] = bytes.fromhex("bf 07000000 ff 15")+struct.pack("<i", 0x30e0-0x103b)+b"\xc3"
    struct.pack_into("<Q", data, 0x458, 12)
    path.write_bytes(data)
    plt, indirect, raw = run(exe, path, ["explain invoice", "explain refund", "asm func:refund"])
    assert "call +0x1050 -> got:Sale::tax" in text(plt), plt
    assert "call got[+0x30e0 -> Sale::tax] [edi=7]" in text(indirect), indirect
    assert "Sale::tax" not in text(raw) and "iiiiiii" not in text(raw), raw


def check_lifetime_aliases(exe, root):
    path = root/"orders.so"

    def fixture(first, second, body=b""):
        data = elf(0)
        data[0x200:0x20b] = bytes.fromhex("e8 1b000000 e8 16000000 c3")
        names = first.encode()+b"\0"+second.encode()+b"\0"
        data[0x660:0x660+len(names)] = names
        struct.pack_into("<I", data, 0x430, 0x60)
        struct.pack_into("<I", data, 0x530, 0x61+len(first))
        struct.pack_into("<Q", data, 0x700+5*64+32, 0x60+len(names))
        if body:
            data[0x220:0x220+len(body)] = body
            for row in (0x430,0x530):
                struct.pack_into("<Q",data,row+16,len(body))
        return data

    for first, second, label, object_write in (
        ("_ZN4SaleC1Ev", "_ZN4SaleC2Ev", "Sale::Sale", "c6 07 00 c3"),
        ("_ZN4cart4SaleD2Ev", "_ZN4cart4SaleD1Ev", "cart::Sale::~Sale", "fe 0f c3"),
    ):
        # These alias labels alone do not turn a low-width arithmetic
        # body into a function that consumes an object pointer.
        path.write_bytes(fixture(first, second))
        page, body, calls, raw, a, b = run(exe, path, [
            "explain invoice 1 1", "explain invoice", "calls invoice", "asm func:invoice",
            "asm sym:"+first+" 1", "asm sym:"+second+" 1"])
        assert text(body).splitlines()[:2] == ["call +0x1020 -> "+label, "call +0x1020"], body
        assert text(page) == "call +0x1020" and a == b and a["lines"][0]["rva"] == 0x1020
        assert text(calls) == "+0x1020 x2" and text(raw).count("+0x1020") == 2 and label not in text(raw)
        override, = run(exe, path, ["explain invoice"], "1020 bill_item\n")
        assert "call bill_item" in text(override) and label not in text(override)

        path.write_bytes(fixture(first,second,bytes.fromhex(object_write)))
        page,raw,body,expanded = run(exe,path,["explain invoice 1 1","asm @1 1",
                                               "explain invoice","explain detail=full invoice"])
        assert text(body).splitlines()[:2]==[f"{label}(rdi) /* +0x1020 */","sub_1020(rdi)"], body
        assert text(page)=="sub_1020(rdi)" and page["lines"][0]["rva"]==raw["lines"][0]["rva"]==0x1005
        assert text(raw).startswith("call ") and text(expanded).count("call(sub_1020);")==2, (raw,expanded)

    collision = fixture("_ZN4SaleC1Ev", "_ZN4SaleC2Ev")
    struct.pack_into("<Q", collision, 0x540, 3)  # conflicting sizes
    extra = fixture("_ZN4SaleC1Ev", "_ZN4SaleC2Ev")
    struct.pack_into("<QQ", extra, 0x450, 0x1020, 4)  # third distinct label
    hidden = bytearray(extra)
    hidden[0x460:0x464] = hidden[0x448:0x44c]  # extra label also has another address
    for data in (collision, extra, hidden,
                 fixture("_ZN4SaleD1Ev", "_ZN4SaleD0Ev"),
                 fixture("_ZN4SaleC1Ei", "_ZN4SaleC2Ej"),
                 fixture("_ZN5C1End4costEv", "_ZN5C2End4costEv")):
        path.write_bytes(data)
        body, = run(exe, path, ["explain invoice"])
        assert text(body).splitlines()[0] == "call +0x1020", body


def check_repeated_destructors(exe, root):
    path = root/"destructors.dll"
    targets, caller = (0x1010, 0x1020), 0x1030
    body = bytearray.fromhex("48 83 ec 28")
    for target, offset in ((targets[0], 8), (targets[0], 16), (targets[1], 24), (targets[1], 32), (targets[0], 40)):
        body += bytes([0x48, 0x8d, 0x4b, offset])
        body += b"\xe8" + struct.pack("<i", target - caller - len(body) - 5)
    body += bytes.fromhex("48 83 c4 28 c3")
    leaf = bytes.fromhex("8b 01 c3")
    data, entries = program([b"\xc3", leaf, leaf, body])
    assert entries == [0x1000, *targets, caller]
    names = (b"_ZN4cart4SaleD1Ev\0", b"_ZN4shop4SaleD1Ev\0")
    struct.pack_into("<II", data, 0x8c, len(data), len(names))
    name_offset = 4
    for name, target in zip(names, targets, strict=True):
        data += struct.pack("<IIIhHBB", 0, name_offset, target - 0x1000, 1, 0x20, 2, 0)
        name_offset += len(name)
    data += struct.pack("<I", name_offset) + b"".join(names)
    path.write_bytes(data)

    page, raw, brief = run(exe, path, ["explain 1030 1 1", "asm @1 2", "explain 1030 30"])
    assert text(brief).splitlines()[:5] == [
        "cart::Sale::~Sale(rbx+8) /* +0x1010 */", "~Sale(rbx+16) /* +0x1010 */",
        "shop::Sale::~Sale(rbx+24) /* +0x1020 */", "~Sale(rbx+32) /* +0x1020 */",
        "~Sale(rbx+40) /* +0x1010 */"], brief
    assert text(page) == text(brief).splitlines()[1] and page["lines"][0]["rva"] == raw["lines"][0]["rva"]
    assert "[rbx+0x10]" in raw["lines"][0]["text"] and raw["lines"][-1]["text"].startswith("call "), raw


def check_names(exe, root):
    path = root/"sale.so"
    data = elf()
    for label, compact in (
        ("_ZNK4Sale3taxEi", "Sale::tax"),
        ("_ZN4Sale3taxE" + "i"*89, "Sale::tax"),
        ("_ZN5TableIiE5totalEv", "Table<...>::total"),
        ("_ZN4SaleB3newC1Ev", "Sale[abi:new]::Sale"),
        ("_ZN4SaleB3newB2v2D2Ev", "Sale[abi:new][abi:v2]::~Sale"),
        ("_ZdlPvy", "operator delete"),
        ("_Z3fooi.isra.0", ""),
        ("_Z3foo@@V1", ""),
        ("_ZTV4Sale", ""),
        ("_ZThn8_N4Sale3taxEi", ""),
        ("_Z9999999999999999999bad", ""),
    ):
        name = label.encode()+b"\0"
        data[0x660:0x660+len(name)] = name
        for off in (0x430, 0x530):
            struct.pack_into("<I", data, off, 0x60)
        struct.pack_into("<Q", data, 0x700+5*64+32, 0x60+len(name))
        path.write_bytes(data)
        small, full, calls, again = run(exe, path, ["explain invoice", "explain detail=full invoice",
                                                  "calls invoice", "explain invoice"])
        assert small == again and label in text(full) and label in text(calls), (small, full, calls)
        if compact:
            first = text(small).splitlines()[0]
            assert first in ("call +0x1020 -> " + compact, f"{compact}(edi) /* +0x1020 */"), small
            assert label not in text(small), small
        else:
            assert label in text(small), small
    # Never reinterpret explicit project labels as mangled names.
    override, = run(exe, path, ["explain invoice"], "1020 _ZNK4Sale3taxEi\n")
    assert "call _ZNK4Sale3taxEi" in text(override), override

    # Both occurrences of this import must retain the exact same address.
    # An arbitrary page, even when requested first, uses the same spelling.
    path = root/"total.dll"
    data = pe_image()
    data[0x200:0x20b] = bytes.fromhex("e8 3b000000 e8 36000000 c3")
    data[0x240:0x246] = b"\xff\x25"+struct.pack("<i", 0x2080-0x1046)
    struct.pack_into("<II", data, 0x98+120, 0x2020, 40)
    struct.pack_into("<IIIII", data, 0x420, 0x2070, 0, 0, 0x2050, 0x2080)
    data[0x450:0x45a] = b"rates.dll\0"
    for pos in (0x470, 0x480):
        struct.pack_into("<Q", data, pos, 0x2090)
    symbol = b"_ZN4Sale3taxEi\0"
    data[0x492:0x492+len(symbol)] = symbol
    path.write_bytes(data)
    second, both, full, raw = run(exe, path, ["explain entry 1 1", "explain entry",
                                            "explain detail=full entry", "asm func:entry"])
    assert text(both).splitlines()[:2] == ["call +0x1040 -> rates.dll!Sale::tax",
                                         "call +0x1040 -> tax"], both
    assert text(second) == text(both).splitlines()[1] and second["lines"][0]["rva"] == 0x1005, second
    assert all(text(r).count("rates.dll!_ZN4Sale3taxEi") == 2 for r in (full, raw)), (full, raw)
    # Collapse identical annotations only within the requested page. The
    # first short spelling, each address and each argument remain visible.
    repeated = data.copy()
    repeated[0x20a:0x21f] = bytes.fromhex("b9 03000000 e8 2c000000 b9 04000000 e8 22000000 c3")
    path.write_bytes(repeated)
    third, brief, full, page, again = run(exe, path, [
        "explain entry 1 2", "explain entry", "explain detail=full entry", "explain entry 2 2", "explain entry"])
    assert text(brief).splitlines()[:4] == text(both).splitlines()[:2]+[
        "call +0x1040 [ecx=3]", "call +0x1040 [ecx=4]"], brief
    assert text(third) == "call +0x1040 -> tax [ecx=3]" and text(brief) == text(again), (third, brief, again)
    assert text(page) == text(third)+"\ncall +0x1040 [ecx=4]", page
    assert text(full).count("rates.dll!_ZN4Sale3taxEi") == 4, full
    nested = "H"
    for _ in range(5):
        nested = "U?$Layer@"+nested+"@@"
    for symbol, name in (
        ("?tax@Sale@cart@@QEBAHH@Z", "cart::Sale::tax"),
        ("??0Sale@cart@@QEAA@XZ", "cart::Sale::Sale"),
        ("??1Sale@cart@@QEAA@XZ", "cart::Sale::~Sale"),
        ("??4Sale@cart@@QEAAAEAV01@AEBV01@@Z", "cart::Sale::operator="),
        ("?total@cart@@YAHH@Z", "cart::total"),
        ("?limit@Sale@@2HA", ""),          # data
        ("?tax@Sale@0@@QEBAHH@Z", ""),     # scope back-reference
        ("?tax@?$Sale@I@@QEBAHH@Z", "Sale<...>::tax"),
        ("??0?$Sale@D@cart@@QEAA@XZ", "cart::Sale<...>::Sale"),
        ("??1?$Sale@D@cart@@QEAA@XZ", "cart::Sale<...>::~Sale"),
        ("??6?$Entry@DU?$Traits@D@cart@@@cart@@QEAAAEAV01@_K@Z", "cart::Entry<...>::operator<<"),
        ("??$total@I@cart@@YAIPEBIH@Z", "cart::total<...>"),
        ("?id@?$Group@$04ULine@cart@@@cart@@QEBAIXZ", "cart::Group<...>::id"),
        ("?tax@?$Sale@I@@2HA", ""),         # data
        ("?tax@?$Sale@@@QEBAHH@Z", ""),     # no explicit arguments
        ("?tax@?$Sale@1@@QEBAHH@Z", ""),    # argument back-reference
        ("?tax@?$Sale@U?$Item@D@1@@@cart@@QEBAHH@Z", ""),
        ("?tax@?$Sale@"+nested+"@@QEBAHH@Z", ""),  # depth budget
        ("?tax@Sale@@QEBAHH", ""),         # incomplete
    ):
        data[0x492:0x492+len(symbol)+1] = symbol.encode()+bytes(1)
        path.write_bytes(data)
        small, full = run(exe, path, ["explain entry", "explain detail=full entry"])
        assert "rates.dll!" + (name or symbol) + "\n" in text(small), small
        if name:
            short = name.split("::")[-1] if symbol.startswith("?") and not symbol.startswith("??") else name
            assert text(small).splitlines()[1] == "call +0x1040 -> " + short, small
        assert text(full).count("rates.dll!" + symbol) == 2, full


def check_msvc_returns(exe, root):
    # Ordinary AMD64 C++ exports from a small invoice model. Match only
    # return types. The parameter names and layouts are not encoded.
    path = root/"invoices.dll"
    known = [
        ("?ready@Invoice@market@@QEBA_NXZ", "bool", "0f b6 01 c3"),
        ("?clear@Invoice@market@@QEAAXXZ", "void", "c7 01 00000000 c3"),
        ("?approved@market@@YA_NPEBVInvoice@1@0@Z", "bool", "0f b6 01 c3"),
        ("?view@Invoice@market@@QEBAAEBV12@XZ", "reference", "48 89 c8 c3"),
        ("?first@Invoice@market@@QEBAPEBULine@2@XZ", "pointer", "48 89 c8 c3"),
        ("?adjust@Invoice@market@@IEAAJJ@Z", "i32", "8d 42 07 c3"),
        ("?scale@Invoice@market@@KAGI@Z", "u16", "0f b7 c1 c3"),
        ("?net@Invoice@market@@QEBA_JAEBV12@@Z", "i64", "48 8b 01 c3"),
        ("?commission@Invoice@market@@QEBAMM@Z", "f32", "0f 28 c1 c3"),
        ("?projected@Invoice@market@@SANNN@Z", "f64", "f2 0f 58 c1 c3"),
        ("?award@@YAMHMM@Z", "f32", "85 c9 74 06 f3 0f 10 c1 eb 04 f3 0f 10 c2 c3"),
        ("?skips@@YAMHM@Z", "f32", "85 c9 74 04 f3 0f 10 c1 c3"),
        ("?mixed@@YANHMN@Z", "f64", "85 c9 74 06 f3 0f 10 c1 eb 04 f2 0f 10 c2 c3"),
        ("?wrong@@YANMM@Z", "f64", "f3 0f 10 c1 c3"),
        ("?external@@YANNN@Z", "f64", "f2 0f 10 c1 ff d0 c3"),
        ("?masked@@YANNN@Z", "f64", "62 f1 f7 09 58 c2 c3"),
        ("?"+"a"*248+"@@YAHXZ", "i32", "8d 41 07 c3"),  # exactly 256
    ]
    first_forward = len(known)
    known += [
        ("?forwardCount@@YAHH@Z", "i32", "48 83 ec 28 e8 00 00 00 00 48 83 c4 28 c3"),
        ("?forwardRate@@YAMHMM@Z", "f32", "48 83 ec 28 e8 00 00 00 00 48 83 c4 28 c3"),
        ("?wrongRate@@YANHMM@Z", "f64", "48 83 ec 28 e8 00 00 00 00 48 83 c4 28 c3"),
        ("?bypassCount@@YAHH@Z", "i32", "85 c9 74 05 e8 00 00 00 00 c3"),
        ("?voidCount@@YAHH@Z", "i32", "48 83 ec 28 e8 00 00 00 00 48 83 c4 28 c3"),
        ("?chooseRate@@YANHNN@Z", "f64", "85 c9 74 05 0f 28 c1 eb 03 0f 28 c2 c3"),
        ("?maybeRate@@YANHNN@Z", "f64", "85 c9 74 05 0f 28 c0 eb 03 0f 28 c2 c3"),
        ("?wrongWidth@@YA_JH@Z", "i64", "48 83 ec 28 e8 00 00 00 00 48 83 c4 28 c3"),
    ]
    bad = [
        "?state@Invoice@market@@QEBA?AW4Status@2@XZ", "?initial@Invoice@market@@QEBADXZ",
        "?policy@market@@YAP6AHAEBULine@1@@ZXZ", "?selector@Invoice@market@@QEBAPEQLine@2@HXZ",
        "?configured@Invoice@market@@QEBAHAEBU?$Registers@H@2@@Z", "??$sum@H@@YAHH@Z",
        "?amount@Invoice@@QEBQHH@Z", "??0Invoice@@QEAA@XZ", "?amount@0@@YAHH@Z",
        "?tax@@YAHP\0EAH@Z", "?tax@@YAHPEAX", "?tax@@YAHHXZ", "?tax@@YAHHHZZ",
        "?tax@@YAHH0@Z", "?tax@@YAHPEAU4@@Z", "?tax@@YAAEAXXZ", "?tax@@SAHXZ",
        "?tax@@YAH"+"H"*65+"@Z", "?"+"b"*249+"@@YAHXZ",
        "?duplicate@@YAHXZ", "?duplicate@@YAHXZ", "?alias@@YAHXZ", "",
    ]
    data, entries = program([bytes.fromhex(code) for _, _, code in known] + [b"\xc3"]*len(bad))
    for i, target in ((0, 5), (1, 10), (2, 10), (3, 5), (4, 1), (7, 5)):
        entry = entries[first_forward+i]
        struct.pack_into("<i", data, 0x200+entry-0x1000+5, entries[target]-entry-9)
    names = [name for name, _, _ in known] + bad
    table = sorted([(s, entry) for s, entry in zip(names, entries) if s] +
                   [("?other@@YAXXZ", entries[-2])])  # two names at the same address
    header = 0x98+240+40
    length, rva, _, raw = struct.unpack_from("<IIII", data, header+8)
    pos, n = rva+length, len(table)
    directory = bytes(16)+struct.pack("<6I", 1, n, n, pos+40, pos+40+4*n, pos+40+8*n)
    directory += b"".join(struct.pack("<I", address) for _, address in table)
    strings = bytearray()
    for label, _ in table:
        directory += struct.pack("<I", pos+40+10*n+len(strings))
        strings += label.encode()+b"\0"
    directory += struct.pack("<"+"H"*n, *range(n))+strings
    data += directory
    struct.pack_into("<II", data, 0x98+112, pos, len(directory))
    struct.pack_into("<III", data, header+8, len(data)-raw, rva, len(data)-raw)
    path.write_bytes(data)
    answers = run(exe, path, [f"explain {a:x}" for a in entries])
    for (_, kind, _), row in zip(known, answers):
        assert f"MSVC export return {kind}" in row["scope"], row
    assert "return " not in text(answers[1])
    assert "return xmm0.f32" in text(answers[10]), answers[10]
    for row in answers[11:16]:
        assert "return " not in text(row), row
    forwarded = answers[first_forward:len(known)]
    assert "return eax" in text(forwarded[0]), forwarded[0]
    assert "return xmm0.f32" in text(forwarded[1]), forwarded[1]
    assert "return xmm0.f64" in text(forwarded[5]), forwarded[5]
    for i in (2, 3, 4, 6, 7):
        assert "return " not in text(forwarded[i]), forwarded[i]
    full, raw = run(exe, path, ["explain detail=full 10a0", "asm func:10a0"])
    assert "return xmm0.f32;" in text(full) and "return " not in text(raw)
    for name, row in zip(bad, answers[len(known):]):
        assert "MSVC export" not in row["scope"], (name, row)
    raw, fields, full, again = run(exe, path, ["asm func:1000", "fields 1000",
                                             "explain detail=full 1000", "explain 1000"])
    assert "MSVC export" not in str((raw, fields)) and again == answers[0]
    assert "MSVC export return bool" in full["scope"]
    override, = run(exe, path, ["explain 1000"], "1000 u32 manual(u32 amount)\n")
    assert "MSVC export" not in override["scope"], override


def price_switch():
    body = bytearray(b"\xcc"*0x58)
    body[:0x18] = bytes.fromhex("4c 8d 05 49 00 00 00 0f b6 02 83 f8 01 77 21 49 63 04 80 4c 01 c0 ff e0")
    body[0x18:0x1f] = bytes.fromhex("b8 0b000000 eb 09")
    body[0x20:0x27] = bytes.fromhex("b8 16000000 eb 01")
    body[0x28] = 0xc3
    body[0x30:0x36] = bytes.fromhex("b8 21000000 c3")
    struct.pack_into("<ii", body, 0x50, 0x18-0x50, 0x20-0x50)
    return body


def check_switch_returns(exe, root):
    path = root/"discounts.dll"
    body = price_switch()
    for opcode, covered in ((0xb8, True), (0xba, False)):
        # MOV EDX on one arm cannot prove a shared EAX result. In
        # particular the table lookup left a dispatch address in RAX.
        body[0x20] = opcode
        path.write_bytes(program([body])[0])
        full, short, raw = run(exe, path, ["explain detail=full entry 50", "explain entry 50", "asm func:entry 50"],
                               "1000 i32 amount(u64 order, u8* kind)\n")
        for item in (short, full):
            assert "switch (" in text(item) and "return 33" in text(item), item
            assert ("return eax" in text(item)) == covered, item
        assert "return " not in text(raw) and "jmp rax" in text(raw), raw

    # The two cases share an epilogue, the default arm has its own.
    # Keep the dispatch addresses and every case label after compaction.
    def framed(default="48 83 c4 20 5b c3",second=0x20,restore="48 83 c4 20 5b c3"):
        b = body.copy()
        b[0x20] = 0xb8
        b[0x28:0x2e] = bytes.fromhex(restore)
        b[0x35:0x3b] = bytes.fromhex(default)
        struct.pack_into("<i",b,0x54,second-0x50)
        path.write_bytes(program([bytes.fromhex("53 48 83 ec 20")+b])[0])
        return tuple(map(text,run(exe,path,["explain entry 50","explain detail=full entry 50","asm func:entry 50"])))
    short, full, raw = framed()
    assert "switch (" in short and "L101d:" in short and "L1025:" in short, short
    assert "push" not in short and "pop" not in short and "rsp" not in short, short
    assert all("push" in s and s.count("pop")==2 for s in (full,raw)), (full,raw)
    for bad,_,_ in (framed(default="48 83 c4 18 5b c3"),framed(second=0x2c),
                    framed(restore="48 83 c4 20 5e c3")):
        assert "push" in bad and "pop" in bad, bad

    # A visible store selects the statement renderer, not a leaf ternary.
    path.write_bytes(program([bytes.fromhex("89 11 85 d2 74 08 8b 41 04 c1 e0 03 09 d0 c3")])[0])
    spec = "1000 u32 calculate(u32* basis, u32 mask)\n"
    # Both paths reach the same RET. The arithmetic path cannot claim it.
    item, = run(exe, path, ["explain detail=full entry 50"], spec)
    assert "return u32(" not in text(item), item
    path.write_bytes(program([bytes.fromhex("89 11 85 d2 74 09 8b 41 04 c1 e0 03 09 d0 c3 31 c0 c3")])[0])
    full, raw = run(exe, path, ["explain detail=full entry 50", "asm func:entry 50"], spec)
    assert "return u32(" in text(full) and "<< 3" in text(full) and "| mask" in text(full), full
    assert "shl eax" in text(raw) and "or eax" in text(raw), raw


def relative_call(at, target):
    return b"\xe8" + struct.pack("<i", target - at - 5)


def check_gnu_unwind_inputs(exe, root):
    path = root / "gnu-unwind.dll"
    standard = "libstdc++-6.dll"
    throw = "_ZSt20__throw_length_errorPKc"
    deallocate = "_ZdlPvy"

    def fixture(*, bad_library=False, fake_name=False, writable=False, delayed=False, register=False,
                thunk=False, named=False, handler=False, body_after=False):
        impl=0x1000
        entry=0x1060
        direct_thunk=0x1080
        after_exception=0x2340
        throw_slot=0x2180 if not writable else 0x3008
        if delayed:
            throw_slot=0x2190
        release_slot=0x21a0
        start=bytes.fromhex('48 83 ec 28 8b 01 85 c0 74 05 48 83 c4 28 c3')
        where=impl+len(start)
        setup=b'\x48\x8d\x0d'+struct.pack('<i',after_exception-where-7)
        at=where+len(setup)
        if register:
            invoke=b'\x48\x8b\x05'+struct.pack('<i',throw_slot-at-7)+b'\xff\xd0'
        elif thunk:
            invoke=relative_call(at,direct_thunk)
        else:
            invoke=b'\xff\x15'+struct.pack('<i',throw_slot-at-6)
        resumed=at+len(invoke)
        cleanup=bytes.fromhex('48 89 d9 ba 10000000')
        if body_after:
            # This variant enters cleanup by a real branch before the throw.
            # Preserve that separately reachable path after the fall-through dies.
            start=start[:9]+bytes([resumed-impl-10])+start[10:]
        release=b'\xff\x15'+struct.pack('<i',release_slot-resumed-len(cleanup)-6)
        tail=bytes.fromhex('48 83 c4 28 c3')
        target=start+setup+invoke+cleanup+release+tail
        assert len(target)<0x60
        caller_prefix=bytes.fromhex('48 83 ec 28 48 89 d9')
        caller=caller_prefix+relative_call(entry+len(caller_prefix),impl)+tail
        jump_slot=release_slot+8 if handler else throw_slot
        stub=b'\xff\x25'+struct.pack('<i',jump_slot-direct_thunk-6)
        code,off=program([target+bytes([0xcc])*(0x51-len(target)), caller+bytes([0xcc])*(0x11-len(caller)),stub])
        assert off==[impl,entry,direct_thunk]
        base=0x98
        table=0x400
        code.extend(bytes(table+0x400-len(code)))
        rdata_head=base+240+40
        struct.pack_into('<IIII',code,rdata_head+8,0x400,0x2000,0x400,table)
        struct.pack_into('<III',code,table,impl,impl+len(target),0x22c0)
        struct.pack_into('<I',code,base+16,entry)
        code[table+0x2c0:table+0x2cc]=bytes((25 if handler else 1,4,1,0,4,0x42,0,0))+struct.pack('<I',direct_thunk)
        if handler:
            code[table+0x2cc:table+0x2d4]=bytes((0xff,0xff,1,4,at-impl,len(invoke),resumed-impl,0))
            struct.pack_into('<Q',code,table+0x158,0x2300)
            struct.pack_into('<Q',code,table+0x1a8,0x2300)
            personality=b'__gxx_personality_seh0\0'
            code[table+0x302:table+0x302+len(personality)]=personality
        if writable:
            struct.pack_into('<H',code,0x86,3)
            sh=base+240+80
            struct.pack_into('<8sIIIIIIHHI',code,sh,b'.data\0\0',0x200,0x3000,0x200,0x800,0,0,0,0,0xc0000040)
            code.extend(bytes(0x200))
            struct.pack_into('<I',code,base+56,0x4000)
        if named:
            struct.pack_into('<II',code,0x8c,len(code),1)
            code.extend(struct.pack('<II',0,4)+struct.pack('<IhHBBI',0,1,0x20,2,0,16)+b'_Z6workerPv\0')
        if delayed:
            struct.pack_into('<II',code,base+216,0x20c0,64)
            struct.pack_into('<8I',code,table+0xc0,1,0x2240,0,throw_slot,0x2140,0,0,0)
            descriptors=[(0x2150,0x2260,release_slot)]
        else:
            descriptors=[(0x2140,0x2240,throw_slot),(0x2150,0x2260,release_slot)]
        struct.pack_into('<II',code,base+120,0x2100,20*(1+len(descriptors)))
        for index,(lookup,module,slot) in enumerate(descriptors):
            struct.pack_into('<5I',code,table+0x100+20*index,lookup,0,0,module,slot)
        for rva,value in ((0x2140,0x2280),(throw_slot,0x2280),(0x2150,0x22e0),(release_slot,0x22e0)):
            file=table+rva-0x2000 if rva<0x3000 else 0x800+rva-0x3000
            struct.pack_into('<Q',code,file,value)
        struct.pack_into('<32s',code,table+0x240,('impostor.dll' if bad_library else standard).encode())
        struct.pack_into('<32s',code,table+0x260,standard.encode())
        struct.pack_into('<32s',code,table+0x282,('_ZSt19__throw_length_errorPKc' if fake_name else throw).encode())
        struct.pack_into('<16s',code,table+0x2e2,deallocate.encode())
        path.write_bytes(code)
        return at,resumed


    for options in ({}, {"thunk": True}, {"named": True, "handler": True}):
        at, resume = fixture(**options)
        answer, cause, cleanup = run(exe, path, ["explain 1060 32", f"asm {at:x} 1", f"asm {resume:x} 1"])
        name = "worker" if options.get("named") else "sub_1000"
        assert name + "(" in text(answer), (options, answer)
        assert cause["lines"][0]["rva"] == at and "call " in text(cause), cause
        assert cleanup["lines"][0]["rva"] == resume and "mov rcx, rbx" in text(cleanup), cleanup
        if options.get("handler"):
            routes, listing = run(exe, path, ["handlers 1000 32", f"asm func:{resume:x} 8"])
            assert "landing pad" in text(routes) and f"+0x{resume:x}" in text(routes), routes
            assert any("call " in item["text"] and deallocate in item["text"] for item in listing["lines"]), listing

    # Real normal continuations can use entry RBX. A real exceptional
    # continuation through an untyped function keeps its ABI open.
    for options in ({"bad_library": True}, {"fake_name": True}, {"writable": True}, {"delayed": True},
                    {"register": True}, {"handler": True}, {"body_after": True}):
        fixture(**options)
        answer, = run(exe, path, ["explain 1060 32"])
        assert "sub_1000(" not in text(answer), (options, answer)


def check_call_path_evidence(exe, root):
    path = root / "call-path.dll"
    alloc, drop = bytes.fromhex("4883ec58"), bytes.fromhex("4883c458 c3")
    fifth = bytes.fromhex("c7442420 07000000")
    sixth = bytes.fromhex("c7442428 08000000")
    regs = bytes.fromhex("4889d9 ba04000000 41b803000000 41b902000000")
    leaf = bytes.fromhex("8b442428 0301 03c2 4401c0 4401c8 85d2 7406 ff2500010000 c3")

    def check(setup, expect, peers=1, longer=False, target=leaf):
        start = (0x1000 + len(target) + 15) & ~15
        pre = alloc + fifth + bytes.fromhex(setup)
        pc = start + len(pre)
        parts = [target, pre + relative_call(pc, 0x1000) + drop]
        addr = start
        for i in range(peers + int(longer)):
            addr = (addr + len(parts[-1]) + 15) & ~15
            head = alloc + fifth + (sixth if i == peers else b"") + regs
            parts.append(head + relative_call(addr + len(head), 0x1000) + drop)
        data, _ = program(parts)
        struct.pack_into("<I", data, 0x98 + 16, start)
        path.write_bytes(data)
        qs = [f"explain call:rva:{pc:x} 1", "explain entry 4096"]
        rows = [text(r) for r in run(exe, path, qs + qs[::-1], mode="--session")]
        assert rows == rows[::-1], rows
        assert all(("sub_1000(" in row) == expect for row in rows), (setup, rows)
        if expect:
            assert rows[0].count(",") == 4 and "mem32[rsp+32]=7" in rows[0], rows
        return rows[0]

    # Different full assignments on both arms are sufficient to name
    # RCX at the call. Neither individual producer is the common value.
    left, tail = "85ff 7405 4889d9 eb03 ", " ba04000000"
    pair = left + "4889f1" + tail
    row = check(pair, True)
    assert "sub_1000(rcx," in row and "rsi" not in row and "rbx" not in row, row
    for right in ("909090", "b10190", "ffd390", "4889c9"):
        check(left + right + tail, False)
    check(pair, False, peers=0)
    check(pair, False, longer=True)
    check("4889d9 85ff 75fc" + tail, False)  # loop entry
    # Each arm fits separately. Together they exceed the shared budget.
    pad = "90" * 10
    check("85ff 740f 4889d9 " + pad + " eb0d 4889f1 " + pad + tail, False)
    check("4889d9 4883c110" + tail, True)
    for base in ("", "66b97f00", "4889d9 ffd2"):
        check(base + "4883c110" + tail, False)

    # RCX is assigned directly, while R8D has a proven expression.
    # The two missing callee positions still need independent peers.
    mixed = "4889d9 ba04000000 41b803000000 4183e002 41b902000000"
    gaps = bytes.fromhex("8b442428 03c2 4401c8 c3")
    check(mixed, True, peers=2, target=gaps)
    check(mixed, False, peers=1, target=gaps)
    check(mixed.replace("41b803000000", "4989c0"), False, peers=2, target=gaps)
    check(mixed.replace("41b803000000 4183e002", "4180e002"), False, peers=2, target=gaps)


def check_scalar_sign_mask(exe, root):
    path = root / "sign-mask.dll"

    def query(mask, op="0f570d", width=64, writable=False, after="4889f9"):
        scalar = "f2" if width == 64 else "f3"
        target = bytes.fromhex(scalar + "0f1001 " + scalar + "0f58c1 c3")
        pre = bytes.fromhex("4883ec28 " + scalar + "0f104b08 " + op)
        pre += struct.pack("<i", 0x2020 - (0x1010 + len(pre) + 4)) + bytes.fromhex(after)
        pc = 0x1010 + len(pre)
        data, _ = program([target, pre + relative_call(pc, 0x1000) + bytes.fromhex("4883c428 c3")])
        struct.pack_into("<I", data, 0x98 + 16, 0x1010)
        # Place the aligned mask after the two runtime records.
        sh = 0x98 + 240 + 40
        struct.pack_into("<I", data, sh + 8, 0x30)
        struct.pack_into("<I", data, sh + 16, 0x30)
        if writable:
            struct.pack_into("<I", data, sh + 36, 0xc0000040)
        data += bytes(8) + struct.pack("<QQ", mask, 0)
        path.write_bytes(data)
        qs = [f"explain call:rva:{pc:x} 1", "explain rva:1010 4096"]
        return [text(r) for r in run(exe, path, qs, mode="--session")]

    for op in ("0f570d", "c5f0570d", "660fef0d"):  # XORPS, VXORPS, PXOR
        for row in query(1 << 63, op):
            assert "sub_1000(rdi,xmm1.f64)" in row, row
    for row in query(1 << 31, "660f570d", 32):
        assert "sub_1000(rdi,xmm1.f32)" in row, row
    for rows in (query(1 << 31), query((1 << 63) | 1), query(1 << 63, writable=True),
                 query(1 << 63, after="4889f9 ba04000000")):
        assert all("sub_1000(" not in row for row in rows), rows


def check_stack_peer_proof(exe, root):
    # The opaque arm leaves the fifth argument dependent on a second
    # runtime function. Query both views of the first call in each order.
    path = root / "stack-peers.dll"
    leaf = bytes.fromhex("8b442428 0301 03c2 4401c0 4401c8 85d2 7406 ff2500010000 c3")
    alloc, drop = bytes.fromhex("4883ec58"), bytes.fromhex("4883c458 c3")
    fifth = bytes.fromhex("c7442420 07000000")
    sixth = bytes.fromhex("c7442428 09000000")
    regs = bytes.fromhex("4889d9 ba04000000 41b803000000 41b902000000")
    normal = alloc + fifth + regs

    def check(peer, expect, setup=normal, *, target=0x1000, entry=0x1020, conflict=None,
              unwind=b"", end=drop, callee=leaf, extra=None):
        pc = entry + len(normal)
        parts = {target: callee, entry: normal + relative_call(pc, target) + drop,
                 peer: setup + relative_call(peer + len(setup), target) + end}
        if extra:
            parts[extra] = normal + relative_call(extra + len(normal), target) + drop
        if conflict:
            longer = alloc + fifth + sixth + regs
            parts[conflict] = longer + relative_call(conflict + len(longer), target) + drop
        bodies, pos = [], 0x1000
        for start, body in sorted(parts.items()):
            if start > pos:
                bodies.append(b"\xc3" + b"\xcc" * (start - pos - 1))
            bodies.append(body)
            pos = (start + len(body) + 15) & ~15
        data, offsets = program(bodies)
        struct.pack_into("<I", data, 0x98 + 16, entry)
        if unwind:
            sh = 0x98 + 240 + 40
            size, rva, _, raw = struct.unpack_from("<IIII", data, sh + 8)
            struct.pack_into("<I", data, raw + 12 * offsets.index(peer) + 8, rva + size)
            data += unwind
            struct.pack_into("<I", data, sh + 8, size + len(unwind))
            struct.pack_into("<I", data, sh + 16, size + len(unwind))
        path.write_bytes(data)
        queries = [f"explain call:rva:{pc:x} 1", f"explain rva:{entry:x} 4096"]
        rows = [text(r) for r in run(exe, path, queries + queries[::-1], mode="--session")]
        assert rows == rows[::-1], rows
        assert all((f"sub_{target:x}(" in row) == expect for row in rows), rows
        assert all("mem32[rsp+32]=7" in row for row in rows), rows
        if expect:
            reverse = [text(r) for r in run(exe, path, queries[::-1])]
            assert rows[:2] == reverse[::-1] and rows[0].count(",") == 4, (rows, reverse)

    # A private write at [rbp-8] is [rsp+56] only with this exact frame.
    pro, epi = bytes.fromhex("55 4883ec40 488d6c2440"), bytes.fromhex("4883c440 5d c3")
    unwind = bytes.fromhex("01 0a 03 45 0a 03 05 72 01 50 0000")
    local = bytes.fromhex("c745f8 0a000000")
    setup = pro + fifth + local + regs
    check(0x1060, True, setup, unwind=unwind, end=epi)
    check(0x1060, False, setup, end=epi)
    check(0x1060, False, setup, unwind=unwind.replace(b"\x45", b"\x35"), end=epi)
    for bad in ("c745e0 01000000", "c745e8 01000000", "c74508 01000000",  # arg, next, outside
                "4889c5 c745f8 01000000", "4883ec08 c745f8 01000000",  # changed RBP or RSP
                "4c8d55e0 c745f8 01000000",):  # address of the outgoing slot
        check(0x1060, False, pro + fifth + bytes.fromhex(bad) + regs, end=epi, unwind=unwind)
    check(0x1060, False, pro + b"\x74\x08" + fifth + local + regs, end=epi, unwind=unwind)
    check(0x1060, False, setup[:-6], end=epi, unwind=unwind)  # no fresh R9
    check(0x1060, False, pro + bytes.fromhex("66c7442420 0700") + local + regs, end=epi, unwind=unwind)

    # A SETcc final store is a definition for a byte reader only, even
    # if a wider store preceded it. A following slot still vetoes a match.
    flag = bytes.fromhex("85c0 0f95442420")
    byte_reader = bytes.fromhex("0fb6442428") + leaf[4:]
    check(0x1060, True, alloc + flag + regs, callee=byte_reader)
    check(0x1060, False, alloc + flag + regs)
    check(0x1060, False, alloc + fifth + flag + regs)
    check(0x1060, False, alloc + sixth + flag + regs, callee=byte_reader)
    check(0x1060, False, alloc + bytes.fromhex("85c0 0f95442428") + fifth + regs, extra=0x10a0)

    # New matches near the target must not hide a longer setup in a
    # distant caller's original window, even with two matching owners.
    check(0x1060, False, setup, end=epi, unwind=unwind, entry=0x62100, extra=0x1020, conflict=0x63000)
    check(0x1060, False, alloc + flag + regs, callee=byte_reader, entry=0x62100,
          extra=0x1020, conflict=0x63000)

    # With the caller tile inside the target window, one bounded adjacent
    # window can find an independent setup, including a call split at the edge.
    check(0x50000, True)
    check(0x40fd0, True, b"\x90" * (0x2e - len(normal)) + normal)
    check(0x12000, True, target=0x60000, entry=0x60020)
    check(0x65000, False)
    check(0x50000, False, b"\xc3" + normal)  # dead bytes inside the owner
    check(0x50000, False, conflict=0x40000)
    check(0x50000, False, conflict=0x52000)
    check(0x1c000, True, target=0x80000, entry=0x1000)  # tile clipped at section start

    # The 4096-op peer budget includes the switch arms. A full listing
    # must not promote a larger owner to stack evidence. Dead padding
    # at exactly the limit must not disqualify a complete owner either.
    first, second = (start + len(normal) for start in (0x1020, 0x1050))
    small = normal + relative_call(first, 0x1000) + drop
    large = normal + relative_call(second, 0x1000) + drop[:-1]
    for count, valid in ((4074, True), (4075, False)):
        peer = large + bytes.fromhex("83c001") * count + price_switch() + b"\x90"*256
        data, offsets = program([leaf, small, peer])
        assert offsets == [0x1000, 0x1020, 0x1050]
        struct.pack_into("<I", data, 0x98+16, offsets[1])
        path.write_bytes(data)
        point = f"explain call:rva:{first:x} 1"
        other = f"explain call:rva:{second:x} 1"
        listing = "asm func:rva:1050 2 4095"
        end, before, own, after = run(exe, path, [listing, point, other, point])
        cold, warm, repeat = run(exe, path, [point, listing, other])
        assert len(end["lines"]) == (1 if valid else 2) and end == warm, end
        assert before == after == cold and own == repeat
        assert ("sub_1000(" in text(before)) == valid and "mem32[rsp+32]=7" in text(before), before


def check_deferred_layouts(exe, root):
    path = root / "large-dispatch.dll"
    # Separate the setup from each call. The last target reads only R8D,
    # so a larger number of probes cannot establish a contiguous layout.
    helpers = [bytes.fromhex("8b 41 08 c3") for _ in range(60)]
    helpers.append(bytes.fromhex("44 89 c0 c3"))
    *entries, start = program(helpers+[b"\xc3"])[1]

    def make(count, tail):
        code = bytearray.fromhex("53 48 83 ec 20")
        def call(target):
            code.extend(bytes.fromhex("48 8d 4b 10 90"))
            site = start+len(code)
            code.extend(relative_call(site, target))
            return site

        for target in entries[:48]:
            call(target)
        for i in range(count):
            call(entries[48+i%12])
        missing = call(entries[-1])
        late = call(entries[-2])
        repeat = call(entries[1])
        code.extend(bytes.fromhex("48 83 c4 20 5b "+tail))
        data, layout = program(helpers+[code])
        assert layout[-1] == start
        path.write_bytes(data)
        return late, repeat, missing

    # An unresolved tail disables reuse after the site budget. Earlier
    # layouts must still work after a long sequence of fresh targets.
    for count, tail in ((10, "c3"), (248, "ff e0")):
        late, repeat, missing = make(count, tail)
        queries = [f"explain call:{site:x} 1" for site in (late, repeat, missing)]
        queries.extend((f"explain caller:{entries[-2]:x} 1", f"explain call:{late:x} 1"))
        extra, known, hole, caller, again = run(exe, path, queries)
        assert text(extra) == text(again)
        # A closed graph can quote the LEA across the separating NOP.
        # The unresolved tail cannot add the physical source or a layout.
        argument = "rcx=rbx+16" if tail == "c3" else "rcx"
        assert text(known) == f"sub_1010({argument})", known
        assert "sub_13c0(" not in text(hole), hole
        assert text(caller) == f"sub_13b0({argument})", caller
        if tail == "c3":
            assert text(extra) == text(caller), extra
        else:
            assert "sub_13b0(" not in text(extra), extra


def check_physical_literal_budget(exe, root):
    path = root / "physical-literals.dll"
    compact=0x1000
    partial=0x1020
    entry=0x1040
    closed=bytes.fromhex('8b 01 03 02 44 01 c0 c3')
    open_target=bytes.fromhex('44 89 01 8b 02 48 83 ec 28 ff d0 48 83 c4 28 c3')
    body=bytearray(bytes.fromhex('53 48 83 ec 20'))
    real=[]
    def emit(hexcode):
        body.extend(bytes.fromhex(hexcode))
    def call(target):
        at=entry+len(body)
        body.extend(relative_call(at,target))
        return at
    for _ in range(58):
        call(compact)
        emit('89 c3')
    emit('41 b8 06000000 '+'89 c0 '*7)
    real.append(call(partial))
    emit('41 b8 09000000 '+'89 c0 '*7)
    real.append(call(partial))
    # Distinct values on the two incoming paths do not give one argument.
    emit('85 db 74 08 41 b8 07000000 eb 06 41 b8 0b000000 '+'89 c0 '*5)
    real.append(call(partial))
    # A byte overwrite invalidates the older wider immediate.
    emit('41 b8 0c000000 41 b0 01 '+'89 c0 '*5)
    real.append(call(partial))
    # CDQ implicitly writes EDX using the opaque result from the earlier call.
    emit('ba 0d000000 99 '+'89 c0 '*5)
    real.append(call(partial))
    emit('41 b8 13000000 '+'89 c0 '*6)
    real.append(call(partial))
    # Keep the large body eligible for compact rendering despite long linkage names.
    emit('90 '*128+'48 83 c4 20 5b c3')
    code,starts=program([closed+bytes([0xcc])*(0x11-len(closed)),open_target+bytes([0xcc])*(0x11-len(open_target)),body])
    assert starts==[compact,partial,entry]
    sh=0x98+240+40
    size,rva,raw,file=struct.unpack_from('<IIII',code,sh+8)
    struct.pack_into('<III',code,sh+8,size+8,rva,raw+8)
    struct.pack_into('<I',code,file+2*12+8,rva+size)
    code.extend(bytes.fromhex('01 05 02 00 05 32 01 30'))
    # Give only the initial direct-call target a complete fixed prototype.
    symbol=b'_Z3sumPKiPKij\0'
    struct.pack_into('<I',code,0x98+16,entry)
    struct.pack_into('<II',code,0x8c,len(code),1)
    code.extend(struct.pack('<II',0,4)+struct.pack('<IhHBBI',0,1,0x20,2,0,4+len(symbol))+symbol)
    path.write_bytes(code)

    query = f"explain {entry:x} 512"
    brief, = run(exe, path, [query])
    lines = text(brief).splitlines()
    assert sum("sum(rcx,rdx,r8d)" in line for line in lines) == 58, brief
    for value, at in zip((6, 9, 19), (real[0], real[1], real[5]), strict=True):
        call = f"call +0x{partial:x} [in r8d={value}]"
        assert lines.count(call) == 1, brief
        page, raw, repeat = run(exe, path, [f"explain {entry:x} 1 {lines.index(call)}", "asm @1 1", query])
        assert page["lines"] == [{"rva": at, "text": call}] and repeat == brief, (page, repeat)
        assert raw["lines"][0]["rva"] == at and "call " in text(raw), raw
    for wrong in ("r8d=7", "r8d=11", "r8d=12", "edx=13", "rdx=13"):
        assert f"[in {wrong}]" not in text(brief), brief


def check_masked_entry_bits(exe, root):
    path = root / "masked-entry-bits.dll"

    def caller(start, target, result):
        return bytes.fromhex("48 83 ec 28") + relative_call(start+4, target) + bytes.fromhex(result+" 48 83 c4 28 c3")

    def sample(body, forwarded):
        function = bytes.fromhex(body).ljust(0x12, b"\xcc")
        functions = [function]
        if forwarded:
            functions.append(caller(0x1020, 0x1000, "83 c0 02"))
        target, entry = (0x1020, 0x1040) if forwarded else (0x1000, 0x1020)
        functions.append(caller(entry, target, "83 c0 09"))
        data, starts = program(functions)
        assert starts[-1] == entry
        struct.pack_into("<I", data, 0x98+16, entry)
        path.write_bytes(data)
        return target, entry+4

    # The third register is only read in a position already masked away
    # in these first cases. Registers, flags and the CALL remain queryable.
    masked = (
        ("0f b6 01 83 f0 01 85 d2 41 0f 94 c0 44 21 c0 c3", 2),
        ("0f b6 01 83 f0 01 85 d2 41 0f 94 c0 41 21 c0 44 89 c0 c3", 2),
        ("0f b6 01 83 f0 01 85 d2 41 0f 94 c0 44 85 c0 0f 95 c0 0f b6 c0 c3", 2),
        ("0f b6 01 85 d2 41 0f 94 c0 41 81 e0 ff000000 44 01 c0 c3", 2),
        ("0f b7 01 85 d2 66 41 b8 0100 4c 21 c0 c3", 2),
        ("0f b6 01 b2 07 84 f4 0f 95 c0 c3", 1),  # TEST AH,DH after MOVZX EAX
    )
    # A sign extension, conditional overwrite, implicit MUL, a reachable
    # unknown path or a loop can make the old bits significant again.
    retained = (
        ("0f b6 01 b2 07 80 cc 80 84 f4 0f 95 c0 c3", 0),
        ("8b 01 85 d2 75 03 0f b6 01 41 0f 94 c0 44 21 c0 c3", 3),
        ("0f be 01 83 f0 01 85 d2 41 0f 94 c0 44 21 c0 c3", 3),
        ("0f b6 01 83 f0 01 85 d2 41 0f 94 c0 44 09 c0 c3", 3),
        ("0f b6 01 85 d2 9f 41 0f 94 c0 44 21 c0 c3", 0),
        ("0f b6 01 85 d2 41 0f 94 c0 f7 21 44 21 c0 c3", 3),
        ("0f b6 01 85 d2 0f 45 01 41 0f 94 c0 44 21 c0 c3", 3),
        ("8b 01 85 d2 41 0f 94 c0 44 85 c0 0f 95 c0 0f b6 c0 c3", 3),
        ("0f b6 01 85 d2 41 0f 94 c0 44 21 c0 85 d2 74 06 8b 01 31 d2 eb f3 c3", 3),
    )
    for body, count in masked + retained:
        for forwarded in (False, True):
            target, at = sample(body, forwarded)
            brief, raw = run(exe, path, ["explain entry 18", f"asm rva:{at:x} 1"])
            line = next((line for line in text(brief).splitlines() if line.startswith(f"sub_{target:x}(")), "")
            assert (line.count(",")+1 if line else 0) == count, (body, forwarded, brief)
            assert raw["lines"][0]["rva"] == at and "call " in text(raw), raw
            if count and (body, count) in masked:
                page, previous = run(exe, path, ["explain entry 1", "asm @1 1"])
                assert page["lines"] == [{"rva": at, "text": line}] and previous == raw, (page, previous)


def check_prepared_live_call_navigation(exe, root):
    from test_native_elf_split import framed

    def synth(early, live):
        callee=0x10f0
        code=bytearray.fromhex('48 83 ec 08')
        def call():
            pc=0x1000+len(code)
            code.extend(b'\xe8'+struct.pack('<i',callee-pc-5))
            return pc
        first=None
        if early:
            code.extend(bytes.fromhex('bf 11 00 00 00'))
            first=call()
        for i in range(1,16):
            n=i*12
            code.extend((bytes((0xc7,0x46,n)) if n<128 else b'\xc7\x86'+struct.pack('<i',n))+struct.pack('<I',i))
        code.extend(bytes.fromhex('bf 09 00 00 00 41 ba 07 00 00 00'))
        last=call()
        store = '89 06' if live else '89 16'
        code.extend(bytes.fromhex(f'85 c0 74 02 {store} 48 83 c4 08 31 c0 c3'))
        data=framed([(0x1000,code,'44 0e10'),(callee,bytes.fromhex('89 f8 c3'),'')])
        struct.pack_into('<QQ',data,64+56+32,0x100,0x100)
        return data,first,last,callee

    path=root/"prepared-live-call-navigation.elf"
    for early,live in ((False,True),(True,True),(False,False)):
        data,first,last,callee=synth(early,live)
        path.write_bytes(data)
        expected=[first,last] if early else [last]
        n=len(expected)
        calls="calls direct:rva:1000"
        for mode in ("--session=full","--session"):
            commands=[calls,f"explain @{n}",calls,f"asm @{n} 1"]
            if early:
                commands += [calls,"explain @1",calls,"asm @1 1"]
            output=subprocess.check_output([exe,path, "--json=v1",mode,"--gpu=off"],
                       input=("\n".join(commands)+"\n").encode())
            replies=list(map(json.loads,output.splitlines()))
            assert len(replies)==len(commands) and all("error" not in r for r in replies),replies
            listed,page,again,raw=replies[:4]
            assert [r["rva"] for r in listed["lines"]]==expected,listed
            assert listed["lines"]==again["lines"],again
            assert raw["lines"][0]["rva"]==last and "call " in text(raw),raw
            assert page["lines"][0]["rva"]==0x105e,page
            shown=text(page)
            assert shown.count(f"sub_{callee:x}(9)")==1,shown
            assert f"sub_{callee:x}(17)" not in shown,shown
            invocation = f"sub_{callee:x}(9)"
            if live:
                assert invocation in shown.splitlines() and "[rsi]=eax" in shown,shown
            else:
                assert invocation not in shown.splitlines() and "[rsi]=edx" in shown,shown
            if early:
                _,first_page,_,first_raw=replies[4:]
                assert first_raw["lines"][0]["rva"]==first and "call " in text(first_raw),first_raw
                assert f"sub_{callee:x}(17)" in text(first_page),first_page
                assert f"sub_{callee:x}(9)" not in text(first_page),first_page


def check_forwarded_slot_aliases(exe, root):
    # Check the byte on each side of both ends of the loaded range.
    # RSP+112 is an incoming stack slot after reserving 72 bytes. RSP+64
    # is local. Only the former keeps its name after a later overwrite.
    path = root / "forwarded.dll"
    writes = ((1, "884c24", "884e"), (2, "66894c24", "66894e"), (4, "894c24", "894e"),
              (8, "48894c24", "48894e"), (4, "f30f114424", "f30f1146"),
              (8, "f20f114424", "f20f1146"), (16, "0f114424", "0f1146"))
    for n, load, store, reg, read in ((1, "8a4424", "88442420", "al", "0fb6442428"),
                                      (2, "668b4424", "6689442420", "ax", "0fb7442428"),
                                      (4, "8b4424", "89442420", "eax", "8b442428"),
                                      (8, "488b4424", "4889442420", "rax", "488b442428"),
                                      (4, "f30f107424", "f30f11742420", "xmm6.lo32", "f30f10442428"),
                                      (8, "f20f107424", "f20f11742420", "xmm6.lo64", "f20f10442428")):
        bodies = [bytes.fromhex(read + " ffd2 c3")]
        start = 0x1010
        commands, expected = [], []
        for width, direct, alias in writes:
            for d in sorted({-width, 1-width, n-1, n}):
                overlaps = d < n and d+width > 0
                for offset, before, copied in ((112, True, False), (112, True, True),
                                                (112, False, False), (112, False, True), (64, False, False)):
                    if copied:
                        # LEA RBX, [RSP+offset], then write through a copy in RSI.
                        write = f"488d5c24{offset:02x} 4889de {alias}{d & 255:02x}"
                    else:
                        write = f"{direct}{offset+d:02x}"
                    get = f"{load}{offset:02x}"
                    setup = write+get if before else get+write
                    code = bytes.fromhex("4883ec48 " + setup)
                    writer = start + len(code)
                    code += bytes.fromhex(store + " 31c0 8b09")
                    pc = start + len(code)
                    code += relative_call(pc, 0x1000) + bytes.fromhex("4883c448 c3")
                    bodies.append(code)
                    start += (len(code)+15)//16*16
                    if offset == 112:
                        source = "[rsp+112]" if before and overlaps else f"entry.slot5.u{n*8}"
                    else:
                        source = reg if overlaps else "[rsp+64]"
                    commands.append(f"explain call:rva:{pc:x} 1")
                    expected.append(f"mem{n*8}[rsp+32]={source}@+0x{writer:x}")
        data, entries = program(bodies)
        struct.pack_into("<I", data, 0x98+16, entries[1])
        path.write_bytes(data)
        for row, want in zip(run(exe, path, commands, mode="--session"), expected, strict=True):
            assert want in text(row), (want, row)


def check_submitted_inputs(exe, root):
    path = root / "submit.dll"

    def select(before, leaf=None, dest=0x1000):
        parts = [bytes.fromhex(leaf)] if leaf else []
        start = 0x1000 if not parts else 0x1000 + (len(parts[0]) + 15)//16*16
        code = bytes.fromhex("4883ec38 " + before)
        pc = start+len(code)
        parts.append(code+relative_call(pc, dest)+bytes.fromhex("4883c438 c3"))
        data, _ = program(parts)
        struct.pack_into("<I", data, 0x98+16, start)
        path.write_bytes(data)
        cmd = f"explain call:rva:{pc:x} 1"
        first, full, again = run(exe, path, [cmd, "explain entry 64", cmd], mode="--session")
        assert text(first) == text(again) and "[prior " not in text(full), (first, full, again)
        return text(first), text(full)

    # A self call alone cannot prove its layout. It still has exact
    # reaching instructions even when previous compact rows were merged.
    copies = " 4889fa 4889d9"
    seed = "41b8 0c000000 "
    row, _ = select(seed + copies)
    assert row == "call +0x1000 [prior r8d=12@+0x1004]", row
    # A long run of stack stores already keeps the local scan alive.
    # Pick up its earlier integer setter without crossing a clobber,
    # a newer use as scratch, or the end of the physical setup walk.
    stores = "c7442428 01000000 c7442420 02000000 8b09"
    for n, footer in ((14, "8b09"), (20, stores)):
        assert "prior r8d=12@+0x1004" in select(seed+"90 "*n+footer)[0]
        assert "r8d=12" not in select(seed+"90 "*(n+1)+footer)[0]
    for between in ("41b0 03", "4489c0", "45 0f 44 c1", "ffd3"):
        assert "r8d=12" not in select(seed+between+" 90 "*14+stores)[0], between
    row, _ = select("660fefc9" + copies)
    assert "prior xmm1=0@+0x1004" in row and "sub_1000(" not in row, row
    for changed in ("41b0 01", "450f44c1", "4c8903", "ffd3"):
        row, _ = select(seed + changed + copies)
        assert "r8d=12" not in row, row
    for setup, dest in (("85c0 7406 "+seed, 0x1000), (seed, 0x1004)):
        row, _ = select(setup + copies, dest=dest)
        assert "prior r8d=" not in row, row

    # An unrelated indirect exit can leave the caller open. Preserve a
    # local definition separately only if the destination reads the low
    # byte, possibly on one branch, before it is overwritten.
    open_exit = "85c0 7502 ffe0 "
    use_gpr = "4489c0 c3"
    for leaf in (use_gpr, "85c9 7401 c3 " + use_gpr):
        for setup, op in ((seed, "mov r8d,12"), ("4531c0 ", "xor r8d,r8d"),
                          ("4529c0 ", "sub r8d,r8d")):
            one, body = select(open_exit + setup + copies, leaf)
            assert one == f"call +0x1000 [path {op}@+0x101a]", one
            assert "jmp rax" in body and "[path " not in body, body
            answer, = run(exe, path, ["explain entry 64"], mode="--session")
            assert "partial: unresolved indirect jump" in answer["scope"], answer

    for leaf in ("c3", "4531c0 " + use_gpr, "41b0 00 " + use_gpr,
                 "ffd2 " + use_gpr, "85c9 7401 " + use_gpr):
        one, _ = select(open_exit + seed + copies, leaf)
        assert "[prior" not in one and "[path " not in one, one
    for setup in ("85c9 7406 " + seed, seed + "41b0 00", seed + "ffd3",
                  seed + "4c8903", seed + "450f44c1"):
        one, _ = select(open_exit + setup + copies, use_gpr)
        assert "[prior" not in one and "[path " not in one, one

    # Only the caller write and the low-part read are known here.
    # A subsequent indirect call keeps the rest of the layout open.
    load = "f3 0f 10 4f 04 "
    use = "f3 0f 11 4b 08 ff d2 c3"
    for setup, expected, register in (
            (load, "xmm1.lo32=[rdi+4]", "xmm1.lo32"),
            ("c5 fb 10 4f 08", "xmm1.lo64=[rdi+8]", "xmm1.lo64"),
            ("0f 28 ce", "xmm1=xmm6", "xmm1"),
            ("6641 0f 6e cb", "xmm1.lo32=r11d", "xmm1.lo32"),
            ("6649 0f 6e cd", "xmm1.lo64=r13", "xmm1.lo64"),
            ("66 0f3a 0a ce 03", "roundss xmm1, xmm6, 3", "xmm1.lo32"),
            ("c4 e3 51 0b ce 0b", "vroundsd xmm1, xmm5, xmm6, 11", "xmm1.lo64"),
            ("f3 0f 58 ce", "addss xmm1, xmm6", "xmm1.lo32"),
            ("f3 0f 5a ce", "cvtss2sd xmm1, xmm6", "xmm1.lo64")):
        selected, _ = select(setup + copies, use)
        assert f"[prior {expected}@+0x1014]" in selected and "sub_1000(" not in selected, selected
        pc = 0x1014 + len(bytes.fromhex(setup + copies))
        raw_query = f"origin rva:{pc:x},{register}"
        a, b = run(exe, path, [raw_query, raw_query.replace(".lo", ".f")], mode="--session")
        assert a["lines"] == b["lines"] and a["lines"][0]["rva"] == 0x1014, (a, b)
    last, _ = select(load + "f3 0f 10 4f 08" + copies, use)
    assert "xmm1.lo32=[rdi+8]@+0x1019" in last and "rdi+4" not in last, last
    for change in ("0f 28 f1", "ff d3"):
        assert "prior xmm1" not in select(load + change + copies, use)[0]
    assert "prior xmm1" not in select("85 c0 74 05 " + load + copies, use)[0]
    for inner in ("f3 0f 10 ce "+use, "66 0f ef c9 "+use, "ff d2 "+use,
                  "85 c0 74 01 c3 66 0f ef c9 "+use, "85 c0 74 01 "+use,
                  "f3 0f 11 53 08 ff d2 c3"):
        assert "prior xmm1" not in select(load + copies, inner)[0]
    # The second arm still observes the submitted value after the
    # first returns or overwrites it. It does not prove a full ABI.
    for prefix in ("85 c0 74 05 ", "85 c0 74 01 c3 ", "85 c0 74 04 660fefc9 "):
        selected, _ = select(load + copies, prefix + use)
        assert "xmm1.lo32=[rdi+4]" in selected and "sub_1000(" not in selected, selected

    # The immediate in ROUND is a mode. The rounded value comes
    # from XMM6. High lanes come from the old destination for legacy
    # encodings and from the separate first source for VEX.
    for prefix, lane, high in (("660f28cf 660f28f3 660f3a0ace03", 32, 32),
                               ("660f28ef 660f28f3 c4e3510bce0b", 64, 64)):
        code = bytes.fromhex(prefix)
        data, _ = program([code + b"\xc3"])
        path.write_bytes(data)
        cmd = f"origin rva:{0x1000+len(code):x},xmm1"
        low, full = run(exe, path, [cmd+f".lo{lane}", cmd+".u128"], mode="--session")
        assert f"entry xmm3.f{lane}" in text(low) and "xmm7" not in text(low), low
        assert f"xmm7[{high}..127]" in text(full), full

    # The callee only reads the low byte. The focused call retains
    # the submitted width even when the stored register is overwritten.
    leaf = "0fb6442428 0301 01d0 4401c0 4401c8 c3"
    args = " 31c0 4889d9 ba04000000 41b803000000 41b902000000"
    for store, bits in (("89442420", 32), ("4889442420", 64)):
        single, body = select(store+args, leaf)
        assert f"mem{bits}[rsp+32]" in single and "mem8[rsp+32]" in body, (single, body)
        assert f"mem{bits}[rsp+32]=0" not in single
    # One arm stores less. Neither that arm nor a high-byte disagreement
    # permits presentation as a common full-width literal.
    mixed, _ = select("85ff 7406 89442420 eb04 88442420"+args, leaf)
    assert mixed.endswith("mem8[rsp+32])"), mixed
    joined, _ = select("85ff 740a c7442420 01010000 eb08 c7442420 01020000"+args, leaf)
    assert joined.endswith("u8(1))") and "257" not in joined and "513" not in joined, joined

    # Ordinary spills can occupy the same offsets. With no complete
    # signature, show the register at its store only for an actual entry
    # read. The register need not retain that value until the call.
    store = "4889742420 31f6 8b09"
    read = "8b442428 ffd2 c3"
    for load in (read, "554889e5 488b4530 ffd2 5d c3", "4889e0 8b4828 ffd2 c3",
                 "4883ec28 8b442450 ffd2 4883c428 c3"):
        row, _ = select(store, load)
        assert "[prior mem64[rsp+32]=rsi@+0x1014]" in row and "sub_1000(" not in row, row
    row, _ = select("4889742420 897c2428 8b09", "488b442428 8b4c2430 ffd2 c3")
    assert "[prior mem64[rsp+32]=rsi@+0x1014,mem32[rsp+40]=edi@+0x1019]" in row, row
    for prefix, width in (("f3", 32), ("f2", 64)):
        row, _ = select(prefix+"0f11742420 0f57f6 8b09", prefix+"0f10442428 ffd2 c3")
        assert f"[prior mem{width}[rsp+32]=xmm6.lo{width}@+0x1014]" in row, row
    for load in ("8b442430 ffd2 c3", "ffd2 8b442428 c3", "4889442428 "+read,
                 "8844242a "+read, "488903 "+read, "85c9 7401 c3 "+read,
                 "488b4528 ffd2 c3", "488d442428 ffd2 c3"):
        assert "[prior mem" not in select(store, load)[0], load
    # A physical write survives a forward branch when both arms
    # observe the same entry slot, even at different widths.
    both = "85c9 7406 8b442428 ffd2 488b442428 ffd2 c3"
    row, _ = select(store, both)
    assert "[prior mem64[rsp+32]=rsi@+0x1024]" in row and "sub_1000(" not in row, row
    join = "85c9 7404 31c0 eb02 89d0 " + read
    assert "[prior mem64[rsp+32]=rsi@+0x1024]" in select(store, join)[0]
    frame = "4883ec28 " + both.replace("442428", "442450")
    assert "[prior mem64[rsp+32]=rsi@+0x1024]" in select(store, frame)[0]
    assert "[prior mem" not in select("89742420 31f6 8b09", both)[0]
    for load in (both.replace("8b442428", "8b442430", 1), "85c9 7403 488903 " + read,
                 "4889442428 " + both, "85c9 7409 4883ec08 8b442428 c3 " + read,
                 "85c9 7404 31c0 eb05 4889442428 " + read,
                 "85c9 7404 31c0 eb01 b88b442428 " + read,  # jump into an immediate
                 "85c9 747f " + read, "85c9 75fc " + read, "85c9 7402 " + read):
        assert "[prior mem" not in select(store, load)[0], load
    for write in ("89742420", "f30f11742420", "4889742420 88442421", "4889742420 8903",
                  "4889742420 488d442420", "85ff 7405 4889742420", "4889742420 ffd3"):
        assert "[prior mem" not in select(write+" 8b09", "488b442428 ffd2 c3")[0], write

    # A byte or word can be the first outgoing argument on the stack.
    # Require the matching read even for an immediate. The later local
    # does not become an argument just because it adjoins the byte.
    byte = "0fb6442428 ffd2 c3"
    word = "0fb7442428 ffd2 c3"
    for write, load, result in (("c6442420 ff c7442428 01000000", byte, "8[rsp+32]=255"),
                                ("88442420 31c0", byte, "8[rsp+32]=al"),
                                ("664489442420", word, "16[rsp+32]=entry.r8w")):
        row, _ = select(write+" 8b09", load)
        assert row.endswith("[prior mem"+result+"@+0x1014]"), row
    for load in (read, word, "c6442428 00 "+byte, "ffd2 0fb6442428 c3"):
        row, _ = select("c6442420 07 8b09", load)
        assert "[prior mem" not in row, row
    for head in ("4889742420", "8b442420", "488d442420"):
        row, _ = select(head+" c6442420 07 8b09", byte)
        assert "[prior mem" not in row, row

    # Preserve each write's address and width. The register may be
    # overwritten after the store, while its inputs must still be valid
    # when that store executes.
    def saved(setup, source, width=32, vector=False):
        prefix = "f3" if width == 32 else "f2"
        target = prefix+"0f10442428 ffd2 c3" if vector else read
        store = prefix+"0f11742420 0f57f6" if vector else ("48" if width == 64 else "")+"89442420 31c0"
        row, _ = select(setup+" "+store+" 8b09", target)
        pc = 0x1014 + len(bytes.fromhex(setup))
        assert f"mem{width}[rsp+32]={source}@+0x{pc:x}" in row, (setup, row)

    saved("0fb6442430", "u8([rsp+48])")
    saved("0fb7442430 884c2432", "u16([rsp+48])")
    saved("0fbe4704", "i8([rdi+4])")
    saved("0fbf442430", "i16([rsp+48])")
    saved("4863442430", "i32([rsp+48])", 64)
    saved("0fb6c3", "u8(bl)")
    saved("0fbfc7", "i16(di)")
    saved("488b442430", "[rsp+48]")  # low dword of a qword copy
    saved("0fbf442430", "rax", 64)  # sign extension only reached EAX
    for code in ("0fbf442430 884c2431", "0fb6442430 48890b", "0fb6c3 b701", "0fb6c0",
                 "0fbe4704 4889df", "0fbf442430 0f45c7", "488b442430 884c2436"):
        saved(code, "eax")

    # Both incoming edges must agree. A byte test cannot fix a dword.
    saved("85ff 7407 b805000000 eb05 b805000000", "5")
    saved("85ff 7407 b804000000 eb05 b805000000", "eax")
    saved("85c0 750d", "0")
    saved("83f82d 750d", "45")
    saved("83f82d 740d", "eax")
    saved("84c0 750d", "eax")
    saved("85c0 750e", "rax", 64)
    saved("4885c0 750e", "0", 64)

    for prefix, other, width in (("f3", "f2", 32), ("f2", "f3", 64)):
        saved(prefix+"0f10742430", "[rsp+48]", width, True)
        saved(prefix+"0f10742460", f"entry.slot5.u{width}", width, True)
        saved(prefix+"0f107708", "[rdi+8]", width, True)
        # Clobbered memory, base, YMM alias, implicit state change or different lane width.
        for code in (prefix+"0f10742430 884c2433", prefix+"0f107708 4889df", prefix+"0f107708 c5fc58f1",
                     prefix+"0f107708 0fae0b", prefix+"0f107708 c5fc77", other+"0f10742430"):
            saved(code, f"xmm6.lo{width}", width, True)
    saved("c5fa10742430", "[rsp+48]", 32, True)

    # RAX is only the transfer register. Give the address at the store
    # and keep its PC, including when RBP is just a physical register.
    save = " 4889442420 31c0 8b09"
    for address, source in (("488d442430", "rsp+48@+0x1019"),
                            ("488d45e0 488bd9", "rbp-32@+0x101b"),
                            ("488d442430 4889442428", "rsp+48@+0x101e")):
        row, body = select(address+save, read)
        assert row.endswith("[prior mem64[rsp+32]="+source+"]") and source not in body, (row, body)
    for code in ("488d440c30", "67488d442430", "488d442430 4883ec10", "488d45e0 488be9",
                 "488d442430 0f45c6", "488d442430 b401", "488d45e0 48f7e6", "488d45e0 87f0",
                 "488d45e0 ffd3", "85ff 7405 488d442430", "488d442430 85d2 7402 8bf0"):
        row, _ = select(code+save, read)
        assert "mem64[rsp+32]=rax@+" in row, row
    args = " 4989d9 4989f0 4c89e2 4c89e9"
    # Preserve both the loaded width and the zero-extended store width.
    row, _ = select("0fb7442430 89442420 8b09"+args, "8b442428 01c8 01d0 4401c0 4401c8 c3")
    assert row.endswith(",u32(u16([rsp+48]))@+0x1014)") and "mem32[" not in row, row
    row, _ = select("488d45e0"+save+args, "488b442428 01c8 01d0 4401c0 4401c8 c3")
    assert row.endswith(",rbp-32)"), row

    # A value loaded from a frame slot has brackets. The destination
    # supplies the exact width. Keep RAX if that source may have changed
    # before the store, including writes to just its first or last byte.
    for code, source in (("488b442430", "[rsp+48]@+0x1019"), ("488b45e0", "[rbp-32]@+0x1018"),
                         ("488b442430 48894c2428", "[rsp+48]@+0x101e"),
                         ("488b442430 f20f11442428", "[rsp+48]@+0x101f"),
                         ("488b442430 f30f11442438", "[rsp+48]@+0x101f"),
                         ("488b442430 0f29442440", "[rsp+48]@+0x101e"),
                         ("488b442430 884c2438", "[rsp+48]@+0x101d")):
        row, _ = select(code+save, read)
        assert row.endswith("[prior mem64[rsp+32]="+source+"]"), row
    for setup, bits, target in (("8a442430 88442420", 8, byte), ("668b442430 6689442420", 16, word),
                                ("8b442430 89442420", 32, read)):
        row, _ = select(setup+" 31c0 8b09", target)
        assert f"mem{bits}[rsp+32]=[rsp+48]@+" in row, row
    for code in ("8b442430", "488b442420", "65488b442430", "488b440c30", "488b45e0 488be9",
                 "488b442430 48894c242c", "488b442430 884c2430", "488b442430 884c2437",
                 "488b442430 f30f1144242d", "488b442430 0f11442428", "488b442430 f30f114528",
                 "488b442430 894b20", "488b442430 66894dd0", "488b442430 aa", "488b442430 ffd3"):
        row, _ = select(code+save, read)
        assert "mem64[rsp+32]=rax@+" in row, row

    # A non-stack base must still have its old value at the transfer.
    # RIP-relative LEA is resolved at the defining instruction.
    for code, source in (("488b4708", "[rdi+8]@+0x1018"), ("488b07", "[rdi]@+0x1017"),
                         ("488d4710 48894c2428", "rdi+16@+0x101d"),
                         ("488d05 e5ffffff", "image+0x1000@+0x101b")):
        row, _ = select(code+save, read)
        assert row.endswith("[prior mem64[rsp+32]="+source+"]"), row
    for code in ("488b4708 48894c2428", "488b4708 4889df", "488b4708 c7c702000000", "488b040f",
                 "488d05 55555555", "488b05 e5ffffff", "8d05 e6ffffff"):
        row, _ = select(code+save, read)
        assert "mem64[rsp+32]=rax@+" in row, row

    # The caller reserved 56 bytes. A load from +96 reads the incoming
    # fifth slot. Only writes before the load can destroy that origin.
    for code, source in (("488b442460", "5.u64@+0x1019"), ("488b442468", "6.u64@+0x1019"),
                         ("4889e5 488b4560", "5.u64@+0x101b"),
                         ("488b442460 c6442460 01", "5.u64@+0x101e")):
        row, full = select(code+save, read)
        assert row.endswith("[prior mem64[rsp+32]=entry.slot"+source+"]") and "entry.slot" not in full, row
    for setup, bits, target in (("8a442460 88442420", 8, byte), ("668b442460 6689442420", 16, word),
                                ("8b442460 89442420", 32, read)):
        row, _ = select(setup+" 31c0 8b09", target)
        assert f"mem{bits}[rsp+32]=entry.slot5.u{bits}@+" in row, row
    for code in ("488b442458", "488b442461", "488b4560", "4889442460 488b442460",
                 "894c2464 488b442460", "488d5c2460 8913 488b442460", "ffd3 488b442460",
                 "85ff 7402 89d0 488b442460", "488b442460 4889d8"):
        assert "entry.slot" not in select(code+save, read)[0], code
    assert "entry.slot" not in select("0fb6442460 89442420 31c0 8b09", read)[0]

    # Look at the entry copy before the store even if it is lost by
    # the time the call executes. A jump can skip the whole call.
    for setup, expected in (("48894c2420 31c9", "64[rsp+32]=entry.rcx@+0x1014"),
                            ("89d0 89442420 31c0", "32[rsp+32]=entry.edx@+0x1016"),
                            ("4889c8 85ff 740e 4889442420 31c0", "64[rsp+32]=entry.rcx@+0x101b")):
        row, body = select(setup+" 8b09", read)
        assert row.endswith("[prior mem"+expected+"]") and expected not in body, (row, body)
    # The converged copy pass also reaches beyond the short entry walk.
    distant = "4889c8" + " 90"*23
    row, body = select(distant+save, read)
    assert row.endswith("[prior mem64[rsp+32]=entry.rcx@+0x102e]") and "entry.rcx@" not in body, (row, body)
    for setup in ("89d0", "4889d0 48f7e1", "4889c8 b403", "4889c8 ffd3", "4889c8 85ff 7402 89d0",
                  distant+" b403"):
        assert "mem64[rsp+32]=rax@+" in select(setup+save, read)[0], setup

    # A closed layout can name an earlier register even after its
    # reuse. Different values *before* one store do not erase that
    # source, but two possible stores cannot share an address.
    leaf = "8b442428 01c8 01d0 4401c0 4401c8 c3"
    reuse = " 31c0 31db 8b09 4989d9 4989f0 4c89e2 4c89e9"
    for write, source in (("89442420", "eax@+0x1014"),
                          ("85db 7404 89f8 eb02 89f0 89442420", "eax@+0x101e"),
                          ("f30f11742420 0f57f6", "xmm6.lo32@+0x1014"),
                          ("660f7e742420 0f57f6", "xmm6.lo32@+0x1014")):
        row, full = select(write+reuse, leaf)
        assert row.endswith("mem32[rsp+32]="+source+")") and source not in full, (row, full)
    row, full = select("8b442430 89442420"+reuse, leaf)
    assert row.endswith(",u32([rsp+48]))") and "u32([rsp+48])" not in full, (row, full)
    for split in ("7406 89442420 eb04 895c2420", "7406 89442420 eb04 89442420",
                  "740a c7442420 04000000 eb04 89442420", "7406 89442420 eb08 c7442420 04000000"):
        row, _ = select("85db "+split+reuse, leaf)
        assert row.endswith("mem32[rsp+32])"), row

    # With EAX still live, a body can already name the register. Expand
    # its source once. Keep the load PC if the expression may change.
    live = " 8b09 4989d9 4989f0 4c89e2 4c89e9"
    for setup, value in (("8b442430 89442420", "u32([rsp+48])"),
                         ("8b4708 89442420 4889df", "u32([rdi+8])@+0x1014")):
        row, full = select(setup+live, leaf)
        assert row.endswith(","+value+")") and ",eax)" in full, (row, full)
    row, full = select("89d0 89442420"+live, leaf)
    assert row.endswith(",entry.edx)") and ",eax)" in full, (row, full)
    row, _ = select("8b442430 884c2431 89442420"+live, leaf)
    assert row.endswith(",u32([rsp+48])@+0x1014)"), row
    for setup in ("8b442430 85ff 7406 89442420 eb04 89442420",
                  "85ff 7405 8b4708 eb03 8b470c 89442420"):
        row, _ = select(setup+live, leaf)
        assert row.endswith(",eax)"), row

    # The store can be folded directly into either a list of physical
    # assignments or an ordered call. Give the source exactly once.
    for target in (read, leaf):
        for load, source in (("8b442430", "[rsp+48]"), ("8b442460", "entry.slot5.u32")):
            row, full = select(load+" 89442420 4889d1", target)
            if target == leaf:
                rhs = f"u32({source})" if source.startswith("[") else source
                assert row.endswith("," + rhs + ")") and "mem32[rsp+32]" not in row, row
            else:
                assert row.count("mem32[rsp+32]") == 1 and f"={source}@+0x1018" in row, row
            assert "mem32[rsp+32]=eax" in full and "@+0x1018" not in full, full
        row, _ = select("8b442430 884c2431 89442420 4889d1", target)
        if target == leaf:
            assert row.endswith(",u32([rsp+48])@+0x1014)"), row
        else:
            assert "mem32[rsp+32]=eax" in row, row

    # No incoming register or scalar remains to trigger a fresh rendering
    # after this indirect call. The stack assignment alone is sufficient.
    row, full = select("ffd3 488d05 e3ffffff 4889442420 41b902000000", read)
    assert row == "call +0x1000 [mem64[rsp+32]=image+0x1000@+0x101d,r9d=2]", row
    assert "mem64[rsp+32]=rax" in full and "@+0x101d" not in full, full

    # If only EAX is known, the selected row's address already identifies
    # its first instruction. A later store needs a separate origin point.
    row, _ = select("89442420 4889d1", leaf)
    assert row.endswith("mem32[rsp+32]=eax)"), row
    row, full = select("4989d9 89442420 4889d1", leaf)
    assert row.endswith("mem32[rsp+32]=eax@+0x1017)") and "@+0x1017" not in full, row

    # EDX can forward the low bytes of the caller's ECX. One path
    # through a 32-bit move prevents reusing the whole entry register.
    tail = " 8b03 b907000000"
    add = "8bc2 03c1 c3"
    wide = "488bc2 4803c1 c3"
    for op, low in (("8bc2", "ecx"), ("0fb6c2", "cl"), ("0fb7c2", "cx")):
        row, full = select("89ca"+tail, op+" 03c1 c3")
        assert row == f"sub_1000(7,entry.{low})" and "entry." not in full, (row, full)
    row, _ = select("4489c2 b907000000", add)
    assert row == "sub_1000(7,edx=entry.r8d)", row
    for copy in ("89ca", "89ca 4889d2", "4889ca 85ff 7402 89d2", "89ca 85db 75fc"):
        assert select(copy+tail, add)[0] == "sub_1000(7,entry.ecx)"
        assert select(copy+tail, wide)[0] == "sub_1000(u32(7),rdx)"
    for changed in ("b201", "99", "0f45d0", "ffd3", "85db 7404 89fa ebf8"):
        row, _ = select("89ca "+changed+tail, add)
        assert row == "sub_1000(7,edx)", row
    saved = "89cb "+relative_call(0x1016, 0x1000).hex()+" 89da"+tail
    assert select(saved, add)[0] == "sub_1000(7,entry.ecx)"
    pc = 0x1014+len(bytes.fromhex(saved))
    one, = run(exe, path, [f"explain call:rva:{pc:x} 1"], mode="--session")
    assert "assumes Win64 callee-save" in one["scope"], one

    # A positional -1 does not identify the high half. Preserve the
    # immediate's sign and recover the omitted destination width only
    # on the selected call. A full query keeps its shared rendering.
    take_low = "8bc1 c3"
    for write, expected in (("b9ffffffff", "u32(-1)"),
                            ("48c7c1ffffffff", "u64(-1)"),
                            ("48b90100000000000080", "u64(-0x7fffffffffffffff)")):
        row, full = select(write, take_low)
        assert row == f"sub_1000({expected})" and expected not in full, (row, full)
    assert select("b907000000", take_low)[0] == "sub_1000(7)"
    assert select("b9ffffffff", "488bc1 c3")[0] == "sub_1000(u32(-1))"
    assert select("b907000000 baffffffff", add)[0] == "sub_1000(7,edx=-1)"
    # All four input registers are overwritten, so no entry-copy
    # annotation is available to trigger the detailed rendering.
    setup = "b9ffffffff ba07000000 41b804000000 41b901000000"
    row, full = select(setup, "8bc1 01d0 4401c0 4401c8 c3")
    assert row == "sub_1000(u32(-1),edx=7,4,1)" and "u32(-1)" not in full, (row, full)
    pc = 0x1014+len(bytes.fromhex(setup))
    warm, focus = run(exe, path, ["explain entry 64", f"explain call:rva:{pc:x} 1"], mode="--session")
    assert text(warm) == full and text(focus) == row, (warm, focus)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check_forwarded_slot_aliases(Path(sys.argv[1]).resolve(), Path(tmp))
        check_submitted_inputs(Path(sys.argv[1]).resolve(), Path(tmp))
        check_prepared_live_call_navigation(Path(sys.argv[1]).resolve(), Path(tmp))
        check(Path(sys.argv[1]).resolve(), Path(tmp))
        check_entry_copies(Path(sys.argv[1]).resolve(), Path(tmp))
        check_local_retry(Path(sys.argv[1]).resolve(), Path(tmp))
        check_call_bytes(Path(sys.argv[1]).resolve(), Path(tmp))
        check_scheduled_labels(Path(sys.argv[1]).resolve(), Path(tmp))
        check_bound_results(Path(sys.argv[1]).resolve(), Path(tmp))
        check_project_inputs(Path(sys.argv[1]).resolve(), Path(tmp))
        check_narrow_arguments(Path(sys.argv[1]).resolve(), Path(tmp))
        check_member_addresses(Path(sys.argv[1]).resolve(), Path(tmp))
        check_pointer_bases(Path(sys.argv[1]).resolve(), Path(tmp))
        check_untyped_wrapper(Path(sys.argv[1]).resolve(), Path(tmp))
        check_jump_setup(Path(sys.argv[1]).resolve(), Path(tmp))
        check_prepared_inputs(Path(sys.argv[1]).resolve(), Path(tmp))
        check_observed_inputs(Path(sys.argv[1]).resolve(), Path(tmp))
        check_padded_call_extent(Path(sys.argv[1]).resolve(), Path(tmp))
        check_predecessor_preparation_budget(Path(sys.argv[1]).resolve(), Path(tmp))
        check_indexed_call_evidence(Path(sys.argv[1]).resolve(), Path(tmp))
        check_guarded_signature(Path(sys.argv[1]).resolve(), Path(tmp))
        check_call_setup_extras(Path(sys.argv[1]).resolve(), Path(tmp))
        check_ordered_arguments(Path(sys.argv[1]).resolve(), Path(tmp))
        check_selected_setters(Path(sys.argv[1]).resolve(), Path(tmp))
        check_ordered_inputs(Path(sys.argv[1]).resolve(), Path(tmp))
        check_automatic_call_extras(Path(sys.argv[1]).resolve(), Path(tmp))
        check_repeated_imports(Path(sys.argv[1]).resolve(), Path(tmp))
        check_imported_conditions(Path(sys.argv[1]).resolve(), Path(tmp))
        check_cpp_imports(Path(sys.argv[1]).resolve(), Path(tmp))
        check_gnu_unwind_inputs(Path(sys.argv[1]).resolve(), Path(tmp))
        check_stack_peer_proof(Path(sys.argv[1]).resolve(), Path(tmp))
        check_call_path_evidence(Path(sys.argv[1]).resolve(), Path(tmp))
        check_scalar_sign_mask(Path(sys.argv[1]).resolve(), Path(tmp))
        check_deferred_layouts(Path(sys.argv[1]).resolve(), Path(tmp))
        check_physical_literal_budget(Path(sys.argv[1]).resolve(), Path(tmp))
        check_masked_entry_bits(Path(sys.argv[1]).resolve(), Path(tmp))
        check_lifetime_aliases(Path(sys.argv[1]).resolve(), Path(tmp))
        check_repeated_destructors(Path(sys.argv[1]).resolve(), Path(tmp))
        check_names(Path(sys.argv[1]).resolve(), Path(tmp))
        check_msvc_returns(Path(sys.argv[1]).resolve(), Path(tmp))
        check_switch_returns(Path(sys.argv[1]).resolve(), Path(tmp))
    print("[PASS] native call setup and typed arguments")
