"""Balanced x86-64 frames and saved copies in the compact view."""
from pathlib import Path
import struct
import sys
import tempfile

from test_native_callsite import run, text
from test_native_debug import metadata, with_elf
from test_native_elf_exits import invoice, wrapper
from test_native_query import program


def bill(code, issue=None):
    # Two separate units describe invoice and add_tax. Extend the second
    # declaration with six more pointer arguments for the stack-slot case.
    sections = metadata(0x401020, issue=issue)
    info = sections[".debug_info"]
    if issue == "seven":
        pointer = info[-6:-2]
        info[-2:-2] = b"".join(b"\x07item%d\0" % i + pointer for i in range(6))
        struct.pack_into("<I", info, 0, len(info)-4)
    caller = metadata(0x401000)[".debug_info"].replace(b"add_tax\0", b"invoice\0")
    caller = caller.replace(struct.pack("<QI", 0x401000, 9), struct.pack("<QI", 0x401000, len(code)))
    info += caller
    data = with_elf(sections)
    assert len(code) <= 32
    data[0x200:0x200+len(code)] = code
    for size in (0x428, 0x528):
        struct.pack_into("<Q", data, size, len(code))
    return data


def check(exe, root):
    path = root/"billing.dll"

    def pe(code, note=""):
        path.write_bytes(program([bytes.fromhex(code)])[0])
        compact, full, raw = run(exe, path, ["explain 1000 40", "explain detail=full 1000 40", "asm func:1000 40"], note)
        return text(compact), text(full), text(raw)

    # A frame shorthand retains both original boundaries. ADC reads
    # the borrow from SUB, so it must not acquire an ENTER spelling.
    prologue="55 48 89 e5 48 83 ec 40 "
    epilogue=" 48 83 c4 40 5d c3"
    frame=prologue+"31 c0 48 89 4d 10 8b 45 10 01 d0"+epilogue
    compact,full,raw=pe(frame)
    assert compact.startswith("enter 64\n") and "push(rbp)" in full and "push rbp" in raw,(compact,full,raw)
    page,asm,nxt=run(exe,path,["explain 1000 1","asm @1 3","explain 1000 1 1"])
    assert text(page)=="enter 64" and [r["rva"] for r in asm["lines"]]==[0x1000,0x1001,0x1004]
    assert nxt["lines"][0]["rva"]==0x1008,nxt
    assert "enter " not in pe(prologue+"11 d0 48 89 4d 10"+epilogue)[0]
    assert "enter " not in pe(frame,"1001 ; frame base\n")[0]

    begin = "53 48 83 ec 20 "
    end = "48 83 c4 20 5b "
    # Both exits perform useful calculations *after* the last pop.
    two = begin+"85 d2 74 0c 8b 41 08 "+end+"83 c0 01 c3 8b 41 10 "+end+"83 c0 02 c3"
    compact, full, raw = pe(two)
    assert "rsp" not in compact and "push" not in compact and "pop" not in compact, compact
    assert compact.count("ret") == 2 and "eax+=1" in compact and "eax+=2" in compact, compact
    for body in (full, raw):
        assert "rsp" in body and "push" in body and body.count("pop") == 2, body
    prefix, nxt, page, asm = run(exe, path, ["explain 1000 2", "next", "explain 1000 1", "asm @1 2"])
    assert (text(prefix)+"\n"+text(nxt)).splitlines() == compact.splitlines()[:4]
    assert page["lines"][0]["rva"] == 0x1005 and asm["lines"][0]["rva"] == 0x1005, (page, asm)
    for note in ("1000 ; invoice entry\n", "100c ; invoice recovery\n", "1010 ; invoice pop\n"):
        result = pe(two, note)[0]
        assert "invoice" in result and "rsp" in result, result

    # An early exit bypasses the whole frame. The result on this path
    # must stay independent of all saves on the longer path.
    delayed = "85 d2 74 11 "+begin+"8b 41 08 "+end+"83 c0 01 c3 31 c0 c3"
    result = pe(delayed)[0]
    assert "rsp" not in result and result.count("ret") == 2, result
    for bad in (two.replace("74 0c", "74 08"),  # edge skips restore
                two.replace("83 c0 01", "0f b6 c3"),  # reads BL after restoring RBX
                two.replace("83 c0 01", "83 c3 01"),  # writes the restored RBX
                two.replace("83 c0 01", "83 d0 01"),  # ADC consumes deallocation flags
                two.replace("8b 41 08", "8b 04 24"),  # explicit stack read
                "89 cb "+two,                         # clobber before saving
                begin+"8b 41 08 "+end+"eb fe"):       # no ordinary return
        result = pe(bad)[0]
        assert "rsp" in result, (bad, result)

    path = root/"billing.so"

    def elf(setup="53 55 50 48 89 fb", after="48 8b 4b 08", issue=None, note="", indirect=False, code=""):
        first = bytes.fromhex(setup)
        call = bytes.fromhex("ff d0") if indirect else b"\xe8"+struct.pack("<i", 0x20-len(first)-5)
        tail = bytes.fromhex(after+" 48 83 c4 08 5d 5b c3")
        data = bill(first+call+tail, issue)
        if code:
            assert len(bytes.fromhex(code)) == 9
            data[0x220:0x229] = bytes.fromhex(code)
        path.write_bytes(data)
        return tuple(map(text, run(exe, path, ["explain 1000 40", "explain detail=full 1000 40", "asm func:1000 40"], note)))

    compact, full, raw = elf()
    assert "rbx" not in compact and "rsp" not in compact and "order->line" in compact, compact
    assert "rbx = order" in full and "mov rbx, rdi" in raw, (full, raw)
    for args in (dict(issue="seven"), dict(issue="variadic"), dict(indirect=True),
                 dict(code="48 8b 43 08 66 03 07 90 c3"),  # unexpected RBX input
                 dict(code="48 8b 44 24 08 66 03 07 c3")):  # stack argument contradicts type
        result = elf(**args)[0]
        assert "rbx=order" in result and "rsp" in result, result
    for args in (dict(setup="53 55 89 f0 50 48 89 fb"),  # initialized RAX may pass a value
                 dict(after="48 8b 0c 24")):           # actual alignment-slot read
        result = elf(**args)[0]
        assert "rsp" in result, result
    for after in ("0f b6 cb", "48 8d 4b 08", "48 8b 4b 10", "48 89 d9 8a d7", "48 0f 44 cb"):
        result = elf(after=after)[0]
        assert "rbx=order" in result, (after, result)
    result = elf(note="1003 ; original invoice copy\n")[0]
    assert "original invoice copy" in result and "rbx=order" in result, result


def check_interleaved_saves(exe, root):
    path = root/"registers.dll"
    prefix = "55 48 89 e5 41 57 49 89 cf 41 56 49 89 d6 41 55 4d 89 c5 41 54 4d 89 cc 53 48 83 ec 20 "
    work = "8b 41 04 85 c0 74 0a 03 42 0c 83 c0 08 83 f0 2a 90 83 c0 01 83 e0 7f 83 c8 20 2b 42 10 "
    suffix = "48 83 c4 20 5b 41 5c 41 5d 41 5e 41 5f 5d c3"

    def write(move="49 89 cf"):
        code = bytes.fromhex(prefix.replace("49 89 cf", move)+work+suffix)
        path.write_bytes(program([code])[0])

    write()
    raw, full, page, following, explicit, whole, after, again, brief = run(exe, path, [
        "asm func:1000 64", "explain detail=full 1000 64", "explain 1000", "next",
        "explain 1000 12", "explain 1000 64", "asm func:1000 64",
        "explain detail=full 1000 64", "explain 1000"])
    assert page == brief and raw == after and full == again
    assert text(page).startswith("enter 0\npush r15..r12,rbx\nr15=rcx\nr14=rdx\nr13=r8\nr12=r9\nrsp-=32\n")
    assert "if (eax) {" in text(page) and "[rdx+12]" in text(page), page
    assert text(raw).index("push r15") < text(raw).index("mov r15") < text(raw).index("push r14")
    assert text(full).index("push(r15)") < text(full).index("r15 =") < text(full).index("push(r14)")
    assert "enter " not in text(full) and "enter " not in text(raw)
    assert page["next_skip"] < explicit["next_skip"] == 12
    assert text(explicit).splitlines() == text(whole).splitlines()[:12]
    assert text(page)+"\n"+text(following) == text(whole), (page, following, whole)
    pushes, original, move = run(exe, path, ["explain 1000 1 1", "asm @1 3", "explain 1000 1 2"])
    assert pushes["lines"][0]["rva"] == 0x1004 and move["lines"][0]["rva"] == 0x1006
    assert [r["rva"] for r in original["lines"]] == [0x1004, 0x1006, 0x1009], original

    noted, = run(exe, path, ["explain 1000 32"], "1009 ; saved r14\n")
    assert "push r14 // saved r14" in text(noted) and "enter 0" not in text(noted), noted

    # An address computed from RBP is independent of the next pushes.
    # A memory read, a use of RSP, or a write to any part of R14 is not.
    write("4c 8d 7d f0")
    page, = run(exe, path, ["explain 1000"])
    assert "push r15..r12,rbx\nr15=rbp-16" in text(page), page
    for move in ("49 89 ce", "41 b6 ff", "4c 8b 3c 24", "4c 8d 7c 24 18",
                 "48 89 e2", "89 e2", "75 03 49 89 cf"):
        write(move)
        page, = run(exe, path, ["explain 1000 64"])
        assert "push r15\n" in text(page) and "push r14" in text(page), (move, page)


def check_terminal_path(exe, root):
    path = root / "invoice.so"

    def views(data, note=""):
        path.write_bytes(data)
        brief, full, raw = run(exe, path, ["explain 1000 64", "explain detail=full 1000 64", "asm func:1000 64"], note)
        assert "push(rbx)" in text(full) and "push rbx" in text(raw), (full, raw)
        return text(brief)

    # The terminal import retains its setup and call. Only the ordinary
    # returning path must have a balanced frame.
    for direct in (True, False):
        q = views(invoice(indirect=not direct))
        assert "push" not in q and "pop" not in q and q.count("abort")==1 and q.count("call")==1, q
        assert "rbx=rdi" in q and "eax=[rbx+24]" in q and "ret" in q, q
    wrong_pop = invoice()
    wrong_pop[0x20f] = 0x5d
    for data in (wrong_pop, wrapper(), invoice(extra=True), invoice(name="invoice_stop"), invoice(register=True)):
        q = views(data)
        assert "push rbx" in q and "pop" in q, q
    q = views(invoice(), "100f ; keep restore\n")
    assert "push rbx" in q and q.count("keep restore")==1, q


def check_fixed_exits(exe, root):
    path = root/"saved.dll"

    def views(code, records, project=""):
        image, _ = program([code])
        if records:
            info = bytes.fromhex(records)
            pdata = struct.unpack_from("<I", image, 0x98+136)[0]
            struct.pack_into("<I", image, len(image)-4, pdata+12)
            for off in (48, 56):
                struct.pack_into("<I", image, 0x98+240+off, 12+len(info))
            image += info
        path.write_bytes(image)
        full, brief, raw, again = run(exe, path, ["explain detail=full 1000 64", "explain 1000 64",
                                                 "asm func:1000 64", "explain detail=full 1000 64"], project)
        assert full == again and "push" in text(full) and "pop rbx" in text(raw), (full, raw)
        return brief

    # The unknown call might have additional stack arguments. Its XMM
    # save and reload must still appear exactly once, around all the work.
    setup = "53 48 83 ec 40 0f 29 74 24 30 "
    work = "48 89 cb 0f 28 f1 0f 11 44 24 20 48 85 c9 74 05 ff d2 48 89 19 "
    tail = "0f 28 74 24 30 48 89 d8 48 83 c4 40 5b c3"
    code = setup+work+tail
    proof = "01 0a 04 00 0a 68 03 00 05 72 01 30"
    q = views(bytes.fromhex(code), proof)
    body = text(q)
    assert "rsp=entry.rsp-72" in q["scope"] and "push" not in body and "pop" not in body, q
    terms = ("aligned128[rsp+48]=xmm6", "[rsp+32]=xmm0", "call rdx", "[rcx]=rbx",
             "xmm6=aligned128[rsp+48]", "return rbx")
    assert all(body.count(s)==1 for s in terms), q
    assert list(map(body.index, terms))==sorted(map(body.index, terms)), q
    for bad in (code.replace("44 24 20", "44 24 28"),    # crosses the XMM save
                code.replace("44 24 20", "44 24 40"),    # overwrites pushed RBX
                code.replace("48 89 cb", "48 8d 5c 24 20"),  # stack address escapes
                code.replace("74 05", "74 0a"),          # skips the reload
                code.replace("48 85 c9", "48 11 c9")):   # ADC reads allocation flags
        q = views(bytes.fromhex(bad), proof)
        assert "push" in text(q) and "entry.rsp" not in q["scope"], q
    for records in ("", proof.replace("68 03", "68 02")):
        assert "push" in text(views(bytes.fromhex(code), records))
    marked = views(bytes.fromhex(code), proof, "1005 ; save vector\n")
    assert "push" in text(marked) and text(marked).count("save vector")==1, marked

    # Ten independent checks share exactly one normal epilogue. The
    # escaped local prevents hiding the frame. Keep the actions visible
    # once, in the order in which every normal return executes them.
    def checks(end="0f 28 74 24 30 48 83 c4 40 5b c3", step=0, extra=""):
        body = b""
        for i in range(10):
            test = bytes.fromhex("45 85 c0" if i%2 else "85 c9")
            store = bytes.fromhex("89 43")+bytes([4*(i%3)])
            skip = len(store)+len(body)+(step if i==0 else 0)
            body = test+b"\x74"+bytes([skip])+store+body
        return bytes.fromhex(setup+"48 8d 5c 24 20 "+extra)+body+bytes.fromhex(end)

    code = checks()
    brief = views(code, proof)
    rule = "before ret { xmm6=aligned128[rsp+48]; rsp+=64; pop rbx }"
    t = text(brief)
    assert t.count(rule)==1 and "goto" not in t and t.count(") ret")==9, brief
    assert t.count("]=eax")==10 and t.endswith("ret"), brief
    row = t.splitlines().index(rule)
    page, raw = run(exe, path, [f"explain 1000 1 {row}", "asm @1 1"])
    ip = 0x1000+len(code)-11
    assert page["lines"]==[{"rva":ip, "text":rule}], page
    assert raw["lines"][0]["rva"]==ip and text(raw).startswith("movaps xmm6,"), raw
    for bad in (checks(step=5),  # one path skips the XMM reload
                checks(extra="85 c9 75 01 c3"),  # distinct return
                checks("0f 28 74 24 20 48 83 c4 40 5b c3"),  # mismatched spill
                checks("0f 28 74 24 30 89 03 48 83 c4 40 5b c3"),  # observable store
                checks("0f 28 74 24 30 48 83 c4 38 5b c3")):  # mismatched allocation
        kept = text(views(bad, proof))
        assert "before ret" not in kept and "pop rbx" in kept, kept
    for records in ("", proof.replace("68 03", "68 02")):
        assert "before ret" not in text(views(code, records))
    assert "before ret" not in text(views(code, proof, "1005 ; keep save\n"))

    # A separately emitted early return and a shared return have
    # byte-identical restores. Neither path can lose its own writes.
    restore = "0f 28 74 24 30 48 83 c4 40 5b c3"

    def split(first=restore, status="", step=0):
        branch = bytes.fromhex("89 d0 "+first)
        extra = "85 d2 75 "+format(len(branch), "02x")+" "+branch.hex()
        return checks(status+restore, step, extra)

    for status, action in (("", "ret"), ("31 c0 ", "ret [eax=0]"), ("b8 02 00 00 00 ", "ret [eax=2]")):
        body = text(views(split(status=status), proof))
        assert body.count(rule)==1 and "goto" not in body and sum(s.endswith(") "+action) for s in body.splitlines())==9, body
        assert "if (!edx) ret [eax=edx]" in body and body.count("]=eax")==10, body
        page, raw = run(exe, path, [f"explain 1000 1 {body.splitlines().index(rule)}", "asm @1 1"])
        assert page["lines"]==[{"rva":0x1015, "text":rule}], page
        assert raw["lines"][0]["rva"]==0x1015 and text(raw).startswith("movaps xmm6,"), raw

    # A side effect before the common sequence stays in that path.
    early = text(views(split("89 03 "+restore), proof))
    assert early.count(rule)==1 and "[rbx]=eax=edx\n ret" in early, early
    for variant in (split(restore.replace("24 30", "24 20")),
                    split(restore.replace("c4 40", "c4 30")),
                    split(restore.replace("c4 40", "c4 40 89 d0")),
                    split(step=5)):
        kept = text(views(variant, proof))
        assert "before ret" not in kept and "pop rbx" in kept, kept

    # The live XMM0 prevents inferring a scalar result. Show an explicit
    # status write before applying the shared restores, including the
    # optional move into EAX. Never substitute a load or an unrelated GPR.
    def relay(copy="89 d8", write="31 db"):
        # An outer branch enters the status write. An inner branch
        # bypasses that write and goes straight to the reloads.
        reset = bytes.fromhex(write)
        body = b""
        for i in range(17):
            store = bytes.fromhex("89 43")+bytes([4*(i%3)])
            skip = len(store)+len(body)+(len(reset) if i%2 else 0)
            body = bytes.fromhex("85 c9 74")+bytes([skip])+store+body
        end = "0f 28 74 24 30 "+copy+" 48 83 c4 40 5b c3"
        return bytes.fromhex(setup+"48 8d 5c 24 20 0f 57 c0")+body+reset+bytes.fromhex(end)
    for code, status in ((relay(), "ebx=0"), (relay("", "31 c0"), "eax=0"),
                         (relay("89 d8", "89 c3"), "ebx=eax")):
        body = text(views(code, proof))
        assert body.count("before ret")==1 and "goto" not in body and body.count("]=eax")==17, body
        assert "if (!ecx) ret ["+status+"]" in body, body
        assert ("; eax=ebx;" in body)==status.startswith("ebx"), body
    for code in (relay(""), relay("8b 03"), relay("", "8b 03"), relay("89 d8", "31 d2")):
        body = text(views(code, proof))
        assert "ret [" not in body and "goto" in body, body

    # With the result width known, a constant can stand for EAX. An
    # intervening MOV into EAX changes the result and blocks this fold.
    def scalar_exit(write, copy=""):
        body = b""
        for i in range(17):
            skip = len(body)+(len(write) if i%2 else 0)
            body = bytes.fromhex("89 d0 85 c9 74")+bytes([skip])+body
        prologue = bytes.fromhex("53 48 83 ec 40 48 8d 5c 24 20")
        code = prologue+body+write+bytes.fromhex(copy+" 48 83 c4 40 5b c3")
        return text(views(code, "01 05 02 00 05 72 01 30"))

    for write, result in (("31 c0", "0"), ("b8 01 00 00 00", "1")):
        body = scalar_exit(bytes.fromhex(write))
        assert "before ret { rsp+=64; pop rbx }" in body and "goto" not in body, body
        assert "if (!ecx) return "+result in body, body
        replaced = scalar_exit(bytes.fromhex(write), "89 d8")
        assert "before ret { eax=ebx;" in replaced and "return "+result not in replaced, replaced

    # A recursive function passes a pointer to one private qword. Follow
    # the live alias from the entry, the LEA, and the return from the call.
    def recursive(reg=0, read="", before="", after="", slot="20", other="", offset=0, store=None):
        load = read or ("48 8b 01", "48 8b 02", "49 8b 00")[reg]
        head = bytes.fromhex("53 48 83 ec 30 "+load+" 48 85 c0 74")
        lea = (" 48 8d 4c 24 ", " 48 8d 54 24 ", " 4c 8d 44 24 ")[reg]
        store = "48 89 44 24 "+slot if store is None else store
        send = bytes.fromhex(before+lea+slot+" "+store+" "+other+" e8")
        arm = send+struct.pack("<i", offset-len(head)-1-len(send)-4)+bytes.fromhex(after+" eb 02")
        return head+bytes([len(arm)])+arm+bytes.fromhex("31 c0 48 83 c4 30 5b c3")

    proof = "01 05 02 00 05 52 01 30"
    for reg, name in enumerate(("rcx", "rdx", "r8")):
        q = views(recursive(reg), proof)
        assert "rsp=entry.rsp-56" in q["scope"] and "push" not in text(q), q
        for term in ("rax=["+name+"]", name+"=rsp+32", "[rsp+32]=rax", "call +0x1000"):
            assert text(q).count(term)==1, q
    killed = views(recursive(slot="28", after="89 d1 48 89 cb"), proof)
    assert "push" not in text(killed) and "ecx=edx" in text(killed), killed
    for issue in (dict(read="48 8b 41 08"), dict(read="48 89 11 48 8b 01"),
                  dict(read="67 48 8b 01"), dict(before="48 89 cb"), dict(before="b1 00"),
                  dict(before="48 8b 44 24 60"), dict(after="48 89 cb"), dict(other="48 89 cb"),
                  dict(store="89 44 24 20"), dict(store="48 89 44 24 28"), dict(store=""),
                  dict(store="74 05 48 89 44 24 20"),
                  dict(slot="18"), dict(slot="30"), dict(offset=5)):
        q = views(recursive(**issue), proof)
        assert "push" in text(q) and "entry.rsp" not in q["scope"], (issue, q)
    assert "push" in text(views(recursive(), proof.replace("52", "42")))

    # Each self call starts at the real entry. Its input area begins
    # above its own return address and must fit in the caller's allocation.
    # With 56 bytes of saves and locals, the last qword starts at 104.
    def self_calls(read="48 8b 44 24 68", targets=(0,), prefix="", before=""):
        start = bytes.fromhex("53 48 83 ec 30 "+read+" 85 c9 74")
        arm = bytearray.fromhex("ff c9 "+before)
        for target in targets:
            arm += bytes.fromhex(prefix+" e8")
            arm += struct.pack("<i", target-len(start)-1-len(arm)-4)
        return start+bytes([len(arm)])+arm+bytes.fromhex("48 83 c4 30 5b c3")

    for load in ("48 8b 44 24 40", "48 8b 44 24 60", "48 8b 44 24 68", "0f b6 44 24 6f"):
        for targets in ((0,), (0, 0)):
            q = views(self_calls(load, targets), proof)
            assert "rsp=entry.rsp-56" in q["scope"] and "push" not in text(q) and "pop" not in text(q), q
            assert text(q).count("call +0x1000") == len(targets) and "[rsp+" in text(q), q
    for code in (
        self_calls("48 8b 44 24 69"),  # one byte of the caller's saved RBX
        self_calls("0f b6 44 24 70"),
        self_calls("48 8b 44 24 30"),  # own save
        self_calls("48 8b 44 24 38"),  # return address
        self_calls(targets=(0, 1)),     # also enters after PUSH
        self_calls(prefix="3e"),
        self_calls(before="48 89 e2"),  # takes the current RSP
        self_calls(before="48 8d 54 24 20"),
        self_calls(before="85 d2 75 ec"),  # conditional edge to entry
    ):
        q = views(code, proof)
        assert "push" in text(q) and "entry.rsp" not in q["scope"], (code.hex(), q)
    assert "push" in text(views(self_calls(), proof.replace("52", "42")))


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(sys.argv[1]).resolve(), Path(tmp))
        check_interleaved_saves(Path(sys.argv[1]).resolve(), Path(tmp))
        check_terminal_path(Path(sys.argv[1]).resolve(), Path(tmp))
        check_fixed_exits(Path(sys.argv[1]).resolve(), Path(tmp))
    print("[PASS] balanced branch frames and saved parameters")
