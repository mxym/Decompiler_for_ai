"""Static stack provenance across joins and loops. The fixtures never execute."""
import struct
import sys
import tempfile
from pathlib import Path

from test_native_elf import image as elf_image
from test_native_origin_joins import session, text
from test_native_query import program


def check_frame_suffix(exe, path):
    # More than 64 predecessor blocks. A short local history cannot
    # decide whether a later RBP store aliases the outgoing RSP slot.
    diamonds = "85c9740190 " * 36
    base = "488d6c2428 "
    put = "c7442420 78563412 "
    slot = "c745f8 07000000 "
    left = "85c97407 " + base + "eb05 "
    cases = [
        (base + diamonds + put + "894d00", ["u32(0x12345678)"]),
        (base + diamonds + slot, ["u32(7)"]),
        # The same frame can precede the remaining saves and SUB.
        # Confirm the total on every route, including a very long prefix.
        ("4889e5 53 4883ec20 " + diamonds*4 + slot, ["u32(7)"]),
        ("4889e5 85c9740353eb0152 4883ec20 " + diamonds + slot, ["u32(7)"]),
        ("4889e5 85c9740153 4883ec20 " + diamonds + slot, []),
        ("4889e5 53 5d 4883ec28 " + diamonds + slot, []),
        ("4889e5 53 4829c4 " + diamonds + slot, []),
        (left + base + diamonds + slot, ["u32(7)"]),
        (left + "488d6c2420 " + diamonds + put + "894d00", []),
        (base + diamonds + put + "884dfb", ["low24: u24(0x345678)", "high8: mov [rbp-0x05], cl ; entry cl (Win64 arg1)"]),
        # Save RSP in RAX before PUSH, use it to establish RBP. A
        # replacement of that alias makes the relation unprovable.
        ("4889e0 53 488d6820 " + diamonds + put + "884dfb", ["low24: u24(0x345678)", "high8: mov [rbp-0x05], cl ; entry cl (Win64 arg1)"]),
        ("4889e0 53 4889c8 488d6820 " + diamonds + put + "884dfb", []),
        (base + diamonds + put + "8902", []),
        (base + diamonds + "4889cd " + diamonds + slot, []),
        (base + diamonds + "85c97409 " + slot + "eb07 c745f8 09000000", ["u32(7)", "u32(9)"]),
        (base + diamonds + "85c97409 " + slot + "eb07 c745f4 09000000", []),
    ]
    image, entries = program([bytes.fromhex(code+" c3") for code, _ in cases])
    path.write_bytes(image)
    queries = [f"origin rva:{ip+len(bytes.fromhex(code)):x},mem32[rsp+32]"
               for ip, (code, _) in zip(entries, cases)]
    for compact in (False, True):
        pages = session(exe, path, *queries, *reversed(queries), compact=compact)
        scope = ""
        for (_, expected), answer in zip(cases + cases[::-1], pages):
            assert text(answer)==expected, answer
            if answer.get("scope_ref")=="prev":
                assert compact and scope, answer
            else:
                scope = answer["scope"]
            assert ("stack value unresolved" in scope)==(not expected), answer


def check_stack_call_roots(exe, path):
    from test_native_call_inputs import direct

    def compare(head, tail, *operands):
        prefix=bytes.fromhex(head)
        pc=0x1000+len(prefix)
        body=prefix+direct(0xe8,pc,0x1100)+bytes.fromhex(tail)
        path.write_bytes(program([body])[0])
        queries=[f"origin rva:{pc:x},{reg}" for reg in operands]
        explain=f"explain call:rva:{pc:x} 1"
        for compact in (False, True):
            first=session(exe,path,*queries,compact=compact)
            _,*after=session(exe,path,explain,*queries,compact=compact)
            assert first==after, (head,first,after)
        return first

    # The self-call at 100e enters through the normal prologue. Either
    # route to 1013 establishes the same frame, even after explain.
    frame="55 4883ec30 488d6c2428 "
    bp,sp=compare(frame+"85c9 7405 e8 edffffff 8945f8 c745fc 07000000 488d55f8",
                  "4883c430 5d c3","mem64[rbp-8]","mem64[rsp+32]")
    assert bp["lines"]==sp["lines"] and [l["rva"] for l in bp["lines"]]==[0x1013,0x1016], (bp,sp)
    assert "assumes Win64 call frame" in bp["scope"] and text(bp)[1]=="high32: u32(7)", bp

    # A call to 1017 enters after the low store, bypassing the frame
    # setup as well. The fall-through path alone proves neither fact.
    bp,sp=compare("85c97406 e8 0e000000 c3 "+frame+"8955f8 c745fc 07000000 488d55f8",
                  "4883c430 5d c3","mem64[rbp-8]","mem64[rsp+32]")
    assert not bp["lines"] and not sp["lines"], (bp,sp)

    # RSP needs no frame proof. The common high half stays readable,
    # but the CALL to 1012 skips the low half on the second entry.
    whole,high,reg=compare("85c97406 e8 09000000 c3 4883ec28 89542420 c744242407000000 488d542420 488b442420",
                           "4883c428 c3","mem64[rsp+32]","mem32[rsp+36]","rax")
    assert not whole["lines"] and text(high)==["u32(7)"], (whole,high)
    assert [line["rva"] for line in reg["lines"]]==[0x101f] and "stack value unresolved" in reg["scope"], reg


def check_import_writes(exe, path):
    from test_native_call_inputs import add_crt_import

    def case(symbol, expected, setup="", *, module="ucrtbase.dll", slot=40, thunk=False,
             post="", **options):
        prefix = bytes.fromhex(f"4883ec68 c74424{slot:02x} 78563412 " + setup)
        call = 0x1000+len(prefix)
        tail = bytes.fromhex(post + f" 8b5424{slot:02x} 4883c468 c3")
        start = call+(5 if thunk else 6)+len(bytes.fromhex(post))
        if thunk:
            data,entries = program([prefix+bytes.fromhex("e800000000")+tail, bytes.fromhex("ff2500000000")])
            struct.pack_into("<i", data, 512+len(prefix)+1, entries[1]-call-5)
            struct.pack_into("<i", data, 512+entries[1]-entries[0]+2, 0x2160-entries[1]-6)
        else:
            op = bytes.fromhex("ff15") + struct.pack("<i", 0x2160-call-6)
            data,_ = program([prefix+op+tail])
        add_crt_import(data,module,symbol,**options)
        path.write_bytes(data)
        query = f"origin {start:x},mem32[rsp+{slot}]"
        result,via,again = session(exe,path,query,f"origin {start+4:x},edx",query,compact=True)
        assert result["lines"]==again["lines"]
        if expected is None:
            assert not result["lines"] and "stack store:" not in str(via), (symbol, setup, result, via)
        elif expected=="overwrite":
            assert text(result)==["mov [rax-0x08], edx"], result
            assert any(x["rva"]==call+6 and "stack store:" in x["text"] for x in via["lines"]), via
        else:
            assert text(result)==[expected] and "assumes Win64 call frame" in result["scope"], (symbol, result)
            witness = call if "memset" in expected else 0x1004
            assert any(line["rva"]==witness for line in via["lines"]), (symbol, result, via)

    old = "u32(0x12345678)"
    case("strlen",old,thunk=True)
    case("memcmp",old,module="VCRUNTIME140.dll")
    case("strlen",old,module="API-MS-WIN-CRT-STRING-L1-1-0.DLL",slot=32)
    case("strlen",None,slot=31)
    case("strlen",None,writable=True)
    case("strlen",None,thunk=True,delayed=True)
    case("strlen",None,module="myucrtbase.dll")
    case("strlen2",None)
    to = "488d4c24"
    count4 = " baab010000 41b804000000"
    case("memcpy",old,to+"24"+count4,thunk=True)
    case("memmove",None,to+"25"+count4)
    case("memcpy",None,to+"28"+count4)
    case("wmemcpy",None,to+"24"+count4)
    # Byte count does not wrap at 32 bits. A too-wide size_t cannot
    # turn a possible clobber into a zero-length copy.
    case("wmemcpy",None,to+"24 41b800000080")
    case("memcpy",None,to+"24 49b80000000001000000")
    case("memcpy",None,to+"24 49b8ffffffffffffffff")
    case("memset",old,to+"2c"+count4,thunk=True)
    case("memset","u32(0xabababab) ; memset",to+"28"+count4,thunk=True)
    case("memset",None,to+"28 41b804000000")
    case("memset",None,to+"28 31d2")
    case("memset",None,to+"29"+count4)
    case("memset",None,"4889d9"+count4)
    case("memset",old,"4531c0")
    case("memset",None,to+"28"+count4,post="88442429")
    # The destination returned in RAX can cause a later alias.
    case("memcpy","overwrite",to+"30"+count4,post="8950f8")
    case("memcpy",old,to+"30"+count4,post="895008")


def check_callee_footprints(exe, path):
    # Load the same saved dword after each helper. Only a complete bound
    # disjoint from that dword lets the old write survive the call.
    def check(helper, known, *, pointer="488d4c2430", child=None, slot=32, symbol=None):
        prefix = bytes.fromhex(f"4883ec68 c74424{slot:02x} 78563412 " + pointer)
        tail = bytes.fromhex(f"8b5424{slot:02x} 4883c468 c3")
        caller = prefix + bytes.fromhex("e800000000") + tail
        bodies = [caller, bytes.fromhex(helper)]
        if child:
            bodies.append(bytes.fromhex(child))
        image, offsets = program(bodies)
        ip = offsets[0]+len(prefix)+5
        struct.pack_into("<i", image, 512+len(prefix)+1, offsets[1]-ip)
        if child:
            at = offsets[1]+bodies[1].index(bytes(4))-1
            struct.pack_into("<i", image, 512+at+1-offsets[0], offsets[2]-at-5)
        if symbol:
            from test_native_call_inputs import add_crt_import
            addr = offsets[-1]+bodies[-1].index(bytes(4))
            struct.pack_into("<i", image, 512+addr-offsets[0], 0x2160-addr-4)
            add_crt_import(image,"ucrtbase.dll",symbol)
        path.write_bytes(image)
        commands = [f"origin {ip:x},mem32[rsp+{slot}]", f"origin {ip+4:x},edx"]
        direct, via, again = session(exe, path, *commands, commands[0], compact=True)
        assert direct["lines"]==again["lines"], (helper, direct, again)
        for answer in (direct, via):
            assert any(x["rva"]==offsets[0]+4 for x in answer["lines"]) == known, (helper, pointer, answer)
        if known:
            assert text(direct)==["u32(0x12345678)"], (helper, direct)
            if symbol:
                assert "assumes Win64 call frame" in direct["scope"], direct

    # The callee writes through an actual caller-frame pointer. A
    # one-byte overlap blocks the query, as does a second unknown write.
    check("55 4889e5 0f1101 5d c3", True)
    check("55 4889e5 0f1101 5d c3", False, pointer="488d4c2421")
    check("4889c8 8910 c3", True, pointer="488d4c2424")
    check("4889c8 8910 c3", False, pointer="488d4c2423")
    check("8951f0 c3", False)
    check("8911 8902 c3", False)
    check("8911 c3", False, pointer="4889d1")
    check("8951f0 c3", True, pointer="488d4c2440")
    # The two arms can return at different addresses. They must agree
    # on stack depth. Home stores end immediately before the fifth slot.
    check("85c9 7401 c3 89442424 c3", True)
    # Only the locations written matter. Bit scans may have a result
    # unknown to the caller, yet leave the stack argument intact.
    check("85d2 7404 f30fbcd2 0fbdc1 c3", True)
    check("85d2 7404 f30fbd02 0fbcc1 c3", True)
    check("85d2 7404 f30fbce2 c3", False)  # TZCNT ESP,EDX
    check("85d2 7404 f30fbcd2 480fab0c24 c3", False)  # BTS [RSP],RCX
    check("85c9 7401 c3 89442424 c3", False, slot=28)
    check("85c9 7401 c3 89442428 c3", False)
    check("85c9 7401 c3 4883ec08 c3", False)
    check("85c9 7401 c3 8902 c3", False)
    check("85c9 7401 c3 c20800", False)
    check("85c9 7401 c3 ffe0", False)
    check("85c9 7401 c3 4883ec18 89442408 4883c418 c3", True)
    check("ebfe", False)
    check("85c9 7401 c3 85d2 75fc c3", True)
    nested = "4883ec28 e800000000 4883c428 c3"
    check(nested, True, child="85c9 7401 c3 89442424 c3")
    check(nested, False, child="85c9 7401 c3 8902 c3")
    check(nested, False, child="85c9 7401 c3 89442450 c3")
    sibling = "85c9 7401 c3 e900000000"
    check(sibling, True, child="89442424 c3")
    check(sibling, False, child="89442424 c3", slot=31)
    check(sibling, False, child="89442428 c3")
    check("4883ec28 e900000000", False, child="c3")
    indirect = "85d2 7401 c3 4883ec28 ff1500000000 4883c428 c3"
    check(indirect, True, symbol="memcmp")
    check(indirect, False, symbol="memcpy")
    check("4883ec18 ff1500000000 4883c418 c3", False, symbol="strlen")
    check(sibling, True, child="ff2500000000", symbol="strlen")
    check(sibling, False, child="ff2500000000", symbol="strlen", slot=31)
    check(sibling, False, child="ff2500000000", symbol="memmove")


def check_switch_footprint(exe, path):
    from test_native_switch_forms import fixture
    code = bytes.fromhex("83f901 773b 89c9 488d15 f20f0000 4863048a 4801d0 ffe0")
    data = fixture(code)
    struct.pack_into("<ii", data, 0x400, 0x1048-0x2000, 0x1050-0x2000)
    caller = bytes.fromhex("4883ec38 c7442420 78563412 e8 6fffffff 8b542420 4883c438 c3")
    data[0x280:0x280+len(caller)] = caller
    struct.pack_into("<I", data, 0x98+140, 24)
    struct.pack_into("<III", data, 0x4ec, 0x1080, 0x1080+len(caller), 0)
    for at, patch in ((0, b""), (0x250, bytes.fromhex("89442428 c3")),
                      (0x404, struct.pack("<i", 0x1150-0x2000)),
                      (0x240, bytes.fromhex("ebc3"))):  # default bypasses CMP
        case = data.copy()
        case[at:at+len(patch)] = patch
        path.write_bytes(case)
        answer, = session(exe, path, "origin 1091,mem32[rsp+32]", compact=True)
        assert (text(answer)==["u32(0x12345678)"]) == (not patch), (at, answer)


def check_frame_operands(exe, path):
    base = "488d6c2428 "
    put = "c7442420 78563412 "
    slot = "c745f8 07000000 "
    diamonds = "85c9740190 " * 36
    cases = [
        (base + put, ["u32(0x12345678)"]),
        (base + slot, ["u32(7)"]),
        (base + put + "4883ec20", ["u32(0x12345678)"]),
        (base + diamonds + put, ["u32(0x12345678)"]),
        (base + diamonds + slot, ["u32(7)"]),
        (base + "85c97409 " + slot + "eb07 c745f8 09000000", ["u32(7)", "u32(9)"]),
        ("85c97407 " + base + "eb05 " + base + put, ["u32(0x12345678)"]),
        ("85c97407 " + base + "eb05 488d6c2420 " + put, []),
        ("85c97405 " + base + put, []),
        (put, []),
        ("4889cd " + slot, []),
        (base + put + "5d", []),
        (base + put + "4889cd", []),
        (base + put + "488902", []),
        (base + put + "85c97407 " + slot, ["u32(0x12345678)", "u32(7)"]),
    ]
    data, entries = program([bytes.fromhex(head+" c3") for head, _ in cases])
    path.write_bytes(data)
    queries = [f"origin rva:{ip+len(bytes.fromhex(head)):x},mem32[rbp-0x8]"
               for ip, (head, _) in zip(entries, cases)]
    for compact in (False, True):
        answers = session(exe, path, *queries, *reversed(queries), compact=compact)
        for (head, expected), answer in zip(cases+cases[::-1], answers, strict=True):
            assert text(answer)==expected, (head, answer)
    ip = entries[0]+len(bytes.fromhex(cases[0][0]))
    whole, part, shifted = session(exe, path, f"origin {ip:x},mem64[rbp-8]",
                                   f"origin {ip:x},mem16[rbp-7]", f"origin {ip:x},mem8[rbp-5]")
    assert "low32" in text(whole)[0] and "upper bits unresolved" in whole["scope"], whole
    assert text(part)==["u16(0x3456)"] and text(shifted)==["u8(18)"], (part, shifted)
    # A distant prologue and a branch before a partial store use the
    # same RSP proof. A query just before POP still sees the old frame.
    prefix = bytes.fromhex("55 4889e5 4883ec28 " + diamonds + put)
    data, _ = program([prefix + bytes.fromhex("4883c428 5d c3")])
    path.write_bytes(data)
    ip = 0x1000+len(prefix)
    bp, sp, during, after = session(exe, path, f"origin {ip:x},mem64[rbp-8]",
                                   f"origin {ip:x},mem64[rsp+32]", f"origin {ip+4:x},mem32[rbp-8]",
                                   f"origin {ip+5:x},mem32[rbp-8]")
    assert bp["lines"]==sp["lines"] and "low32" in text(bp)[0], (bp, sp)
    assert text(during)==["u32(0x12345678)"] and not text(after), (during, after)
    # RBP is still a frame pointer when it is established at the bottom.
    prefix = bytes.fromhex("4889e5 " + put)
    data, _ = program([prefix + b"\xc3"])
    path.write_bytes(data)
    pos, = session(exe, path, f"origin {0x1000+len(prefix):x},mem32[rbp+32]")
    assert text(pos)==["u32(0x12345678)"], pos


def check_stack_portions(exe, path):
    # The low half of a stack slot is not zero-extended by a dword
    # store. The explicit source view can still retain that half.
    for store, width, value in (("c6442420 0b", 8, "11"), ("66c7442420 0700", 16, "7"),
                                ("c7442420 00000000", 32, "0"), ("31c0 89442420", 32, "0")):
        head = bytes.fromhex(store)
        ip = 0x1000+len(head)
        tail = bytes.fromhex("48837c242000 7401 c3 c3")
        path.write_bytes(program([head+tail])[0])
        for compact in (True, False):
            whole, narrow, branch = session(exe, path, f"origin {ip:x},mem64[rsp+32]",
                f"origin {ip:x},mem{width}[rsp+32]", f"branch {ip+6:x}", compact=compact)
            assert text(whole)==[f"low{width}: "+text(narrow)[0]], whole
            assert text(narrow)[0].startswith(f"u{width}({value})"), narrow
            assert "upper bits unresolved" in whole["scope"] and "u64(" not in str(whole),whole
            assert "always taken" not in str(branch) and "never taken" not in str(branch),branch

    # SETcc always writes one byte. Its flag producer is the instruction
    # before the SETcc, not a later flag clobber. Preserve unrelated slots.
    for op, mnemonic in (("94","setz"), ("95","setnz"), ("9f","setnle")):
        data = bytes.fromhex("c7442428 07000000 85c9 0f"+op+"442420 31d2 c3")
        path.write_bytes(program([data])[0])
        at = 0x1000+len(data)-1
        ask = f"origin {at:x},mem8[rsp+32]"
        one, wide, near, page, after = session(exe, path, ask, f"origin {at:x},mem64[rsp+32]",
            f"origin {at:x},mem32[rsp+40]", ask+" 1", "next", compact=True)
        assert [v["rva"] for v in one["lines"]]==[0x100a,0x1008], one
        assert text(one)[0].startswith(mnemonic+" ") and "test ecx, ecx" in text(one)[1],one
        assert text(wide)==["low8: "+text(one)[0],text(one)[1]],wide
        assert "upper bits unresolved" in wide["scope"] and "unresolved" not in one["scope"],one
        assert text(near)==["u32(7)"],near
        assert page["lines"]+after["lines"]==one["lines"],after

    # Either input can reach SETZ. An intervening call on one arm
    # breaks only that arm's evidence. No unique predicate is implied.
    for second, complete in (("85d2", True), ("ffd0", False)):
        data=bytes.fromhex("85c9 7404 85c0 eb02 "+second+" 0f94442420 c3")
        path.write_bytes(program([data])[0])
        ask="origin 100f,mem8[rsp+32]"
        both, page, after=session(exe,path,ask,ask+(" 2" if complete else " 1"),"next",compact=True)
        assert [r["rva"] for r in both["lines"]]==([0x100a,0x1004,0x1008] if complete else [0x100a,0x1004]),both
        assert all(s.startswith("flags: ") for s in text(both)[1:]),both
        assert ("earlier source unresolved" in both["scope"])!=complete,both
        assert page["lines"]+after["lines"]==both["lines"],after

    # A call, an unknown alias, or a write to the middle of the slot
    # must never be interpreted as a definite low part.
    for code in ("c7442420 00000000 ff d0", "c7442420 00000000 8901",
                 "c7442420 00000000 c6442421 0a", "488d442420 0f944001"):
        raw=bytes.fromhex(code)
        path.write_bytes(program([raw+b"\xc3"])[0])
        result,=session(exe,path,f"origin {0x1000+len(raw):x},mem64[rsp+32]")
        assert not result["lines"] and "stack value unresolved" in result["scope"],result


def check_stack_parts(exe, path):
    # Use the same explicit slot before MOV and the loaded register
    # afterwards. The newest contributor anchors the evidence line.
    lo, hi = "c7442420 78563412 ", "c7442424 ffffffff "
    frame, read, tail = "4883ec38 ", "488b442420 ", "4883c438 c3"
    cases = [
        (lo+hi, "0xffffffff12345678"),
        (hi+lo, "0xffffffff12345678"),
        ("48c7442420 ffffffff c6442423 02", "0xffffffff02ffffff"),
        ("48b8 1122334455667788 488944241e "+hi, "0xffffffff66554433"),
        ("66c7442420 3412 c6442422 be c6442423 ef "+hi, "0xffffffffefbe1234"),
        ("488d6c2428 c745f8 78563412 "+hi, "0xffffffff12345678"),
        ("4c8d542420 41c702 78563412 4883ec10 c7442434 ffffffff 4883c410", "0xffffffff12345678"),
        (lo+"884c2422 c6442422 ab "+hi, "0xffffffff12ab5678"),
        # A full vector and a scalar store both copy a known low dword.
        ("b878563412 660f6ec0 0f11442420 "+hi, "0xffffffff12345678"),
        ("b878563412 660f6ec0 f30f11442420 "+hi, "0xffffffff12345678"),
        # VMOVSS with K0 has a definite write. K1 can leave the
        # low dword unchanged even though its source is known.
        ("b878563412 660f6ec0 62f17e0811442408 "+hi, "0xffffffff12345678"),
        ("b878563412 660f6ec0 62f17e0911442408 "+hi, None),
        # A missing byte, an alias, a register clobber, a call, and
        # halves residing on different arms must all remain incomplete.
        ("66c7442420 3412 c6442423 ef "+hi, None),
        (lo+"8902 "+hi, None),
        ("b8 08000000 b409 89442420 "+hi, None),
        (lo+"ffd0 "+hi, None),
        (lo+"e800000000 58 "+hi, None),
        ("b878563412 660f6ec0 f30f1001 f30f11442420 "+hi, None),
        ("85c9 740a "+lo+"eb08 "+hi, None),
        ("85c9 7408 "+lo+hi, None),
        (lo+hi+"0f94442423", None),
    ]
    data, starts = program([bytes.fromhex(frame+body+read+tail) for body, _ in cases])
    path.write_bytes(data)
    for start, (body, value) in zip(starts, cases):
        ip = start+len(bytes.fromhex(frame+body))
        m, r = f"origin {ip:x},mem64[rsp+32]", f"origin {ip+5:x},rax"
        if value is None:
            whole, reg = session(exe, path, m, r, compact=True)
            assert "u64(" not in str(whole)+str(reg), (body, whole, reg)
            continue
        whole, reg, first, rest, repeat = session(exe, path, m, r, r+" 1", "next", m, compact=True)
        assert whole["lines"]==repeat["lines"], (body, whole, repeat)
        assert len(whole["lines"])==1 and "unresolved" not in str(whole), whole
        row = whole["lines"][0]
        assert row["text"].startswith(f"u64({value}) ; stores "), (body, row)
        assert f"+0x{row['rva']:x}" in row["text"], row
        assert first["limited"] and first["lines"]+rest["lines"]==reg["lines"], reg
        assert reg["lines"][1]==dict(row, text="stack value: "+row["text"]), (body, whole, reg)

    # Select two middle bytes before and after a high-byte register store.
    data = bytes.fromhex(frame+"48c7442420 ffffffff b9 cdab0000 886c2423 "+read+tail)
    path.write_bytes(program([data])[0])
    before, after, word = session(exe, path, "origin 1012,mem64[rsp+32]",
                                 "origin 1016,mem64[rsp+32]", "origin 1016,mem16[rsp+34]")
    assert text(before)==["u64(0xffffffffffffffff)"], before
    assert text(after)==["u64(0xffffffffabffffff) ; stores +0x1004,+0x1012 from +0x100d"], after
    assert text(word)==["u16(0xabff) ; stores +0x1004,+0x1012 from +0x100d"], word

    # MOVSXD reads a dword straddling the two stores. Preserve its
    # actual source width and the instruction that extends the value.
    path.write_bytes(program([bytes.fromhex(frame+lo+hi+"4863442422 "+tail)])[0])
    signed, = session(exe, path, "origin 1019,rax")
    assert text(signed)[0].startswith("movsxd rax, dword ptr") and text(signed)[1]==(
        "stack value: u32(0xffff1234) ; stores +0x1004,+0x100c"), signed

    # Two calls share a target. The first can overwrite the pointed-to
    # high dword, which the second caller setup does not initialize.
    from test_native_call_inputs import direct as direct_call

    caller = bytes.fromhex(frame+lo+hi+"488d4c2420")
    for extra in (lo+"488d4c2420", tail):
        caller += direct_call(0xe8, 0x1010+len(caller), 0x1000)+bytes.fromhex(extra)
    path.write_bytes(program([bytes.fromhex("895104 c3"), caller])[0])
    refs = "xref call:1000 2"
    first, second, _, by_row, _, other = session(exe, path, "origin caller:rva:1000,1,mem64[rsp+32]",
        "origin caller:rva:1000,2,mem64[rsp+32]", refs, "origin @1,mem64[rsp+32]",
        refs, "origin @2,mem64[rsp+32]", compact=True)
    assert first["call"]["rva"]==0x1029 and first["lines"]==by_row["lines"], first
    assert text(first)==["u64(0xffffffff12345678) ; stores +0x1014,+0x101c"], first
    assert second["call"]["rva"]==0x103b and second["lines"]==other["lines"], second
    assert text(second)==["low32: u32(0x12345678)"] and "upper bits unresolved" in second["scope"], second

    # Even a verified leaf between the stores or before the load must
    # not extend the local composition to a different call interval.
    for before, after in ((lo, hi), (lo+hi, "")):
        prefix = bytes.fromhex(frame+before)
        body = prefix+bytes.fromhex("e800000000 "+after+read+tail)
        data, starts = program([body, b"\xc3"])
        struct.pack_into("<i", data, 0x201+len(prefix), starts[1]-starts[0]-len(prefix)-5)
        path.write_bytes(data)
        direct, loaded = session(exe, path, "origin 1019,mem64[rsp+32]", "origin 101e,rax")
        assert all("stack value unresolved" in x["scope"] for x in (direct, loaded)), (direct,loaded)

    # A zero vector can back a partial initialization. A scalar
    # memory load still leaves the lowest dword unknown.
    for clear, known in (("660fefc9 ", True), ("f30f1009 ", False)):
        code = bytes.fromhex(frame+clear+"0f114c2420 66c7442425 3412 ")
        path.write_bytes(program([code+bytes.fromhex(read+tail)])[0])
        ip = 0x1000+len(code)
        direct, loaded = session(exe, path, f"origin {ip:x},mem64[rsp+32]", f"origin {ip+5:x},rax")
        for answer in (direct, loaded):
            assert ("u64(0x12340000000000)" in str(answer))==known, answer

    # A byte followed by seven bytes of a fixed vector, a middle patch
    # and a read near the end of the load all need different slices.
    header = "c6442420 54 0f11442421"
    for load, stores, kind, expected in (
        ("0f1005", header, "constant", 0x0706050403020154),
        ("c5f81005", "c5f811442420 c6442423 aa", "constant", 0x08070605aa030201),
        ("0f1005", "0f11442418 "+lo, "constant", 0x100f0e0d12345678),
        ("f20f1005", "f20f11442424 "+lo, "constant", 0x0403020112345678),
        ("0f1005", header, "writable", None),
        ("0f1005", header, "relocation", None),
        ("0f1005", header, "iat", None),
        ("0f1005", header, "truncated", None),
        ("650f1005", header, "constant", None),  # GS overrides the apparent address
        ("0f1005", "660f6ec1 "+header, "constant", None),  # MOVD clears the high lanes
        ("0f1005", "f30f10c1 "+header, "constant", None),  # MOVSS replaces the low lane
        ("0f1005", "0f11442420 8901 "+lo, "constant", None),
    ):
        code = bytes.fromhex(frame+load)
        code += struct.pack("<i", 0x2020-0x1000-len(code)-4)+bytes.fromhex(stores)
        ip = 0x1000+len(code)
        data, _ = program([code+bytes.fromhex(read+tail)])
        data.extend(bytes(0x440-len(data)))
        sh = 0x98+240+40
        struct.pack_into("<I", data, sh+8, 0x28 if kind=="truncated" else 0x40)
        struct.pack_into("<I", data, sh+16, 0x40)
        struct.pack_into("<I", data, sh+36, 0xc0000040 if kind=="writable" else 0x40000040)
        data[0x420:0x430] = bytes(range(1,17))
        if kind=="relocation":
            struct.pack_into("<II", data, 0x98+112+5*8, 0x2030,12)
            struct.pack_into("<IIHH", data, 0x430, 0x2000,12,0xa024,0)
        if kind=="iat":
            struct.pack_into("<II", data, 0x98+112+12*8, 0x2020,8)
        path.write_bytes(data)
        direct, loaded = session(exe, path, f"origin {ip:x},mem64[rsp+32]", f"origin {ip+5:x},rax")
        for answer in (direct, loaded):
            if expected is None:
                assert "u64(" not in str(answer), (kind, stores, answer)
            else:
                assert f"u64({expected:#x}) ; stores " in str(answer) and "from +0x1004" in str(answer), answer


def check_stack_fields(exe, path):
    # Every field is a contributing write. Its own input can still
    # have more than one definition on the way to the store.
    cases = [
        ("894c2420 89542424", ("low32:", "entry ecx", "high32:", "entry edx")),
        ("89542424 894c2420", ("low32:", "entry ecx", "high32:", "entry edx")),
        ("488d542420 890a 44894204", ("low32: mov [rdx], ecx", "high32: mov [rdx+0x04], r8d")),
        ("488d6c2428 894df8 89542424", ("low32: mov [rbp-0x08], ecx", "high32: mov [rsp+0x24], edx")),
        ("894c2420 31c9 894c2424", ("low32:", "entry ecx", "high32: u32(0) ; from ")),
        # Writing EDX clears the high dword even for a dynamic input.
        # Writing DX alone proves nothing about the high dword.
        ("89ca 4889542420 894c2420", ("low32:", "entry ecx", "high32: u32(0) ; from ")),
        ("8b5104 4889542420 894c2420", ("low32:", "entry ecx", "high32: u32(0) ; from ")),
        ("488b5104 6689ca 4889542420 894c2420", ("low32:", "high32: mov ", "store bits 32..63")),
        ("f30f104904 f30f114c2420 f30f105108 f30f11542424",
         ("low32: movss", "input: movss xmm1", "[rcx+0x04]", "high32: movss", "input: movss xmm2", "[rcx+0x08]")),
        ("85c97407 b801000000 eb05 b802000000 89442420 89542424",
         ("low32:", "2 possible inputs", "input: mov eax, 0x01", "input: mov eax, 0x02", "high32:", "entry edx")),
        # A register MOVSS keeps the old upper lanes. A load clears them.
        ("0f104110 f30f10c1 0f11442420 894c2420", ("low32:", "high32:", "store bits 32..63", "xmm0[32..63]")),
        ("0f104110 f30f1001 0f11442420 894c2420", ("low32:", "high32: u32(0)")),
        ("0f11442418 894c2420", ("low32:", "high32:", "store bits 96..127", "entry xmm0[96..127]")),
        ("d548894c2420 89542420", ("low32:", "entry edx", "high32:", "r17", "store bits 32..63")),
        # The source register is reused before the read. The two
        # surviving pieces belong to the same earlier physical store.
        ("4889542420 31d2 c6442423 55",
         ("low24:", "store bits 0..23", "entry rdx", "bits 24..31: u8(85)", "high32:", "store bits 32..63", "entry rdx")),
        ("48c7442420 ffffffff 884c2423", ("low24: u24(0xffffff)", "bits 24..31:", "entry cl", "high32: u32(0xffffffff)")),
    ]
    heads = [bytes.fromhex("4883ec38 "+code) for code, _ in cases]
    body, starts = program([head+bytes.fromhex("488b442420 4883c438 c3") for head in heads])
    path.write_bytes(body)
    for start, head, (code, expected) in zip(starts, heads, cases):
        ip = start+len(head)
        mem = f"origin {ip:x},mem64[rsp+32]"
        reg = f"origin {ip+5:x},rax"
        for compact in (False,True):
            a,b,first,second,again = session(exe,path,mem,reg,mem+" 1","next",mem,compact=compact)
            assert a["lines"]==b["lines"][1:]==again["lines"], (code,a,b)
            assert b["lines"][0]["rva"]==ip and "mov rax" in text(b)[0], b
            assert first["limited"] and first["lines"]+second["lines"]==a["lines"][:2], (a,first,second)
            assert "parts on known predecessor path" in a["scope"] and "stack read parts" in b["scope"], (a,b)
            assert "possible stores" not in str(a) and "u64(" not in str(a), a
            rest = "\n".join(text(a))
            for item in expected:
                _, match, rest = rest.partition(item)
                assert match, (code,item,a)
            if "low24:" in expected:
                assert [row["rva"] for row in a["lines"]]==[start+4,start+11,start+4], a
            if "2 possible inputs" in expected:
                assert "earlier source unresolved" in a["scope"], a

    # MOVSXD crosses two stores. Both labels refer to the source
    # dword, separate from the destination's sign extension.
    path.write_bytes(program([bytes.fromhex("4883ec38 894c2420 89542424 4863442422 4883c438 c3")])[0])
    a,b,c = session(exe,path,"origin 1011,rax","origin 100c,mem32[rsp+34]","origin 100c,mem16[rsp+34]")
    assert text(a)[0].startswith("movsxd rax") and a["lines"][1:]==b["lines"], (a,b)
    assert text(b)==["low16: "+text(c)[0],"high16: mov [rsp+0x24], edx ; store bits 0..15 ; entry dx (Win64 arg2)"], b
    assert "store bits 16..31 ; entry ecx" in text(c)[0], c

    # A patched PUSH2P has two separate source registers. Offsets
    # inside the second source restart at its low bit.
    for off, reg in ((0, "rdx"), (8, "rax")):
        body=bytes.fromhex(f"62f4fc18fff2 c64424{off+3:02x}ab 488b4424{off:02x} 4883c410 c3")
        path.write_bytes(program([body])[0])
        a,b=session(exe,path,f"origin 100b,mem64[rsp+{off}]","origin 1010,rax")
        assert a["lines"]==b["lines"][1:] and len(a["lines"])==3, (a,b)
        lo, patch, hi=text(a)
        assert f"from {reg}[0..23]" in lo and f"from {reg}[32..63]" in hi, a
        assert patch=="bits 24..31: u8(171)" and "store bits" not in str(a), a

    # Holes, masked stores, partial paths, aliases and intervening
    # calls cannot yield an exhaustive set of contributors.
    for code in ("66894c2420 89542424", "62f17e0911442408 89542424",
                 "85c97406 894c2420 eb04 89542424", "85c97404 894c2420 89542424",
                 "894c2420 8902 89542424", "894c2420 ffd0 89542424"):
        head=bytes.fromhex("4883ec38 "+code)
        ip=0x1000+len(head)
        path.write_bytes(program([head+bytes.fromhex("488b442420 4883c438 c3")])[0])
        a,b=session(exe,path,f"origin {ip:x},mem64[rsp+32]",f"origin {ip+5:x},rax")
        assert not a["lines"] and "stack value unresolved" in a["scope"], (code,a)
        assert "stack read parts" not in b["scope"] and "high32:" not in str(b), (code,b)


def check_stack_updates(exe, path):
    clear="48c7442420 00000000 "
    ones="48c7442420 ffffffff "
    cases=[
        # Reuse the earlier bytes of a vector spill and a byte store.
        ("660fefc0 0f11442420 c6442424 ab 83642424 0f", 0xb00000000),
        # Sign extension of the encoded imm8 and imm32.
        (clear+"48834c2420 80", 0xffffffffffffff80),
        (clear+"4881742420 01000080", 0xffffffff80000001),
        # A later ordinary store replaces one byte of the earlier AND.
        (ones+"83642424 0f 80742424 03 c6442425 aa", 0xaa0cffffffff),
        (ones+"804c2420 7f 4883642420 0f", 15),
        (ones+"4883642420 0f 804c2420 7f", 127),
        (clear+"66814c2421 3412", 0x123400),
        # Missing or dynamic prior bytes, a register mask, lock,
        # carry propagation, aliases and calls stay unresolved.
        ("4883642420 0f", None),
        ("4889542420 4883642420 01", None),
        (clear+"48214c2420", None),
        (ones+"f04883642420 0f", None),
        (clear+"4883442420 03", None),
        (clear+"8902 48834c2420 40", None),
        (clear+"ffd0 48834c2420 40", None),
        (clear+"804c2420 7f "*8, None),
    ]
    heads=[bytes.fromhex("4883ec38 "+code) for code,_ in cases]
    data,starts=program([head+bytes.fromhex("488b442420 4883c438 c3") for head in heads])
    path.write_bytes(data)
    commands=[]
    for start,head in zip(starts,heads):
        pc=start+len(head)
        commands.extend([f"origin {pc:x},mem64[rsp+32]",f"origin {pc+5:x},rax"])
    for compact in (False, True):
        answers=session(exe,path,*commands,compact=compact)
        for (code,value),direct,loaded in zip(cases,answers[::2],answers[1::2],strict=True):
            if value is None:
                assert not direct["lines"] and len(loaded["lines"])==1, (code,direct,loaded)
                continue
            word=str(value) if value<1000 else hex(value)
            assert len(text(direct))==1 and text(direct)[0].startswith(f"u64({word}) ; stores "), (code,direct)
            row=direct["lines"][0]
            assert loaded["lines"][1:]==[dict(row,text="stack value: "+row["text"])], loaded
        assert "and dword ptr [rsp+0x24]" in text(answers[0])[0], answers[0]
    # Read only the second byte of a previously updated word.
    pc=starts[6]+len(heads[6])
    byte,=session(exe,path,f"origin {pc:x},mem8[rsp+34]")
    assert text(byte)[0].startswith("u8(18) ; stores ") and "or word ptr" in text(byte)[0], byte

    # Only the high bytes selected by the mask are fully determined.
    # A later XOR must still be applied to those bytes in order.
    for change,expected in (("83642420 0f",0),("834c2420 80",0xffff),("83642420 0f 80742422 01",1)):
        head=bytes.fromhex("4883ec38 "+change)
        pc=0x1000+len(head)
        path.write_bytes(program([head+bytes.fromhex("0fb7442422 4883c438 c3")])[0])
        high,low,whole,reg=session(exe,path,f"origin {pc:x},mem16[rsp+34]",f"origin {pc:x},mem16[rsp+32]",
                                   f"origin {pc:x},mem32[rsp+32]",f"origin {pc+5:x},eax")
        value=str(expected) if expected<1000 else hex(expected)
        assert text(high)[0].startswith(f"u16({value}) ; stores ") and text(reg)[1]=="stack value: "+text(high)[0], (high,reg)
        assert not low["lines"] and not whole["lines"], (low,whole)


def check_shared_fields(exe, path):
    def proof(code):
        head=bytes.fromhex("4883ec38 "+code)
        path.write_bytes(program([head+bytes.fromhex("488b442420 4883c438 c3")])[0])
        pc=0x1000+len(head)
        mem=f"origin {pc:x},mem64[rsp+32]"
        for compact in (False, True):
            direct,reload,first,rest=session(exe,path,mem,f"origin {pc+5:x},rax",mem+" 2","next",compact=compact)
            assert direct["lines"]==reload["lines"][1:], (direct,reload)
            assert first["limited"] and first["lines"]+rest["lines"]==direct["lines"][:4], (direct,first,rest)
        return text(direct)

    # Each store keeps its own address and source link. The repeated
    # source appears once, even if the second use is on the next page.
    same=proof("8b01 89442420 89442424")
    assert len(same)==3 and all(same[i].endswith(" ; from +0x1004") for i in (0,2)), same
    prior=proof("ffd0 89442420 89442424")
    assert len(prior)==3 and prior[1].startswith("prior: call") and prior[2].endswith(" ; after +0x1004"), prior
    # Distinguish a shared address calculation, a register value and
    # a stack store. Keep both distinct consuming instructions.
    base=proof("4889cb 8b4304 89442420 8b4308 89442424")
    assert len(base)==5 and "input base: mov rbx, rcx" in base[2], base
    assert "[rbx+0x04]" in base[1] and "[rbx+0x08] ; base from +0x1004" in base[-1], base
    value=proof("8b01 89442420 ffc0 89442424")
    assert len(value)==4 and value[-1]=="input: inc eax ; from +0x1004", value
    stack=proof("89442410 0fb6442411 89442420 0fb6442412 89442424")
    assert len(stack)==5 and "[rsp+0x11]" in stack[1] and "[rsp+0x12] ; stack from +0x1004" in stack[-1], stack
    # Matching RVAs alone do not make the high and low inputs equal.
    widths=proof("4489c3 885c2420 887c2421 885c2422 885c2423 89542424")
    assert len(widths)==9 and "entry r8b" in widths[1] and "entry r8b" not in widths[3], widths
    choices=proof("85c97407 b801000000 eb05 b802000000 89442420 89442424")
    assert len(choices)==6 and choices[1:3]==choices[4:6] and "2 possible inputs" in choices[3], choices


def check_stack_operand(exe, path):
    # Read at the selected PC, including a PC which itself changes the slot.
    frame = "4883ec38 "
    finish = " 4883c438 c3"
    put = "c7442420 78563412 "
    other = "c7442420 06000000 "
    cases = {
        "before": (put, other),
        "word": ("48c7442420 ffffffff", "ff d0"),
        "copy": ("b8 01020304 4889442420 31c0", "ff d0"),
        "high": ("b8 cdab0000 88642420", "ff d0"),
        "alias": ("488d442420 c700 08000000", "90"),
        "changed_sp": ("4883ec10 48c7442430 77000000 4883c410", "90"),
        "dynamic": ("4829c4 " + put, "90"),
        "old_frame": (put + "4829c4", "90"),
        "old_alias": ("488d4c2420 4829c4 c70101000000", "90"),
        "later": (put + "c6442421 ff", "ff d0"),
        "unknown": (put + "8901", "ff d0"),
        "unrelated": (put + "89442428", "ff d0"),
        "conditional": ("31c0 0f44c1 89442420", "90"),
        "partial": ("31c0 b407 89442420", "90"),
        "vector": ("0f57c0 f30f11442420 0f2801", "ff d0"),
        "vector_changed": ("0f57c0 0f2801 f30f11442420", "90"),
        "far": ("31c0 " + "90 " * 32 + "89442420", "90"),
        "callee": (put + "ff d0", "90"),
        "branch": ("85c9 740a " + put + "eb08 " + other, "ff d0"),
        "bypass": ("85c9 7408 " + put, "ff d0"),
        "loop": (put + "85c9 7408 " + other + "85d2 75f0", "ff d0"),
        "merge": (put + "85c9 7401 90", "ff d0"),
        "incoming": ("", "ff d0"),
        "at_sp": ("c70424 03000000", "90"),
        "below_sp": ("c74424fc 09000000", "90"),
    }
    data, starts = program([bytes.fromhex(frame + left + " " + right + finish) for left, right in cases.values()])
    path.write_bytes(data)
    pos = {name: start + len(bytes.fromhex(frame + cases[name][0])) for name, start in zip(cases, starts)}

    def ask(name, operand="mem32[rsp+32]"):
        return f"origin {pos[name]:x},{operand}"

    for compact in (False, True):
        queries = [ask(name) for name in cases]
        results = dict(zip(cases, session(exe, path, *queries, compact=compact)))
        scope = None
        for answer in results.values():
            if answer.pop("scope_ref", None) == "prev":
                answer["scope"] = scope
            scope = answer.get("scope")
        assert text(results["before"]) == ["u32(0x12345678)"]
        assert results["before"]["lines"][0]["rva"] == pos["before"] - 8
        for name, value in (("word", "0xffffffff"), ("alias", "8"), ("changed_sp", "119"),
                            ("unrelated", "0x12345678"), ("merge", "0x12345678"), ("dynamic", "0x12345678")):
            assert text(results[name]) == [f"u32({value})"], (name, results[name])
        for name, value in (("copy", "0x4030201"), ("vector", "0"), ("far", "0")):
            assert text(results[name])[0].startswith(f"u32({value}) ; from +0x"), (name, results[name])
        # An AH write covers the low *memory* byte, not the whole dword.
        high = results["high"]
        assert text(high)==[f"low8: u8(171) ; from +0x{high['lines'][0]['rva']-5:x}"], high
        assert "upper bits unresolved" in high["scope"] and "u32(" not in str(high), high
        # The byte write replaces just byte 1 of the earlier dword.
        assert text(results["later"]) == [
            f"u32(0x1234ff78) ; stores +0x{pos['later']-13:x},+0x{pos['later']-5:x}"]
        for name in ("unknown", "callee", "bypass", "incoming", "old_frame", "old_alias"):
            assert not text(results[name]) and "stack value unresolved" in results[name]["scope"], results[name]
        for name in ("partial", "conditional", "vector_changed"):
            assert not any(line.startswith("u32(") for line in text(results[name])), results[name]
        for name in ("branch", "loop"):
            assert text(results[name]) == ["u32(0x12345678)", "u32(6)"]
            assert "2 possible stores" in results[name]["scope"]
        page, rest = session(exe, path, ask("branch") + " 1", "next", compact=compact)
        assert page["limited"] and not rest["limited"]
        assert page["lines"] + rest["lines"] == results["branch"]["lines"]
        for name, spec, expected in (
                ("before", "mem16[rsp+0x21]", "u16(0x3456)"), ("word", "mem64[rsp+32]", "u64(0xffffffffffffffff)"),
                ("copy", "mem64[rsp+32]", "u64(0x4030201)"), ("high", "mem8[rsp+32]", "u8(171)"),
                ("later", "mem8[rsp+33]", "u8(255)"), ("at_sp", "mem32[rsp]", "u32(3)"),
                ("below_sp", "mem32[rsp-4]", "u32(9)")):
            result, = session(exe, path, ask(name, spec), compact=compact)
            assert text(result)[0].split(" ; ")[0] == expected, (name, result)
    unknown, = session(exe, path, ask("word", "mem32[rbp+32]"))
    assert not unknown["lines"] and "unresolved" in unknown["scope"], unknown
    invalid = ("mem0[rsp]", "mem128[rsp]", "mem32[rax]", "mem32[rsp+]", "mem32[rsp+rax]",
               "mem32[rbp+]", "mem64[rbp+rax]", "mem8[rbp+2147483648]",
               "mem32[rsp+-1]", "mem32[rsp+0x]", "mem32[rsp+2147483648]", "mem8[rsp-2147483649]")
    error = "expected mem8, mem16, mem32 or mem64 with [rsp+offset] or [rbp+offset]"
    session(exe, path, *(ask("word", name) for name in invalid), errors=[error] * len(invalid))

    # A RIP-relative load of a constant may reach the store through
    # either register bank. Keep the load for writable/relocated memory.
    for load, store in (("48 8b 05", "48 89 44 24 20"), ("f2 0f 10 05", "f2 0f 11 44 24 20")):
        for kind in ("constant", "writable", "relocation"):
            src = bytes.fromhex(frame + load)
            src += struct.pack("<i", 0x2020 - (0x1000 + len(src) + 4))
            ip = 0x1000 + len(src)
            src += bytes.fromhex(store)
            target = 0x1000 + len(src)
            data, _ = program([src + bytes.fromhex("ff d0" + finish)])
            sh = 0x98 + 240 + 40
            data.extend(bytes(0x440 - len(data)))
            for offset in (8, 16):
                struct.pack_into("<I", data, sh + offset, 0x40)
            struct.pack_into("<I", data, sh + 36, 0xc0000040 if kind == "writable" else 0x40000040)
            struct.pack_into("<Q", data, 0x420, 0x8000000000000000)
            if kind == "relocation":
                struct.pack_into("<II", data, 0x98 + 112 + 5 * 8, 0x2030, 12)
                struct.pack_into("<IIHH", data, 0x430, 0x2000, 12, 0xa020, 0)
            path.write_bytes(data)
            result, = session(exe, path, f"origin {target:x},mem64[rsp+32]")
            assert result["lines"][0]["rva"] == ip
            if kind == "constant":
                assert text(result) == ["u64(0x8000000000000000) ; from +0x1004"], result
            else:
                assert not any("u64(" in line or "image+0x2020 = " in line for line in text(result)), result

    # The call itself has no memory operand. The selected reference
    # still points at the CALL, even with setup instructions next to it.
    caller = bytes.fromhex(frame + "31c0 89442420 b907000000")
    pc = 0x1010 + len(caller)
    caller += b"\xe8" + struct.pack("<i", 0x1000-pc-5) + bytes.fromhex(finish)
    data, _ = program([bytes.fromhex("8b442428 c3"), caller])
    path.write_bytes(data)
    refs, stack, raw = session(exe, path, "xref call:1000 1", "origin @1,mem32[rsp+32]", "asm @1 1", compact=True)
    assert refs["lines"][0]["rva"] == pc and text(stack) == ["u32(0) ; from +0x1014"]
    assert raw["lines"][0]["rva"] == stack["lines"][0]["rva"] == 0x1016


def check_store_producers(exe, path):
    # An indirect call might not define EAX. The later, definite reload
    # still feeds the outgoing argument and retains its own address.
    prefix = bytes.fromhex("4883ec38 ffd1 89442430 8b442430 89442420")
    data, _ = program([prefix+bytes.fromhex("ffd3 4883c438 c3")])
    path.write_bytes(data)
    answer, = session(exe, path, f"origin {0x1000+len(prefix):x},mem32[rsp+32]")
    assert text(answer)==["mov [rsp+0x20], eax ; from +0x100a", "input: mov eax, [rsp+0x30]"], answer
    assert "earlier source unresolved" in answer["scope"]

    # The defining operation survives even if one of its inputs is
    # unresolved. A volatile value, partial write or possible alternative
    # must never look like a full producer of the queried stack bytes.
    cases = {
        "memory": ("8b442430", "mov eax, [rsp+0x30]"),
        "sum": ("01d0", "add eax, edx"),
        "scaled": ("8b449110", "mov eax, [rcx+rdx*4+0x10]"),
        "incomplete_graph": ("8b442430", "mov eax, [rsp+0x30]"),
        "overwritten_low": ("8b442430 b004", None),
        "conditional": ("8b442430 85c9 0f45c2", None),
        "volatile": ("8b442430 ffd1", None),
        "other_block": ("8b442430 85d2 7406", None),
    }
    prefixes = [bytes.fromhex("4883ec38 " + code + " 89442420") for code, _ in cases.values()]
    data, starts = program([prefix + bytes.fromhex("ffd3 " + (
        "ffe2" if name in ("incomplete_graph", "other_block") else "4883c438 c3"))
        for name, prefix in zip(cases, prefixes)])
    path.write_bytes(data)
    for compact in (False, True):
        for (name, (_, expected)), first, prefix in zip(cases.items(), starts, prefixes):
            ip = first + len(prefix)
            query = f"origin {ip:x},mem32[rsp+32]"
            answer, = session(exe, path, query, compact=compact)
            assert "earlier source unresolved" in answer["scope"], (name, answer)
            if name == "volatile":
                assert text(answer)[0].endswith(f" ; after +0x{ip-6:x}"), answer
                assert "input:" not in str(answer) and "[rsp+0x30]" not in str(answer), answer
                continue
            if not expected:
                assert text(answer) == ["mov [rsp+0x20], eax"], (name, answer)
                continue
            assert text(answer) == [f"mov [rsp+0x20], eax ; from +0x{first+4:x}",
                                    "input: " + expected], (name, answer)
            assert [row["rva"] for row in answer["lines"]] == [ip-4, first+4]
            if name == "incomplete_graph":
                assert "partial:" in answer["scope"], answer
            first_row, rest = session(exe, path, query + " 1", "next", compact=compact)
            assert first_row["limited"] and first_row["lines"] + rest["lines"] == answer["lines"]


def check_stack_writers(exe, path):
    # Each query starts immediately before a CALL. The path to the
    # store crosses a join, and its source can cross a different join.
    gate = "85 c9 74 01 90 "
    cases = {
        "copy": "4889cb " + gate,
        "alias": "4989ca " + gate + "4c89d3 " + gate,
        "conflict": "4889cb 85d2 7403 4c89c3 ",
        "replace": "4889cb " + gate + "4889d3 " + gate,
        "reload": "48894c2430 " + gate + "488b5c2430 4889542430 " + gate,
        "field": "488b5918 " + gate,
        "partial": "4889cb " + gate + "b30a " + gate,
        "conditional": "4889cb 85d2 480f45da " + gate,
        "loop": "4889cb 45ffc0 75fb " + gate,
        "changed_loop": "4889cb 45ffc0 7403 4889d3 75f6 " + gate,
        "constant": "bb25000000 " + gate,
    }
    prefixes = [bytes.fromhex("4883ec38 " + value + "48895c2420") for value in cases.values()]
    data, starts = program([code + bytes.fromhex("ffd0 4883c438 c3") for code in prefixes])
    path.write_bytes(data)
    queries = {name: f"origin {entry + len(code):x},mem64[rsp+32]"
               for name, entry, code in zip(cases, starts, prefixes)}
    for compact in (True, False):
        results = dict(zip(cases, session(exe, path, *queries.values(), compact=compact)))
        for name in ("copy", "alias", "reload", "field", "loop"):
            assert str(results[name]).count("entry rcx (Win64 arg1)") == 1, results[name]
        assert "base: entry rcx" in str(results["field"])
        assert "stack from" in str(results["reload"]) and "entry rdx" not in str(results["reload"])
        assert "entry rdx" in str(results["replace"]) and "entry rcx" not in str(results["replace"])
        assert "mov ebx, 0x25" in str(results["constant"])
        for name in ("partial", "conditional"):
            assert text(results[name]) == ["mov [rsp+0x20], rbx"], results[name]
        for name, other in (("conflict", "r8"), ("changed_loop", "rdx")):
            answer = results[name]
            assert text(answer) == ["mov [rsp+0x20], rbx ; 2 possible inputs",
                                    "input: mov rbx, rcx", f"input: mov rbx, {other}"], answer
            one, two, three = session(exe, path, queries[name] + " 1", "next", "next", compact=compact)
            assert "earlier source unresolved" in one["scope"], one
            assert one["lines"] + two["lines"] + three["lines"] == answer["lines"] and not three["limited"]
        one, two, last, repeat = session(exe, path, queries["alias"] + " 1", "next", "next",
                                         queries["alias"], compact=compact)
        assert one["next_skip"] == 1 and two["next_skip"] == 2 and not last["limited"]
        assert one["lines"] + two["lines"] + last["lines"] == repeat["lines"] == results["alias"]["lines"]

    # Three possible stores with two predecessor copies each overflow
    # the secondary evidence budget. No alternative can disappear.
    code = bytes.fromhex("4989ca 4c89d3 4989d3 4c89df 4c89c5 4889ee " + gate +
                         "48895c2408 85c9740548897c2408 85d274054889742408 " + gate*2 + "488b442408")
    data, _ = program([code + b"\xc3"])
    path.write_bytes(data)
    for compact in (True, False):
        answer, = session(exe, path, f"origin {0x1000 + len(code):x},rax", compact=compact)
        assert "possible stores " in str(answer) and "earlier source unresolved" in answer["scope"], answer
        assert [row.split(" ;")[0].split(", ")[-1] for row in text(answer)
                if row.startswith("stack store: ")] == ["rbx", "rdi", "rsi"], answer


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
        "long_join": save+gate*35+load,
        "many_blocks": save+gate*265+load,
        "five_stores": save+"85 c9 74 05 48 89 54 24 08 "*4+load,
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
                 "unknown_index", "unknown_call", "possible_index", "uninitialized", "late_byte", "late_alias"):
        answer = results[name]
        assert "stack store:" not in str(answer) and "entry rcx" not in str(answer), (name, answer)
    assert "stack store:" in str(results["long_join"]), results["long_join"]
    # A long chain and the fifth alternative used to stop at unrelated
    # block and row counts. Require every reaching CFG definition.
    large=results["many_blocks"]
    assert [line["rva"] for line in large["lines"]]==[end["many_blocks"]-5,start["many_blocks"]],large
    assert "entry rcx (Win64 arg1)" in str(large) and "unresolved" not in large["scope"],large
    five=results["five_stores"]
    assert [line["rva"] for line in five["lines"][1:]]==[start["five_stores"]+9*i for i in range(5)],five
    assert str(five).count("entry rdx (Win64 arg2)")==4 and "unresolved" not in five["scope"],five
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


def check_nearby_paths(exe, path):
    # A large prefix cannot influence the value after complete writes
    # on all arms. A single open arm must still block the proof.
    gate = "4585c0 7401 90 "
    head = gate*42
    put = "c7442420 78563412 "
    load = "8b442420 "
    optional = "85d2 7408 "
    other = "c7442420 07000000 "
    grow = "4883ec08 c7442428 08000000 4883c408 "
    cases = [
        (put+gate, "c3", 1),
        (put+gate+"85c9 7404 88442424 ", "c3", 1),
        (put+gate+"85c9 7404 88442423 ", "c3", 0),
        (put+gate+"85c9 7402 8902 ", "c3", 0),
        (put+gate+"85c9 7402 ffd2 ", "c3", 0),
        (put+gate+"85c9 7404 4883ec08 ", "c3", 0),
        (put+optional+other, "c3", 2),
        (optional+other, "c3", 0),
        (put+"85d2 7410 "+grow, "c3", 2),
        (put+optional+other+optional+put+optional+put+optional+put, "c3", 5),
        # Five complete stores cannot hide a sixth arm with a partial write.
        (put+optional+other+optional+put+optional+put+optional+put+"85d2 7404 88542421 ", "c3", 0),
        # A previous iteration can reach the read through the latch.
        (put, other+"41ffc8 75ef c3", 2),
        ("", other+"41ffc8 75ef c3", 0),
        (put, "88542421 41ffc8 75f3 c3", 0),
        (put, "41ffc8 75f7 c3", 1),
    ]
    image, starts = program([bytes.fromhex(head+pre+load+post) for pre,post,_ in cases])
    path.write_bytes(image)
    cmds = []
    for at,(pre,_,_) in zip(starts,cases):
        ip = at+len(bytes.fromhex(head+pre))
        cmds += [f"origin {ip:x},mem32[rsp+32]", f"origin {ip+4:x},eax"]
    for compact in (False,True):
        pages = session(exe,path,*cmds,compact=compact)
        for i,(pre,post,expected) in enumerate(cases):
            direct,via = pages[2*i:2*i+2]
            assert len(direct["lines"])==expected, (i,pre,post,direct)
            assert str(via).count("stack store:")==expected, (i,pre,post,via)
            assert {x["rva"] for x in direct["lines"]} == {
                x["rva"] for x in via["lines"] if "stack store:" in x["text"]}, (i,direct,via)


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

    # A normal helper would preserve XMM0, but loader-written code cannot
    # certify this. Overlap the helper, then move the slot into padding.
    for overlap in (False, True):
        data, (target, start) = program([bytes.fromhex("31 c0 c3"), caller])
        struct.pack_into("<i", data, 0x200+start-0x1000+9, target-start-13)
        struct.pack_into("<II", data, 0x98+112+12*8, target if overlap else target+8, 8)
        path.write_bytes(data)
        query = f"origin {start+13:x},xmm0"
        first, _, again = session(exe, path, query, f"origin {start+13:x},rax", query)
        assert first == again and first["lines"][0]["rva"] == start+(8 if overlap else 4), first
        assert ("callee result unresolved" in first["scope"]) == overlap, first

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


def check_joined_vector_operands(exe, path):
    # Two diamonds prevent the short per-arm replay from reducing this to
    # one linear history. The read, the saved pointer and the eventual use
    # are distinct coordinates, including when a later write kills the GPR.
    joins = " 4585c9 7401 90 4585c0 7401 90 "
    frame = "4883ec38 "
    finish = " 4883c438"
    spill = "f30f114c2420 "
    load = " f30f10442420"
    cases = {
        "pointer": "4889cb" + joins + "f30f104310 4831db",
        "index": "4889cb 4c89c2" + joins + "f30f10449310 4831db 4831d2",
        "integer": "4189d3" + joins + "f3410f2ac3 4531db",
        "alternatives": "85d2 7405 4889cb eb03 4c89c3" + joins + "f30f1003",
        "missing": "85d2 7403 4889cb" + joins + "f30f1003",
        "partial": "4889cb" + joins + "85d2 7402 b301" + joins + "f30f1003",
        "call": "4989cb" + joins + "ffd0 f3410f1003",
        "split": "4889cb" + joins + "85d2 7406 f30f1003 eb04 f30f1001",
        "reload": frame + spill + joins + load + " 8902" + finish,
        "alias": frame + spill + joins + "8902" + load + finish,
        "overlap": frame + spill + joins + "85d2 7404 88542421" + load + finish,
        "mixed": frame + "85d2 740a c7442420 00123456 eb06 " + spill + joins + load + finish,
        "arg": joins + "f30f10442428",
        "loop": frame + spill + joins + "85d2 7406 f30f11542420 85c9 75f2" + load + finish,
        "frame": frame + "488d6c2420 " + spill + joins + "f30f104500" + finish,
    }
    bodies = [bytes.fromhex(code+" c3") for code in cases.values()]
    data, starts = program(bodies)
    path.write_bytes(data)
    entry = dict(zip(cases, starts))
    commands = {name: f"origin {ip+len(body)-1:x},xmm0.f32"
                for name, ip, body in zip(cases, starts, bodies)}
    for compact in (False, True):
        answers = session(exe, path, *commands.values(), compact=compact)
        assert all(not item["limited"] for item in answers)
        for index, item in enumerate(answers):
            if "scope_ref" in item:
                item["scope"] = answers[index-1]["scope"]
        result = dict(zip(cases, answers))
        for name, reg, arg in (("pointer", "rbx", "rcx"), ("integer", "r11d", "edx")):
            value = result[name]
            assert "unresolved" not in value["scope"] and len(value["lines"]) == 2, value
            assert value["lines"][1]["rva"] == entry[name] and f"mov {reg}, {arg}" in text(value)[1], value
        value = result["index"]
        assert "base: mov rbx, rcx" in text(value)[1] and "index: mov rdx, r8" in text(value)[2], value
        value = result["alternatives"]
        assert [z["rva"]-entry["alternatives"] for z in value["lines"][1:]] == [4, 9], value
        assert all(z.startswith("base(2): ") for z in text(value)[1:]), value
        first, last = session(exe, path, commands["alternatives"]+" 2",
                              commands["alternatives"]+" 1 2", compact=compact)
        assert first["limited"] and not last["limited"], (first, last)
        assert first["lines"]+last["lines"] == value["lines"], (first, last)
        for name in ("missing", "partial", "call"):
            value = result[name]
            assert "Win64 arg1" not in str(value) and "unresolved" in value["scope"], value
        split = text(result["split"])
        assert len(split) == 4 and "ptr [rbx]" in split[0] and "mov rbx, rcx" in split[1], split
        assert "ptr [rcx]" in split[2] and "base: entry rcx" in split[3], split
        for name in ("reload", "frame"):
            value = result[name]
            assert "stack from" in text(value)[0] and "entry xmm1.f32" in text(value)[1], value
        for name in ("alias", "overlap"):
            value = result[name]
            assert "stack value unresolved" in value["scope"] and "stack from" not in str(value), value
        for name in ("mixed", "loop"):
            value = result[name]
            assert "possible stores" in text(value)[0], value
            assert str(value).count("stack store:") == 2, value
        assert "Win64 arg5 slot" in text(result["arg"])[0], result["arg"]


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
        check_import_writes(exe, Path(tmp)/"imports.dll")
        check_callee_footprints(exe, Path(tmp)/"footprints.dll")
        check_switch_footprint(exe, Path(tmp)/"table.dll")
        check_frame_operands(exe, Path(tmp)/"frame-operands.dll")
        check_stack_portions(exe, Path(tmp)/"portions.dll")
        check_stack_parts(exe, Path(tmp)/"parts.dll")
        check_stack_fields(exe, Path(tmp)/"fields.dll")
        check_stack_call_roots(exe, Path(tmp)/"call-roots.dll")
        check_stack_updates(exe, Path(tmp)/"updates.dll")
        check_shared_fields(exe, Path(tmp)/"shared-fields.dll")
        check_frame_suffix(exe, Path(tmp)/"frame-suffix.dll")
        check_stack_operand(exe, Path(tmp)/"operands-stack.dll")
        check_stack_writers(exe, Path(tmp)/"joined-writers.dll")
        check_store_producers(exe, Path(tmp)/"store-producers.dll")
        check_joins(exe, Path(tmp)/"joins.dll")
        check_nearby_paths(exe, Path(tmp)/"nearby.dll")
        check_helpers(exe, Path(tmp)/"helper.bin")
        check_reuse(exe, Path(tmp)/"reuse.dll")
        check_operand_rows(exe, Path(tmp)/"operands.dll")
        check_eax_return_paths(exe, Path(tmp)/"eax-return.dll")
        check_vector_across_leaf(exe, Path(tmp)/"vector-through-leaf.dll")
        check_immediate_store_lanes(exe, Path(tmp)/"immediate-lanes.dll")
        check_vector_spill_gpr_slices(exe, Path(tmp)/"vector-spill.dll")
        check_joined_vector_operands(exe, Path(tmp)/"joined-vector.dll")
        check_lane_selection(exe, Path(tmp)/"lanes.dll")
    print("[PASS] cross-block stack origins, loop stores and helper frame effects")
