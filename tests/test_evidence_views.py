"""Public command round trips, using original file bytes and known code destinations."""
import json
import mmap
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile
import zipfile

from test_native_query import image, program
from native_xmm_cases import check_float_returns, check_xmm


def check_call_sources(path, query, session):
    def install(before, helper, after=b"\xc3", unwind=b""):
        call=0x1000+len(before)
        data,starts=program([before+b"\xe8\0\0\0\0"+after,bytes.fromhex(helper)])
        struct.pack_into("<i",data,0x201+len(before),starts[1]-(call+5))
        if unwind:
            section=0x98+240+40
            size,rva,_,raw=struct.unpack_from("<IIII",data,section+8)
            struct.pack_into("<I",data,raw+8,rva+size)
            struct.pack_into("<I",data,section+8,size+len(unwind))
            struct.pack_into("<I",data,section+16,size+len(unwind))
            data.extend(unwind)
        path.write_bytes(data)
        return call,starts[1]

    for helper,expected in (("48 89 d0 c3","entry rcx (Win64 arg1)"),
                            ("48 8b 42 10 c3","base: mov rdx, rcx ; entry rcx (Win64 arg1)"),
                            ("48 89 d0 31 d2 c3","entry rcx (Win64 arg1)"),
                            ("b8 37 00 00 00 c3","0x37")):
        call,leaf=install(bytes.fromhex("48 89 ca"),helper)
        whole=query(f"--origin={call+5:x},rax")
        pages=session(f"origin {call+5:x},rax 1\n"+"next\n"*(len(whole["lines"])-1))
        assert [r["rva"] for r in whole["lines"][:2]]==[call,leaf] and expected in str(whole),whole
        assert whole["lines"]==[row for page in pages for row in page["lines"]],pages

    frame=bytes.fromhex("48 83 ec 38")
    for disp,helper,known in (
        (0x00,"48 89 11 c3",True),(0x30,"49 89 cb 49 89 13 c3",True),
        (0x34,"48 89 11 c3",False),(0xf8,"48 89 11 c3",False),
        (0x38,"48 89 11 c3",False),(0x20,"48 89 d1 48 89 01 c3",False),
        (0x20,"48 89 11 41 b0 04 c3",False),(0x20,"48 89 11 48 89 02 c3",False)):
        call,_=install(frame+bytes.fromhex(f"48 8d 4c 24 {disp:02x}"),helper)
        answer=query(f"--origin={call+5:x},r8")
        assert ("entry r8 (Win64 arg3)" in str(answer))==known,answer
        assert ("unresolved" not in answer["scope"])==known,answer

    for helper,part in (("48 8b 44 24 28 c3","rdx"),("0f b6 44 24 29 c3","dh")):
        call,leaf=install(frame+bytes.fromhex("48 89 54 24 20"),helper)
        answer=query(f"--origin={call+5:x},rax")
        assert [r["rva"] for r in answer["lines"]]==[call,leaf,0x1004],answer
        assert f"entry {part} (Win64 arg2)" in str(answer),answer
    call,_=install(frame+bytes.fromhex("48 89 54 24 20 c6 44 24 21 07"),"48 8b 44 24 28 c3")
    answer=query(f"--origin={call+5:x},rax")
    assert "caller stack value unresolved" in answer["scope"] and "Win64 arg2" not in str(answer),answer
    call,leaf=install(frame+bytes.fromhex("4c 89 44 24 20"),"48 89 c8 48 03 44 24 28 c3")
    answer=query(f"--origin={call+5:x},rax")
    assert "stack input: entry r8 (Win64 arg3)" in str(answer) and "value: entry rcx (Win64 arg1)" in str(answer),answer
    assert {leaf+3,0x1004} <= {r["rva"] for r in answer["lines"]},answer
    call,leaf=install(bytes.fromhex("ba 2a 00 00 00"),"48 89 c8 4c 39 c1 48 0f 42 c2 c3")
    answer=query(f"--origin={call+5:x},rax")
    assert "flags: cmp" in str(answer) and "if true: mov edx" in str(answer) and "if false: mov rax" in str(answer),answer
    call,leaf=install(b"","48 39 d1 0f 92 c0 c3")
    answer=query(f"--origin={call+5:x},al")
    assert [r["rva"] for r in answer["lines"]]==[call,leaf+3,leaf] and "flags: cmp" in str(answer),answer

    # The caller passes order->buyer. A short lookup returns buyer->points
    # or zero, and leaves the order pointer in a volatile register.
    points="31 c0 48 85 c9 74 03 8b 41 08 c3"
    call,leaf=install(bytes.fromhex("48 83 ec 28 48 89 ca 48 8b 49 10"),points,
                      bytes.fromhex("83 f8 0e b8 00 00 00 00 7e 03 8b 42 04 48 83 c4 28 c3"))
    value,branch,guard,order=session(f"origin {call+5:x},eax\nbranch @2\nguards {call+15:x}\norigin {call+15:x},rdx\n")
    assert [r["rva"] for r in value["lines"]]==[call,leaf+5,leaf+7,call-4,leaf],value
    assert "conditional return candidates" in value["scope"] and "fall-through: mov eax, [rcx+0x08]" in str(value)
    assert "taken: xor eax, eax" in str(value) and "[rcx+0x10] ; base: entry rcx (Win64 arg1)" in str(value)
    assert [r["rva"] for r in branch["lines"]]==[leaf+5,leaf+2] and "Win64 arg1" in str(order)
    assert f"eax after +0x{call:x} call +0x{leaf:x}" in str(guard),guard
    pages=session(f"origin {call+5:x},eax 2\nnext\nnext\n")
    assert [row for page in pages for row in page["lines"]]==value["lines"] and not pages[-1]["limited"]

    # Two prices share the caller's pointer chain. Identical instructions
    # at distinct addresses are separate hops. Each price links back to
    # the same visible definition, even when the second is on another page.
    chain=bytes.fromhex("48 8b 41 08 48 8b 40 08 48 8b 40 08 48 8b 48 08")
    call,leaf=install(chain,"85 d2 74 04 8b 41 0c c3 8b 41 08 c3")
    project=path.with_suffix(".dfa")
    project.write_text("100c pricing ; rate table\n",encoding="utf-8")
    whole,first,last,raw=session(f"origin {call+5:x},eax\norigin {call+5:x},eax 7\nnext\nasm @1 1\n",
                                 "--project="+str(project))
    assert [r["rva"] for r in whole["lines"]]==[call,leaf+2,leaf+4,0x100c,0x1008,0x1004,0x1000,leaf+8],whole
    assert first["lines"]+last["lines"]==whole["lines"] and str(whole["lines"]).count("rate table")==1
    assert all("base from +0x100c" in str(page["lines"]) for page in (first,last)) and raw["lines"][0]["rva"]==leaf+8
    # A common parent alone is not enough to merge distinct sources.
    call,_=install(bytes.fromhex("48 8b 41 08 48 8b 48 08 48 8b 50 10"),"45 85 c0 74 04 8b 41 08 c3 8b 42 0c c3")
    value=query(f"--origin={call+5:x},eax")
    assert "base from" not in str(value) and [r["rva"] for r in value["lines"]].count(0x1000)==2,value

    # Four alternatives, two different fields and a fallback price copied
    # through EDX. The comparison uses EDX after EAX has been cleared.
    discount=("48 85 c9 74 1b 8b 41 04 85 c0 74 08 89 d0 83 79 08 31 7f 04 c3 "
              "cc cc cc 8b 41 0c c3 cc cc cc cc 31 c0 c3")
    call,leaf=install(bytes.fromhex("8b 51 08 48 8b 49 10"),discount,bytes.fromhex("89 c2 31 c0 83 fa 0a 7e 02 ff c0 c3"))
    value,guard=session(f"origin {call+9:x},edx\nguards {call+14:x}\n")
    assert {r["rva"] for r in value["lines"] if r["text"].startswith("return if ")}=={leaf+5,leaf+12,leaf+24,leaf+32}
    assert {call-7,call-4}<={r["rva"] for r in value["lines"]} and "cmp dword ptr [rcx+0x08]" in str(value)
    assert f"+0x{call+5:x} mov edx, eax ; eax after +0x{call:x} call +0x{leaf:x}" in str(guard),guard
    call,_=install(b"",points,bytes.fromhex("b8 01 00 00 00 85 c0 74 01 90 c3"))
    assert " after " not in str(query(f"--guards={call+14:x}"))
    call,_=install(bytes.fromhex("48 89 ca"),"31 c0 85 c9 74 02 31 d2 c3")
    assert "volatile register" in query(f"--origin={call+5:x},rdx")["scope"]
    call,_=install(frame+bytes.fromhex("4c 89 44 24 20"),"85 c9 74 06 48 8b 44 24 28 c3 31 c0 c3")
    assert "entry r8 (Win64 arg3)" in str(query(f"--origin={call+5:x},rax"))
    # No conclusions from one known path when the other is undefined, has
    # a store, loops, crosses an instruction, or exceeds the path budget.
    for code in ("85 c9 74 02 89 d0 c3","85 c9 74 03 89 d0 c3 89 11 31 c0 c3",
                 "31 c0 85 c9 74 fc c3","31 c0 85 c9 74 01 b8 31 c0 c3 00 c3",
                 "31 c0 "+"85 c9 74 02 89 d0 "*3+"c3","84 c9 74 03 88 d0 c3 b0 07 c3"):
        call,_=install(b"",code)
        value=query(f"--origin={call+5:x},eax")
        assert "callee result unresolved" in value["scope"] and len(value["lines"])==1,value

    # The entry is beyond the instruction history. Only a matching fixed
    # unwind allocation and an intact RSP can establish the caller's frame.
    allocation=bytes.fromhex("01 04 01 00 04 62 00 00")
    for record,body,displacement,known in (
        (allocation,b"",0x20,True),(allocation,b"",0x34,False),
        (allocation,bytes.fromhex("48 89 dc"),0x20,False),
        (bytes.fromhex("01 04 01 00 04 72 00 00"),b"",0x20,False),
        (bytes.fromhex("01 04 01 05 04 62 00 00"),b"",0x20,False),
        (bytes.fromhex("01 04 05 00 04 62"),b"",0x20,False)):
        call,_=install(frame+b"\x90"*156+body+bytes.fromhex(f"48 8d 4c 24 {displacement:02x}"),
                       "48 89 11 48 89 c8 c3",unwind=record)
        answer=query(f"--origin={call+5:x},rax")
        assert ("callee: mov rax, rcx" in str(answer))==known,answer
        assert ("assumes PE unwind frame" in answer["scope"])==known,answer
    prologue=frame+bytes.fromhex("66 0f 7f 74 24 20")
    call,_=install(prologue+b"\x90"*156+bytes.fromhex("48 8d 4c 24 10"),"48 89 11 48 89 c8 c3",
                   unwind=bytes.fromhex("01 0a 03 00 0a 68 02 00 04 62 00 00"))
    answer=query(f"--origin={call+5:x},rax")
    assert "callee: mov rax, rcx" in str(answer) and "assumes PE unwind frame" in answer["scope"],answer


def check_billing_sources(path, query, session):
    # The outer minimum selects a clamped subtotal. The clamping function
    # uses its own stack and another conditional move.
    def install(prefix, suffix, helper, restore="48 83 c4 28 c3"):
        before = bytes.fromhex(prefix)
        call = b"\xe8" + bytes(4)
        data, rv = program([before + call + bytes.fromhex(suffix),
                            bytes.fromhex("48 83 ec 28") + call + bytes.fromhex(restore), bytes.fromhex(helper)])
        first = rv[0] + len(before)
        for ip, target in ((first, rv[1]), (rv[1]+4, rv[2])):
            struct.pack_into("<i", data, 0x201+ip-0x1000, target-ip-5)
        path.write_bytes(data)
        return first+5, rv[1], rv[2]

    load = "8b 54 24 2c 48 8b 4c 24 20 39 d0 0f 47 c2 89 c2 c3"
    clamp = "8b 49 14 89 c2 29 c8 39 d1 ba 00 00 00 00 0f 43 c2 48 83 c4 28 c3"
    after, middle, inner = install("48 83 ec 38 48 89 4c 24 20 89 54 24 2c", load,
                                   "8b 41 08 0f af 41 0c 2b 41 10 c3", clamp)
    pointer, amount = session(f"origin {after+16:x},rcx\norigin {after+16:x},edx 40\n")
    assert "stack store:" in str(pointer) and "entry rcx (Win64 arg1)" in str(pointer), pointer
    assert {middle+23, inner, inner+3, inner+7} <= {r["rva"] for r in amount["lines"]}, amount
    assert "entry edx (Win64 arg2)" in str(amount) and "unresolved" not in amount["scope"], amount
    assert f"edx at compare: +0x{middle+12:x} mov edx, eax" in str(amount) and "if true: mov edx, 0x00" in str(amount)
    # A partial definition before CMP cannot stand for the whole register.
    body = bytes.fromhex("89 ca b2 05 39 d1 ba 00 00 00 00 0f 43 c2 c3")
    data, _ = program([body])
    path.write_bytes(data)
    assert "edx at compare" not in str(query("--origin=100e,eax"))

    for slot, helper, known in (("20", "48 83 ec 18 48 89 54 24 10 48 83 c4 18 c3", True),
                                ("20", "48 89 54 24 58 c3", False), ("20", "48 89 11 c3", False),
                                ("20", "48 83 ec 08 c3", False), ("c8", "c3", False)):
        # The nested return address alone overwrites [rsp-0x38].
        after, _, _ = install("48 83 ec 38 48 89 4c 24 "+slot, "48 8b 44 24 "+slot+" c3", helper)
        result = query(f"--origin={after+5:x},rax")
        assert ("Win64 arg1" in str(result)) == known, result

    # The guard's base can be overwritten after CMP, or partially replaced
    # before it. Only whole-register definitions before the use qualify.
    for before, after, known in (("", "48 89 d0", True), ("b0 01", "", False), ("", "", True)):
        body = bytes.fromhex("48 8b 01 48 8b 40 08 "+before+" 66 83 78 06 00 "+after+" 74 01 c3 c3")
        data, _ = program([body])
        path.write_bytes(data)
        guard = query(f"--guards={0x1000+len(body)-2:x}")
        assert ("+0x1003 mov rax, [rax+0x08]" in str(guard)) == known, guard
        assert ("+0x1000 mov rax, [rcx]" in str(guard)) == known and "mov rax, rdx" not in str(guard)
    for patch in ("", "b2 01", "31 d2"):
        body = bytes.fromhex("0f b6 51 04 "+patch+" 85 d2 74 01 90 c3")
        data, _ = program([body])
        path.write_bytes(data)
        guard = query(f"--guards={0x1000+len(body)-2:x}")
        assert ("+0x1000 movzx edx," in str(guard)) == (not patch), guard


def check_wrappers_and_comparisons(path, query, session):
    def install(before, prefix, suffix, leaf, transfer="e8", cycle=False):
        before,prefix,suffix,leaf=map(bytes.fromhex,(before,prefix,suffix,leaf))
        branch=bytes.fromhex(transfer)+bytes(4)
        data,rv=program([before+b"\xe8"+bytes(4)+b"\xc3",prefix+branch+suffix,leaf])
        call=rv[0]+len(before)
        inner=rv[1]+len(prefix)
        for ip,dest in ((call,rv[1]),(inner,rv[1] if cycle else rv[2])):
            struct.pack_into("<i",data,0x201+ip-0x1000,dest-ip-5)
        path.write_bytes(data)
        return call,inner,rv[2]

    frame,restore="48 83 ec 28","48 83 c4 28 c3"
    call,inner,leaf=install("48 89 ca",frame,"48 83 c0 0b "+restore,"48 89 d0 c3")
    whole=query(f"--origin={call+5:x},rax")
    assert [r["rva"] for r in whole["lines"]]==[call,inner+5,inner,leaf,0x1000] and "Win64 arg1" in str(whole),whole
    pages=session(f"origin {call+5:x},rax 1\n"+"next\n"*(len(whole["lines"])-1))
    assert whole["lines"]==[row for page in pages for row in page["lines"]],pages
    call,inner,leaf=install("",frame,"0f b6 c0 "+restore,"88 c8 c3")
    whole=query(f"--origin={call+5:x},rax")
    assert leaf in {r["rva"] for r in whole["lines"]} and "entry cl (Win64 arg1)" in str(whole),whole
    call,inner,leaf=install("",frame,restore,"88 c8 c3")
    al,wide=session(f"origin {call+5:x},al\norigin {call+5:x},rax\n")
    assert "entry cl" in str(al) and "callee result unresolved" in wide["scope"],(al,wide)
    # Tail transfers share the wrapper's return address and argument slots.
    call,tail,leaf=install("48 83 ec 38 4c 89 44 24 20","","","48 8b 44 24 28 c3","e9")
    whole=query(f"--origin={call+5:x},rax")
    assert [r["rva"] for r in whole["lines"]]==[call,tail,leaf,0x1004] and "Win64 arg3" in str(whole),whole
    for prefix,suffix,leaf_code,branch,cycle in (
            (frame,"c3","48 89 d0 c3","e8",False),
            (frame,"48 89 54 24 28 "+restore,"48 89 d0 c3","e8",False),
            (frame,restore,"c2 08 00","e8",False),
            (frame,restore,"48 89 11 48 89 d0 c3","e8",False),
            (frame,restore,"ff d2 c3","e8",False),
            (frame,restore,"48 89 d0 c3","e8",True),
            ("","","b8 07 00 00 00 c3","e9",True)):
        call,_,_=install("",prefix,suffix,leaf_code,branch,cycle)
        answer=query(f"--origin={call+5:x},rax")
        assert "callee result unresolved" in answer["scope"] and len(answer["lines"])==1,answer

    # The register is reassigned between CMP and the call that consumes its flags.
    call,_,_=install("b9 17 00 00 00 39 d1 44 89 c1","","","0f 9c c0 c3","e9")
    answer=query(f"--origin={call+5:x},al")
    assert "lhs: mov ecx, 0x17" in str(answer) and "rhs: entry edx" in str(answer) and "Win64 arg3" not in str(answer),answer
    call,_,_=install("4c 89 c1","","","66 39 51 04 0f 94 c0 c3","e9")
    answer=query(f"--origin={call+5:x},al")
    assert "lhs base: mov rcx, r8" in str(answer) and "rhs: entry dx" in str(answer),answer
    call,_,_=install("89 d1","","","85 c9 0f 94 c0 c3","e9")
    answer=query(f"--origin={call+5:x},al")
    assert str(answer).count("entry edx")==1 and "value: mov ecx, edx" in str(answer),answer
    # An outer ADD retains the unproved FS base of its boolean operand.
    call,_,_=install("","","","64 48 39 11 0f 94 c0 44 00 c0 c3","e9")
    answer=query(f"--origin={call+5:x},al")
    assert "comparison inputs partial" in answer["scope"] and all(f"Win64 arg{i}" in str(answer) for i in (1,2,3)),answer
    for patch,known in (("",True),("c6 44 24 21 03",False)):
        call,_,_=install("48 83 ec 38 4c 89 44 24 20 "+patch,"","","48 39 54 24 28 0f 94 c0 c3","e9")
        answer=query(f"--origin={call+5:x},al")
        assert "rhs: entry rdx" in str(answer) and ("lhs: entry r8" in str(answer))==known,answer
        assert ("comparison inputs partial" in answer["scope"])!=known,answer
    # The wrapper spills a pointer to the home area supplied by its caller.
    # Replaying a nested call must keep both physical return addresses protected.
    bit_field="48 8b 01 8b 40 03 c1 e8 09 24 01 c3"
    for outside,disp,known in (("48 83 ec 28",0x30,True),("48 83 ec 28",0x28,False),("",0x30,False)):
        prefix=frame+f" 48 89 54 24 {disp:02x} 48 8d 4c 24 {disp:02x}"
        call,inner,leaf=install(outside,prefix,restore,bit_field)
        answer=query(f"--origin={call+5:x},al")
        assert ("Win64 arg2" in str(answer))==known,answer
        if known:
            assert {inner,leaf,leaf+3,leaf+6} <= {r["rva"] for r in answer["lines"]} and "stack store:" in str(answer),answer
        else: assert "callee result unresolved" in answer["scope"],answer
    for before,leaf_code,expected,blocked in (
        ("48 83 ec 38 48 89 54 24 20 48 8d 4c 24 20 4c 89 44 24 20","48 8b 01 c3","Win64 arg3","Win64 arg2"),
        ("48 83 ec 38 48 89 54 24 20 48 8d 4c 24 20","4c 89 09 48 8b 01 c3","mov rax, [rcx]","Win64 arg2"),
        ("48 89 54 24 f8 48 8d 4c 24 f8","48 8b 01 c3","mov rax, [rcx]","Win64 arg2")):
        call,_,_=install(before,"","",leaf_code,"e9")
        answer=query(f"--origin={call+5:x},rax")
        assert expected in str(answer) and blocked not in str(answer),answer
    call,inner,leaf=install("",frame+" 48 8d 51 04","f3 0f 10 00 "+restore,
                            "f3 0f 10 01 0f 2f 02 48 0f 47 d1 48 89 d0 c3")
    answer=query(f"--origin={call+5:x},xmm0.f32")
    assert {inner,leaf+4,leaf+7,inner+5} <= {r["rva"] for r in answer["lines"]} and "Win64 arg1" in str(answer),answer

    # Home slots carry the last explicit store. They have no implicit arg1..4.
    home=frame+" 4c 89 44 24 08"
    for prefix,reader,reg,known,missing in (
            (home,"48 8b 44 24 10","rax","Win64 arg3","arg2"),
            (home,"48 89 c8 48 03 44 24 10","rax","Win64 arg3","arg2"),
            (home,"48 39 54 24 10 0f 94 c0","al","lhs: entry r8","comparison inputs partial"),
            (frame+" f2 0f 11 54 24 08","f2 0f 10 44 24 10","xmm0.f64","xmm2.f64 (Win64 arg3)","arg2"),
            (frame,"48 8b 44 24 38","rax","Win64 arg2","arg3"),
            (frame,"f2 0f 10 44 24 38","xmm0.f64","Win64 arg2","arg3"),
            (frame,"48 8b 44 24 10","rax","partial callee inputs","Win64 arg"),
            (home+" c6 44 24 09 00","48 8b 44 24 10","rax","partial callee inputs","Win64 arg3"),
            (home,"48 8b 04 24","rax","partial","Win64 arg3")):
        call,_,_=install(frame+" 48 89 14 24",prefix,restore,reader+" c3")
        answer=query(f"--origin={call+5:x},{reg}")
        assert known in str(answer) and missing not in str(answer),answer


def check_adjacent_jcc_source(path, query):
    def install(body):
        data,starts=program([bytes.fromhex(body)])
        path.write_bytes(data)
        return starts[0]

    # The second condition reads the same CMP after the first is not
    # taken; the producer is in its sole direct fall-through predecessor.
    start=install("8b0183f80174037e02c3c3c3")
    one=query(f"--branch={start+5:x}")
    two=query(f"--branch={start+7:x}")
    assert one["lines"][1]["rva"]==two["lines"][1]["rva"]==start+2,(one,two)
    assert one["lines"][1]["text"]==two["lines"][1]["text"],(one,two)
    assert f"+0x{start:x} mov eax" in two["lines"][1]["text"],two

    # A rejoining arm supplies another flag writer. Do not attach the
    # first arm's read to the second Jcc as its only source.
    start=install("4585c0740a8b0183f80174077e05c385d2ebf9c3")
    join=query(f"--branch={start+12:x}")
    assert [r["rva"] for r in join["lines"]]==[start+12,start+7,start+15],join
    assert "mov eax" not in str(join),join

    # A same-function direct CALL can reach the second branch without
    # appearing as a normal Graph predecessor. Keep the old flags-only row.
    start=install("8b0183f80174077e03c39090c390e8f4ffffffc3")
    alternate=query(f"--branch={start+7:x}")
    assert alternate["lines"][1]["rva"]==start+2 and "mov eax" not in str(alternate),alternate

    # A non-writing register copy leaves the old flags live, but is
    # not the adjacent second-branch case covered here.
    start=install("8b0183f801740489d07e01c3c3")
    delayed=query(f"--branch={start+9:x}")
    assert delayed["lines"][1]["rva"]==start+2 and "mov eax" not in str(delayed),delayed

    # A call result is not a local address/value witness in the new path.
    data,starts=program([bytes.fromhex("e80000000083f80174037e02c3c3c3"),bytes.fromhex("b803000000c3")])
    struct.pack_into("<i",data,0x201,starts[1]-(starts[0]+5))
    path.write_bytes(data)
    call=query(f"--branch={starts[0]+10:x}")
    assert call["lines"][1]["rva"]==starts[0]+5 and " after " not in str(call),call

    # A fresh TEST overrides the prior CMP; the old load is no longer
    # the source of the flag value reaching the second branch.
    start=install("8b0183f801740485c07e01c3c3")
    overwritten=query(f"--branch={start+9:x}")
    assert overwritten["lines"][1]["rva"]==start+7 and "mov eax" not in str(overwritten),overwritten


def check_x87_branch_writers(path, query):
    def install(code):
        data, (entry,) = program([bytes.fromhex(code)])
        path.write_bytes(data)
        return entry

    # FCOMI/FUCOMI (with or without pop) produce integer compare flags.
    # Keep the original writer even after an unrelated x87 stack pop.
    variants = (
        ("d9 ee d9 e8 df e8 7a 01 c3 c3", 6, 4, "unordered"),
        ("d9 ee d9 e8 df e9 dd d8 77 01 c3 c3", 8, 4, "greater"),
        ("d9 ee d9 e8 db f1 76 01 c3 c3", 6, 4, "less, equal or unordered"),
        ("d9 ee d9 e8 df f1 73 01 c3 c3", 6, 4, "greater or equal"),
        ("d9 ee d9 e8 db e9 7b 01 c3 c3", 6, 4, "ordered"),
        # After FNINIT all x87 tags are empty. A masked invalid sets CF,
        # while FLDCW 0x037e leaves an unmasked invalid and earlier CF.
        # Unknown FLDCW cannot establish either alternative.
        ("db e3 39 c0 db e8 73 01 c3 c3", 6, 4, "greater or equal"),
        ("db e3 66 c7 44 24 fe 7e 03 d9 6c 24 fe 39 c0 db e8 73 01 c3 c3",
         17, 15, "greater or equal"),
        ("db e3 d9 2f 39 c0 db e8 73 01 c3 c3", 8, 6, "greater or equal"),
    )
    for code, at, writer, outcome in variants:
        entry = install(code)
        raw = query(f"--asm={entry + writer:x}", "--native-limit=1")["lines"][0]
        branch = query(f"--branch={entry + at:x}")
        assert [row["rva"] for row in branch["lines"]] == [entry + at, entry + writer], branch
        assert branch["lines"][1]["text"] == (
            raw["text"] + " ; if flags updated: taken on x87 compare outcome: " + outcome
        ), branch
        assert branch["scope"] == (
            "flag sources on known predecessor paths; additional flag sources unresolved"
        ), branch

    # FCOMP affects x87 status, not EFLAGS. TEST writes new integer flags.
    for code, at, writer in (
        ("85 c0 d9 ee d9 e8 d8 d9 74 01 c3 c3", 8, 0),
        ("d9 ee d9 e8 df e9 85 c0 74 01 c3 c3", 8, 6),
        ("d9 ee d9 e8 d8 d9 74 01 c3 c3", 6, None),
    ):
        entry = install(code)
        branch = query(f"--branch={entry + at:x}")
        expected = [entry + at] if writer is None else [entry + at, entry + writer]
        assert [row["rva"] for row in branch["lines"]] == expected, branch
        assert "taken on x87 compare outcome" not in str(branch), branch

    # A reachable alternative CMP overrides the flags on its own path.
    entry = install("85 ff 74 08 d9 ee d9 e8 df e9 eb 02 39 d0 76 01 c3 c3")
    joined = query(f"--branch={entry + 14:x}")
    assert [row["rva"] for row in joined["lines"]] == [entry + 14, entry + 12, entry + 8], joined
    assert joined["lines"][2]["text"].endswith("conditional x87 flag writer"), joined
    assert "taken on x87 compare outcome" not in str(joined), joined
    assert joined["scope"] == (
        "flag producer on a known predecessor path; additional flag sources unresolved"
    ), joined
    short = query(f"--branch={entry + 14:x}", "--native-limit=2")
    assert short["lines"] == joined["lines"][:2] and short["scope"] == joined["scope"], short


def check(exe, root):
    path = root / "views.exe"
    env = dict(os.environ, DFA_CACHE=str(root / "cache"))

    def run(*args, commands=None, source=None):
        return subprocess.run([exe, source or path, *args], input=commands, capture_output=True,
                              text=True, encoding="utf-8", env=env, timeout=40)

    def query(*args, source=None):
        result = run(*args, "--json", source=source)
        assert result.returncode == 0, result.stderr
        return json.loads(result.stdout)

    def session(commands, *flags):
        result = run("--session", *flags, commands=commands)
        assert result.returncode == 0, result.stderr
        return [json.loads(line) for line in result.stdout.splitlines()]

    def from_ret(code, view="xmm0.f64"):
        body=bytes.fromhex(code+" c3")
        path.write_bytes(program([body])[0])
        return query(f"--origin={0x1000+len(body)-1:x},{view}")

    save64="66 48 0f 7e cb"      # RBX = low XMM1
    restore64="66 48 0f 6e c3"   # low XMM0 = RBX
    roundtrip=from_ret(save64+" "+restore64)
    assert roundtrip["lines"][-1] == {"rva":0x1000,"text":"value: entry xmm1.f64"},roundtrip
    for code,view in ((save64+" "+restore64,"xmm0.u128"),(save64+" "+restore64,"xmm0.f32"),
                      ("66 0f ef c9 "+save64+" "+restore64,"xmm0.f64"),  # XMM1 not at entry
                      ("66 0f 7e cb "+restore64,"xmm0.f64"),             # only EBX source
                      (save64+" b3 07 "+restore64,"xmm0.f64")):          # partial GPR overwrite
        answer=from_ret(code,view)
        assert all("entry xmm1.f64" not in row["text"] for row in answer["lines"]),answer

    def with_call(before,after):
        prefix,suffix=bytes.fromhex(before),bytes.fromhex(after)
        body=prefix+b"\xe8"+bytes(4)+suffix+b"\xc3"
        data,starts=program([body,bytes.fromhex("b8 07 00 00 00 c3")])
        struct.pack_into("<i",data,0x201+len(prefix),starts[1]-starts[0]-len(prefix)-5)
        path.write_bytes(data)
        return query(f"--origin={starts[0]+len(body)-1:x},xmm0.f64")
    # Physical RBX is preserved by the direct leaf. A volatile RAX
    # save or a call before the capture cannot prove the entry vector.
    saved=with_call("53 "+save64,restore64+" 5b")
    assert saved["lines"][-1] == {"rva":0x1000,"text":"value: entry xmm1.f64"},saved
    for answer in (with_call(""," ".join((save64,restore64))),
                   with_call("66 48 0f 7e c8","66 48 0f 6e c0")):
        assert all("entry xmm1.f64" not in row["text"] for row in answer["lines"]),answer

    data = image()
    data[0x200:0x20c] = bytes.fromhex("ff e0 c3 eb 02 90 cc b8 34 12 00 00")
    data[0x20c:0x20e] = bytes.fromhex("c3 0f")
    path.write_bytes(data)
    expected = [0x1000,0x1002,0x1003,0x1005,0x1006,0x1007,0x100c,0x100d]
    whole = query("--linear-asm=1000..100e", "--native-limit=all")
    assert [line["rva"] for line in whole["lines"]] == expected
    assert whole["lines"][-1]["text"].startswith("db ")
    assert query("--asm=1000")["lines"] == whole["lines"][:1]
    structured = query("--explain=1000")
    assert "unresolved indirect jump" in structured["scope"]
    assert "linear-asm" not in str(structured) and "fallback" not in structured
    cursor, joined = "1000..100e", []
    while cursor:
        page, = session(f"linear-asm {cursor} 2\n")
        joined += page["lines"]
        cursor = page.get("next_address")
    assert joined == whole["lines"]
    # Deliberately end in the middle of MOV. No byte outside the selection may complete it.
    assert query("--linear-asm=1007..1008")["lines"] == [{"rva":0x1007,"text":"db 0xb8"}]
    assert run("--linear-asm=1000..2001").returncode
    assert query("--linear-asm=off:2ff..off:300")["lines"] == [{"rva":0x10ff,"text":"db 0x00"}]
    assert query("--bytes=10ff..off:300")["bytes"]=="00"
    assert query("--bytes=1007..100c")["bytes"] == "b8 34 12 00 00"
    assert query("--bytes=off:dec:519..off:20c")["bytes"] == "b8 34 12 00 00"
    # Identical encodings can name different locations. Include an immediate
    # changing after the first four bytes, plus a truncated final copy.
    pattern=bytes.fromhex("48 8d 05 00 00 00 00 e8 00 00 00 00 48 83 c0 01 b8 01 02 03 04")
    stream=pattern*3+pattern[:-1]+b"\x05"+pattern[:-1]
    mapped,_=program([stream])
    extra=root/"linear-repeat.exe"
    extra.write_bytes(mapped)
    linear=query(f"--linear-asm=1000..{0x1000+len(stream):x}","--native-limit=all",source=extra)
    rows=linear["lines"]
    for index in (0,1):
        assert len({rows[k*4+index]["text"] for k in range(5)})==5
    assert rows[3]["text"]!=rows[15]["text"] and rows[19]["text"]=="db 0xb8"
    archive = root/"sample.zip"
    with zipfile.ZipFile(archive, "w", zipfile.ZIP_DEFLATED) as z:
        z.writestr("module.exe", data)
    assert query("--zip-member=0","--linear-asm=1000..100e","--native-limit=all",source=archive)["lines"] == joined
    raw = root/"raw.bin"
    raw.write_bytes(bytes(range(47)))
    view = "off:0x1..off:0x2f"
    chunks = []
    while view:
        page = query("--bytes="+view,"--native-limit=7",source=raw)
        chunks += bytes.fromhex(page["bytes"])
        view = page.get("next_address")
    assert bytes(chunks) == raw.read_bytes()[1:]
    assert run("--bytes=off:30",source=raw).returncode

    # These two targets collide in the image-local return-proof cache.
    # Use a fresh caller for each request to force another target lookup.
    targets = [0x1000, 0x3ac0] * 3
    bodies = [bytes.fromhex("b9 05 00 00 00 cd 29"), b"\xcc"*0x2ab0, b"\xc3"]
    for j, target in enumerate(targets):
        displacement = target - (0x3ad0 + 16*j) - 5
        bodies.append(b"\xe8" + struct.pack("<i", displacement) + bytes.fromhex("b8 02 00 00 00 c3"))
    collision, addresses = program(bodies)
    assert addresses[2] == 0x3ac0
    path.write_bytes(collision)
    commands = [f"function-asm {ip:x}\n" for ip in addresses[3:]]
    for order in (range(6), reversed(range(6))):
        indices = list(order)
        replies = session("".join(commands[j] for j in indices), "--gpu=off")
        assert len(replies) == len(indices)
        for j, reply in zip(indices, replies):
            stops = targets[j] == 0x1000
            assert len(reply["lines"]) == (1 if stops else 3), reply
            assert ("noreturn" in reply["lines"][0]["text"]) == stops, reply

    # Windows fast-fail has no normal successor. A separate branch reaches
    # the live CALL. Both call instructions remain visible in a linear view.
    fail=bytearray.fromhex("85 c9 74 0d b9 05 00 00 00 cd 29 e8 00 00 00 00 c3 e8 00 00 00 00 c3")
    for off in (11,17): struct.pack_into("<i",fail,off+1,32-(off+5))
    for subsystem,known in ((2,True),(3,True),(10,False),(0,False)):
        data,starts=program([fail,b"\xc3"])
        assert starts==[0x1000,0x1020]
        struct.pack_into("<H",data,0x98+68,subsystem)
        path.write_bytes(data)
        asm,calls,refs,body,raw_view=session("function-asm entry\ncalls entry\nxref 1020\ndecompile entry\nlinear-asm 1009..1017\n")
        live=[0x1011] if known else [0x100b,0x1011]
        assert [r["rva"] for r in asm["lines"] if r["text"].startswith("call ")]==live
        assert [r["rva"] for r in refs["lines"] if r["text"]=="call"]==live
        assert (calls["lines"][0]["rva"]==live[0]) and ("interrupt transfer" in asm["scope"])!=known
        assert ("__fastfail(ecx)" in str(body["lines"]))==known
        assert {0x100b,0x1011}<={r["rva"] for r in raw_view["lines"]}
    # A byte pair embedded in a constant or a returning branch is insufficient
    # to conclude that the caller stops. Prove each reached instruction.
    caller=bytes.fromhex("e8 0b000000 e8 16000000 c3")
    for helper,returns in (("b9 05000000 cd29",False),
                           ("85 c9 74 02 cd29 cd29",False),
                           ("85 c9 74 02 cd29 c3",True),("b8 cd290000 c3",True)):
        blob,entries=program([caller,bytes.fromhex(helper),b"\xc3"])
        assert entries==[0x1000,0x1010,0x1020]
        path.write_bytes(blob)
        one,batch,refs=session("function-asm entry\nfunction-asm entry,1010,1020\nxref 1020\n")
        assert (0x1005 in {row["rva"] for row in one["lines"]})==returns
        assert batch["functions"][0]["answer"]["lines"]==one["lines"]
        assert (0x1005 in {row["rva"] for row in refs["lines"]})==returns

    many = b"\x90"*4101+b"\xc3"
    blob, _ = program([many])
    # Make the original .pdata a second executable section with a single RET.
    blob = bytearray(blob)
    second = 0x98+240+40
    second_rva, _, second_raw = struct.unpack_from("<III",blob,second+12)
    struct.pack_into("<I",blob,second+36,0x60000020)
    struct.pack_into("<I",blob,second+8,1)
    blob[second_raw]=0xc3
    path.write_bytes(blob)
    full=query("--linear-asm=all","--native-limit=all")
    assert [r["rva"] for r in full["lines"]] == list(range(0x1000,0x1000+4112))+[second_rva]
    cursor="all"
    for n in (0, 4096):
        page=query("--linear-asm="+cursor,"--native-limit=4096")
        assert page["lines"]==full["lines"][n:n+4096]
        cursor=page.get("next_address")
    assert cursor is None
    assert "ret" in run("--linear-asm=all","--native-limit=all").stdout

    # Read distinct pages after the shared operand windows have turned over.
    # Each function has different immediates and independently numbered body rows.
    bodies=[(b"\xc7\x01"+struct.pack("<I",i+1)+bytes.fromhex("ff c1 85 d2 75 02 31 c0"))*1700+b"\xc3"
            for i in range(10)]
    binary,starts=program(bodies)
    path.write_bytes(binary)
    groups=[[f"explain {s:x} 5 4150",f"decompile {s:x} 7 4201",f"function-asm {s:x} 3 4150",
             f"guards {s+14:x} 1"] for s in starts]
    requests=[cmd for group in groups for cmd in group]
    reference=dict(zip(requests,session("\n".join(requests)+"\n","--gpu=off"),strict=True))
    assert all(row["lines"] for cmd,row in reference.items() if not cmd.startswith("guards"))
    interleaved=[groups[i][j] for j in (0,3,1,2,0) for i in (9,3,8,1,7,0,4,6,5,2)]
    assert session("\n".join(interleaved)+"\n","--gpu=off")==[reference[cmd] for cmd in interleaved]

    # A search hit inside a comparison is not itself an instruction boundary.
    literal=image()
    literal[0x200:0x20a]=bytes.fromhex("81 39 42 4f 4f 4b 75 01 c3 c3")
    path.write_bytes(literal)
    cmd="search-in .text BOOK\nasm @1 1\nnext\n"
    for mode in ("--session","--session-compact"):
        found,asm,more=map(json.loads,run(mode,commands=cmd).stdout.splitlines())
        assert found["hits"][0]["offset"]==0x202,found
        assert asm["lines"][0]["rva"]==0x1000 and asm["lines"][0]["text"].startswith("cmp "),asm
        assert "+0x1002 inside instruction" in asm["scope"] and more["lines"][0]["rva"]==0x1006
    assert query("--asm=off:202","--native-limit=1")["lines"][0]["rva"]==0x1002
    assert query("--asm=str:202","--native-limit=1")["lines"][0]["rva"]==0x1000

    path.write_bytes(image())
    hit, = session("search ello\n")
    at = hit["hits"][0]["at"]
    refs, = session(f"xref {at}\n")
    ref, = refs["lines"]
    assert ref["at"]=="0x1005" and "string start" in ref["text"]
    assert query("--xref=off:401")["lines"]==[]
    assert session(f"asm {ref['at']} 1\n")[0]["lines"][0]["text"].startswith("lea")
    assert query("--bytes="+at,"--native-limit=4")["bytes"]=="65 6c 6c 6f"
    assert session(f"xref {at}\nasm {ref['rva']} 1\n")[1]["error"].startswith("ambiguous address")
    assert query("--asm=dec:"+str(ref["rva"]),"--native-limit=1")["lines"][0]["rva"]==ref["rva"]
    compact=run("--session-compact",commands="search ello\nxref @1\nasm @1 1\nasm @2\nbytes @1 2\n")
    a,b,c,d,e=map(json.loads,compact.stdout.splitlines())
    assert "at" not in a["hits"][0] and "at" not in b["lines"][0]
    assert b["lines"][0]["rva"]==c["lines"][0]["rva"]==ref["rva"]
    assert "error" in d and e["bytes"]=="48 8d"
    # Keep the resolved cursor across bad input; @N always addresses the new page.
    first,bad,second,done,raw=session("function-asm entry 2\nasm @99 1\nnext\nnext\nasm @1 1\n")
    invalid, count, skipped, address, unknown, resumed = session(
        "function-asm entry 2 0 +0x1000\nasm entry 4097\nbytes entry 1 2\ncalls\n"
        "nonexistent entry\n  asm entry 1\n")
    assert "FROM requires" in invalid["error"] and "1 to 4096" in count["error"]
    assert "next address" in skipped["error"] and "address after calls" in address["error"]
    assert "unknown session command" in unknown["error"] and resumed["lines"][0]["rva"] == 0x1000
    assert [l["rva"] for l in first["lines"]]==[0x1000,0x1005] and "error" in bad
    assert second["lines"]==[{"rva":0x100c,"text":"ret"}] and "error" in done and raw["lines"]==second["lines"]
    batch,lookup=session("function-asm entry,1020 2\nasm @3 1\n")
    assert lookup["lines"][0]["rva"]==batch["functions"][1]["answer"]["lines"][0]["rva"]
    # Compact continuations skip exhausted and failed members. Keep duplicate
    # addresses, the batch envelope for a sole survivor, and flattened @N.
    commands="function-asm 1020,entry,invalid,1020 1\nnext\nasm @99\nnext\nasm @1 1\n"
    complete=session(commands)
    compact=run("--session-compact",commands=commands)
    first,second,bad,last,lookup=map(json.loads,compact.stdout.splitlines())
    assert first==complete[0] and "error" in bad
    assert second["functions"]==[item for item in complete[1]["functions"] if "error" not in item["answer"]]
    assert last["functions"]==[complete[3]["functions"][1]]
    assert last["functions"][0]["answer"]["lines"]==lookup["lines"]==[{"rva":0x100c,"text":"ret"}]
    duplicates=run("--session-compact",commands="function-asm entry,1020,entry 2\nnext\nasm @2 1\n")
    _,pair,lookup=map(json.loads,duplicates.stdout.splitlines())
    assert [f["address"] for f in pair["functions"]]==["entry","entry"]
    assert pair["functions"][1]["answer"]["lines"]==lookup["lines"]
    page,continued=session("bytes off:0x200..off:0x206 3\nnext\n")
    assert page["bytes"]+" "+continued["bytes"]==query("--bytes=off:200..off:206")["bytes"]
    old_paste=session(f"xref {at}\nasm 0x1020 1\nbytes off:0 2\nasm {ref['rva']} 1\n")
    assert old_paste[-1]["error"].startswith("ambiguous address")

    # Both 4097 decimal and 0x4097 are executable here. A change of mode
    # must not silently redirect an address copied from a compact asm page.
    path.write_bytes(program([b"\x90\x90\xc3"+b"\x90"*0x3100])[0])
    commands=("asm entry 2\ncalls entry\nasm 4097 1\nexplain entry 1 0 4098\n"
              "asm dec:4097 1\nasm 0x4097 1\nexplain entry 1 0 dec:4098\n")
    page,_,bad,origin,dec,hex_page,body=map(json.loads,run("--session-compact",commands=commands).stdout.splitlines())
    assert "dec:4097" in bad["error"] and "0x4097" in bad["error"]
    assert "dec:4098" in origin["error"] and body["lines"][0]["rva"]==page["next_rva"]
    assert dec["lines"]==page["lines"][1:] and hex_page["lines"][0]["rva"]==0x4097
    commands=("asm entry 2\nfunction-asm @1,4097 1\nasm 0x1000..4098 1\n"
              "function-asm @1,dec:4097 1\n")
    _,later,endpoint,explicit=map(json.loads,run("--session-compact",commands=commands).stdout.splitlines())
    assert "dec:4097" in later["error"] and "dec:4098" in endpoint["error"]
    assert len(explicit["functions"])==2,explicit
    assert session("asm entry 2\ncalls entry\nasm 4097 1\n")[-1]==hex_page

    # A 4097-row compact batch has anchors but does not enter the bounded
    # history. Its very last address (8208) also names real code as hex.
    data, entries = program([b"\x90"*4096+b"\xc3", b"\xc3", b"\xcc"*(0x8200-0x2020), b"\x90"*8+b"\xc3"])
    assert entries == [0x1000, 8208, 0x2020, 0x8200]
    path.write_bytes(data)
    wide = "function-asm entry,0x2010 4096\n"
    commands = (wide+"function-asm @1,8208,4096 1\nasm 0x1000..8208 1\n"
                "function-asm @1,0x1000,8208,8208 1\nexplain 8208[0]\n"
                "function-asm @4097,dec:8208,0x8208,8209 1\n")
    wide_page, later, endpoint, repeated, selector, explicit = map(
        json.loads, run("--session-compact", commands=commands).stdout.splitlines())
    assert sum(len(x["answer"]["lines"]) for x in wide_page["functions"]) == 4097
    for error in (later, endpoint, repeated, selector):
        assert "dec:8208" in error["error"] and "0x8208" in error["error"], error
    assert [x["answer"]["lines"][0]["rva"] for x in explicit["functions"][:3]] == [8208, 8208, 0x8200]
    assert len(explicit["functions"]) == 4
    _, error, tail, fresh = map(json.loads, run("--session-compact", commands=
        wide+"function-asm @1,8208 1\nnext\nasm 8208 1\n").stdout.splitlines())
    assert "dec:8208" in error["error"]
    assert tail["functions"][0]["answer"]["lines"][0]["rva"] == 0x2000
    assert fresh["lines"][0]["rva"] == 0x8208

    # GCC can hoist a jump table LEA before a loop. The back edge skips the
    # LEA but executes both the selector load and the unsigned guard again.
    # Clobbering the base on just one case or skipping the guard must keep
    # the alternate-entry qualification in all local views.
    for writes,back,verified in (("41 ff c3",0xcf,True),("45 31 c0",0xcf,False),
                                 ("41 ff c3",0xd7,False),("41 b0 10",0xcf,False)):
        body=bytearray(b"\xcc"*0x58)
        body[:0x18]=bytes.fromhex("4c 8d 05 49 00 00 00 0f b6 02 83 f8 01 77 21 49 63 04 80 4c 01 c0 ff e0")
        body[0x18:0x1d]=bytes.fromhex("41 ff c2 eb 13")
        body[0x20:0x25]=bytes.fromhex(writes+" eb 0b")
        body[0x30:0x39]=bytes.fromhex("48 ff c2 48 39 ca 75")+bytes([back,0xc3])
        struct.pack_into("<ii",body,0x50,0x18-0x50,0x20-0x50)
        path.write_bytes(program([body])[0])
        for mode in ("explain","decompile","function-asm","calls"):
            view=query("--"+mode+"=entry","--native-limit=64")
            assert ("alternate entry" not in view["scope"])==verified,(writes,back,mode,view)
            if mode in ("explain","decompile"):
                assert ("switch (" in str(view))==verified and "1:+0x1020" in str(view),view
                for index in (0,1):
                    def arm(address):
                        return query(f"--{mode}={address:x}[{index}]","--native-limit=5")
                    assert arm(0x100a)==arm(0x1016)==arm(0x1000)
        # A size-optimized loop branches to its exit comparison before the
        # selector load. The comparison sits outside the switch decode window.
        if back==0xcf:
            body[7:7]=bytes.fromhex("48 39 ca 74 31")
            struct.pack_into("<i",body,3,0x1055-0x1007)
            body[0x3c]=0xca
            path.write_bytes(program([body])[0])
            view=query("--explain=entry","--native-limit=64")
            assert ("switch (" in str(view))==verified and "1:+0x1025" in str(view),view
            # The unrelated counter grows by two on every trip. It must not
            # consume the entire dataflow budget or conceal a base clobber.
            body[0x35:0x3d]=bytes.fromhex("49 83 c1 02 49 39 c9 75 c9")
            body[0x0b]=0x32
            struct.pack_into("<i",body,3,0x56-7)
            struct.pack_into("<ii",body,0x56,0x1d-0x56,0x25-0x56)
            body[:0]=bytes.fromhex("45 31 c9")
            path.write_bytes(program([body])[0])
            view=query("--explain=entry","--native-limit=64")
            assert ("switch (" in str(view))==verified and "1:+0x1028" in str(view),view

    # Standard GCC-style bounded switch, with a table of signed offsets relative to .rdata.
    data = image()
    code = bytes.fromhex("83 f9 01 77 1b 4c 8d 05 f4 0f 00 00 89 c9 49 63 04 88 4c 01 c0 ff e0")
    data[0x200:0x200+len(code)] = code
    data[0x220:0x224] = bytes.fromhex("c3 c3 cc c3")
    struct.pack_into("<ii",data,0x400,0x1021-0x2000,0x1023-0x2000)
    path.write_bytes(data)
    result=query("--explain=entry","--native-limit=64")
    assert "switch (" in str(result) and "1:+0x1023" in str(result) and "unresolved" not in result["scope"]
    assert query("--xref=1023")["lines"]==[{"rva":0x1015,"text":"indirect-jump"}]
    batch=query("--function-asm=entry,entry","--gpu=off")["functions"]
    assert all(any(row["rva"]==0x1021 for row in f["answer"]["lines"]) for f in batch)
    # Table subscripts derived from a wrapped 32-bit range, an exclusive
    # upper bound or an immediately reloaded field. Check the independent
    # index and the default edge in both local and global analysis.
    for guard,adjust,selector in (
        ("83 f9 fe 72","8d 49 02","u32(ecx+2)"),
        ("83 f9 fe 72","8d 49 03",None),
        ("83 f9 fe 72","8d 4a 02",None),
        ("83 f9 fe 72","48 8d 49 02",None),
        ("83 f9 fe 72","89 d1 8d 49 02",None),
        ("83 f9 02 73","89 c9","ecx"),
        ("83 f9 00 73","89 c9",None),
        ("41 83 7a 18 01 77","41 8b 4a 18","mem32[r10+24]"),
        ("41 83 7a 18 01 77","41 8b 4a 1c",None),
        ("41 83 7a 18 01 77","41 8b 4b 18",None),
        ("41 83 7a 18 01 77","41 0f b6 4a 18",None)):
        variant=bytearray(data)
        prefix=bytes.fromhex(guard)
        prefix+=bytes([0x20-len(prefix)-1])+bytes.fromhex(adjust)
        seq=prefix+code[5:8]+struct.pack("<i",0x1000-len(prefix)-7)+code[14:]
        variant[0x200:0x200+len(seq)]=seq
        path.write_bytes(variant)
        view,refs=session("explain entry 64\nxref 1023\n","--gpu=off")
        assert bool(refs["lines"])==bool(selector),(guard,adjust,refs)
        if selector:
            assert selector in str(view) and "1:+0x1023" in str(view) and "default:+0x1020" in str(view),view
        else:
            assert "unresolved indirect jump" in view["scope"],view
    # A prior unsigned test governs a different value. The selector has
    # an independent mask, with no default edge belonging to this switch.
    for branch in (0x72,0x73):
        masked=bytearray(data)
        seq=bytes.fromhex("83 fa 04")+bytes([branch,0x1b])+code[5:12]+bytes.fromhex("83 e1 01")+code[14:]
        masked[0x200:0x200+len(seq)]=seq
        struct.pack_into("<II",masked,0x98+136,0x20a0,12)
        struct.pack_into("<III",masked,0x4a0,0x1000,0x1024,0)
        path.write_bytes(masked)
        view,refs=session("explain entry 64\nxref 1023\n","--gpu=off")
        assert "switch (" in str(view) and "1:+0x1023" in str(view) and "default:" not in str(view),view
        assert [r["rva"] for r in refs["lines"]]==[0x1016],refs
    # GCC can split off just the default as a distinct runtime function.
    # The advertised entry is readable, adjacent functions are unrelated.
    cold=bytearray(data)
    cold[0x204]=0x3b
    cold[0x240:0x246]=bytes.fromhex("b8 ff ff ff ff c3")
    cold[0x250]=0xc3
    struct.pack_into("<II",cold,0x98+136,0x20a0,36)
    struct.pack_into("<9I",cold,0x4a0,0x1000,0x1024,0,0x1040,0x1046,0,0x1050,0x1051,0)
    path.write_bytes(cold)
    for mode in ("explain","decompile"):
        preview,fragment,interior,unrelated,repeat=session(
            f"{mode} entry\n{mode} entry 2 0 1040\n{mode} entry 2 0 1041\n"
            f"{mode} entry 2 0 1050\n{mode} entry 2 0 1040\n")
        assert "default:+0x1040" in str(preview),preview
        assert fragment==repeat and fragment["lines"][0]["rva"]==0x1040 and "separate runtime" in fragment["scope"]
        assert "error" in interior and "error" in unrelated
    # A nonnegative checked register survives sign extension. Extending a
    # different input does not carry that bound to the table subscript.
    for src,valid in ((0xc9,True),(0xca,False)):
        extended=bytearray(data)
        new=code[:12]+bytes([0x48,0x63,src])+code[14:]
        extended[0x200:0x200+len(new)]=new
        path.write_bytes(extended)
        assert bool(query("--xref=1023")["lines"])==valid
    for mutation in ("mutable", "outside", "wrong-selector"):
        damaged = bytearray(data)
        if mutation == "mutable": struct.pack_into("<I",damaged,0x98+240+40+36,0xc0000040)
        if mutation == "outside": struct.pack_into("<i",damaged,0x404,0x400000)
        if mutation == "wrong-selector": damaged[0x20d]=0xd1
        path.write_bytes(damaged)
        answer=query("--explain=entry","--native-limit=64")
        assert "unresolved indirect jump" in answer["scope"] and "switch (" not in str(answer)
        assert query("--bytes=off:400..off:408")["bytes"] == damaged[0x400:0x408].hex(" ")

    # An additional entry jumps past the bound check. The guarded table cannot
    # describe every execution reaching this dispatcher.
    extra = bytearray(data)
    extra[0x200:0x250]=b"\xcc"*0x50
    extra[0x200:0x204]=bytes.fromhex("75 08 eb 01")
    extra[0x205:0x205+len(code)]=code
    struct.pack_into("<i",extra,0x20d,0x2000-0x1011)
    extra[0x225:0x229]=bytes.fromhex("c3 c3 cc c3")
    struct.pack_into("<ii",extra,0x400,0x1026-0x2000,0x1028-0x2000)
    path.write_bytes(extra)
    assert "switch (" not in str(query("--explain=entry","--native-limit=64"))
    ambiguous=query("--xref=1026")
    assert ambiguous["lines"]==[{"rva":0x101a,"text":"indirect-jump"}]
    assert "unresolved jumps=1" in ambiguous["scope"]
    # Change which arm reaches the shared suffix first. The guard becomes
    # visible only after that suffix was decoded from the unchecked arm.
    extra[0x200:0x204]=bytes.fromhex("75 03 eb 06")
    path.write_bytes(extra)
    assert query("--xref=1026")["lines"]==ambiguous["lines"]
    assert "possible targets (" in str(query("--explain=entry","--native-limit=64"))
    recovered=query("--function-asm=entry,entry","--gpu=off")["functions"]
    assert all(any(row["rva"]==0x1026 for row in f["answer"]["lines"]) for f in recovered)

    earlier=bytearray(data)
    earlier[0x200:0x250]=b"\xcc"*0x50
    earlier[0x200:0x203]=bytes.fromhex("74 1e c3")
    earlier[0x204]=earlier[0x206]=earlier[0x240]=0xc3
    earlier[0x220:0x220+len(code)]=code
    struct.pack_into("<i",earlier,0x228,0x2000-0x102c)
    struct.pack_into("<ii",earlier,0x400,0x1004-0x2000,0x1006-0x2000)
    path.write_bytes(earlier)
    assert query("--xref=1004")["lines"]==[{"rva":0x1035,"text":"indirect-jump"}]

    # A compiler can hoist a table address across a call. Argument registers
    # and partial overwrites of a callee-saved register invalidate that proof.
    for flavor in ("preserved","overwritten","volatile"):
        dispatch=bytearray(b"\xcc"*0x90)
        dispatch[:7]=bytes.fromhex("4c 8d 25 79 00 00 00")
        dispatch[7:16]=bytes.fromhex("e8 84 00 00 00 90 90 90 90")
        dispatch[16:32]=bytes.fromhex("89 c1 83 f9 02 77 29 49 63 14 8c 4c 01 e2 ff e2")
        dispatch[0x35]=dispatch[0x38]=dispatch[0x40]=0xc3
        struct.pack_into("<iii",dispatch,0x80,0x35-0x80,0x35-0x80,0x38-0x80)
        if flavor=="overwritten": dispatch[12:15]=bytes.fromhex("45 31 e4")
        if flavor=="volatile": dispatch[2],dispatch[26],dispatch[29]=0x05,0x88,0xc2
        path.write_bytes(program([dispatch,b"\xc3"])[0])
        summary,refs=session("explain entry 128\nxref 1038\n","--gpu=off")
        if flavor=="preserved":
            assert "0..1:+0x1035" in str(summary) and "2:+0x1038" in str(summary)
            assert refs["lines"]==[{"at":"0x101e","rva":0x101e,"text":"indirect-jump"}]
        else:
            assert "unresolved indirect jump" in summary["scope"] and not refs["lines"]

    # A forward tail call from an inferred leaf must not absorb its neighbor.
    first=bytes.fromhex("85 c9 74 05 e9 07 00 00 00 31 c0 c3")
    blob,(_,neighbor)=program([first,bytes.fromhex("b8 4d 00 00 00 c3")])
    rva,size=struct.unpack_from("<II",blob,0x98+136)
    struct.pack_into("<II",blob,0x98+136,rva+12,size-12)
    path.write_bytes(blob)
    one=query("--function-asm=entry")
    assert "jmp +0x1010" in str(one) and all(row["rva"]<neighbor for row in one["lines"])
    assert all(x["answer"]==one for x in query("--function-asm=entry,entry")["functions"])

    # A Win64 leaf without unwind data still has provable instruction boundaries.
    leaf=bytes.fromhex("89 c8 89 05 18 00 00 00 c3")
    blob,(_,neighbor)=program([leaf,b"\xc3"])
    pdata,size=struct.unpack_from("<II",blob,0x98+136)
    struct.pack_into("<II",blob,0x98+136,pdata+12,size-12)
    path.write_bytes(blob)
    for mode in ("explain","decompile","function-asm","calls"):
        assert query("--"+mode+"=1002")==query("--"+mode+"=entry")
        assert "inside a decoded instruction" in run("--"+mode+"=1003").stderr
    for mode in ("explain","decompile","branch","origin","guards"):
        address="1008,eax" if mode=="origin" else "1008"
        middle,=session(f"{mode} {address} 8 0 1003\n")
        assert "inside a decoded instruction" in middle.get("error",""),middle
    good,neighboring=session(f"explain entry 8 0 1002\nexplain entry 8 0 {neighbor:x}\n")
    assert "fragment" in good["scope"] and "selected function range" in neighboring["error"]
    padding,=session("explain entry 8 0 100a\n")
    assert "not reached" in padding["error"]
    batch=query("--function-asm=entry,1002,1003")["functions"]
    assert batch[0]["answer"]==batch[1]["answer"] and "error" in batch[2]["answer"]
    assert query("--asm=1003","--native-limit=1")["lines"][0]["rva"]==0x1003
    # The user can still enter a possible block when an indirect jump hides
    # a path. Absence from a partial traversal is insufficient to reject it.
    blob[0x200:0x202]=bytes.fromhex("ff e0")
    path.write_bytes(blob)
    assert "fragment" in query("--explain=entry","--from=1002")["scope"]

    # Local calls group identical direct targets by site count and never
    # merge independent indirect calls or follow unreachable bytes after RET.
    grouped=image()
    body=bytes.fromhex("e8 1b000000 e8 16000000 ff d0 ff d0 c3 e8 1c000000")
    grouped[0x200:0x200+len(body)]=body
    path.write_bytes(grouped)
    rows=query("--calls=entry")["lines"]
    assert rows==[{"rva":0x1000,"text":"+0x1020 x2"},{"rva":0x100a,"text":"call rax"},
                  {"rva":0x100c,"text":"call rax"}],rows
    assert query("--calls=1030")["lines"]==[]
    page1,page2,raw,callee=session("calls entry 2\nnext\nasm @1 1\nexplain +0x1020\n")
    assert page1["next_skip"]==2 and not page2["limited"] and raw["lines"][0]["rva"]==0x100c
    assert callee["lines"]==query("--explain=1020")["lines"]
    assert query("--calls=entry","--native-skip=2")["lines"]==rows[2:]
    assert query("--calls=entry","--native-skip=4294967295")["lines"]==[]
    with zipfile.ZipFile(archive,"w",zipfile.ZIP_DEFLATED) as z:
        z.writestr("calls.exe",grouped)
    assert query("--zip-member=0","--calls=entry",source=archive)["lines"]==rows

    # Without unwind or export records, only the selected row tells us which
    # walk reached this call. A different walk can reach the very same site.
    data=image()
    data[0x200:0x300]=b"\xcc"*256
    data[0x200]=data[0x242]=data[0x2a0]=data[0x2b0]=0xc3
    data[0x220:0x235]=bytes.fromhex("85 d2 7e 1e 89 d1 e8 75 00 00 00 85 c0 74 13 e8 7c 00 00 00 c3")
    data[0x260:0x26c]=bytes.fromhex("89 d0 85 c0 74 05 e8 35 00 00 00 c3")
    path.write_bytes(data)
    for mode in ("--session","--session-compact"):
        pages=run(mode,commands="calls 0x1020 1\nguards @1\ncalls 0x1020 1\nnext\nasm @1 1\nguards @1\n"
                  "calls 0x1020 2\nguards @2 4 0 0x102b\ncalls 0x1020 1\norigin @1,ecx\n")
        _,first,_,_,_,second,_,explicit,_,origin=map(json.loads,pages.stdout.splitlines())
        assert [r["rva"] for r in first["lines"]]==[0x1022]
        assert {r["rva"] for r in second["lines"]}=={0x1022,0x102d}
        assert [r["rva"] for r in explicit["lines"]]==[0x102d]
        assert "starting instruction boundary unverified" in first["scope"] and "Win64 arg" not in str(origin)
        assert origin["lines"][0]["rva"]==0x1024
        mixed=run(mode,commands="calls 0x1060\nguards @1\nbranch @1\norigin @2,eax\n"
                  "calls 0x1024 1\nguards @1\ncalls 0x1020 1\nexplain @1 4\nfunction-asm 0x1020 4\nguards @4\nguards 0x1026\n")
        _,other,branch,source,_,short,_,body,_,again,raw=map(json.loads,mixed.stdout.splitlines())
        assert [r["rva"] for r in other["lines"]]==[0x1064]
        assert [r["rva"] for r in branch["lines"]]==[0x1064,0x1062] and source["lines"][0]["rva"]==0x1060
        assert body["lines"][0]["rva"]==0x1020 and first["lines"]==again["lines"]
        assert not short["lines"] and not raw["lines"]
        pages=run(mode,commands="calls 0x1020 2\nfunction-asm @1,@2 1\nnext\n")
        _,batch,more=map(json.loads,pages.stdout.splitlines())
        assert [fn["answer"]["lines"][0]["rva"] for fn in batch["functions"]]==[0x1026,0x102f]
        assert [fn["answer"]["lines"][0]["rva"] for fn in more["functions"]]==[0x102b,0x1034]

    # The loader may replace both CFG slots even in a read-only PE section.
    # An unrelated pointer beside them retains its independently known target.
    guarded=image()
    struct.pack_into("<II",guarded,0x98+112+8*10,0x2000,148)
    struct.pack_into("<I",guarded,0x400,148)
    base=0x140000000
    struct.pack_into("<QQ",guarded,0x400+112,base+0x20a0,base+0x20b0)
    for off in (0x4a0,0x4b0,0x4c0):
        struct.pack_into("<Q",guarded,off,base+(0x1040 if off==0x4c0 else 0x1020))
    for i,slot in enumerate((0x20a0,0x20b0,0x20c0)):
        off=0x200+6*i
        guarded[off:off+6]=b"\xff\x15"+struct.pack("<i",slot-(0x1006+6*i))
    guarded[0x212:0x21c]=bytes.fromhex("48 8b 05 97 10 00 00 ff d0 c3")
    path.write_bytes(guarded)
    calls,asm,body,placeholder,ordinary,slot=session(
        "calls entry\nfunction-asm entry\nexplain entry\nxref 1020\nxref 1040\nxref 20b0\n")
    for view in (calls,asm,body):
        text="\n".join(row["text"] for row in view["lines"])
        assert "CFG check" in text and "CFG dispatch via rax" in text and "-> +0x1020" not in text,text
        assert "-> +0x1040" in text,text
    assert not placeholder["lines"] and any(row["rva"]==0x100c for row in ordinary["lines"])
    assert {row["rva"] for row in slot["lines"]}=={0x1006,0x1012}

    # An exported .bss counter has an RVA but no file offset. Both address
    # spellings find the reader, while the raw byte view reports the distinction.
    bss=image()
    struct.pack_into("<H",bss,0x86,3)
    struct.pack_into("<I",bss,0x98+56,0x4000)
    sh=0x98+240+80
    bss[sh:sh+4]=b".bss"
    struct.pack_into("<II",bss,sh+8,4,0x3000)
    struct.pack_into("<I",bss,sh+36,0xc0000080)
    struct.pack_into("<II",bss,0x98+112,0x2020,0x40)
    struct.pack_into("<IIIIII",bss,0x430,1,1,1,0x2060,0x2064,0x2068)
    struct.pack_into("<IIH",bss,0x460,0x3000,0x2070,0)
    bss[0x470:0x476]=b"count\0"
    bss[0x200:0x207]=bytes.fromhex("8b 05 fa 1f 00 00 c3")
    path.write_bytes(bss)
    named=query("--xref=export:count")
    assert named==query("--xref=3000") and named["lines"]==[{"rva":0x1000,"text":"memory"}]
    assert run("--bytes=export:count").returncode

    # No DLL entry and no unwind row. A conditional in an exported leaf can
    # still be reached from its export; a nearby unrelated instruction cannot.
    struct.pack_into("<I",bss,0x98+16,0)
    struct.pack_into("<I",bss,0x460,0x1020)
    bss[0x220:0x22a]=bytes.fromhex("89 c8 85 c9 74 03 83 c0 09 c3")
    bss[0x230:0x232]=bytes.fromhex("75 fe")
    path.write_bytes(bss)
    condition,origin,guards,unreachable=session("branch 1024\norigin 1024,eax\nguards 1026\norigin 1030,eax\n")
    assert [l["rva"] for l in condition["lines"]]==[0x1024,0x1022]
    assert [l["rva"] for l in origin["lines"]]==[0x1020] and "arg1" in origin["lines"][0]["text"]
    assert [l["rva"] for l in guards["lines"]]==[0x1024]
    assert not unreachable["lines"] and "not reached" in unreachable["scope"]
    for explicit in (""," 8 0 1020"):
        raw_branch,=session("branch 1030"+explicit+"\n")
        assert [l["rva"] for l in raw_branch["lines"]]==[0x1030] and "not reached" in raw_branch["scope"]

    # A stripped PE entry still branches around the second price. Numeric,
    # paged and explicitly anchored queries must all see both definitions.
    data,_=program([bytes.fromhex("b8 07 00 00 00 85 c9 74 05 b8 0b 00 00 00 c3")])
    struct.pack_into("<II",data,0x98+112+3*8,0,0)
    path.write_bytes(data)
    prices,page,tail,anchored,interior=session("origin 100e,eax\norigin 100e,eax 1\nnext\n"
                                               "origin 100e,eax 12 0 entry\norigin 100b,eax\n")
    assert prices==anchored and [r["rva"] for r in prices["lines"]]==[0x1000,0x1009],prices
    assert page["lines"]+tail["lines"]==prices["lines"] and page["limited"] and not tail["limited"]
    assert "inside" in str(interior.get("error")),interior

    # Named calls can be followed in the same session. Ambiguous aliases
    # and forwarders keep their numeric destinations.
    linked=bytearray(bss)
    linked[0x200:0x206]=bytes.fromhex("e8 1b 00 00 00 c3")
    for spelling,label in ((b"count","count"),(b"face","export:face")):
        linked[0x470:0x476]=spelling.ljust(6,b"\0")
        path.write_bytes(linked)
        view,raw,target,source=session(f"explain 0x1000\nfunction-asm 0x1000\nasm {label} 1\norigin 0x1005,eax 8 0 0x1000\n")
        assert "call "+label in str(view["lines"]) and "call +0x1020" in str(raw["lines"])
        assert target["lines"][0]["rva"]==0x1020 and "call "+label+" (Win64 return register)" in str(source)
    aliases=bytearray(linked)
    struct.pack_into("<IIIIII",aliases,0x430,1,1,2,0x2060,0x2080,0x2090)
    struct.pack_into("<II",aliases,0x480,0x2070,0x2078)
    aliases[0x478:0x47e]=b"other\0"
    path.write_bytes(aliases)
    assert "call +0x1020" in str(query("--explain=1000")["lines"])
    struct.pack_into("<I",linked,0x460,0x2030)
    path.write_bytes(linked)
    assert "call +0x1020" in str(query("--explain=1000")["lines"])

    # The upper dividend can be independent of the lower one. Identical
    # instructions also produce distinct quotient and remainder registers.
    math, starts = program([bytes.fromhex(x) for x in (
        "48 89 c8 4c 89 c2 49 f7 f1 c3", "89 c8 99 f7 7c 24 28 c3",
        "89 c8 48 f7 22 c3", "88 c8 66 98 f6 fa c3", "88 c8 88 d4 41 f6 f0 c3")])
    path.write_bytes(math)
    for reg, role in (("rax", "quotient"), ("rdx", "remainder")):
        quotient = query(f"--origin={starts[0]+9:x},{reg}")
        text = "\n".join(row["text"] for row in quotient["lines"])
        assert role in text and all(f"Win64 arg{n}" in text for n in (1, 3, 4))
    stack, pointer, high, pair, partial = session(
        f"origin {starts[1]+7:x},eax\norigin {starts[2]+5:x},rdx\n"
        f"origin {starts[3]+6:x},ah\norigin {starts[3]+6:x},ax\norigin {starts[3]+6:x},rax\n")
    assert all(s in str(stack["lines"]) for s in ("arg5 slot", "cdq", "arg1"))
    assert all(s in str(pointer["lines"]) for s in ("high product", "rhs base", "arg2"))
    assert "remainder" in high["lines"][0]["text"] and "cbw" in str(high["lines"])
    assert "AL=quotient" in pair["lines"][0]["text"] and "unresolved" in partial["scope"]
    split = query(f"--origin={starts[4]+7:x},ah")
    assert all(word in str(split["lines"]) for word in ("remainder", "low byte", "high byte", "arg1", "arg2", "arg3"))
    assert "unresolved" not in split["scope"]
    for index, fragments in enumerate((
        ("(rax, rdx) = udivrem(rdx:rax, r9)",),
        ("edx = i32(eax) >> 31", "(eax, edx) = sdivrem(edx:eax, mem32[rsp+40])"),
        ("rdx:rax = umulwide(rax, mem64[rdx])",),
        ("ax = i8(al)", "(al, ah) = sdivrem(ax, dl)"),
    )):
        body = query(f"--decompile={starts[index]:x}")
        assert all(word in str(body["lines"]) for word in fragments), body
    path.write_bytes(program([bytes.fromhex("c4 e2 fb f6 c1 c3")])[0])
    mulx, source = session("decompile entry\norigin 1005,rax\n")
    assert "rax = umulhi(rdx, rcx)" in str(mulx["lines"]) and "(high product)" in source["lines"][0]["text"]
    path.write_bytes(program([bytes.fromhex("48 f7 e2 70 03 74 01 c3 c3")])[0])
    overflow, zero = session("branch 1003\nbranch 1005\n")
    assert overflow["lines"][1]["rva"] == 0x1000 and "unsigned product overflows" in overflow["lines"][1]["text"]
    assert "unresolved" in zero["scope"] and all(row["rva"] != 0x1000 for row in zero["lines"])
    assert "asm { mul rdx }" in str(query("--decompile=entry")["lines"])

    # A full byte rotate preserves AL and ZF while replacing CF. Through
    # carry, nine bits form a whole cycle and both old flags survive.
    for operation, sources in (("c0 c0 08", {0x1002,0x1004}), ("c0 d0 09", {0x1002}),
                               ("0f a4 d0 20", {0x1002}), ("48 0f ac d0 01", {0x1004})):
        prefix=bytes.fromhex("89 c8 39 d1 "+operation)
        path.write_bytes(program([prefix+bytes.fromhex("76 01 c3 c3")])[0])
        branch=query(f"--branch={0x1000+len(prefix):x}")
        assert {row["rva"] for row in branch["lines"][1:]}==sources and "unresolved" not in branch["scope"],branch
    for operation, expects in (("f9 d0 d0", ("carry: stc","arg1")),
                               ("48 0f ac d0 01", ("shifted in", "arg1", "arg2"))):
        prefix=bytes.fromhex("48 89 c8 "+operation)
        path.write_bytes(program([prefix+b"\xc3"])[0])
        source=query(f"--origin={0x1000+len(prefix):x},"+("al" if operation.startswith("f9") else "rax"))
        assert all(word in str(source["lines"]) for word in expects) and "unresolved" not in source["scope"],source
    path.write_bytes(program([bytes.fromhex("66 0f a4 d0 11 72 01 c3 c3")])[0])
    indef, flag=session("origin 1005,ax\nbranch 1005\n")
    assert "undefined shift result" in indef["scope"] and "unresolved" in flag["scope"] and len(flag["lines"])==1
    path.write_bytes(program([bytes.fromhex("48 89 c8 44 89 c1 0f a5 d0 c3")])[0])
    assert "upper 32 bits zeroed" in str(query("--origin=1009,rax")["lines"])

    # A repeated zero-extension is the same checked value. Hundreds of cases
    # and a spill between ADD and JMP must survive both assembly pages.
    count, cases, table, helper = 381, 0x100, 0x14000, 0x12000
    switch = bytearray(b"\xcc"*(table+4*count))
    prefix = bytearray.fromhex("0f b7 c8 81 f9 7c 01 00 00 0f 87 00 00 00 00 "
                               "49 89 d4 0f b7 c8 48 8d 15 00 00 00 00 "
                               "48 63 0c 8a 48 01 d1 4c 89 64 24 40 ff e1")
    struct.pack_into("<i",prefix,11,0x80-15)
    struct.pack_into("<i",prefix,24,table-28)
    switch[:len(prefix)]=prefix
    switch[0x80]=switch[helper]=0xc3
    for i in range(count):
        case=cases+18*i
        switch[case:case+18]=b"\x90"*12+b"\xe8"+struct.pack("<i",helper-(case+17))+b"\xc3"
        struct.pack_into("<i",switch,table+4*i,case-table)
    blob,_=program([switch])
    path.write_bytes(blob)
    a,b,refs=session("function-asm entry 4096\nfunction-asm entry 4096 4096\nxref 13000 4096\n","--gpu=off")
    heads={row["rva"] for page in (a,b) for row in page["lines"]}
    assert a["limited"] and not b["limited"] and "partial" not in a["scope"]
    assert all(0x1000+cases+18*i in heads for i in range(count))
    assert {r["rva"] for r in refs["lines"] if r["text"]=="call"}=={0x1000+cases+18*i+12 for i in range(count)}
    overview,following=session("explain entry\nnext\n","--gpu=off")
    n=overview["outline_rows"]
    assert 3<=n<12 and overview["lines"][0]["text"].startswith("switch "),overview
    consumed=overview["next_skip"]
    assert 0<consumed<=12-n and "outline_rows" not in following,following
    first=query("--explain=entry",f"--native-limit={consumed}","--gpu=off")
    assert first["lines"]==overview["lines"][n:]
    assert following==query("--explain=entry",f"--native-skip={consumed}","--gpu=off")
    for i in (0,37,count//2,count-1):
        dest=0x1000+cases+18*i
        _,part=session(f"explain entry\nexplain @1[{i}]\n","--gpu=off")
        explicit=query("--explain=entry",f"--from={dest:x}","--gpu=off")
        assert part==explicit and part["lines"][0]["rva"]==dest,(i,part)
        assert query(f"--explain={0x1000+len(prefix)-2:x}[{i}]","--gpu=off")==part
    _,via_row=session("explain entry\ndecompile @2\n","--gpu=off")
    assert via_row==query("--decompile=entry",f"--from={overview['lines'][1]['rva']:x}","--gpu=off")
    for selection in (f"@1[{count}]","@1[-1]","@1[1x]","@1[]"):
        _,bad=session(f"explain entry\nexplain {selection}\n","--gpu=off")
        assert "error" in bad,bad
    alias=bytearray(switch)
    for i in (0,count//2,count-1): struct.pack_into("<i",alias,table+4*i,0x80-table)
    path.write_bytes(program([alias])[0])
    shared=query("--explain=entry","--gpu=off")
    names=next(x["text"] for x in shared["lines"][:shared["outline_rows"]] if x["rva"]==0x1080)
    assert all(word in names for word in ("case 0","case 190","case 380","default")),names
    # A tiny dispatch has enough code for three real outcomes. None of the
    # first, middle and final selectors names the exceptional outcome.
    table_offset=0x100
    small=bytearray(table_offset+4*count)
    small[:len(prefix)]=prefix
    struct.pack_into("<i",small,24,table_offset-28)
    small[0x80]=0xc3
    for n,offset in enumerate((0x84,0x88,0x8c)):
        small[offset:offset+3]=bytes((0xb0,n,0xc3))
    for i in range(count):
        offset=0x8c if i==37 else 0x84+4*(i%2)
        struct.pack_into("<i",small,table_offset+4*i,offset-table_offset)
    path.write_bytes(program([small])[0])
    overview,rare=session("explain entry\nexplain @1[37]\n")
    n=overview["outline_rows"]
    assert "(3 targets)" in overview["lines"][0]["text"] and 0x108c in {x["rva"] for x in overview["lines"][1:n]}
    assert rare["lines"][0]["rva"]==0x108c
    assert query("--xref=108c")["lines"]==[{"rva":0x1000+len(prefix)-2,"text":"indirect-jump"}]
    _,after_outline=session("explain entry\nnext\n")
    assert after_outline==query("--explain=entry",f"--native-skip={overview['next_skip']}")
    # The compact mapping merges repeated targets across four groups
    # of eight runs. Slot 37 is still visible in the next group.
    evens="["+",".join(str(i) for i in range(0,32,2))+"]:+0x1084"
    assert evens not in str(overview["lines"])
    assert evens in str(after_outline["lines"]) and "37:+0x108c" in str(after_outline["lines"])
    full=query("--decompile=entry","--native-limit=4096")["lines"]
    page=query("--decompile=entry","--native-skip=7","--native-limit=12")
    def logical_rows(lines):
        return [text for line in lines for text in line["text"].splitlines()]
    assert logical_rows(page["lines"])==logical_rows(full)[7:19] and "outline_rows" not in page
    for i in range(count): struct.pack_into("<i",small,table_offset+4*i,0x80-table_offset)
    path.write_bytes(program([small])[0])
    assert "outline_rows" not in query("--explain=entry")
    # Recompute the index from a different register. Its bound is unknown.
    switch[20]=0xca
    path.write_bytes(program([switch])[0])
    assert not query("--xref=13000")["lines"]
    # A compiler rounds a guarded byte count up to whole records before
    # indexing an RVA table. The ninth executable entry is an intentional
    # decoy at 224 bytes and a real destination at 225 bytes.
    for maximum,narrow,expected in ((224,False,8),(225,False,9),(225,True,0)):
        body=bytearray.fromhex("4c 8d 15")+struct.pack("<i",-0x1007)
        body+=bytes.fromhex("41 81 f8" if narrow else "49 81 f8")+struct.pack("<I",maximum)
        body+=bytes.fromhex("77 00 4d 8d 48 1f 49 83 e1 e0 4d 8b d9 49 c1 eb 05 "
                            "47 8b 9c 9a 00 11 00 00 4d 03 da")
        jump=0x1000+len(body)
        body+=bytes.fromhex("41 ff e3")
        body[15]=len(body)-16
        body+=b"\xc3"
        arms=[]
        for i in range(9):
            arms.append(0x1000+len(body))
            body+=b"\xb8"+struct.pack("<I",i)+b"\xc3"
        body+=bytes(0x100-len(body))+struct.pack("<9I",*arms)
        path.write_bytes(program([body])[0])
        asm=query("--function-asm=entry","--native-limit=100")
        sites={line["rva"] for line in asm["lines"]}
        assert [a for a in arms if a in sites]==arms[:expected],asm
        for i in (7,8):
            refs=query(f"--xref={arms[i]:x}")
            assert any(row["rva"]==jump for row in refs["lines"])==(i<expected),(maximum,i,refs)
    # A prior partial reason must not conceal the large assembly coverage cap.
    path.write_bytes(program([b"\xcd\x80"+b"\x90"*(1<<20)+b"\xc3"])[0])
    capped=query("--function-asm=entry","--native-limit=1","--gpu=off")
    assert "interrupt transfer" in capped["scope"] and "instruction budget" in capped["scope"]

    # The other successor can enter the same diagnostic on a later test/visit.
    loop,_=program([bytes.fromhex("85 c0 74 06 85 c9 75 02 eb f6 31 c0 c3")])
    path.write_bytes(loop)
    guards=query("--guards=100a","--gpu=off")["lines"]
    assert [g["rva"] for g in guards]==[0x1002,0x1006]
    assert all(g["text"].startswith("direct taken:") and "test " in g["text"] for g in guards)

    # Filtering one record can postpone a call until a later record. The sign
    # branch has another quantity test between it and the requested operation.
    record = bytearray.fromhex("85 c9 74 11 85 d2 79 09 83 f8 02 72 04 ff 43 10 90 ff c9 75 ef c3")
    path.write_bytes(program([record])[0])
    rows = {line["rva"]: line["text"] for line in query("--guards=100d", "--gpu=off")["lines"]}
    assert rows[0x1006].startswith("before retest fall-through:") and "test edx, edx" in rows[0x1006], rows
    assert rows[0x100b].startswith("direct fall-through:"), rows
    record[0x13:0x15] = b"\x90\x90"
    path.write_bytes(program([record])[0])
    rows = {line["rva"]: line["text"] for line in query("--guards=100d", "--gpu=off")["lines"]}
    assert rows[0x1006].startswith("fall-through:") and "retest" not in str(rows), rows

    # Registerless memory updates and signed integer-to-float conversions
    # can use identical mnemonics and addressing with different field widths.
    widths = bytes.fromhex("fe 01 66 ff 01 ff 01 48 ff 01 f2 0f 2a 01 f2 48 0f 2a 01 "
                           "f3 0f 2a 01 c4 e1 fb 2a 01 d9 01 dd 01 c3")
    path.write_bytes(program([widths])[0])
    listing = query("--function-asm=entry", "--native-limit=32")["lines"][:-1]
    expected = ["byte", "word", "dword", "qword", "dword", "qword", "dword", "qword", "dword", "qword"]
    assert len(listing) == len(expected) and all(width + " ptr [" in row["text"] for width, row in zip(expected, listing)), listing

    # A trusted CRT import terminates through a local wrapper and a PE thunk.
    data=image()
    data[0x200:0x20b]=bytes.fromhex("e8 1b 00 00 00 b8 07 00 00 00 c3")
    data[0x220:0x22c]=bytes.fromhex("b9 02 00 00 00 e8 16 00 00 00 90 c3")
    data[0x240:0x246]=b"\xff\x25"+struct.pack("<i",0x2080-0x1046)
    struct.pack_into("<II",data,0x98+120,0x2020,40)
    struct.pack_into("<IIIII",data,0x420,0x2070,0,0,0x2050,0x2080)
    data[0x450:0x45d]=b"ucrtbase.dll\0"
    struct.pack_into("<Q",data,0x470,0x2090)
    struct.pack_into("<Q",data,0x480,0x2090)
    data[0x492:0x497]=b"exit\0"
    path.write_bytes(data)
    single=query("--function-asm=entry")
    assert single["lines"]==[{"rva":0x1000,"text":"call +0x1020 ; noreturn"}],single
    assert all(x["answer"]==single for x in query("--function-asm=entry,entry")["functions"])
    assert query("--calls=1020")["lines"]==[{"rva":0x1025,"text":"+0x1040 -> ucrtbase.dll!exit ; noreturn"}]
    assert query("--calls=entry")["lines"]==[{"rva":0x1000,"text":"+0x1020 ; noreturn"}]
    assert len(query("--linear-asm=1000..100b")["lines"])==3
    # An import through a direct tail jump retains both the thunk and name.
    # Tail jumps do not enter the reachable-call list.
    data[0x260:0x265]=b"\xe9"+struct.pack("<i",0x1040-0x1065)
    path.write_bytes(data)
    for addr in ("1020","1060"):
        for mode in ("asm","function-asm","explain","decompile"):
            view=query(f"--{mode}={addr}")
            assert "ucrtbase.dll!exit" in str(view) and "1040" in str(view),view
    assert not query("--calls=1060")["lines"]
    batch=query("--function-asm=1020,1060")["functions"]
    assert all(item["answer"]==query("--function-asm="+item["address"]) for item in batch)
    # A throw terminates a normal path, not necessarily the function that
    # calls the throwing helper. Keep exact module and symbol qualification.
    for dll, name, stops in (("libstdc++-6.dll","__cxa_throw",True),
                             ("LIBSTDC++-6.DLL","__cxa_rethrow",True),
                             ("libstdc++-6.dll","_ZSt20__throw_length_errorPKc",True),
                             ("libstdc++-6.dll","_ZSt24__throw_out_of_range_fmtPKcz",True),
                             ("libstdc++-6.dll","_ZSt19__throw_ios_failurePKci",True),
                             ("another.dll","_ZSt20__throw_length_errorPKc",False),
                             ("libstdc++-6.dll","_ZSt20__throw_length_errorPKci",False),
                             ("libgcc_s_seh-1.dll","_Unwind_Resume",True),
                             ("vcruntime140.dll","_CxxThrowException",True),
                             ("libgcc_s_seh-1.dll","_Unwind_Resume_or_Rethrow",False),
                             ("another.dll","__cxa_throw",False)):
        throw=bytearray(data)
        for off,label in ((0x450,dll),(0x492,name)):
            throw[off:off+len(label)+1]=label.encode()+b"\0"
        # This call through the import thunk precedes a separate cleanup.
        throw[0x22a:0x230]=bytes.fromhex("e8 51 00 00 00 c3")
        throw[0x280]=0xc3
        # And a direct call through the IAT.
        throw[0x260:0x268]=bytes.fromhex("ff 15 1a 10 00 00 90 c3")
        path.write_bytes(throw)
        assert len(query("--function-asm=entry")["lines"])==3
        assert (len(query("--calls=1020")["lines"])==1)==stops
        direct_exit=query("--function-asm=1060")["lines"]
        assert (len(direct_exit)==1)==stops
        assert ("noreturn" in direct_exit[0]["text"])==stops, (dll, name, direct_exit)
        assert (not query("--xref=1080")["lines"])==stops
    # Qualified ordinary and delay imports, including C++ runtime and ordinal
    # names. One unprintable module must not hide another valid descriptor.
    for delayed,opaque in ((False,False),(True,False),(False,True)):
        imports=image()
        struct.pack_into("<I",imports,0x98+240+40+8,0x200)
        struct.pack_into("<II",imports,0x98+120,0x2020,40 if delayed else 60)
        struct.pack_into("<5I",imports,0x420,0x2080,0,0,0x2120,0x20c0)
        if delayed:
            struct.pack_into("<II",imports,0x98+112+13*8,0x21a0,64)
            struct.pack_into("<8I",imports,0x5a0,1,0x2140,0,0x20e0,0x2098,0,0,0)
        else:
            struct.pack_into("<5I",imports,0x434,0x2098,0,0,0x2140,0x20e0)
        for off in (0x480,0x4c0): struct.pack_into("<QQ",imports,off,0x2160,(1<<63)|73)
        for off in (0x498,0x4e0): struct.pack_into("<Q",imports,off,0x2180)
        dll=b"odd name.dll\0" if opaque else b"libstdc++-6.dll\0"
        for off,token in ((0x520,dll),(0x540,b"KERNEL32.dll\0"),(0x562,b"__gxx_personality_seh0\0"),(0x582,b"GetLastError\0")):
            imports[off:off+len(token)]=token
        for i,slot in enumerate((0x20c0,0x20c8,0x20e0)):
            struct.pack_into("<BBi",imports,0x200+6*i,0xff,0x15,slot-0x1000-6*i-6)
        imports[0x212]=0xc3
        path.write_bytes(imports)
        result=session("xref iat[kernel32.DLL!GetLastError]\n")
        assert [row["rva"] for row in result[0]["lines"]]==[0x100c],result
        if not opaque:
            named,ordinal=session("xref libstdc++-6.dll!__gxx_personality_seh0\nxref iat[libstdc++-6.dll!#73]\n")
            assert named["lines"][0]["rva"]==0x1000 and ordinal["lines"][0]["rva"]==0x1006
        if not delayed and not opaque:
            # Two slots name the same import. Keep both slot addresses and
            # every call site, restoring the label on each compact page.
            for off in (0x488,0x4c8): struct.pack_into("<Q",imports,off,0x2160)
            for i,slot in enumerate((0x20c0,0x20c0,0x20c8)*2):
                struct.pack_into("<BBi",imports,0x200+6*i,0xff,0x15,slot-0x1000-6*i-6)
            imports[0x224]=0xc3
            path.write_bytes(imports)
            commands="calls entry 3\nnext\nasm @2 1\n"
            compact=list(map(json.loads,run("--session-compact",commands=commands).stdout.splitlines()))
            full=session(commands)
            for page,original in zip(compact[:2],full[:2],strict=True):
                a,b,c=page["lines"]
                assert [x["rva"] for x in page["lines"]]==[x["rva"] for x in original["lines"]]
                assert a["text"]==original["lines"][1]["text"] and "!" in a["text"]
                assert b["text"]==a["text"].split(" ; ")[0]
                assert c["text"]!=a["text"] and "!" in c["text"]
            assert compact[2]==full[2] and compact[2]["lines"][0]["rva"]==0x1018
    path.write_bytes(data)
    dead=bytearray(data)
    dead[0x205:0x20a]=bytes.fromhex("e8 56 00 00 00")
    dead[0x260]=0xc3
    path.write_bytes(dead)
    assert not query("--xref=1060")["lines"]
    for change in ("foreign import","returning branch"):
        variant=bytearray(data)
        if change=="foreign import": variant[0x450]=ord("x")
        else: variant[0x220:0x225]=bytes.fromhex("74 09 90 90 90")
        path.write_bytes(variant)
        assert {"rva":0x100a,"text":"ret"} in query("--function-asm=entry")["lines"]

    branching=bytearray(data)
    branching[0x205:0x20a]=bytes.fromhex("e8 66 00 00 00")
    branching[0x220:0x230]=bytes.fromhex("85 c9 74 05 e8 17 00 00 00 e8 32 00 00 00 eb f4")
    branching[0x260]=branching[0x270]=0xc3
    struct.pack_into("<II",branching,0x98+136,0x20a0,24)
    struct.pack_into("<IIIIII",branching,0x4a0,0x1000,0x100b,0,0x1020,0x1030,0)
    # A SIMD instruction may precede either the known exit or a real return.
    for arm,falls_through in ((b"",False),(bytes.fromhex("f3 0f 10 45 08"),False),
                              (bytes.fromhex("66 0f 6f c0 c3"),True),(b"\xc3",True),
                              (bytes.fromhex("ff e0"),True),(bytes.fromhex("0f 0b"),True)):
        sample=bytearray(branching)
        sample[0x229:0x229+len(arm)]=arm
        path.write_bytes(sample)
        body=query("--function-asm=entry")
        callers=query("--xref=1070")
        assert ({"rva":0x100a,"text":"ret"} in body["lines"])==falls_through, body
        assert ("noreturn" in body["lines"][0]["text"])!=falls_through, body
        assert ([r["rva"] for r in callers["lines"]]==[0x1005])==falls_through

    # One arm is a separate cold extent. A direct call through a thunk
    # and an indirect call through the exit slot are equivalent. Neither
    # a partial extent nor an ordinary returning arm can remove the caller.
    split=bytearray(branching)
    split[0x220:0x22a]=bytes.fromhex("85 c9 75 3c e8 17 00 00 00 90")
    split[0x260:0x266]=bytes.fromhex("e8 db ff ff ff 90")
    struct.pack_into("<II",split,0x98+136,0x20a0,36)
    struct.pack_into("<6I",split,0x4ac,0x1020,0x102a,0,0x1060,0x1066,0)
    for pos,edit,stops in ((0,b"",True),(0x260,b"\xff\x15"+struct.pack("<i",0x2080-0x1066),True),
                           (0x4b8,b"\x5f",False),(0x4bc,b"\x64",False),(0x265,b"\xc3",False),
                           (0x261,b"\x0b\0\0\0",False),(0x224,b"\xc3",False),(0x450,b"x",False)):
        sample=bytearray(split)
        sample[pos:pos+len(edit)]=edit
        path.write_bytes(sample)
        expected=[0x1000] if stops else [0x1000,0x1005]
        assert [r["rva"] for r in query("--calls=entry")["lines"]]==expected,pos
        assert [r["rva"] for r in query("--function-asm=entry")["lines"]]==expected+([] if stops else [0x100a]),pos
        # The returning cold arm itself also calls 1070 in this variant.
        refs=query("--xref=1070")["lines"]
        assert [r["rva"] for r in refs]==expected[1:]+([0x1060] if pos==0x261 else []),(pos,refs)

    # Two helpers can call each other on their final path. The other
    # branch calls exit. All branches, ranges and frames must agree.
    paired=bytearray(branching)
    paired[0x220:0x233]=bytes.fromhex("48 83 ec 28 85 c9 74 05 e8 13 00 00 00 e8 2e 00 00 00 90")
    paired[0x260:0x26a]=bytes.fromhex("48 83 ec 28 e8 b7 ff ff ff 90")
    struct.pack_into("<II",paired,0x98+136,0x20a0,36)
    struct.pack_into("<6I",paired,0x4ac,0x1020,0x1033,0x20d0,0x1060,0x106a,0x20e0)
    paired[0x4d0:0x4d8]=paired[0x4e0:0x4e8]=bytes.fromhex("01 04 01 00 04 42 00 00")
    for pos,edit in ((0,b""), (0x269,b"\xc3"), (0x267,b"\0"), (0x227,b"\x0a"),
                     (0x4e0,b"\x09"), (0x4e5,b"\x32"), (0x4c0,b"\0"*4),
                     (0x228,b"\x90"*5), (0x22e,b"\x32")):
        sample=bytearray(paired)
        sample[pos:pos+len(edit)]=edit
        path.write_bytes(sample)
        body=query("--function-asm=entry")
        assert ({"rva":0x100a,"text":"ret"} in body["lines"])==bool(edit), (pos,body)
        assert ("noreturn" in body["lines"][0]["text"])!=bool(edit), (pos,body)
        callers=query("--xref=1070")
        assert bool(callers["lines"])==bool(edit), (pos,callers)

    body=bytes.fromhex("85 c9 74 05 ba 07 00 00 00 89 d0 c3")
    joined,_=program([body])
    path.write_bytes(joined)
    origin=query("--origin=1009,edx","--gpu=off")
    assert "join" in origin["scope"] and [r["rva"] for r in origin["lines"]]==[0x1000,0x1004],origin
    assert "arg2" in origin["lines"][0]["text"] and "0x07" in origin["lines"][1]["text"]
    for cmd,where in (("origin","1009,edx"),("branch","1002")):
        full,first,second,past=session(f"{cmd} {where}\n{cmd} {where} 1\n{cmd} {where} 1 1\n{cmd} {where} 1 2\n")
        assert full["lines"]==first["lines"]+second["lines"] and first["next_skip"]==1 and not second["limited"]
        assert not past["lines"]
        assert query(f"--{cmd}={where}","--native-limit=1","--native-skip=1")["lines"]==second["lines"]

    # A local read-only leaf preserves this otherwise volatile pointer. The
    # two real edges contribute the first value and the value on a later lap.
    scan=bytes.fromhex("85 d2 74 0d e8 17 00 00 00 48 83 c1 10 ff ca 75 f3 c3")
    for callee,proves_step in (("8b 41 08 c3",True),("b5 00 c3",False),
                               ("48 89 0c 24 c3",False),("ff e1",False)):
        path.write_bytes(program([scan,bytes.fromhex(callee)])[0])
        origin=query("--origin=1004,rcx")
        assert ("each iteration: rcx += 16" in str(origin))==proves_step,origin
        if proves_step:
            assert [l["rva"] for l in origin["lines"]]==[0x1000,0x1009] and "arg1" in str(origin)
        assert query("--origin=1004,rcx","--gpu=off")==origin

    # One loop edge is the invocation itself. A second way to reach the
    # latch can skip the update, so the constant step no longer holds.
    path.write_bytes(program([bytes.fromhex("48 83 e9 08 75 fa c3")])[0])
    assert "each iteration: rcx -= 8" in str(query("--origin=1000,rcx"))
    path.write_bytes(program([bytes.fromhex("85 d2 74 04 48 83 c1 08 85 c0 75 f4 c3")])[0])
    assert "each iteration:" not in str(query("--origin=1000,rcx"))

    # All paths cross the same earlier write; deduplicate the evidence.
    path.write_bytes(program([bytes.fromhex("ba 05 00 00 00 85 c9 74 01 90 89 d0 c3")])[0])
    assert [l["rva"] for l in query("--origin=100a,edx")["lines"]]==[0x1000]

    # Conditional moves select between the new source and the old destination.
    path.write_bytes(program([bytes.fromhex("ba 0b 00 00 00 b8 16 00 00 00 85 c9 0f 44 d0 89 d0 c3")])[0])
    origin=query("--origin=100f,edx")
    assert [l["rva"] for l in origin["lines"]]==[0x100c,0x100a,0x1005,0x1000],origin
    assert origin["lines"][2]["text"].startswith("if true: mov eax, 0x16")
    assert origin["lines"][3]["text"].startswith("if false: mov edx, 0x0B")
    pages=session("origin 100f,edx 2\norigin 100f,edx 2 2\n")
    assert pages[0]["next_skip"]==2 and pages[0]["lines"]+pages[1]["lines"]==origin["lines"]
    path.write_bytes(program([bytes.fromhex("0f 44 d0 c3")])[0])
    origin=query("--origin=1003,edx")
    assert "if true: eax (source unresolved)" in str(origin) and "if false: entry edx (Win64 arg2)" in str(origin)
    assert "unresolved" in origin["scope"] and "flags:" not in str(origin["lines"])
    path.write_bytes(program([bytes.fromhex("85 c9 0f 44 12 c3")])[0])
    origin=query("--origin=1005,edx")
    assert "if true:" in str(origin) and "[rdx]" in str(origin) and "if false: entry edx (Win64 arg2)" in str(origin)
    path.write_bytes(program([bytes.fromhex("85 c9 0f 44 d0 41 0f 45 d0 c3")])[0])
    origin=query("--origin=1009,edx")
    assert "if true: entry r8d (Win64 arg3)" in str(origin) and "unresolved" in origin["scope"]
    path.write_bytes(program([bytes.fromhex("85 c9 66 0f 44 d0 c3")])[0])
    assert "unresolved" in query("--origin=1006,edx")["scope"]

    def at_return(code,reg="rax"):
        body=bytes.fromhex(code+" c3")
        path.write_bytes(program([body])[0])
        return query(f"--origin={0x1000+len(body)-1:x},{reg}")

    # The bit scan's zero flag controls selection of the sentinel, not
    # the undefined scan destination on the zero-input edge.
    low = at_return("0f bc c1 ba ff ff ff ff 0f 44 c2 83 c0 01", "eax")
    wide_scan = at_return("48 0f bd c9 48 c7 c0 ff ff ff ff 48 0f 44 c8 8d 41 01", "eax")
    for answer,scan in ((low,"bsf eax, ecx"),(wide_scan,"bsr rcx, rcx")):
        rows = answer["lines"]
        assert rows[2]["rva"] == 0x1000 and rows[2]["text"] == (
            "flags: "+scan+" ; ZF set iff the source operand is zero"),answer
        assert len(rows)==5 and rows[3]["text"].startswith("if true: mov ") and (
            rows[4]["text"] == "if false: "+scan),answer
    other_flag = at_return("0f bc c1 ba ff ff ff ff 0f 46 c2 83 c0 01", "eax")
    assert not any(r["text"].startswith("flags: ") for r in other_flag["lines"]),other_flag
    later_flags = at_return("0f bc c1 ba ff ff ff ff 85 d2 0f 44 c2 83 c0 01", "eax")
    assert later_flags["lines"][2] == {"rva":0x1008,"text":"flags: test edx, edx"},later_flags
    for branch,complete in (("74",True),("76",False)):
        body=bytes.fromhex("0f bc c1 ba ff ff ff ff "+branch+" 01 c3 c3")
        path.write_bytes(program([body])[0])
        answer=query("--branch=1008")
        assert [r["rva"] for r in answer["lines"]] == [0x1008,0x1000],answer
        label="" if complete else "ZF: "
        assert answer["lines"][1]["text"] == (
            label+"bsf eax, ecx ; ZF set iff the source operand is zero"),answer
        assert ("additional flag sources unresolved" not in answer["scope"]) == complete,answer

    check_xmm(path,query,session)
    check_call_sources(path,query,session)
    check_billing_sources(path,query,session)
    check_wrappers_and_comparisons(path,query,session)
    check_float_returns(path,query,session)

    for code in ("89 d0 83 c0 07", "89 d0 c1 e0 03", "89 d0 f7 d8", "89 d0 0f c8", "6b c2 03"):
        assert "entry edx (Win64 arg2)" in str(at_return(code, "eax")), code
    for code in ("89 d0 83 e0 00", "89 d0 83 c8 ff", "6b c2 00"):
        assert "Win64 arg" not in str(at_return(code, "eax")), code
    shifted = at_return("89 d0 d3 e0", "eax")
    assert "value: mov eax, edx" in str(shifted) and "count: entry cl (Win64 arg1)" in str(shifted), shifted

    # A bit edit is not the definition of the otherwise preserved value.
    # Proven dword zero extension lets a high set/clear keep its low source.
    for code in (
        "89 c8 48 0f ba e8 20",      # BTS rax,32 (ordinary caller preparation)
        "89 c8 90 48 0f ba f0 3f",   # BTR rax,63, independent instruction
        "89 c8 0f ba f8 05",         # BTC eax,5; the upper half stays zero
        "48 89 c8 48 0f ba f8 05",   # BTC rax,5; the full old value is used
    ):
        bit = at_return(code)
        expected = "entry rcx" if code.startswith("48") else "entry ecx"
        assert (len(bit["lines"]) == 2 and bit["lines"][1]["rva"] == 0x1000 and
                expected in bit["lines"][1]["text"]), bit
    low = at_return("48 89 c8 48 0f ba e8 20", "eax")
    high = at_return("48 89 c8 48 0f ba e8 03", "ah")
    assert "entry ecx" in low["lines"][1]["text"] and "entry ch" in high["lines"][1]["text"], (low, high)
    for code in (
        "48 89 c8 48 0f ba e8 20",   # Other high bits not proved zero.
        "89 c8 b4 ff 48 0f ba e8 20", # Intervening partial write.
        "89 c8 48 0f ba e8 03",      # Set bit inside the requested low part.
        "89 c8 48 0f ba f0 21 48 0f ba e8 20", # Earlier edit not a dword definition.
        "89 c8 0f 44 c2 48 0f ba e8 20",      # Conditional dword write.
        "89 c8 ad 48 0f ba e8 20",             # Implicit LODSD result is not accepted.
        "89 c8 48 0f ab c8",         # Register-selected index.
        "48 0f ba e9 20"             # No reaching writer for the old value.
    ):
        use = "rcx" if code == "48 0f ba e9 20" else "rax"
        bit = at_return(code, use)
        assert len(bit["lines"]) == 1 and bit["lines"][0]["text"].startswith("bts"), bit
    mem = at_return("89 d0 48 0f ba 29 20", "eax")
    assert len(mem["lines"]) == 1 and "entry edx" in mem["lines"][0]["text"], mem

    # Masked counts 0x60 & 63 = 32 and 0x28 & 31 = 8 clear EAX and AL,
    # respectively, but leave old bits in RAX and AH. Keep the SHL anchor.
    path.write_bytes(program([bytes.fromhex("48 8b 01 48 c1 e0 60 c3")])[0])
    low, shift_raw, wide, interior = session(
        "origin 1007,eax\nasm @1 1\norigin 1007,rax\norigin 1007,eax 12 0 1003\n")
    assert low["lines"] == [{"rva": 0x1003, "text": "shl rax, 0x60 (eax zeroed)"}], low
    assert shift_raw["lines"] == [{"rva": 0x1003, "text": "shl rax, 0x60"}], shift_raw
    assert interior["lines"] == shift_raw["lines"] and "unresolved" in interior["scope"], interior
    path.write_bytes(program([bytes.fromhex("48 8b 01 c1 e0 28 c3")])[0])
    al, ah = session("origin 1006,al\norigin 1006,ah\n")
    assert al["lines"] == [{"rva": 0x1003, "text": "shl eax, 0x28 (al zeroed)"}], al
    for live in (wide, ah, at_return("48 8b 01 48 c1 e0 1f", "eax")):
        assert [r["rva"] for r in live["lines"]] == [0x1003, 0x1000] and "zeroed" not in str(live), live
    assert [r["rva"] for r in at_return("48 8b 01 48 c1 e0 40", "eax")["lines"]] == [0x1000]
    partial = at_return("48 8b 01 48 c1 e0 20 b0 01", "eax")
    assert "partial register write" in str(partial) and "unresolved" in partial["scope"], partial
    path.write_bytes(program([bytes.fromhex("48 8b 01 48 c1 e0 60 90 66")])[0])
    tail = query("--origin=1007,eax")
    assert tail["lines"] == low["lines"] and "partial:" in tail["scope"], tail
    # The same EDX request inside OR keeps the live left operand.
    joined = at_return("8b 01 48 8b 51 08 48 c1 e2 20 09 d0", "eax")
    assert [r["rva"] for r in joined["lines"]] == [0x100a, 0x1000, 0x1006], joined
    assert joined["lines"][-1]["text"] == "rhs: shl rdx, 0x20 (edx zeroed)", joined

    carry = at_return("89 d0 83 f9 04 83 d0 07", "eax")
    assert "carry from +0x1002 cmp ecx" in str(carry) and "entry edx (Win64 arg2)" in str(carry), carry
    mask = at_return("83 f9 04 19 c0", "eax")
    assert len(mask["lines"])==1 and "carry from +0x1000" in str(mask), mask

    for reg, taken, kept in (("eax", "edx", "ecx"), ("al", "dl", "cl"), ("ah", "dh", "ch")):
        source = at_return("89 c8 45 85 c0 0f 45 c2", reg)
        evidence = [row["text"] for row in source["lines"]]
        assert f"if true: entry {taken} (Win64 arg2)" in evidence, evidence
        assert f"if false: mov eax, ecx ; entry {kept} (Win64 arg1)" in evidence, evidence
    for code, slot in (("0f b6 44 24 29", "arg5 slot+1"), ("0f b7 44 24 2e", "arg5 slot+6"),
                       ("8b 44 24 34", "arg6 slot+4")):
        assert slot in str(at_return(code, "eax")), code
    assert "arg5 slot" not in str(at_return("8b 44 24 2e", "eax"))
    partial = at_return("c6 44 24 29 09 0f b7 44 24 29", "eax")
    assert "at Win64 arg5 slot+1" in str(partial) and "stack value unresolved" in partial["scope"], partial

    # A single conditional branch can use distinct comparisons on two paths.
    for code, site, writers in (("83 f9 07 76 03 83 fa 05 72 03 31 c0 c3 89 d0 c3", 0x1008, (0x1000,0x1005)),
                                ("85 c9 74 05 83 fa 05 eb 04 41 83 f8 07 72 03 31 c0 c3 89 d0 c3",
                                 0x100d, (0x1004,0x1009))):
        path.write_bytes(program([bytes.fromhex(code)])[0])
        branch, page, more, guards = session(f"branch {site:x}\nbranch {site:x} 2\nnext\nguards {site+5:x}\n")
        assert [row["rva"] for row in branch["lines"]] == [site, *writers], branch
        assert page["lines"]+more["lines"]==branch["lines"]
        assert all(f"+0x{writer:x} cmp" in guards["lines"][0]["text"] for writer in writers), guards

    # The bit test sets CF and retains ZF. An undefined parity flag cannot
    # justify a branch, even when an earlier comparison set it.
    for jump in ("76","7a"):
        path.write_bytes(program([bytes.fromhex("83 f9 03 0f a3 d1 "+jump+" 01 c3 c3")])[0])
        branch=query("--branch=1006")
        evidence={row["rva"]:row["text"] for row in branch["lines"][1:]}
        if jump=="76":
            assert "CF: bt" in evidence[0x1003] and "ZF: cmp" in evidence[0x1000],branch
        else:
            assert not evidence and "unresolved" in branch["scope"],branch
    path.write_bytes(program([bytes.fromhex("f0 0f b1 11 75 01 c3 c3")])[0])
    branch,guards=session("branch 1004\nguards 1007\n")
    assert branch["lines"][1]["rva"]==0x1000 and "cmpxchg" in str(guards["lines"]), (branch,guards)

    copied=at_return("89 d0 89 c1","rcx")
    assert "entry edx (Win64 arg2)" in str(copied) and len(copied["lines"])==2,copied
    pointer=at_return("48 89 4c 24 08 48 83 ec 18 48 8b 44 24 20 48 89 04 24 48 8b 04 24 8b 40 04 48 83 c4 18","eax")
    assert "base: mov rax" in str(pointer) and str(pointer).count("stack store:")==2 and "Win64 arg1" in str(pointer),pointer
    fp=at_return("55 48 89 e5 48 89 4d 10 8b 45 10 5d","eax")
    assert "stack store: mov" in str(fp) and "entry ecx (Win64 arg1)" in str(fp),fp
    args=at_return("48 8b 4c 24 30 48 8b 44 24 28 48 8d 04 41")
    assert "base: mov rcx" in str(args) and "arg6 slot" in str(args) and "index: mov rax" in str(args) and "arg5 slot" in str(args),args
    indexed=at_return("b8 0c 00 00 00 41 b8 08 00 00 00 85 d2 41 0f 44 c0 8b 04 01","eax")
    assert "base: entry rcx (Win64 arg1)" in str(indexed) and "if true:" in str(indexed) and "if false:" in str(indexed),indexed
    assert "zero-extended bits" in str(at_return("66 89 54 24 08 0f b6 44 24 08","ah"))
    for obstruction in ("c6 44 24 09 00","89 02","ff d0","0f ab 4c 24 10","48 83 e4 f0"):
        blocked=at_return("48 89 4c 24 08 "+obstruction+" 48 8b 44 24 08")
        assert "Win64 arg" not in str(blocked) and "stack store:" not in str(blocked),blocked
    untouched=at_return("48 8b 44 24 08")
    assert "arg1" not in str(untouched) and "unresolved" in untouched["scope"],untouched
    segment=at_return("65 48 8b 41 08")
    assert "Win64 arg" not in str(segment),segment
    diamond="85 d2 74 09 8b 41 0c 89 44 24 08 eb 07 8b 41 08 89 44 24 08 8b 44 24 08"
    joined=at_return(diamond,"eax")
    assert "stack definitions at control-flow join" in joined["scope"] and str(joined).count("stack store:")==2,joined
    assert "[rcx+0x0C]" in str(joined) and "[rcx+0x08]" in str(joined) and "Win64 arg1" in str(joined),joined
    partial=at_return(diamond.replace("89 44 24 08 eb","88 44 24 08 eb"),"eax")
    assert "additional sources unresolved" in partial["scope"] and str(partial).count("stack store:")==1,partial
    # CALL +0 pushes a real return address and falls through with RSP reduced.
    path.write_bytes(program([bytes.fromhex("55 48 83 ec 30 48 89 e5 e8 00 00 00 00 48 89 55 20 48 89 4c 24 20 48 8b 45 20 48 83 c4 38 5d c3")])[0])
    capture=query("--origin=101a,rax")
    assert [l["rva"] for l in capture["lines"]]==[0x1016,0x100d] and "Win64 arg2" in str(capture),capture
    path.write_bytes(program([bytes.fromhex("4c 89 c0 e8 08 00 00 00 c3"),b"\xc3"])[0])
    preserved=query("--origin=1008,rax")
    assert "Win64 arg3" in str(preserved) and "return register" not in str(preserved),preserved
    # Follow RAX across scalar floating-point arithmetic, including a store
    # to known writable image data. Keep an unknown pointer write unresolved.
    caller=bytes.fromhex("4c 89 c0 e8 08 00 00 00 c3")
    for callee,writable,expected in (
        ("f2 0f 59 c1 c3",False,"Win64 arg3"),
        ("f2 0f 58 c0 f2 0f 11 05 e4 0f 00 00 c3",True,"Win64 arg3"),
        ("f2 0f 11 01 c3",False,"callee result unresolved"),
        ("b8 05 00 00 00 c3",False,"Win64 return register")):
        data,_=program([caller,bytes.fromhex(callee)])
        if writable:
            struct.pack_into("<I",data,0x98+240+40+36,0xc0000040)
        path.write_bytes(data)
        result=query("--origin=1008,rax")
        assert expected in str(result),result
        assert ("callee result unresolved" in result["scope"])==(expected=="callee result unresolved"),result

    # Returning a bool defines AL. AH still belongs to the earlier integer,
    # while AX and RAX span both sources. Two distinct byte writes define AX.
    caller=bytes.fromhex("b8 12 34 00 00 e8 06 00 00 00 c3")
    for callee,registers in (
        ("66 0f 2f c1 0f 97 c0 c3",(("al",0x1005,True),("ah",0x1000,True),
                                       ("ax",0x1005,False),("rax",0x1005,False))),
        ("b4 06 b0 08 c3",(("ax",0x1005,True),("eax",0x1005,False))),
        ("48 d3 e0 c3",(("rax",0x1005,False),)),
        ("c0 c0 08 66 c1 c8 10 c0 d0 09 48 c1 e0 40 c3",(("rax",0x1000,True),)),
        ("c1 e0 00 c3",(("eax",0x1000,True),("rax",0x1005,False)))):
        path.write_bytes(program([caller,bytes.fromhex(callee)])[0])
        answers=session("".join(f"origin 100a,{reg}\n" for reg,_,_ in registers))
        for answer,(_,site,known) in zip(answers,registers,strict=True):
            assert answer["lines"][0]["rva"]==site and ("unresolved" not in answer["scope"])==known,answer
    assert [row["rva"] for row in at_return("89 c8 c0 c0 08 66 c1 c8 10","eax")["lines"]]==[0x1000]

    caller=bytes.fromhex("48 8d 05 19 00 00 00 e8 04 00 00 00 ff d0 c3")
    data,entries=program([caller,bytes.fromhex("f2 0f 59 c1 c3"),b"\xc3"])
    path.write_bytes(data)
    assert any(row["rva"]==0x100c and "indirect-call" in row["text"]
               for row in query(f"--xref={entries[2]:x}")["lines"])
    # A direct leaf can contradict the callee-save convention. Only treat
    # an observed POP as a restoration if its matching save held the input.
    caller=bytes.fromhex("48 89 cb e8 08 00 00 00 48 89 d8 c3")
    for callee,holds in (("5b 53 c3",False),("53 31 db 5b c3",True),
                         ("53 31 db c6 04 24 00 5b c3",False),("48 89 5c 24 08 31 db 48 8b 5c 24 08 c3",True)):
        path.write_bytes(program([caller,bytes.fromhex(callee)])[0])
        check=query("--origin=100b,rax")
        assert ("Win64 arg1" in str(check))==holds and ("preservation unproved" in check["scope"])!=holds,check
    indirect=at_return("48 89 cb ff d0 48 89 d8")
    assert "Win64 arg1" in str(indirect) and "assumes Win64 callee-save" in indirect["scope"],indirect
    frame_join=at_return("55 48 89 e5 85 c9 74 06 48 89 55 10 eb 04 4c 89 45 10 48 8b 45 10 5d")
    assert "stack definitions at control-flow join" in frame_join["scope"] and "Win64 arg2" in str(frame_join) and "Win64 arg3" in str(frame_join),frame_join
    args=at_return("48 8b 44 24 28 48 8d 14 00 48 8b 44 24 30 48 01 d0")
    assert "lhs:" in str(args) and "rhs:" in str(args) and "arg6 slot" in str(args) and "arg5 slot" in str(args),args

    # MSVC can retain entry RSP in a volatile GPR. An indexed store to
    # slots 2..3 does not change slot 0; overlapping and unknown writes can.
    setup="48 89 e0 48 83 ec 48 48 c7 40 d8 aa 11 00 00 "
    store="48 89 54 cc 20 "
    load="48 8b 48 d8"
    for index,known in (("83 e1 01 83 c1 02 ",True),("83 e1 03 ",False),
                        ("83 e1 01 ff c1 ",True),("83 e1 01 ff c9 ",False),
                        ("83 e1 01 83 e9 01 ",False),("48 83 e1 fe ",False),
                        ("48 83 e1 fe 48 83 c1 02 ",False),
                        ("83 e1 01 83 c1 02 88 d1 ",False),("b9 02 00 00 00 ",True)):
        value=at_return(setup+index+store+load,"rcx")
        assert ("stack store:" in str(value))==known and ("stack value unresolved" in value["scope"])!=known,value
        if known: assert value["lines"][-1]["rva"]==0x1007 and "0x11AA" in str(value),value
    for changed in ("48 89 d0 ","89 c0 ","b0 01 ","48 0f 45 c2 "):
        value=at_return(setup+changed+load,"rcx")
        assert "0x11AA" not in str(value),value
    copied=at_return(setup+"4c 8d 50 d0 49 8b 4a 08","rcx")
    assert "0x11AA" in str(copied) and "stack store:" in str(copied),copied
    # Each eight-byte record has two four-byte fields. A store to field
    # zero cannot touch field one. A read across a field boundary can.
    for update in ("89 54 cc 20","4c 8d 54 cc 20 41 89 12"):
        for offset,holds in ((0x24,True),(0x2c,True),(0x23,False),(0x25,False)):
            fields=f"48 83 ec 48 c7 44 24 {offset:02x} aa 11 00 00 83 e1 03 {update} 44 8b 4c 24 {offset:02x}"
            result=at_return(fields,"r9d")
            assert ("0x11AA" in str(result))==holds,result
    # An indirect caller can reuse a register saved by a direct helper
    # through its stack alias. A single overwritten byte invalidates it.
    caller=bytes.fromhex("48 8d 1d 00 00 00 00 e8 00 00 00 00 ff d3 c3")
    for overwrite in ("","c6 40 08 00"):
        helper=bytes.fromhex("48 89 e0 48 89 58 08 31 db "+overwrite+" 48 8b 58 08 c3")
        data,starts=program([caller,helper,b"\xc3"])
        struct.pack_into("<i",data,0x203,starts[2]-0x1007)
        struct.pack_into("<i",data,0x208,starts[1]-0x100c)
        path.write_bytes(data)
        refs=query(f"--xref={starts[2]:x}")
        assert ({"rva":0x100c,"text":"indirect-call"} in refs["lines"])==(not overwrite),refs
        assert refs==query(f"--xref={starts[2]:x}")
    slots="48 83 ec 48 48 89 4c 24 20 "
    for update,holds in (("ff 44 24 30 ",True),("ff 44 24 27 ",False),("48 0f c1 54 24 18 ",True)):
        value=at_return(slots+update+"48 8b 44 24 20 48 83 c4 48")
        assert ("Win64 arg1" in str(value))==holds,value
    # Same fixed-size counter update, first inside writable image data,
    # then outside the image. Only the first store is proved disjoint.
    for dest,holds in ((0x2040,True),(0x9000,False)):
        code=bytes.fromhex(slots+"ff 05")+struct.pack("<i",dest-0x100f)+bytes.fromhex("48 8b 44 24 20 48 83 c4 48 c3")
        data,_=program([code])
        section=0x98+240+40
        struct.pack_into("<I",data,section+8,0x200)
        struct.pack_into("<I",data,section+16,0x200)
        struct.pack_into("<I",data,section+36,0xc0000040)
        data.extend(bytes(512-12))
        path.write_bytes(data)
        value=query("--origin=1018,rax")
        assert ("Win64 arg1" in str(value))==holds,value

    # Only the delivered xref rows need operand decoding. The original JSON
    # category remains available to existing index consumers.
    data=image()
    cursor=0x1000
    for prefix,trailing in (("8b 05",""),("89 0d",""),("83 05","01"),("f0 0f b1 15",""),("48 8d 05",""),
                            ("0f a3 0d",""),("0f ab 0d",""),("0f b3 0d",""),("0f bb 0d",""),("0f ba 2d","20")):
        head,tail=bytes.fromhex(prefix),bytes.fromhex(trailing)
        length=len(head)+4+len(tail)
        at=0x200+cursor-0x1000
        data[at:at+length]=head+struct.pack("<i",0x2000-cursor-length)+tail
        cursor+=length
    data[0x200+cursor-0x1000]=0xc3
    path.write_bytes(data)
    plain=query("--xref=2000")
    detailed=json.loads(run("--session-compact",commands="xref 2000 16\n").stdout)
    assert [r["text"] for r in plain["lines"]]==["memory"]*4+["address"]+["memory"]*5
    assert [r["text"] for r in detailed["lines"]]==(
        ["read","write","read/write","read/conditional-write","address"]+["bit-string base (index ecx)"]*4+["read/write"])
    assert [r["rva"] for r in plain["lines"]]==[r["rva"] for r in detailed["lines"]]
    assert "read/conditional-write" in run("--xref=2000").stdout

    data=image()
    base=0x140000000
    data[0x200:0x20c]=bytes.fromhex("48 8d 0d 39 10 00 00 48 8b 04 c1 c3")
    data[0x410:0x416]=b"world\0"
    struct.pack_into("<QQ",data,0x440,base+0x2000,base+0x2010)
    struct.pack_into("<II",data,0x98+112+5*8,0x20c0,12)
    struct.pack_into("<IIHH",data,0x4c0,0x2000,12,0xa040,0xa048)
    path.write_bytes(data)
    first=query("--xref=str:0x411","--native-limit=1")
    second=query("--xref=str:0x411","--native-limit=1","--native-skip=1")
    assert first["next_skip"]==1 and first["lines"][0]["rva"]==0x2048
    slots,code,raw=session("xref str:0x411 1\nasm @1 1\nbytes @1 8\n")
    assert [r["rva"] for r in slots["lines"]]==[0x2048],slots
    assert "+0x2048 is non-executable data" in code["error"],code
    assert bytes.fromhex(raw["bytes"])==struct.pack("<Q",base+0x2010),raw
    assert second["lines"][0]["rva"]==0x1007 and "if index=1" in second["lines"][0]["text"]
    assert not second["limited"] and not query("--xref=str:0x411","--native-skip=2")["lines"]
    struct.pack_into("<H",data,0x4ca,0)
    path.write_bytes(data)
    assert not query("--xref=str:0x411")["lines"]

    # Embedded catalogs can span many pages. Changing the queried code point
    # should reuse the verified string, never accept a partial character.
    for wide,codec,tag in ((False,"utf-8","str"),(True,"utf-16le","wstr")):
        data=image()
        prefix=("R"*4096+"𝄞").encode(codec)
        literal=prefix+("approved_"+"X"*8192+"end\0").encode(codec)
        data[0x400:]=literal
        sh=0x98+240+40
        struct.pack_into("<I",data,sh+8,len(literal))
        struct.pack_into("<I",data,sh+16,len(literal))
        struct.pack_into("<I",data,0x98+56,0x9000)
        path.write_bytes(data)
        pos=0x400+len(prefix)
        later=pos+(8192 if wide else 4096)
        opened,follow,invalid,again=session(
            f"search approved_\nxref @1 3\nxref {tag}:0x{pos-2:x} 3\nxref {tag}:0x{later:x} 3\n")
        assert opened["hits"][0]["offset"]==pos,opened
        for page in (follow,again):
            assert [r["rva"] for r in page["lines"]]==[0x1005] and "string start +0x2000" in str(page),page
        assert not invalid["lines"] and "string start unverified" in invalid["scope"],invalid
        data[-1]=ord("!")
        path.write_bytes(data)
        bad=query(f"--xref={tag}:0x{pos:x}")
        assert not bad["lines"] and bad["coverage"]=="partial" and "exact hit only" in bad["scope"],bad
    data=image()
    budget=8<<20
    data[0x400:]=b"T"*budget+b"\0\0"
    struct.pack_into("<I",data,sh+8,budget+2)
    struct.pack_into("<I",data,sh+16,budget+2)
    struct.pack_into("<I",data,0x98+56,budget+0x3000)
    path.write_bytes(data)
    end=query(f"--xref=str:0x{0x400+budget-1:x}")
    assert [r["rva"] for r in end["lines"]]==[0x1005],end
    data[-2]=ord("T")
    path.write_bytes(data)
    partial=query("--xref=str:0x401")
    assert not partial["lines"] and "string start unverified" in partial["scope"],partial

    # One populated slot in a sparse table. Constant image displacements and
    # direct table bases occur in real leaf functions without unwind entries.
    for relative in (False,True):
        for maximum in (2,1):
            data=image()
            data[0x200:0x206]=bytes.fromhex("e8 1b 00 00 00 c3")
            data[0x40f:0x416]=b"\x07world\0"
            struct.pack_into("<Q",data,0x450,base+0x2010)
            struct.pack_into("<II",data,0x98+112+5*8,0x20c0,12)
            struct.pack_into("<IIHH",data,0x4c0,0x2000,12,0xa050,0)
            code=bytearray.fromhex("0f b6 c1 83 f8")+bytes([maximum])
            if relative: code+=bytes.fromhex("76 01 c3")
            else: code+=bytes.fromhex("77 00")
            guard_end=len(code)
            code+=bytes.fromhex("48 8d 0d")+struct.pack("<i",(0 if relative else 0x2040)-(0x1020+len(code)+7))
            first_read=0x1020+len(code)
            suffix=struct.pack("<I",0x2040) if relative else b""
            code+=bytes([0x48,0x83,0xbc if relative else 0x3c,0xc1])+suffix+b"\x00"
            code+=bytes([0x74,4+len(suffix)])
            second_read=0x1020+len(code)
            code+=bytes([0x48,0x8b,0x84 if relative else 0x04,0xc1])+suffix
            if not relative: code[guard_end-1]=len(code)-guard_end
            code+=b"\xc3"
            data[0x220:0x220+len(code)]=code
            path.write_bytes(data)
            _,refs,slot_page=session("search world\nxref @1 1\nxref @1 1\n")
            assert refs["lines"][0]["rva"]==0x2050,refs
            if maximum==2:
                assert [x["rva"] for x in slot_page["lines"]]==[first_read],slot_page
                next_page=query("--xref=2050","--native-limit=1","--native-skip=1")
                assert next_page["lines"][0]["rva"]==second_read and not next_page["limited"],next_page
                roots=session("xref 2050 2\nguards @2 4\n")
                assert "entry unavailable" not in roots[1]["scope"] and roots[1]["lines"],roots
            else: assert not slot_page["lines"],slot_page
            assert not query("--xref=off:450")["lines"]

    # A biased unsigned range selects slots beyond the speculative backward
    # search window. Four real fixups bracket both accepted endpoints.
    data=image()
    data.extend(bytes(0xe00-len(data)))
    sh=0x98+240+40
    struct.pack_into("<I",data,sh+8,0xa00)
    struct.pack_into("<I",data,sh+16,0xa00)
    code=bytearray.fromhex("8d 41 9c 83 f8 29 76 01 c3 89 c9 48 8d 05")
    code+=struct.pack("<i",-(0x1000+len(code)+4))
    read=0x1000+len(code)
    code+=bytes.fromhex("48 8b 84 c8 00 20 00 00 c3")
    data[0x200:0x200+len(code)]=code
    data[0x410:0x416]=b"world\0"
    indices=(99,100,141,142)
    for i in indices: struct.pack_into("<Q",data,0x400+8*i,base+0x2010)
    struct.pack_into("<II",data,0x98+136,0x20a0,12)
    struct.pack_into("<III",data,0x4a0,0x1000,0x1000+len(code),0)
    struct.pack_into("<II",data,0x98+112+5*8,0x20c0,16)
    struct.pack_into("<II4H",data,0x4c0,0x2000,16,*(0xa000+8*i for i in indices))
    path.write_bytes(data)
    hits=query("--xref=str:0x410")["lines"]
    assert [x["rva"] for x in hits]==[0x2318,0x2320,read,0x2468,read,0x2470],hits
    assert [x["text"].split("=")[-1] for x in hits if x["rva"]==read]==["100","141"]

    # A public address may be taken many times before its first actual call.
    # The latter establishes a real reader entry even without unwind metadata.
    leaf=bytes.fromhex("48 83 f9 02 77 10 48 8d 05 00 00 00 00 48 8b 84 c8 00 00 00 00 c3 c3")
    data,(_,start)=program([bytes(7*72+6),leaf])
    sh=0x98+240+40
    _,rdata,_,raw=struct.unpack_from("<IIII",data,sh+8)
    for i in range(72):
        struct.pack_into("<3si",data,0x200+7*i,b"\x48\x8d\x05",start-(0x1000+7*i+7))
    struct.pack_into("<BiB",data,0x200+7*72,0xe8,start-(0x1000+7*72+5),0xc3)
    pos=0x200+start-0x1000
    struct.pack_into("<i",data,pos+9,-(start+13))
    struct.pack_into("<I",data,pos+17,rdata+64)
    struct.pack_into("<II",data,0x98+136,0,0)
    data[raw:]=bytes(128)
    data[raw+32:raw+38]=b"world\0"
    struct.pack_into("<Q",data,raw+72,base+rdata+32)
    struct.pack_into("<IIHH",data,raw+96,rdata,12,0xa048,0)
    struct.pack_into("<II",data,0x98+112+5*8,rdata+96,12)
    for at in (8,16): struct.pack_into("<I",data,sh+at,len(data)-raw)
    path.write_bytes(data)
    refs,home=session(f"xref {rdata+72:x}\nguards @1 4\n")
    assert [x["rva"] for x in refs["lines"]]==[start+13] and home["lines"],(refs,home)

    # Two function entries share a read instruction but guard disjoint rows
    # of the same table. A selected result retains that particular entry.
    data=image()
    data[0x200:0x20b]=bytes.fromhex("e8 1b 00 00 00 e8 36 00 00 00 c3")
    data[0x220:0x229]=bytes.fromhex("48 83 f9 02 77 02 eb 38 c3")
    data[0x240:0x24f]=bytes.fromhex("48 83 f9 07 72 08 48 83 f9 0b 77 02 eb 12 c3")
    reader=bytes.fromhex("48 8d 05")+struct.pack("<i",-0x1067)+bytes.fromhex("48 8b 84 c8 40 20 00 00 c3")
    data[0x260:0x260+len(reader)]=reader
    data[0x410:0x416]=b"world\0"
    for off in (0x448,0x480): struct.pack_into("<Q",data,off,base+0x2010)
    struct.pack_into("<II",data,0x98+112+5*8,0x20c0,12)
    struct.pack_into("<IIHH",data,0x4c0,0x2000,12,0xa048,0xa080)
    path.write_bytes(data)
    pending,_,shared,low,_,_,high=session("xref str:0x410 4 &\nbytes entry 1\nwait\n"
        "guards @2\nxref str:0x410 4\nasm @4 1\nguards @1\n")
    assert pending=={"pending":"xref"} and [r["rva"] for r in shared["lines"]]==[0x2048,0x1067,0x2080,0x1067],shared
    assert {r["rva"] for r in low["lines"]}=={0x1024} and {r["rva"] for r in high["lines"]}=={0x1044,0x104a},(low,high)
    # A direct use and a table can reach the same literal. Crossing the group
    # boundary must retain the first as well as the last indirect row.
    data[0x20a:0x219]=b"\x48\x8d\x15"+struct.pack("<i",0x2010-0x1011)+b"\x48\x8d\x05"+struct.pack("<i",0x2048-0x1018)+b"\xc3"
    path.write_bytes(data)
    pages=session("xref str:0x410 1\n"+"next\n"*4)
    assert [page["lines"][0]["rva"] for page in pages]==[0x100a,0x2048,0x1067,0x2080,0x1067],pages
    assert [page["next_skip"] for page in pages[:-1]]==[1,2,3,4] and not pages[-1]["limited"]
    assert [r["rva"] for r in query("--xref=2048")["lines"]]==[0x1011,0x1067]
    assert [r["rva"] for r in query("--xref=2048","--native-skip=1")["lines"]]==[0x1067]
    assert [r["rva"] for r in query("--xref=off:448")["lines"]]==[0x1011]

    # References to a table include ordinary memory reads before the readers
    # we want. Cross both a result page and an internal xref page.
    other=bytes.fromhex("48 8b 15 00 00 00 00 c3")
    reader=bytes.fromhex("48 8d 15 00 00 00 00 48 8b 04 ca c3")
    data,entries=program([other]*21+[reader]*74)
    sh=0x98+240+40
    _,section,_,raw=struct.unpack_from("<IIII",data,sh+8)
    data.extend(bytes(-len(data)%8))
    string_offset=len(data)
    string=section+string_offset-raw
    slot=string+8
    data+=b"caption\0"+struct.pack("<Q",base+string)+struct.pack("<IIHH",slot&~4095,12,0xa000+(slot&4095),0)
    struct.pack_into("<II",data,0x98+112+5*8,slot+8,12)
    struct.pack_into("<I",data,sh+8,len(data)-raw)
    struct.pack_into("<I",data,sh+16,len(data)-raw)
    for addr in entries:
        struct.pack_into("<i",data,0x200+addr-0x1000+3,slot-(addr+7))
    path.write_bytes(data)
    target=f"str:0x{string_offset:x}"
    pages=session(f"xref {target} 13\n"+"next\n"*5+f"xref {target} 2 4\nxref {target} 2 4294967295\n")
    expected=[slot]+[addr+7 for addr in entries[21:]]
    assert [row["rva"] for page in pages[:6] for row in page["lines"]]==expected,pages
    assert not pages[5]["limited"] and [row["rva"] for row in pages[6]["lines"]]==expected[4:6]
    assert not pages[7]["lines"],pages[7]

    # A late fixup remains visible after a long directory. Duplicate and
    # unaligned slots keep address order even if the block's entries do not.
    data=image()
    data[0x200]=0xc3
    data[0x410:0x416]=b"world\0"
    for offset in (0x40,0x53,0x80):
        struct.pack_into("<Q",data,0x400+offset,base+0x2010)
    directory=(struct.pack("<II",0x2000,1032)+bytes(1024))*4096
    directory+=struct.pack("<II4H",0x2000,16,0xa080,0xa053,0xa040,0xa053)
    data+=directory
    struct.pack_into("<II",data,0x98+112+5*8,0x2200,len(directory))
    header=0x98+240+40
    for field in (8,16): struct.pack_into("<I",data,header+field,len(data)-0x400)
    struct.pack_into("<I",data,0x98+56,0x2000+((len(data)-0x400+4095)&~4095))
    path.write_bytes(data)
    pages=session("xref str:0x411 1\nnext\nnext\n")
    assert [p["lines"][0]["rva"] for p in pages]==[0x2040,0x2053,0x2080],pages
    assert not pages[-1]["limited"] and all("partial relocations" not in p["scope"] for p in pages)

    # A table crosses a 64 KiB index boundary. Skip two plain pages, but
    # keep the reader whose base lies in the preceding region. Include an
    # unaligned slot and reverse the relocation block order.
    data=image()
    data.extend(bytes(0x400+0x10000-len(data)))
    for field in (8,16): struct.pack_into("<I",data,header+field,0x10000)
    struct.pack_into("<I",data,0x98+56,0x12000)
    data[0x410:0x416]=b"world\0"
    data[0x200:0x20c]=bytes.fromhex("48 8d 0d")+struct.pack("<i",0xfff8-0x1007)+bytes.fromhex("48 8b 04 c1 c3")
    def table_offset(rva):
        return rva-0x2000+0x400
    table=b""
    for slot in (0x10000,0xfff8,0x6013,0x3040):
        struct.pack_into("<Q",data,table_offset(slot),base+(0x2000 if slot==0xfff8 else 0x2010))
        table+=struct.pack("<IIHH",slot&~4095,12,0xa000+(slot&4095),0)
    data[0x500:0x500+len(table)]=table
    struct.pack_into("<II",data,0x98+112+5*8,0x2100,len(table))
    path.write_bytes(data)
    skips=[3,1,2,0,3,4,2,3]
    pages=session("".join(f"xref str:0x411 1 {skip}\nxref str:0x400 1\n" for skip in skips))
    expected=[0x3040,0x6013,0x10000,0x1007]
    for page,skip in zip(pages[::2],skips,strict=True):
        assert [r["rva"] for r in page["lines"]]==expected[skip:skip+1],page
        assert page["limited"]==(skip+1<len(expected))

    # Both neighboring relocation pages now contain the selected string.
    # The first page has two address references and ends in a gap. Its last
    # table base still covers the first slot of the second page.
    struct.pack_into("<Q",data,table_offset(0xf811),base+0x2010)
    table+=struct.pack("<IIHH",0xf000,12,0xa811,0)
    data[0x500:0x500+len(table)]=table
    struct.pack_into("<II",data,0x98+112+5*8,0x2100,len(table))
    data[0x200:0x213]=(bytes.fromhex("48 8d 15")+struct.pack("<i",0xfab0-0x1007)+
                        bytes.fromhex("48 8d 0d")+struct.pack("<i",0xfff8-0x100e)+bytes.fromhex("48 8b 04 c1 c3"))
    path.write_bytes(data)
    order=[4,2,5,0,3,1,4]
    expected=[0x3040,0x6013,0xf811,0x10000,0x100e]
    pages=session("".join(f"xref str:0x411 1 {skip}\n" for skip in order))
    for page,skip in zip(pages,order,strict=True):
        assert [r["rva"] for r in page["lines"]]==expected[skip:skip+1],page
        assert page["limited"]==(skip+1<len(expected))

    # Every slot is relocated, but this lookup reads only even slots. The
    # guarded 16-byte stride rules out the otherwise plausible dense lookup.
    data=image()
    data[0x410:0x416]=b"world\0"
    struct.pack_into("<II",data,0x98+136,0x20a0,12)
    struct.pack_into("<III",data,0x4a0,0x1000,0x1016,0)
    struct.pack_into("<II",data,0x98+112+5*8,0x20c0,16)
    struct.pack_into("<II4H",data,0x4c0,0x2000,16,0xa040,0xa048,0xa050,0xa058)
    code=bytes.fromhex("48 83 f9 03 77 0f 48 d1 e1 48 8d 15 30 10 00 00 48 8b 04 ca c3 c3")
    data[0x200:0x200+len(code)]=code
    for record in (1,2):
        struct.pack_into("<4Q",data,0x440,*(base+(0x2010 if i==record else 0x2000) for i in range(4)))
        path.write_bytes(data)
        rows=query("--xref=str:0x411")["lines"]
        assert [row["rva"] for row in rows]==([0x2048] if record==1 else [0x2050,0x1010]),rows
        if record==2: assert "if index=1" in rows[1]["text"],rows

    # A guarded table of 24-byte records has its pointer at field offset 8.
    # Keep evidence only for an in-range record loaded from the checked bytes.
    for reload_slot,stored,maximum in ((16,False,3),(24,False,3),(16,True,3),(16,False,1)):
        data=image()
        data[0x410:0x416]=b"world\0"
        struct.pack_into("<II",data,0x98+136,0x20a0,12)
        struct.pack_into("<III",data,0x4a0,0x1000,0x1040,0)
        struct.pack_into("<II",data,0x98+112+5*8,0x20c0,16)
        fixups=[]
        for n in range(4):
            field=0x48+n*24
            fixups.append(0xa000+field)
            struct.pack_into("<Q",data,0x400+field,base+(0x2010 if n==2 else 0x2000))
        struct.pack_into("<II4H",data,0x4c0,0x2000,16,*fixups)
        code=bytearray.fromhex("55 48 89 e5 89 4d 10 83 7d 10")
        code+=bytes([maximum,0x77,0])
        branch_end=len(code)
        if stored: code+=bytes.fromhex("c6 45 10 02")
        code+=bytes([0x8b,0x45,reload_slot])+bytes.fromhex("48 6b c0 18 48 8d 0d")
        code+=struct.pack("<i",0x2040-(0x1000+len(code)+4))
        read=0x1000+len(code)
        code+=bytes.fromhex("48 8b 44 01 08 5d c3")
        code[branch_end-1]=len(code)-branch_end
        code+=bytes.fromhex("31 c0 5d c3")
        data[0x200:0x200+len(code)]=code
        path.write_bytes(data)
        refs=query("--xref=str:0x411")["lines"]
        assert refs[0]["rva"]==0x2078
        assert [r["rva"] for r in refs if "if index=2" in r["text"]]==(
            [read] if reload_slot==16 and not stored and maximum>=2 else []),refs

    data=image()
    wide="菜单入口\0".encode("utf-16le")
    data[0x421:0x421+len(wide)]=wide
    data[0x200:0x208]=bytes.fromhex("48 8d 05 1a 10 00 00 c3")
    path.write_bytes(data)
    found,refs=session("search 入口\nxref @1\n")
    assert found["hits"][0]["at"]=="wstr:0x425"
    assert refs["lines"][0]["rva"]==0x1000 and "string start +0x2021" in refs["lines"][0]["text"]
    assert not query("--xref=off:425")["lines"]

    # The same-sized rebuild moves the LEA during a single timestamp second.
    # The ordinary xref cache must distinguish the native filesystem stamps.
    path=root/"rebuilt.exe"
    stamp=1_700_000_000_000_000_000
    path.write_bytes(image())
    os.utime(path,ns=(stamp,stamp+100_000_000))
    assert query("--xref=2000")["lines"]==[{"rva":0x1005,"text":"address"}]
    path.write_bytes(data)
    os.utime(path,ns=(stamp,stamp+200_000_000))
    assert query("--xref=2021")["lines"]==[{"rva":0x1000,"text":"address"}]

    # Multiple stores to one already-dirty Linux page may share every field
    # in fstat even when separate invocations observe different instructions.
    if sys.platform.startswith("linux"):
        path.write_bytes(data)
        with path.open("r+b") as file, mmap.mmap(file.fileno(),0) as mapped:
            for target in (0x2021,0x2040,0x2021):
                struct.pack_into("<i",mapped,0x203,target-0x1007)
                selected,other=session(f"xref {target:x}\nxref {0x2040 if target==0x2021 else 0x2021:x}\n")
                assert [(row["rva"],row["text"]) for row in selected["lines"]]==[(0x1000,"address")]
                assert not other["lines"],other

    data[0x200:0x208]=bytes.fromhex("48 8d 05 f9 0f 00 00 c3")
    path.write_bytes(data)
    assert query("--explain=entry")["lines"]==[{"rva":0x1000,"text":'return image+0x2000 /* bytes "hello" */'}]
    for mutable in (False,True):
        variant=bytearray(data)
        if mutable: struct.pack_into("<I",variant,0x98+240+40+36,0xc0000040)
        else: variant[0x201]=0x8b
        path.write_bytes(variant)
        assert "hello" not in str(query("--explain=entry"))

    # Root -> cold block -> root through a physically later chained row. The
    # ordinary function in the gap, and malformed chain variants, stay separate.
    data=image()
    rows=[(0x1000,0x1006,0x2060),(0x1010,0x1012,0x2060),
          (0x1030,0x1037,0x2068),(0x1040,0x1041,0x2080)]
    struct.pack_into("<II",data,0x98+136,0x2020,12*len(rows))
    for i,row in enumerate(rows): struct.pack_into("<III",data,0x420+12*i,*row)
    data[0x460:0x464]=bytes([1,0,0,0])
    for off,parent in [(0x468,rows[3]),(0x480,rows[0])]:
        data[off:off+4]=bytes([0x21,0,1,0])
        struct.pack_into("<III",data,off+8,*parent)
    data[0x200:0x206]=bytes.fromhex("85 c9 74 2c 90 c3")
    data[0x210:0x212]=bytes.fromhex("cc c3")
    data[0x230:0x237]=bytes.fromhex("b8 19 00 00 00 eb ce")
    data[0x240]=0xc3
    for mutation in ("valid","cycle","wrong unwind","invalid flags","truncated"):
        sample=bytearray(data)
        if mutation=="cycle": struct.pack_into("<III",sample,0x488,*rows[2])
        if mutation=="wrong unwind": struct.pack_into("<I",sample,0x478,0x2060)
        if mutation=="invalid flags": sample[0x468]=0x29
        if mutation=="truncated": sample[0x46a]=255
        path.write_bytes(sample)
        single,group=session("function-asm entry 32\nfunction-asm entry,entry 32\n")
        ips=[line["rva"] for line in single["lines"]]
        assert 0x1010 not in ips and (0x1030 in ips)==(mutation=="valid"),(mutation,single)
        assert all(item["answer"]==single for item in group["functions"])
        if mutation=="valid":
            assert query("--function-asm=1030","--native-limit=32")==single
            assert query("--guards=1005","--from=1030")["lines"]==[]
            assert "error" not in query("--explain=entry","--from=1030")
        assert run("--explain=entry","--from=1010").returncode

    for flags,handler in ((1,0x1010),(2,0x1010),(3,0x1010),(0,0x1010),(1,0x2000)):
        sample=bytearray(data)
        sample[0x460]=1+(flags<<3)
        struct.pack_into("<I",sample,0x464,handler)
        struct.pack_into("<I",sample,0x420+12+8,0x20b0)
        sample[0x4b0]=1
        path.write_bytes(sample)
        body,fragment,local,batch=session("decompile entry\nexplain 1030 12 0 1030\nguards 1005\nfunction-asm entry,1030,1010 16\n")
        note="exception paths not traversed (handler +0x1010)"
        for answer in (body,fragment,local,*[row["answer"] for row in batch["functions"][:2]]):
            assert (note in answer["scope"])==(flags!=0 and handler==0x1010),answer
        assert note not in batch["functions"][-1]["answer"]["scope"]

    # Two stripped GNU functions share a personality. A typed call-site table
    # corroborates the other function's cleanup-only table, in either row order.
    for typed_first in (False,True):
        sample=image()
        struct.pack_into("<II",sample,0x98+136,0x2020,24)
        starts=[0x1000,0x1020]
        typed,cleanup=starts if typed_first else starts[::-1]
        for i,start in enumerate(starts):
            text=0x200+start-0x1000
            sample[text:text+6]=bytes.fromhex("e8 00 00 00 00 c3")
            struct.pack_into("<i",sample,text+1,0x1060-start-5)
            sample[text+16:text+24]=bytes.fromhex("48 89 c1 e9 00 00 00 00")
            struct.pack_into("<i",sample,text+20,0x1040-start-24)
            unwind=0x2060+32*i
            struct.pack_into("<III",sample,0x420+i*12,start,start+0x20,unwind)
            off=0x400+unwind-0x2000
            struct.pack_into("<II",sample,off,9,0x1070)
            record=bytes.fromhex("ff 9b 0c 01 04 00 05 10 01 01 00 00 00 00 00") if start==typed else bytes.fromhex("ff ff 01 04 00 05 10 00")
            sample[off+8:off+8+len(record)]=record
        sample[0x240:0x246]=bytes.fromhex("b8 2a 00 00 00 c3")
        sample[0x260]=sample[0x270]=sample[0x271]=0xc3
        path.write_bytes(sample)
        items,body,other,refs=session(f"handlers {typed:x}\nexplain @1\nhandlers {cleanup:x}\nxref 1040\n")
        assert "personality unverified" in items["scope"] and items["lines"][0]["rva"]==typed+16
        assert "catch (...)" in items["lines"][0]["text"] and "jumps +0x1040" in items["lines"][0]["text"]
        assert body["lines"][0]["rva"]==typed+16 and "fragment" in body["scope"]
        assert "cleanup" in other["lines"][0]["text"] and other["lines"][0]["rva"]==cleanup+16
        assert [l["rva"] for l in refs["lines"]]==[0x1013,0x1033],refs
        # Identical nearby records belonging to another personality prove nothing.
        clean_raw=0x460+32*starts.index(cleanup)
        struct.pack_into("<I",sample,clean_raw+4,0x1071)
        path.write_bytes(sample)
        assert not query(f"--handlers={cleanup:x}")["lines"]
        type_raw=0x460+32*starts.index(typed)
        sample[type_raw+8+8]=0x7f  # action offset outside the typed table
        path.write_bytes(sample)
        assert not query(f"--handlers={typed:x}")["lines"]

    # FH4 compressed records distinguish objects that use the same destructor.
    sample=image()
    struct.pack_into("<II",sample,0x98+136,0x2020,12)
    struct.pack_into("<III",sample,0x420,0x1000,0x1020,0x2060)
    struct.pack_into("<III",sample,0x460,9,0x1070,0x20b0)
    for pos in (0x240,0x250,0x270): sample[pos]=0xc3
    struct.pack_into("<BIII",sample,0x4b0,0x18,0x20e8,0x20c0,0x20d0)
    struct.pack_into("<4BI",sample,0x4c0,2,0,0,2,0x20d8)
    sample[0x4d0:0x4d5]=bytes([4,0,2,10,0])
    struct.pack_into("<BBIB",sample,0x4d8,2,0x10,0x1040,12)
    struct.pack_into("<BBIBBIB",sample,0x4e8,4,10,0x1050,0x30,12,0x1050,0x60)
    path.write_bytes(sample)
    first,second,look=session("handlers entry 2\nnext\nasm @1 1\n")
    assert [l["rva"] for l in first["lines"]]==[0x1040,0x1050] and first["next_skip"]==2,first
    assert "continues +0x1006" in first["lines"][0]["text"] and "frame+0x18" in first["lines"][1]["text"]
    assert second["lines"][0]["text"]=="cleanup object pointer at frame+0x30" and look["lines"][0]["rva"]==0x1050
    sample[0x4de]=0x7e  # continuation outside its corroborating private owner
    path.write_bytes(sample)
    assert "unresolved" in query("--handlers=entry")["scope"]

    # FH3 uses a fixed-width try/handler table and can have a direct cleanup.
    struct.pack_into("<I",sample,0x468,0x2080)
    struct.pack_into("<7I",sample,0x480,0x19930522,1,0x20f0,1,0x20a4,0,0)
    struct.pack_into("<5I",sample,0x4a4,0,0,1,1,0x20c4)
    struct.pack_into("<5I",sample,0x4c4,0,0,0,0x1040,0)
    struct.pack_into("<II",sample,0x4f0,0xffffffff,0x1050)
    path.write_bytes(sample)
    handlers=query("--handlers=entry")
    assert handlers["scope"]=="MSVC FH3" and [l["rva"] for l in handlers["lines"]]==[0x1040,0x1050]
    struct.pack_into("<I",sample,0x4c4+12,0x2020)
    path.write_bytes(sample)
    assert not query("--handlers=entry")["lines"]

    # An implicit index bound covers every case without a default edge. A
    # partial-register AND leaves the rest of the address index unconstrained.
    data=image()
    struct.pack_into("<II",data,0x98+136,0x2060,12)
    struct.pack_into("<III",data,0x460,0x1000,0x1024,0)
    for first in ("83 e1 03","80 e1 03"):
        op=bytes.fromhex(first+" 4c 8d 05 f6 0f 00 00 49 63 04 88 4c 01 c0 ff e0")
        data[0x200:0x200+len(op)]=op
        data[0x220:0x224]=b"\xc3"*4
        struct.pack_into("<4i",data,0x400,*(0x1020+i-0x2000 for i in range(4)))
        path.write_bytes(data)
        body,refs=session("explain entry 48\nxref 1023\n")
        if first.startswith("83"):
            assert "3:+0x1023" in str(body) and "default:" not in str(body),body
            assert any(row["rva"]==0x1011 for row in refs["lines"]),refs
        else:
            assert "unresolved indirect jump" in body["scope"] and not refs["lines"],(body,refs)

    # The compiler can consume the table address in RAX, then load an
    # independent offset origin in RDX. These two addresses actually differ.
    for clobber in (False,True):
        code=bytearray.fromhex("83 e1 03 48 8d 05 f6 0f 00 00 48 63 04 88 48 8d 15 2b 00 00 00")
        if clobber: code+=bytes.fromhex("48 89 da")
        code+=bytes.fromhex("48 89 d1 48 01 c8 ff e0")
        data[0x200:0x200+len(code)]=code
        struct.pack_into("<4i",data,0x400,*(0x1020+i-0x1040 for i in range(4)))
        path.write_bytes(data)
        body,refs=session("explain entry 48\nxref 1023\n")
        assert ("3:+0x1023" in str(body))!=clobber and bool(refs["lines"])!=clobber,(body,refs)

    # A spilled switch selector must be reloaded from the checked bytes.
    data=image()
    op=bytes.fromhex("83 7c 24 24 01 77 19 4c 8d 05 f2 0f 00 00 8b 4c 24 24 49 63 04 88 4c 01 c0 ff e0")
    data[0x200:0x200+len(op)]=op
    data[0x220:0x224]=bytes.fromhex("c3 c3 cc c3")
    struct.pack_into("<ii",data,0x400,0x1021-0x2000,0x1023-0x2000)
    for displacement in (0x24,0x20):
        data[0x211]=displacement
        path.write_bytes(data)
        body,refs=session("explain entry 64\nxref 1023\n","--gpu=off")
        assert ("switch (mem32[rsp+36] at +0x1000)" in str(body))==(displacement==0x24),body
        assert bool(refs["lines"])==(displacement==0x24),refs

    # The same bytes can denote an integer table or text. A far/adjusting RET
    # is not a simple getter. Arbitrary text cannot close a preview comment.
    for marker,ret,preview in [(b"RIFFWAVE",b"\xc3",True),(b"xx*/yy",b"\xc3",False),
                               (b"RIFFWAVE",b"\xcb",False),(b"RIFFWAVE",b"\xc2\x08\x00",False)]:
        data=image()
        getter=bytes.fromhex("48 8d 05 f9 0f 00 00")+ret
        data[0x200:0x200+len(getter)]=getter
        data[0x400:0x401+len(marker)]=marker+b"\0"
        path.write_bytes(data)
        for mode in ("explain","decompile"):
            text=str(query("--"+mode+"=entry")["lines"])
            assert ("/* bytes" in text)==preview and ('return image+0x2000' in text)==(ret==b"\xc3")

    check_adjacent_jcc_source(path,query)
    check_x87_branch_writers(path, query)

    data,addr=program([bytes.fromhex("0f b6 01 01 d0 89 c0 48 c1 e0 11 c3"),
                       bytes.fromhex("b8 0a 00 00 00 48 89 ca c3"),
                       bytes.fromhex("66 0f 2e c0 7a 01 c3 c3")])
    path.write_bytes(data)
    wide,pair,pred,guards=session(f"decompile {addr[0]:x}\ndecompile {addr[1]:x}\nbranch {addr[2]+4:x}\nguards {addr[2]+7:x}\n")
    assert "u64(u32(" in str(wide) and ")) << 17" in str(wide),wide
    assert "rdx = rcx" in str(pair) and "return 10" not in str(pair),pair
    assert all("isnan(xmm0.f64)" in str(q) and "ucomisd" in str(q) for q in (pred,guards))
    data,addr=program([bytes.fromhex("66 0f 2e c1 7a 03 75 01 c3 c3")])
    path.write_bytes(data)
    later=query("--branch="+format(addr[0]+6,"x"))
    assert "islessgreater" in str(later) and any(row["rva"]==addr[0] for row in later["lines"]),later
    data,addr=program([bytes.fromhex("48 89 ca b8 0a 00 00 00 c3")])
    path.write_bytes(data)
    reordered=query("--decompile=entry")
    assert "rdx = rcx" in str(reordered) and "return 10" not in str(reordered),reordered

    # The low byte of a wide bitwise instruction depends on the two low
    # input bytes, not on the unrelated high bits left by SETcc.
    for opcode,name in (("09 d0","or"),("21 d0","and"),("31 d0","xor"),("01 d0","add")):
        body=bytes.fromhex("83 f9 16 0f 97 c0 41 83 f8 0d 0f 96 c2 "+opcode+" c3")
        data,_=program([body])
        path.write_bytes(data)
        al,eax,ah,raw,again=session(
            "origin 100f,al\norigin 100f,eax\norigin 100f,ah\nasm 100d 1\norigin 100f,al\n")
        compare_sites={0x1000,0x1006}
        assert al==again and not al["limited"],(al,again)
        assert al["lines"][0]=={"rva":0x100d,"text":name+" eax, edx"},al
        assert raw["lines"]==[{"rva":0x100d,"text":name+" eax, edx"}],raw
        for old in (eax,ah):
            assert [row["rva"] for row in old["lines"]]==[0x100d,0x1003,0x100a],old
            assert "additional operand sources unresolved" in old["scope"],old
        if name=="add":
            assert al==eax,al
        else:
            flags=[row for row in al["lines"] if "flags: cmp" in row["text"]]
            assert {row["rva"] for row in flags}==compare_sites and len(flags)==2,al
            assert any(row["rva"]==0x1000 and row["text"].startswith("lhs:") for row in flags),al
            assert any(row["rva"]==0x1006 and row["text"].startswith("rhs:") for row in flags),al
            assert "unresolved" not in al["scope"],al


    # A swap must read the opposite input before either output is written.
    data,addr=program([bytes.fromhex("48 87 d1 c3"),bytes.fromhex("87 d1 c3"),
                       bytes.fromhex("48 87 d1 48 87 d1 c3"),
                       bytes.fromhex("ba 07 00 00 00 48 87 d1 ba 09 00 00 00 c3"),
                       bytes.fromhex("66 87 d1 c3"),bytes.fromhex("48 87 11 c3")])
    path.write_bytes(data)
    for reg,source in (("rcx","rdx"),("rdx","rcx"),("dl","cl")):
        one=query(f"--origin={addr[0]+3:x},{reg}")
        assert one["lines"][0]["rva"]==addr[0] and ("entry "+source+" ") in str(one),one
    narrowed=query(f"--origin={addr[1]+2:x},rcx")
    assert "zero-extended to 64 bits" in str(narrowed) and "entry edx " in str(narrowed),narrowed
    twice=query(f"--origin={addr[2]+6:x},rcx")
    assert [line["rva"] for line in twice["lines"]]==[addr[2]+3,addr[2]] and "entry rcx " in str(twice),twice
    version=query(f"--origin={addr[3]+13:x},rcx")
    assert [line["rva"] for line in version["lines"]]==[addr[3]+5,addr[3]],version
    for i in (4,5):
        raw=query(f"--origin={addr[i]+3:x},"+("rcx" if i==4 else "rdx"))
        assert len(raw["lines"])==1 and "xchg" in str(raw) and "entry " not in str(raw["lines"]),raw
    assert "partial register write" in str(query(f"--origin={addr[4]+3:x},rcx"))

    # The false select arm keeps one exact byte definition and the other
    # bits from a different instruction. CMP writers and roles stay distinct.
    variants=[
        ("31 c0 39 ca 0f 95 c0 39 da 0f 45 c3", "bits 8..31 from +0x1005: xor eax, eax", "defines bits 0..7"),
        ("b8 ef cd ab 89 b4 7f 39 da 0f 44 c3", "bits 0..7 and 16..31 from +0x1005: mov eax", "defines bits 8..15"),
        ("b8 ef cd ab 89 66 b8 22 11 39 da 0f 45 c3", "bits 16..31 from +0x1005: mov eax", "defines bits 0..15"),
        ("31 c0 88 dc b0 01 39 da 0f 45 c3", None, None),
        ("01 d0 b0 01 39 da 0f 45 c3", None, None),
    ]
    for hex_code,older,later in variants:
        code=bytes.fromhex("bb 00 00 00 00 "+hex_code)
        data,addr=program([code+b"\xc3"])
        path.write_bytes(data)
        ret=addr[0]+len(code)
        full,again=session(f"origin {ret:x},eax\norigin {ret:x},eax\n")
        assert full==again and not full["limited"],(full,again)
        rows=[row["text"] for row in full["lines"]]
        if older:
            assert any("if false:" in text and older in text and later in text for text in rows),full
            assert "unresolved" not in full["scope"],full
        else:
            assert "unresolved" in full["scope"] and not any("defines bits" in text for text in rows),full
        if hex_code==variants[0][0]:
            assert any(row["rva"]==addr[0]+9 and "flags@+0x1007: cmp" in row["text"] for row in full["lines"]),full
            assert any(row["rva"]==addr[0]+12 and row["text"].startswith("flags:") for row in full["lines"]),full
            prefix,tail,explicit,exact,five,six,raw,wide=session(f"origin {ret:x},eax 3\nnext\n"
                f"origin {ret:x},eax 1 3\norigin {ret:x},eax 4\n"
                f"origin {ret:x},eax 5\norigin {ret:x},eax 6\nasm {addr[0]+9:x} 1\norigin {ret:x},rax\n")
            assert prefix["limited"] and prefix["next_skip"]==3 and prefix["lines"]==full["lines"][:3],prefix
            assert not tail["limited"] and tail["lines"]==explicit["lines"]==full["lines"][3:],(tail,explicit)
            assert len(raw["lines"])==1 and raw["lines"][0]["rva"]==addr[0]+9 and not any(
                "defines bits" in row["text"] for row in raw["lines"]),raw
            assert len(tail["lines"])==1 and "flags@+0x1007:" in tail["lines"][0]["text"],tail
            assert exact==five==six==full,(exact,five,six,full)
            assert "unresolved" in wide["scope"] and not any("defines bits" in row["text"] for row in wide["lines"]),wide


if __name__=="__main__":
    with tempfile.TemporaryDirectory() as directory:
        check(Path(sys.argv[1]).resolve(),Path(directory))
