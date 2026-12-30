"""Proofs over ordinary compiler idioms. No fixture is executed."""

import struct
import sys
import tempfile
from pathlib import Path
from test_native_origin_joins import session, program, elf_image, text


def write_fixture(path, body):
    if path.suffix == ".dll":
        data, starts = program([body])
        assert starts == [0x1000]
    else:
        data = elf_image(0)
        struct.pack_into("<Q",data,24,0)
        struct.pack_into("<Q",data,64+56+8,0x1000)
        struct.pack_into("<QQ",data,64+56+32,len(body),len(body))
        struct.pack_into("<QQ",data,0x700+64+24,0x1000,len(body))
        for sym, section in ((0x400,3),(0x500,4)):
            struct.pack_into("<Q",data,sym+40,len(body))
            struct.pack_into("<Q",data,0x700+64*section+32,2*24)
        data += bytes(0x1000-len(data)) + body
    path.write_bytes(data)

def origins(exe,path):
    pe=path.suffix==".dll"
    src="rcx" if pe else "rdi"
    move="4889c8" if pe else "4889f8"
    for count in (127,128,129,256,513):
        code=bytes.fromhex(move)+b"".join(bytes((0x48,0x83,0xc0,i%13+1)) for i in range(count-1))+b"\xc3"
        write_fixture(path,code)
        ip=0x1000+len(code)-1
        for compact in (True,False):
            complete,=session(exe,path,f"origin {ip:x},rax {max(256,count)}",compact=compact)
            assert len(text(complete))==count and not complete["limited"],complete
            assert "entry "+src in text(complete)[-1] and "unresolved" not in complete["scope"],complete
            assert [line["rva"] for line in complete["lines"]]==list(range(ip-4,0x1000,-4))+[0x1000]
    for writes,low,high,source,arg in (
        ("88d0","0..7","8..63","dl",2 if pe else 3),
        ("88d4","8..15","0..7,16..63","dl",2 if pe else 3),
        ("88d0 664489c0","0..15","16..63","r8w",3 if pe else 5)
    ):
        code=bytes.fromhex(move+writes+"c3")
        write_fixture(path,code)
        ip=0x1000+len(code)-1
        value,brief,full=session(exe,path,f"origin {ip:x},rax","explain 1000","explain detail=full 1000")
        assert "bits "+low in text(value)[0] and "bits "+high in str(value),value
        assert "entry "+src in str(value) and "entry "+source in str(value),value
        assert f"arg{arg}" in str(brief) and text(brief)[0]+";" in str(full),(brief,full)
        if source=="r8w":
            assert "entry dl" not in str(value) and "mov al" not in str(value),value
            assert "u16(" in str(brief) and ("arg2" if pe else "arg3") not in str(brief),brief


def joined_operands(exe,path):
    # Keep alternatives ahead of their local operands. The same
    # register on sibling arms can have distinct incoming values.
    for body,positions,owners in (
        ("85c9 7409 89da 83e23c 89d0 eb07 89ca 83e21c 89d0 c3",
         [9,18,6,4,15,13],[9,9,18,18]),
        ("85c9 740f 4889fa 4863c6 0fb60402 83e03e eb05 b805000000 c3",
         [14,19,10,4,7],[14,14,14]),
        # On the second arm EDX is an entry value. Neither the first
        # arm's temporary nor the masked EAX influences this write.
        ("85c9 7409 89da 83e23c 89d0 eb07 89d0 83e004 89d0 c3",
         [9,18,6,4],[9,9]),
    ):
        code=bytes.fromhex(body)
        write_fixture(path,code)
        cmd=f"origin {0xfff+len(code):x},eax"
        for compact in (True,False):
            cold,_,direct,*pages,whole=session(exe,path,cmd,"explain 1000",cmd+" 2",
                *(cmd+f" 2 {n}" for n in range(2,len(positions),2)),cmd,compact=compact)
            rows=cold["lines"]
            assert [r["rva"]-0x1000 for r in rows]==positions,cold
            assert direct["lines"]+[r for page in pages for r in page["lines"]]==whole["lines"]==rows,cold
            for r,at in zip(rows[2:],owners):
                assert r["text"].startswith(f"via +0x{0x1000+at:x}: "),cold
            if len(rows)==5:
                assert "base: mov rdx, rdi" in text(cold)[3] and "index: movsxd" in text(cold)[4],cold
            if len(rows)==4:
                assert "entry edx" in text(cold)[1],cold

    # A shared RET uses the integer result, not every register
    # written on its incoming arms. Keep ESI's two requested writers.
    code=bytes.fromhex("85c9 7409 89da 83e23c 89d6 eb07 89ca 83e21c 89d6 c3")
    write_fixture(path,code)
    for compact in (False,True):
        row,=session(exe,path,f"origin {0xfff+len(code):x},esi",compact=compact)
        assert [r["rva"]-0x1000 for r in row["lines"]]==[9,18],row
        assert "additional sources unresolved" not in row.get("scope",""),row


def joined_read(exe,path):
    # EDX is read by ADD and killed again before EAX is assigned.
    # Accept a unique prior definition or a genuine invocation input.
    for initial, expected in (
        ("ba07000000", "mov edx, 0x07"),
        ("", "entry edx"),
        ("ba07000000 b208", None),
        ("ba07000000 ffd3", None),
        ("ba07000000 4585c0 7405 ba06000000", None),
    ):
        code=bytes.fromhex(initial+" 85c9 740a 31f6 01d6 31d2 89f0 eb05 b80a000000 c3")
        write_fixture(path,code)
        cmd=f"origin {0xfff+len(code):x},eax"
        whole,first,last,again=session(exe,path,cmd,cmd+" 3",cmd+" 3 3",cmd)
        rows=whole["lines"]
        assert len(rows)==5 and rows==first["lines"]+last["lines"]==again["lines"],whole
        assert "lhs: xor esi, esi" in rows[-2]["text"],whole
        rhs=rows[-1]
        if expected:
            assert rhs["rva"]==0x1000 and "rhs: "+expected in rhs["text"],whole
        else:
            assert "rhs: edx (source unresolved)" in rhs["text"],whole
        assert ("additional sources unresolved" in whole.get("scope",""))==(expected is None),whole


def queried_continuation(exe,path):
    # Both functions use ESI at the queried store and kill it after.
    # A fork on the way to the store, or a use behind the cursor,
    # must not decide if this particular use needs operand provenance.
    from test_native_switch_forms import fixture as dispatch
    prefix = bytes.fromhex("85c9 7409 89da 83e23c 89d6 eb07 89ca 83e21c 89d6")
    for test in ("4585c9 7427", ""):
        before = prefix + bytes.fromhex(test)
        body = before + bytes.fromhex("8937 90 be09000000 89c9 83f902")
        body += bytes([0x77, 0x40-len(body)-2]) + bytes.fromhex("4c8d05")
        body += struct.pack("<i", 0x1000-len(body)-4) + bytes.fromhex("49630488 4c01c0 ffe0")
        data = dispatch(body)
        struct.pack_into("<iii", data, 0x400, -0xfb8, -0xfb0, -0xfa8)
        path.write_bytes(data)
        ip = 0x1000 + len(before)
        live, dead, reset, table = session(exe, path, f"origin {ip:x},esi", f"origin {ip+2:x},esi",
            f"origin {ip+3:x},esi", f"explain {0x1000+len(body)-2:x}[*] 32")
        assert [r["rva"]-0x1000 for r in live["lines"]]==[9,18,6,4,15,13],live
        for row in (dead,reset):
            assert [r["rva"]-0x1000 for r in row["lines"]]==[9,18],row
        assert len(table["lines"])==3,table


def vectors(exe,path):
    pe=path.suffix==".dll"
    mask="c5f892c9" if pe else "c5f892cf"
    src="ecx" if pe else "edi"
    def scan(code):
        body=bytes.fromhex(code+" c3")
        write_fixture(path,body)
        result,=session(exe,path,f"origin {0x1000+len(body)-1:x},rax")
        return text(result)
    for mode,data in (("89 6fc1","xmm1.lo32"),("09 6fc1","xmm0.lo32, xmm1.lo32"),("89 6fc0","xmm0.lo32")):
        rows=scan(mask+" 62f17e"+mode+" c5f97ec0")
        assert rows[-1]=="entry "+data,rows
        assert "writemask: kmovw k1, "+src in rows and "mask input: entry "+src in str(rows),rows
    rows=scan(mask+" c5f892ca 62f17e896fc1 c5f97ec0")
    assert "mask input: entry edx" in str(rows) and "mask input: entry "+src not in str(rows),rows
    rows=scan(mask+" 89d1 c5f892d2 62f17e896fc1 c5f97ec0")
    assert "mask input: entry "+src in str(rows),rows
    rows=scan("31c9 c5f892c9 62f17e896fc1 c5f97ec0")
    assert "xmm0.lo32 = 0" in str(rows) and "entry xmm" not in str(rows),rows
    rows=scan("c5f447c9 62f17e096fc1 c5f97ec0")
    assert rows[-1]=="entry xmm0.lo32",rows
    rows=scan("c5f446c9 62f17e096fc1 c5f97ec0")
    assert rows[-1]=="entry xmm1.lo32",rows
    rows=scan("c5f446ca 62f17e096fc1 c5f97ec0")
    assert rows[-1]=="entry xmm0.lo32, xmm1.lo32",rows
    insert="c4e37922c1" if pe else "c4e37922c7"
    for lane in ("01","00"):
        rows=scan(insert+lane+" c5f8c6c855 f30f2cc1")
        assert "vpinsrd" in str(rows) and "xmm0[32..63]" in str(rows),rows
        assert ("value: entry "+src in str(rows))==(lane=="01"),rows
        assert ("entry xmm0[32..63]" in str(rows))==(lane=="00"),rows


def guarded(first, first_cc, second, second_cc):
    # Both guards jump over the only nonzero assignment.
    a, b=bytes.fromhex(first), bytes.fromhex(second)
    body=(bytes.fromhex("31c0")+a+bytes([first_cc,len(b)+7])+b+
          bytes([second_cc,5])+bytes.fromhex("b8 7f000000 c3"))
    return body,0x1000+len(body)-8

def branches(exe,path):
    pe=path.suffix==".dll"
    cmp="83f9" if pe else "83ff"
    test="f7c1" if pe else "f7c7"
    masked="4189c8 4183e003" if pe else "4189f8 4183e003"
    selected=("4189c8" if pe else "4189f8")+" 4183e007 4183f804"
    byte=("440fb6c1" if pe else "440fb6c7")+" 4183f804"
    literal="ba05000000 "+("39d1" if pe else "39d7")
    for first,j1,second,j2,dead in (
        (cmp+"05",0x7d,cmp+"0a",0x7c,True),
        (cmp+"05",0x7d,cmp+"04",0x7c,False),
        (cmp+"00",0x7d,cmp+"7f",0x77,True),
        (masked,0x75,test+"01000000",0x74,True),
        (masked,0x75,test+"04000000",0x74,False),
        (selected,0x72,test+"04000000",0x75,True),
        (selected,0x72,test+"02000000",0x75,False),
        (byte,0x73,test+"fc000000",0x74,True),
        (byte,0x73,test+"00010000",0x74,False),
        (literal,0x7d,cmp+"0a",0x7c,True),
        (cmp+"55",0x74,cmp+"55",0x75,True),
        (test+"03000000",0x74,test+"03000000",0x75,True),
        (cmp+"05",0x7d,("89d1 " if pe else "89d7 ")+cmp+"0a",0x7c,False),
        (cmp+"05",0x7d,"803901" if pe else "803f01",0x7c,False),
        (cmp+"05",0x7d,"83fa0a",0x7c,False)
    ):
        code,ip=guarded(first,j1,second,j2)
        write_fixture(path,code)
        guards,branch,brief,full=session(exe,path,f"guards {ip+2:x}",f"branch {ip:x}",
                                         "explain 1000","explain detail=full 1000",compact=True)
        assert ("impossible edge" in str(guards))==dead,(code,guards)
        assert ("always taken" in str(branch))==dead,(code,branch)
        assert (text(brief)==["return 0"])==dead,(code,brief)
        assert ("return 0;" in str(full))==dead,(code,full)
        if second.startswith("80"):
            assert "mem8[" in str(brief) and "mem8[" in str(full),(brief,full)

    # Each pair of conditions can hold, but the three together
    # exclude the final assignment. Keep signed and unsigned bounds
    # separate. A different source or an independent load survives.
    for group,dead in (
        ([(cmp+"05",0x72),("",0x74),("",0x77)],True),
        ([(cmp+"05",0x72),("89d2",0x74),("89d2",0x77)],True),
        ([(cmp+"05",0x72),("85d2",0x74),("",0x7f)],False),
        ([(cmp+"03",0x72),(cmp+"05",0x77),(test+"07000000",0x75)],True),
        ([(cmp+"05",0x7d),(cmp+"0a",0x73),(cmp+"06",0x72)],True),
        ([(cmp+"05",0x7d),(cmp+"0a",0x73),(cmp+"04",0x72)],False),
        ([(cmp+"05",0x7d),(cmp+"0a",0x73),(("89d1 " if pe else "89d7 ")+cmp+"06",0x72)],False),
        ([(cmp+"05",0x7d),(cmp+"0a",0x73),("803906" if pe else "803f06",0x72)],False),
    ):
        parts=[bytes.fromhex(ins)+bytes([jump]) for ins,jump in group]
        code=bytes.fromhex("31c0")
        for i,part in enumerate(parts):
            code+=part+bytes([5+sum(len(item)+1 for item in parts[i+1:])])
        ip=0x1000+len(code)-2
        write_fixture(path,code+bytes.fromhex("b87f000000 c3"))
        guards,branch,short,full=session(exe,path,f"guards {ip+2:x}",f"branch {ip:x}",
                                        "explain 1000","explain detail=full 1000",compact=True)
        assert ("impossible edge" in str(guards))==dead,(group,guards)
        assert ("always taken" in str(branch))==dead,(group,branch)
        assert (text(short)==["return 0"])==dead,(group,short)
        assert ("return 0;" in str(full))==dead,(group,full)
        if dead:
            assert text(branch)[0].count("fall-through")==2,branch


def indices(exe,path):
    access="8b449108 c3"
    for prefix,offset in (
        ("31d2 83fa05 7405 ba03000000",20),  # contradictory taken edge
        ("31d2 83fa00 7505 ba03000000",20),
        ("31d2 83fa00 7405 ba03000000",8),   # dead alternate writer
        ("31d2 b205",28),("31d2 66ba0500",28),("31d2 b601",1032),
        ("85c0 7402 31d2 b205",None),         # an entry can skip the clear
    ):
        write_fixture(path,bytes.fromhex(prefix+access))
        fields,brief,listing=session(exe,path,"fields 1000","explain 1000","asm func:1000")
        assert "rdx*4" in str(listing),listing
        if offset is None:
            assert "rdx*4" in str(fields),fields
        else:
            assert text(fields)==[f"arg1+0x{offset:x} read32"],(prefix,fields)
            assert text(brief)==[f"return mem32[arg1 + {offset}]"],(prefix,brief)


def products(exe,path):
    # Keep machine evidence, including the register supplying the
    # dividend. Perturb the multiplier without changing the CFG.
    for width,body in (
        (64,"48b89324499224499224 48f7e1 4829d1 48d1e9 488d040a 48c1e802 c3"),
        (32,"b825499224 f7e1 2bca d1e9 8d040a c1e802 c3")
    ):
        for changed in (False,True):
            code=bytearray.fromhex(body)
            if changed:
                code[2 if width==64 else 1]-=1
            write_fixture(path,code)
            reg="rax" if width==64 else "eax"
            origin,brief,full=session(exe,path,f"origin {0x1000+len(code)-1:x},{reg}",
                                      "explain 1000","explain detail=full 1000")
            for result in (origin,brief,full):
                assert (" / 7" in str(result))!=changed,result
            if not changed:
                abi="Win64 arg1" if path.suffix==".dll" else "SysV integer arg4"
                assert "high product" in str(origin) and abi in str(origin),origin
                assert "unresolved" not in origin["scope"] and text(brief)[0][7:] in text(origin)[0],origin

        # A dead arithmetic result and a multi-byte NOP do not feed
        # either use of the original dividend. A load can still fault.
        prefix=bytes.fromhex("41b807000000 0f1f00")
        data=prefix+bytes.fromhex(body)
        write_fixture(path,data)
        pc=0x1000+len(data)-1
        for compact in (False,True):
            commands=(f"origin {pc:x},{reg} 64","explain 1000",f"origin {pc:x},eax 64")
            full,brief,narrow=session(exe,path,*commands,compact=compact)
            assert text(brief)[0][7:] in text(full)[0] and " / 7" in text(full)[0],full
            assert len(text(full))==7 and all("r8" not in line and "nop" not in line for line in text(full)),full
            assert abi in text(full)[-1] and text(full)[4].endswith("(high product)"),full
            assert ("u32(u64(" in text(narrow)[0])==(width==64),narrow
            assert session(exe,path,*reversed(commands),compact=compact)[::-1]==[full,brief,narrow]
            small,=session(exe,path,f"origin {pc:x},{reg} 2",compact=compact)
            assert text(small)==text(full)[:2],(small,full)
        # The result and its explanation share the same live definitions.
        # A second chain can be scheduled anywhere after the high product.
        parts=body.split()
        def interleaved(index,gap):
            data=bytes.fromhex(" ".join(parts[:index]+[gap]+parts[index:]))
            write_fixture(path,data)
            pc=0x1000+len(data)-1
            return session(exe,path,f"origin {pc:x},{reg} 64","explain 1000","explain detail=full 1000")
        for i in range(2,len(parts)):
            rows,short,full=interleaved(i,"41b908000000 0f1f4000 458d4901")
            assert len(text(rows))==7 and abi in text(rows)[-1] and "high product" in text(rows)[4],rows
            assert text(short)[0][7:] in text(rows)[0],(rows,short)
            for view in (rows,short,full):
                assert " / 7" in str(view) and "r9" not in str(view),view
        # A real read can fault. A partial write, clobber, or another
        # externally observable output cannot be discarded as a gap.
        for gap in ("448b08","448908","6689ca","89ca","4101d1 4401ca","bb04000000"):
            for row in interleaved(2,gap):
                assert " / 7" not in str(row),(gap,row)

        for prefix in ("448b00", "4883ec20", "4c01c1", "6689c1"):
            data=bytes.fromhex(prefix+body)
            write_fixture(path,data)
            rows,=session(exe,path,f"origin {0x1000+len(data)-1:x},{reg}")
            assert " / 7" not in text(rows)[0],(prefix,rows)


def fanin(count,frame,damage=None):
    store=bytes.fromhex("48c745f8" if frame else "48c7442410")
    load=bytes.fromhex("488b45f8" if frame else "488b442410")
    code=bytearray.fromhex("55 4889e5 4883ec20" if frame else "4883ec28")
    sites=[]
    jumps=[]
    for i in range(count+1):
        if i<count:
            code+=bytes((0x83,0xf9,i,0x75,len(store)+9))
        sites.append(0x1000+len(code))
        if damage=="partial" and i==count//2:
            code+=b"\x90"+store[1:]
        else:
            code+=store
        code+=struct.pack("<I",0xbeef if i==count else i+0x1000)
        if i<count:
            code+=bytes.fromhex("e9 00000000")
            jumps.append(len(code))
    for end in jumps:
        struct.pack_into("<i",code,end-4,len(code)-end)
    at=0x1000+len(code)
    code+=load
    code+=bytes.fromhex("4883c420 5d c3" if frame else "4883c428 c3")
    return code,at,sites

def stack(exe,path):
    for frame in (False,True):
        mem="mem64[rbp-8]" if frame else "mem64[rsp+16]"
        for damage in (None,"partial"):
            body,ip,sites=fanin(100,frame,damage)
            write_fixture(path,body)
            reg=f"origin {0x1000+len(body)-1:x},rax"
            direct=f"origin {ip:x},{mem} 4096"
            for compact in (True,False):
                value,slot=session(exe,path,reg+" 4096",direct,compact=compact)
                if damage:
                    assert not text(slot) and "unresolved" in slot["scope"],slot
                    assert "stack store:" not in str(value),value
                    continue
                prefix=[ip,0x1001] if frame else [ip]
                assert [line["rva"] for line in value["lines"]]==prefix+sites,value
                if frame:
                    assert text(value)[1]=="base: mov rbp, rsp",value
                assert [line["rva"] for line in slot["lines"]]==sites,slot
                assert text(slot)==[f"u64(0x{i+0x1000:x})" for i in range(100)]+["u64(0xbeef)"],slot
                assert "101 possible stores" in text(value)[0] and "partial" not in value["scope"],value
                first,second,third=session(exe,path,reg+" 50","next","next",compact=compact)
                assert first["lines"]+second["lines"]+third["lines"]==value["lines"]
                assert not third["limited"]


def jmpabs(exe,path):
    for prefix in (0,1,2,4,8,0x10,0x20,0x40,0x77):
        body=bytes.fromhex(f"55 d5{prefix:02x}a1 1010004001000000 0f0b c3")
        data,starts=program([body,b"\xc3"])
        assert starts[1]==0x1010
        path.write_bytes(data)
        assembly,refs,calls,brief=session(exe,path,"asm func:entry","xref 1010","calls entry","explain entry")
        assert not text(calls),calls
        assert text(assembly)==text(brief),(assembly,brief)
        if prefix:
            assert text(assembly)==["push rbp"] and "invalid" in assembly["scope"],assembly
            assert not text(refs) and "invalid" in calls["scope"],(refs,calls)
        else:
            assert text(assembly)[-1]=="jmpabs 0x140001010",assembly
            assert text(refs)==["jump"] and refs["lines"][0]["rva"]==0x1001,refs


if __name__=="__main__":
    exe=Path(sys.argv[1]).resolve()
    with tempfile.TemporaryDirectory() as directory:
        pe=Path(directory)/"data.dll"
        for path in (pe,pe.with_suffix(".so")):
            origins(exe,path)
            joined_operands(exe,path)
            joined_read(exe,path)
            vectors(exe,path)
            products(exe,path)
            branches(exe,path)
        queried_continuation(exe,pe)
        stack(exe,pe)
        jmpabs(exe,pe)
        indices(exe,pe)
    print("[PASS] register and stack provenance, branch intersections, vector lanes and APX transfers")
