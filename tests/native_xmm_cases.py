"""Win64 register and stack provenance from known instruction boundaries."""
import struct

from test_native_query import image, program
from cli_views import view_args


def check_xmm(path, query, session):
    def install(code):
        body=bytes.fromhex(code)
        path.write_bytes(program([body+b"\xc3"])[0])
        return 0x1000+len(body)

    def sites(answer):
        return [row["rva"] for row in answer["lines"] if not row["text"].startswith("entry ")]

    def source(at,reg):
        return query(f"--origin={at:x},{reg}")

    end=install("0f 28 c2 f3 0f 10 c1 f3 0f 58 c3")
    auto,low,mixed=session("origin 1007,xmm0\norigin 1007,xmm0.f32\norigin 1007,xmm0.f64\n")
    assert auto==low and sites(low)==[0x1003] and "xmm1.f32 (Win64 arg2)" in str(low),low
    assert sites(mixed)==[0x1003,0x1000] and "xmm2[32..63]" in str(mixed),mixed
    assert "xmm2[32..127]" in str(source(0x1007,"xmm0.u128"))
    full=source(end,"xmm0")
    assert sites(full)==[0x1007,0x1003,0x1000] and "xmm2[32..127]" in str(full),full
    # VEX copies the high lanes from the first source, not the old destination.
    end=install("0f 57 c0 c5 ea 10 c1")
    scalar,full=session(f"origin {end:x},xmm0.f32\norigin {end:x},xmm0\n")
    assert sites(scalar)==sites(full)==[0x1003] and scalar["lines"][-1]["text"]=="entry xmm1.f32 (Win64 arg2)",scalar
    assert "xmm2[32..127]" in str(full) and "xmm1.f32" in str(full),full
    for move in ("f2 0f 10 c0","c5 eb 10 c0"):
        install("66 0f ef c0 f2 0f 10 c1 "+move)
        auto=source(0x1008,"xmm0")
        assert auto==source(0x1008,"xmm0.f64") and sites(auto)==[0x1004],auto
    # Low XMM lanes alias YMM, and VZEROUPPER touches no XMM data.
    end=install("c5 ed 57 d2 c5 f8 77")
    zero=source(end,"xmm2")
    assert sites(zero)==[0x1000] and "= 0" in str(zero),zero
    # The old destination is a possible source under a merging writemask.
    end=install("0f 28 c1 62 f1 ed 09 57 c2")
    merged=source(end,"xmm0")
    assert 0x1000 in sites(merged) and "mask value unresolved" in merged["scope"],merged

    data=image()
    struct.pack_into("<II",data,0x98+136,0x20a0,12)
    struct.pack_into("<III",data,0x4a0,0x1000,0x100c,0)
    code=bytes.fromhex("0f 28 c1 f2 0f 10 05 f5 0f 00 00 c3")
    data[0x200:0x200+len(code)]=code
    struct.pack_into("<d",data,0x400,2.5)
    path.write_bytes(data)
    full=source(0x100b,"xmm0")
    assert sites(full)==[0x1003] and "image+0x2000 = 2.5" in str(full) and "64..127" in str(full),full

    end=install("0f 29 4c 24 08 f3 0f 11 54 24 08 0f 57 c9 0f 57 d2 0f 10 44 24 08")
    low,full=session(f"origin {end:x},xmm0.f32\norigin {end:x},xmm0\n")
    assert sites(low)==[0x1011,0x1005] and "xmm2.f32" in str(low),low
    assert sites(full)==[0x1011,0x1005,0x1000] and "xmm1[32..127]" in str(full),full
    end=install("f2 0f 10 44 24 28")
    assert "Win64 arg5 slot" in str(source(end,"xmm0.f64"))

    # RBP may point into an argument. A write after the load must
    # not change the base at the read, even on a one-line page.
    for load,reg in (("f3 0f 10 45 08","xmm0.f32"),("f2 0f 10 45 08","xmm0.f64"),
                     ("f2 48 0f 2a 45 08","xmm0.f64")):
        end=install("48 89 cd "+load+" 48 89 d5")
        arg=source(end,reg)
        assert sites(arg)==[0x1003,0x1000] and "base: mov rbp, rcx" in str(arg),arg
        assert "Win64 arg1" in str(arg) and "stack value unresolved" not in str(arg),arg
        first,second=session(f"origin {end:x},{reg} 1\nnext\n")
        assert first["lines"]+second["lines"]==arg["lines"]
    # Real frame pointers still need the reaching write, or an
    # unresolved slot if the last write was narrower than the load.
    for store,known in (("f2 0f 11 4c 24 08",True),("f3 0f 11 4c 24 08",False)):
        end=install("48 89 e5 "+store+" f2 0f 10 45 08")
        arg=source(end,"xmm0.f64")
        assert "base: mov rbp" not in str(arg),arg
        assert "stack store:" in str(arg) and ("stack value unresolved" in str(arg))!=known,arg
        assert ("entry xmm1.f64" in str(arg))==known and ("entry xmm1.f32" in str(arg))!=known,arg
    # A pointer from a predecessor does not prove the bytes behind it.
    end=install("48 8d 6c 24 18 85 d2 74 01 90 f3 0f 10 45 00")
    branch=source(end,"xmm0.f32")
    assert "unresolved" in branch["scope"] and "stack store:" not in str(branch),branch

    # A dynamic SUB invalidates pre-allocation coordinates. Local writes
    # after the adjustment still have an exact relation to a new base.
    end=install("48 29 c4 48 8d 6c 24 18 f2 0f 11 54 24 20 f2 0f 10 45 08")
    local=source(end,"xmm0.f64")
    assert sites(local)==[0x100e,0x1008] and "entry xmm2.f64" in str(local),local
    end=install("48 29 c4 48 8d 6c 24 18 f2 0f 10 45 10")
    dynamic=source(end,"xmm0.f64")
    assert "arg5" not in str(dynamic) and "unresolved" in dynamic["scope"],dynamic

    # RAX contains the allocation size. The caller reaches the same
    # incoming slot after both PUSHes and the page walk. A helper that
    # fails to restore RAX or mutates the page does not prove the slot.
    probe=bytes.fromhex("51 50 48 3d 00100000 48 8d 4c 24 18 72 19 48 81 e9 00100000 "
                        "48 83 09 00 48 2d 00100000 48 3d 00100000 77 e7 "
                        "48 29 c1 48 83 09 00 58 59 c3")
    for extra,size in (("",0x1020),("56",0x1018)):
        head=bytes.fromhex("55 b8")+struct.pack("<I",size)+bytes.fromhex(extra)
        head+=b"\xe8"+struct.pack("<i",0x1000-(0x1040+len(head)+5))
        head+=bytes.fromhex("48 29 c4 48 8d ac 24 80000000 f2 0f 10 85 d00f0000")
        tail=bytes.fromhex("48 81 c4")+struct.pack("<I",size)+bytes.fromhex(("5e" if extra else "")+" 5d c3")
        for which,byte in ((0,0),(-3,0x5a),(25,1),(14,0x1a)):
            helper=bytearray(probe)
            if which: helper[which]=byte
            data,entries=program([bytes(helper),head+tail])
            assert entries==[0x1000,0x1040]
            path.write_bytes(data)
            value=source(0x1040+len(head),"xmm0.f64")
            assert ("Win64 arg5 slot" in str(value))==(which==0),value
            assert ("unresolved" in value["scope"])==(which!=0),value

    # A volatile register is preserved only at the actual probe. The
    # frame bias, pushes, allocation and XMM save must match UNWIND_INFO.
    for save in (False, True):
        body=bytes.fromhex("55 b8 20100000 e8 b5ffffff 48 29 c4 48 8d ac 24 80000000")
        if save:
            body+=bytes.fromhex("0f 29 75 00")
        at=0x1040+len(body)
        tail=bytes.fromhex(("0f 28 75 00 " if save else "")+"48 81 c4 20100000 5d c3")
        data,entries=program([probe,body+tail])
        assert entries==[0x1000,0x1040]
        info=bytearray([1,len(body),6 if save else 4,0x85])
        if save:
            info+=bytes.fromhex("1a68 0800")
        info+=bytes.fromhex("1603 0e01 0402 0150")
        hdr=0x98+240+40
        size,rva,raw,records=struct.unpack_from("<IIII",data,hdr+8)
        struct.pack_into("<III",data,hdr+8,size+len(info),rva,raw+len(info))
        struct.pack_into("<I",data,records+20,rva+size)
        for wrong in (None,3,len(info)-1,len(info)-4,6 if save else 4):
            change=info.copy()
            if wrong is not None:
                change[wrong]^=0x10
            path.write_bytes(data+change)
            arg=source(at,"rcx")
            assert ("entry rcx" in str(arg))==(wrong is None),(save,wrong,arg)
            if wrong is None:
                assert "Win64 arg1" in str(arg),arg
            else:
                assert "unresolved" in arg["scope"],arg

    end=install("85 c9 74 06 f2 0f 10 c1 eb 04 f2 0f 10 c2")
    whole=source(end,"xmm0.f64")
    assert {0x1004,0x100a}.issubset(sites(whole)) and "unresolved" not in whole["scope"],whole
    pages=session(f"origin {end:x},xmm0.f64 2\nnext\n")
    assert pages[0]["lines"]+pages[1]["lines"]==whole["lines"]
    caller=bytes.fromhex("0f 28 c1 e8 08 00 00 00 c3")
    for callee,expected in (("b8 07 00 00 00 c3",[0x1000]),("66 0f 57 c0 c3",[0x1003,0x1010])):
        path.write_bytes(program([caller,bytes.fromhex(callee)])[0])
        result=source(0x1008,"xmm0.f64")
        assert sites(result)==expected and "unresolved" not in result["scope"],result
    path.write_bytes(program([caller,bytes.fromhex("f2 0f 10 c2 0f 57 d2 c3")])[0])
    result=source(0x1008,"xmm0.f64")
    assert sites(result)==[0x1003,0x1010] and "entry xmm2.f64 (Win64 arg3)" in str(result),result
    end=install("0f 28 f1 ff d0")
    volatile,saved=session(f"origin {end:x},xmm0.f64\norigin {end:x},xmm6.f64\n")
    assert "callee result unresolved" in volatile["scope"] and "assumes Win64 callee-save" in saved["scope"]
    end=install("0f c6 c1 1b")
    shuffled=source(end,"xmm0")
    assert "xmm0[64..127], xmm1.f64" in str(shuffled) and "unresolved" not in shuffled["scope"],shuffled
    # PSHUFB uses a runtime permutation, unlike SHUFPS with an immediate.
    end=install("66 0f 38 00 c1")
    assert "vector inputs unresolved" in source(end,"xmm0")["scope"]
    # A long unrolled sum retains both original endpoints and the initial
    # definition. A different instruction in the middle starts a new run.
    end=install("0f 57 c0 "+"f2 0f 58 c1 "*3072+"f2 0f 5c c2 "+"f2 0f 58 c1 "*10)
    answer=source(end,"xmm0.f64")
    assert "3072 consecutive, first +0x1003" in str(answer) and "10 consecutive" in str(answer),answer
    assert "subsd" in str(answer) and "xorps" in str(answer) and "unresolved" not in answer["scope"],answer
    assert len(answer["lines"])==5 and sites(answer)[0]==end-4,answer
    # Imm 0xfd selects dword 1. The original low dword comes from
    # the pre-write XMM version, even though it aliases the destination.
    from test_native_elf import image as elf_image
    for encoding, accepted in (
        ("66 0f 6e cf c4 e3 71 22 ca fd c3", True),
        ("66 0f 6e cf c4 e3 71 22 0f 01 c3", False),
        ("66 0f 6e cf 66 0f 3a 22 ca 01 c3", False),
    ):
        code = bytes.fromhex(encoding)
        data = elf_image(0)
        struct.pack_into("<Q", data, 24, 0)
        for off in (0x400, 0x500):
            struct.pack_into("<Q", data, off+40, len(code))
        data[0x200:0x200+len(code)] = code
        path.write_bytes(data)
        ip = 0x1000+len(code)-1
        low, pair, full = session("".join(
            f"origin {ip:x},xmm1.{lanes}\n" for lanes in ("f32", "f64", "u128")))
        if accepted:
            assert "entry edi" in str(low) and "entry edx" not in str(low), low
            assert "entry edi" in str(pair) and "entry edx" in str(pair), pair
            assert "xmm1[64..127] = 0" in str(full), full
        else:
            for value in (low, pair, full):
                assert sites(value) == [0x1004] and "vector inputs unresolved" in value["scope"], value



def check_float_returns(path,query,session):
    positive=[
        ("f2 0f 59 c1 f2 0f 58 c2","arg1 * arg2 + arg3"),
        ("c4 e2 e9 99 c1","fma(arg1, arg2, arg3)"),
        ("c4 e2 f1 a9 c2","fma(arg2, arg1, arg3)"),
        ("c4 e2 f1 b9 c2","fma(arg2, arg3, arg1)"),
        ("c4 e2 e9 9b c1","fmsub(arg1, arg2, arg3)"),
        ("c4 e2 71 b9 c2","fmaf(arg2, arg3, arg1)"),
        ("c5 f3 5e ca c5 fb 5e c1","arg1 / (arg2 / arg3)"),
        ("f3 0f 58 c1 f3 0f 5a c0","f64(f32(arg1) + f32(arg2))"),
        ("89 c9 c4 e1 fb 2a c1","f64(u32(arg1))"),
        ("c5 fb 10 01 c5 fb 58 c1","f64[arg1] + arg2"),
        ("f3 0f 5d c1","minss(arg1, arg2)"),
        ("f2 0f 5f c1","maxsd(arg1, arg2)"),
        ("f2 0f 51 c1","sqrtsd(arg2)"),
        ("c5 f2 51 c2","sqrtss(arg3)"),
    ]
    keep_body=[
        "f2 0f 10 01 f2 0f 58 c0",  # Same loaded value used twice
        "f2 0f 10 01 f2 0f 10 02",  # First read would disappear
        "f3 0f 10 01 f2 0f 58 02",  # Incompatible lane widths
        "f2 0f 11 09 f2 0f 58 c1",  # Observable store
        "f2 0f 58 c1 b8 01 00 00 00",  # Independent RAX result
        "62 f1 f7 09 58 c2",  # Merge-masked operation
        "f2 0f 5e d9 f2 0f 10 c2",  # Discarded FP operation can still raise
        "0f 5a c1",  # Both input lanes can raise conversion exceptions
    ]
    bodies=[bytes.fromhex(code)+b"\xc3" for code in [p[0] for p in positive]+keep_body]
    data,entries=program(bodies)
    path.write_bytes(data)
    views=session("".join(f"explain detail=full {ip:x}\n" for ip in entries))
    for view,(_,expression) in zip(views,positive):
        assert "XMM0.f" in view["scope"] and "return "+expression+";" in str(view["lines"]),view
    for view in views[len(positive):]:
        assert "XMM0.f" not in view["scope"],view

    # Multiple reads retain instruction order, including repeated reads
    # of the same address. A later arithmetic step keeps its own precision.
    # Reusing a computed operand must not duplicate either load, repeat
    # the add, or simplify x-x (infinity and NaNs) to a constant.
    bodies = ["f2 0f 10 01 f2 0f 58 02", "f2 0f 10 01 f2 0f 5c 01",
              "f3 0f 10 41 04 f3 0f 59 01 f3 0f 58 02", "48 8b 01 f2 0f 10 40 08",
              "f2 0f 10 01 f2 0f 58 02 f2 0f 5c c0"]
    data, entries = program([bytes.fromhex(code)+b"\xc3" for code in bodies])
    path.write_bytes(data)
    results = session("".join(f"explain detail=full {e:x}\n" for e in entries))
    expected = ["v1 = f64[arg1];\nreturn v1 + f64[arg2];",
                "v1 = f64[arg1];\nreturn v1 - f64[arg1];",
                "a=f32[arg1 + 4];\na*=f32[arg1];\nreturn a + f32[arg2];",
                "v1 = mem64[arg1];\nreturn f64[v1 + 8];",
                "v1 = f64[arg1];\nv2 = v1 + f64[arg2];\nreturn v2 - v2;"]
    for answer, want in zip(results, expected):
        assert "XMM0.f" in answer["scope"] and answer["lines"][0]["text"] == want,answer
    first, second, whole = session("explain 1000 1\nnext\nexplain 1000\n")
    assert first["lines"][0]["rva"] == 0x1000 and second["lines"][0]["rva"] == 0x1004
    assert first["lines"][0]["text"]+"\n"+second["lines"][0]["text"] == whole["lines"][0]["text"]

    entry = entries[2]
    view = query(f"--explain={entry:x}", "--detail=full", "--source-map")
    assert view["lines"] == [{"rva": entry, "text": expected[2],
                              "src": [[entry], [entry + 5], [entry + 9, entry + 13]]}], view
    entry = entries[-1]
    for command in ("explain", "explain detail=full"):
        view = query(*view_args(command, f"{entry:x}"), "--source-map")
        text = expected[-1].replace(";", "") if command == "explain" else expected[-1]
        assert view["lines"] == [{"rva": entry, "text": text,
                                  "src": [[entry], [entry + 4], [entry + 8, entry + 12]]}], view

    # A finite constant may still be a loader-written slot. An origin query
    # can inspect its file bytes, but the return expression must preserve the load.
    data=image()
    code=bytes.fromhex("f2 0f 58 05 f8 0f 00 00 c3")
    data[0x200:0x200+len(code)]=code
    struct.pack_into("<d",data,0x400,-0.0)
    for kind in ("fixed","iat","reloc"):
        case=data.copy()
        if kind=="iat":
            struct.pack_into("<II",case,0x98+112+12*8,0x2000,8)
        if kind=="reloc":
            struct.pack_into("<II",case,0x98+112+5*8,0x20b0,12)
            struct.pack_into("<IIHH",case,0x4b0,0x2000,12,0xa004,0)
        path.write_bytes(case)
        answer=query("--explain=1000", "--detail=full")
        expected="-0.0" if kind=="fixed" else "f64[image+0x2000]"
        assert "return arg1 + "+expected+";" in str(answer["lines"]),answer

    # A vector aggregate can occupy several input registers. All export
    # spellings of that RVA must agree, including its plain alternate name.
    for decorated,vector in [(b"quote@@40",True),(b"?quote@@YQMUBand@@M@Z",True),
                             (b"?quote@Band@@QEBQMUBand@@M@Z",True),(b"?quote@@YAMMMM@Z",False)]:
        data=image()
        data[0x200:0x209]=bytes.fromhex("f3 0f 58 c1 f3 0f 59 c2 c3")
        struct.pack_into("<II",data,0x98+112,0x2020,0x40)
        struct.pack_into("<IIIIII",data,0x430,1,1,2,0x2080,0x2088,0x2090)
        struct.pack_into("<I",data,0x480,0x1000)
        at=0x4a0
        for i,name in enumerate(sorted((b"alias",decorated))):
            struct.pack_into("<I",data,0x488+4*i,0x2000+at-0x400)
            data[at:at+len(name)+1]=name+b"\0"
            at+=len(name)+1
        path.write_bytes(data)
        direct,alias,translated,origin=session("explain 1000\nexplain alias\nexplain detail=full alias\norigin 1008,xmm0.f32\n")
        assert direct==alias,direct
        assert ("XMM0.f32 low lane" in translated["scope"])!=vector,translated
        if vector: assert "Win64 arguments" not in direct["scope"],direct
        assert ("Win64 arg" in str(origin))!=vector,origin
