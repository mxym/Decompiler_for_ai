"""Win64 register and stack provenance from known instruction boundaries."""
import struct

from test_native_query import image, program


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

    end=install("85 c9 74 06 f2 0f 10 c1 eb 04 f2 0f 10 c2")
    whole=source(end,"xmm0.f64")
    assert {0x1004,0x100a}.issubset(sites(whole)) and "unresolved" not in whole["scope"],whole
    pages=session(f"origin {end:x},xmm0.f64 2\nnext\n")
    assert pages[0]["lines"]+pages[1]["lines"]==whole["lines"]
    caller=bytes.fromhex("0f 28 c1 e8 08 00 00 00 c3")
    for callee,expected in (("b8 07 00 00 00 c3",[0x1000]),("66 0f 57 c0 c3",[0x1003])):
        path.write_bytes(program([caller,bytes.fromhex(callee)])[0])
        result=source(0x1008,"xmm0.f64")
        assert sites(result)==expected and "unresolved" not in result["scope"],result
    end=install("0f 28 f1 ff d0")
    volatile,saved=session(f"origin {end:x},xmm0.f64\norigin {end:x},xmm6.f64\n")
    assert "callee result unresolved" in volatile["scope"] and "assumes Win64 callee-save" in saved["scope"]
    end=install("0f c6 c1 1b")
    assert "vector inputs unresolved" in source(end,"xmm0")["scope"]
    # A long unrolled sum retains both original endpoints and the initial
    # definition. A different instruction in the middle starts a new run.
    end=install("0f 57 c0 "+"f2 0f 58 c1 "*3072+"f2 0f 5c c2 "+"f2 0f 58 c1 "*10)
    answer=source(end,"xmm0.f64")
    assert "3072 consecutive, first +0x1003" in str(answer) and "10 consecutive" in str(answer),answer
    assert "subsd" in str(answer) and "xorps" in str(answer) and "unresolved" not in answer["scope"],answer
    assert len(answer["lines"])==5 and sites(answer)[0]==end-4,answer
