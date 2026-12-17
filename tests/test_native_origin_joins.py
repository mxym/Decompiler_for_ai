"""Static GPR provenance across branches. The PE and ELF fixtures are not executed."""
import json
import os
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

from test_native_elf import image as elf_image
from test_native_elf_split import framed
from test_native_query import image, program
from test_native_seh import invoice
from test_native_throw_flow import fixture as throw_image


def session(exe, path, *commands, compact=False, errors=()):
    mode = "--session-compact" if compact else "--session"
    raw = subprocess.check_output([exe, path, mode, "--gpu=off"],
                                  input=("\n".join(commands)+"\n").encode(), timeout=30,
                                  env=dict(os.environ, DFA_CACHE=str(path.parent/"cache")))
    answers = list(map(json.loads, raw.splitlines()))
    assert len(answers) == len(commands), answers
    assert [a["error"] for a in answers if "error" in a] == list(errors), answers
    return answers


def text(answer):
    return [row["text"] for row in answer["lines"]]


def after_body(exe, path, body, *commands):
    cold = session(exe, path, *commands)
    _, *warm = session(exe, path, body, *commands)
    assert cold == warm, (commands, cold, warm)
    return warm


def check_inputs(exe, path):
    join = " 45 85 c9 74 01 90 "  # Either skip the NOP or fall through.
    save = "53 48 89 cb "  # push rbx, mov rbx,rcx
    cases = {
        "saved": save+join+"48 89 d8 5b",
        # Each arm reassigns its input after copying it to RAX.
        "split": "85 c9 74 08 48 89 c8 48 89 d1 eb 06 48 89 d0 48 89 ca",
        "nested": save+"4c 8b 53 20 49 8b 42 08"+join+"5b",
        "base": save+"4c 8b 53 20"+join+"49 8b 42 08 5b",
        "shared": save+"85 d2 74 06 48 8b 43 08 eb 04 48 8b 43 18 5b",
        "also_writer": "48 89 c8 85 d2 74 04 48 8b 40 08",
        # The former RCX can be proved through a branch that changes RCX,
        # but a branch that changes RBX defeats this particular proof.
        "late": save+"85 d2 74 03 48 89 d1 48 8b 43 08"+join+"5b",
        "early": save+"85 d2 74 03 48 89 d3 48 8b 43 08"+join+"5b",
        "call": "53 48 83 ec 20 48 89 cb ff d0 48 8b 43 08"+join+"48 83 c4 20 5b",
        "volatile": "48 83 ec 28 ff d0 48 8b 41 08"+join+"48 83 c4 28",
        "implicit": "99 48 89 d0"+join,  # CDQ changes EDX.
        "select": "0f 45 ca 48 89 c8"+join,
        "indexed": "48 8d 04 d1"+join,
        "pointer": "55 48 89 cd 48 8b 45 08"+join+"5d",
        "frame": "55 48 89 e5 48 8b 45 10"+join+"5d",
        "cycle": "48 89 c8 85 d2 74 05 48 8b 40 08 90 ff ca 75 f7",
        "byte": "48 89 c8"+join,
        "partial": "48 89 c8 85 d2 74 02 b4 05",
        "unknown": "85 c9 74 03 48 89 c8",
        "budget": save+"90 "*134+"48 8b 43 08"+join+"5b",
    }
    parts = [bytes.fromhex(code+" c3") for code in cases.values()]
    data, starts = program(parts)
    path.write_bytes(data)
    start = dict(zip(cases, starts))
    end = {name: start[name]+len(part)-1 for name, part in zip(cases, parts)}
    commands = [f"origin {pc:x},rax" for pc in end.values()]
    answers = dict(zip(cases, session(exe, path, *commands)))

    assert text(answers["saved"]) == ["mov rax, rbx", "mov rbx, rcx ; entry rcx (Win64 arg1)"]
    assert text(answers["split"]) == ["mov rax, rcx ; entry rcx (Win64 arg1)",
                                      "mov rax, rdx ; entry rdx (Win64 arg2)"]
    ip = start["nested"]
    assert text(answers["nested"]) == [f"mov rax, [r10+0x08] ; base from +0x{ip+4:x}",
                                       f"input: mov r10, [rbx+0x20] ; base from +0x{ip+1:x}",
                                       "input: mov rbx, rcx ; entry rcx (Win64 arg1)"]
    assert text(answers["base"])[1].startswith("base: mov r10, [rbx+0x20] ; base from")
    assert text(answers["base"])[2].startswith("input: mov rbx, rcx")
    assert text(answers["also_writer"]) == ["mov rax, rcx ; entry rcx (Win64 arg1)",
                                            f"mov rax, [rax+0x08] ; base from +0x{start['also_writer']:x}"]
    for name in ("late", "pointer", "call"):
        assert "entry rcx (Win64 arg1)" in str(answers[name]), answers[name]
    assert "assumes Win64 callee-save" in answers["call"]["scope"]
    for name in ("early", "volatile", "implicit", "select", "indexed", "frame", "budget"):
        rows = text(answers[name])
        assert len(rows) == 1 and "entry " not in rows[0] and " from " not in rows[0], answers[name]
    # Only the first iteration takes RAX from RCX. A load on another
    # iteration has two possible bases, including its own previous result.
    assert text(answers["cycle"]) == ["mov rax, rcx ; entry rcx (Win64 arg1)", "mov rax, [rax+0x08]"]
    for name in ("partial", "unknown"):
        answer = answers[name]
        assert "additional sources unresolved" in answer["scope"] and "entry rcx" in str(answer), answer
    high, low, interior = session(exe, path, f"origin {end['byte']:x},ah",
                                  f"origin {end['partial']:x},al", commands[0]+" 64 0 1001")
    assert "entry ch (Win64 arg1)" in str(high) and "entry cl (Win64 arg1)" in str(low)
    assert "entry " not in str(interior) and len(interior["lines"]) == 2, interior

    # Two consumers share one input. Page through the evidence and open
    # the actual assignment. Changing page size must not change the proof.
    answer = answers["shared"]
    source = start["shared"]+1
    assert [x["rva"] for x in answer["lines"]] == [source+7, source+13, source]
    assert all(f"base from +0x{source:x}" in s for s in text(answer)[:2])
    query = f"origin {end['shared']:x},rax"
    for compact in (False, True):
        first, second, last, raw, again = session(exe, path, query+" 1", "next", "next", "asm @1 1",
                                                   query, compact=compact)
        assert first["next_skip"] == 1 and second["next_skip"] == 2 and not last["limited"]
        assert first["lines"]+second["lines"]+last["lines"] == again["lines"] == answer["lines"]
        assert raw["lines"][0]["rva"] == source and text(raw) == ["mov rbx, rcx"]


def check_edges(exe, path):
    # Three relative switch slots read different members of one saved object.
    data = image()
    code = bytes.fromhex("49 89 ca 83 fa 02 77 30 89 d2 4c 8d 1d")+struct.pack("<i", 0x2000-0x1011)
    code += bytes.fromhex("49 63 04 93 4c 01 d8 ff e0")
    data[0x200:0x300] = b"\xcc"*256
    data[0x200:0x200+len(code)] = code
    for i in range(3):
        p = 0x220+i*8
        data[p:p+6] = bytes([0x49, 0x8b, 0x42, 8+i*8, 0xeb, 0x240-p-6])
        struct.pack_into("<i", data, 0x400+4*i, p+0xe00-0x2000)
    data[0x238:0x23c] = bytes.fromhex("31 c0 eb 04")
    data[0x240] = 0xc3
    struct.pack_into("<II", data, 0x98+136, 0x2080, 12)
    struct.pack_into("<III", data, 0x480, 0x1000, 0x1041, 0)
    path.write_bytes(data)
    full, = session(exe, path, "origin 1040,rax")
    assert [x["rva"] for x in full["lines"]] == [0x1020, 0x1028, 0x1030, 0x1038, 0x1000]
    assert str(full).count("base from +0x1000") == 3 and str(full).count("entry rcx") == 1

    # Two cases now reach the same load. Walking the predecessor graph
    # must visit it once, while the selector must still accept both slots.
    last = data[0x408:0x40c]
    data[0x408:0x40c] = data[0x404:0x408]
    path.write_bytes(data)
    joined, guards, branch, _, first, second, again = after_body(
        exe, path, "decompile 1000 7", "origin 1040,rax", "guards 1028", "branch 1006",
        "calls 1000", "decompile 1018[1]", "decompile 1018[2]", "origin 1040,rax")
    assert joined == again and [x["rva"] for x in joined["lines"]] == [0x1020, 0x1028, 0x1038, 0x1000]
    assert guards["lines"][0]["rva"] == 0x1006 and branch["lines"][1]["rva"] == 0x1003
    assert first == second and first["lines"][0]["rva"] == 0x1028
    _, _, same, gate = session(exe, path, "explain 1000", "calls 1000", "origin 1040,rax", "guards 1028")
    assert same == joined and gate == guards

    data[0x408:0x40c] = last
    data[0x206] = 0x72  # The guard no longer bounds the table.
    path.write_bytes(data)
    partial, = after_body(exe, path, "explain 1000", "origin 1040,rax")
    assert "partial: unresolved indirect jump" in partial["scope"] and "entry rcx" not in str(partial)

    # The saved input precedes the second runtime-function fragment.
    data = image()
    data[0x200:0x20e] = bytes.fromhex("53 48 89 cb 85 d2 74 01 90 48 89 d8 5b c3")
    struct.pack_into("<II", data, 0x98+136, 0x2020, 24)
    owner = (0x1000, 0x1004, 0x2060)
    struct.pack_into("<III", data, 0x420, *owner)
    struct.pack_into("<III", data, 0x42c, 0x1004, 0x100e, 0x2068)
    data[0x460:0x46c] = bytes.fromhex("01 01 01 00 01 30 00 00 21 00 00 00")
    struct.pack_into("<III", data, 0x46c, *owner)
    for valid in (True, False):
        if not valid:
            data[0x474] = 0x68  # The parent no longer matches.
        path.write_bytes(data)
        answer, = after_body(exe, path, "decompile 1000", "origin 100d,rax")
        assert ("entry rcx" in str(answer)) == valid, answer

    # The branch can also replace RCX if the call can return.
    body = bytes.fromhex("48 83 ec 28 85 d2 74 08 48 89 d1 e8 80 00 00 00 48 89 c8 "
                         "45 85 c0 74 01 90 48 83 c4 28 c3")
    for name in ("_CxxThrowException", "lookup"):
        path.write_bytes(throw_image(body, name=name))
        answer, = after_body(exe, path, "explain 1040", "origin 105d,rax")
        assert ("entry rcx" in str(answer)) == (name == "_CxxThrowException"), answer

    # A normal SysV function and the ELF process entry use different labels.
    data = elf_image()
    data[0x200:0x20e] = bytes.fromhex("53 48 89 fb 85 f6 74 01 90 48 89 d8 5b c3")
    for p in (0x400, 0x500):
        struct.pack_into("<Q", data, p+24+16, 14)
    for startup in (True, False):
        if not startup:
            struct.pack_into("<Q", data, 24, 0)
        path.write_bytes(data)
        answer, = after_body(exe, path, "explain 1000", "origin 100d,rax")
        assert "entry rdi" in str(answer) and ("SysV integer arg1" in str(answer)) != startup, answer


def check_history(exe, path):
    # Three independent guards precede the read. Interleave eight
    # different functions, then replace the oldest body and graph.
    body = bytes.fromhex("85 c9 74 0f 85 d2 74 0b 45 85 c0 74 06 48 8b 41 08 eb 03 48 89 d0 c3")
    data, starts = program([body]*10)
    path.write_bytes(data)
    prefix = []
    for i, ip in enumerate(starts):
        prefix += [("explain" if i % 2 else "decompile")+f" {ip:x}", f"origin {ip+22:x},rax"]
    queries = ["branch 100b", "guards 100d 1", "next", "next", "asm @1 1", "origin 1016,rax",
               "origin 1016,rax 16 0 100d"]
    cold = session(exe, path, *queries)
    assert [a["lines"][0]["rva"] for a in cold[1:5]] == [0x100b, 0x1006, 0x1002, 0x1002]
    assert len(cold[5]["lines"]) == 2 and text(cold[6]) == ["mov rax, [rcx+0x08]"]
    for count in (8, 10):
        warm = session(exe, path, *prefix[:2*count], *queries)
        assert warm[1] == cold[5] and warm[-len(queries):] == cold

    # An interior byte is still an error. An explicit start equal to
    # the verified entry retains both arms, unlike the fragment above.
    _, _, error, origin, gate = session(
        exe, path, "explain 1000", "calls 1000", "origin 100e,rax", "origin 1016,rax 64 0 1000",
        "guards 100d 1 0 1000", errors=("address inside a decoded instruction",))
    assert "error" in error and origin == cold[5] and gate == cold[1]

    # The first call is on the normal path. The second belongs to an
    # exception handler. A later shared return also has a normal path.
    path.write_bytes(invoice(flags=1))
    normal, handler, guards, shared, again = after_body(
        exe, path, "explain entry", "origin 100d,rcx", "origin 1020,rcx", "guards 1020",
        "origin 103b,rax", "origin 100d,rcx")
    assert normal == again and "entry rcx" in str(normal)
    assert "entry rcx" not in str(handler) and "exception entry" in handler["scope"]
    assert "exception entry" in guards["scope"] and "normal flow" in shared["scope"]


def check_zero_copy_edge(exe, path):
    for branch, update in ((b"\x75", b""), (b"\x74", b""), (b"\x75", bytes.fromhex("40 b7 01"))):
        body = bytes.fromhex("85 ff") + branch + bytes([4 + len(update)]) + update
        body += bytes.fromhex("89 f8 eb 05 b8 ff ff ff ff c3")
        data = elf_image()
        data[0x200:0x200+len(body)] = body
        struct.pack_into("<Q", data, 24, 0)
        for p in (0x400, 0x500):
            struct.pack_into("<Q", data, p+24+16, len(body))
        path.write_bytes(data)
        query = f"origin {0x1000+len(body)-1:x},eax"
        answer, = after_body(exe, path, "explain 1000", query)
        expected = branch == b"\x75" and not update
        note = "edi=0 on edge from +0x1002 (compare at +0x1000)"
        assert (note in str(answer)) == expected, answer
        assert [row["rva"] for row in answer["lines"]] == [
            0x1004+len(update), 0x1008+len(update)
        ], answer
        assert "0xFFFFFFFF" in answer["lines"][-1]["text"], answer


def check_zero_mask_join(exe, path):
    cases = [("31 c0 85 ff 0f 95 c0", True),    # full zero before SETNE AL
             ("b8 00 01 00 00 85 ff 0f 95 c0", False),
             ("89 f8 85 ff 0f 95 c0", False),  # unknown previous high bits
             ("31 c0 85 ff 0f 95 c4", False)]  # SETNE AH
    for tail, known in cases:
        arm = bytes.fromhex(tail)
        body = bytes.fromhex("85 f6 75 04 31 c0 eb") + bytes([len(arm)]) + arm
        body += bytes.fromhex("48 8d 14 83 c3")
        data = elf_image()
        data[0x200:0x200+len(body)] = body
        struct.pack_into("<Q", data, 24, 0)
        for p in (0x400, 0x500):
            struct.pack_into("<Q", data, p + 24 + 16, len(body))
        path.write_bytes(data)
        query = f"origin {0x1008+len(arm):x},rax"
        answer, = after_body(exe, path, "explain 1000", query)
        assert ("rax bits 63:1 known zero" in answer["scope"]) == known, answer
        assert [row["rva"] for row in answer["lines"]] == [0x1004, 0x1005+len(arm)], answer
        assert text(answer)[0] == "xor eax, eax" and "partial register write" in text(answer)[1], answer
        assert "additional sources unresolved" in answer["scope"], answer


def check_split_stack_low_dword(exe, path):
    # Two independent, little-endian m32 stores; the final MOVQ reads m64.
    # Only the GPR store needs the low 32 of the earlier XMM carrier.
    cases = (
        ("66 48 0f 7e c0", "89 44 24 f8", 0),
        ("66 49 0f 7e d9", "44 89 4c 24 f8", 3),
        ("f3 0f 10 c1 66 48 0f 7e c0", "89 44 24 f8", None),
        ("66 48 0f 7e c0 b0 01", "89 44 24 f8", None),
        ("c4 e1 f9 7e c0", "89 44 24 f8", None),
        ("66 48 0f 7e c0", "89 44 24 f8 88 44 24 f9", None),
    )
    for prefix, low, expected in cases:
        code=bytes.fromhex(prefix+" "+low+" f3 0f 11 4c 24 fc f3 0f 7e 44 24 f8 c3")
        data=elf_image()
        data[0x220:0x220+len(code)]=code
        for table in (0x400,0x500):
            struct.pack_into("<Q",data,table+2*24+16,len(code))
        for slot in (3,5):
            struct.pack_into("<H",data,0x400+slot*24+6,0)
        path.write_bytes(data)
        reply, = after_body(exe,path,"explain 1020",f"origin {0x1020+len(code)-1:x},xmm0")
        rows=text(reply)
        assert sum("stack store: " in row for row in rows)>=1, reply
        values=[row for row in rows if row.startswith("value: entry xmm")]
        assert values==([] if expected is None else [f"value: entry xmm{expected}[0..31]"]), reply
        if expected is not None:
            assert sum("stack store: " in row for row in rows)==2, reply
            assert reply["lines"][0]["rva"]==0x1020+len(code)-7, reply


def check_cmov_false_zero(exe, path):
    # Exact condition, result and register versions are independent facts.
    cases = (
        ("48 09 c8", "0f 45 c2", True),                  # OR RAX; CMOVNE EAX
        ("09 c8 49 89 f1", "48 0f 45 c2", True),         # OR EAX; harmless gap; CMOVNE RAX
        ("48 09 c8 48 85 f6", "0f 45 c2", False),       # unrelated newer ZF
        ("48 09 c8 b0 07", "0f 45 c2", False),           # later alias changes value
        ("66 09 c8", "48 0f 45 c2", False),              # OR AX cannot establish all bits
        ("48 09 c8 88 07", "0f 45 c2", False),           # intervening memory side effect
        ("48 09 c8", "0f 45 07", False),                 # memory CMOV stays on old path
        ("48 09 c8", "0f 44 c2", False),                 # false means ZF=0, not ZF=1
    )
    for prior, select, expected in cases:
        head = bytes.fromhex("48 89 f8 "+prior)
        code = head + bytes.fromhex(select+" c3")
        data = elf_image()
        data[0x220:0x220+len(code)] = code
        for table in (0x400,0x500):
            struct.pack_into("<Q",data,table+2*24+16,len(code))
        for slot in (3,5):
            struct.pack_into("<H",data,0x400+slot*24+6,0)
        path.write_bytes(data)
        ret=0x1020+len(code)-1
        reply, = after_body(exe,path,"explain 1020",f"origin {ret:x},rax")
        assert reply["lines"][0]["rva"]==0x1020+len(head), reply
        suffix=" ; false result: rax = 0 (ZF = 1)"
        zeros=[r for r in reply["lines"] if r["text"].endswith(suffix)]
        if expected:
            assert [r["rva"] for r in zeros]==[0x1023], reply
            assert zeros[0]["text"].startswith("if false: or "), reply
            assert any(r["rva"]==0x1023 and r["text"].startswith("flags: or ") for r in reply["lines"]), reply
            assert any(r["text"].startswith("if true: ") for r in reply["lines"]), reply
        else:
            assert not zeros, reply


def check_packed_qword_sources(exe, path):
    # Explicit Origin, not a new scalar/return interpretation. Each
    # function has one exact FDE and the same genuine 128-bit store.
    both = "f3 0f 6f 07 f3 0f 6f 0e 66 0f d4 c1"
    cases = (
        (both,                 "u128", (0,4), "old qwords 0 and 1 inputs", ""),
        (both,                 "f64",  (0,4), "old qword 0 inputs", ""),
        (both,                 "f32",  (),    "", ""),
        ("f3 0f 6f 07 66 0f d4 c0", "u128", (0,), "old qwords 0 and 1 inputs", ""),
        (both+" f2 0f 10 c2", "u128", (0,4), "old qword 1 inputs", "movsd"),
        (both+" f3 0f 10 c2", "u128", (),    "", "movss"),
        ("f3 0f 6f 07 66 0f d4 06", "u128", (), "", ""),
        ("f3 0f 6f 07 f3 0f 6f 0e c5 f9 d4 c1", "u128", (), "", ""),
    )
    entry = 0x1030
    for source, part, producers, lanes, overwrite in cases:
        prefix = bytes.fromhex(source)
        path.write_bytes(framed([(entry,prefix+bytes.fromhex("0f 11 02 c3"),"")]))
        use = entry+len(prefix)
        answer, = after_body(exe,path,"explain 1030",f"origin {use:x},xmm0.{part}")
        assert not answer["limited"], answer
        rows = answer["lines"]
        addresses = sorted(r["rva"]-entry for r in rows if r["text"].startswith("movdqu "))
        assert addresses==list(producers), answer
        add = [r for r in rows if r["text"].startswith(("paddq ", "vpaddq "))]
        assert len(add)==1 and add[0]["rva"]==use-4-(4 if overwrite else 0), answer
        if overwrite:
            assert rows[0]["text"].startswith(overwrite+" ") and rows[0]["rva"]==use-4, answer
        if lanes:
            assert ("; "+lanes) in add[0]["text"], answer
            assert "vector inputs unresolved" not in answer["scope"], answer
        else:
            assert "old qword" not in add[0]["text"] and "vector inputs unresolved" in answer["scope"], answer
        if overwrite=="movsd":
            assert all("64..127" in r["text"] for r in rows if r["text"].startswith("movdqu ")), answer


def check_legacy_palignr_origins(exe, path):
    # Separate old pre-op inputs, unsigned byte count, zeros and a new
    # low-lane writer after the align. The executable is a static fixture.
    loads = "f3 0f 6f 06 f3 0f 6f 0f "
    align = "66 0f 3a 0f c1 "
    cases = (
        ("explicit-low", loads+align+"00", "f64", (4,), False),
        ("cross-boundary", loads+align+"0c", "u128", (0,4), False),
        ("old-only", loads+align+"10", "u128", (0,), False),
        ("partial-zero", loads+align+"1c", "u128", (0,), True),
        ("all-zero", loads+align+"20", "u128", (), True),
        ("no-count-wrap", loads+align+"ff", "u128", (), True),
        ("alias-old", loads+"66 0f 3a 0f c0 0c", "u128", (0,), False),
        ("overwritten", loads+align+"0c f3 0f 10 c2", "u128", (0,), False),
        ("fractional", loads+align+"02", "u128", None, False),
        ("last-byte-fractional", loads+align+"1f", "u128", None, False),
        ("memory", loads+"66 0f 3a 0f 02 08", "u128", None, False),
        ("vex", loads+"c4 e3 79 0f c1 08", "u128", None, False),
    )
    entry = 0x1030
    for name, instructions, part, source_offsets, zero in cases:
        body = bytes.fromhex(instructions+" 0f 11 02 c3")
        path.write_bytes(framed([(entry,body,"")]))
        use = entry+len(body)-4
        for compact in (False, True):
            q = f"origin {use:x},xmm0.{part}"
            cold, raw, ordinary, warm = session(exe,path,q,"function-asm 1030 16","explain 1030",q,compact=compact)
            answer = cold["lines"]
            assert answer==warm["lines"] and not cold["limited"], (name,cold,warm)
            original = [r for r in raw["lines"] if r["text"].startswith(("palignr ","vpalignr "))]
            assert len(original)==1 and original[0]["rva"]==entry+8, (name,raw)
            assert all(" = 0" not in r["text"] for r in original), (name,raw)
            assert ordinary["lines"], (name,ordinary)
            assert any(r["rva"]==entry+8 and r["text"].startswith(original[0]["text"]) for r in answer), (name,cold)
            unresolved = "vector inputs unresolved" in cold["scope"]
            assert unresolved==(source_offsets is None), (name,cold)
            seen = tuple(sorted(r["rva"]-entry for r in answer if r["text"].startswith("movdqu ")))
            assert seen==(source_offsets or ()), (name,cold)
            expected_loads = {0: "movdqu xmm0, [rsi]", 4: "movdqu xmm1, [rdi]"}
            assert all(r["text"].startswith(expected_loads[r["rva"]-entry])
                       for r in answer if r["text"].startswith("movdqu ")), (name,cold)
            assert any(" = 0" in r["text"] for r in answer)==zero, (name,cold)
            if name=="overwritten":
                assert answer[0]["rva"]==entry+14 and answer[0]["text"].startswith("movss "), (name,cold)


def check_joined_sign_source(exe, path):
    from test_native_large_fields import elf

    for encoded, positive in (
            ("8b0f b8 ffffffff 83f910 740b b801000000 d3e0 83e801 98 c3", "ax"),
            ("8b0f b8 ffffffff 83f908 740d b801000000 d3e0 83e801 0fbec0 c3", "al"),
            ("8b0f b8 ffffffff 83f910 740b b801000000 d3e0 83e801 90 c3", "")):
        data=bytes.fromhex(encoded)
        path.write_bytes(elf(data))
        stop=0x3000+len(data)-1
        q=f"origin {stop:x},eax"
        reply,raw,warm=session(exe,path,q,"function-asm 3000",q)
        assert reply==warm and not reply["limited"],(reply,warm)
        assert reply["lines"][0]["text"]=="mov eax, 0xFFFFFFFF",reply
        assert any(" source at +0x" in row for row in text(reply))==bool(positive),reply
        if positive:
            assert positive+" source at +0x3013" in reply["lines"][1]["text"],reply
            assert [row["rva"] for row in reply["lines"][2:]]==[0x3013,0x3011,0x300c,0x3000],reply
            assert all(row["text"].startswith("input: ") for row in reply["lines"][2:]),reply
            first,middle,last=session(exe,path,q+" 2","next","next")
            assert first["limited"] and middle["limited"] and not last["limited"],(first,middle,last)
            assert first["lines"]+middle["lines"]+last["lines"]==reply["lines"],(first,middle,last,reply)
        assert not any("source at" in row for row in text(raw)),raw



def check_compare_time_call_witness(exe, path):
    from test_native_elf_split import framed

    old=bytes.fromhex("8b0785f6740701f083ee0175f9c3")
    cases={
     "linear":("e83b00000085c0b8080000000f48c889c8c3",0x1012,0x1005,old),
     "no_change":("e83b00000085c0ba080000000f48ca89c8c3",0x1012,0x1005,old),
     "mixed":("85ff7405e83700000085c0b8080000000f48c889c8c3",0x1016,0x1009,old),
     "changed_flags":("e83b00000085c0b80800000085d20f48c889c8c3",0x1014,0x1005,old),
     "resolved":("e83b00000085c0b8080000000f48c889c8c3",0x1012,0x1005,bytes.fromhex("b807000000c3")),
     "old_local":("e83b000000b80300000085c0b8080000000f48c889c8c3",0x1017,0x100a,old),
     "debug_stop":("85ff7512e83700000085c0b8080000000f48c889c8c3cc",0x1016,0x1009,old),
     "direct_jump":("e83b000000eb019085c0b8080000000f48c889c8c3",0x1015,0x1008,old),
    }

    for name, (machine,use,test,helper) in cases.items():
        path.write_bytes(framed([(0x1000,bytes.fromhex(machine),""),(0x1040,helper,"")]))
        q=f"origin {use-1:x},ecx"
        answer,before,raw,again=session(exe,path,q,f"origin {test:x},eax",
                                        "function-asm 1000",q)
        assert answer==again and not answer["limited"], (name,answer,again)
        notes=[r for r in answer["lines"] if "(value unresolved)" in r["text"]]
        if name=="linear":
            assert notes==[{"rva":0x1005,"text":"flags: test eax, eax ; eax at compare: after call +0x1000 (value unresolved)"}], answer
            assert before["lines"][0]["rva"]==0x1000 and "callee result unresolved" in before["scope"], before
            assert "additional sources unresolved" in answer["scope"], answer
        else:
            assert not notes,(name,answer)
        if name=="debug_stop":
            assert answer["scope"].endswith("partial: interrupt transfer"),answer
        for row in raw["lines"]:
            assert "at compare:" not in row["text"], raw
        if name=="resolved":
            assert any("at compare: +0x1000 call" in line["text"] for line in answer["lines"]), answer
        if name=="old_local":
            assert any("at compare: +0x1005 mov eax, 0x03" in line["text"] for line in answer["lines"]), answer


def check_entry_writer_at_call(exe, path):
    base, callee = 0x1020, 0x1060
    wide = "48 89 f8 48 d1 f8 49 89 fa 49 29 c2"
    narrow = "89 f8 d1 f8 41 89 fa 41 29 c2"
    for name, prefix, branch_write, transfer, reg, expect in (
            ("signed64", wide, "90", "4c 89 d2", "rdx", True),
            ("signed32", narrow, "90", "44 89 d2", "edx", True),
            ("alternate_writer", wide, "49 83 c2 11", "4c 89 d2", "rdx", False),
            ("earlier_call", "e8 3b 00 00 00 "+wide, "90", "4c 89 d2", "rdx", False),
            ("not_call_use", wide, "90", "4c 89 d2", "rdx", False)):
        arm=bytes.fromhex(branch_write)
        code=bytes.fromhex(prefix+" 85 f6 74")+bytes([len(arm)])+arm+bytes.fromhex(transfer)
        use=base+len(code)
        if name=="not_call_use":
            code+=b"\x90"
        call=base+len(code)
        code+=b"\xe8"+struct.pack("<i",callee-call-5)+b"\xc3"
        # The helper's body is not relevant to the physical input proof.
        path.write_bytes(framed([(0x1000,b"\xc3",""),(base,code,""),(callee,b"\xc3","")]))
        for compact in (False, True):
            q=f"origin {use:x},{reg}"
            cold, raw, normal, warm=session(exe,path,q,"function-asm 1020 20","explain 1020",q,compact=compact)
            assert cold["lines"]==warm["lines"] and not cold["limited"], (name,cold,warm)
            assert cold["lines"][0]["rva"]==use-3, cold
            assert "reaching definitions at control-flow join" in cold.get("scope",""), cold
            assert any(row["rva"]==call and "call" in row["text"] for row in raw["lines"]), raw
            sources=[row for row in cold["lines"] if row["text"].startswith("input: ")]
            assert not any("input: " in row["text"] for row in normal["lines"]), normal
            if not expect:
                assert not sources, (name,cold)
                continue
            ofs=(0,3,6,9) if reg=="rdx" else (0,2,4,7)
            assert [row["rva"] for row in cold["lines"]]==[use-3,base+ofs[3],base+ofs[2],base+ofs[1],base+ofs[0]],cold
            full=reg=="rdx"
            assert ("input: rhs: sar "+("rax" if full else "eax")) in sources[1]["text"], sources
            assert all(("entry rdi" if full else "entry edi") in sources[j]["text"] for j in (0,2)), sources


def check_cmpxchg_failure_observation(exe, path):
    """Only the tested failure edge owns the original atomic observation."""
    from test_native_large_fields import elf

    for name, data, reg, writer, branch, use, width in (
            ("fall32", "8b 06 f0 0f b1 17 0f 94 c1 74 02 89 06 c3", "eax", 2, 9, 11, 32),
            ("taken64", "48 8b 06 f0 48 0f b1 17 0f 94 c1 75 01 c3 48 89 06 c3", "rax", 3, 11, 14, 64),
            ("flags_overwrite", "8b 06 f0 0f b1 17 85 c9 74 02 89 06 c3", "eax", 2, 8, 10, 0),
            ("ah_overwrite", "8b 06 f0 0f b1 17 b4 03 74 02 89 06 c3", "eax", 2, 8, 10, 0),
            ("other_entry", "8b 06 85 c9 74 06 f0 0f b1 17 74 02 89 06 c3", "eax", 6, 10, 12, 0),
            ("success_only", "8b 06 f0 0f b1 17 75 02 89 06 c3", "eax", 2, 6, 8, 0),
            ("join", "8b 06 f0 0f b1 17 74 01 90 89 06 c3", "eax", 2, 6, 9, 0),
            ("segment_override", "8b 06 64 f0 0f b1 17 74 02 89 06 c3", "eax", 2, 7, 9, 0)):
        path.write_bytes(elf(bytes.fromhex(data)))
        q=f"origin {0x3000+use:x},{reg}"
        for compact in (False, True):
            answer, raw, condition, normal, warm=session(exe,path,q,"function-asm 3000 20",
                f"branch {0x3000+branch:x}","explain 3000 20",q,compact=compact)
            anchors={row["rva"]:row["text"] for row in raw["lines"]}
            operation=anchors[0x3000+writer]
            assert operation.startswith("lock cmpxchg"), (name,raw)
            assert anchors[0x3000+use].startswith("mov [rsi]"), (name,raw)
            assert condition["lines"][0]["rva"]==0x3000+branch, (name,condition)
            assert answer["lines"]==warm["lines"] and not answer["limited"], (name,answer,warm)
            assert all("operation's observed" not in r["text"] for result in (raw,condition,normal)
                       for r in result["lines"]), (name,raw,condition,normal)
            if width:
                assert answer["scope"]=="known predecessor path", (name,answer)
                expected=(operation+f" ; {reg} is this operation's observed m{width}"
                          f" on the ZF=0 edge at +0x{0x3000+branch:x}")
                assert answer["lines"]==[{"rva":0x3000+writer,"text":expected}], (name,answer)
            else:
                assert all("operation's observed" not in r["text"] for r in answer["lines"]), (name,answer)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(sys.argv[1]).resolve()
        check_compare_time_call_witness(exe, Path(tmp)/"compare-time-call.elf")
        check_joined_sign_source(exe, Path(tmp)/"joined-sign-source.elf")
        check_cmpxchg_failure_observation(exe, Path(tmp)/"cmpxchg-failure-origin.elf")
        check_inputs(exe, Path(tmp)/"inputs.dll")
        check_entry_writer_at_call(exe, Path(tmp)/"call-entry-writer.elf")
        check_edges(exe, Path(tmp)/"transfers.bin")
        check_zero_copy_edge(exe, Path(tmp)/"zero-edge.elf")
        check_zero_mask_join(exe, Path(tmp)/"zero-mask.elf")
        check_history(exe, Path(tmp)/"history.dll")
        check_split_stack_low_dword(exe, Path(tmp)/"split-low-dword.elf")
        check_cmov_false_zero(exe, Path(tmp)/"cmov-false-zero.elf")
        check_packed_qword_sources(exe, Path(tmp)/"packed-qword-origins.elf")
        check_legacy_palignr_origins(exe, Path(tmp)/"palignr-origins.elf")
    print("[PASS] saved inputs and shared evidence across origin joins")
