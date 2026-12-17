"""Value recovery across integer branches and loops. No fixture is executed."""
import ast
import json
import operator
import random
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

from test_native_elf import image as elf_image
from test_native_query import eval_u32, program


def query(exe, path, commands):
    output = subprocess.check_output([exe, path, "--session", "--gpu=off"],
                                     input=("\n".join(commands)+"\n").encode())
    rows = [json.loads(line) for line in output.splitlines()]
    assert len(rows) == len(commands) and not any("error" in row for row in rows), rows
    return rows


def text(row):
    return "\n".join(line["text"] for line in row["lines"])


def install(path, bodies):
    data, ips = program([b"\xc3"]+bodies)
    path.write_bytes(data)
    return ips[1:]


def bodies(exe, path, codes):
    ips = install(path, [bytes.fromhex(code) for code in codes])
    return [text(row) for row in query(exe, path, [f"explain {ip:x} 100" for ip in ips])]


# A value used in both arms, then a second diamond updating the same slot.
start = "55 48 89 e5 48 83 ec 10 "
finish = " 48 83 c4 10 5d c3"
cost = (start+"89 4d 10 89 55 18 44 89 45 20 8b 55 10 8b 45 18 01 d0 89 45 fc "
        "8b 45 fc 39 45 20 73 08 8b 45 20 29 45 fc eb 06 8b 45 18 01 45 fc "
        "83 7d fc 63 76 04 83 6d fc 10 8b 45 fc 01 c0"+finish)
cmovs = ("01 d1 41 89 c9 8d 04 0a 45 29 c1 41 39 c8 41 0f 42 c1 83 f8 63 "
         "8d 50 f0 0f 47 c2 01 c0 c3")
loop = (start+"89 4d 10 89 55 18 c7 45 fc 03 00 00 00 c7 45 f8 00 00 00 00 eb 0e "
        "8b 45 f8 0f af 45 18 01 45 fc 83 45 f8 01 8b 45 f8 3b 45 10 72 ea 8b 45 fc"+finish)
guarded = ("55 48 89 e5 48 89 4d 10 48 8b 45 10 0f b6 40 04 0f b6 c0 83 e0 11 "
           "85 c0 74 14 48 8b 45 10 0f b7 40 06 66 85 c0 79 07 b8 01 00 00 00 "
           "eb 05 b8 00 00 00 00 5d c3")
mod_cdq = ("55 48 89 e5 89 4d 10 8b 45 10 48 63 d0 48 69 d2 89 88 88 88 48 c1 ea 20 "
           "01 c2 89 d1 c1 f9 03 99 29 d1 89 ca c1 e2 04 29 ca 29 d0 89 c1 89 c8 5d c3")
hot = "48 63 c1 48 69 c0 89 88 88 88 48 c1 e8 20 01 c8 c1 f8 03 c1 f9 1f 29 c8 "

# Exercise one real direct call inside a loop. The returning register
# and the loop-carried variables have independent reaching definitions.
callee = "55 48 89 e5 89 4d 10 8b 45 10 83 c0 03 5d c3"
caller = (loop.replace("ec 10", "ec 30").replace("c4 10", "c4 30")
          .replace("eb 0e 8b 45 f8 0f af 45 18", "eb 0f 8b 4d f8 e8 00 00 00 00")
          .replace("72 ea", "72 e9"))


def call_body(exe, path, outer, inner):
    code = bytearray.fromhex(outer)
    leaf = bytes.fromhex(inner)
    ip, target = install(path, [code, leaf])
    pos = code.index(b"\xe8")+1
    struct.pack_into("<i", code, pos, target-ip-pos-4)
    install(path, [code, leaf])
    return text(query(exe, path, [f"explain {ip:x} 100"])[0])

def bad_frames():
    return [
        loop.replace("89 4d 10", "89 55 10"),       # wrong home
        loop.replace("89 55 18", "89 55 10"),       # overwrites first
        loop.replace("89 55 18", "89 55 12"),       # partial overlap
        loop.replace("89 4d 10", "8d 4d f8"),       # takes a slot address
        loop.replace("83 45 f8 01", "80 45 f8 01"), # byte update of a dword
        loop.replace("c7 45 fc", "c7 45 f4"),       # undefined first iteration
        loop.replace("8b 45 fc"+finish, "8b 45 fc ba 01 00 00 00"+finish),  # extra result
        loop.replace("8b 45 fc"+finish, "8b 45 fc 88 c8"+finish), # partial result
    ]

def check_division(exe, path):
    rng = random.Random(517)
    cases = []
    for d in (3, 5, 7, 10, 14, 15, 19, 31, 63, 100, 255, 1000, 65535, 1000003):
        s = d.bit_length()-1
        scale = 1 << (32+s)
        m = (scale+d-1)//d
        assert 2**31 < m < 2**32
        seq = hot.replace("89 88 88 88", struct.pack("<I", m).hex()).replace("f8 03", f"f8 {s:02x}")
        cases.extend([(seq+"c3", f"/ {d}"),
                      (seq.replace("29 c8", "29 c1 89 c8")+"c3", f"/ -{d}"),
                      (seq.replace("c1 f9 1f 29 c8", "c1 e9 1f 01 c8")+"c3", f"/ {d}"),
                      ("89 ca "+seq+"69 c0 "+struct.pack("<I", d).hex()+" 29 c2 89 d0 c3", f"% {d}")])
        samples = [-(1 << 31), -(1 << 31)+1, -d-1, -d, -d+1, -1, 0, 1, d-1, d, d+1, (1 << 31)-1]
        samples += [rng.randrange(-(1 << 31), 1 << 31) for _ in range(1024)]
        for x in samples:
            high = (x*(m-(1 << 32))) >> 32
            assert -(1 << 31) <= high+x < 1 << 31
            q = ((high+x) >> s)-(x >> 31)
            assert q == (abs(x)//d)*(-1 if x < 0 else 1)
            assert x-q*d == (abs(x)%d)*(-1 if x < 0 else 1)
    cases.append((mod_cdq, "% 15"))
    for (_, op), row in zip(cases, bodies(exe, path, [code for code, _ in cases])):
        assert row == f"return u32(i32(arg1) {op})", (op, row)

    wrong = [hot.replace(a, b) for a, b in (("89 88", "8a 88"), ("89 88", "88 88"),
             ("01 c8", "01 d0"), ("f8 03", "e8 03"), ("f8 03", "f8 02"),
             ("f9 1f", "fa 1f"), ("c1 f8 03", "d3 f8"), ("29 c8", ""), ("e8 20", "e8 21"))]
    # Carry the arithmetic through a loop or two successive branch joins.
    def tail(base, code):
        return base[:base.rindex("8b 45 fc")]+"8b 4d fc "+code+finish
    rem = "89 ca "+hot+"6b c0 0f 29 c2 89 d0 "
    for base in (loop, cost):
        div, mod, bad = bodies(exe, path, [tail(base, t) for t in (hot, rem, rem.replace("c0 0f", "c0 0e"))])
        assert " / 15" in div and " % 15" in mod and " % " not in bad, (div, mod, bad)
        assert "rbp" not in div+mod and ">>" not in div+mod
    for row in bodies(exe, path, [x+"c3" for x in wrong]+[tail(loop, x) for x in wrong]):
        assert " / " not in row and " % " not in row, row


def check_masks(exe, path):
    # The same proof applies after a control-flow join and on the leaf path.
    # An arithmetic right shift can fill the high bits with ones.
    expressions = [
        "8b 45 fc c1 e8 18 25 ff 00 00 00",
        "8b 45 fc 25 ff ff ff 00 c1 e0 08",
        "8b 45 fc c1 f8 18 25 ff 00 00 00",
        "8b 45 fc 25 fb ff ff 00 c1 e0 08",
        "8b 45 fc 25 07 00 00 00 25 0f 00 00 00",
        "b8 00 00 00 80 c1 e8 1f",
        "b8 00 00 00 80 c1 f8 1f",
    ]
    variants = [cost.replace("8b 45 fc 01 c0", code) for code in expressions]
    right, left, sign, hole, pair, one, minus = [s.splitlines()[-1] for s in bodies(exe, path, variants)]
    assert ">> 24" in right and "&" not in right, right
    assert "<< 8" in left and "&" not in left, left
    assert ">> 24" in sign and "& 255" in sign, sign
    assert "& 0xfffffb" in hole, hole
    assert "& 7" in pair and "& 15" not in pair, pair
    assert (one, minus) == ("return 1", "return 0xffffffff"), (one, minus)
    zero, signed, reduced, exact, hole, flags = bodies(exe, path, [
        "0f b6 01 25 ff 00 00 00 c3", "0f be 01 25 ff 00 00 00 c3",
        "8b 01 c1 e8 18 25 ff 00 00 00 c3", "8b 01 c1 f8 18 25 ff 00 00 00 c3",
        "8b 01 c1 e8 18 25 fd 00 00 00 c3", "8b 01 83 e0 07 83 e0 06 c3"])
    assert zero == "return mem8[arg1]" and "& 255" in signed, (zero, signed)
    assert reduced.count("mem32") == 1 and ">> 24" in reduced and "&" not in reduced, reduced
    assert "& 255" in exact and "& 253" in hole and "& 6" in flags, (exact, hole, flags)


def check_flow(exe, path):
    # Each right hand side must see the previous iteration's values.
    fib = (start+"89 4d 10 c7 45 fc 03 00 00 00 c7 45 f4 01 00 00 00 c7 45 f8 00 00 00 00 eb 10 "
           "8b 45 fc 8b 55 f4 89 55 fc 01 45 f4 83 45 f8 01 8b 45 f8 3b 45 10 72 e8 8b 45 fc"+finish)
    state, = bodies(exe, path, [fib])
    assert "(v1, v2, v3) = (v2, u32(v2 + v1), u32(v3 + 1))" in state, state

    # Two guards reach one SETcc through separate literal definitions.
    shared = ("83 f9 05 75 05 83 3a 02 74 0b b8 01 00 00 00 85 c0 0f 94 c0 c3 "
              "31 c0 eb f6")
    signread = "48 63 01 83 f8 ff 74 05 48 03 42 08 c3 48 89 d0 c3"
    both, either, index = bodies(exe, path, [shared, shared.replace("0f 94", "0f 95"), signread])
    assert "u32(arg1) == 5 && mem32[arg2] == 2" in both, both
    assert "u32(arg1) != 5 || mem32[arg2] != 2" in either, either
    assert "u32(v1) == 0xffffffff" in index and "u64(i32(v1)) + mem64[arg2 + 8]" in index, index

    # Independently allocated locals produce the same value graph.
    variants = [cost, cost.replace(" fc", " f4"), cmovs, loop,
                loop.replace(" fc", " f0").replace(" f8", " f4"), guarded]
    a, b, c, d, e, guard = bodies(exe, path, variants)
    assert a == b and d == e, (a, b, d, e)
    for row in (a, c):
        assert row.count(" ? ") == 2 and row.count(" + ") == 2 and row.count(" - ") == 2, row
        assert "u32(v1 - arg3)" in row and "u32(v2 - 16)" in row and " * 2" in row, row
        assert "rbp" not in row and "cmov" not in row
    assert "v1 = 3\nv2 = 0\nwhile (u32(v2) < u32(arg1)) {" in d, d
    assert "(v1, v2) = (u32(v1 + u32(v2 * arg2)), u32(v2 + 1))" in d and d.endswith("return v1")
    assert guard.count("mem") == 2 and guard.index("mem8") < guard.index("if ") < guard.index("mem16")
    assert guard.startswith("v1 = u32(mem8[arg1 + 4] & 17)\nif (v1 == 0) {"), guard
    assert guard.count("v2 = ") == 2 and guard.endswith("return v2"), guard
    ip, = install(path, [bytes.fromhex(guarded)])
    full, edge, asm, again = query(exe, path, [
        f"decompile {ip:x} 80", f"explain {ip:x} 1 1", "asm @1 1", f"explain {ip:x} 80"])
    assert text(full).startswith("v1 = mem8[arg1 + 4];\nv2 = u32(v1 & 17);\nif (v2 == 0) {"), full
    assert "v4 = mem16[arg1 + 6];" in text(full) and text(full).endswith("return v3;"), full
    assert text(edge) == guard.splitlines()[1] and text(asm).startswith("jz ") and text(again) == guard
    assert edge["lines"][0]["rva"] == asm["lines"][0]["rva"] == ip+24

    # The second load is a separate observation even at the same address.
    pair = guarded.replace("0f b7 40 06", "0f b7 40 04")
    other, = bodies(exe, path, [pair])
    assert other.count("[arg1 + 4]") == 2 and other.index("else") < other.index("mem16"), other
    for row in bodies(exe, path, bad_frames()):
        assert "rbp" in row and "(v1, v2)" not in row, row

    call = call_body(exe, path, caller, callee)
    assert call.count("call(") == 1 and "ecx=v2).rax" in call and "u32(v1 + u32(v3))" in call, call
    for outer, inner in ((caller, callee.replace("8b 45 10", "8b 45 30")),  # fifth argument
                         (caller, callee.replace("8b 45 10", "48 89 c8")),  # full RCX after a dword spill
                         (caller, callee.replace("8b 45 10", "48 8b 45 10")),
                         (caller, callee.replace("8b 45 10", "44 89 d0")),  # R10D not defined
                         (caller.replace("ec 30", "ec 10").replace("c4 30", "c4 10"), callee),
                         (caller.replace("01 45 fc", "01 55 fc"), callee)):  # clobbered EDX
        row = call_body(exe, path, outer, inner)
        assert "rbp" in row and "ecx=v2" not in row, row

    ip, = install(path, [bytes.fromhex(loop)])
    rows = query(exe, path, [f"explain {ip:x} 1", "next", "next", "asm @1 1", f"decompile {ip:x} 80",
                             f"function-asm {ip:x} 80", f"explain {ip:x} 80"])
    assert [text(r) for r in rows[:3]] == d.splitlines()[:3]
    assert rows[2]["lines"][0]["rva"] == rows[3]["lines"][0]["rva"] and text(rows[3]).startswith("jb ")
    assert "};" not in text(rows[4]) and "{;" not in text(rows[4]) and "return v1;" in text(rows[4])
    assert "push rbp" in text(rows[5]) and "imul" in text(rows[5]) and text(rows[6]) == d


def check_call_values(exe, path):
    # The actual helper, not the caller's last MOV, determines which
    # values go into an argument list. Cover all permutations, including
    # copies of incoming Win64 slots made before stack allocation.
    from itertools import permutations
    begin, end = "48 83 ec 28 ", " 48 83 c4 28 c3"
    call = " e8 00 00 00 00 "
    add = " 48 ff c0 "
    pair = "48 8d 04 51 c3"
    four = bytes.fromhex("48 8d 04 51 4c 01 c0 4c 01 c8 c3")
    moves = ("48 8b 4c 24", "48 8b 54 24", "4c 8b 44 24", "4c 8b 4c 24")
    prefix = "4c 89 4c 24 20 4c 89 44 24 18 48 89 54 24 10 48 89 4c 24 08 "
    orders = list(permutations(range(4)))
    code = []
    for order in orders:
        args = " ".join(f"{mov} {48+8*i:02x}" for mov, i in zip(moves, order))
        code.append(bytearray.fromhex(prefix+begin+args+call+add+end))
    ips = install(path, [four]+code)
    for ip, part in zip(ips[1:], code):
        pos = part.index(b"\xe8")+1
        struct.pack_into("<i", part, pos, ips[0]-ip-pos-4)
    assert ips == install(path, [four]+code)
    rows = query(exe, path, [f"explain {ip:x}" for ip in ips[1:]] +
                 [f"decompile {ips[2]:x}", f"function-asm {ips[2]:x} 100"])
    for r, order in zip(rows, orders):
        args = ",".join(f"arg{i+1}" for i in order)
        assert text(r) == f"return u64(sub_{ips[0]:x}({args}) + 1)", (order, r)
    assert "rcx=arg1, rdx=arg2, r8=arg4, r9=arg3" in text(rows[-2]), rows[-2]
    assert "mov r9, [rsp+0x40]" in text(rows[-1]), rows[-1]

    swap = begin+"48 89 c8 48 89 d1 48 89 c2"+call+add+end
    home = "48 89 54 24 10 48 89 4c 24 08 48 8b 44 24 08 48 03 44 24 10 c3"
    for inner in (pair, home):
        for moves in (swap, begin+"48 87 d1"+call+add+end):
            row = call_body(exe, path, moves, inner)
            assert "(arg2,arg1) + 1)" in row, row
    # Both dword destinations acquire zero-extended values. An XCHG
    # through memory, even a stack slot, is never a register shuffle.
    row = call_body(exe, path, begin+"87 d1"+call+add+end, pair)
    assert "u32(arg2)" in row and "u32(arg1)" in row, row
    row = call_body(exe, path, begin+"48 87 11"+call+add+end, pair)
    assert row.splitlines()[:3] == ["xchg [rcx], rdx", "sub_1030(rcx,rdx)", "rax++"], row
    raw, leaf = query(exe, path, ["function-asm 1010 12", "function-asm 1030 2"])
    assert [(item["rva"], item["text"].split()[0]) for item in raw["lines"] if 0x1014 <= item["rva"] <= 0x1017] == [
        (0x1014, "xchg"), (0x1017, "call")], raw
    assert "rcx+rdx*2" in text(leaf), leaf
    row = call_body(exe, path, begin+"ba 09000000 48 87 11"+call+add+end, pair)
    assert row.count("xchg") == 1 and row.index("edx=9") < row.index("xchg") < row.index("sub_1030(rcx,rdx)"), row
    row = call_body(exe, path, swap, "8d 04 51 c3")
    assert "(u32(arg2),u32(arg1))" in row, row
    # CH is distinct from CL. Preserve the physical snapshot if the
    # caller also prepares a second slot that this helper never reads.
    row = call_body(exe, path, begin+"48 89 d1"+call+add+end, "0f b6 c5 c3")
    assert "(u16(arg2))" in row, row
    row = call_body(exe, path, swap, "0f b6 c5 c3")
    assert "call +0x" in row and "rdx=" in row, row
    # R10 survives only one of these callees. A helper can read memory,
    # but two equal-looking caller loads separated by a store stay apart.
    temp = begin+"49 89 d2 48 8b 09"+call+"4c 01 d0"+end
    saved = "48 89 5c 24 08 "+begin+"48 89 d3 48 8b 09"+call+"48 01 d8 48 8b 5c 24 30"+end
    for code in (temp, saved):
        row = call_body(exe, path, code, pair)
        assert "(mem64[arg1],arg2) + arg2)" in row, row
    alias = begin+"48 8b 01 4c 89 02 48 8b 11 48 89 c1"+call+add+end
    row = call_body(exe, path, alias, pair)
    assert row.startswith("v1=mem64[arg1]\nmem64[arg2]=arg3\n") and "(v1,mem64[arg1])" in row, row
    guarded = begin+"48 8b 09 48 85 d2 74 07"+call+"eb 03 48 89 c8"+end
    row = call_body(exe, path, guarded, pair)
    assert row.startswith("v1=mem64[arg1]\nif ") and row.count("return ") == 2, row
    assert row.count("sub_") == 1 and "else" in row and "(v1,arg2)" in row, row
    for outer, inner in ((swap, "48 89 d0 c3"),                     # gap before RDX
                         (swap, "48 89 c8 4c 01 d0 c3"),            # private input
                         (swap, "48 8b 44 24 28 c3"),               # stack argument
                         (swap, "48 89 11 48 89 c8 c3"),            # externally visible write
                         (swap, home.replace("24 10 c3", "24 11 c3"))):
        row = call_body(exe, path, outer, inner)
        assert "sub_" not in row and "call" in row, row
    # Physical calls may list the observed inputs while still keeping
    # scratch reads, frame mutations and the exact restore in place.
    for outer, inner, evidence in (
        (temp, "45 31 d2 "+pair, "r10=rdx\nsub_1030(mem64[rcx],rdx)\nrax+=r10"),
        (swap, home.replace("48 89 4c", "48 89 e5 48 89 4c"), "rax=rcx\nsub_1030(entry.rdx,rdx=entry.rcx)\nrax++"),
        (saved.replace("24 30", "24 38"), pair, "rax+=rbx\nrbx=[rsp+56]"),
        (saved.replace(end, " 48 01 d8"+end), pair, "rax+=rbx\nrbx=[rsp+48]\nrax+=rbx"),
        (saved.replace("48 01 d8", "48 85 c0 74 05"), pair, "if (sub_1040(mem64[rcx],rdx).rax) rbx=[rsp+48]"),
        (temp.replace("ec 28", "ec 18").replace("c4 28", "c4 18"), pair, "rsp-=24\nr10=rdx"),
    ):
        row = call_body(exe, path, outer, inner)
        assert evidence in row and "return " not in row, row


def check_call_declarations(exe, path):
    from test_native_callsite import run

    def install_call(linkage="", setup=""):
        # The same helper reads only ECX in every case. The second
        # formal integer or vector is deliberately absent from its body.
        leaf = bytes.fromhex("89 c8 c3")
        before = bytes.fromhex("48 83 ec 28 " + setup)
        after = bytes.fromhex("ff c0 48 83 c4 28 c3")
        caller = before + b"\xe8\0\0\0\0" + after
        data, (_, entry, target) = program([b"\xc3", caller, leaf])
        call = entry + len(before)
        struct.pack_into("<i", data, 0x201 + call - 0x1000, target - call - 5)
        if linkage:
            struct.pack_into("<II", data, 0x8c, len(data), 1)
            name = linkage.encode() + b"\0"
            data += struct.pack("<II I h H B B I", 0, 4, target - 0x1000, 1, 0x20, 2, 0, 4 + len(name)) + name
        path.write_bytes(data)
        return entry, target, call

    for setup in ("", "89 d1"):
        expected = "arg1" if not setup else "u32(arg2)"
        for good in ("", "_Z3feei"):
            entry, _, _ = install_call(good, setup)
            brief, = run(exe, path, [f"explain {entry:x}"])
            assert f"({expected})" in text(brief), brief
        for bad in ("_Z3feeii", "_Z3feeid", "_Z3feeiz", "_ZN10arithmetic8floatingIdEEjjT_"):
            entry, target, call = install_call(bad, setup)
            brief, full, raw = run(exe, path, [f"explain {entry:x}", f"decompile {entry:x}", f"function-asm {entry:x}"])
            assert "v0 = " not in text(brief) and f"({expected})" not in text(brief), brief
            assert "call" in text(brief) and "call" in text(full), (brief, full)
            expected_raw = [row["text"] for row in raw["lines"] if row["rva"] == call]
            assert len(expected_raw) == 1 and expected_raw[0].startswith("call "), raw
            offset = next(i for i, line in enumerate(text(brief).splitlines()) if "call" in line)
            page, = run(exe, path, [f"explain {entry:x} 1 {offset}"])
            assert text(page) == text(brief).splitlines()[offset] and page["lines"][0]["rva"] <= call, page

    entry, target, _ = install_call()
    project = f"{target:x} u32 assigned(u32 operand, u32 flags)\n"
    explicit, = run(exe, path, [f"explain {entry:x}"], project)
    assert "assigned(arg1)" not in text(explicit) and "call" in text(explicit), explicit


def check_accessors(exe, path):
    save = start+"48 89 4d f8 "
    reload = save+"48 8b 45 f8 "
    score = reload+"48 8b 00 0f b7 40 10 83 c0 07"+finish
    copy = reload+"8b 00 89 02"+finish
    setter = reload+"89 50 08"+finish
    again = save+"48 89 55 f0 48 8b 45 f8 8b 08 48 8b 45 f0 89 08 48 8b 45 f8 8b 00"+finish
    read, moved, field, reread = bodies(exe, path, [score, copy, setter, again])
    assert read == "return u32(mem16[mem64[arg1]+16] + 7)", read
    # A scratch value used by the store is no evidence of a C return.
    assert moved == "eax=mem32[arg1]\nmem32[arg2]=eax\nret", moved
    assert field == "rax=arg1\nmem32[rax+8]=u32(arg2)\nret", field
    assert reread == "mem32[arg2]=mem32[arg1]\nreturn mem32[arg1]", reread

    # SETcc changes AL only. Preserve the preceding full assignment
    # and the PC of each instruction, even in a one-line page.
    order = save+"48 89 55 f0 48 8b 45 f8 48 8b 10 48 8b 45 f0 48 8b 00 48 39 c2 0f 92 c0"+finish
    narrow = order.replace("48 8b 10", "8b 10").replace("48 8b 00 48 39", "8b 00 39")
    tests = [
        (order, "v1=mem64[arg1]\nrax=mem64[arg2]\nal=(u64(v1) < u64(rax))\nret", (20, 27, 33, 41)),
        (narrow, "v1=mem32[arg1]\neax=mem32[arg2]\nal=(u32(v1) < u32(eax))\nret", (20, 26, 30, 38)),
        (setter, field, (12, 16, 24)),
    ]
    ips = install(path, [bytes.fromhex(code) for code, _, _ in tests])
    for ip, (_, brief, offsets) in zip(ips, tests):
        commands = [f"decompile {ip:x} 80", f"explain {ip:x} 80"]
        for i in range(len(offsets)):
            commands.extend((f"explain {ip:x} 1 {i}", "asm @1 1"))
        detail, result, *pages = query(exe, path, commands)
        assert text(result) == brief and "RAX result" not in result["scope"], result
        assert text(detail).splitlines() == [s+";" for s in brief.splitlines()[:-1]]+["ret();"], detail
        for i, (line, offset) in enumerate(zip(brief.splitlines(), offsets)):
            page, asm = pages[2*i:2*i+2]
            assert text(page) == line and page["limited"] == (i+1 < len(offsets)), page
            assert page["lines"][0]["rva"] == asm["lines"][0]["rva"] == ip+offset, (page, asm)
            if line.startswith("al="):
                assert text(asm) == "setb al", asm

    # A MOV after the comparison preserves flags. Only a full zero
    # already in the accumulator proves a zero-extended boolean.
    test = save+"48 8b 4d f8 83 39 00 0f 94 c0"+finish
    untouched, one, zero = bodies(exe, path, [test, test.replace("0f 94", "b8 01 00 00 00 0f 94"),
                                              test.replace("0f 94", "b8 00 00 00 00 0f 94")])
    assert untouched == "al=(mem32[arg1] == 0)\nret", untouched
    assert one == "v1=mem32[arg1]\neax=1\nal=(v1 == 0)\nret", one
    assert zero == "return u32((mem32[arg1] == 0))", zero
    for row in bodies(exe, path, [
            score.replace("48 89 4d f8 ", ""),                  # uninitialized
            score.replace(save, save+"48 89 55 f8 "),           # overwritten before first read
            score.replace(save, save+"48 89 55 f0 "),           # unused private store
            score.replace("48 8b 45 f8", "48 8d 45 f8"),       # address taken
            score.replace("48 8b 45 f8", "8b 45 f8"),          # overlapping widths
            score.replace("c4 10", "c4 18"),                  # mismatched epilogue
            score.replace("83 c0 07", "83 c0 07 ba 01 00 00 00"),
            order.replace("0f 92", "b0 02 0f 92"),             # earlier low byte
            order.replace("0f 92", "0f 47 c1 0f 92"),          # conditional accumulator
            setter.replace("89 50 08", "89 50 08 66 b8 01 00"),
            copy.replace("89 02", "89 02 48 98")]):           # implicit CDQE
        assert "rbp" in row and "arg1" not in row, row
    cold = (save+"e8 00 00 00 00 48 8b 45 f8 8b 00"+finish).replace("ec 10", "ec 30").replace("c4 10", "c4 30")
    unknown = call_body(exe, path, cold, "44 89 d0 c3")
    assert "call " in unknown and "rbp" in unknown and "mem32[arg1]" not in unknown, unknown
    run, = bodies(exe, path, [reload+"c7 00 00 00 00 00 c7 40 04 00 00 00 00 c7 40 08 00 00 00 00"+finish])
    assert "mem32[rax]..[rax+8]=0" in run, run

    # SysV leaf red zone. The same getter and setter use RDI and ESI.
    for suffix, expected in [("48 8b 00 0f b7 40 10 83 c0 07", read), ("89 70 08", field)]:
        code = bytes.fromhex("55 48 89 e5 48 89 7d f8 48 8b 45 f8 "+suffix+" 5d c3")
        data = elf_image()
        data[0x448:0x460] = bytes(24)  # Remove the following symbol at 0x1030.
        data[0x220:0x220+len(code)] = code
        for offset in (0x440, 0x540):
            struct.pack_into("<Q", data, offset, len(code))
        path.write_bytes(data)
        row, = query(exe, path, ["explain 1020 80"])
        assert text(row) == expected and "SysV" in row["scope"], row


def check_load_comparisons(exe, path):
    from test_native_callsite import run

    # Clang spills two pointers, promotes both bytes to int, does
    # a signed comparison and finally extracts a zero or one.
    path = path.with_suffix(".so")
    head = "55 48 89 e5 48 89 7d f8 48 89 75 f0 48 8b 45 f8 "
    tail = "0f b6 40 05 48 8b 4d f0 0f b6 49 01 39 c8 0f 9c c0 24 01 0f b6 c0 5d c3"
    sig = "1020 i32 check(Meter* m, Filter* f)\nMeter+5 i8 code\nFilter+1 i8 limit\n"

    def check(body=tail, project=sig, start=head):
        data = elf_image()
        code = bytes.fromhex(start+body)
        data[0x220:0x220+len(code)] = code
        # Keep only invoice and add_tax. The new function spans the
        # former refund and discount symbols.
        struct.pack_into("<Q", data, 0x700+3*64+32, 3*24)
        struct.pack_into("<Q", data, 0x700+64+32, 0x80)
        for pos in (0x440, 0x540):
            struct.pack_into("<Q", data, pos, len(code))
        path.write_bytes(data)
        return text(run(exe, path, ["explain 1020 64"], project)[0])

    expected = "return (u8(m->code) < u8(f->limit))"
    assert check() == expected
    full, second, b, short, a, ids = run(exe, path, [
        "decompile 1020", "decompile 1020 1 1", "asm @1 1",
        "explain 1020 1", "asm @1 1", "fields 1020"], sig)
    assert text(full) == "v1 = m->code;\nv2 = f->limit;\nreturn (u8(v1) < u8(v2));", full
    assert text(short) == expected and not short["limited"], short
    assert short["lines"][0]["rva"] == a["lines"][0]["rva"] == 0x1030, a
    assert second["lines"][0]["rva"] == b["lines"][0]["rva"] == 0x1038, b
    assert [r["rva"] for r in ids["lines"]] == [0x1030, 0x1038], ids
    assert check(tail.replace("39 c8 0f 9c", "39 c1 0f 9d")) == expected.replace("<", "<=")
    signed = tail.replace("b6 40", "be 40").replace("b6 49", "be 49")
    assert check(signed.replace("39 c8 0f 9c", "39 c1 0f 9e")) == "return (i8(m->code) >= i8(f->limit))"
    assert check(tail.replace("0f 9c", "0f 95"), sig.replace("1 i8", "1 u8")) == \
        "return (u8(m->code) != f->limit)"
    assert check(project="") == "return (u8(mem8[arg1+5]) < u8(mem8[arg2+1]))"
    assert check(project=sig+"1000 ; other routine\n") == expected
    note = check(project=sig+"1038 ; read filter\n")
    assert note.splitlines()[1] == "v2 = f->limit // read filter", note
    # Two reads of the very same address still have distinct definitions.
    same = tail.replace("4d f0", "4d f8").replace("49 01", "49 05")
    assert check(same, start=head.replace("48 89 75 f0 ", "")) == expected.replace("f->limit", "m->code")
    mixed = check(tail.replace("b6 49", "be 49"))
    assert "u8(v1)" in mixed and "i8(v2)" in mixed, mixed
    byte = tail.replace("24 01 0f b6 c0 ", "")
    assert check(byte, sig.replace("i32", "u8")) == expected
    assert "al=" in check(byte, "") and "return (" not in check(byte)
    assert "edx=42" in check(tail.replace("5d c3", "ba 2a000000 5d c3"))
    assert "[rcx+1]=al" in check(tail.replace("39 c8", "88 41 01 39 c8"))
    assert "[rbp-7]" in check(tail.replace("4d f0", "4d f9"), start=head.replace("75 f0", "75 f9"))


def check_mask_stores(exe, path):
    mask = start+"48 89 4d f8 48 8b 45 f8 0f b6 48 10 83 e1 f3 83 c9 08 88 48 10 31 c0"+finish
    word = mask.replace("0f b6", "0f b7")
    unsigned, signed, wide, low, clear, shift, shared = bodies(exe, path, [
        mask, mask.replace("0f b6", "0f be"), word.replace("88 48", "66 89 48").replace("83 c9", "83 f1"),
        word, mask.replace("83 e1 f3", "81 e1 00 ff ff ff"), mask.replace("83 e1 f3", "c1 e9 03"),
        mask.replace("88 48 10", "88 48 10 89 48 14")])
    assert unsigned == signed == "mem8[arg1+16]=(mem8[arg1+16] & 243) | 8\nreturn 0"
    assert wide == "mem16[arg1+16]=(mem16[arg1+16] & 0xfff3) ^ 8\nreturn 0", wide
    assert "mem8[arg1+16]=u8(" in low and "mem16[arg1+16]" in low, low
    assert "mem8[arg1+16]=(mem8[arg1+16] & 0) | 8" in clear, clear
    assert "mem8[arg1+16]=u8(" in shift and " >> 3" in shift, shift
    assert shared.count("mem8[") == 2 and "0xfffffff3" in shared and "mem32[arg1+20]=v1" in shared, shared


def check_read_uses(exe, path):
    frame = start+"48 89 4d 10 "
    read = frame+"48 8b 41 08 0f b7 40 04 83 c0 07"+finish
    narrow = frame+"48 8b 41 08 89 02 48 89 c8"+finish
    a, b = install(path, [bytes.fromhex(code) for code in (read, narrow)])
    result, load, detail, again, store, write, tail = query(exe, path, [
        f"explain {a:x} 1", "asm @1 1", f"decompile {a:x} 80", f"explain {a:x} 80",
        f"explain {b:x} 1", "asm @1 1", f"explain {b:x} 1 1"])
    assert text(result) == text(again) == "return u32(mem16[mem64[arg1 + 8] + 4] + 7)"
    assert text(detail).splitlines() == ["v1 = mem64[arg1 + 8];", "v2 = mem16[v1 + 4];", "return u32(v2 + 7);"]
    assert load["lines"][0]["rva"] == a+16 and text(load).startswith("movzx eax, word ptr "), load
    # Truncating the value must not turn the original qword read into
    # a dword read. The assignment remains anchored at the store.
    assert text(store) == "mem32[arg2] = u32(mem64[arg1 + 8])" and text(tail) == "return arg1"
    assert write["lines"][0]["rva"] == b+16 and text(write) == "mov [rdx], eax", write

    # With input 0xff, sign extending a byte before an EAX write
    # produces 0xffffffff. A second sign extension yields all 64 bits.
    zero, positive, mixed, signed, low = bodies(exe, path, [frame+code+" 48 83 c0 01"+finish for code in (
        "0f b6 41 08", "0f b6 41 08 48 63 c0", "0f be 41 08", "0f be 41 08 48 63 c0",
        "48 8b 41 08 0f b6 c0")])
    assert zero == positive == "return u64(u64(mem8[arg1 + 8]) + 1)", (zero, positive)
    assert mixed == "return u64(u64(u32(i8(mem8[arg1 + 8]))) + 1)", mixed
    assert signed == "return u64(u64(i8(mem8[arg1 + 8])) + 1)", signed
    assert low == "return u64(u64(u8(mem64[arg1 + 8])) + 1)", low

    # A long pointer walk still exposes intermediate pointers, each
    # with the address of its own load.
    walk = frame+"48 8b 01 "+"48 8b 40 08 "*9+"0f b6 40 08 83 c0 04"+finish
    ip, = install(path, [bytes.fromhex(walk)])
    page, asm, all_rows = query(exe, path, [f"explain {ip:x} 1", "asm @1 1", f"explain {ip:x} 80"])
    assert [line.count("mem") for line in text(all_rows).splitlines()] == [3, 3, 3, 2], all_rows
    assert text(all_rows).endswith("return u32(mem8[mem64[v3 + 8] + 8] + 4)"), all_rows
    assert page["lines"][0]["rva"] == asm["lines"][0]["rva"] == ip+19

    # Two reads at the same address are distinct observations. Preserve
    # both before any possible aliasing store, even for a block copy.
    twice, copy, alias, unused = bodies(exe, path, [frame+code+finish for code in (
        "44 8b 01 8b 01 89 02 44 89 42 08 48 89 c8",
        "44 8b 01 8b 41 04 44 89 02 89 42 04 48 89 c8",
        "44 8b 01 89 11 44 89 c0",
        "8b 01 8b 41 04 83 c0 01")])
    assert twice.splitlines() == ["v1 = mem32[arg1]", "mem32[arg2] = mem32[arg1]",
                                  "mem32[arg2 + 8] = v1", "return arg1"], twice
    assert copy.splitlines() == ["v1 = mem32[arg1]", "v2 = mem32[arg1 + 4]", "mem32[arg2] = v1",
                                 "mem32[arg2 + 4] = v2", "return arg1"], copy
    assert alias == "v1 = mem32[arg1]\nmem32[arg1] = u32(arg2)\nreturn v1", alias
    assert unused == "v1 = mem32[arg1]\nreturn u32(mem32[arg1 + 4] + 1)", unused

    # TEST x,x prints x once. A CMP or a conditional move with a
    # memory source must not duplicate the read or skip it on one arm.
    flags, same, eager, choice = bodies(exe, path, [frame+code+finish for code in (
        "44 8b 01 45 85 c0 b8 00 00 00 00 0f 94 c0",
        "44 8b 01 45 39 c0 b8 00 00 00 00 0f 94 c0",
        "8b 01 85 d2 41 0f 44 00",
        "8b 01 85 c0 b8 00 00 00 00 41 0f 44 c0")])
    assert flags == "return u32((mem32[arg1] == 0))", flags
    assert same == "v1 = mem32[arg1]\nreturn u32((v1 == v1))", same
    assert eager.startswith("v1 = mem32[arg1]\nv2 = mem32[arg3]\nreturn ") and " ? v2 : v1" in eager
    assert choice == "return ((mem32[arg1] == 0) ? u32(arg3) : 0)", choice

    # A known direct call may consume the read in an argument. A value
    # surviving that same call must stay on the earlier side.
    begin = frame.replace("ec 10", "ec 30")
    end = finish.replace("c4 10", "c4 30")
    passed = call_body(exe, path, begin+"8b 09 e8 00 00 00 00"+end, callee)
    # Use the files call_body has already installed. A caller operand and a
    # project label can have the same spelling before argument projection.
    from test_native_callsite import run
    signature = "1010 u32 quote(u32* item)\n"
    bound, bound_page = run(exe, path, ["explain 1010", "explain 1010 1 1"],
                            signature+"1030 u32 arg1(u32 fee)\n")
    saved = call_body(exe, path, begin+"8b 01 89 45 fc b9 03 00 00 00 e8 00 00 00 00 8b 45 fc"+end, callee)
    assert passed.startswith("return call(") and passed.endswith("ecx=mem32[arg1]).rax"), passed
    assert saved.startswith("v1 = mem32[arg1]\ncall(") and saved.endswith("ecx=3)\nreturn v1"), saved

    for name in ("cost", "arg1"):
        project = signature+f"1040 u32 {name}(u32 fee)\n"
        view, page, asm, full, again, raw = run(exe, path, [
            "explain 1010", "explain 1010 1 1", "asm @1 1",
            "decompile 1010", "explain 1010", "function-asm 1010 16"], project)
        call = f"call(+0x1040 {name}, ecx=3)"
        want = ["v1 = mem32[item]", call, "return v1"]
        assert view["scope"] == "pseudo-C; EAX result; project u32 quote(u32* item)", view
        assert not view["limited"] and view["lines"][0]["rva"] == 0x101c, view
        assert text(view).splitlines() == want, view
        assert text(page) == call and page["lines"][0]["rva"] == 0x1026, page
        assert text(full) == ";\n".join(want)+";" and again == view, (full, again)
        assert asm["lines"][0]["rva"] == 0x1026 and asm["next_rva"] == 0x102b, asm
        op, address, sep, label = text(asm).split()
        assert (op, int(address, 16), sep, label) == ("call", 0x140001040, ";", name), asm
        ops = {row["rva"]: row["text"] for row in raw["lines"]}
        assert ops[0x1026] == "call +0x1040" and 0x101c in ops and 0x102b in ops, raw

    # The earlier read reaches ECX in the other fixture; only the label is
    # protected. Neither the binding nor the caller input is a callee.
    call = "v2 = call(+0x1030 arg1, ecx=v1).rax"
    assert text(bound).splitlines() == ["v1 = mem32[item]", call, "return u32(v2)"], bound
    assert text(bound_page) == call and bound_page["lines"][0]["rva"] == 0x101e, bound_page

    # The three final assignments can become direct returns. Moving
    # the store after the load keeps the last arm's snapshot alive.
    exits = ("85 c9 74 0e 85 d2 74 12 41 89 11 41 8b 00 83 c0 07 c3 "
             "41 8b 40 04 83 c0 05 c3 41 8b 40 08 83 c0 03 c3")
    late = exits.replace("41 89 11 41 8b 00 83 c0 07", "41 8b 00 83 c0 07 41 89 11")
    direct, held = bodies(exe, path, [exits, late])
    assert direct.count("return u32(mem32[") == 3 and direct.count("mem32[arg4]=") == 1, direct
    assert held.count("return u32(mem32[") == 2 and "v2=mem32[arg3]\n mem32[arg4]=" in held, held
    assert held.endswith("return u32(v2 + 7)\n}"), held


def diamond(test, fall, taken):
    return (f"{test} {len(bytes.fromhex(fall))+2:02x} {fall} "
            f"eb {len(bytes.fromhex(taken)):02x} {taken} ")


def check_join_values(exe, path):
    # Different observable stores make each arm necessary, even when
    # two independently computed results turn out to be interchangeable.
    def mark(a, b, test="85 c9 74", tail="", frame=True):
        code = diamond(test, "41 c7 00 0b 00 00 00 "+a, "41 c7 00 0f 00 00 00 "+b)+tail
        return start+"89 4d 10 "+code+finish if frame else code+" c3"

    lea, add = "8d 42 03 6b c0 05", "89 d0 83 c0 03 6b c0 05"
    folded, bare, other, plus, minus = bodies(exe, path, [
        mark(lea, add), mark(lea, add, frame=False), mark(lea, add.replace("05", "06")),
        mark("89 d0 01 c8 6b c0 05", "89 c8 01 d0 6b c0 05"),
        mark("89 d0 29 c8 6b c0 05", "89 c8 29 d0 6b c0 05")])
    assert folded == bare and folded.count(" * 5") == 1, (folded, bare)
    assert folded.endswith("return u32(u32(arg2 + 3) * 5)") and folded.count("mem32[arg3]") == 2
    assert " * 5" in other and " * 6" in other and other.endswith("return v1"), other
    assert plus.count(" * 5") == 1 and minus.count(" * 5") == 2, (plus, minus)

    # The equality edge constrains only the compared bits. Reversing
    # the jump can turn a redundant constant into the sole result.
    exact, byte, equal, unequal = bodies(exe, path, [
        mark("89 d0", "89 c8", "39 d1 74"), mark("89 d0", "89 c8", "38 d1 74"),
        mark("89 c8", "b8 05 00 00 00", "83 f9 05 74"), mark("89 c8", "b8 05 00 00 00", "83 f9 05 75")])
    assert exact.endswith("return u32(arg2)") and "v1 =" not in exact, exact
    assert byte.count("v1 = ") == 2 and byte.endswith("return v1"), byte
    assert equal.endswith("return u32(arg1)") and unequal.endswith("return 5"), (equal, unequal)

    # A dword use can ignore different upper halves. A qword use and
    # shifts that bring high bits down into the low half cannot.
    low, full, offset, shifted = bodies(exe, path, [
        mark("48 89 d0", "89 d0", tail="83 c0 01"), mark("48 89 d0", "89 d0", tail="48 83 c0 01"),
        mark("48 8d 42 03", "8d 42 03", tail="83 c0 01"),
        mark("48 89 d0 48 d1 e8", "89 d0 d1 e8", tail="83 c0 01")])
    assert low.endswith("return u32(arg2 + 1)") and "v1 =" not in low, low
    assert "v1 = u64(u32(arg2))" in full and "v1 = arg2" in full and full.endswith("return u64(v1 + 1)"), full
    assert offset.count(" + 3") == 1 and "v1 =" not in offset, offset
    assert "u32(arg2) >> 1" in shifted and "u64(arg2) >> 1" in shifted, shifted
    left, large, partial = bodies(exe, path, [
        mark("48 89 d0 48 c1 e0 03", "89 d0 c1 e0 03", tail="83 c0 01"),
        mark("48 89 d0 48 c1 e0 21", "89 d0 c1 e0 21", tail="83 c0 01"),
        mark("48 89 d0", "88 d0", tail="83 c0 01")])
    assert left.count(" << 3") == 1 and "v1 =" not in left, left
    assert " << 1" in large and " << 33" in large and "rbp" in partial, (large, partial)

    # Mix qword and dword operations, then keep just the low half.
    # Independently evaluate the emitted expression. Toggling the last
    # XOR bit forces different results on the two incoming edges.
    rng = random.Random(62501)
    ops = [("83 c0", operator.add), ("83 e8", operator.sub), ("83 e0", operator.and_),
           ("83 f0", operator.xor), ("6b c0", operator.mul)]
    chains, variants = [], []
    for _ in range(128):
        chain = [(*rng.choice(ops), rng.randrange(2, 128)) for _ in range(rng.randrange(1, 4))]
        k = rng.randrange(2, 128)
        chains.append((chain, k))
        narrow = "89 d0"+"".join(f" {op} {n:02x}" for op, _, n in chain)
        wide = "48 89 d0"+"".join(f" 48 {op} {n:02x}" for op, _, n in chain)
        variants.extend(mark(wide+f" 48 83 f0 {k:02x}", narrow+f" 83 f0 {k^flip:02x}", tail="83 c0 01")
                        for flip in (0, 1))
    rows = bodies(exe, path, variants)
    for (chain, k), good, bad in zip(chains, rows[::2], rows[1::2]):
        assert "v1 =" not in good and bad.count("v1 = ") == 2, (chain, k, good, bad)
        expr = ast.parse(good.splitlines()[-1].removeprefix("return ").replace("arg2", "arg1"), mode="eval").body
        for x in (0, 1, 2**31-1, 2**32-1, 2**32, 2**64-1, rng.getrandbits(64)):
            y = x
            for _, op, n in chain:
                y = op(y, n) & 0xffffffff
            assert eval_u32(expr, x) == ((y ^ k)+1) & 0xffffffff, (good, x, chain)

    # p and q may alias. Each arm still evaluates its load AFTER its
    # own store. Direct assignment to the phi keeps the load's RVA.
    copies = mark("8b 02", "8b 02")
    repeated, = bodies(exe, path, [mark("8b 02 6b c0 05", "8b 02 6b c0 05")])
    assert repeated.count("mem32[arg2]") == repeated.count(" * 5") == 2, repeated
    ip, = install(path, [bytes.fromhex(copies)])
    brief, first, asm, again = query(exe, path, [
        f"explain {ip:x} 32", f"explain {ip:x} 1 2", "asm @1 1", f"explain {ip:x} 32"])
    body = text(brief)
    assert body == text(again) and body.count("v1 = mem32[arg2]") == 2, brief
    assert body.index("= 15") < body.index("mem32[arg2]") < body.index("= 11") < body.rindex("mem32[arg2]")
    assert text(first).strip() == "v1 = mem32[arg2]" and text(asm).startswith("mov eax,"), (first, asm)
    assert first["lines"][0]["rva"] == asm["lines"][0]["rva"]


def check_join_copies(exe, path):
    # Nested diamonds can assign one destination. Keep a separate
    # destination when the inner result is also used by a store.
    inner = diamond("85 d2 74", "41 8b 00", "41 8b 40 04")
    simple, shared = bodies(exe, path, [start+"89 4d 10 "+diamond("85 c9 74", inner+use, "41 8b 40 08")+finish
                                       for use in ("", "41 89 01")])
    assert simple.count("v1 = mem32[") == 3 and "v2" not in simple and simple.endswith("return v1"), simple
    assert "mem32[arg4] = v2" in shared and shared.index("mem32[arg4]") < shared.index("v1 = v2"), shared

    # A repeated result local to one arm can bind directly to the phi.
    # A result exported by collapsing that phi cannot use a local name.
    stored = "8d 42 03 6b c0 05 41 89 00"
    exported, bound = bodies(exe, path, [start+"89 4d 10 "+diamond("85 c9 74", stored, arm)+finish
                                        for arm in (stored, stored.replace("05", "06"))])
    assert exported.endswith("return u32(u32(arg2 + 3) * 5)"), exported
    assert bound.count(" * 5") == bound.count(" * 6") == 1 and bound.count("mem32[arg3] = v1") == 2, bound

    # A terminal merge is a set of direct returns only when each
    # assignment is last. The detailed page retains the original merge.
    exits = "85 c9 74 0b 85 d2 74 0c 41 89 11 41 8b 00 c3 41 8b 40 04 c3 41 8b 40 08 c3"
    late = exits.replace("41 89 11 41 8b 00", "41 8b 00 41 89 11")
    first, second = install(path, [bytes.fromhex(code) for code in (exits, late)])
    full, brief, page, asm, again, delayed = query(exe, path, [
        f"decompile {first:x} 80", f"explain {first:x} 80", f"explain {first:x} 1 3",
        "asm @1 1", f"decompile {first:x} 80", f"explain {second:x} 80"])
    assert text(full) == text(again) and text(full).endswith("return v1;"), full
    assert text(brief).count("return mem32[") == 3 and text(brief).count("mem32[arg4]") == 1, brief
    assert text(page).strip() == "return mem32[arg3+8]" and text(asm).startswith("mov eax,"), (page, asm)
    assert text(delayed).endswith("v1 = mem32[arg3]\n mem32[arg4]=u32(arg2)\n}\nreturn v1"), delayed

    # A cursor can take over the initial load after its guard. Keep the
    # original pointer when it participates in the result after the loop.
    scan = ("48 85 c9 74 18 48 8b 01 48 85 c0 74 0f 48 39 50 10 74 09 "
            "48 8b 40 08 48 85 c0 75 f1 c3 31 c0 c3")
    live = scan.replace("74 18", "74 1e").replace("48 8b 01", "48 8b 01 49 89 c0").replace("f1 c3", "f1 4c 31 c0 c3")
    cursor, saved = bodies(exe, path, [scan, live])
    assert "while (mem64[v1+16] != arg2)" in cursor and cursor.count("return 0") == 3, cursor
    assert cursor.count("mem64[") == 3 and cursor.endswith("return v1"), cursor
    assert "v2=v1" in saved and saved.endswith("return u64(v2 ^ v1)"), saved
    assert "v1 = mem64[v1+8]\n if (v1==0) return 0" in cursor, cursor
    # The previous cursor remains live when the guard tests it or its
    # early return exposes it. A plain update keeps the load's RVA.
    old = ("48 85 c9 74 1b 48 8b 01 48 85 c0 74 12 48 39 50 10 74 0c "
           "49 89 c0 48 8b 40 08 4c 39 c0 75 ee c3 31 c0 c3")
    prior = ("48 85 c9 74 1e 48 8b 01 48 85 c0 74 15 48 39 50 10 74 0f "
             "49 89 c0 48 8b 40 08 48 85 c0 75 ee 4c 89 c0 c3 31 c0 c3")
    check, keep = bodies(exe, path, [old, prior])
    assert "if (v2 == v1) return v2\n v1 = v2" in check, check
    assert "if (v2==0) return v1\n v1 = v2" in keep, keep
    simple = "48 89 c8 48 85 c0 74 0d f6 40 05 10 75 06 48 8b 40 10 eb ef c3 31 c0 c3"
    ip, = install(path, [bytes.fromhex(simple)])
    step, asm, full = query(exe, path, [f"explain {ip:x} 1 3", "asm @1 1", f"decompile {ip:x} 40"])
    assert text(step).strip() == "v1 = mem64[v1+16]" and text(asm).startswith("mov rax,"), step
    assert step["lines"][0]["rva"] == asm["lines"][0]["rva"] == ip+14
    assert "v2=mem64[v1+16];\n v1 = v2;" in text(full), full


def check_shared_guards(exe, path):
    # Two register comparisons lead to a single store. A second
    # comparison that reads memory or an intervening update must stay
    # guarded, even when both branches still have the same target.
    pair = "80 f9 27 74 05 80 f9 22 75 05 88 0a 31 c0 c3 b8 07 00 00 00 c3"
    either, opposite, read, update = bodies(exe, path, [
        pair, pair.replace("74 05 80 f9 22 75", "75 06 41 80 f8 22 74"),
        pair.replace("74 05 80 f9", "74 06 41 80 38"), pair.replace("74 05 80", "74 08 83 c1 01 80")])
    assert either.splitlines() == ["if (u8(arg1)!=39 && u8(arg1)!=34) return 7", "mem8[arg2]=u8(arg1)", "return 0"], either
    assert "if (u8(arg1)==39 && u8(arg3)==34) return 7" in opposite and opposite.count("mem8[") == 1, opposite
    probe = "mem8[arg3]" if "arg3" in read else "mem8[r8]"
    assert read.count(probe) == 1 and read.index("if ") < read.index(probe), read
    assert "ecx+=1" in update and update.index("if ") < update.index("ecx+=1"), update

    # Arithmetic flags only. A surviving mask result must not be
    # recomputed by moving a second read into the guard.
    flags, retained = bodies(exe, path, [
        "48 85 c9 74 0d 8b 01 83 e0 10 74 06 8b 41 04 89 02 c3 31 c0 c3",
        "48 85 c9 74 0a 8b 01 83 e0 10 74 03 89 02 c3 31 c0 c3"])
    assert flags.startswith("if (arg1==0 || (mem32[arg1] & 16) == 0) return 0\n"), flags
    assert flags.index("mem32[arg1+4]") < flags.index("mem32[arg2]") and flags.count("mem32[") == 3
    assert retained.splitlines() == ["if (arg1==0) return 0", "v1=u32(mem32[arg1] & 16)",
                                     "if (v1==0) return 0", "mem32[arg2]=v1", "return v1"], retained


def check_guard_ranges(exe, path):
    # Both paths set EAX before a shared SETcc. Changing that last SETcc
    # complements the entire disjunction, including the short-circuit edge.
    tail = " 0b b8 01 00 00 00 85 c0 0f 95 c0 c3 31 c0 eb f6"
    pair = "83 f9 00 74 05 83 f9 01 75"+tail
    direct = "83 f9 00 74 0a 83 f9 01 0f 94 c0 0f b6 c0 c3 b8 01 00 00 00 c3"
    gap = "83 f9 03 72 05 83 f9 04 72"+tail
    examples = [
        (pair, "u32(arg1) < 2"), (direct, "u32(arg1) < 2"),
        (pair.replace("0f 95", "0f 94"), "u32(arg1) >= 2"),
        (gap, "u32(arg1) != 3"), (gap.replace("0f 95", "0f 94"), "u32(arg1) == 3"),
        ("85 c9 78 05 83 f9 00 75"+tail, "i32(arg1) < 1"),
        ("83 f9 02 7c 05 83 f9 04 73"+tail, "i32(arg1) < 4"),
        ("80 f9 80 74 05 80 f9 81 75"+tail, "i8(arg1) < -126"),
        ("66 83 f9 00 74 06 66 83 f9 01 75"+tail, "u16(arg1) < 2"),
        ("48 83 f9 fe 74 06 48 83 f9 ff 75"+tail, "u64(arg1) >= 0xfffffffffffffffe"),
    ]
    rows = bodies(exe, path, [code for code, _ in examples])
    assert rows == ["return "+expr for _, expr in examples], rows

    # Neither a flag-preserving MOV nor a new definition of flags may
    # be skipped. AL/CL and their high-byte aliases are different slices.
    unchanged = [
        ("83 f9 03 74 05 83 f9 04 75"+tail, "u32(arg1) == 3 || u32(arg1) == 4"),
        (pair.replace("74 05", "74 06 48"), "u32(arg1) == 0 || arg1 == 1"),
        ("80 f9 00 74 05 80 fd 01 75"+tail, "u8(arg1) == 0 || (u16(arg1) >> 8) == 1"),
        (pair.replace("83 f9 00", "f7 c1 01 00 00 00"), "(u32(arg1) & 1) == 0 || u32(arg1) == 1"),
    ]
    for code in (pair.replace("f9 01", "fa 01"), pair.replace("74 05", "89 d1 74 05"),
                 pair.replace("74 05", "74 07 89 d1"),
                 direct.replace("74 0a", "74 0d").replace("f9 01", "f9 01 83 fa 01")):
        unchanged.append((code, "u32(arg1) == 0 || u32(arg2) == 1"))
    rows = bodies(exe, path, [code for code, _ in unchanged])
    assert rows == ["return "+expr for _, expr in unchanged], rows

    # Reusing one loaded value is safe. A second read of the same
    # address stays lazy. A tautology must still keep its operand.
    once, twice, always = bodies(exe, path, [
        "8b 0a "+pair, pair.replace("f9", "3a"), "8b 0a "+pair.replace("01 75", "00 74")])
    assert once == "v1 = mem32[arg2]\nreturn u32(v1) < 2", once
    assert twice == "v1 = mem32[arg2]\nreturn v1 == 0 || mem32[arg2] == 1", twice
    assert always == "v1 = mem32[arg2]\nreturn v1 == 0 || v1 != 0", always

    # The shared store stays below the early return. Each explain row
    # still points to the original branch or store, including after paging.
    store = "80 f9 00 74 05 80 f9 01 75 05 88 0a 31 c0 c3 b8 07 00 00 00 c3"
    mixed, saved = bodies(exe, path, [store.replace("05 80", "05 83"), "8a 0a "+store])
    assert mixed.startswith("if (u8(arg1)!=0 && u32(arg1)!=1) return 7\n"), mixed
    assert saved == "v1=mem8[arg2]\nif (u8(v1) >= 2) return 7\nmem8[arg2]=v1\nreturn 0", saved
    ip, = install(path, [bytes.fromhex(store)])
    first, jump, write, mov, full, brief = query(exe, path, [
        f"explain {ip:x} 1", "asm @1 1", f"explain {ip:x} 1 1", "asm @1 1",
        f"decompile {ip:x} 30", f"explain {ip:x} 30"])
    assert first["lines"][0]["rva"] == jump["lines"][0]["rva"] == ip+3 and text(jump).startswith("jz ")
    assert write["lines"][0]["rva"] == mov["lines"][0]["rva"] == ip+10 and text(mov).startswith("mov ")
    assert text(brief) == "if (u8(arg1) >= 2) return 7\nmem8[arg2]=u8(arg1)\nreturn 0", brief
    assert text(full).replace(";", "") == text(brief), full


def check_indexed(exe, path):
    # Unoptimized array reduction, index and accumulator in stack slots.
    code = (start+"89 55 18 48 89 4d 10 c7 45 fc 00 00 00 00 c7 45 f8 00 00 00 00 eb 1b "
            "8b 45 f8 48 8d 14 85 00 00 00 00 48 8b 45 10 48 01 d0 8b 00 01 45 fc 83 45 f8 01 "
            "8b 45 f8 3b 45 18 72 dd 8b 45 fc"+finish)
    ip, = install(path, [bytes.fromhex(code)])
    brief, full, first, top, back, again = query(exe, path, [
        f"explain {ip:x} 32", f"decompile {ip:x} 32", f"explain {ip:x} 1", "next", "asm @1 1",
        f"explain {ip:x} 32"])
    assert text(brief).splitlines() == ["u32 v1=0", "for (u32 v2=0; v2<u32(arg2); v2++) {",
        " v1+=mem32[arg1 + u64(v2) * 4]", "}", "return v1"], brief
    assert "while (u32(v2) < u32(arg2))" in text(full) and "v2++" in text(full), full
    assert text(brief) == text(again) and text(first)+"\n"+text(top) == "\n".join(text(brief).splitlines()[:2])
    assert text(back).startswith("jb ") and back["lines"][0]["rva"] == top["lines"][0]["rva"], back
    for bad in bodies(exe, path, [code.replace("72 dd", "76 dd"), code.replace("72 dd", "7c dd"),
            code.replace("83 45 f8 01", "83 45 f8 02"), code.replace("8b 45 fc", "8b 45 f8")]):
        assert "for (" not in bad and "repeat " not in bad, bad


def check_wide_indices(exe, path):
    # A 64-bit subscript, but only the low half is compared with n.
    wide = ("48 85 c9 74 19 85 d2 74 15 31 c0 45 31 c0 44 03 04 81 "
            "48 83 c0 01 39 c2 77 f4 44 89 c0 c3 45 31 c0 44 89 c0 c3")
    normal, flipped = bodies(exe, path, [wide, wide.replace("39 c2 77", "39 d0 72")])
    assert normal == flipped and "for (u64 v1=0; v1<u32(arg2); v1++)" in normal, normal
    assert "if (arg1==0) return 0" in normal and "v2+=mem32[arg1 + v1 * 4]" in normal, normal
    for row in bodies(exe, path, [wide.replace("77 f4", op+" f4") for op in ("73", "7f", "72")] +
                     [wide.replace("c0 01", "c0 02"), wide.replace("39 c2", "39 c1")]):
        assert "for (" not in row and "repeat " not in row, row

    # The element is checked first. Testing the limit after the increment
    # is equivalent only with an empty path and the right exhausted result.
    scan = ("89 d0 85 d2 74 1c 41 89 d0 45 31 c9 eb 09 49 83 c1 01 4d 39 c1 74 0c "
            "42 8b 14 89 85 d2 74 ef 44 89 c8 c3 c3")
    nonzero, zero = bodies(exe, path, [scan, scan.replace("74 ef", "75 ef")])
    assert nonzero.splitlines() == ["for (u64 v1=0; v1<u32(arg2); v1++) {",
        " if (mem32[arg1+v1*4]!=0) return u32(v1)", "}", "return u32(arg2)"], nonzero
    assert zero == nonzero.replace("!=0", "==0"), zero
    ip, = install(path, [bytes.fromhex(scan)])
    full, = query(exe, path, [f"decompile {ip:x} 48"])
    assert "while (mem32[" in text(full) and text(full).count("mem32[") == 1, full
    # A fresh read at exactly the same address after the scan still runs.
    reload = scan.replace("74 1c", "74 1d").replace("74 0c", "74 0d").replace("44 89 c8", "42 8b 04 89")
    body, = bodies(exe, path, [reload])
    assert "while (mem32[" in body and body.count("mem32[") == 2, body
    for row in bodies(exe, path, [scan.replace("74 1c", "75 1c"), scan.replace("74 0c", "75 0c"),
                                  scan.replace("c1 01", "c1 02"), scan.replace("41 89 d0", "41 89 c8"),
                                  scan.replace("c3 c3", "c3 31 c0 c3")]):
        assert "for (" not in row, row


def check_unrolled(exe, path):
    # First element, optional second element, then consecutive pairs.
    # Compare polarity, access order, odd/even test and both short exits.
    pairs = ("48 85 c9 74 6b 85 d2 74 67 8b 01 83 fa 01 74 58 44 8d 42 fe 48 8d 51 04 "
             "4e 8d 44 81 08 4d 89 c1 49 29 d1 41 83 e1 04 74 27 8b 12 39 d0 0f 47 c2 "
             "48 8d 51 08 4c 39 c2 74 2f "+"90 "*23+
             "8b 0a 39 c8 0f 47 c1 8b 4a 04 39 c8 0f 47 c1 48 83 c2 08 4c 39 c2 75 e8 "
             "c3 0f 1f 80 00 00 00 00 31 c0 c3")
    for op, expr in (("47", "min(v1, mem32[arg1+i*4])"), ("42", "max(v1, mem32[arg1+i*4])"),
                     ("4c", "max(i32(v1), i32(mem32[arg1+i*4]))")):
        ip, = install(path, [bytes.fromhex(pairs.replace("0f 47", "0f "+op))])
        full, brief, body, back, again = query(exe, path, [f"decompile {ip:x} 80",
            f"explain {ip:x} 80", f"explain {ip:x} 1 3", "asm @1 1", f"decompile {ip:x} 80"])
        assert text(full) == text(again) and text(full).count("mem32[") == 4, full
        assert text(brief).count("mem32[") == 2 and "for (u64 i=1; i<u32(arg2); i++)" in text(brief), brief
        assert expr in text(body) and back["lines"][0]["rva"] == ip+0x50, (body, back)
    changes = [("85 d2", "85 c9"), ("74 58", "75 58"), ("e1 04", "e1 08"),
               ("74 27", "75 27"), ("74 2f", "75 2f"), ("4a 04", "4a 08"),
               ("0f 47 c1", "0f 42 c1"), ("c2 08", "c2 04"), ("75 e8", "74 e8")]
    for row in bodies(exe, path, [pairs.replace(a,b,1) for a,b in changes]):
        assert "for (u64 i=1" not in row, row


def check_multiple_latches(exe, path):
    # The odd and even arms advance the same index, then use opposite
    # fallthroughs for the same test. The two raw branches must survive.
    split = ("31 c0 81 f9 e8 03 00 00 77 29 85 c9 74 26 31 d2 b8 02 00 00 00 eb 09 "
             "01 d0 83 c2 01 39 d1 74 13 f6 c2 01 75 f2 "
             "44 8d 04 52 83 c2 01 44 01 c0 39 d1 75 ed c3 b8 02 00 00 00 c3")
    ip, = install(path, [bytes.fromhex(split)])
    view, raw, full, again = query(exe, path, [f"explain {ip:x} 48", f"function-asm {ip:x} 64",
        f"decompile {ip:x} 48", f"explain {ip:x} 48"])
    body = text(view)
    assert text(again) == body and "repeat u32(arg1)" in body and "return 0" in body, view
    assert "v1 + v2" in body and "v2 * 3" in body and " & 1" in body, view
    assert text(raw).count("cmp ecx, edx") == 2 and text(full).count("} while ") == 1, (raw, full)
    for changed in bodies(exe, path, [split.replace("39 d1", "39 c1", 1),
            split.replace("74 13", "75 13"), split.replace("83 c2 01", "83 c2 02", 1)]):
        assert "repeat " not in changed, changed
    # Two distinct continues in a top-tested loop. One arm contributes
    # nothing to the result, so its merge must retain the old sum.
    simple, = bodies(exe, path, ["31 c0 31 d2 39 ca 73 0c 83 c2 01 f6 c2 01 74 f4 01 d0 eb f0 c3"])
    assert "while " in simple and " ? " in simple and " & 1" in simple and "return v1" in simple, simple


def check_reductions(exe, path):
    # The first element seeds the accumulator. The remaining count is
    # only valid behind BOTH the n==0 and n==1 bypasses.
    minimum = ("85 d2 74 25 8b 01 83 fa 01 74 1d 44 8d 42 fe 48 8d 51 04 4e 8d 44 81 08 "
               "8b 0a 39 c8 0f 47 c1 48 83 c2 04 4c 39 c2 75 f0 c3 31 c0 c3")
    rows = bodies(exe, path, [minimum, minimum.replace("0f 47", "0f 42"),
        minimum.replace("0f 47", "0f 4f"), minimum.replace("0f 47", "0f 4c")])
    for row, name in zip(rows, ("min", "max", "min", "max")):
        assert "repeat (u32(arg2)-1)" in row and name+"(" in row, row
        assert row.count("mem32[") == 2 and row.index("return 0") < row.index("mem32["), row
    assert all("i32(" in row for row in rows[2:]), rows
    for row in bodies(exe, path, [minimum.replace("85 d2", "85 c9"),
            minimum.replace("42 fe", "42 fd"), minimum.replace("51 04", "51 08"),
            minimum.replace("81 08", "81 04")]):
        assert "repeat " not in row, row

    # EAX starts at zero but the induction and returned index are 64-bit.
    # The in-loop exit sees the old index, the exhausted path returns n.
    search = "31 c0 48 39 d0 73 0b 83 3c 81 00 74 08 48 ff c0 eb f0 48 89 d0 c3"
    found, changed = bodies(exe, path, [search, search.replace("74 08", "75 08")])
    for row in (found, changed):
        assert "while " in row and row.endswith("return arg2") and "mem32[" in row, row
        assert row.index("return v1") < row.index("u64(v1 + 1)"), row
    assert " == 0" in found and " != 0" in changed, (found, changed)


# Multiple returns with unreachable alignment, a shared early exit, and
# ordered effects on the other path. Only static queries inspect these bytes.
marked = ("c7 02 00 00 00 00 48 89 c8 80 39 05 75 06 80 79 01 06 74 04 c3 0f 1f 00 "
          "80 79 02 07 75 f6 48 83 c0 03 c7 02 03 00 00 00 c3")
copyout = ("45 85 c0 75 0b c7 01 0b 00 00 00 31 c0 c3 66 90 41 83 f8 01 74 0c "
           "41 83 f8 02 75 ef 8b 42 04 89 41 04 8b 02 89 01 31 c0 c3")
countdown = "85 c9 74 0e 41 89 c8 31 c0 01 d0 41 ff c8 75 f9 c3 90 31 c0 c3"
previous = "85 c9 74 0e 41 89 c8 44 89 c0 41 ff c8 75 f8 89 02 c3 31 c0 c3"
framed = (start+"89 4d 10 8b 45 10 85 c0 74 0d 83 c0 01 89 02"+finish+" 66 90 31 c0"+finish)
one_exit = ("b8 0a 00 00 00 85 c9 74 25 b8 14 00 00 00 81 f9 e7 03 00 00 77 18 "
            "45 31 c0 b8 0d 00 00 00 66 90 8d 04 40 41 83 c0 01 01 d0 44 39 c1 75 f2 c3")


def check_multiple_exits(exe, path):
    checks = [marked, copyout, countdown, previous, framed, one_exit]
    mark, copy, count, old, balanced, shared = bodies(exe, path, checks)
    assert mark.splitlines() == ["mem32[arg2]=0",
        "if (mem8[arg1]!=5 || mem8[arg1+1]!=6 || mem8[arg1+2]!=7) return arg1",
        "mem32[arg2]=3", "return u64(arg1 + 3)"], mark
    # The load/store order matters when input and output overlap.
    assert copy.count("else if") == 2 and copy.endswith("return 0"), copy
    assert copy.index("mem32[arg1+4]=mem32[arg2+4]") < copy.rindex("mem32[arg1]=mem32[arg2]"), copy
    assert count.startswith("if (u32(arg1)==0) return 0") and "do {" in count, count
    assert "u32 v1=0" in count and "v1+=arg2" in count and "v2--\n} while (v2!=0)" in count, count
    # Dependent updates must read the original step, not the incremented one.
    dependent = ("85 c9 74 24 45 31 c0 31 c0 41 b9 03 00 00 00 90 83 c0 01 45 01 c1 41 01 d0 "
                 "39 c1 75 f3 44 89 c8 c3 0f 1f 80 00 00 00 00 41 b9 03 00 00 00 44 89 c8 c3")
    array = ("85 d2 74 1c 89 d2 31 c0 48 8d 14 91 0f 1f 40 00 03 01 48 83 c1 04 48 39 d1 "
             "75 f5 c3 0f 1f 40 00 31 c0 c3")
    step, read = bodies(exe, path, [dependent, array])
    assert step.index("v3+=v2") < step.index("v2+=arg2") and step.endswith("return v3"), step
    assert read.count("mem32") == 1 and read.index("v1+=mem32[v2]") < read.index("v2+=4"), read
    assert "repeat u32(arg1) {" in step and "v1" not in step, step
    assert "repeat u32(arg2) {" in read and "while" not in read, read
    # Null and length checks share one return and one displayed line.
    # The repeat covers zero length only. Keep the rest in source order.
    guarded_sum = "48 85 c9 74 20 "+array
    guarded_limit = "83 fa 40 77 25 "+guarded_sum
    ips = install(path, [bytes.fromhex(c) for c in (guarded_sum, guarded_limit)])
    for ip in ips:
        brief, full, first, original = query(exe, path, [
            f"explain {ip:x} 64", f"decompile {ip:x} 64", f"explain {ip:x} 1", "asm @1 1"])
        assert text(brief).endswith("\n"+read) and "arg1==0" in text(first), brief
        assert "arg1==0 || u32(arg2)==0" in text(full), full
        assert first["lines"][0]["rva"] == original["lines"][0]["rva"] == ip+3
        if ip == ips[1]:
            assert "64 || arg1==0" in text(first) and "arg2" in text(first), first
    # GCC can also compute one past the last item as base + (n-1)*4 + 4.
    past = array.replace("89 d2 31 c0 48 8d 14 91 0f 1f 40 00", "8d 52 ff 31 c0 48 8d 54 91 04 66 90")
    for variant in bodies(exe, path, [past, array.replace("48 39 d1", "48 39 ca")]):
        assert variant == read, variant
    # Sharing the final RET does not change a reduction. A live index
    # remains in the body even when it also controls the iteration count.
    common = "31 c0 85 d2 74 15 89 d2 48 8d 14 91 0f 1f 40 00 03 01 48 83 c1 04 48 39 d1 75 f5 c3"
    ops = {"03": "+=", "2b": "-=", "33": "^=", "0b": "|=", "23": "&="}
    reductions = bodies(exe, path, [common.replace("03 01", op+" 01") for op in ops])
    for variant, op in zip(reductions, ops.values()):
        assert variant == read.replace("+=mem", op+"mem"), variant
    count = ("31 c0 85 d2 74 20 89 d2 48 8d 14 91 0f 1f 40 00 "
             "45 31 c0 83 39 05 41 0f 94 c0 44 01 c0 48 83 c1 04 48 39 d1 75 ea c3")
    hits, misses, partial = bodies(exe, path, [
        count, count.replace("94 c0", "95 c0"), count.replace("45 31 c0", "45 30 c0")])
    assert "repeat u32(arg2)" in hits and " == 5" in hits and hits.count("mem32[") == 1, hits
    assert misses == hits.replace(" == ", " != "), misses
    assert "repeat " not in partial, partial  # upper 24 bits remain unknown
    carry = ("31 c0 85 d2 74 19 89 d2 48 8d 14 91 0f 1f 40 00 "
             "83 39 01 83 d0 00 48 83 c1 04 48 39 d1 75 f1 c3")
    forms = [("d0 00", "+=", " == "), ("d8 ff", "+=", " != "),
             ("d8 00", "-=", " == "), ("d0 ff", "-=", " != ")]
    variants = [carry.replace("d0 00", op) for op, _, _ in forms]
    for row, (_, update, relation) in zip(bodies(exe, path, variants), forms):
        assert "repeat u32(arg2)" in row and f"v1{update}(mem32[v2]{relation}0)" in row, row
    for row in bodies(exe, path, [carry.replace("83 39 01", "83 01 01"),
                                  carry.replace("d0 00", "d0 01")]):
        assert "repeat " not in row, row
    index, = bodies(exe, path, ["31 c0 85 d2 74 0a 31 c9 01 c8 ff c1 39 d1 75 f8 c3"])
    assert "repeat u32(arg2)" in index and "v1+=v2\n v2++" in index, index
    # A similar latch alone is insufficient. Check stride, extension,
    # bypass value, count identity, side effects, polarity and displacement.
    for variant in bodies(exe, path, [
            array.replace("48 83 c1 04", "48 83 c1 08"),
            array.replace("89 d2 31 c0 48 8d 14 91 0f 1f 40 00", "48 63 d2 31 c0 48 8d 14 91 0f 1f 00"),
            array.replace("31 c0 c3", "b8 07 00 00 00 c3"),
            array.replace("85 d2", "85 c9"),
            array.replace("0f 1f 40 00", "89 01 66 90", 1),
            array.replace("75 f5", "74 f5"),
            common.replace("48 83 c1 04", "48 83 c1 02"),
            past.replace("91 04", "91 08"),
            past.replace("52 ff", "52 fe"),
            dependent.replace("83 c0 01", "83 c0 02")]):
        assert "repeat " not in variant, variant
    # Either view can populate the cache. A page anchored at the repeat
    # still maps back to the first instruction in the loop.
    ip, = install(path, [bytes.fromhex(array)])
    full, head, tail, asm, brief, again = query(exe, path, [
        f"decompile {ip:x} 64", f"explain {ip:x} 2", "next", "asm @1 1",
        f"explain {ip:x} 64", f"decompile {ip:x} 64"])
    assert text(full) == text(again) and "do {" in text(full) and "} while " in text(full), full
    assert text(brief) == read and text(head)+"\n"+text(tail) == "\n".join(read.splitlines()[:4])
    assert tail["lines"][0]["rva"] == asm["lines"][0]["rva"] == ip+16 and "add " in text(asm), asm
    # No sequential order works for mutually dependent updates.
    cyclic = ("85 c9 74 18 41 89 c8 31 c0 ba 01 00 00 00 41 89 c1 01 d0 44 01 ca "
              "41 ff c8 75 f3 c3 31 c0 c3")
    simultaneous, = bodies(exe, path, [cyclic])
    assert "(v1, v2, v3) = (u32(v1 + v2), u32(v2 + v1), u32(v3 - 1))" in simultaneous, simultaneous
    assert "v2=v1\n v1 = u32(v1 - 1)" in old and old.endswith("mem32[arg2]=v2\nreturn v2"), old
    assert "rbp" not in balanced and "return 0" in balanced and "mem32[arg2]=v1" in balanced, balanced
    assert shared.index("return 10") < shared.index("return 20") < shared.index("do {"), shared
    assert "u32(v1 * 3 + arg2)" in shared and shared.endswith("return v1"), shared
    # One invalid exit must keep the entire frame visible. DEC does not
    # define carry and a partial result does not determine RAX.
    broken = [framed.replace("5d", "5b", 1), framed.replace("c4 10", "c4 20", 1),
              framed.replace("74 0d", "74 13"), framed.replace("5d c3", "5d 90", 1)]
    for bad in bodies(exe, path, broken):
        assert "rbp" in bad and "mem32[arg2]=v1" not in bad, bad
    carry, partial = bodies(exe, path, [countdown.replace("75 f9", "72 f9"),
                                       countdown.replace("31 c0 c3", "b0 00 c3")])
    assert "CF" in carry and "arg1" not in partial, (carry, partial)

    sites = install(path, [bytes.fromhex(s) for s in checks])
    first, guard, asm, raw, output, again = query(exe, path, [f"explain {sites[0]:x} 1", "next", "asm @1 1",
        f"function-asm {sites[0]:x} 64", f"decompile {sites[2]:x} 64", f"explain {sites[0]:x} 64"])
    assert text(first)+"\n"+text(guard) == "\n".join(mark.splitlines()[:2])
    assert guard["lines"][0]["rva"] == asm["lines"][0]["rva"] and text(asm).startswith("jnz ")
    assert text(raw).count("ret") == 2 and text(again) == mark
    assert "} while (v2!=0);" in text(output) and "do {;" not in text(output)


def check_cl_shift_observers(exe, path):
    from test_native_large_fields import elf
    from test_native_origin_joins import session, text as lines

    # Pre-shift CMP has known flags. A zero *effective* count preserves
    # them; other counts can change CF/ZF or leave OF undefined.
    prefix = "89 f1 89 f8 83 ff 02 "
    suffix = " 08 85 d2 74 0a 83 c0 07 c3 b8 05 00 00 00 c3 31 c0 c3"
    cases = [
        (prefix+"d3 e0 "+cc+suffix, 7, "shl", "eax")
        for cc in ("70","72","74")
    ]
    cases += [
        ("89 f1 48 89 f8 83 ff 02 48 d3 e8 72"+suffix, 8, "shr", "rax"),
        ("89 f1 48 89 f8 83 ff 02 48 d3 f8 70"+suffix, 8, "sar", "rax"),
        ("89 f1 89 f8 83 ff 02 d3 27 72"+suffix, 7, "shl", "[rdi]"),
        # Force a large routine and ask only at the real shift. A
        # fragment cannot supply old flags or an earlier CL version.
        ("90 "*260+prefix+"d3 e0 72"+suffix, 267, "shl","eax"),
    ]
    for encoded, offset, mnemonic, operand in cases:
        data=bytes.fromhex(encoded)
        path.write_bytes(elf(data))
        site=0x3000+offset
        for compact in (False, True):
            query="explain 3000 64" if offset<16 else f"explain {site:x} 6 0 {site:x}"
            report,raw,repeated=session(exe,path,query,f"asm {site:x} 1",query,compact=compact)
            body="\n".join(lines(report))
            assert report==repeated and len(raw["lines"])==1, (report,raw,repeated)
            ins=raw["lines"][0]
            assert ins["rva"]==site and mnemonic in ins["text"] and operand in ins["text"], raw
            assert any(mnemonic+" " in s and operand in s and "cl" in s for s in body.splitlines()), report


def check_loop_narrow_gpr(exe, path):
    """A physical full GPR return after a modular low-lane recurrence."""
    from test_native_large_fields import elf
    cases = (
        # Distinct register allocation from GSL: R8 induction, RSI cursor.
        (8, 0x0e, "48 85 ff 74 16 31 c9 45 31 c0 49 83 c0 01 02 0e "
                  "48 01 d6 49 39 f8 75 f2 89 c8 c3 31 c0 c3"),
        (16, 0x0e, "48 85 ff 74 17 31 c9 45 31 c0 49 83 c0 01 66 03 0e "
                   "48 01 d6 49 39 f8 75 f1 89 c8 c3 31 c0 c3"),
    )
    for width, at, enc in cases:
        path.write_bytes(elf(bytes.fromhex(enc)))
        for mode in ("--session", "--session-compact"):
            report, raw = map(json.loads, subprocess.check_output(
                [exe, path, mode, "--gpu=off"],
                input=b"explain 3000\nfunction-asm 3000 32\n").splitlines())
            body = "\n".join(r["text"] for r in report["lines"])
            read = next(r["text"] for r in raw["lines"] if r["rva"] == 0x3000 + at)
            assert read == ("add cl, [rsi]" if width == 8 else "add cx, [rsi]"), raw
            assert not report["limited"] and body.count(f"mem{width}[") == 1, report
            assert f"u{width}(" in body and "return " in body, report
            assert "while" in body or "repeat" in body, report


def check_immediate_loop_guard_return(exe, path):
    """Only a proved final constant moves into the original loop guard."""
    from test_native_large_fields import elf
    cases = (
        ("plain", "48 85 ff 74 16 45 31 c0 42 8b 04 82 42 39 04 86 75 0f 49 83 c0 01 49 39 f8 75 ed b8 01 00 00 00 c3 31 c0 c3"),
        ("store", "48 85 ff 74 16 45 31 c0 42 8b 04 82 42 39 04 86 75 0f 49 83 c0 01 49 39 f8 75 ed b8 01 00 00 00 c3 c7 01 09 00 00 00 31 c0 c3"),
        ("read", "48 85 ff 74 16 45 31 c0 42 8b 04 82 42 39 04 86 75 0f 49 83 c0 01 49 39 f8 75 ed b8 01 00 00 00 c3 8b 01 c3"),
        ("nonconstant", "48 85 ff 74 16 45 31 c0 42 8b 04 82 42 39 04 86 75 0f 49 83 c0 01 49 39 f8 75 ed b8 01 00 00 00 c3 44 89 c0 c3"),
    )
    guard = " if (mem32[arg2 + v1 * 4] != v2)"
    prefix = ("if (arg1==0) return 1\nv1=0\nwhile (true) {\n"
              " v2=mem32[arg3 + v1 * 4]\n")
    rest = "\n v3=u64(v1 + 1)\n if (v3 == arg1) return 1\n v1 = v3\n}"
    tails = dict(plain="\nreturn 0", store="\nmem32[arg4]=9\nreturn 0",
                 read="\nreturn mem32[arg4]", nonconstant="\nreturn u32(v1)")
    raw_pair = [{"rva":0x3008,"text":"mov eax, [rdx+r8*4]"},
                {"rva":0x300c,"text":"cmp [rsi+r8*4], eax"}]
    for name, encoded in cases:
        path.write_bytes(elf(bytes.fromhex(encoded)))
        baseline = prefix + guard + " break" + rest + tails[name]
        expected = prefix + guard + " return 0" + rest if name == "plain" else baseline
        for mode in ("--session", "--session-compact"):
            first, raw, detailed = map(json.loads, subprocess.check_output(
                [exe,path,mode,"--gpu=off"],
                input=b"explain 3000 32\nfunction-asm 3000 32\ndecompile 3000 32\n").splitlines())
            assert not first["limited"] and first["lines"]==[{"rva":0x3003,"text":expected}], first
            assert [r for r in raw["lines"] if 0x3008 <= r["rva"] <= 0x300c] == raw_pair, raw
            assert not detailed["limited"] and detailed["lines"][0]["text"].replace(";", "") == baseline, detailed

    # A different constant guard can end before the second physical load.
    # Other outcomes still return 0 or 1 and must not move.
    path.write_bytes(elf(bytes.fromhex("48 85 ff 74 1b 45 31 c0 42 8b 04 82 83 f8 17 74 18 42 39 04 86 75 0f 49 83 c0 01 49 39 f8 75 e8 b8 01 00 00 00 c3 31 c0 c3 b8 02 00 00 00 c3")))
    gate = " if (v2==23)"
    mismatch = "\n if (mem32[arg2 + v1 * 4] != v2) return 0"
    expected = prefix + gate + " return 2" + mismatch + rest
    baseline = prefix + gate + " break" + mismatch + rest + "\nreturn 2"
    for mode in ("--session", "--session-compact"):
        first, raw, detailed = map(json.loads, subprocess.check_output(
            [exe,path,mode,"--gpu=off"],
            input=b"explain 3000 32\nfunction-asm 3000 32\ndecompile 3000 32\n").splitlines())
        assert not first["limited"] and first["lines"]==[{"rva":0x3003,"text":expected}], first
        anchors = {r["rva"]:r["text"] for r in raw["lines"]}
        assert anchors[0x3008] == "mov eax, [rdx+r8*4]"
        assert anchors[0x300f] == "jz +0x3029"
        assert anchors[0x3011] == "cmp [rsi+r8*4], eax"
        assert anchors[0x3029] == "mov eax, 0x02" and anchors[0x302e] == "ret"
        assert not detailed["limited"] and detailed["lines"][0]["text"].replace(";", "") == baseline, detailed


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        exe, path = Path(sys.argv[1]).resolve(), Path(folder)/"ssa.dll"
        check_cl_shift_observers(exe, path.with_suffix(".elf"))
        check_division(exe, path)
        check_masks(exe, path)
        check_flow(exe, path)
        check_call_values(exe, path)
        check_call_declarations(exe, path)
        check_accessors(exe, path)
        check_load_comparisons(exe, path)
        check_mask_stores(exe, path)
        check_read_uses(exe, path)
        check_join_values(exe, path)
        check_join_copies(exe, path)
        check_shared_guards(exe, path)
        check_guard_ranges(exe, path)
        check_indexed(exe, path)
        check_wide_indices(exe, path)
        check_unrolled(exe, path)
        check_multiple_latches(exe, path)
        check_loop_narrow_gpr(exe, path.with_suffix(".elf"))
        check_immediate_loop_guard_return(exe, path.with_suffix(".elf"))
        check_reductions(exe, path)
        check_multiple_exits(exe, path)
