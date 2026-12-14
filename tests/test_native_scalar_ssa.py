"""Value recovery across integer branches and loops. No fixture is executed."""
from pathlib import Path
import json
import random
import struct
import subprocess
import sys
import tempfile

from test_native_query import program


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
    assert "if (v2 == 0) {" in guard and guard.count("v3 = ") == 2 and guard.endswith("return v3"), guard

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


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        exe, path = Path(sys.argv[1]).resolve(), Path(folder)/"ssa.dll"
        check_division(exe, path)
        check_flow(exe, path)
        check_multiple_exits(exe, path)
