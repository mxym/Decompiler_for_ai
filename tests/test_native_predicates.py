"""Static x86-64 predicates and vector expressions. The fixtures are never executed."""
from pathlib import Path
import json
import subprocess
import re
import struct
import sys
import tempfile

from test_native_callsite import run, text
from test_native_query import assert_branch_equivalent, image as pe_image, program
from cli_views import session_row


def views(exe, path, bodies):
    data, ips = program([bytes.fromhex(body) for body in bodies])
    path.write_bytes(data)
    replies = run(exe, path, [f"explain {ip:x} 40" for ip in ips])
    return [text(reply) for reply in replies]


def check_fixed_branches(exe, root):
    path = root/"decisions.dll"

    def verdict(answer):
        line = answer["lines"][0]["text"]
        return True if "always taken" in line else False if "never taken" in line else None

    # Evaluate each condition over every possible CL. An outcome seen
    # for just one input must be preserved even at a signed endpoint.
    def flags(n, op, k):
        x = (n-k) & 255 if op=="cmp" else n & k if op=="test" else n | k
        c = op=="cmp" and n<k
        z, s, p = x==0, x>=128, x.bit_count()%2==0
        o = op=="cmp" and bool((n^k)&(n^x)&128)
        return o, c, z, c or z, s, p, s!=o, z or s!=o

    bodies, expected = [], []
    for op, prefix, values in (("cmp", "80 f9", (0,1,127,128,255)), ("test", "f6 c1", (0,127,255)),
                               ("or", "80 c9", (1,128,255))):
        for k in values:
            cases = [flags(n, op, k) for n in range(256)]
            for cc in range(16):
                answers = {f[cc//2]!=bool(cc&1) for f in cases}
                expected.append(answers.pop() if len(answers)==1 else None)
                bodies.append(bytes.fromhex(prefix)+bytes((k,0x70+cc,1,0xc3,0xc3)))
    blob, starts = program(bodies)
    path.write_bytes(blob)
    queries = [f"branch {ip+3:x}" for ip in starts]
    replies = run(exe, path, queries)
    compact = run(exe, path, queries, mode="--session")
    for ip, reply, brief, want in zip(starts, replies, compact, expected):
        assert verdict(reply) is want and verdict(brief) is want, (reply, brief, want)
        assert_branch_equivalent(reply, brief, ip+3, ip+6)

    # Reaching another Jcc constrains only unchanged flags. The same
    # consumer on two converging paths needs compatible outcomes on both.
    cases = [
        ("31 c0 74", True), ("66 39 d2 75", False), ("48 29 c9 72", False),
        ("85 d2 74 04 31 c0 eb 02 39 db 74", True),
        ("85 d2 74 04 31 c0 eb 02 39 d1 74", None),
        ("39 d1 72 05 ff c0 73", True), ("39 d1 72 05 ff c0 76", None),
        ("39 d1 72 00 73", None), ("39 d1 72 01 90 73", None),
        ("f9 ff c0 76", True), ("31 c0 d3 e2 74", None), ("31 c0 f7 e2 74", None),
        ("66 0f 2e c0 74", True), ("66 0f 2e c0 7a", None), ("66 0f 2e c1 74", None),
        ("f9 76", True), ("f9 77", False), ("f8 76", None), ("f9 74", None),
        ("f7 d9 77", False), ("19 c9 76", True), ("19 c9 74", None), ("19 c9 7b", False),
        ("d0 e8 78", False), ("d0 f8 70", False), ("c0 f8 02 70", None),
        ("c0 e0 08 74", True), ("c0 e0 08 72", None), ("c0 e0 07 74", None),
        ("6b f9 00 70", False), ("81 c1 00000080 7c", True),
        ("31 c0 e8 00 00 00 00 74", None), ("31 c0 74 02 ff e2 31 c0 74", None),
        ("f6 01 00 74", True), ("f0 83 21 00 74", True),
    ]
    bodies = [bytes.fromhex(s+" 01 c3 c3 c3") for s,_ in cases]
    blob, starts = program(bodies)
    path.write_bytes(blob)
    sites = [ip+len(body)-5 for ip,body in zip(starts,bodies)]
    replies = run(exe, path, [f"branch {ip:x}" for ip in sites])
    for reply, (_,want) in zip(replies,cases):
        assert verdict(reply) is want, (reply,want)
    assert f"via +0x{starts[5]+2:x} fall-through" in text(replies[5])
    assert "partial" in replies[-3]["scope"] and "xor eax, eax" in text(replies[-3])
    at = sites[-2]
    rows = run(exe, path, [f"guards {at+2:x}", f"guards {at+3:x}", f"branch {at:x} 1", "next",
                           f"asm @1 1", f"branch {at:x}", f"asm func:{starts[-1]:x}"])
    assert "impossible edge" in text(rows[0]) and "fixed edge" in text(rows[1])
    assert all("test byte ptr [rcx]" in text(rows[i]) for i in (0,1,3,4))
    assert rows[2]["lines"]+rows[3]["lines"] == rows[5]["lines"] and verdict(rows[2]) is True
    assert "lock and" in text(replies[-1]) and "lock and" in text(rows[-1])
    compact = run(exe, path, [f"branch {at:x} 1", "next", f"branch {at:x}"], mode="--session")
    assert compact[0]["lines"] + compact[1]["lines"] == compact[2]["lines"], compact
    assert compact[1]["lines"] == rows[3]["lines"] and verdict(compact[0]) is True

    # A backwards near branch, a prefix, a counter branch, an
    # out-of-image target and a non-branch cannot share one formatter.
    blob, starts = program([bytes.fromhex("85 c9 " + code + " c3 c3") for code in
                            ("0f 85 f8ffffff", "2e 75 01", "e3 01", "0f 85 0000feff", "90")])
    path.write_bytes(blob)
    queries = [f"branch {start+2:x}" for start in starts[:-1]]
    full = run(exe, path, queries)
    compact = run(exe, path, queries, mode="--session")
    assert compact[0]["lines"][0]["text"] == f"jnz +0x{starts[0]:x}", compact[0]
    for a, b in zip(full[1:4], compact[1:4]):
        assert a["lines"] == b["lines"], (a, b)
    for mode in ("--session=full", "--session"):
        error = json.loads(subprocess.check_output([exe, path, "--json=v1", mode], input=f"branch {starts[-1]+2:x}\n".encode()))
        assert "conditional branch" in error["error"], error


def check_branch_values(exe, root):
    path = root/"totals.dll"
    # A loaded byte is unknown but its zero extension cannot reach 256.
    # A sign extension can reach it under an unsigned comparison.
    cases = [
        ("b8 03000000 89 c2 85 d2 78", False, "edx=3"),
        ("0f b6 01 3d 00010000 73", False, "movzx"),
        ("0f be 01 3d 00010000 73", None, ""),
        ("31 c0 b4 40 a9 00400000 75", True, "mov ah"),
        ("b0 00 66 85 c0 74", None, ""), ("b4 00 84 c0 74", None, ""),
        ("b8 01000000 88 d4 84 c0 75", True, "al=1"),
        ("31 c0 0f 94 c0 83 f8 02 73", False, ""), ("0f 94 c0 83 f8 02 73", None, ""),
        ("ba 01000000 f7 e1 85 d2 74", None, ""),
        ("ba 01000000 0f 44 d0 85 d2 74", None, ""),
        ("b8 ffffffff 89 c2 48 83 fa ff 74", False, "mov edx, eax"),
        ("ba 03000000 89 d0 31 d2 39 d0 77", True, "eax=3 edx=0"),
        ("b8 01000000 e8 00 00 00 00 85 c0 75", None, ""),
        ("85 c9 74 05 b8 01000000 85 c0 75", None, ""),
        ("69 c1 00000000 85 c0 74", True, "eax=0"),
        ("89 d0 c1 e0 0a a9 00010000 74", True, "shl"),
        ("83 e1 07 83 c1 08 83 f9 10 7c", True, ""),
        ("83 e1 07 83 c1 08 83 f9 0f 7c", None, ""),
        ("0f b6 01 0f b6 4a 01 c1 e0 08 ff c0 01 c8 74", False, ""),
        ("31 c0 8b 11 01 d0 72", False, "eax=0"),
        ("b8 ffffff7f 83 c0 01 70", True, "eax=0x7fffffff"),
        ("b8 ffffffff ff c0 74", True, "eax=0xffffffff"),
        ("b8 00000080 f7 d8 70", True, "eax=0x80000000"),
        ("b8 01000000 ff c8 76", True, ""),
        ("b8 01000000 0f ba e0 20 72", True, "eax=1"),
        ("b8 01000000 0f ba 21 00 72", None, ""),
        ("b0 80 d0 e0 70", True, "al=128"),
        ("b0 81 c0 e0 02 70", None, ""),
        ("b0 80 c0 f8 0e 72", True, "al=128"),
        ("48 b8 f8ffffffffffff7f 48 39 c8 72", None, "cmp rax, rcx ; rax=0x7ffffffffffffff8"),
        ("ba 04000000 85 11 74", None, "edx=4"),
        ("31 d2 39 d0 75", None, "edx=0"),
        ("b8 03000000 b4 01 39 c8 72", None, "eax=0x103"),
        # A single direct predecessor preserves the physical inputs.
        # A join, counted loop, call or stack reload blocks the extension.
        ("b8 03000000 85 c9 74 01 c3 83 f8 03 75", False, "eax=3"),
        ("b8 03000000 85 c9 74 05 83 f8 03 75", False, "eax=3"),
        ("b8 03000000 eb 01 cc 39 c8 72", None, "eax=3"),
        ("b8 03000000 85 d2 74 02 31 c0 83 f8 03 75", None, ""),
        ("b9 01000000 e2 01 c3 85 c9 74", None, ""),
        ("b8 03000000 85 c9 74 01 c3 e8 00000000 83 f8 03 75", None, ""),
        ("c7 44 24 08 04000000 85 c9 74 01 c3 83 7c 24 08 04 74", None, ""),
        # New flags, but the same GPRs retain an incoming edge constraint.
        ("83 f9 05 74 01 c3 83 f9 06 72", True, "taken after +0x"),
        ("83 f9 05 74 05 83 f9 05 74", False, "fall-through after +0x"),
        ("85 c9 74 01 c3 83 f9 01 72", True, "via +0x"),
        ("85 c9 75 01 c3 85 c9 74", False, "via +0x"),
        ("83 f9 07 77 01 c3 83 f9 08 73", True, "via +0x"),
        ("83 f9 fd 7c 01 c3 83 f9 00 7d", False, "via +0x"),
        ("f6 c1 0f 74 01 c3 f6 c1 04 75", False, "via +0x"),
        ("f6 c1 0f 75 01 c3 f6 c1 3f 74", False, "via +0x"),
        ("84 c9 78 01 c3 80 f9 7f 77", True, "via +0x"),
        ("80 f9 ff 75 01 c3 80 f9 fe 76", True, "via +0x"),
        ("39 d1 72 01 c3 89 c7 39 d1 73", False, "via +0x"),
        ("39 d1 72 01 c3 ff c2 39 d1 73", None, ""),
        ("83 f9 05 74 01 c3 88 d5 83 f9 06 72", None, ""),
        ("83 f9 05 74 01 c3 48 83 f9 06 72", None, ""),
        ("83 f9 05 74 00 83 f9 06 72", None, ""),
        ("83 39 05 74 01 c3 83 39 06 72", None, ""),
        ("83 f9 05 74 01 c3 e8 00000000 83 f9 06 72", None, ""),
        # A copy can determine flags while both register values are unknown.
        ("48 89 c8 48 39 c8 75", False, "mov rax, rcx"),
        ("48 89 c8 89 11 39 c1 74", True, "mov rax, rcx"),
        ("48 89 c8 38 ec 7a", True, "mov rax, rcx"),
        ("89 c8 39 c1 72", False, "mov eax, ecx"),
        ("89 c8 48 39 c1 74", None, ""),
        ("89 c8 29 c8 74", True, "mov eax, ecx"),
        ("89 c8 31 c8 75", False, "mov eax, ecx"),
        ("0f b6 c1 38 c8 74", True, "movzx eax, cl"),
        ("0f b6 c1 66 39 c8 74", None, ""),
        ("88 ec 38 ec 74", True, "mov ah, ch"),
        ("88 ec 38 c8 74", None, ""),
        ("89 c8 85 d2 74 01 c3 39 c1 74", True, "mov eax, ecx"),
        ("89 c8 85 d2 0f 44 ca 39 c1 74", None, ""),
        ("89 c8 f7 e2 39 c1 74", None, ""),
        ("89 c8 e8 00000000 39 c1 74", None, ""),
        ("b0 05 39 c8 72", None, ""),
        ("b8 03000000 e8 00000000 39 c8 72", None, ""),
        ("31 c9 ba 04000000 85 d1 74", True, "ecx=0"),
        ("0f b6 01 83 e0 07 83 c8 10 a9 10000000 74", False, "or eax"),
    ]
    bodies = [bytes.fromhex(code+" 01 c3 c3") for code,_,_ in cases]
    blob, starts = program(bodies)
    path.write_bytes(blob)
    sites = [ip+len(body)-4 for ip,body in zip(starts,bodies)]
    queries = [q for ip in sites for q in (f"branch {ip:x}", f"guards {ip+3:x} 1")]
    rows = run(exe,path,queries)
    compact = run(exe,path,queries,mode="--session")
    for expected, mode in ((rows, "--session=full"), (compact, "--session")):
        reverse = run(exe,path,queries[::-1],mode=mode)
        assert [text(row) for row in expected] == [text(row) for row in reverse[::-1]]
    for i, (full, brief) in enumerate(zip(rows,compact)):
        assert [r["rva"] for r in full["lines"]] == [r["rva"] for r in brief["lines"]]
        # Only unknown, representable integer edges may switch to a
        # predicate. Literal verdicts and their supporting writes stay intact.
        if not i%2:
            assert_branch_equivalent(full, brief, sites[i//2], sites[i//2]+3)
        elif cases[i//2][1] is not None:
            assert text(full) == text(brief), (full, brief)
        else:
            assert "fixed edge" not in text(brief) and "impossible edge" not in text(brief)
            # Compact predicates may replace the CMP but must still
            # carry a register threshold learned from earlier writes.
            detail = cases[i//2][2].split(" ; ")[-1]
            assert detail in text(brief), brief
    for (_,want,detail),branch,guard in zip(cases,rows[::2],rows[1::2]):
        for row,yes,no in ((branch,"always taken","never taken"), (guard,"fixed edge","impossible edge")):
            assert (yes in text(row)) == (want is True) and (no in text(row)) == (want is False), row
            assert detail in text(row), row
    # Only the last OR is needed. Do not attribute the outcome to the
    # earlier load or AND. The instructions remain in raw assembly.
    assert f"from +0x{starts[-1]+6:x} or eax" in text(rows[-1])
    assert f"from +0x{starts[-2]:x} ecx=0" in text(rows[-3]) and "edx=4" not in text(rows[-3])
    assert all("eax=" not in text(row) for row in rows[-8:-4])
    assert "movzx" in text(run(exe,path,[f"asm func:{starts[-1]:x}"])[0])


def check_stack_branches(exe, root):
    path = root/"stored-thresholds.dll"
    put = "c7 44 24 08 04000000 "
    compare = "83 7c 24 08 04 74"
    load = "8b 44 24 08 83 f8 04 74"
    cases = [
        (put+compare,True,"mem32=4"),
        (put+load,True,"eax=4"),
        ("b8 04000000 89 44 24 08 "+compare,True,"mem32=4"),
        ("48 c7 44 24 08 ffffffff 80 7c 24 0f ff 74",True,"mem8=255"),
        ("48 c7 44 24 08 ffffffff 0f be 44 24 0f 83 f8 ff 74",True,"eax=0xffffffff"),
        ("48 c7 44 24 08 ffffffff 0f b6 44 24 0f 83 f8 ff 74",False,"movzx"),
        (put+"48 83 ec 20 83 7c 24 28 04 74",True,"mem32=4"),
        (put+"48 89 e5 83 7d 08 04 74",True,"mem32=4"),
        ("0f 57 c0 f3 0f 11 44 24 08 83 7c 24 08 00 74",True,"mem32=0"),
        ("b8 00040000 89 44 24 08 80 7c 24 09 04 74",True,"mem8=4"),
        ("b8 00000400 89 44 24 08 80 7c 24 0a 04 74",True,"mem8=4"),
        ("0f 57 c0 0f 11 04 24 48 83 7c 24 08 00 74",True,"mem64=0"),
        ("0f 57 c0 f3 0f 10 c1 0f 11 04 24 48 83 7c 24 08 00 74",True,"mem64=0"),
        ("f3 0f 10 01 0f 11 04 24 80 7c 24 0f 00 74",True,"mem8=0"),
        (put+"39 4c 24 08 75",None,"mem32=4"),
        (put+"8b 44 24 08 39 c8 75",None,"eax=4"),
        ("b8 04000000 88 44 24 08 "+compare,None,""),
        (put+"c6 44 24 0a 01 "+compare,None,""),
        (put+"48 89 02 "+compare,None,""),
        (put+"48 8d 54 24 08 89 02 "+compare,None,""),
        (put+"48 83 ec 20 "+compare,None,""),
        (put+"e8 00000000 "+compare,None,""),
        ("c7 45 08 04000000 83 7d 08 04 74",None,""),
        ("48 89 e5 c7 45 08 04000000 48 89 d5 83 7d 08 04 74",None,""),
        ("85 c9 74 08 "+put+load,None,""),
        (put+"0f ba 64 24 08 04 72",None,""),
        ("0f 57 c0 0f 28 c1 0f 11 04 24 48 83 7c 24 08 00 74",None,""),
        ("0f 57 c0 f3 0f 10 c1 0f 11 04 24 48 83 7c 24 02 00 74",None,""),
        ("0f 57 c0 0f 11 04 24 89 4c 24 0c 48 83 7c 24 08 00 74",None,""),
    ]
    bodies = [bytes.fromhex(code+" 01 c3 c3") for code,_,_ in cases]
    data,starts = program(bodies)
    path.write_bytes(data)
    sites = [ip+len(body)-4 for ip,body in zip(starts,bodies)]
    queries = [q for ip in sites for q in (f"branch {ip:x}",f"guards {ip+3:x} 1")]
    for mode in ("--session=full","--session"):
        rows = run(exe,path,queries,mode=mode)
        reverse = run(exe,path,queries[::-1],mode=mode)
        assert [text(row) for row in rows]==[text(row) for row in reverse[::-1]]
        for (_,want,detail),branch,guard in zip(cases,rows[::2],rows[1::2]):
            for row,y,n in ((branch,"always taken","never taken"),(guard,"fixed edge","impossible edge")):
                assert (y in text(row))==(want is True) and (n in text(row))==(want is False),row
                assert detail in text(row) and text(row).count("movzx")<=1,row
                if not detail:
                    assert not re.search(r" ; (?:mem\d+|eax)=",text(row)),row
    # The same byte slices are available to an explicit origin request.
    byte,high,changed = run(exe,path,[
        f"origin {starts[10]+9:x},mem8[rsp+10]",
        f"origin {starts[11]+7:x},mem64[rsp+8]",
        f"origin {starts[-3]+10:x},mem64[rsp+8]"])
    assert text(byte)==f"u8(4) ; from +0x{starts[10]:x}"
    assert text(high)==f"u64(0) ; from +0x{starts[11]:x}"
    # MOVAPS replaced the zero vector with an input. Its upper half
    # is traceable but its value cannot settle the branch above.
    assert "u64(" not in text(changed) and "xorps" not in text(changed), changed
    assert "store bits 64..127" in text(changed) and "entry xmm1[64..127]" in text(changed), changed
    assert [line["rva"] for line in changed["lines"]]==[starts[-3]+6,starts[-3]+3,starts[-3]], changed


def check_entry_reads(exe, root):
    # The names refer to incoming register bytes, irrespective of how
    # many arguments a source declaration might have. A spill counts.
    path = root/"input-reads.dll"
    cases = [
        ("89 d0 c3", [("rdx",0)]),
        ("44 89 c8 c3", [("r9",0)]),
        ("31 c9 89 c8 c3", []),
        ("b1 01 0f b6 c1 c3", []),
        ("b1 01 0f b6 c5 c3", [("rcx",2)]),
        ("89 4c 24 08 c3", [("rcx",0)]),
        ("8b 42 04 c3", [("rdx",0)]),
        ("d3 e0 c3", [("rcx",0)]),
        ("f3 a4 c3", [("rcx",0)]),
        ("0f 1f 41 00 c3", []),
        ("31 c0 75 01 c3 89 d0 c3", []),
        ("69 c1 00000000 85 c0 75 01 c3 89 d0 c3", [("rcx",0)]),
        ("85 c9 74 02 31 d2 89 d0 c3", [("rcx",0),("rdx",6)]),
        ("85 c9 74 03 89 d0 c3 44 89 c0 c3", [("rcx",0),("rdx",4),("r8",7)]),
        ("f3 0f 10 c1 f3 0f 58 c2 c3", [("xmm1",0),("xmm2",4)]),
        ("f3 0f 10 c1 f2 0f 58 c2 c3", [("xmm0",4),("xmm1",0),("xmm2",4)]),
        ("66 0f ef c0 f2 0f 58 c1 c2 0000", [("xmm1",4)]),
        ("e8 00000000 c3", None),
        ("85 c9 74 05 e8 00000000 c3", None),
        ("ff e1", None), ("eb fe", None), ("c2 0800", None),
    ]
    stack = [
        ("8b 44 24 28 c3", (5,0)),
        ("48 83 ec 28 8b 44 24 58 48 83 c4 28 c3", (6,4)),
        ("55 48 89 e5 f2 0f 10 45 30 5d c3", (5,4)),
        ("8b 44 24 20 c3", None),  # home space
        ("89 44 24 28 8b 44 24 28 c3", None),
        ("88 44 24 29 8b 44 24 28 c3", None),
        ("89 02 8b 44 24 28 c3", None),  # possible alias
        ("8d 44 24 28 c3", None),
        ("31 c0 75 01 c3 8b 44 24 28 c3", None),
    ]
    blob, starts = program([bytes.fromhex(code) for code,_ in cases+stack])
    path.write_bytes(blob)
    queries = [f"guards {ip:x}" for ip in starts]
    rows = run(exe,path,queries)
    reverse = run(exe,path,queries[::-1],mode="--session")
    assert [row["scope"] for row in rows] == [row["scope"] for row in reverse[::-1]]
    prefix = "Win64 entry arg regs read: "
    for ip,(_,want),row in zip(starts,cases,rows):
        if want is None:
            assert prefix not in row["scope"], row
            continue
        fields = ",".join(f"{reg}@+0x{ip+offset:x}" for reg,offset in want)
        assert row["scope"].endswith(prefix+(fields or "none")) and not row["lines"], row
    for ip,(_,want),row in zip(starts[len(cases):],stack,rows[len(cases):]):
        assert prefix in row["scope"], row
        if want:
            slot,offset = want
            assert f"arg{slot} slot@+0x{ip+offset:x}" in row["scope"], row
        else:
            assert " slot@" not in row["scope"], row
    interior,plain,entry = run(exe,path,["guards 1002","explain 1000","guards 1000"])
    assert prefix not in str(interior) and prefix not in str(plain) and entry==rows[0]


def check_prefix_reads(exe, root):
    path = root/"prefix-reads.dll"
    # Only the witnessed instruction is reported. A register store or
    # copy neither proves a subsequent computation nor a parameter count.
    cases = [
        ("48 89 4c 24 08 48 8b 4c 24 08 85 c9 ff d0 c3", [("rcx:store",0)]),
        ("4c 8b c9 45 33 c0 41 83 f8 02 48 8b 42 08 ff d0 c3", [("rcx:copy",0),("rdx:addr",10)]),
        ("48 8b 42 08 85 c9 74 02 31 d2 ff d0 44 89 c0 c3", [("ecx:test",4),("rdx:addr",0)]),
        ("85 c9 74 03 ff d0 c3 44 89 c8 c3", [("ecx:test",0),("r9d:copy",7)]),
        ("31 c0 75 03 ff d0 c3 44 89 c0 c3", []),  # unreachable
        ("b1 04 85 c9 ff d0 c3", [("ecx:part-test",2)]),
        ("ff d1 c3", [("rcx:call",0)]), ("ff e2", [("rdx:jmp",0)]),
        ("ff 52 08 c3", [("rdx:addr",0)]), ("ff d0 48 8b 42 08 c3", []),
        ("f3 0f 58 c1 f2 0f 59 54 24 28 44 0f b6 54 24 32 ff d0 c3",
         [("xmm0.lo32:addss",0),("xmm1.lo32:addss",0),("xmm2.lo64:mulsd",4),
          ("slot5:mulsd",4),("slot6+2:movzx8",10)]),
        ("f3 0f 10 c1 f2 0f 58 c2 ff d0 c3",
         [("xmm0[32..63]:addsd",4),("xmm1.lo32:copy",0),("xmm2.lo64:addsd",4)]),
        ("c5 f3 2a c2 ff d0 c3", [("edx:vcvtsi2sd",0),("xmm1[64..127]:copy",0)]),
        ("f3 0f 10 44 24 28 ff d0 c3", [("slot5:movss",0)]),
        ("48 83 ec 28 8b 44 24 50 48 8b 54 24 58 ff d0 48 83 c4 28 c3",
         [("slot5:mov32",4),("slot6:mov64",8)]),
        ("4c 8b dc 48 83 ec 28 41 8b 43 28 41 8b 53 30 ff d0 48 83 c4 28 c3",
         [("slot5:mov32",7),("slot6:mov32",11)]),
        ("4c 8b dc 41 b3 01 41 8b 43 28 ff d0 c3", []),
        ("89 54 24 28 8b 44 24 28 ff d0 c3", [("edx:store",0)]),
        ("88 54 24 29 8b 44 24 28 ff d0 c3", [("dl:store",0)]),
        ("89 11 8b 44 24 28 ff d0 c3", [("rcx:addr",0),("edx:store",0)]),
        ("8b 44 24 20 ff d0 c3", []),  # home space
        ("8b 44 24 28 44 8b 44 24 30 44 8b 4c 24 38 8b 4c 24 40 8b 54 24 48 ff d0 c3",
         [(f"slot{n}:mov32",off) for n,off in enumerate((0,4,9,14,18),5)]),
    ]
    complete = ["f3 0f 58 44 24 28 c3","8b 44 24 28 0f af 44 24 30 03 44 24 38 23 44 24 40 c3"]
    blob, starts = program([bytes.fromhex(code) for code,_ in cases]+[bytes.fromhex(code) for code in complete])
    path.write_bytes(blob)
    queries = [f"guards {ip:x}" for ip in starts]
    normal = run(exe,path,queries)
    reverse = run(exe,path,queries[::-1],mode="--session")
    assert [r["scope"] for r in normal]==[r["scope"] for r in reverse[::-1]]
    marker = "; Win64 prefix reads (partial): "
    for ip,(_,expected),row in zip(starts,cases,normal):
        markers = ",".join(f"{kind}@+0x{ip+offset:x}" for kind,offset in expected)
        assert row["scope"].partition(marker)[2]==markers and not row["lines"], row
        assert "entry arg regs read" not in row["scope"]
    assert f"arg5 slot@+0x{starts[-2]:x}" in normal[-2]["scope"]
    assert all(f"arg{i} slot@" in normal[-1]["scope"] for i in range(5,9))
    interior,asm,entry = run(exe,path,[f"guards {starts[0]+5:x}",f"asm func:{starts[0]:x}",queries[0]])
    assert marker not in str(interior) and marker not in str(asm) and entry==normal[0]


def check_copy_consumers(exe, root):
    path = root/"copied-inputs.dll"
    # A second witness must use the unchanged copy. The destination
    # register itself contributes no additional incoming argument.
    positive = [
        ("4889d1 4885c9", "rdx:copy", "test(rcx)", 3),
        ("89d0 83f807", "edx:copy", "cmp(eax)", 2),
        ("488b442428 8b4008", "slot5:mov64", "addr(rax)", 5),
        ("8b442428 85c0", "slot5:mov32", "test(eax)", 4),
        ("f3440f10442428 f3410f58c0", "slot5:movss", "addss(xmm8)", 7),
        ("440f28d9 f2410f59c3", "xmm1:copy", "mulsd(xmm11)", 4),
        ("8b442428 " + "90 "*15 + "85c0", "slot5:mov32", "test(eax)", 19),
    ]
    negative = [
        "89c8 31c0 85c0", "4889c8 b001 4885c0", "89c8 0f44c7 85c0",
        "89c8 4885c0", "4889d0 ffd3 4885c0", "4889d0 7401 90 4885c0",
        "8b442428 89442438", "f30f10442428 f20f58c8", "f20f10442428 f30f58c8",
        "f30f10442428 c5fc77 f30f58c8", "f30f10442428 c5fc57c0 f30f58c8",
        "8b442428 " + "90 "*14 + "b002 85c0",
    ]
    codes = [code for code, *_ in positive] + negative
    data, starts = program([bytes.fromhex(code+" ffd3 c3") for code in codes])
    path.write_bytes(data)
    queries = [f"guards {ip:x}" for ip in starts]
    rows = run(exe,path,queries)
    again = run(exe,path,queries[::-1],mode="--session")
    assert [r["scope"] for r in rows] == [r["scope"] for r in again[::-1]]
    for ip,row,(_,src,use,offset) in zip(starts,rows,positive):
        assert f"{src}@+0x{ip:x}->{use}@+0x{ip+offset:x}" in row["scope"], row
    assert "rcx:" not in rows[0]["scope"]
    for row in rows[len(positive):]:
        assert "->" not in row["scope"], row


def check_forwarded_reads(exe, root):
    path = root/"forwarded-reads.dll"
    # Leave a register in place and read it in the direct target.
    # Both the transfer site and the actual read have to be available.
    test = "85 d2 45 85 c9 c3"
    cases = [
        ("",test,False,[("edx","test",0),("r9d","test",2)]),
        ("89 c2",test,False,[("r9d","test",2)]),
        ("89 d0",test,False,[("r9d","test",2)]),  # prefer the direct EDX read
        ("","f2 0f 58 c1 c3",True,[("xmm0.lo64","addsd",0),("xmm1.lo64","addsd",0)]),
        ("f2 0f 10 ca","f2 0f 58 c1 c3",False,[("xmm0.lo64","addsd",0)]),
        ("85 c9","85 c9 8b 02 c3",False,[("rdx","addr",2)]),
        ("","89 c2 85 d2 c3",False,[]), ("","31 d2 85 d2 c3",False,[]),
        ("b2 01","85 d2 c3",False,[]), ("0f 44 d0","85 d2 c3",False,[]),
        ("","74 01 c3 85 d2 c3",False,[]), ("","ff d0 85 d2 c3",False,[]),
        ("","8b 44 24 28 c3",True,[]),  # no inherited stack layout
    ]
    calls = [bytes.fromhex(prefix+("e9 00000000" if tail else "e8 00000000 c3")) for prefix,_,tail,_ in cases]
    data,starts = program(calls+[bytes.fromhex(target) for _,target,_,_ in cases])
    expected = {}
    for i,(prefix,_,_,reads) in enumerate(cases):
        pc = starts[i]+len(bytes.fromhex(prefix))
        dest = starts[i+len(cases)]
        struct.pack_into("<i",data,512+pc-0x1000+1,dest-(pc+5))
        expected[starts[i]] = [f"{reg}:fwd@+0x{pc:x}->{op}@+0x{dest+off:x}" for reg,op,off in reads]
    path.write_bytes(data)
    for mode,order in (("--session=full",list(expected)),("--session",list(reversed(expected)))):
        rows = run(exe,path,[f"guards {ip:x}" for ip in order],mode=mode)
        for ip,row in zip(order,rows):
            scope = row["scope"]
            assert scope.count(":fwd@")==len(expected[ip]) and all(f in scope for f in expected[ip]), row
            assert "slot5" not in scope and "entry arg regs read" not in scope


def check_forwarded_copies(exe, root):
    path = root/"forwarded-copies.dll"
    # Copy, transfer and consumer are distinct instructions. An input
    # may be forwarded unchanged after a copy or passed in a new slot.
    cases = [
        ("4889cb", "488b4108", False, [("rcx:copy",0,"addr(rcx)",0)]),
        ("4889ca 4889f1", "4885d2", False, [("rcx:copy",0,"test(rdx)",0)]),
        ("488b4c2428", "4885c9", True, [("slot5:mov64",0,"test(rcx)",0)]),
        ("660f28cb", "f20f5809", False, [("xmm3:copy",0,"addsd(xmm1)",0)]),
        ("89d1 448b442428", "85c9 4585c0", False,
         [("edx:copy",0,"test(ecx)",0),("slot5:mov32",2,"test(r8d)",2)]),
        ("89d1", "4885c9", False, []),  # only low 32 bits came from EDX
        ("4889ca b201", "4885d2", False, []),
        ("4889cb 31c9", "488b4108", False, []),
        ("4889ca 7401 90", "4885d2", False, []),
        ("4889ca", "0f44c2", False, []),
        ("488b4c2428", "4889cb", False, []),  # another copy only
        ("488b4c2428", "31c9 4885c9", False, []),
        ("488b4c2428", "ffd3 4885c9", False, []),
        ("488b4c2428", "7401 90 4885c9", False, []),
        ("f30f104c2428", "f20f58c1", False, []),
        ("488b5c2428", "4885db", False, []),  # not a Win64 argument register
    ]
    calls = [bytes.fromhex(prefix+("e900000000" if tail else "e800000000c3")) for prefix,_,tail,_ in cases]
    data, starts = program(calls+[bytes.fromhex(body+" c3") for _,body,_,_ in cases])
    expected = {}
    for i,(prefix,_,_,reads) in enumerate(cases):
        start, dest = starts[i], starts[i+len(cases)]
        pc = start+len(bytes.fromhex(prefix))
        struct.pack_into("<i",data,512+pc-0x1000+1,dest-(pc+5))
        expected[start] = [f"{name}@+0x{start+at:x}->fwd@+0x{pc:x}->{op}@+0x{dest+off:x}"
                           for name,at,op,off in reads]
    path.write_bytes(data)
    queries = [f"guards {ip:x}" for ip in expected]
    rows = run(exe,path,queries)
    again = run(exe,path,queries[::-1],mode="--session")
    assert [r["scope"] for r in rows] == [r["scope"] for r in again[::-1]]
    for row,wanted in zip(rows,expected.values()):
        scope = row["scope"]
        assert scope.count("->fwd@")==len(wanted) and all(s in scope for s in wanted), row
    assert "rdx:" not in rows[1]["scope"] and "rcx:" not in rows[2]["scope"]


def check_paired_tests(exe, root):
    path = root/"order-pairs.dll"
    prefix = "31 c0 45 31 c0 39 d1 "

    def pair(lhs, rhs, operation="44 29 c0", between=""):
        return bytes.fromhex(prefix+f"0f {lhs} c0 {between} 41 0f {rhs} c0 {operation} c3")

    cases = [
        pair("9f", "9c"), pair("9e", "9d"), pair("97", "92"), pair("97", "96"),
        pair("9c", "94", "44 09 c0"), pair("9f", "9c", "44 31 c0"),
        pair("93", "95", "44 21 c0"), bytes.fromhex("31 c0 39 d1 0f 97 c0 83 d8 00 c3"),
        pair("9f", "92"), pair("9f", "9c", between="39 d1"),
        pair("9f", "9c", between="83 fa 02"), pair("9f", "9c")[4:],
    ]
    data, ips = program(cases)
    path.write_bytes(data)
    rows = [text(row) for row in run(exe, path, [f"explain detail=full {ip:x} 30" for ip in ips])]
    assert "u32(i32(arg1) <=> i32(arg2))" in rows[0], rows[0]
    assert "u32(i32(arg2) <=> i32(arg1))" in rows[1], rows[1]
    assert all("return u32(u32(arg1) <=> u32(arg2));" in rows[i] for i in (2, 7)), rows
    assert "u32(arg1) > u32(arg2) ? 1 : -1" in rows[3], rows[3]
    assert "i32(arg1) <= i32(arg2)" in rows[4] and " || " not in rows[4], rows[4]
    assert "u32(arg1) != u32(arg2)" in rows[5] and " ^ " not in rows[5], rows[5]
    assert "u32(arg1) > u32(arg2)" in rows[6] and " && " not in rows[6], rows[6]
    # Mixed signedness, a fresh CMP (even with identical text), or
    # unknown bits above SETcc's low byte invalidate the transformation.
    assert all("<=>" not in row for row in rows[8:]), rows


def check_loop_steps(exe, root):
    # Conditional transfers can re-enter the comparison without taking
    # the increment. Such updates cannot become part of the latch.
    def loop(step, compare, jump="75", prefix=""):
        body = bytes.fromhex(f"89 01 {step} {compare} {jump}")
        return bytes.fromhex(prefix)+body+bytes([255-len(body), 0xc3])

    cases = [
        loop("48 83 c0 01", "48 83 f8 7a"), loop("48 83 e8 01", "48 39 d0"),
        loop("48 83 c0 08", "48 39 c2"), loop("83 c0 ff", "39 d0", "7f"),
        loop("48 ff c0", "48 39 d0", "72"), loop("48 ff c8", "48 39 10"),
        loop("48 83 c0 08", "48 39 d0", prefix="45 85 c0 74 06"),
        loop("48 83 c0 08", "39 d0"), loop("48 83 c0 08", "48 39 c0"),
    ]
    data, ips = program(cases)
    path = root/"increments.dll"
    path.write_bytes(data)
    pages = run(exe, path, [f"explain {ip:x} 40" for ip in ips] +
                ["explain 1000 1 2", "asm @1 1", "explain detail=full 1000 40", "explain 1000 40"])
    rows = list(map(text, pages[:len(ips)]))
    for i, predicate in enumerate(("++rax != 122", "--rax != rdx", "rdx != (rax+=8)",
                                   "i32(--eax) > i32(edx)", "u64(++rax) < u64(rdx)")):
        assert rows[i]=="do {\n [rcx]=eax\n} while ("+predicate+")\nret", rows[i]
    assert "rax--\n} while ([rax] != rdx)" in rows[5], rows[5]
    assert "rax+=8\nL" in rows[6] and "goto " in rows[6], rows[6]
    assert "rax+=8\n} while (eax != edx)" in rows[7], rows[7]
    assert "rax+=8\n} while (rax != rax)" in rows[8], rows[8]
    step, asm, full, again = pages[-4:]
    assert step["lines"][0]["rva"]==asm["lines"][0]["rva"]==0x1002
    assert text(asm).startswith("add rax") and "++rax" not in text(full)
    assert text(step)==rows[0].splitlines()[2] and text(again)==rows[0]


def check_choices(exe, root):
    # A chain of comparisons with a shared pair of exits. In each triple
    # the last element is the selected result when the jump is taken.
    def body(tests, prefix="", result=False):
        code = bytearray.fromhex(prefix)
        fixes = []
        for op, jump, side in tests:
            code += bytes.fromhex(op+" "+jump)
            fixes.append((len(code), side))
            code.append(0)
        targets = {}
        for value in (1-side, side):
            targets[value] = len(code)
            if result:
                code += bytes.fromhex("b8")+value.to_bytes(4, "little")
                code += bytes.fromhex("eb 05" if value!=side else "5d c3")
            else:
                code += bytes.fromhex("c7 02")+(100+value).to_bytes(4, "little")+b"\xc3"
        for pos, value in fixes:
            code[pos] = targets[value]-pos-1
        return bytes(code)

    def equals(op, *values):
        return [(op+" "+v, "74", 1) for v in values]

    group = [("83 f8 08", "74", 1), ("83 f8 04", "7f", 0), ("83 f8 01", "7d", 1)]
    codes = [
        body(group), body(group, "55 48 89 e5 89 11 8b 01", True),
        body(equals("3c", "09", "0d", "0a")), body(equals("80 fc", "09", "20")),
        body(equals("48 83 f8", "ff", "00", "01")), body(equals("66 83 f8", "ff", "00", "01")),
        body([("83 f8 00", "7c", 0), ("83 f8 03", "72", 1)]),
        body([("3c fe", "72", 0), ("3c ff", "76", 1)]),
        body(equals("80 39", "09", "0d", "0a")),  # three actual memory reads
        body([("83 f8 09", "74", 1), ("83 c0 01 83 f8 0a", "74", 1)]),
        body([("83 f8 09", "74", 1), ("80 fc 11", "74", 1)]),  # high byte
        body([("83 f8 09", "74", 1), ("83 f9 0a", "74", 1)]),  # other register
        body(group, "45 85 c0 74 05"),  # independent entry after the first comparison
        # Signed split, then unsigned bounds in both subtrees.
        bytes.fromhex("3c 00 7c 0a 3c 08 74 11 3c 03 76 0d eb 04 3c fe 73 07 "
                      "c7 02 64 00 00 00 c3 c7 02 65 00 00 00 c3"),
    ]
    data, ips = program(codes)
    path = root/"choices.dll"
    path.write_bytes(data)
    replies = run(exe, path, [f"{cmd} {ip:x} 48" for ip in ips
                              for cmd in ("explain detail=full", "explain", "explain detail=full")])
    assert replies[::3] == replies[2::3]
    rows = [text(reply) for reply in replies[1::3]]
    for i, expr in ((0, "eax not in {1..4,8}"), (2, "al not in {9,10,13}"), (3, "ah not in {9,32}"),
                    (4, "i64(rax) not in {-1..1}"), (5, "i16(ax) not in {-1..1}")):
        assert rows[i]==f"if ({expr}) {{\n mem32[rdx]=100\n ret\n}}\nmem32[rdx]=101\nret", rows[i]
    assert "eax=bool(eax in {1..4,8})\npop rbp\nreturn eax" in rows[1], rows[1]
    assert rows[6].startswith("if (u32(eax) <= 2) {\n mem32[rdx]=101"), rows[6]
    assert rows[7].startswith("if (u8(al) > 253) {\n mem32[rdx]=101"), rows[7]
    assert rows[8].count("mem8[rcx]")==3, rows[8]
    assert "eax+=1" in rows[9] and "eax != 10" in rows[9], rows[9]
    assert "ah != 17" in rows[10] and "ecx != 10" in rows[11], rows[10:12]
    assert all(" in {" not in r for r in rows[8:12])
    assert "r8d && eax == 8" in rows[12] and "eax in {1..4}" in rows[12], rows[12]
    assert rows[13]=="if (i8(al) not in {-2..3,8}) {\n mem32[rdx]=100\n ret\n}\nmem32[rdx]=101\nret", rows[13]


def check_sparse(exe, root):
    # A single set cannot fit. Each cut must leave the next comparison
    # reachable on a miss and the same store reachable on every hit.
    def chain(values, opcode="3d", width=4):
        head = bytes.fromhex(opcode)
        step = len(head)+width+6
        code = bytearray()
        for i, value in enumerate(values):
            code += head+(value%(1<<(8*width))).to_bytes(width, "little")+b"\x0f\x84"
            code += (step*(len(values)-i-1)+7).to_bytes(4, "little")
        return code+bytes.fromhex("c7 02 64 00 00 00 c3 c7 02 65 00 00 00 c3")

    values = list(range(1, 256, 4))
    path = root/"sparse.dll"
    path.write_bytes(program([chain(values)])[0])
    a, b, c = run(exe, path, ["explain 1000 40", "asm func:1000 256", "explain 1000 40"])
    assert a==c and text(b).count("cmp eax,")==len(values)
    rows = [line.strip() for line in text(a).splitlines()]
    groups = (len(rows)-4)//2
    assert 1<groups<=4 and rows[groups:]==["mem32[rdx]=100", "ret"]+["}"]*groups+["mem32[rdx]=101", "ret"], rows
    actual = []
    for row in rows[:groups]:
        match = re.fullmatch(r"if \(eax not in \{([0-9,]+)\}\) \{", row)
        assert match, row
        actual.extend(map(int, match[1].split(",")))
    assert actual==values, actual

    # Repeated literals, adjacent runs spanning the sign bit and runs
    # crossing zero in signed order. The 64-bit CMP sign-extends imm32.
    wide = [(i*0x1234567+0x80000000)&0xffffffff for i in range(192)]
    data, ips = program([
        chain([129, 127, 126, 128, 128, 126, 127, 129], "3c", 1),
        chain([255, 1, 0, 255, 0, 1, 2, 0], "80 fc", 1),
        chain([-2147483648, 999, -1, 0, 1, 1000, 2147483647, 998, -1, 0, 999], "48 3d"),
        chain([0, 1, 1, 2, 0, 3, 4, 0, 2]), chain([128]*10, "3c", 1), chain(wide),
    ])
    path.write_bytes(data)
    result = run(exe, path, [f"explain {ip:x} 512" for ip in ips])
    for row, expr in zip(result, (
        "u8(al) not in {126..129}", "i8(ah) not in {-1..2}",
        "i64(rax) not in {-0x80000000,-1..1,998..0x3e8,0x7fffffff}", "u32(eax) > 4", "u8(al) != 128",
    )):
        assert text(row).startswith("if ("+expr+") {\n mem32[rdx]=100"), row
    lists = re.findall(r"\bin \{([^}]+)\}", text(result[-1]))
    assert len(lists)>1 and all(len(s)<=110 for s in lists), lists
    recovered = [int(number, 0)&0xffffffff for s in lists for number in s.split(",")]
    assert sorted(recovered)==sorted(wide), recovered


def check_float(exe, root):
    # The store is the fallthrough of Jcc. Unordered sets all three
    # tested flags, even for quiet NaNs accepted by UCOMIS[SD].
    jumps = (0x72, 0x73, 0x76, 0x77, 0x7a, 0x7b, 0x74, 0x75)
    inputs = [(-1., 0.), (0., -0.), (1., 0.), (float("nan"), 0.), (0., float("nan"))]

    def store(j, x, y):
        pf = x != x or y != y
        cf, zf = pf or x < y, pf or x == y
        return not dict(zip(jumps, (cf, not cf, cf or zf, not (cf or zf), pf, not pf, zf, not zf)))[j]

    forms = [
        ("0f 2e 01 0f 28 d0", "xmm0.f32", "f32[rcx]", False),
        ("66 0f 2f c1 8d 42 01", "xmm0.f64", "xmm1.f64", False),
        ("c5 f8 2e c1 89 c8", "xmm0.f32", "xmm1.f32", False),
        ("0f 2f c1 89 42 04", "xmm0.f32", "xmm1.f32", True),
        ("66 0f 2e 01 0f 28 c2", "xmm0.f64", "f64[rcx]", True),
    ]
    # Compact guards describe the requested edge, which can be either
    # of the complementary predicates. Check all eight hardware outcomes
    # for both widths using the same unordered and signed-zero examples.
    compact = root/"fp-guards.dll"
    guards = []
    for compare in ("0f 2e 01", "66 0f 2f c1", "c5 f8 2e c1"):
        guards.extend(bytes.fromhex(f"{compare} {j:x} 01 c3 c3") for j in jumps)
    data, starts = program(guards)
    compact.write_bytes(data)
    commands = [f"guards {ip+len(body)-delta:x} 1" for ip, body in zip(starts,guards) for delta in (2,1)]
    replies = run(exe,compact,commands,mode="--session")
    cases = [(form, j) for form in forms for j in jumps]
    rows = views(exe, root/"ordered.dll", [f"{form[0]} {j:x} 02 89 02 c3" for form, j in cases])
    for i, (((_, a, b, saved), j), body) in enumerate(zip(cases, rows)):
        exprs = {}
        for term, test in [(f"{a} >= {b}", float.__ge__), (f"{a} > {b}", float.__gt__),
                           (f"isunordered({a}, {b})", lambda x, y: x != x or y != y),
                           (f"islessgreater({a}, {b})", lambda x, y: x < y or x > y)]:
            values = [test(*pair) for pair in inputs]
            exprs[term] = values
            negated = "!"+term if term.startswith("is") else "!("+term+")"
            exprs[negated] = [not v for v in values]
        if i<len(guards):
            for taken,reply in enumerate(replies[2*i:2*i+2]):
                condition, sep, rest = text(reply).partition(" @0x")
                assert sep and rest.endswith((" ->0x" if taken else " else 0x")+
                                              f"{starts[i]+len(guards[i])-1:x}"), reply
                result = {k.replace(" ", ""): v for k,v in exprs.items()}[condition]
                assert result == [store(j,*pair) != bool(taken) for pair in inputs], reply
        lines = body.splitlines()
        assert lines[-2].startswith("if (") and lines[-2].endswith(") [rdx]=eax"), body
        expr = lines[-2][4:-len(") [rdx]=eax")]
        if saved:
            assert lines[0].startswith("cond=") and expr in ("cond", "!cond"), body
            outcomes = [v != (expr == "!cond") for v in exprs[lines[0][5:]]]
        else:
            assert "cond=" not in body, body
            outcomes = exprs[expr]
        assert outcomes == [store(j, *pair) for pair in inputs], (hex(j), body)
        if "[rcx]" in b:
            assert body.count("[rcx]") == 1, body


def check_float_branches(exe, root):
    path = root/"thresholds.dll"
    cases = [
        ("0f 57 c9 0f 2e c1 77", "xmm0.f32 > 0", None),
        ("c5 f0 57 c9 c5 f8 2e c1 74", "!islessgreater(xmm0.f32, 0)", None),
        ("0f 57 c9 0f 2e c1 7a", "isnan(xmm0.f32)", None),
        ("0f 57 c0 66 0f 2e 01 7b", "!isnan(f64[rcx])", None),
        ("0f 57 c0 0f 2e c1 76", "!(0 > xmm1.f32)", None),
        ("0f 57 c9 66 0f ef c0 66 0f 2e c1 7a", "isnan(0)", False),
        ("0f 57 c9 0f 2e c9 7b", "!isnan(0)", True),
        ("0f 57 c9 0f 28 d1 0f 28 cb 0f 2e c2 77", "xmm0.f32 > 0", None),
        ("0f 57 c9 0f 28 d1 0f 28 cb 0f 2e c1 77", "xmm0.f32 > xmm1.f32", None),
        ("0f 57 c9 66 0f 2e c1 0f 28 ca 77", "xmm0.f64 > 0", None),
        ("0f 57 c9 f3 0f 10 cb 66 0f 2e c1 77", "xmm0.f64 > xmm1.f64", None),
        ("0f 57 c9 e8 00000000 0f 2e c1 77", "xmm0.f32 > xmm1.f32", None),
        ("85 d2 74 03 0f 57 c9 0f 2e c1 77", "xmm0.f32 > xmm1.f32", None),
        ("0f 57 c9 85 d2 74 01 c3 0f 2e c1 77", "xmm0.f32 > 0", None),
        ("0f 57 c9 85 d2 74 01 c3 0f 57 c0 0f 2e c1 7a", "isnan(0)", False),
        ("0f 57 c9 85 d2 74 03 0f 28 ca 0f 2e c1 77", "xmm0.f32 > xmm1.f32", None),
    ]
    bodies = [bytes.fromhex(code+" 01 c3 c3") for code,_,_ in cases]
    data,starts = program(bodies)
    path.write_bytes(data)
    sites = [ip+len(body)-4 for ip,body in zip(starts,bodies)]
    rows = run(exe,path,[q for ip in sites for q in (f"branch {ip:x}",f"guards {ip+3:x} 1")])
    for (_,expr,want),branch,guard in zip(cases,rows[::2],rows[1::2]):
        for row,y,n in ((branch,"always taken","never taken"),(guard,"fixed edge","impossible edge")):
            assert "taken when "+expr in text(row) and "comis" in text(row), row
            assert (y in text(row))==(want is True) and (n in text(row))==(want is False), row

    def scalars(pairs, *, writable=False, reloc=False):
        data = pe_image()
        # A zero and a scalar constant. Keep the original memory operand
        # even when its value can replace a term in the condition.
        commands = []
        for i,(raw,direct) in enumerate(pairs):
            entry = 0x1000+32*i
            code = bytes.fromhex("0f 57 c9 66 0f 2e 0d" if direct else "f2 0f 10 05")
            code += struct.pack("<i",0x2000+8*i-entry-len(code)-4)
            if not direct:
                code += bytes.fromhex("0f 57 c9 66 0f 2e c1")
            ip = entry+len(code)
            code += bytes.fromhex("77 01 c3 c3")
            pos = 0x200+32*i
            data[pos:pos+len(code)] = code
            struct.pack_into("<Q",data,0x400+8*i,raw)
            struct.pack_into("<III",data,0x480+12*i,entry,entry+len(code),0)
            cmds = [f"branch {ip:x}",f"guards {ip+3:x}"]
            commands.extend([*cmds,f"asm func:{entry:x}",*cmds])
        struct.pack_into("<II",data,0x98+136,0x2080,12*len(pairs))
        if writable:
            struct.pack_into("<I",data,0x98+240+40+36,0xc0000040)
        if reloc:
            struct.pack_into("<II",data,0x98+152,0x20c0,12)
            struct.pack_into("<IIHH",data,0x4c0,0x2000,12,0xa000,0xa008)
        path.write_bytes(data)
        answers = run(exe,path,commands)
        assert answers[::5]==answers[3::5] and answers[1::5]==answers[4::5]
        return [text(row) for row in answers[::5]]

    two = 0x4004000000000000
    pairs = [(two,False),(two,True)]
    uncertain = [1,0x8000000000000001,0x7ff0000000000000,0x7ff8000000000000]
    moved,direct,zero,*others = scalars(pairs+[(bits,False) for bits in [1<<63,*uncertain]])
    assert "always taken" in moved and "2.5 > 0" in moved
    assert "never taken" in direct and "0 > 2.5" in direct
    assert "never taken" in zero and "-0.0 > 0" in zero
    assert all("xmm0.f64 > 0" in row and " taken from " not in row for row in others)
    for flags in ({"writable":True},{"reloc":True}):
        moved,direct = scalars(pairs,**flags)
        assert "xmm0.f64 > 0" in moved and "0 > f64[image+0x2008]" in direct


def check_order(exe, root):
    cases = [
        "3b 05 42000000 8d 72 01 75 02 89 02 c3",   # RIP from the original comparison
        "44 3b 8f e8020000 48 8d 34 c5 00000000 7f 02 89 02 c3",
        "3b 41 04 89 51 04 74 02 89 02 c3",         # overwrite the compared cell
        "3b 44 91 04 b6 07 75 02 89 02 c3",         # partial write to the index
        "3b 41 04 b1 07 74 02 89 02 c3",            # partial write to the base
        "84 c0 f3 0f 10 11 48 8b 01 74 02 89 02 c3",  # RAX overwrites AL
        "0f 2f c1 89 02 8b 42 04 77 02 89 01 c3",
        "0f 2e c1 0f 28 ca 72 02 89 02 c3",         # right FP operand overwritten
        "0f 2e c9 8d 42 01 7a 02 89 02 c3",
        "74 02 89 02 0f 2f c1 89 02 77 02 89 01 c3",  # entry at the comparison
    ]
    rows = views(exe, root/"measurements.dll", cases)
    assert "esi=rdx+1\nif (eax == [image+0x1048])" in rows[0], rows[0]
    assert "rsi=rax*8\nif (i32(r9d) <= i32([rdi+744]))" in rows[1], rows[1]
    assert "cond=eax != [rcx+4]\n[rcx+4]=edx\nif (cond)" in rows[2] and rows[2].count("[rcx+4]")==2, rows[2]
    assert "cond=eax != [rcx+rdx*4+4]\ndh=7\nif (!cond)" in rows[3], rows[3]
    assert "cond=eax != [rcx+4]\ncl=7\nif (cond)" in rows[4], rows[4]
    assert "cond=al\nxmm2={f32[rcx]}\nrax=[rcx]\nif (cond)" in rows[5], rows[5]
    assert "cond=xmm0.f32 > xmm1.f32\n[rdx]=eax\neax=[rdx+4]\nif (!cond)" in rows[6], rows[6]
    assert "cond=xmm0.f32 >= xmm1.f32\nxmm1=xmm2\nif (cond)" in rows[7], rows[7]
    assert "if (!isnan(xmm1.f32))" in rows[8], rows[8]
    label = rows[9].splitlines()[0].split()[-1]
    assert label.startswith("L") and label+": cond=" in rows[9], rows[9]

    # Independent assignments can reuse the temporary. An edge skipping
    # the second assignment must not reuse the earlier decision.
    pair = "0f 2f c1 89 02 77 {} 89 01 0f 2e c2 89 01 72 02 89 02 c3"
    separate, shared = views(exe, root/"decisions.dll", [pair.format(d) for d in ("02", "07")])
    uses = [line for line in separate.splitlines() if "cond" in line]
    assert uses == ["cond=xmm0.f32 > xmm1.f32", "if (!cond) [rcx]=eax",
                    "cond=xmm0.f32 >= xmm2.f32", "if (cond) [rdx]=eax"], separate
    assert "cond" not in shared and "ucomiss" in shared and "CF" in shared, shared


def check_results(exe, root):
    cases = [
        "83 e8 01 89 02 74 03 89 42 04 c3",
        "80 e3 04 f3 0f 10 11 79 02 89 02 c3",
        "66 41 ff c8 89 02 78 02 89 01 c3",
        "d1 e0 89 02 75 02 89 01 c3",
        "83 e8 01 b4 03 74 02 89 02 c3",                # AH
        "83 e8 01 66 0f 7e c0 74 02 89 02 c3",          # MOVD to EAX
        "83 e8 01 f3 0f 2c c6 74 02 89 02 c3",          # CVTTSS2SI to EAX
        "83 e8 01 89 02 74 03 89 42 04 11 d0 c3",       # carry remains live
        "83 e8 01 89 02 74 03 89 42 04 9f c3",          # LAHF
        "ff c0 89 02 76 03 89 42 04 c3",                # INC preserves CF
        "ff c0 89 02 74 03 89 42 04 11 d0 c3",
        "d3 e0 89 02 75 02 89 01 c3",                   # shift count may be zero
        "c1 e0 20 89 02 75 02 89 01 c3",
    ]
    dec, mask, narrow, shift, *raw = views(exe, root/"counters.dll", cases)
    assert "eax-=1\n[rdx]=eax\nif (eax) [rdx+4]=eax" in dec, dec
    assert "bl&=4\nxmm2={f32[rcx]}\nif (i8(bl) < 0)" in mask, mask
    assert "r8w--\n[rdx]=eax\nif (i16(r8w) >= 0)" in narrow, narrow
    assert "eax<<=1\n[rdx]=eax\nif (!eax)" in shift, shift
    for body in raw:
        assert "ZF" in body and body.startswith(("sub ", "inc ", "shl ")), body


def check_latches(exe, root):
    # The condition refers to the old counter, before the next iteration's
    # value was copied into EDX. A bypass of the comparison invalidates it.
    loop = "8d 42 ff 83 fa 09 89 c2 88 49 01 77 f3 "
    count, fp, *raw = views(exe, root/"iterations.dll", [
        loop+"c3", "89 02 0f 2f c1 0f 28 c2 76 f6 c3",
        loop+"11 c8 c3", "74 06 "+loop+"c3", "74 0b "+loop+"c3"])
    assert "cond=u32(edx) > 9\n edx=eax\n [rcx+1]=cl\n} while (cond)" in count, count
    assert "cond=xmm0.f32 > xmm1.f32\n xmm0=xmm2\n} while (!cond)" in fp, fp
    for body in raw:
        assert "cmp edx, 9" in body and "cond=" not in body, body


def check_observers(exe, root):
    cases = [
        "0f 2e c1 c5 fc 28 c2 72 02 89 02 c3",         # YMM alias
        "0f 2e c1 0f 93 c0 72 02 89 02 c3",            # SETNB
        "0f 2e c1 ff c0 76 02 89 02 c3",               # mixed provenance for CF and ZF
        "0f 2e c1 0f 28 d0 7a 04 75 02 89 02 c3",      # shared with another branch
        "74 03 0f 2e c1 0f 28 d0 72 02 89 02 c3",      # alternate entry at MOVAPS
        "74 06 0f 2e c1 0f 28 d0 72 02 89 02 c3",      # alternate entry at JB
    ]
    cases += ["0f 2e 01 0f 28 d0 72 02 89 02 "+reader+" c3" for reader in ("11 d0", "9f", "9c 58")]
    for body in views(exe, root/"observers.dll", cases):
        assert "ucomiss" in body and "cond=" not in body and ".f32" not in body, body

    # Only re-express stable register inputs after a second flags user.
    # Neither flags producer nor the conditional write can disappear.
    stable = ["39 d0 "+op+" 74 02 89 02 c3" for op in ("0f 95 01", "0f 45 d9", "0f 95 c4", "0f 45 c1")]
    store, move, high_byte, register = views(exe, root/"shared.dll", stable)
    assert "cmp eax, edx\nsetnz [rcx]\nif (eax != edx)" in store, store
    assert "cmp eax, edx\ncmovnz ebx, ecx\nif (eax != edx)" in move, move
    for body in (high_byte, register):
        assert "cmp eax, edx" in body and "if (!ZF)" in body, body

    # The two adjacent comparisons have identical branches. The second
    # helper can still observe carry, so its caller must retain UCOMISS.
    head = "0f 2e c1 72 02 89 02 e9 04000000"
    dead, _, live, _ = views(exe, root/"totals.dll", [head, "03 c1 c3", head, "11 c8 c3"])
    assert "if (xmm0.f32 >= xmm1.f32)" in dead and "ucomiss" not in dead, dead
    assert "ucomiss" in live and "CF" in live, live


def guarded(op):
    # Keep the compact function view even for tiny expressions.
    return f"48 85 c9 74 {len(bytes.fromhex(op))+2:02x} {op} 89 02 c3"


def check_selections(exe, root):
    cases = [
        "0f 2e c1 0f 97 c4", "66 0f 2e 01 0f 9a 02", "66 0f 2e c1 0f 45 c2",
        "0f 2e 01 89 01 0f 9b 02",             # write the compared address
        "f6 01 80 8b 01 0f 95 42 01",          # normalize the mask to zero or one
        "83 f9 01 b9 99020000 48 0f 45 ca",    # compare the old ECX
        "83 f9 01 b9 ffffffff 48 0f 45 ca",    # zero-extend the new ECX
        "83 f9 01 66 b9 ff00 48 0f 45 ca",     # CX leaves upper bits intact
        "83 f9 01 8b 08 48 0f 45 ca",          # load the default on both outcomes
        "0f 2e c1 0f 45 02",                   # memory CMOV always reads
        "0f 2e c1 0f 97 c0 11 d2", "0f 2e c1 0f 45 c2 9f", "0f 2e c1 0f 45 c2 0f 95 c2",
        "74 03 0f 2e c1 0f 97 c0",             # independent entry at SETcc
    ]
    rows = views(exe, root/"selections.dll", map(guarded, cases))
    expected = [
        "ah=(xmm0.f32 > xmm1.f32)",
        "mem8[rdx]=(isunordered(xmm0.f64, f64[rcx]))",
        "eax=(islessgreater(xmm0.f64, xmm1.f64) ? edx : eax)",
        "cond=!isunordered(xmm0.f32, f32[rcx])\n [rcx]=eax\n mem8[rdx]=cond",
        "cond=(mem8[rcx] & u8(-128)) != 0\n eax=[rcx]\n mem8[rdx+1]=cond",
        "rcx=(ecx != 1 ? rdx : 665)", "rcx=(ecx != 1 ? rdx : u32(-1))",
        "cond=ecx != 1\n cx=255\n rcx=(cond ? rdx : rcx)",
        "cond=ecx != 1\n ecx=[rax]\n rcx=(cond ? rdx : rcx)",
    ]
    for row, expr in zip(rows, expected):
        assert row=="if (rcx) {\n "+expr+"\n [rdx]=eax\n}\nret", row
    assert "cmovnz eax, [rdx]" in rows[9], rows[9]
    for raw in rows[len(expected):]:
        assert "ucomiss" in raw and "cond=" not in raw and "?" not in raw, raw

    # Compare only the low dword across a widening move. Neither a wider
    # input nor a high byte is preserved by the same operation.
    good, full, high = views(exe, root/"widths.dll", [case+" 76 02 89 02 c3" for case in
        ("83 f9 01 48 63 c9", "48 83 f9 01 48 63 c9", "80 fd 01 0f b6 cd")])
    assert good.startswith("rcx=i32(ecx)\nif (u32(ecx) > 1)"), good
    assert full.startswith("cmp rcx, 1") and high.startswith("cmp ch, 1"), (full, high)


def check_compact_guards(exe, root):
    # The second operand is a potentially faulting read. Preserve the
    # first guard, and let only the compact view join the two checks.
    path = root/"compact-guards.dll"
    guard = "83 f9 04 74 07 83 3a 06 74 02 89 01 e9 0f000000"
    helpers = ["03 c1 c3", "11 c8 c3", "85 d2 9f c3", "9c 58 c3", "0f 45 c1 c3"]
    image, ips = program([bytes.fromhex(body) for helper in helpers for body in (guard, helper)])
    path.write_bytes(image)
    first = "if (ecx != 4 && mem32[rdx] != 6) [rcx]=eax"
    for order in (("explain detail=full", "explain"), ("explain", "explain detail=full")):
        replies = run(exe, path, [session_row(mode, "1000 40") for mode in (*order, "fields", "asm func:",
                                                                 "explain", "explain detail=full")])
        brief, full = replies[4:]
        assert brief == replies[order.index("explain")] and full == replies[order.index("explain detail=full")]
        assert text(brief).splitlines() == [first, "jmp +0x1020"], brief
        assert text(full).count("flags = cmp32(") == 2 and text(full).count("mem32[rdx]") == 1, full
        assert [line["text"].split()[0] for line in replies[3]["lines"]] == ["cmp", "jz", "cmp", "jz", "mov", "jmp"]
    # ADC, an undefined AF observer, PUSHF and CMOV keep the flags live.
    for row in run(exe, path, [f"explain {ip:x} 40" for ip in ips[2::2]]):
        assert text(row).count("cmp ") == 2 and "&&" not in text(row), row
    # Evict the first plan, then alternate single-row pages in both views.
    commands = [f"explain detail=full {ip:x} 1" for ip in ips[1:]]
    commands.extend(["explain 1000 1", "explain detail=full 1000 1", "explain 1000 1 1", "explain detail=full 1000 1 2"])
    a, b, c, d = run(exe, path, commands)[-4:]
    for row, expected, address in ((a, first, 0x1000), (b, "flags = cmp32(ecx, 4);", 0x1000),
                                   (c, "jmp +0x1020", 0x100c), (d, "flags = cmp32(mem32[rdx], 6);", 0x1005)):
        assert text(row).strip() == expected and row["lines"][0]["rva"] == address, row


def check_view_ownership(exe, root):
    # A local indirect call enters the second comparison, so a compact
    # layout must leave its label and cannot combine the two conditions.
    path = root/"guard-entry.dll"
    entry = bytes.fromhex("48 8d 05 07000000 ff d0 83 f9 04 74 07 83 3a 06 74 02 89 01 e9 06000000")
    others = [bytes.fromhex(f"89 c8 83 c0 {i:02x} c3") for i in range(1, 8)]
    data, ips = program([entry, bytes.fromhex("03 c1 c3"), *others])
    path.write_bytes(data)
    modes = ("explain", "explain detail=full")
    cold = {m: run(exe, path, [f"{m} entry 40"])[0] for m in modes}
    for reply in cold.values():
        body = text(reply)
        assert "-> +0x100e" in body and "L100e:" in body and "goto L1015" in body, reply
    assert "&&" not in text(cold["explain"]) and text(cold["explain detail=full"]).count("flags = cmp32(") == 2

    fill = [f"explain {ip:x} 1" for ip in ips[2:]]
    for source, other in (modes, modes[::-1]):
        # With eight entries the seventh unrelated function replaces
        # the source's arena while its alternative is still in use.
        first, second = f"{source} entry 40", f"{other} entry 40"
        skip = 2 if other == "explain" else 3
        rows = run(exe, path, [first, second, *fill, second, f"{other} entry 1 {skip}",
                               "next", "asm @1 1", "asm func:entry 20", first])
        assert rows[0] == rows[-1] == cold[source] and rows[1] == rows[-6] == cold[other], rows
        label, raw, assembly = rows[-4:-1]
        assert text(label).startswith("L100e:") and label["lines"][0]["rva"] == 0x100e, label
        assert text(raw).startswith("cmp ") and raw["lines"][0] == assembly["lines"][4], raw
        # If the source is itself the next victim, rebuild the other view.
        assert run(exe, path, [first, *fill, second])[-1] == cold[other]


def check_scales(exe, root):
    # Each guarded call lands at the next aligned function. Only the
    # first helper overwrites all flags before any possible observation.
    cases = []
    for helper in ("f3 0f 59 c0 03 c1 c3", "11 c8 c3", "85 d2 9f c3", "f3 0f 59 c0 9c 58 c3"):
        for op in ("8b c1 c1 e0 03", "6b c1 07", "d3 e0", "c1 e0 20"):
            size = len(bytes.fromhex(op))
            cases.extend((f"48 85 c9 74 {size+5:02x} {op} e8 {6-size:02x}000000 c3", helper))
    rows = views(exe, root/"scales.dll", cases)[::2]
    assert "eax=u32(ecx)<<3" in rows[0] and "eax=ecx*7" in rows[1], rows[:2]
    for i, raw in enumerate(rows[2:], 2):
        assert ("shl eax, 3", "imul eax, ecx, 7", "shl eax, cl", "shl eax, 32")[i%4] in raw, raw

    branch = "0f 2e c1 0f 28 d0 72 02 89 02 e9 01000000"
    selected = "48 85 c9 74 0b 0f 2e c1 0f 97 c0 e8 10000000 c3"
    helpers = ("f3 0f 59 c0 03 c1 c3", "11 c8 c3", "85 d2 9f c3")
    rows = views(exe, root/"fp_calls.dll", [body for helper in helpers
                 for body in (branch, helper, selected, helper)])[::2]
    assert "if (xmm0.f32 >= xmm1.f32)" in rows[0] and "al=(xmm0.f32 > xmm1.f32)" in rows[1], rows[:2]
    for raw in rows[2:]:
        assert "ucomiss" in raw and ".f32" not in raw, raw


def check_masks(exe, root):
    # CMPSS/CMPSD have eight distinct comparison masks, including four
    # that are true for unordered inputs. Keep the other lanes unchanged.
    for prefix, bits in (("f3", 32), ("f2", 64)):
        source = f"xmm0.f{bits}"
        other = f"f{bits}[rcx]"
        unordered = f"isunordered({source}, {other})"
        expected = (f"{source} == {other}", f"{source} < {other}", f"{source} <= {other}",
                    unordered, f"{source} != {other}", f"!({source} < {other})",
                    f"!({source} <= {other})", "!"+unordered)
        rows = views(exe, root/f"masks{bits}.dll",
                     [guarded(f"{prefix} 0f c2 01 {i:02x}") for i in range(8)])
        for row, test in zip(rows, expected):
            assert f"xmm0.lo{bits}=-({test})" in row and row.count(other)==1, row
    merged, alias, explicit, wide = views(exe, root/"logic.dll", map(guarded, [
        "66 0f df c1 66 0f eb c2", "0f 55 c1 0f 56 c0", "f3 0f c2 c1 09", "0f 54 01"]))
    assert "xmm0=(~xmm0&xmm1)|xmm2" in merged, merged
    assert "xmm0=~xmm0&xmm1\n xmm0|=xmm0" in alias, alias
    assert "cmpss" in explicit and "andps" in wide, (explicit, wide)


def check_lanes(exe, root):
    masks = [guarded(f"0f c6 c1 {mask:02x}") for mask in range(256)]
    for mask, row in enumerate(views(exe, root/"order.dll", masks)):
        order = "".join("xyzw"[mask//scale%4] for scale in (1, 4, 16, 64))
        assert "xmm0={xmm0."+order[:2]+",xmm1."+order[2:]+"}" in row, (mask, row)

    cases = [
        ("0f 28 c1 0f c6 c0 e5", "xmm0=xmm1.yyzw"),
        ("0f c6 c0 e0 f3 0f 7e c0", "xmm0={xmm0.x,xmm0.x,0,0}"),
        ("0f 14 c1 0f 16 c0", "xmm0={xmm0.x,xmm1.x,xmm0.x,xmm1.x}"),
        ("66 0f 62 c1 0f 16 c2", "xmm0={xmm0.x,xmm1.x,xmm2.xy}"),
        ("0f 12 01 0f 16 c2 0f 12 d0 0f 13 02",
         "xmm0.lo64=[rcx]\n xmm0.hi64=xmm2.lo64\n xmm2.lo64=xmm0.hi64\n [rdx]=xmm0.lo64"),
        ("66 0f ef c0 f3 0f 2a c2", "xmm0={cvtsi2ss(edx)}"),
        ("0f 57 c0 f3 0f 5a c0", "xmm0=0\n cvtss2sd xmm0, xmm0"),
        ("0f 28 c1 f3 0f 58 c2", "xmm0={xmm1.f32+xmm2.f32,xmm1.yzw}"),
        ("0f 28 c1 f2 0f 5e c2", "xmm0={xmm1.f64/xmm2.f64,xmm1.hi64}"),
        ("f3 0f 10 c1 f3 0f 5c c0", "xmm0.f32=xmm1.f32-xmm1.f32"),
        ("f3 0f 10 01 f3 0f 5e c2", "xmm0={f32[rcx]/xmm2.f32}"),
        ("f3 0f 10 01 f3 0f 5c c0", "xmm0={f32[rcx]}\n xmm0.f32-=xmm0.f32"),
        ("f3 0f 10 01 f3 0f 5c 02", "xmm0={f32[rcx]}\n xmm0.f32-=f32[rdx]"),
        ("0f 28 c1 0f 5e c0", "xmm0.f32x4=xmm1/xmm1"),
        ("66 0f 5c c1", "xmm0.f64x2-=xmm1"),
        ("74 03 0f 28 c1 f3 0f 58 c2", "xmm0=xmm1\n xmm0.f32+=xmm2.f32"),
        ("0f 14 01 0f 16 c2", "unpcklps xmm0, [rcx]"),
        ("0f 6f c1 0f 62 c2", "punpckldq mm0, mm2"),
        ("c5 f8 c6 c1 e4", "vshufps xmm0, xmm0, xmm1"),
    ]
    rows = views(exe, root/"lanes.dll", [guarded(op) for op, _ in cases])
    for row, (_, expected) in zip(rows, cases):
        assert expected in row, row


def check_views(exe, root):
    path = root/"samples.dll"
    path.write_bytes(program([bytes.fromhex("0f 2e 01 0f 28 d0 72 02 89 02 c3")])[0])
    full, move, gate, raw, brief, again, asm = run(exe, path, [
        "explain detail=full 1000 40", "explain 1000 1", "next", "asm @1 2",
        "explain 1000 40", "explain detail=full 1000 40", "asm func:1000 40"])
    assert full == again and "ucomiss" in text(full) and "CF" in text(full), full
    assert move["lines"][0]["rva"]==0x1003 and gate["lines"][0]["rva"]==0x1006
    assert text(raw).startswith("jb ") and text(brief)==text(move)+"\n"+text(gate)+"\nret"
    assert "inline assembly" not in brief["scope"]
    assert [r["text"].split()[0] for r in asm["lines"]] == ["ucomiss", "movaps", "jb", "mov", "ret"]

    path.write_bytes(program([bytes.fromhex(guarded("0f 28 c1 f3 0f 58 c2 83 f9 01 b9 99020000 48 0f 45 ca"))])[0])
    full, vector, ops, choice, select, brief, again, repeat = run(exe, path, [
        "explain detail=full 1000 40", "explain 1000 1 1", "asm @1 2",
        "explain 1000 1 2", "asm @1 3", "explain 1000 40", "explain detail=full 1000 40", "explain 1000 40"])
    assert full==again and brief==repeat and "cmovnz" in text(full)
    assert "inline assembly" not in brief["scope"] and text(vector)+"\n"+text(choice) in text(brief)
    for page, assembly, ip, expected in ((vector, ops, 0x1005, ["movaps", "addss"]),
                                          (choice, select, 0x100c, ["cmp", "mov", "cmovnz"])):
        assert page["lines"][0]["rva"]==assembly["lines"][0]["rva"]==ip
        assert [line["text"].split()[0] for line in assembly["lines"]]==expected, assembly


if __name__ == "__main__":
    exe = Path(sys.argv[1]).resolve()
    with tempfile.TemporaryDirectory() as folder:
        for check in (check_fixed_branches, check_branch_values, check_stack_branches, check_entry_reads, check_prefix_reads,
                      check_copy_consumers, check_forwarded_reads, check_forwarded_copies, check_choices, check_sparse, check_loop_steps,
                      check_float, check_float_branches, check_order, check_paired_tests,
                      check_results, check_latches, check_observers, check_selections,
                      check_compact_guards, check_view_ownership, check_scales, check_masks, check_lanes, check_views):
            check(exe, Path(folder))
    print("[PASS] scheduled comparisons, vector lanes, unordered outcomes, aliasing and status users")
