"""Static x86-64 instruction checks. The synthetic PE files are never loaded."""
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

from test_native_transfer_paths import program


def run(exe, root):
    path = root / "apx.exe"

    def query(code, *commands, end=None, session="--session-compact"):
        data = program(bytes.fromhex(code))
        if end is not None:
            struct.pack_into("<I", data, 0x4e4, end)
        path.write_bytes(data)
        raw = subprocess.check_output([exe, path, session, "--gpu=off"],
                                      input=("\n".join(commands)+"\n").encode(), timeout=20)
        pages = list(map(json.loads, raw.splitlines()))
        assert len(pages) == len(commands)
        return pages

    # Encodings checked with llvm-mc --triple=x86_64 --show-encoding.
    # W on the push/pop families is a hint. The fields selecting r20/r21
    # must not alias rsp/rbp, even as a SIB index that otherwise means none.
    forms = (
        ("62fc5c10fff5", "push2 r20, r21"),
        ("62fc54108fc4", "pop2 r21, r20"),
        ("d51d89ff", "mov r31, r15"),
        ("d54588ff", "mov r15b, r31b"),
        ("d51088e1", "mov r17b, spl"),
        ("66d51489ea", "mov r18w, r13w"),
        ("d5758b44e7f8", "mov r24d, dword ptr [r31+r20*8-0x8]"),
        ("d53e896ce4f8", "mov qword ptr [r20+r28*8-0x8], r13"),
        ("d5f6b60c78", "movzx r25d, byte ptr [r16+r31*2]"),
        ("67d5728b14bc", "mov r18d, dword ptr [r20d+r31d*4]"),
        ("d5288b04a540200000", "mov rax, qword ptr [r20*4+0x2040]"),
        ("d5b6102cc4", "movups xmm13, xmmword ptr [r20+r24*8]"),
        ("62d97828104ce701", "vmovups ymm1, ymmword ptr [r31+r20*8+0x20]"),
        ("62d46c18298f40020000", "sub edx, dword ptr [r15+0x240], ecx"),
        ("62bc84108184fc4433221188776655", "add r31, qword ptr [r20+r15*8+0x11223344], 0x55667788"),
        ("62dc6c14f6df", "{nf} neg r18b, r31b"),
        ("624c6414aff5", "{nf} imul r19d, r30d, r29d"),
        ("62cc7d186bdf17", "imulzu r19w, r31w, 0x17"),
        ("62ecfc0c4411", "cfcmovz qword ptr [r17], r18"),
        ("62528f00f7ff", "shrx r15, r15, r30"),
        ("62eaec04f5c1", "{nf} bzhi r16, r17, r18"),
        ("626c0c0b85da", "ctestf {dfv=cf} r18d, r27d"),
        ("626c040a39da", "ccmpt {dfv=} r18d, r27d"),
    )
    for first in range(0, len(forms), 6):
        group = forms[first:first+6]
        code = "".join(raw for raw, text in group) + "c3"
        pages = query(code, "asm entry 10", "function-asm entry 10", "explain entry 10",
                      "decompile entry 10", "linear-asm entry 10")
        ip = 0x1000
        for i, (raw, text) in enumerate(group):
            for page in pages:
                assert page["lines"][i] == {"rva": ip, "text": text}, (raw, page)
            ip += len(raw)//2
        assert pages[1]["lines"][-1] == {"rva": ip, "text": "ret"}

    code = ("55 62dcfc10fff7 d50853 d5488d0d 2e100000 d5488b0d 26100000 "
            "626cbc1001f2 31c0 626c1c0539da 7405 e851000000 d5085b 62fc84108fc0 5d c3")
    site = "explain call:102a 1"
    for session in ("--session", "--session-compact"):
        for preload in ((), ("function-asm entry", "calls entry", "xref call:1080", "branch 1028")):
            pages = query(code, *preload, site, "next", "calls entry", "xref call:1080", "xref 2040",
                          "branch 1028", "guards 102a", "explain call:1029 1", site, session=session)
            page, rest, calls, refs, address, branch, guards, wrong, again = pages[len(preload):]
            assert page["lines"] == again["lines"] == [{"rva": 0x102a, "text": "call +0x1080"}]
            assert page["limited"] and rest["lines"] == [{"rva": 0x102f, "text": "popp rbx"}]
            assert "error" in wrong
            assert [v["rva"] for v in calls["lines"]] == [0x102a]
            assert [v["rva"] for v in refs["lines"]] == [0x102a]
            assert [(v["rva"], v["text"]) for v in address["lines"]] == [(0x100a, "address"), (0x1012, "memory")]
            for evidence in (branch, guards):
                assert "ccmpne {dfv=zf,cf} r18d, r27d" in str(evidence), evidence
                assert "always taken" not in str(evidence) and "impossible edge" not in str(evidence)

    # A bit pattern resembling a CALL inside a movabs immediate is not a
    # boundary. A conditional flag writer cannot expose the input XOR.
    inside, refs, branch = query("d518bd120000e875000000 c3", "explain call:1006 1",
                                 "xref call:1080", "branch 1006")
    assert "error" in inside and not refs["lines"] and "inside" in branch["error"]
    for raw, survives in (("62fc641483c101", True), ("62eaec04f5c1", True), ("d50853", True),
                          ("d51539d5", False), ("62dcfc10d3e7", False), ("62eaec00f5c1", False)):
        ip = 0x1002 + len(raw)//2
        branch, guards = query("31c0 " + raw + " 7401 c3 c3", f"branch {ip:x}", f"guards {ip+2:x}")
        assert ("always taken" in str(branch)) == survives, branch
        assert ("impossible edge" in str(guards)) == survives, guards

    # Track physical copies through R18 -> R20 -> EAX. Replacing ECX
    # afterwards cannot change the input that was already copied.
    short, high, low, bad, reserved = query(
        "d51089ca d55889d4 31c9 d54089e0 c3",
        "origin 1004,r18w", "origin 100a,r20", "origin 100e,eax",
        "origin 1004,r18x", "origin 1004,r32")
    assert "entry cx (Win64 arg1)" in str(short)
    assert [v["rva"] for v in high["lines"]] == [0x1004, 0x1000] and "entry ecx" in str(high)
    assert [v["rva"] for v in low["lines"]] == [0x100a, 0x1004, 0x1000]
    assert "error" in bad and "error" in reserved
    # Conditional, narrow and upper-clearing writes have distinct effects.
    old, byte, zu, merged, cf, cmov = query(
        "d510b90000803f d510b112 62fc7f184dc2 d5909dc2 62fc7d0c44cb d5c844d9 c3",
        "origin 100b,r17", "origin 100b,r17b", "origin 1011,r18", "origin 1015,r18",
        "origin 101b,r19", "origin 101f,r19")
    assert "partial register write" in str(old) and "3f800000" not in str(old)
    assert byte["lines"][0]["text"] == "mov r17b, 0x12"
    assert zu["lines"][0]["text"] == "setzunl r18b" and "partial register write" in str(merged)
    assert cf["lines"][0]["text"] == "cfcmovz r19w, cx" and "conditional write" in str(cmov)

    # Keep the high register identity across a control-flow join.
    join, copy = query("85c9 7509 d510b901000000 eb07 d510b902000000 d54089c8 c3",
                       "origin 1014,r17", "origin 1018,eax")
    assert [v["rva"] for v in join["lines"]] == [0x1004, 0x100d]
    assert copy["lines"][1:] == join["lines"] and "Win64 arg" not in str(copy)
    # Scalar APX and the XMM16 write leave XMM0 unchanged. The subsequent
    # XMM0 overwrite has no lane proof and must hide the old zero.
    scalar, separate, replaced = query("0f57c0 d510b90000803f 62e97c08100424 d590100424 c3",
                                        "origin 100a,xmm0", "origin 1011,xmm0", "origin 1016,xmm0")
    assert scalar["lines"] == separate["lines"] and "xmm0 = 0" in str(scalar) and "xmm0 = 0" not in str(replaced)
    # An NDD result goes to R19. R20 is an input.
    src, dst = query("d55889d4 62fce41083c410 c3", "origin 100b,r20", "origin 100b,r19")
    assert src["lines"][0]["rva"] == 0x1000 and dst["lines"][0]["rva"] == 0x1004
    # Saving a pair does not define either source. Restoring defines both.
    before, sp, pop1, pop2 = query(
        "31c0 62f4fc18fff2 62f4ec188fc0 c3",
        "origin 1008,rax", "origin 1008,rsp", "origin 100e,rdx", "origin 100e,rax")
    assert before["lines"][0]["rva"] == 0x1000 and sp["lines"][0]["rva"] == 0x1002
    assert pop1["lines"] == pop2["lines"] == [{"rva": 0x1008, "text": "pop2p rdx, rax"}]
    for raw, delta in (("62f4fc18fff2", 16), ("d50853", 8), ("66d50853", 8),
                       ("66d51053", 2), ("62f4fc18fff2 62f4ec188fc0", 0)):
        site = 0x1008 + len(bytes.fromhex(raw))
        slot, other = query("c74424200000803f " + raw + " c3",
                            f"origin {site:x},mem32[rsp+{32+delta}]", f"origin {site:x},mem32[rsp]")
        assert slot["lines"] == [{"rva": 0x1000, "text": "u32(0x3f800000)"}] and not other["lines"]
    for raw in ("d54889cc", "d5588922", "62ecfc0c4411", "d5085c"):
        site = 0x1008 + len(bytes.fromhex(raw))
        blocked, = query("c74424200000803f " + raw + " c3", f"origin {site:x},mem32[rsp+32]")
        assert not blocked["lines"], (raw, blocked)
    for raw in ("e874000000", "0fae28"):
        site = 0x1007 + len(bytes.fromhex(raw))
        blocked, = query("d510b90000803f " + raw + " c3", f"origin {site:x},r17")
        assert not blocked["lines"], (raw, blocked)

    # Reject bad U, LL, ND, NF, vvvv, stack registers, duplicate pop
    # destinations, reserved map/opcode combinations and overlong forms.
    for raw in ("62f4f818fff0", "62f4fc38fff0", "62f4fc08fff0", "62f4fc1cfff0",
                "62f4fc18fff4", "62f4dc18fff0", "62f4fc188fc0", "62f4fc18ff30",
                "62f4740801d0", "62f47c1c11c1", "62f47c1839c1", "62f47c1cf7d1",
                "d500e8", "d58085", "d500d5", "6762bc84108184fc4433221188776655"):
        ip = 0x1001+len(raw)//2
        asm, call, refs = query("55"+raw+"e8"+struct.pack("<I", 0x1080-ip-5).hex()+"c3",
                                "function-asm entry", f"explain call:{ip:x} 1", "xref call:1080")
        assert asm["lines"] == [{"rva": 0x1000, "text": "push rbp"}] and "invalid" in asm["scope"], asm
        assert "error" in call and not refs["lines"], (raw, call, refs)

    # Bytes following a PE function are present, but not part of its tail.
    for raw in ("62dcfc10fff7", "d518bd120000e875000000", "62bc84108184fc4433221188776655"):
        for cut in range(1, len(raw)//2):
            full, partial = query("55"+raw+"c3", "asm 1001 1", "function-asm entry", end=0x1001+cut)
            assert full["lines"][0]["rva"] == 0x1001
            assert len(partial["lines"]) == 1 and "invalid" in partial["scope"], (raw, cut, partial)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        os.environ["DFA_CACHE"] = str(Path(work) / "cache")
        run(sys.argv[1], Path(work))
