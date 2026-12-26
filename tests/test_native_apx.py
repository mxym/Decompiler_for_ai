"""Static x86-64 instruction checks. The synthetic PE files are never loaded."""
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

from test_native_transfer_paths import program
from test_native_query import program as functions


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
        ("d510f6e9", "imul r17b"),
        ("d518f7e2", "mul r18"),
        ("d510f7f5", "div r21d"),
        ("66d511f7fc", "idiv r28w"),
        ("62e17d0893c8", "kmovb r17d, k0"),
        ("62f9fd08905c2410", "kmovd k3, dword ptr [r20+0x10]"),
        ("624d7d087ef7", "vmovw r31d, xmm30"),
        ("62491500c4d304", "vpinsrw xmm26, xmm29, r27d, 0x4"),
        ("62017d08c5f201", "vpextrw r30d, xmm26, 0x1"),
        ("626b7d0814d601", "vpextrb r22d, xmm26, 0x1"),
        ("624bfd0816f401", "vpextrq r28, xmm30, 0x1"),
        ("624afd487cd5", "vpbroadcastq zmm26, r29"),
        ("626978082f74b804", "vcomiss xmm30, dword ptr [r16+r23*4+0x10]"),
        ("62f1ff082ec4", "vucomxsd xmm0, xmm4"),
        ("62b1ff182fd9", "vcomxsd xmm3, xmm17, {sae}"),
        ("62f97e082f6901", "vcomxss xmm5, dword ptr [r17+0x4]"),
        ("62fd7e082e4b02", "vucomxsh xmm1, word ptr [r19+0x4]"),
        ("62d15a085c2498", "vsubss xmm4, xmm4, dword ptr [r8+r19*4]"),
        ("62d1db085c24d8", "vsubsd xmm4, xmm4, qword ptr [r8+r19*8]"),
        ("66f3d5d0b8d9", "popcnt r19w, r17w"),
        ("d598c9", "bswap r17"),
        ("62ec7d0cf4d9", "{nf} tzcnt r19w, r17w"),
        ("62f4fc0cf5c0", "{nf} lzcnt rax, rax"),
        ("62eb7f08f0d92d", "rorx r19d, r17d, 0x2d"),
        ("626c7d0861f4", "movbe r20w, r30w"),
        ("62cc79086064e60b", "movbe r20w, word ptr [r30+r20*8+0xb]"),
        ("62d976082a17", "vcvtsi2ss xmm2, xmm1, dword ptr [r31]"),
        ("624986002aff", "vcvtsi2ss xmm31, xmm31, r31"),
        ("62017e0878ff", "vcvttss2usi r31d, xmm31"),
        ("62617f082cf8", "vcvttsd2si r31d, xmm0"),
        ("62d977087b17", "vcvtusi2sd xmm2, xmm1, dword ptr [r31]"),
        ("62727928580c92", "vpbroadcastd ymm9, dword ptr [rdx+r18*4]"),
        ("62f251307e4c8af8", "vpermt2d ymm1, ymm21, dword ptr [rdx+r17*4-0x20]{1to8}"),
        ("f3d5902ac1", "cvtsi2ss xmm0, r17d"),
        ("f2d5992acf", "cvtsi2sd xmm1, r31"),
        ("f3d5c82cf8", "cvttss2si r23, xmm0"),
        ("f2d5c42ce2", "cvttsd2si r28d, xmm2"),
        ("62fa6500b91c86", "vfmadd231ss xmm3, xmm19, dword ptr [r22+rax*4]"),
        ("62dae5089924c4", "vfmadd132sd xmm4, xmm3, qword ptr [r28+rax*8]"),
        ("62a97aaf6f4ce4ff", "vmovdqu32 ymm17 {k7} {z}, ymmword ptr [r20+r28*8-0x20]"),
        ("62697a2e7f7462ff", "vmovdqu32 ymmword ptr [r18+r20*2-0x20] {k6}, ymm30"),
        ("626ab954397c54fc", "vpminsq zmm31 {k4}, zmm24, qword ptr [r20+r18*2-0x20]{1to8}"),
        ("62c97a287a64a4fe", "vcvtudq2pd ymm20, xmmword ptr [r28+r20*4-0x20]"),
        ("62aa79ae235c84fe", "vpmovsxwd ymm19 {k6} {z}, xmmword ptr [r20+r24*4-0x20]"),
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

    # An indirect call retains its physical input and normal return edge.
    # It supplies no direct-call claim and does not preserve prior flags.
    for session in ("--session", "--session-compact"):
        calls, before, after, branch, indirect, direct, refs = query(
            "d51889c9 31c0 d510ffd1 7405 e86f000000 c3", "calls entry",
            "origin 1006,r17", "origin 100a,r17", "branch 100a",
            "explain call:1006 1", "explain call:100c 1", "xref call:1080", session=session)
        assert calls["lines"][0]["rva"] == 0x1006 and calls["lines"][0]["text"] == "call r17"
        assert "Win64 arg1" in str(before) and not after["lines"] and len(branch["lines"]) == 1
        assert "always taken" not in str(branch) and "error" in indirect
        assert direct["lines"][0]["rva"] == 0x100c and [v["rva"] for v in refs["lines"]] == [0x100c]

        # The absolute jump skips one complete E8. Linear disassembly may
        # display it, but reachable pages and the index must not include it.
        code = "d500a11010004001000000 e870000000 e86b000000 c3"
        asm, body, calls, edge, refs, wrong, target, linear = query(
            code, "asm entry", "function-asm entry", "calls entry", "xref 1010", "xref call:1080",
            "explain call:100b 1", "explain call:1010 1", "linear-asm entry 4", session=session)
        assert asm["lines"] == [{"rva": 0x1000, "text": "jmpabs 0x140001010"}]
        assert [v["rva"] for v in body["lines"]] == [0x1000, 0x1010, 0x1015]
        assert [(row["rva"], row["text"]) for row in edge["lines"]] == [(0x1000, "jump")]
        for page in calls, refs, target:
            assert [v["rva"] for v in page["lines"]] == [0x1010], page
        assert "error" in wrong and linear["lines"][1]["rva"] == 0x100b

    for raw, op in (("d511ffe7", "jmp r31"), ("d530ff24ec", "jmp qword ptr [r20+r21*8]")):
        ip = 0x1000 + len(raw)//2
        asm, body, direct, refs = query(raw + "e8" + struct.pack("<I", 0x1080-ip-5).hex() + "c3",
                                        "asm entry", "function-asm entry", f"explain call:{ip:x} 1", "xref call:1080")
        assert asm["lines"] == body["lines"] == [{"rva": 0x1000, "text": op}]
        assert "unresolved indirect jump" in body["scope"] and "error" in direct and not refs["lines"]
    # RCX is not R17. A fixed RIP slot is separately identifiable.
    alias, = query("48b98010004001000000 d510ffd1 c3", "xref 1080")
    assert all("call" not in row["text"] for row in alias["lines"])
    slot, pointed = query("d500ff1550100000 c3", "xref 2058", "xref 1080")
    assert slot["lines"] == [{"rva": 0x1000, "text": "memory"}]
    assert pointed["lines"] == [{"rva": 0x1000, "text": "indirect-call"}]
    # A full register copy and an immutable slot preserve the pointer.
    # The indirect transfer remains indirect even with a proved target.
    load = "d518b98010004001000000 "
    for prefix, call, name in ((load + "31c9", "d510ffd1", "r17"),
                               ("d5488b0d50100000", "d510ffd1", "r17"),
                               (load + "d55989cf d51089c9", "d511ffd7", "r31"),
                               ("48b98010004001000000 d51889c9", "d510ffd1", "r17")):
        at = 0x1000 + len(bytes.fromhex(prefix))
        calls, refs, body, direct = query(prefix + call + "c3", "calls entry", "xref 1080",
                                           "function-asm entry", f"explain call:{at:x} 1")
        assert calls["lines"] == [{"rva": at, "text": f"call {name} -> +0x1080"}]
        assert refs["lines"] == [{"rva": at, "text": "indirect-call"}]
        assert calls["lines"][0] in body["lines"] and "error" in direct
    code = "d5488d0d09000000 d510ffe1 e86f000000 e86a000000 c3"
    for session in ("--session", "--session-compact"):
        refs, calls, body, target = query(code, "xref 1080", "calls entry", "function-asm entry",
                                          "explain call:1011 1", session=session)
        assert [row["rva"] for row in body["lines"]] == [0x1000, 0x1008, 0x1011, 0x1016]
        assert "jmp r17 -> +0x1011" in str(body)
        for result in (refs, calls, target):
            assert [row["rva"] for row in result["lines"]] == [0x1011], result
    for clobber in ("d51089c9", "d510b138", "d5c844c9", "d51059", "90"*7):
        body, refs = query(load + clobber + "d510ffe1 c3", "function-asm entry", "xref 1080")
        assert not refs["lines"] and "unresolved indirect jump" in body["scope"]
    # A second entry into the jump bypasses the assignment. Its known
    # path still has a reference, but cannot certify a unique destination.
    body, refs = query("85c9 740b " + load + "d510ffe1 c3", "function-asm entry", "xref 1080")
    assert body["lines"][-1]["text"] == "jmp r17" and "unresolved indirect jump" in body["scope"]
    assert refs["lines"] == [{"rva": 0x100f, "text": "indirect-jump"}]
    assert "unresolved jumps" in refs["scope"]
    carried, = query("31c0 d500a11010004001000000 85c990 7401 c3 c3", "branch 1010")
    assert "always taken" in str(carried) and carried["lines"][1]["rva"] == 0x1000
    for raw, survives in (("62fc641483c101", True), ("62eaec04f5c1", True), ("d50853", True),
                          ("d51539d5", False), ("62dcfc10d3e7", False), ("62eaec00f5c1", False)):
        ip = 0x1002 + len(raw)//2
        branch, guards = query("31c0 " + raw + " 7401 c3 c3", f"branch {ip:x}", f"guards {ip+2:x}")
        assert ("always taken" in str(branch)) == survives, branch
        assert ("impossible edge" in str(guards)) == survives, guards

    # Enhanced FP comparison distinguishes equal and unordered. Even a
    # self-comparison can be unordered. For CCMPF/CTESTF only DFV applies,
    # including its copy of CF to PF. CMP uses the full physical register.
    for raw, cc, result in (("62f1ff082ec0", "74", None), ("62f1ff082ec0", "77", False),
                            ("62f17e082fc0", "76", True), ("62f57e082ec0", "7c", False),
                            ("62f1ff082ec4", "77", None), ("626c0c0b85da", "7a", True),
                            ("626c0c0b85da", "74", False), ("626c0c0a85da", "72", False),
                            ("62ec1c0539d2", "74", True), ("62ec1c0539d2", "72", None),
                            ("d51039d2", "74", None), ("d55039d2", "74", True)):
        site = 0x1002 + len(raw)//2
        branch, fall, target = query("85c0 " + raw + cc + "01 c3 c3",
                                     f"branch {site:x}", f"guards {site+2:x}", f"guards {site+3:x}")
        assert ("always taken" in str(branch)) == (result is True), branch
        assert ("never taken" in str(branch)) == (result is False), branch
        assert ("impossible edge" in str(fall)) == (result is True), fall
        assert ("impossible edge" in str(target)) == (result is False), target
        if raw == "62f1ff082ec0" and cc == "74":
            assert branch["lines"][1]["text"].endswith("taken when equal")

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
    # Scalar APX and the XMM16 write leave XMM0 unchanged. A subsequent
    # overwrite must hide the old zero even if its base is unknown.
    scalar, separate, replaced = query("0f57c0 d510b90000803f 62e97c08100424 d590100424 c3",
                                        "origin 100a,xmm0", "origin 1011,xmm0", "origin 1016,xmm0")
    assert scalar["lines"] == separate["lines"] and "xmm0 = 0" in str(scalar) and "xmm0 = 0" not in str(replaced)
    assert replaced["lines"][0]["rva"] == 0x1011 and "unresolved" in replaced["scope"]
    # A scalar conversion reads only the requested lanes. The unrelated
    # upper lanes from XMM3 are still visible in an explicit full read.
    converted, full = query("d51989d7 31d2 62d9e7087bc7 62617f0878f8 c3",
                            "origin 100c,xmm0", "origin 100c,xmm0.u128")
    assert converted["scope"].startswith("xmm0.f64;")
    assert "Win64 arg2" in str(converted) and "xor" not in str(converted)
    assert "entry xmm3" not in str(converted) and "entry xmm3[64..127]" in str(full)
    # A former RSP-shaped encoding denotes a real R20 index.
    indexed, = query("d51889ca d51889d4 62f97a081014a2 c3", "origin 100f,xmm2.f32")
    assert "base: mov r18, rcx" in str(indexed) and "index: mov r20, rdx" in str(indexed)
    assert "Win64 arg1" in str(indexed) and "Win64 arg2" in str(indexed)
    bits, = query("d510bb0000803f 62f97d086ee3 c3", "origin 100d,xmm4")
    assert "value: mov r19d, 0x3f800000" in str(bits) and "xmm4[32..127] = 0" in str(bits)
    from_slot, = query("d510b90000803f d540894c2420 f30f10442420 f3d5c82cf8 c3", "origin 1013,xmm0")
    assert from_slot["scope"].startswith("xmm0.f32;")
    assert "stack store:" in str(from_slot) and "value: mov r17d, 0x3f800000" in str(from_slot)
    assert "xmm0[32..127]" not in str(from_slot)
    # Reusing the physical register or the source vector after a spill
    # cannot change the bits that the load obtains from the earlier store.
    code = ("d510b90000803f 62e97d086ed1 d5488d642420 62e97e08111424 "
            "d510b901000000 62e97d086ed1 62f97e08100424 c3")
    result, slot = query(code, "origin 102e,xmm0.f32", "origin 102e,mem32[rsp+32]")
    assert [row["rva"] for row in result["lines"]] == [0x1027, 0x1013, 0x1007, 0x1000], result
    assert "u32(0x3f800000)" in str(slot) and "value: mov r17d, 0x3f800000" in str(result)
    # Exact bit copies across the GPR/XMM boundary in both directions.
    for code in ("b90000803f 660f6ef9 f30f117c2420", "b90000803f 660f6ef9 660f7ef8 89442420",
                 "d510b80000803f 62e97d086ec8 62e17e08114c2408"):
        at = 0x1000 + len(bytes.fromhex(code))
        word, byte = query(code + " c3", f"origin {at:x},mem32[rsp+32]", f"origin {at:x},mem8[rsp+34]")
        assert "u32(0x3f800000)" in str(word) and "u8(128)" in str(byte), code
    # K1 may suppress a memory update. Arithmetic, partial input writes
    # and numeric conversion do not preserve the original bit pattern.
    for code in ("c744242004030201 d510b80000803f 62e97d086ec8 62e17e09114c2408",
                 "c744242004030201 d51889e1 b80000803f 62e17d086ec8 62e97e09114908",
                 "b90000803f b11a 660f6ef9 f30f117c2420", "b90000803f 660f6ef9 f30f58f9 f30f117c2420",
                 "d510b90000803f 62f96e082ac1 f30f11442420"):
        at = 0x1000 + len(bytes.fromhex(code))
        result, = query(code + " c3", f"origin {at:x},mem32[rsp+32]")
        assert "u32(" not in str(result), (code, result)
    # A masked load can preserve the destination or zero individual lanes.
    # Do not inherit an earlier value or assume the memory read happened.
    for masked in ("62e97e09105108", "62e9ff8a105104"):
        page, = query("d51889e1 62a16d00efd2 " + masked + " c3", "origin 1011,xmm18.f32")
        assert page["lines"][0]["rva"] == 0x100a and "{k" in page["lines"][0]["text"], page
        assert "unresolved" in str(page) and "vpxord" not in str(page), page

    # Copy one extended value into RAX and RDX. Byte products replace
    # AX only, wide products and quotients also replace RDX, CQO only
    # writes RDX and a two-operand IMUL of ECX writes neither. Reading
    # the slots in reverse exercises the same cached decoded operands.
    seed = "d518b8ffefcdab78563412 d54889c0 d54889c2"
    for op, ax, dx in (("48f7e1", False, False), ("48f7e9", False, False),
                       ("48f7f1", False, False), ("48f7f9", False, False),
                       ("f6e1", False, True), ("f6f9", False, True),
                       ("4899", True, False), ("0fafce", True, True)):
        code = seed + op + " 4889442420 4889542428"
        ip = 0x1000 + len(bytes.fromhex(code))
        reads = [f"origin {ip:x},mem64[rsp+{offset}]" for offset in (32, 40, 40, 32)]
        for keep, page in zip((ax, dx, dx, ax), query(code + " c3", *reads)):
            assert page["lines"] and ("u64(0x12345678abcdefff)" in str(page)) == keep, (op, page)

    # For an exact stack address, invalidate the entire possible write,
    # including masked-off lanes. A single overlapping byte is sufficient.
    saved = "d518b8ffefcdab78563412 d54889442420"
    for write, keep in (("d510f654241f", True), ("d510f6542420", False),
                        ("d5108044242701", False), ("d5108074242801", True),
                        ("62ecfc0c444c2428", True), ("62ecfc0c444c2420", False),
                        ("62e97f297f2424", True), ("62e97f297fa42401000000", False),
                        ("62e9ff2a7f8c2428000000", True), ("62e9ff2a7f8c2408000000", False)):
        code = saved + " d51889e4 " + write
        at = 0x1000 + len(bytes.fromhex(code))
        page, = query(code + " c3", f"origin {at:x},mem64[rsp+32]")
        assert ("u64(0x12345678abcdefff)" in str(page)) == keep, (write, page)
    # No established R20 base. The same instruction may now alias the slot.
    page, = query(saved + " 62e97f297f2424 c3", "origin 1018,mem64[rsp+32]")
    assert "unresolved" in str(page) and "u64(" not in str(page), page

    # The same rule applies to ordinary x87, shift, SSE, VEX and EVEX
    # stores. Each second encoding moves the write one byte into the slot.
    ordinary = "49baffefcdab78563412 4c89542420 "
    for beside, overlap in (("db7c2416", "db7c2417"), ("d264241f", "d2642420"),
                            ("c4e379177c241c01", "c4e379177c241d01"),
                            ("c4e3f9165c241801", "c4e3f9165c241901"),
                            ("660f17542428", "660f17542427"),
                            ("62e17f297f0c24", "62e17f297f8c2401000000"),
                            ("c4e2758e1424", "c4e2758e542401")):
        for op in (beside, overlap):
            code = ordinary + op
            at = 0x1000 + len(bytes.fromhex(code))
            page, = query(code + " c3", f"origin {at:x},mem64[rsp+32]")
            assert ("u64(0x12345678abcdefff)" in str(page)) == (op == beside), (op, page)
    # An indexed BTC can reach a different word than its base suggests.
    page, = query(ordinary + "480fbb1424 c3", "origin 1014,mem64[rsp+32]")
    assert "unresolved" in str(page) and "u64(" not in str(page), page
    # An NDD result goes to R19. R20 is an input.
    src, dst = query("d55889d4 62fce41083c410 c3", "origin 100b,r20", "origin 100b,r19")
    assert src["lines"][0]["rva"] == 0x1000 and dst["lines"][0]["rva"] == 0x1004
    # Saving a pair does not define either source. Restoring defines both.
    before, sp, pop1, pop2 = query(
        "55 31c0 62f4fc18fff2 62f4ec188fc0 5d c3",
        "origin 1009,rax", "origin 1009,rsp", "origin 100f,rdx", "origin 100f,rax")
    assert before["lines"][0]["rva"] == 0x1001 and sp["lines"][0]["rva"] == 0x1003
    assert pop1["lines"][0] == {"rva": 0x1009, "text": "pop2p rdx, rax ; slot [rsp]"}
    assert pop2["lines"][0] == {"rva": 0x1009, "text": "pop2p rdx, rax ; slot [rsp+8]"}
    assert "entry rdx" in pop1["lines"][1]["text"] and pop2["lines"][-1]["rva"] == 0x1001

    # PUSH2 saves its second operand at the lower address. POP2 reads
    # that slot into its first operand. Integer, vector and memory queries
    # must agree about both halves, including the PPX hint above.
    pair = "55 b878563412 d510b901efcdab 62fc7c18fff1 "
    lo, hi, cross, vector, integer, top, next_slot = query(
        pair + "8b0c24 f20f10442408 62fc6c108fc3 5d c3",
        "origin 1013,mem64[rsp+0]", "origin 1013,mem64[rsp+8]", "origin 1013,mem64[rsp+4]",
        "origin 101c,xmm0.f64", "origin 101c,ecx", "origin 1022,r18", "origin 1022,r19")
    assert "u64(0xabcdef01)" in str(lo) and "u64(0x12345678)" in str(hi)
    assert not cross["lines"] and "unresolved" in str(cross)
    assert integer["lines"][-1]["rva"] == top["lines"][-1]["rva"] == 0x1006
    assert vector["lines"][-1]["rva"] == next_slot["lines"][-1]["rva"] == 0x1001
    # Even with unknown incoming values the two slots are distinguishable.
    lo, hi, byte = query("55 62fc7c10fff1 c3", "origin 1007,mem64[rsp]", "origin 1007,mem64[rsp+8]",
                         "origin 1007,mem8[rsp+9]")
    assert "from r17" in str(lo) and "from r16" in str(hi) and "r16[8..15]" in str(byte)
    assert "u64(" not in str(lo) + str(hi)
    for write, expected in (("c744240478563412", (None, 0x1001)), ("48c744240801000000", (0x1006, 0x1013)),
                            ("48890a", (None, None))):
        code = pair + write + " 62fc6c108fc3"
        ip = 0x1000 + len(bytes.fromhex(code))
        pages = query(code + " 5dc3", f"origin {ip:x},r18", f"origin {ip:x},r19")
        for page, source in zip(pages, expected):
            rows = page["lines"]
            assert (rows[-1]["rva"] if len(rows) > 1 else None) == source, page
    # AX from a byte multiply, then EDX:EAX from DIV. R17 and R21
    # are inputs. DIV leaves flags undefined.
    ax, full, dx, div, flags = query(
        "31c0 31d2 d510f6e9 d510f7f5 7401 c3 c3",
        "origin 1008,ah", "origin 1008,rax", "origin 1008,rdx", "origin 100c,rdx", "branch 100c")
    assert ax["lines"][0]["text"] == "imul r17b" and "partial register write" in str(full)
    assert dx["lines"][0]["rva"] == 0x1002 and div["lines"][0]["text"] == "div r21d"
    assert len(flags["lines"]) == 1 and "always taken" not in str(flags)
    # MOVBE exchanges bytes. It is not a copy, even for a register pair.
    reversed_reg, reversed_store = query(
        "d510b90000803f 62c47c0861c8 62e47c08614c2420 c3", "origin 100d,r8d", "origin 1015,mem32[rsp+32]")
    assert reversed_reg["lines"] == [{"rva": 0x1007, "text": "movbe r8d, r17d"}]
    assert not reversed_store["lines"]
    # Compare physical operands even when the low four register bits match.
    for op in ("31", "29"):
        for both, prefix in ((True, "62ec"), (False, "62fc")):
            branch, guard = query("31c0 " + prefix + "0410" + op + "c9 7401 c3 c3", "branch 1008", "guards 100a")
            assert ("always taken" in str(branch)) == both
            assert ("impossible edge" in str(guard)) == both
    count, = query("31c0 f3d5d4b8db 7401 c3 c3", "branch 1007")
    carry, = query("31c0 f3d5d4b8db 7201 c3 c3", "branch 1007")
    keep, = query("31c0 626c7c0c88db 7401 c3 c3", "branch 1008")
    assert "popcnt r27d, r19d" in str(count) and "always taken" not in str(count)
    assert "never taken" in str(carry) and "always taken" in str(keep) and "xor eax" in str(keep)
    # Branch outcomes from the operand width and immediate. CTESTNE
    # either produces ZF and PF here, or copies just ZF from DFV.
    for raw, jcc, outcome in (("d51083f9ff", "76", True), ("d51083f900", "72", False),
                              ("d51080f97f", "7f", False), ("d510f7c100000000", "74", True),
                              ("62fc140580f9ff", "76", True), ("62fc1405f6c100", "74", True),
                              ("62fc1405f6c100", "7a", None), ("d55019c9", "74", None)):
        at = 0x1000 + len(raw)//2
        branch, fall = query(raw + jcc + "01 c3 c3", f"branch {at:x}", f"guards {at+2:x}")
        assert ("always taken" in str(branch)) == (outcome is True), branch
        assert ("never taken" in str(branch)) == (outcome is False), branch
        assert ("impossible edge" in str(fall)) == (outcome is True), fall
        assert ("fixed edge" in str(fall)) == (outcome is False), fall
    for raw in ("d55031c9", "d55029c9", "d5416bc900", "62ec7c0c31c9", "62fc741483e100"):
        at = 0x1006 + len(raw)//2
        page, = query(raw + "d548894c2420 c3", f"origin {at:x},mem64[rsp+32]")
        assert "u64(0) ; from +0x1000" in str(page), page
    partial, byte = query("d55030c9 d548894c2420 c3", "origin 100a,mem64[rsp+32]", "origin 100a,mem8[rsp+32]")
    assert "u64(" not in str(partial) and "u8(0)" in str(byte)
    borrow, = query("d55019c9 d548894c2420 c3", "origin 100a,mem64[rsp+32]")
    assert "u64(" not in str(borrow)
    for raw, delta in (("62f4fc18fff2", 16), ("d50853", 8), ("66d50853", 8),
                       ("66d51053", 2), ("62f4fc18fff2 62f4ec188fc0", 0)):
        site = 0x1008 + len(bytes.fromhex(raw))
        slot, other = query("c74424200000803f " + raw + " c3",
                            f"origin {site:x},mem32[rsp+{32+delta}]", f"origin {site:x},mem32[rsp]")
        assert slot["lines"] == [{"rva": 0x1000, "text": "u32(0x3f800000)"}]
        if delta >= 4:
            assert other["lines"][0]["rva"] == 0x1008 and "push" in other["lines"][0]["text"]
            assert "u32(" not in str(other)
        elif delta == 2:
            assert other["lines"] == [{"rva": 0x1008, "text": "low16: push r19w"}], other
            assert "upper bits unresolved" in other["scope"]
        else:
            assert not other["lines"], other
    for raw in ("d54889cc", "d5588922", "62ecfc0c4411", "d5085c"):
        site = 0x1008 + len(bytes.fromhex(raw))
        blocked, = query("c74424200000803f " + raw + " c3", f"origin {site:x},mem32[rsp+32]")
        assert not blocked["lines"], (raw, blocked)
    for raw in ("e874000000", "0fae28"):
        site = 0x1007 + len(bytes.fromhex(raw))
        blocked, = query("d510b90000803f " + raw + " c3", f"origin {site:x},r17")
        assert not blocked["lines"], (raw, blocked)

    # Exact bytes of an R17 spill. Width is independent of whether these
    # bits will be consumed as a double, two floats or an integer.
    wide = "d518b9182d4454fb210940 "
    spill = "d548894c2420 "
    for code in (wide + spill, wide + "d54889c8 4889442420",
                 "d518b9182d4454fb210940 488d442418 4989c0 d549894808"):
        site = 0x1000 + len(bytes.fromhex(code))
        pages = query(code + " c3", *(f"origin {site:x},mem{bits}[rsp+{offset}]"
                                      for bits, offset in [(64, 32), (32, 36), (16, 35), (8, 33)]))
        for page, text in zip(pages, ("u64(0x400921fb54442d18)", "u32(0x400921fb)", "u16(0xfb54)", "u8(45)")):
            assert page["lines"][0]["text"] == text + " ; from +0x1000", page
    for lead, value in (("d510b90000803f", "0x3f800000"), ("d518c7c1ffffffff", "0xffffffffffffffff"),
                        ("48b8ffffffffffffffff d51089c1", "0xffffffff")):
        site = 0x1006 + len(bytes.fromhex(lead))
        page, = query(lead + spill + "c3", f"origin {site:x},mem64[rsp+32]")
        assert f"u64({value})" in str(page), page
    for load, reg in (("d5488b542420", "r18"), ("488b442420", "rax")):
        site = 0x1011 + len(bytes.fromhex(load))
        page, = query(wide + spill + load + " c3", f"origin {site:x},{reg}")
        assert [v["rva"] for v in page["lines"]] == [0x1011, 0x100b, 0x1000], page
    arg, incoming = query("d51089c9 d540894c2420 d5408b542420 d5488b4c2428 c3",
                          "origin 1010,r18d", "origin 1016,r17")
    assert "Win64 arg1" in str(arg) and "stack store:" in str(arg)
    assert "Win64 arg5 slot" in str(incoming)
    merged, = query("85c9 7509 d510b901000000 eb07 d510b902000000 d540894c2420 c3",
                    "origin 101a,mem32[rsp+32]")
    assert "2 possible inputs" in str(merged)
    assert [v["rva"] for v in merged["lines"]] == [0x1014, 0x1004, 0x100d]
    # R17B overwrites byte 1 of the same R17 spill. Both stores
    # contribute to the result. A write through R20 is still opaque.
    merged = "u64(0x400921fb54441818) ; stores +0x100b from +0x1000,+0x1011 from +0x1000"
    for load, reg in (("d5488b542420", "r18"), ("488b442420", "rax")):
        site = 0x1017 + len(bytes.fromhex(load))
        patch, loaded = query(wide + spill + "d540884c2421 " + load + " c3",
                              "origin 1017,mem64[rsp+32]", f"origin {site:x},{reg}")
        assert patch["lines"] == [{"rva": 0x1011, "text": merged}], patch
        assert loaded["lines"][1] == {"rva": 0x1011, "text": "stack value: " + merged}, loaded
    for raw in ("d550894c2420", "d558894c9c08"):
        site = 0x1011 + len(bytes.fromhex(raw))
        page, = query(wide + spill + raw + " c3", f"origin {site:x},mem64[rsp+32]")
        assert not page["lines"], page
    # High aliases can be used after a change to RSP. Prove the base
    # before applying an index or interpreting a vector read as a spill.
    for code in ("d5488d642420 4152 d558890c24 415a", "d51889e4 d510b905000000 d5788d6cccf8 "
                 "d518ba182d4454fb210940 d558895500"):
        site = 0x1000 + len(bytes.fromhex(wide + code))
        slot, = query(wide + code + " c3", f"origin {site:x},mem64[rsp+32]")
        assert "u64(0x400921fb54442d18)" in str(slot), slot
    for raw, reg in (("d5588b1424", "r18"), ("62e9ff08101424", "xmm18.f64"), ("62e9e6002a1424", "xmm18.f32")):
        code = wide + spill + " d5488d642420 " + raw
        site = 0x1000 + len(bytes.fromhex(code))
        page, = query(code + " c3", f"origin {site:x},{reg}")
        assert [v["rva"] for v in page["lines"]] == [0x1017, 0x100b, 0x1000], page
    # A partial write, load, unproved input or a narrow self-copy
    # invalidates the exact address. Never recover the earlier value.
    for clobber in ("d510b400", "d5588b2424", "d51889cc", "d55089e4"):
        code = wide + spill + " d5488d642420 " + clobber + " d558890c24"
        site = 0x1000 + len(bytes.fromhex(code))
        page, = query(code + " c3", f"origin {site:x},mem64[rsp+32]")
        assert not page["lines"], page
    # A 64-bit integer converted to single precision uses the entire
    # input, not just the 32 low bits of the source.
    partial, = query("c74424200000803f d5488d642420 62e9e6002a1424 c3", "origin 1015,xmm18.f32")
    assert "stack value unresolved" in partial["scope"] and "stack store" not in str(partial)
    for other, agreed in (("d5488d642420", True), ("d5488d642428", False), ("d51889cc9090", False)):
        code = wide + " 85c9 7408 d5488d642420 eb06 " + other + " d558890c24 c3"
        page, = query(code, "origin 1022,mem64[rsp+32]")
        assert ("0x400921fb54442d18" in str(page)) == agreed, (other, page)
    partial, byte = query(wide + "d510b15a " + spill + " c3", "origin 1015,mem64[rsp+32]",
                          "origin 1015,mem8[rsp+32]")
    assert "u64(" not in str(partial) and "unresolved" in partial["scope"] and "u8(90)" in str(byte)

    # Reject bad U, LL, ND, NF, vvvv, stack registers, duplicate pop
    # destinations, reserved map/opcode combinations and overlong forms.
    for raw in ("62f4f818fff0", "62f4fc38fff0", "62f4fc08fff0", "62f4fc1cfff0",
                "62f4fc18fff4", "62f4dc18fff0", "62f4fc188fc0", "62f4fc18ff30",
                "62f4740801d0", "62f47c1c11c1", "62f47c1839c1", "62f47c1cf7d1",
                "62e17d0c93c8", "62f1ff282ec4", "62f1fe082ec4", "62f1ff182e04",
                "62e97e88105108", "62e97e89114908",
                "d500e8", "d58085", "d500d5", "6762bc84108184fc4433221188776655",
                "d508a10000000000000000", "66d500a10000000000000000", "67d500a10000000000000000"):
        ip = 0x1001+len(raw)//2
        asm, call, refs = query("55"+raw+"e8"+struct.pack("<I", 0x1080-ip-5).hex()+"c3",
                                "function-asm entry", f"explain call:{ip:x} 1", "xref call:1080")
        assert asm["lines"] == [{"rva": 0x1000, "text": "push rbp"}] and "invalid" in asm["scope"], asm
        assert "error" in call and not refs["lines"], (raw, call, refs)

    # Bytes following a PE function are present, but not part of its tail.
    for raw in ("62dcfc10fff7", "d518bd120000e875000000", "62bc84108184fc4433221188776655",
                "d500a11010004001000000", "d530ff24ec", "62a97aaf6f4ce4ff"):
        for cut in range(1, len(raw)//2):
            full, partial = query("55"+raw+"c3", "asm 1001 1", "function-asm entry", end=0x1001+cut)
            assert full["lines"][0]["rva"] == 0x1001
            assert len(partial["lines"]) == 1 and "invalid" in partial["scope"], (raw, cut, partial)

    # Place the frame setup outside the ordinary stack predecessor budget.
    # Every arm must establish the same relation. Whole-block summaries
    # cannot be reused for a prefix ending before a later clobber.
    prefix = "85c9740190" * 36
    base = "488d6c2428"
    save = "d510b90000803f d548894df8"
    diamond = base + prefix + "85c9740e" + save + "eb0c d510ba00000040 "
    cases = [
        (base + prefix + save, 1),
        ("85c97407" + base + "eb05" + base + prefix + save, 1),
        ("85c97407" + base + "eb05 488d6c2430" + prefix + save, 0),
        (base + "85c9740150" + prefix + save, 0),
        (base + "d54889cc" + prefix + save, 0),
        (base + "d51889e4" + prefix + save, 1),
        (base + "4889c5" + prefix + save, 0),
        (base + "62f4ec188fc5" + prefix + save, 0),
        (base + prefix + save + " d5588922", 0),
        (diamond + "d5488955f8", 2),
        (diamond + "d5488955f0", 0),
        (base + prefix + save + "90 4889c5" + prefix + save, 0),
    ]
    data, entries = functions([bytes.fromhex(body + " c3") for body, _ in cases])
    path.write_bytes(data)
    commands = [f"origin rva:{ip + len(bytes.fromhex(body)):x},mem64[rsp+32]"
                for ip, (body, _) in zip(entries, cases)]
    middle = entries[-1] + len(bytes.fromhex(base + prefix + save))
    commands.append(f"origin rva:{middle:x},mem64[rsp+32]")
    counts = [count for _, count in cases] + [1]
    raw = subprocess.check_output([exe, path, "--session-compact", "--gpu=off"],
                                  input=("\n".join(commands + commands[::-1]) + "\n").encode(), timeout=20)
    pages = list(map(json.loads, raw.splitlines()))
    assert len(pages) == len(counts)*2
    for expected, page in zip(counts + counts[::-1], pages):
        assert len(page["lines"]) == expected, page
        if expected:
            assert "u64(0x3f800000)" in page["lines"][0]["text"]
        if expected == 2:
            assert "u64(0x40000000)" in page["lines"][1]["text"]


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        os.environ["DFA_CACHE"] = str(Path(work) / "cache")
        run(sys.argv[1], Path(work))
