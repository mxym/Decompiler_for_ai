"""Vector rows retain lane order, memory width and the effects of VEX writes."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from test_native_predicates import guarded
from test_native_query import program


def check(exe, root):
    cases = [
        ("0f1001", "movups", "xmm0=[rcx]"),
        ("f30f7f09", "movdqu", "[rcx]=xmm1"),
        ("0f2811", "movaps", "xmm2=aligned128[rcx]"),
        ("c5f81001", "vmovups", "xmm0={mem128[rcx]}"),
        ("c5fe6f01", "vmovdqu", "ymm0={mem256[rcx]}"),
        ("c5fc2911", "vmovaps", "aligned256[rcx]=ymm2"),
        ("c5f96fc7", "vmovdqa", "xmm0={xmm7}"),
        ("c5fd6f01", "vmovdqa", "ymm0={aligned256[rcx]}"),
        # A VEX self-move is observable above the low 128 bits.
        ("c5f828c0", "vmovaps", "xmm0={xmm0}"),
        ("660fefc0", "pxor", "xmm0=0"),
        ("0f57c1", "xorps", "xmm0^=xmm1"),
        ("660fdbc1", "pand", "xmm0&=xmm1"),
        ("660febc1", "por", "xmm0|=xmm1"),
        ("c5f5efc1", "vpxor", "ymm0={0}"),
        ("c5f1efc1", "vpxor", "xmm0={0}"),
        ("c5f5ebc2", "vpor", "ymm0={ymm1|ymm2}"),
        ("660f74c1", "pcmpeqb", "xmm0=eq8(xmm0,xmm1)"),
        ("660f75c1", "pcmpeqw", "xmm0=eq16(xmm0,xmm1)"),
        ("660f76c1", "pcmpeqd", "xmm0=eq32(xmm0,xmm1)"),
        ("660f3829c1", "pcmpeqq", "xmm0=eq64(xmm0,xmm1)"),
        ("c5f576c2", "vpcmpeqd", "ymm0={eq32(ymm1,ymm2)}"),
        ("660fd7c0", "pmovmskb", "eax=msb8(xmm0)"),
        ("c5fdd7d0", "vpmovmskb", "edx=msb8(ymm0)"),
        ("c5f970c11b", "vpshufd", "xmm0={xmm1.wzyx}"),
        ("c5fd70c11b", "vpshufd", "ymm0={shufd(ymm1,27)}"),
        ("660f68c1", "punpckhbw", "xmm0=ziphi8(xmm0,xmm1)"),
        ("660f6dc1", "punpckhqdq", "xmm0=ziphi64(xmm0,xmm1)"),
        ("c5f562c2", "vpunpckldq", "ymm0={ziplo32(ymm1,ymm2)}"),
        ("c5f877", "vzeroupper", "vzeroupper()"),
        ("c5fa1001", "vmovss", "xmm0={mem32[rcx]}"),
        ("c5fb1001", "vmovsd", "xmm0={mem64[rcx]}"),
        ("c5fb1101", "vmovsd", "mem64[rcx]=xmm0.lo64"),
        ("c5f210c2", "vmovss", "xmm0={movss(xmm1,xmm2)}"),
        ("c5f310c2", "vmovsd", "xmm0={movsd(xmm1,xmm2)}"),
        ("c5f058c2", "vaddps", "xmm0={addps(xmm1,xmm2)}"),
        ("c5ec59cb", "vmulps", "ymm1={mulps(ymm2,ymm3)}"),
        # Source order selects the result for zero ties and NaNs.
        ("c5f05fc2", "vmaxps", "xmm0={maxps(xmm1,xmm2)}"),
        ("c5e85fc1", "vmaxps", "xmm0={maxps(xmm2,xmm1)}"),
        ("c5f05dc2", "vminps", "xmm0={minps(xmm1,xmm2)}"),
        ("c5ec5d01", "vminps", "ymm0={minps(ymm2,mem256[rcx])}"),
        ("c5f851c1", "vsqrtps", "xmm0={sqrtps(xmm1)}"),
        ("c4e27d1801", "vbroadcastss", "ymm0={splat8(mem32[rcx])}"),
        ("c4e27d18c1", "vbroadcastss", "ymm0={splat8(xmm1.x)}"),
        ("c5f258c2", "vaddss", "xmm0={addss(xmm1,xmm2)}"),
        ("c5ea5901", "vmulss", "xmm0={mulss(xmm2,mem32[rcx])}"),
        ("c5f35901", "vmulsd", "xmm0={mulsd(xmm1,mem64[rcx])}"),
        ("c5f0c6c21b", "vshufps", "xmm0={xmm1.wz,xmm2.yx}"),
        ("c5f0c6c11b", "vshufps", "xmm0={xmm1.wzyx}"),
        ("c5f0c6011b", "vshufps", "xmm0={shufps128(xmm1,mem128[rcx],27)}"),
        ("c5f4c6c21b", "vshufps", "ymm0={shufps128(ymm1,ymm2,27)}"),
        # The upper seven immediate bits are ignored. Extracting into the
        # aliased XMM still reads the YMM before zeroing upper bits.
        ("c4e37d19c8fe", "vextractf128", "xmm0={ymm1.lo128}"),
        ("c4e37d19c0ff", "vextractf128", "xmm0={ymm0.hi128}"),
        ("c4e37d1909ff", "vextractf128", "mem128[rcx]=ymm1.hi128"),
        ("c4e37518c2fe", "vinsertf128", "ymm0={xmm2,ymm1.hi128}"),
        ("c4e3751801ff", "vinsertf128", "ymm0={ymm1.lo128,mem128[rcx]}"),
        ("c4e3f122c0fe", "vpinsrq", "xmm0={rax,xmm1.hi64}"),
        ("c4e3f12201ff", "vpinsrq", "xmm0={xmm1.lo64,mem64[rcx]}"),
        ("c4e1f96ec0", "vmovq", "xmm0={rax,0}"),
        ("c4e1f97ec8", "vmovq", "rax=xmm1.lo64"),
        ("c5fa7ec1", "vmovq", "xmm0={xmm1.lo64,0}"),
        ("c5fa7e01", "vmovq", "xmm0={mem64[rcx],0}"),
        ("c5f9d609", "vmovq", "mem64[rcx]=xmm1.lo64"),
        ("c5f96ec0", "vmovd", "xmm0={eax,0,0,0}"),
        ("c5f97ec8", "vmovd", "eax=xmm1.lo32"),
        ("c5f96e01", "vmovd", "xmm0={mem32[rcx],0,0,0}"),
        ("c5f97e09", "vmovd", "mem32[rcx]=xmm1.lo32"),
        ("c4e1f32ac0", "vcvtsi2sd", "xmm0={f64_mxcsr(i64(rax)),xmm1.hi64}"),
        ("c5f32ac0", "vcvtsi2sd", "xmm0={f64_mxcsr(i32(eax)),xmm1.hi64}"),
        ("c4e1f32a01", "vcvtsi2sd", "xmm0={f64_mxcsr(i64(mem64[rcx])),xmm1.hi64}"),
        ("c5f32a01", "vcvtsi2sd", "xmm0={f64_mxcsr(i32(mem32[rcx])),xmm1.hi64}"),
        ("660fd4c1", "paddq", "xmm0=add_wrap64(xmm0,xmm1)"),
        ("c5f5d401", "vpaddq", "ymm0={add_wrap64(ymm1,mem256[rcx])}"),
        ("c4e27516c2", "vpermps", "ymm0={perm32x8(ymm2,ymm1)}"),
        ("c4e2751601", "vpermps", "ymm0={perm32x8(mem256[rcx],ymm1)}"),
        ("c4e3710cc2f3", "vblendps", "xmm0={blend32(xmm1,xmm2,3)}"),
        ("c4e3750c01a5", "vblendps", "ymm0={blend32(ymm1,mem256[rcx],165)}"),
        ("c5f015c2", "vunpckhps", "xmm0={ziphi32(xmm1,xmm2)}"),
        ("c5f41401", "vunpcklps", "ymm0={ziplo32(ymm1,mem256[rcx])}"),
        ("c4e37904c11b", "vpermilps", "xmm0={xmm1.wzyx}"),
        ("c4e37d04011b", "vpermilps", "ymm0={shufd(mem256[rcx],27)}"),
        ("c4e37905c1fd", "vpermilpd", "xmm0={shufq(xmm1,1)}"),
        ("c4e37d0501fe", "vpermilpd", "ymm0={shufq(mem256[rcx],14)}"),
        ("c5fa16c1", "vmovshdup", "xmm0={xmm1.yyww}"),
        ("c5fe1601", "vmovshdup", "ymm0={dup_odd32(mem256[rcx])}"),
        ("f20f70c11b", "pshuflw", "xmm0=shuflo16(xmm1,27)"),
        ("c5ff70011b", "vpshuflw", "ymm0={shuflo16(mem256[rcx],27)}"),
        ("c5f4c20181", "vcmpps", "ymm0={cmp_ps_mxcsr(ymm1,mem256[rcx],LT_OS)}"),
        # EVEX mask A/B merge and zeroing, MMX, segment override and
        # unsupported memory-alignment forms retain their own mnemonics.
        ("62f174c958c2", "vaddps", None),
        ("62f17e496f01", "vmovdqu32", None),
        ("0fefc1", "pxor", None),
        ("660f70011b", "pshufd", None),
        ("660fdb01", "pand", None),
        ("64c5f81001", "vmovups", None),
        ("62f17489c6c21b", "vshufps", None),
        ("64c4e37d190901", "vextractf128", None),
        ("64c4e375180101", "vinsertf128", None),
        ("62e3f50822c001", "vpinsrq", None),
        ("62e1fd086ec0", "vmovq", None),
        ("62e17d086ec0", "vmovd", None),
        # EVEX embedded rounding changes the conversion and suppresses exceptions.
        ("62f1f7782ac0", "vcvtsi2sd", None),
        ("0fd4c1", "paddq", None),
        ("660fd401", "paddq", None),
        ("62f1f509d4c2", "vpaddq", None),
        ("62f2752916c2", "vpermps", None),
        ("64c4e3710c0103", "vblendps", None),
        ("62f1740914c2", "vunpcklps", None),
        ("62f174a915c2", "vunpckhps", None),
        ("c4e2710cc2", "vpermilps", None),
        ("62f3fd0905c101", "vpermilpd", None),
        ("62f17e2916c1", "vmovshdup", None),
        ("f20f70011b", "pshuflw", None),
        ("62f1742ac2ca11", "vcmpps", None),
    ]
    for mask in range(256):
        lanes = "".join("xyzw"[mask >> (2 * lane) & 3] for lane in range(4))
        cases.append((f"660f70c1{mask:02x}", "pshufd", "xmm0=xmm1." + lanes))
    # A compare with quiet NaNs can still signal when the predicate ends in
    # S. Keep both ordered/unordered variants and every low-five-bit value.
    predicates = (
        "EQ_OQ LT_OS LE_OS UNORD_Q NEQ_UQ NLT_US NLE_US ORD_Q "
        "EQ_UQ NGE_US NGT_US FALSE_OQ NEQ_OQ GE_OS GT_OS TRUE_UQ "
        "EQ_OS LT_OQ LE_OQ UNORD_S NEQ_US NLT_UQ NLE_UQ ORD_S "
        "EQ_US NGE_UQ NGT_UQ FALSE_OS NEQ_OS GE_OQ GT_OQ TRUE_US"
    ).split()
    for mask, predicate in enumerate(predicates, 224):
        cases.append((f"c5f0c2c2{mask:02x}", "vcmpps", f"xmm0={{cmp_ps_mxcsr(xmm1,xmm2,{predicate})}}"))
    binary, entries = program([bytes.fromhex(guarded(encoded)) for encoded, _, _ in cases])
    path = root / "vectors.exe"
    path.write_bytes(binary)
    commands = [
        f"{prefix}0x{entry:x} 16"
        for entry in entries for prefix in ("explain ", "explain detail=full ", "asm func:")
    ]
    output = subprocess.check_output(
        [exe, path, "--session", "--source-map=full", "--json"],
        input=("\n".join(commands) + "\n").encode(), timeout=90,
    )
    rows = list(map(json.loads, output.splitlines()))
    assert len(rows) == len(commands)

    for i, ((encoded, mnemonic, expected), entry) in enumerate(zip(cases, entries, strict=True)):
        address = entry + 5
        compact, detail, assembly = rows[3*i:3*i+3]
        compact_line = None
        for line in compact["lines"]:
            for text, source in zip(line["text"].splitlines(), line["src"], strict=True):
                source = [int(rva, 16) for rva in source]
                if address in source:
                    assert source == [address], (encoded, text, source)
                    compact_line = text.strip()
        assert compact_line, (encoded, compact)

        raw, = [line["text"] for line in assembly["lines"] if int(line["at"], 16) == address]
        assert raw.split()[0] == mnemonic, (encoded, raw)
        if expected is None:
            assert mnemonic + " " in compact_line, (encoded, compact_line)
        else:
            assert compact_line == expected, (encoded, compact_line, expected)
            if mnemonic.startswith("v"):
                detailed = "\n".join(line["text"] for line in detail["lines"])
                assert expected.replace(" ", "") in detailed.replace(" ", ""), (encoded, detailed)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        check(Path(sys.argv[1]).resolve(), Path(directory))
