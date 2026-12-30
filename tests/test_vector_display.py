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
        # EVEX mask A/B merge and zeroing, MMX, segment override and
        # unsupported memory-alignment forms retain their own mnemonics.
        ("62f174c958c2", "vaddps", None),
        ("62f17e496f01", "vmovdqu32", None),
        ("0fefc1", "pxor", None),
        ("660f70011b", "pshufd", None),
        ("660fdb01", "pand", None),
        ("64c5f81001", "vmovups", None),
        ("c5f0c6c21b", "vshufps", None),
    ]
    for mask in range(256):
        lanes = "".join("xyzw"[mask >> (2 * lane) & 3] for lane in range(4))
        cases.append((f"660f70c1{mask:02x}", "pshufd", "xmm0=xmm1." + lanes))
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
