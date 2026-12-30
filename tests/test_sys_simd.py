"""SSE lane identities, rounding boundaries, memory reads and SETcc widths."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from test_native_callsite import text
from test_native_predicates import guarded
from test_native_query import program
from cli_views import session_row


def install(exe, path, instructions):
    data, starts = program([bytes.fromhex(t) for t in instructions])
    path.write_bytes(data)
    cmds = [session_row(verb, f"{start:x} 80") for start in starts
            for verb in ("explain", "asm func:", "explain detail=full", "explain")]
    output = subprocess.check_output([exe, path, "--json=v1", "--session", "--source-map", "--gpu=off"],
                                     input=("\n".join(cmds)+"\n").encode())
    replies = [json.loads(b) for b in output.splitlines()]
    assert len(replies) == len(cmds)
    for i, start in enumerate(starts):
        brief, raw, full, repeat = replies[4*i:4*i+4]
        assert brief["lines"] == repeat["lines"] and full["lines"], (brief, repeat)
        rows = [row for line in brief["lines"] for row in line["text"].splitlines()]
        links = [src for line in brief["lines"] for src in line["src"]]
        assert len(rows) == len(links), brief
        yield start, list(zip(rows, links)), text(raw)


def check(exe, root):
    bodies = [guarded(f"0f28d0 0fc6c1{mask:02x} 0fc6d2e5 f30f7ed2") for mask in range(256)]
    for mask, (start, rows, raw) in enumerate(install(exe, root/"shuffle.dll", bodies)):
        # xmm2 was captured before xmm0 changed. Each mask picks two
        # lanes of the original xmm0 and two of xmm1, in that order.
        lo, hi = ("".join("xyzw"[mask >> (2*i) & 3] for i in pair) for pair in ((0, 1), (2, 3)))
        want = " (xmm0,xmm2)=({xmm0."+lo+",xmm1."+hi+"},{xmm0.yy})"
        assert rows[1] == (want, [start+n for n in (5, 8, 12, 16)]), (mask, rows)
        assert raw.count("shufps") == 2 and "movq" in raw, raw

    bodies = list(map(guarded, [
        "f30f1001 f30f58c1 f30f59c2 f30f5cc3",
        "f20f10c1 f20f58c2 f20f594110 f20f5cc3",
        "f30f1001 f30f58c0 f30f594108 f30f5c410c",  # no duplicated load
        "f30f1001 f30f584104 f30f594108 f30f5c410c",  # no unordered reads
        "f30f1001 f30f584104 7405 f30f594108 f30f5c410c",  # incoming branch
        "0f28d0 c5f8c6c11b 0fc6d2e5 f30f7ed2",  # VEX changes upper lanes
        "f30f10c1 f30f58c2 f20f59c3",  # mixed float widths
        "f30f1001 f30f58c1 f30f114104 f30f59c2",  # store barrier
    ]))
    rows = list(install(exe, root/"lanes.dll", bodies))
    lines = ["\n".join(t for t, _ in r) for _, r, _ in rows]
    assert "xmm0={(f32[rcx]+xmm1.f32)*xmm2.f32-xmm3.f32}" in lines[0], lines[0]
    assert "xmm0.f64=(xmm1.f64+xmm2.f64)*f64[rcx+16]-xmm3.f64" in lines[1], lines[1]
    assert lines[2].count("f32[rcx]") == 1, lines[2]
    for n in (2, 3, 4):
        assert all(t.count("f32[") <= 1 for t, _ in rows[n][1]), lines[n]
    assert "if" in lines[4] and len(rows[4][1]) > len(rows[0][1]), lines[4]
    assert "vshufps" in lines[5], lines[5]
    assert "xmm0.f64*=xmm3.f64" in lines[6], lines[6]
    assert lines[7].index("[rcx+4]") < lines[7].index("xmm2.f32"), lines[7]

    variants = {0x92:"ult", 0x93:"uge", 0x96:"ule", 0x97:"ugt",
                0x9c:"slt", 0x9d:"sge", 0x9e:"sle", 0x9f:"sgt"}
    for bits, reg, prefix in ((32, "eax", ""), (64, "rax", "48")):
        cases = [f"{prefix}8b02 {prefix}3901 0f{cc:02x}c0 c3" for cc in variants]
        for name, (start, rows, raw) in zip(variants.values(), install(exe, root/f"order{bits}.dll", cases)):
            assert rows[0][0] == reg+"=[rdx]" and rows[-1][0] == "ret", rows
            n = 2+bool(prefix)
            assert rows[1] == (f"al={name}{bits}([rcx],{reg})", [start+n, start+2*n]), (rows, raw)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        check(Path(sys.argv[1]).resolve(), Path(folder))
