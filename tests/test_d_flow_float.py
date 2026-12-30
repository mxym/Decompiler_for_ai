"""FP lane identities, physical effects and source maps over long leaves."""
import struct
import sys
import tempfile
from pathlib import Path

from test_d_flow_ssa import fixture
from test_native_debug import mixed_record
from test_native_query import image, program
from test_sys_core_dataflow import session, text
from test_sys_float_order import chain, fetch, flatten, verify
from cli_views import session_row


def repeated(exe, path):
    # One address, 501 separate observations. Each add rounds before the
    # next one. The first row owns its pointer copy. The last one owns two
    # scalar transfers and the machine return. Marker 1 must not eat 100.
    copy = "4889c8" if path.suffix == ".dll" else "4889f8"
    end = fixture(path, copy + " f20f1000 " + "f20f5800 " * 500 + "f20f10d0 f20f10c2")
    query = "explain 1000 1024"
    answer, full, page, raw, again = fetch(exe, path, [
        query, "explain detail=full 1000 1024", "explain 1000 1 500", "asm func:1000 1024", query])
    assert not answer["limited"] and answer["lines"] == again["lines"]
    rows = flatten(answer)
    assert len(rows) == 501 and rows[0] == ("a=f64[arg1]", [0x1000, 0x1003])
    for i in range(1, 500):
        assert rows[i] == ("a+=f64[arg1]", [0x1003+4*i]), rows[i]
    assert rows[-1] == ("return a + f64[arg1]", [end-12, end-8, end-4, end])
    assert flatten(page) == rows[-1:] and not page.get("limited")
    assert flatten(full) == [(s + ";", pcs) for s, pcs in rows]
    assert [pc for _, group in rows for pc in group] == [r["rva"] for r in raw["lines"]]
    plain, raw_first, warm = session(exe, path, query, "asm func:1000 1024", query, compact=True)
    assert text(answer) == text(plain) == text(warm) and text(raw_first) == text(raw)

    # Keep a secondary reader of the first value distinct. A suffix
    # using that copy must not see the updated accumulator.
    fixture(path, copy + " f20f1000 f20f10c8 " + "f20f5800 " * 13 + "f20f58c1")
    kept, = fetch(exe, path, [query])
    ordered = [line for line, _ in flatten(kept)]
    assert len(ordered) == 15 and ordered[0] == "a=f64[arg1]", ordered
    assert ordered[1] == "b=a + f64[arg1]" and ordered[-1] == "return n + a", ordered
    assert not any("+=" in line for line in ordered), ordered


def scalar_inputs(exe, path):
    win = path.suffix == ".dll"
    base = "01" if win else "07"
    signed = "41" if win else "47"
    # The physical input is a pointer, and its member is signed 32-bit.
    # A volatile scratch XMM can be used after a definition, not as a
    # fresh argument. Windows preserves the low 128 bits of XMM8..15.
    end = fixture(path, "f20f2a"+signed+"08 f20f58c1")
    full, field, origin = session(exe, path, "explain detail=full 1000", "fields 1000", f"origin {end:x},xmm0.f64")
    suffix = "arg2" if win else "xmm1.f64"
    assert f"return f64(i32(mem32[arg1 + 8])) + {suffix};" in text(full)[0], full
    assert text(field)[0].startswith("arg1+0x8 read32") and "cvtsi2sd" in str(origin), (field, origin)
    for dst, src in ((base, "c0"), ("39" if win else "3f", "c7")):
        fixture(path, "f2440f10"+dst+" f2410f58"+src)
        answer, = session(exe, path, "explain detail=full 1000")
        assert ("return xmm0.f64 + f64[arg1];" in text(answer)[0]) == (not win), answer
        fixture(path, "f2410f58"+src)
        answer, = session(exe, path, "explain detail=full 1000")
        assert "XMM0.f" not in answer["scope"], answer

    # MOVSS preserves the destination high dword. VMOVSS instead borrows
    # its first source. Conversion of a second unproved lane may raise.
    cases = [
        ("660fefd2 c5ea10c1 0f5ac0", True),
        ("660fefc0 f30f10c1 0f5ac0", True),
        ("660fefc0 c5ea10c1 0f5ac0", False),
        ("660fefd2 f30f10c1 0f5ac0", False),
        ("f20f10c0", True),
        ("660fefc9 f30f10ca f30f10c1", win),  # Independent SysV XMM1 high dword.
        ("f20f5801", not win),  # RCX and XMM0 share a position only in Win64.
        ("f30f10"+base+" f20f58c1", False),
        ("f20f10"+base+" f20f58c1 b801000000", False),
    ]
    for code, good in cases:
        fixture(path, code)
        full, = session(exe, path, "explain detail=full 1000")
        assert ("XMM0.f" in full["scope"]) == good, (code, full)


def ordered(exe, path):
    # Beyond the original 64-instruction mask. Exercise read-after-write
    # aliasing, flags, conversions and a second independent return.
    cases = [(bits, kind) for bits in (32, 64) for kind in ("alias", "cast", "cc9a", "side", "lost", "width")]
    bodies = [b"".join(chain(bits, 20, kind)) for bits, kind in cases]
    data, entries = program(bodies)
    path.write_bytes(data)
    queries = [session_row(cmd, f"{pc:x} 128") for pc in entries for cmd in ("explain", "asm func:", "explain")]
    answers = fetch(exe, path, queries)
    for i, (bits, kind) in enumerate(cases):
        answer, raw, again = answers[3*i:3*i+3]
        assert answer["lines"] == again["lines"] and not answer.get("src_truncated")
        rows = flatten(answer)
        assert {pc for _, group in rows for pc in group} == {r["rva"] for r in raw["lines"]}
        if kind == "alias":
            verify(rows, bits, 20, True)
        elif kind == "cast":
            assert "cvtt" in rows[-2][0] and rows[-1][0].startswith(f"return f{bits}(i32("), rows[-2:]
        elif kind == "cc9a":
            assert rows[-1][0].startswith("return isunordered("), rows[-1]
        else:
            assert not any(s.startswith("return ") for s, _ in rows), (bits, kind)


def rejected_hint(exe, path):
    for prefix in ("f2", "f3"):
        code = prefix+"0f5807 "+prefix+"0f5c4708 c3"
        path.write_bytes(mixed_record("scalar_reserved", sysv_body=code))
        a, b, c = fetch(exe, path, ["explain 1020", "explain detail=full 1020", "explain 1020"])
        assert a["lines"] == c["lines"]
        for page in (a, b):
            rows = flatten(page)
            if prefix == "f2":
                assert "v3 = xmm0.f64" in rows[0][0] and "order->price" in rows[1][0]
                assert [pcs for _, pcs in rows] == [[0x1020], [0x1024, 0x1029]], page
            else:
                assert "return " not in str(page) and "v3 =" not in str(page)
                assert [pcs for _, pcs in rows] == [[0x1020], [0x1024], [0x1029]], page


def incoming_slot(exe, path):
    # Two observations at the same physical stack offset do not establish
    # a reusable fifth argument, either as a scalar or as a pointer.
    for prefix, bits in (("f3", 32), ("f2", 64)):
        fixture(path, prefix+"0f10442428 "+prefix+"0f58442428")
        page, = fetch(exe, path, ["explain 1000"])
        assert flatten(page) == [(f"v1 = f{bits}[rsp + 40]", [0x1000]),
                                 (f"return v1 + f{bits}[rsp + 40]", [0x1006, 0x100c])], page
    fixture(path, "488b442428 f20f1000 488b442428 f20f5800")
    page, = fetch(exe, path, ["explain 1000"])
    assert flatten(page) == [("v1 = mem64[rsp + 40]", [0x1000]), ("v2 = f64[v1]", [0x1005]),
                             ("v3 = mem64[rsp + 40]", [0x1009]), ("return v2 + f64[v3]", [0x100e, 0x1012])], page


def convention(exe, path):
    for name in (b"order", b"order@@24"):
        data = image()
        data[0x200:0x209] = bytes.fromhex("f20f1001 f20f5802 c3")
        struct.pack_into("<II", data, 0x98+112, 0x2020, 0x40)
        struct.pack_into("<IIIIII", data, 0x430, 1, 1, 1, 0x2080, 0x2088, 0x2090)
        struct.pack_into("<I", data, 0x480, 0x1000)
        struct.pack_into("<I", data, 0x488, 0x20a0)
        data[0x4a0:0x4a1+len(name)] = name + b"\0"
        path.write_bytes(data)
        for page in fetch(exe, path, ["explain detail=full 1000", "explain 1000"]):
            source = [pcs for _, pcs in flatten(page)]
            if b"@@" in name:
                assert "arg" not in str(page) and source == [[0x1000], [0x1004], [0x1008]], page
            else:
                assert "arg1" in str(page) and source == [[0x1000], [0x1004, 0x1008]], page


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        exe = Path(sys.argv[1]).resolve()
        for ext in (".dll", ".so"):
            path = Path(folder) / ("floating" + ext)
            repeated(exe, path)
            scalar_inputs(exe, path)
            if ext == ".dll":
                ordered(exe, path)
                incoming_slot(exe, path)
                convention(exe, path)
            else:
                rejected_hint(exe, path)
    print("[PASS] bound scalar lanes, ordered FP effects, ABI inputs and row evidence")
