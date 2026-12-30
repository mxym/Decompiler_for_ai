"""Check physical owners and return-address metadata in the handlers view."""

import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

from test_native_elf import framed
from test_native_seh import cpp_invoice


def nested():
    data = cpp_invoice(4)
    data[0x4c0] = 0x19
    struct.pack_into("<II", data, 0x4c8, 0x10d0, 0x2060)
    struct.pack_into("<BIIB", data, 0x460, 0x11, 0x20a8, 0x20b0, 0x70)
    struct.pack_into("<4BI", data, 0x4a8, 2, 0, 0, 2, 0x20b5)
    data[0x4b0:0x4b5] = bytes([4, 0x1a, 2, 12, 0])
    struct.pack_into("<BBI", data, 0x4b5, 2, 0, 0x1080)
    struct.pack_into("<I", data, 0x98+140, 36)
    struct.pack_into("<III", data, 0x418, 0x1080, 0x108f, 0x21a0)
    struct.pack_into("<III", data, 0x5a0, 9, 0x10d0, 0x21b0)
    struct.pack_into("<BIIB", data, 0x5b0, 0x11, 0x21bc, 0x21c4, 0x70)
    struct.pack_into("<4BI", data, 0x5bc, 2, 0, 0, 2, 0x21c9)
    data[0x5c4:0x5c9] = bytes([4, 6, 2, 8, 0])
    struct.pack_into("<BBI", data, 0x5c9, 2, 0, 0x10b0)
    return data


def check_nested(run_image):
    data = nested()
    page = run_image(data, "func:entry")
    assert [row["at"] for row in page["lines"]] == ["0x1050", "0x1080", "0x10b0"], page
    assert page["lines"][0]["text"].startswith("catch "), page
    assert "nested catch " in page["lines"][1]["text"] and "in catch +0x1050" in page["lines"][1]["text"], page
    assert "nested catch " in page["lines"][2]["text"] and "in catch +0x1080" in page["lines"][2]["text"], page
    assert "[+0x105d, +0x1063)" in page["lines"][1]["text"], page
    assert "[+0x1083, +0x1087)" in page["lines"][2]["text"], page
    for i, row in enumerate(page["lines"]):
        limited = run_image(data, "func:entry", "--native-limit=1", f"--native-skip={i}")
        assert limited["lines"] == [row] and limited["limited"] == (i < 2), limited
    parent_pc = run_image(data, "pc:0x100d")
    assert [row["at"] for row in parent_pc["lines"]] == ["0x1050"], parent_pc
    child_pc = run_image(data, "pc:0x105d")
    assert [row["at"] for row in child_pc["lines"]] == ["0x1080"], child_pc
    assert not run_image(data, "pc:0x1063")["lines"], page

    cycle = data.copy()
    struct.pack_into("<I", cycle, 0x5cb, 0x1050)
    report = run_image(cycle, "func:entry")
    assert [row["at"] for row in report["lines"]] == ["0x1050", "0x1080", "0x1050"], report
    assert "partial: nested EH" in report["scope"], report
    unowned = data.copy()
    struct.pack_into("<I", unowned, 0x418, 0x1081)
    report = run_image(unowned, "func:entry")
    assert [row["at"] for row in report["lines"]] == ["0x1050", "0x1080"], report
    wrong_record = data.copy()
    wrong_record[0x460] = 0x10  # No catch flag in the putative child.
    report = run_image(wrong_record, "func:entry")
    assert report["lines"] == page["lines"][:1], report


def cfi(fde, cie=b""):
    data = framed()
    # Reuse the GNU index and map, independently changing the CFI bytes.
    c = bytes.fromhex("01 7a 52 00 01 78 10 01 1b 0c 07 08 90 01") + cie
    c += bytes((-len(c)) % 4)
    fde_off = 0x314 + 8 + len(c)
    struct.pack_into("<QQ", data, 64+2*56+32, 0x100, 0x100)
    struct.pack_into("<i", data, 0x310, fde_off - 0x300)
    struct.pack_into("<II", data, 0x314, 4 + len(c), 0)
    data[0x31c:fde_off] = c
    struct.pack_into("<IIiiB", data, fde_off, 13 + len(fde), fde_off + 4 - 0x314,
                     0x1030 - (0x2000 + fde_off - 0x300 + 8), 6, 0)
    data[fde_off + 17:fde_off + 17 + len(fde)] = fde
    return data


def check_cfi(run_image):
    locate_rip = bytes.fromhex("10 10 02 76 00")
    data = cfi(b"\x41\x0a" + locate_rip + b"\x42\x0b")
    page = run_image(data, "func:0x1030")
    rule, = page["lines"]
    assert rule["at"] == "0x1031" and "DW_CFA_expression" in rule["text"], page
    assert "[+0x1031, +0x1033)" in rule["text"], page
    assert run_image(data, "pc:0x1031")["lines"] == [rule], page
    assert not run_image(data, "pc:0x1030")["lines"], page
    assert not run_image(data, "pc:0x1033")["lines"], page

    data = cfi(b"\x42\x90\x01", locate_rip)
    rule, = run_image(data, "func:0x1030")["lines"]
    assert rule["at"] == "0x1030" and "[+0x1030, +0x1032)" in rule["text"], rule

    data = cfi(b"\x41\x16"+locate_rip[1:])
    rule, = run_image(data, "func:0x1030")["lines"]
    assert "value uses DW_CFA_val_expression" in rule["text"], rule

    data = cfi(b"\x01"+struct.pack("<i", 0x1032-0x203e)+locate_rip)
    rule, = run_image(data, "func:0x1030")["lines"]
    assert rule["at"] == "0x1032" and "[+0x1032, +0x1036)" in rule["text"], rule

    for unrelated in (bytes.fromhex("10 06 02 76 00"), b"\x0f\x05"+locate_rip,
                      locate_rip+b"\xd0", b"\x46"+locate_rip):
        assert not run_image(cfi(unrelated), "func:0x1030")["lines"], unrelated

    saved = cfi(b"\x0a"*16 + b"\x0b"*16 + locate_rip)
    assert "DW_CFA_expression" in str(run_image(saved, "func:0x1030")["lines"])
    for stop in (b"\x0a"*17, b"\x0b", b"\x17"):
        result = run_image(cfi(stop+locate_rip), "func:0x1030")
        assert not result["lines"] and "unwind return-address" in str(result["coverage"]), result

    bad = cfi(bytes.fromhex("10 10 03 76 00"))
    report = run_image(bad, "func:0x1030")
    assert not report["lines"] and "partial: unwind return-address rules" in report["scope"], report


if __name__ == "__main__":
    exe = Path(sys.argv[1]).resolve()
    with tempfile.TemporaryDirectory(prefix="dfa-nested-eh-") as tmp:
        path = Path(tmp) / "invoice.bin"

        def run_image(data, selector, *options):
            path.write_bytes(data)
            p = subprocess.run([exe, path, "--json=v2", "--handlers="+selector, *options],
                               capture_output=True, timeout=15)
            assert p.returncode == 0, (selector, options, p.stdout, p.stderr)
            return json.loads(p.stdout)

        check_nested(run_image)
        check_cfi(run_image)
    print("[PASS] Nested FH4 funclet ownership and ELF return-address rules")
