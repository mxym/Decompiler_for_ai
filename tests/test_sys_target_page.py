"""Function-level target expansion, per-site conditions and evidence."""
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

from test_native_transfer_paths import program


def disp(prefix, ip, dst):
    raw = bytes.fromhex(prefix)
    return raw + struct.pack("<i", dst - ip - len(raw) - 4)


def check(exe, root):
    path = root / "targets.exe"

    def answer(data, *cmds):
        path.write_bytes(data)
        output = subprocess.check_output(
            [exe, path, "--json=v1", "--session=full", "--gpu=off", "--source-map"],
            input=("\n".join(cmds)+"\n").encode(), timeout=30,
            env=dict(os.environ, DFA_CACHE=str(root / "cache")))
        rows = list(map(json.loads, output.splitlines()))
        assert len(rows) == len(cmds)
        return rows

    # The same code pointer wrapper is reached with two independent values.
    for a, b in ((0x1080, 0x1090), (0x1090, 0x1080), (0x10a0, 0x10a0)):
        raw = bytearray()
        for value in (a, b):
            raw += disp("48 8d 15", 0x1000+len(raw), value)
            raw += disp("e8", 0x1000+len(raw), 0x1060)
        data = program(raw+b"\xc3")
        data[0x260:0x262] = bytes.fromhex("ff e2")
        full, first, second, exact, again, refs = answer(
            data, "explain entry[*]", "explain entry[*] 1", "next", "explain 0x1013[*]",
            "explain entry[*]", f"xref 0x{a:x}")
        assert full == again and [v["rva"] for v in full["lines"]] == [a, b], full
        assert first["limited"] and not second["limited"]
        assert first["lines"]+second["lines"] == full["lines"]
        assert [v["src"] for v in full["lines"]] == [[[0x1007]], [[0x1013]]], full
        assert [v["rva"] for v in exact["lines"]] == [b], exact
        assert not any(v["text"].startswith("indirect-") for v in refs["lines"]), refs

        # A branch skips the first setup, leaving only one provable binding.
        damaged = program(b"\x85\xc9\x74\x07" + disp("48 8d 15", 0x1004, a) +
                          disp("e8", 0x100b, 0x1060) + disp("48 8d 15", 0x1010, b) +
                          disp("e8", 0x1017, 0x1060)+b"\xc3")
        damaged[0x260:0x262] = data[0x260:0x262]
        proven, skipped = answer(damaged, "explain entry[*]", "explain 0x100b[*]")
        assert [v["rva"] for v in proven["lines"]] == [b] and "error" in skipped, proven

    # Complementary evidence belongs to the two targets of this exact
    # transfer. A later write to the register must remove both options.
    for opcode in ("ff d0 c3", "ff e0"):
        head = (disp("48 8d 05", 0x1000, 0x1080) + disp("48 8d 15", 0x1007, 0x1090) +
                bytes.fromhex("83 f9 05 48 0f 45 c2"))
        tail = bytes.fromhex(opcode)
        data = program(head+tail)
        page, site = answer(data, "explain entry[*]", "explain 0x1015[*]")
        for result in (page, site):
            assert [v["rva"] for v in result["lines"]] == [0x1080, 0x1090], result
            assert "if ecx == 5" in result["lines"][0]["text"]
            assert "unless ecx == 5" in result["lines"][1]["text"]
        data[0x2c0:0x2c5] = disp("e9", 0x10c0, 0x1000)
        via, plain = answer(data, "explain 0x10c0[*]", "explain 0x10c0")
        assert via["lines"] == page["lines"] and "via +0x10c0" in via["scope"], via
        assert len(plain["lines"]) == 1 and "jmp" in plain["lines"][0]["text"], plain
        absent, = answer(program(head+b"\x31\xc0"+tail), "explain entry[*]")
        assert "error" in absent, absent


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as temp:
        check(Path(sys.argv[1]).resolve(), Path(temp))
